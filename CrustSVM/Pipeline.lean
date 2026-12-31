import CrustSVM.LowerCorrect
import CrustSVM.SolanaIR
import CrustSVM.Admissible
import CrustSVM.FastOptValidate

/-!
# From Core to a checked ELF image, and the end-to-end theorem

`build` runs lowering, SSA construction, optimization, register allocation and ELF emission.
None of those outputs is trusted: `Artifact.check` re-validates the finished artifact against
the Core program, and `check_sound` turns acceptance into a statement about the machine code in
the exact ELF bytes.
-/

namespace CrustSVM

open CrustSVM.Core CrustSVM.Lower
open LeanSVM
open LeanSVM.Compiler.CompileProofs CrustSVM.SolanaIR
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM.Compiler.OptimizeProofs LeanSVM.Compiler.CertifiedElf
open LeanSVM.Compiler.CertifiedEmission LeanSVM.Compiler.CertifiedIR
open LeanSVM.Compiler.ProgramBlockRefinement (fcBase fcTotal)

/-- SSA for a Core program, by the proved-correct lean-svm SSA construction. -/
def toIR (p : Core.Program) : LeanSVM.Compiler.Program := compileSolanaProg (lowerProgram p)

/-- Everything needed to run and to re-validate a build. -/
structure Artifact where
  optProg   : LeanSVM.Compiler.Program
  optCert   : OptProgramCert
  entryCert : FuncCert
  elf       : ByteArray

def Artifact.insns (a : Artifact) : Array SBPF.Insn := certifiedInsns a.optProg a.entryCert []

/-- Machine instructions, not counting labels. -/
def Artifact.insnCount (a : Artifact) : Nat :=
  (a.insns.filter fun | .label _ => false | _ => true).size

/-- No spill slots, helper calls, syscalls or read-only data. -/
def Artifact.spillFree (a : Artifact) : Bool :=
  fcBase a.entryCert == 0 && fcTotal a.entryCert == 0 && a.optProg.rodata.size == 0 && !a.optProg.allocates &&
  a.optProg.entry.blocks.toList.all fun b => b.stmts.toList.all Admissible.ordinary

/-- The named independent checks. All must pass for an artifact to be accepted. -/
def Artifact.checks (p : Core.Program) (a : Artifact) : List (String × Bool) :=
  [ ("core-wellformed", p.wf),
    ("target-wellformed", (lowerProgram p).wf),
    ("optimizer-certificate", FastOptValidate.fastValidateOptProgram (toIR p) a.optProg a.optCert),
    ("spill-free", a.spillFree),
    ("machine-refinement", validateMachineProgram a.optProg a.entryCert []),
    ("elf-image", checkElfImage a.elf a.insns a.optProg.rodata) ]

def Artifact.check (p : Core.Program) (a : Artifact) : Bool := (a.checks p).all (·.2)

/-- Runtime inputs the theorem covers: a stack pointer with room for one frame, and an input
    pointer that cannot wrap. The Solana runtime uses `0x200001000` and `0x400000000`. -/
structure InputOk (x : Input) : Prop where
  ptr     : PtrOk x.ptr
  stack   : 4096 ≤ x.initStackSp.toNat
  exact   : x.privateRegion = fun _ => False

/-- **End-to-end correctness.** If `check` accepts an artifact for the Core program `p`, then
    the ELF bytes are exactly the image of the artifact's instruction stream, and on every
    admissible input that instruction stream halts with the exit code and the final account
    memory prescribed by `p.run`, leaving host state untouched. -/
theorem check_sound (p : Core.Program) (a : Artifact) (h : a.check p = true) :
    CertifiedImage a.elf a.insns a.optProg.rodata ∧
    ∀ x : Input, InputOk x →
      ∃ z, MachineHalts a.insns a.optProg.rodata x z ∧
        z.retCode = exitCode (p.run x.initMem x.ptr) ∧
        FinalMem x.initMem z.finalMem (p.run x.initMem x.ptr) ∧
        z.finalHost = x.hostState := by
  simp only [Artifact.check, Artifact.checks, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h
  obtain ⟨hw, htw, hopt, hsf, hmac, helf⟩ := h
  refine ⟨checkElfImage_sound _ _ _ helf, fun x hx => ?_⟩
  obtain ⟨fuel, m', hrun, hfin⟩ := lowerProgram_correct p hw x.ptr hx.ptr
    (SvmState.ofMemMeta x.initMem x.hostState)
  obtain ⟨irFuel, hir⟩ := compileSolanaProg_refines_evalIRProg (lowerProgram p) fuel x.ptr
    x.initStackSp x.rodataBase _ _ _ htw hrun
  simp only [SvmState.mem_ofMemMeta, SvmState.toMeta_ofMemMeta] at hir hfin
  have hraw : IRHalts (toIR p) x ⟨exitCode (p.run x.initMem x.ptr), m', x.hostState⟩ :=
    ⟨irFuel, hir⟩
  rw [FastOptValidate.fastValidateOptProgram_eq] at hopt
  have hoptRun := (IRHalts.opt_of_raw hopt hraw).1
  simp only [Artifact.spillFree, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsf
  obtain ⟨⟨⟨⟨hb, ht⟩, hro⟩, hna⟩, hord⟩ := hsf
  have hadm : MachineAdmissible a.optProg a.entryCert [] x :=
    Admissible.ordinary_admissible _ _ _ _ hx.exact hx.stack hb ht
      (fun b hb => List.all_eq_true.mpr (hord b hb)) (fun i hi => by omega) (by simpa using hna)
  obtain ⟨z, hz, hobs⟩ := validateMachineProgram_sound _ _ _ _ _ hmac hadm hoptRun
  refine ⟨z, hz, hobs.1.symm, ?_, hobs.2.1.symm⟩
  have hm : z.finalMem = m' := by
    funext addr
    exact (hobs.2.2 addr (by rw [hx.exact]; exact id)).symm
  rw [hm]; exact hfin

/-- Compile a Core program and validate the result. The optimizer, register allocator and ELF
    writer are untrusted here; an artifact is only returned once `check` accepts it. -/
def build (p : Core.Program) : Except String Artifact := do
  unless p.wf do throw s!"{p.name}: internal error: Core program is not well-formed"
  let (optProg, optCert) := optimizeProgramWithCert (toIR p)
  let entryCert := buildFuncCert optProg.entry
  let (elf, _) ← SBPF.emitElf (certifiedInsns optProg entryCert []) optProg.rodata
  let a : Artifact := ⟨optProg, optCert, entryCert, elf⟩
  match (a.checks p).find? (!·.2) with
  | none => return a
  | some (n, _) =>
    if n == "spill-free" then
      throw s!"{p.name}: an instruction keeps too many values live at once and needs {entryCert.alloc.spillCount} stack spill(s), which the end-to-end proof does not cover; use fewer accounts or split the instruction"
    throw s!"{p.name}: artifact rejected by check `{n}`"

theorem build_check {p : Core.Program} {a} (h : build p = .ok a) : a.check p = true := by
  unfold build at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | cases h; done | skip
  all_goals
    rename_i hf
    have h := Except.ok.inj h
    subst h
    simpa [Artifact.check, List.find?_eq_none] using hf

end CrustSVM
