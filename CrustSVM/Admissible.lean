import LeanSVM.Compiler.CertifiedIR

/-!
# Zero-spill programs satisfy the machine-level admissibility premise

`ordinary_admissible` is adapted from `LeanSVM/Compiler/CertifiedEndToEnd.lean` in lean-svm
(Apache-2.0), where it is private to that file. Crust-SVM uses it to discharge the
stack-privacy hypothesis of lean-svm's machine theorem for every program it accepts without
spills, instead of leaving it to the caller. See NOTICE.
-/

namespace CrustSVM.Admissible

open LeanSVM LeanSVM.Compiler
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramBlockRefinement LeanSVM.Compiler.LowerProofs

/-- Statements that touch neither the call stack nor the runtime. -/
def ordinary : Stmt → Bool
  | .call .. | .callTagWord .. | .syscall .. | .rodataLoad .. | .alloc .. => false
  | _ => true

private theorem ordinary_call (s : Stmt) (h : ordinary s = true) : callLike s = false := by
  cases s
  all_goals simp_all [ordinary, callLike]

private theorem ordinary_disjoint (P : UInt64 → Prop) (hP : ∀ a, ¬ P a) (s : Stmt)
    (h : ordinary s = true) (ir : IRState) : stmtMemDisjointFromSpills P ir s := by
  cases s
  all_goals first
    | trivial
    | (intro k _
       exact hP _)
    | simp_all [ordinary, stmtMemDisjointFromSpills]

private theorem ordinary_eval_cons (p : Program) (fuel : Nat) (s : Stmt) (ss : List Stmt)
    (h : ordinary s = true) (ir : IRState) (env : Host) :
    evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel (s :: ss) ir env =
      (evalIRStmt s ir).bind
        (fun ir' => evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir' env) := by
  have hp : LowerIRBridge.isPlainStmt s = true := by
    cases s
    all_goals simp_all [ordinary, LowerIRBridge.isPlainStmt]
  rw [LowerIRBridge.stmts_plain_eq p fuel s ss ir env hp]
  cases evalIRStmt s ir
  all_goals simp only [Option.bind_none, Option.bind_some]
  all_goals rfl

private theorem ordinary_statements (p : Program) (hNoAlloc : p.allocates = false) (hs : List FuncCert) (x : Input)
    (_hx : x.privateRegion = fun _ => False) (fuel : Nat) (fc : FuncCert) (depth : Nat)
    (S : ProgramEndToEnd.Saved)
    (hActEmpty : ∀ (ir0 : IRState) a, ¬ ProgramEndToEnd.ActiveAndSaved fc ir0.stackPtr S a)
    (safe : Func → FuncCert → (UInt64 → Prop) → (UInt64 → Prop) → IRState → Host → Prop)
    (cont : (UInt64 → Prop) → IRState → Host → Prop) (ss : List Stmt)
    (h : ss.all ordinary = true) (D : UInt64 → Prop) (ir : IRState) (env : Host)
    (hCont : ∀ D' ir' env',
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', env') →
      (∀ a, D' a → False) → cont D' ir' env')
    (hD : ∀ a, D a → False) :
    StatementsAdmissible p hs x fuel fc depth S safe cont D ss ir env := by
  induction ss generalizing D ir with
  | nil => exact hCont D ir env (evalIRProgStmts_nil p solanaSyscallSem fuel ir env) hD
  | cons s rest ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp (by simpa only [List.all_cons] using h)
    rw [statements_plain p hs x fuel fc depth S safe cont D s rest ir env (ordinary_call s hh)]
    constructor
    · refine ordinary_disjoint _ (fun a ha => ?_) s hh ir
      have hCell : ¬ cellOf p a := by
        intro hc; exact Bool.false_ne_true (hNoAlloc ▸ hc.1)
      cases s with
      | alloc _ _ => simp [ordinary] at hh
      | _ =>
        dsimp only [accessAvoid] at ha
        rcases ha with h1 | h2
        · split at h1
          · exact hActEmpty ir a h1
          · exact hD a h1
        · exact hCell h2
    · intro ir' he
      apply ih ht _ ir'
      · intro D' ir'' env'' heRest hD''
        apply hCont D' ir'' env'' _ hD''
        rw [ordinary_eval_cons p fuel s rest hh, he]
        exact heRest
      · intro a ha
        by_cases hSt : stmtIsStore s = true
        · have ha' : D a ∧ ¬ stmtCleared ir s a := by
            simpa only [stmtNextDirty, hSt, ↓reduceIte] using ha
          exact hD a ha'.1
        · exact hD a (stmtNextDirty_sub D ir s ha)

private theorem empty_active (ec : FuncCert) (hb : fcBase ec = 0) (ht : fcTotal ec = 0)
    (sp : UInt64) (a : Ptr) (ha : ProgramEndToEnd.ActiveAndSaved ec sp [] a) : False := by
  rcases ha with ha | ⟨_, hm, _⟩
  · exact empty_spill _ a (by simpa [hb, ht] using ha)
  · cases hm

private theorem ordinary_eval_sp (p : Program) (fuel : Nat) (ss : List Stmt)
    (h : ss.all ordinary = true) (ir ir' : IRState) (env env' : Host)
    (he : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', env')) :
    ir'.stackPtr = ir.stackPtr := by
  induction ss generalizing ir with
  | nil =>
    simp only [evalIRProgStmts_nil, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1]
  | cons s rest ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp (by simpa only [List.all_cons] using h)
    rw [ordinary_eval_cons p fuel s rest hh] at he
    cases hr : evalIRStmt s ir with
    | none => simp [hr] at he
    | some t =>
      simp only [hr, Option.bind_some] at he
      exact (ih ht t he).trans (evalIRStmt_sp s ir t hr)

/-- Zero-spill, call-free programs have admissible frames and accesses with no private bytes. -/
theorem ordinary_admissible (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input)
    (hx : x.privateRegion = fun _ => False) (hsp : 4096 ≤ x.initStackSp.toNat)
    (hb : fcBase ec = 0) (ht : fcTotal ec = 0)
    (ho : ∀ b ∈ p.entry.blocks.toList, b.stmts.toList.all ordinary = true)
    (hm : RodataMirror x.initMem x.rodataBase p.rodata)
    (hNoAlloc : p.allocates = false) : MachineAdmissible p ec hs x := by
  refine ⟨hm, ?_⟩
  have blocks (fuel : Nat) (D : UInt64 → Prop) (hD : ∀ a, D a → False)
      (bid : BlockId) (ir : IRState) (env : Host) (hptr : ir.stackPtr = x.initStackSp) :
      BlocksAdmissible p hs x fuel p.entry ec 0 [] x.privateRegion D bid ir env := by
    induction fuel generalizing D bid ir env with
    | zero => trivial
    | succ fuel ih =>
      refine ⟨?_, fun a ha => False.elim (empty_active ec hb ht _ a ha), fun a ha => False.elim (hD a ha), ?_⟩
      · refine ⟨?_, by decide, hsp, ?_, ?_, ?_⟩
        · simpa using hptr
        · simpa using x.initStackSp.toNat_lt
        · intro a ha
          exact False.elim (empty_spill _ a (by simpa [hb, ht] using ha))
        · intro frame hf
          simp at hf
      · intro b hfind
        have hmem : b ∈ p.entry.blocks.toList := List.mem_of_find?_eq_some hfind
        have hplain := ho b hmem
        apply ordinary_statements p hNoAlloc hs x hx fuel _ 0 _ (fun ir0 => empty_active ec hb ht ir0.stackPtr)
          _ _ _ hplain D ir env _ hD
        intro D' ir' env' he hD'
        refine ⟨fun _ _ a ha => False.elim (hD' a ha), fun tgt args _ tb _ _ => ?_⟩
        apply ih D' hD'
        simpa only [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using
          (ordinary_eval_sp p fuel _ hplain ir ir' env env' he).trans hptr
  intro fuel
  exact blocks fuel _ (fun _ ha => empty_active ec hb ht _ _ ha) _ _ _
    (by simp only [initFuncIRState, bindParallelVals_stackPtr])


end CrustSVM.Admissible
