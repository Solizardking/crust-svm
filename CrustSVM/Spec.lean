import CrustSVM.Pipeline

/-!
# Specifications and what it means for a program to satisfy them

`ensures` and `invariant` clauses elaborate to `Fml`, a small language of integer formulas over
the state before and after an instruction. Spec arithmetic is over mathematical integers, so a
specification cannot overflow.

`Verified` is a statement about the *source semantics*. `verified_on_chain` transports it to the
machine code of any artifact accepted by `Artifact.check`.
-/

namespace CrustSVM

open CrustSVM.Core

/-- Integer terms. `old` reads the state before the instruction, `cell` the state after. -/
inductive Term where
  | lit  (n : Int)
  | cell (acc word : Nat)
  | old  (acc word : Nat)
  /-- Header byte `k` of an account: 1 = is_signer, 2 = is_writable. No Core statement writes
      header bytes, so they are read from the state before the instruction. -/
  | flag (acc k : Nat)
  | add  (a b : Term)
  | sub  (a b : Term)
  | mul  (a b : Term)
  | div  (a b : Term)
  | mod  (a b : Term)
  deriving Repr, Inhabited

inductive Fml where
  | tru
  | rel (op : RelOp) (a b : Term)
  | not (a : Fml)
  | and (a b : Fml)
  | or  (a b : Fml)
  | imp (a b : Fml)
  deriving Repr, Inhabited

/-- A state with words read as natural numbers. -/
structure NState where
  vars  : Nat → Nat
  cells : Nat → Nat → Nat
  flags : Nat → Nat → Nat

def NState.setVar (s : NState) (x v : Nat) : NState :=
  { s with vars := fun y => if y = x then v else s.vars y }
def NState.setCell (s : NState) (a w v : Nat) : NState :=
  { s with cells := fun a' w' => if a' = a ∧ w' = w then v else s.cells a' w' }

def Core.State.toN (s : State) : NState where
  vars x := (s.vars x).toNat
  cells a w := (s.cells a w).toNat
  flags a k := (s.flags a k).toNat

def Term.val (pre post : NState) : Term → Int
  | .lit n => n
  | .cell a w => post.cells a w
  | .old a w => pre.cells a w
  | .flag a k => pre.flags a k
  | .add a b => a.val pre post + b.val pre post
  | .sub a b => a.val pre post - b.val pre post
  | .mul a b => a.val pre post * b.val pre post
  | .div a b => a.val pre post / b.val pre post
  | .mod a b => a.val pre post % b.val pre post

def relInt : RelOp → Int → Int → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => b < a
  | .ge, a, b => b ≤ a

def Fml.holds (pre post : NState) : Fml → Prop
  | .tru => True
  | .rel op a b => relInt op (a.val pre post) (b.val pre post)
  | .not a => ¬ a.holds pre post
  | .and a b => a.holds pre post ∧ b.holds pre post
  | .or a b => a.holds pre post ∨ b.holds pre post
  | .imp a b => a.holds pre post → b.holds pre post

/-- Executable form of `holds`, used by the property tester. -/
def Fml.test (pre post : NState) : Fml → Bool
  | .tru => true
  | .rel op a b =>
    let x := a.val pre post; let y := b.val pre post
    match op with
    | .eq => x == y | .ne => x != y | .lt => x < y | .le => x ≤ y | .gt => y < x | .ge => y ≤ x
  | .not a => !a.test pre post
  | .and a b => a.test pre post && b.test pre post
  | .or a b => a.test pre post || b.test pre post
  | .imp a b => !a.test pre post || b.test pre post

theorem Fml.test_iff (pre post : NState) (f : Fml) : f.test pre post = true ↔ f.holds pre post := by
  induction f with
  | tru => simp [test, holds]
  | rel op a b => cases op <;> simp [test, holds, relInt]
  | not a ih => simp [test, holds, ← ih]
  | and a b iha ihb => simp [test, holds, ← iha, ← ihb]
  | or a b iha ihb => simp [test, holds, ← iha, ← ihb]
  | imp a b iha ihb =>
    simp only [test, holds, ← iha, ← ihb]
    cases a.test pre post <;> simp

structure Clause where
  name : String
  /-- `true` if this is a state invariant that has to be re-established. -/
  isInvariant : Bool
  fml  : Fml
  deriving Repr, Inhabited

/-- Specification of one instruction. `assumes` holds the invariants of the program-owned
    accounts it reads: by `ensures` of every other instruction they hold beforehand. -/
structure HandlerSpec where
  assumes : List Fml
  ensures : List Clause
  deriving Repr, Inhabited

/-- One proof obligation: every successful run from a state satisfying the invariants ends in a
    state satisfying `goal`. -/
def Obligation (body : List Stmt) (assumes : List Fml) (goal : Fml) : Prop :=
  ∀ pre post : State, (∀ x, pre.vars x = 0) → (∀ f ∈ assumes, f.holds pre.toN pre.toN) →
    execList pre body = .ok post → goal.holds pre.toN post.toN

/-- All clauses of an instruction hold. -/
def HandlerVerified (h : Handler) (s : HandlerSpec) : Prop :=
  ∀ c ∈ s.ensures, Obligation h.body s.assumes c.fml

/-- All instructions of a program satisfy their specifications. -/
def Verified (p : Program) (specs : List HandlerSpec) : Prop :=
  ∀ hs ∈ p.handlers.zip specs, HandlerVerified hs.1 hs.2

/-! ## Transport to deployed machine code -/

theorem dispatch_ok {hs : List Handler} {m n ix bases s} (h : dispatch hs m n ix bases = .ok s) :
    s.handler ∈ hs ∧ s.bases = bases ∧ s.pre = State.ofMem m bases ∧
      execList s.pre s.handler.body = .ok s.post := by
  induction hs with
  | nil => cases h
  | cons x rest ih =>
    unfold dispatch at h
    split at h
    · unfold Handler.run at h
      split at h
      · split at h
        · split at h
          · cases h
          · rename_i hr; cases h; exact ⟨by simp, rfl, rfl, hr⟩
        · cases h
      · cases h
    · have := ih h; exact ⟨by simp [this.1], this.2⟩

theorem run_ok {p : Program} {m ptr s} (h : p.run m ptr = .ok s) :
    s.handler ∈ p.handlers ∧ s.pre = State.ofMem m s.bases ∧
      execList s.pre s.handler.body = .ok s.post := by
  unfold Program.run at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · have := dispatch_ok h; exact ⟨this.1, by rw [this.2.1]; exact this.2.2.1, this.2.2.2⟩
  · cases h

open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.CertifiedElf in
/-- **Verified source, verified bytes.** Let `p` satisfy its specification and let `check` accept
    the artifact. Then on every admissible input the machine code inside the ELF halts, and if it
    reports success (`r0 = 0`) the account memory it leaves behind satisfies every clause of the
    instruction that ran, provided the invariants held beforehand. -/
theorem verified_on_chain (p : Program) (specs : List HandlerSpec) (a : Artifact)
    (hv : Verified p specs) (hc : a.check p = true) :
    CertifiedImage a.elf a.insns a.optProg.rodata ∧
    ∀ x : Input, InputOk x → ∃ z, MachineHalts a.insns a.optProg.rodata x z ∧
      (z.retCode = 0 → ∃ s : Success, p.run x.initMem x.ptr = .ok s ∧
        MemRel s.handler.nAccs s.bases s.post z.finalMem ∧
        Frame s.handler.nAccs s.bases x.initMem z.finalMem ∧
        ∀ sp, (s.handler, sp) ∈ p.handlers.zip specs →
          (∀ f ∈ sp.assumes, f.holds s.pre.toN s.pre.toN) →
          ∀ c ∈ sp.ensures, c.fml.holds s.pre.toN s.post.toN) := by
  have hcs := check_sound p a hc
  refine ⟨hcs.1, fun x hx => ?_⟩
  obtain ⟨z, hz, hret, hfin, _⟩ := hcs.2 x hx
  refine ⟨z, hz, fun h0 => ?_⟩
  have hwf : p.wf = true := by
    simp only [Artifact.check, Artifact.checks, List.all_cons, Bool.and_eq_true] at hc; exact hc.1
  obtain ⟨s, hs⟩ := (exitCode_eq_zero_iff p hwf x.initMem x.ptr).mp (hret ▸ h0)
  rw [hs] at hfin
  have hr := run_ok hs
  refine ⟨s, hs, hfin.1, hfin.2, fun sp hsp has c hcl => ?_⟩
  exact hv _ hsp c hcl s.pre s.post (fun _ => by rw [hr.2.1]; rfl) has hr.2.2

end CrustSVM
