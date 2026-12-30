import CrustSVM.Spec
import CrustSVM.SimpAttr

/-!
# Verification conditions

A weakest-precondition calculus over natural numbers, proved sound for the Core semantics
(`obligation_of_wp`), and `crust_auto`, which reduces an obligation to linear arithmetic.
-/

namespace CrustSVM

open CrustSVM.Core

@[crust_wp_simps] def relNat : RelOp → Nat → Nat → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => b < a
  | .ge, a, b => b ≤ a

@[crust_wp_simps] def wpArith : ArithOp → Nat → Nat → (Nat → Prop) → Prop
  | .add, x, y, K => x + y < 18446744073709551616 → K (x + y)
  | .sub, x, y, K => y ≤ x → K (x - y)
  | .mul, x, y, K => x * y < 18446744073709551616 → K (x * y)
  | .div, x, y, K => y ≠ 0 → K (x / y)
  | .mod, x, y, K => y ≠ 0 → K (x % y)

mutual
/-- `K` holds of the value of `e`, if `e` does not trap. -/
@[crust_wp_simps] def wpV (s : NState) : Expr → (Nat → Prop) → Prop
  | .lit v, K => K v.toNat
  | .var x, K => K (s.vars x)
  | .cell a w, K => s.cells a w < 18446744073709551616 → K (s.cells a w)
  | .flag a k, K => K (s.flags a k)
  | .arith op a b, K => wpV s a fun x => wpV s b fun y => wpArith op x y K
  | .rel op a b, K => wpV s a fun x => wpV s b fun y =>
      (relNat op x y → K 1) ∧ (¬ relNat op x y → K 0)
  | .not a, K => wpB s a (K 0) (K 1)
  | .and a b, K => wpB s a (wpV s b K) (K 0)
  | .or a b, K => wpB s a (K 1) (wpV s b K)
  | .ite c a b, K => wpB s c (wpV s a K) (wpV s b K)

/-- `T` holds if `e` is true, `F` if it is false. -/
@[crust_wp_simps] def wpB (s : NState) : Expr → Prop → Prop → Prop
  | .rel op a b, T, F => wpV s a fun x => wpV s b fun y =>
      (relNat op x y → T) ∧ (¬ relNat op x y → F)
  | .not a, T, F => wpB s a F T
  | .and a b, T, F => wpB s a (wpB s b T F) F
  | .or a b, T, F => wpB s a T (wpB s b T F)
  | .ite c a b, T, F => wpB s c (wpB s a T F) (wpB s b T F)
  | .lit v, T, F => (v.toNat ≠ 0 → T) ∧ (v.toNat = 0 → F)
  | .var x, T, F => (s.vars x ≠ 0 → T) ∧ (s.vars x = 0 → F)
  | .cell a w, T, F => (s.cells a w ≠ 0 → T) ∧ (s.cells a w = 0 → F)
  | .flag a k, T, F => (s.flags a k ≠ 0 → T) ∧ (s.flags a k = 0 → F)
  | .arith op a b, T, F => wpV s a fun x => wpV s b fun y =>
      wpArith op x y fun v => (v ≠ 0 → T) ∧ (v = 0 → F)
end

mutual
@[crust_wp_simps] def wpS : Stmt → (NState → Prop) → NState → Prop
  | .set x e, Q, s => wpV s e fun v => Q (s.setVar x v)
  | .store a w e, Q, s => wpV s e fun v => Q (s.setCell a w v)
  | .require e _, Q, s => wpB s e (Q s) True
  | .ite c t e, Q, s => wpB s c (wpL t Q s) (wpL e Q s)

@[crust_wp_simps] def wpL : List Stmt → (NState → Prop) → NState → Prop
  | [], Q, s => Q s
  | x :: rest, Q, s => wpS x (wpL rest Q) s
end

/-! ## Soundness -/

theorem wpArith_sound {op a b v} {K : Nat → Prop} (h : wpArith op a.toNat b.toNat K)
    (he : ArithOp.eval op a b = .ok v) : K v.toNat := by
  cases op <;> simp only [ArithOp.eval] at he <;> split at he <;> try cases he
  · rename_i hc
    rw [toNat_add_of_lt hc]; exact h hc
  · rename_i hc
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hc)]; exact h hc
  · rename_i hc
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hc]; exact h hc
  · rename_i hc
    rw [UInt64.toNat_div]; exact h (fun e => hc (UInt64.toNat_inj.mp (by simpa using e)))
  · rename_i hc
    rw [UInt64.toNat_mod]; exact h (fun e => hc (UInt64.toNat_inj.mp (by simpa using e)))

theorem relNat_iff (op : RelOp) (a b : UInt64) :
    op.holds a b = true ↔ relNat op a.toNat b.toNat := by
  cases op <;>
    simp [RelOp.holds, relNat, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_inj]

theorem toNat_ne_zero {v : UInt64} (h : v ≠ 0) : v.toNat ≠ 0 :=
  fun e => h (UInt64.toNat_inj.mp (by simpa using e))

theorem split_word {v : UInt64} {T F : Prop} (h : (v.toNat ≠ 0 → T) ∧ (v.toNat = 0 → F)) :
    (v ≠ 0 → T) ∧ (v = 0 → F) :=
  ⟨fun hv => h.1 (toNat_ne_zero hv), fun hv => h.2 (by rw [hv]; rfl)⟩

theorem wp_sound (st : State) (e : Expr) :
    (∀ K : Nat → Prop, wpV st.toN e K → ∀ v, e.eval st = .ok v → K v.toNat) ∧
    (∀ T F : Prop, wpB st.toN e T F → ∀ v, e.eval st = .ok v → (v ≠ 0 → T) ∧ (v = 0 → F)) := by
  induction e with
  | lit u | var u =>
    exact ⟨fun K h v he => by cases he; exact h, fun T F h v he => by cases he; exact split_word h⟩
  | cell a w =>
    exact ⟨fun K h v he => by cases he; exact h (UInt64.toNat_lt _),
      fun T F h v he => by cases he; exact split_word h⟩
  | flag a k =>
    exact ⟨fun K h v he => by cases he; exact h, fun T F h v he => by cases he; exact split_word h⟩
  | arith op a b iha ihb =>
    have key : ∀ (K : Nat → Prop), (wpV st.toN a fun x => wpV st.toN b fun y => wpArith op x y K) →
        ∀ v, (Expr.arith op a b).eval st = .ok v → K v.toNat := by
      intro K h v he
      simp only [Expr.eval] at he
      split at he
      · cases he
      · rename_i x hx
        split at he
        · cases he
        · rename_i y hy
          exact wpArith_sound (ihb.1 _ (iha.1 _ h x hx) y hy) he
    refine ⟨fun K h => key K (by simpa only [wpV] using h), fun T F h v he => ?_⟩
    exact split_word (key (fun v => (v ≠ 0 → T) ∧ (v = 0 → F)) (by simpa only [wpB] using h) v he)
  | rel op a b iha ihb =>
    have key : ∀ (T F : Prop), (wpV st.toN a fun x => wpV st.toN b fun y =>
        (relNat op x y → T) ∧ (¬ relNat op x y → F)) →
        ∀ v, (Expr.rel op a b).eval st = .ok v → (v = 1 ∧ T) ∨ (v = 0 ∧ F) := by
      intro T F h v he
      simp only [Expr.eval] at he
      split at he
      · cases he
      · rename_i x hx
        split at he
        · cases he
        · rename_i y hy
          have h2 := ihb.1 _ (iha.1 _ h x hx) y hy
          have he := Except.ok.inj he
          cases hb : op.holds x y with
          | true => rw [hb] at he; exact .inl ⟨he.symm, h2.1 ((relNat_iff op x y).mp hb)⟩
          | false =>
            rw [hb] at he
            exact .inr ⟨he.symm, h2.2 (fun hr => by simp [(relNat_iff op x y).mpr hr] at hb)⟩
    refine ⟨fun K h v he => ?_, fun T F h v he => ?_⟩
    · rcases key _ _ (by simpa only [wpV] using h) v he with ⟨hv, hk⟩ | ⟨hv, hk⟩ <;> rw [hv] <;> exact hk
    · rcases key _ _ (by simpa only [wpB] using h) v he with ⟨hv, hk⟩ | ⟨hv, hk⟩ <;> subst hv
      · exact ⟨fun _ => hk, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd rfl h, fun _ => hk⟩
  | not a iha =>
    have key : ∀ (T F : Prop), wpB st.toN a F T →
        ∀ v, (Expr.not a).eval st = .ok v → (v = 1 ∧ T) ∨ (v = 0 ∧ F) := by
      intro T F h v he
      simp only [Expr.eval] at he
      split at he
      · cases he
      · rename_i x hx
        have h2 := iha.2 _ _ h x hx
        have he := Except.ok.inj he
        by_cases h0 : x = 0
        · left; exact ⟨by rw [← he, h0]; rfl, h2.2 h0⟩
        · right; exact ⟨by rw [← he, show (x == 0) = false by simpa using h0]; rfl, h2.1 h0⟩
    refine ⟨fun K h v he => ?_, fun T F h v he => ?_⟩
    · rcases key _ _ (by simpa only [wpV] using h) v he with ⟨hv, hk⟩ | ⟨hv, hk⟩ <;> rw [hv] <;> exact hk
    · rcases key _ _ (by simpa only [wpB] using h) v he with ⟨hv, hk⟩ | ⟨hv, hk⟩ <;> subst hv
      · exact ⟨fun _ => hk, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd rfl h, fun _ => hk⟩
  | and a b iha ihb =>
    refine ⟨fun K h v he => ?_, fun T F h v he => ?_⟩ <;>
      simp only [Expr.eval, wpV, wpB] at he h <;> split at he <;> (try cases he) <;>
      rename_i x hx <;> have h2 := iha.2 _ _ h x hx <;> split at he <;> rename_i h0
    · cases he; exact h2.2 h0
    · exact ihb.1 _ (h2.1 h0) v he
    · cases he; exact ⟨fun h => absurd rfl h, fun _ => h2.2 h0⟩
    · exact ihb.2 _ _ (h2.1 h0) v he
  | or a b iha ihb =>
    refine ⟨fun K h v he => ?_, fun T F h v he => ?_⟩ <;>
      simp only [Expr.eval, wpV, wpB] at he h <;> split at he <;> (try cases he) <;>
      rename_i x hx <;> have h2 := iha.2 _ _ h x hx <;> split at he <;> rename_i h0
    · exact ihb.1 _ (h2.2 h0) v he
    · cases he; exact h2.1 h0
    · exact ihb.2 _ _ (h2.2 h0) v he
    · cases he; exact ⟨fun _ => h2.1 h0, fun h => absurd h (by decide)⟩
  | ite c a b ihc iha ihb =>
    refine ⟨fun K h v he => ?_, fun T F h v he => ?_⟩ <;>
      simp only [Expr.eval, wpV, wpB] at he h <;> split at he <;> (try cases he) <;>
      rename_i x hx <;> have h2 := ihc.2 _ _ h x hx <;> split at he <;> rename_i h0
    · exact ihb.1 _ (h2.2 h0) v he
    · exact iha.1 _ (h2.1 h0) v he
    · exact ihb.2 _ _ (h2.2 h0) v he
    · exact iha.2 _ _ (h2.1 h0) v he

theorem toN_setVar (st : State) (x : Nat) (v : UInt64) :
    (st.setVar x v).toN = st.toN.setVar x v.toNat := by
  simp only [State.toN, State.setVar, NState.setVar, NState.mk.injEq, and_true]
  funext y; split <;> rfl

theorem toN_setCell (st : State) (a w : Nat) (v : UInt64) :
    (st.setCell a w v).toN = st.toN.setCell a w v.toNat := by
  simp only [State.toN, State.setCell, NState.setCell, NState.mk.injEq, and_true, true_and]
  funext a' w'; split <;> rfl

mutual
theorem wpS_sound (x : Stmt) (Q : NState → Prop) (st st' : State) (h : wpS x Q st.toN)
    (he : x.exec st = .ok st') : Q st'.toN := by
  match x with
  | .set x e =>
    simp only [Stmt.exec] at he; simp only [wpS] at h
    split at he
    · cases he
    · rename_i v hv; cases he; rw [toN_setVar]; exact (wp_sound st e).1 _ h v hv
  | .store a w e =>
    simp only [Stmt.exec] at he; simp only [wpS] at h
    split at he
    · cases he
    · rename_i v hv; cases he; rw [toN_setCell]; exact (wp_sound st e).1 _ h v hv
  | .require e c =>
    simp only [Stmt.exec] at he; simp only [wpS] at h
    split at he
    · cases he
    · rename_i v hv
      split at he
      · cases he
      · rename_i h0; cases he; exact ((wp_sound st e).2 _ _ h v hv).1 h0
  | .ite c t e =>
    simp only [Stmt.exec] at he; simp only [wpS] at h
    split at he
    · cases he
    · rename_i v hv
      have h2 := (wp_sound st c).2 _ _ h v hv
      split at he
      · rename_i h0; exact wpL_sound e Q st st' (h2.2 h0) he
      · rename_i h0; exact wpL_sound t Q st st' (h2.1 h0) he

theorem wpL_sound (xs : List Stmt) (Q : NState → Prop) (st st' : State) (h : wpL xs Q st.toN)
    (he : execList st xs = .ok st') : Q st'.toN := by
  match xs with
  | [] => cases he; exact h
  | x :: rest =>
    simp only [execList] at he; simp only [wpL] at h
    split at he
    · cases he
    · rename_i st1 h1
      exact wpL_sound rest Q st1 st' (wpS_sound x (wpL rest Q) st st1 h h1) he
end

/-! ## Obligations as arithmetic -/

/-- Words mentioned by a term are 64-bit. -/
@[crust_wp_simps] def Term.bnd (s : NState) : Term → Prop
  | .lit _ | .flag _ _ => True
  | .cell a w | .old a w => s.cells a w < 18446744073709551616
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b => a.bnd s ∧ b.bnd s

@[crust_wp_simps] def Fml.bnd (s : NState) : Fml → Prop
  | .tru => True
  | .rel _ a b => a.bnd s ∧ b.bnd s
  | .not a => a.bnd s
  | .and a b | .or a b | .imp a b => a.bnd s ∧ b.bnd s

@[crust_wp_simps] def assumeAll (s : NState) : List Fml → Prop → Prop
  | [], P => P
  | f :: rest, P => f.bnd s → f.holds s s → assumeAll s rest P

theorem Term.bnd_toN (st : State) (t : Term) : t.bnd st.toN := by
  induction t with
  | lit | flag => trivial
  | cell a w | old a w => exact UInt64.toNat_lt _
  | add _ _ iha ihb | sub _ _ iha ihb | mul _ _ iha ihb | div _ _ iha ihb | mod _ _ iha ihb =>
    exact ⟨iha, ihb⟩
theorem Fml.bnd_toN (st : State) (f : Fml) : f.bnd st.toN := by
  induction f <;> simp_all [Fml.bnd, Term.bnd_toN]

theorem assumeAll_elim {st : State} {fs P} (h : assumeAll st.toN fs P)
    (hf : ∀ f ∈ fs, f.holds st.toN st.toN) : P := by
  induction fs with
  | nil => exact h
  | cons f rest ih =>
    exact ih (h (f.bnd_toN st) (hf f (by simp))) (fun g hg => hf g (by simp [hg]))

/-- Reduce an obligation to its verification condition. -/
theorem obligation_of_wp {body assumes goal}
    (h : ∀ s : NState, (∀ x, s.vars x = 0) → assumeAll s assumes (goal.bnd s →
      wpL body (fun post => goal.holds s post) s)) : Obligation body assumes goal := by
  intro pre post hz ha he
  exact wpL_sound body _ pre post (assumeAll_elim (h pre.toN fun x => by simp [State.toN, hz x]) ha
    (goal.bnd_toN pre)) he

attribute [crust_wp_simps] Term.val Fml.holds relInt NState.setVar NState.setCell

/-- Unfold an obligation into its arithmetic verification condition and introduce everything. -/
macro "crust_wp" : tactic => `(tactic| (
  refine CrustSVM.obligation_of_wp (fun s hvars => ?_)
  simp only [crust_wp_simps, hvars, reduceIte, ite_true, ite_false, and_true, true_and, and_false,
    false_and, implies_true, forall_const, not_true_eq_false, not_false_eq_true, ne_eq,
    Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceLT, Nat.reduceLeDiff,
    UInt64.reduceToNat, Nat.reducePow, Nat.reduceMod, eq_self, and_self, false_implies,
    true_implies]
  repeat' first | (refine And.intro ?_ ?_) | (intro _)))

/-- Discharge what `crust_wp` leaves. -/
macro "crust_finish" : tactic => `(tactic| all_goals first
  | trivial
  | omega
  | (simp_all; done)
  | (push_cast at *; grind)
  | grind)

macro "crust_auto" : tactic => `(tactic| (crust_wp; crust_finish))

end CrustSVM
