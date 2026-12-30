import CrustSVM.ExprCorrect

/-!
# Correctness of the Crust lowering

`lowerProgram_correct`: for every well-formed Core program, every memory and every input pointer
the runtime can supply, the lowered program terminates with exactly the exit code and exactly the
final account state that `Program.run` prescribes, and writes nothing else.
-/

set_option linter.unusedSectionVars false

namespace CrustSVM

open CrustSVM.Core CrustSVM.Lower
open LeanSVM LeanSVM.SBPF
open LeanSVM.Compiler (CmpOp BinOp)
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs CrustSVM.SolanaIR
open LeanSVM.Compiler.ProgramRefinement (loadBytes_eq_of_mem_agree storeBytes_eq_outside memSizeNat)

/-! ## Account regions are disjoint -/

/-- The first `n` account regions and the instruction data are disjoint and do not wrap. -/
structure Sep (n : Nat) (bases : Nat → UInt64) : Prop where
  step : ∀ a, a < n → (bases a).toNat + stride ≤ (bases (a + 1)).toNat
  top  : (bases n).toNat + stride ≤ 2 ^ 64

theorem Sep.lt {n bases} (h : Sep n bases) {a b : Nat} (hab : a < b) (hb : b ≤ n) :
    (bases a).toNat + stride ≤ (bases b).toNat := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h1 := h.step b (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with h2 | h2
    · have := ih h2 (by omega); omega
    · subst h2; exact h1

theorem Sep.fits {n bases} (h : Sep n bases) {a : Nat} (ha : a ≤ n) :
    (bases a).toNat + stride ≤ 2 ^ 64 := by
  rcases Nat.lt_or_eq_of_le ha with h1 | h1
  · have := h.lt h1 (Nat.le_refl n); have := h.top; omega
  · subst h1; exact h.top

/-- Addresses the compiled program may write: account regions minus their 8 header bytes. -/
def Writable (n : Nat) (bases : Nat → UInt64) (x : UInt64) : Prop :=
  ∃ a, a < n ∧ (bases a).toNat + 8 ≤ x.toNat ∧ x.toNat < (bases a).toNat + stride

/-- `m'` differs from `m` only at writable addresses. -/
def Frame (n : Nat) (bases : Nat → UInt64) (m m' : Mem) : Prop :=
  ∀ x, ¬ Writable n bases x → m' x = m x

theorem Frame.rfl' {n bases m} : Frame n bases m m := fun _ _ => rfl
theorem Frame.trans {n bases m1 m2 m3} (h : Frame n bases m1 m2) (k : Frame n bases m2 m3) :
    Frame n bases m1 m3 := fun x hx => (k x hx).trans (h x hx)

theorem store_outside {m : Mem} {b : UInt64} {v x : UInt64} (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : x.toNat < b.toNat ∨ b.toNat + 8 ≤ x.toNat) : storeBytes m b .b8 v x = m x := by
  apply storeBytes_eq_outside
  intro k hk heq
  have hk : k < 8 := hk
  have := congrArg UInt64.toNat heq
  rw [toNat_add_of_lt (by rw [toNat_ofNat_of_lt (by omega)]; omega), toNat_ofNat_of_lt (by omega)] at this
  omega

theorem load_store_disjoint {m : Mem} {b c v : UInt64} {sz : MemSize} (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hc : c.toNat + memSizeNat sz ≤ 2 ^ 64)
    (h : c.toNat + memSizeNat sz ≤ b.toNat ∨ b.toNat + 8 ≤ c.toNat) :
    loadBytes (storeBytes m b .b8 v) c sz = loadBytes m c sz := by
  apply loadBytes_eq_of_mem_agree
  intro k hk
  have h8 : memSizeNat sz ≤ 8 := by cases sz <;> decide
  apply store_outside hb
  rw [toNat_add_of_lt (by rw [toNat_ofNat_of_lt (by omega)]; omega), toNat_ofNat_of_lt (by omega)]
  omega

/-- Storing a cell updates that cell and nothing else. -/
theorem MemRel.store {n bases st m} (hs : Sep n bases) (h : MemRel n bases st m) {a w : Nat}
    (ha : a < n) (hw0 : 0 < w) (hw : w < maxWords) (v : UInt64) :
    MemRel n bases (st.setCell a w v) (storeBytes m (addr (bases a) (8 * w)) .b8 v) ∧
    Frame n bases m (storeBytes m (addr (bases a) (8 * w)) .b8 v) := by
  have hfa := hs.fits (Nat.le_of_lt ha)
  simp only [stride, maxWords] at hfa hw
  have hA := addr_toNat (b := bases a) (k := 8 * w) (by omega)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a' w' ha' hw'
    simp only [State.setCell]
    split
    · rename_i heq; rw [heq.1, heq.2]; exact loadBytes_storeBytes_b8_same _ _ _
    · rename_i hne
      rw [← h.cell a' w' ha' hw']
      have hfa' := hs.fits ha'
      simp only [stride, maxWords] at hfa' hw'
      have hA' := addr_toNat (b := bases a') (k := 8 * w') (by omega)
      apply load_store_disjoint
      · omega
      · simp only [memSizeNat]; omega
      · simp only [memSizeNat]
        rcases Nat.lt_trichotomy a a' with h1 | h1 | h1
        · have := hs.lt h1 ha'; simp only [stride] at this; omega
        · subst h1
          have : w' ≠ w := fun e => hne ⟨rfl, e⟩
          omega
        · have := hs.lt h1 (Nat.le_of_lt ha); simp only [stride] at this; omega
  · intro a' k ha' hk
    simp only [State.setCell]
    rw [← h.flag a' k ha' hk]
    have hfa' := hs.fits (Nat.le_of_lt ha')
    simp only [stride] at hfa'
    have hA' := addr_toNat (b := bases a') (k := k) (by omega)
    apply load_store_disjoint
    · omega
    · simp only [memSizeNat]; omega
    · simp only [memSizeNat]
      rcases Nat.lt_trichotomy a a' with h1 | h1 | h1
      · have := hs.lt h1 (Nat.le_of_lt ha'); simp only [stride] at this; omega
      · subst h1; omega
      · have := hs.lt h1 (Nat.le_of_lt ha); simp only [stride] at this; omega
  · intro x hx
    apply store_outside (by omega)
    apply Classical.byContradiction
    intro hc
    exact hx ⟨a, ha, by omega, by simp only [stride]; omega⟩

theorem EnvRel.setVar {L bases st env} (h : EnvRel L bases st env) (x : Nat) (v : UInt64) :
    EnvRel L bases (st.setVar x v) (updateEnv env (L.var x) v) where
  base a ha := by
    rw [updateEnv_ne _ _ (by simp only [vBase, Layout.var]; omega)]; exact h.base a ha
  var y hy := by
    simp only [State.setVar]
    split
    · rename_i e; subst e; simp
    · rename_i e
      rw [updateEnv_ne _ _ (by simp only [Layout.var]; omega)]; exact h.var y hy
  ret := by rw [updateEnv_ne _ _ (by simp only [vRet, Layout.var]; omega)]; exact h.ret

/-! ## Statements -/

/-- Lowered statements reach the state the source semantics prescribes. -/
def Implements (L : Layout) (n : Nat) (bases : Nat → UInt64) (env : Env) (m : Mem)
    (code : List SolanaStmt) : Except UInt64 State → Prop
  | .ok st' => ∃ env' m', Exec env m code (.done env' m') ∧ EnvRel L bases st' env' ∧
      MemRel n bases st' m' ∧ Frame n bases m m'
  | .error c => ∃ m', Exec env m code (.err c m') ∧ Frame n bases m m'

theorem Implements.seq {L n bases env m c1 c2 env1 m1 r} (h : Exec env m c1 (.done env1 m1))
    (hf : Frame n bases m m1) (k : Implements L n bases env1 m1 c2 r) :
    Implements L n bases env m (c1 ++ c2) r := by
  cases r with
  | error c => obtain ⟨m', x, f⟩ := k; exact ⟨m', h.append x, hf.trans f⟩
  | ok st => obtain ⟨e, m', x, a, b, f⟩ := k; exact ⟨e, m', h.append x, a, b, hf.trans f⟩

section
variable {L : Layout} {n : Nat} {bases : Nat → UInt64} (hn : n ≤ L.slots) (hs : Sep n bases)
include hn hs

mutual
theorem lowerStmt_correct (s : Stmt) (st : State) (env : Env) (m : Mem)
    (he : EnvRel L bases st env) (hm : MemRel n bases st m) (hw : s.wf n L.nVars = true) :
    Implements L n bases env m (lowerStmt L s) (s.exec st) := by
  match s with
  | .set x e =>
    simp only [Stmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    have h := lowerExpr_correct hn hm e L.tmp env (Nat.le_refl _) he hw.2
    simp only [Stmt.exec, lowerStmt]
    cases hr : e.eval st with
    | error c => rw [hr] at h; exact ⟨m, Exec.appendErr h, .rfl'⟩
    | ok v =>
      rw [hr] at h; obtain ⟨env1, x1, hv, g⟩ := h
      exact ⟨_, _, x1.append (.assign (eval_var hv) .nil), (he.agree g).setVar x v,
        ⟨hm.cell, hm.flag⟩, .rfl'⟩
  | .store a w e =>
    simp only [Stmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    have h := lowerExpr_correct hn hm e L.tmp env (Nat.le_refl _) he hw.2
    simp only [Stmt.exec, lowerStmt]
    cases hr : e.eval st with
    | error c => rw [hr] at h; exact ⟨m, Exec.appendErr h, .rfl'⟩
    | ok v =>
      rw [hr] at h; obtain ⟨env1, x1, hv, g⟩ := h
      have he1 := he.agree g
      have hw2 : 8 * w < 32768 := by have := hw.1.2; unfold maxWords at this; omega
      have hst := hm.store hs hw.1.1.1 hw.1.1.2 hw.1.2 v
      refine ⟨env1, _, x1.append (.store .nil), ⟨he1.base, he1.var, he1.ret⟩, ?_, ?_⟩
      · rw [signExt16_off hw2, he1.base a (by omega), hv]; exact hst.1
      · rw [signExt16_off hw2, he1.base a (by omega), hv]; exact hst.2
  | .require e code =>
    simp only [Stmt.wf, Bool.and_eq_true] at hw
    have h := lowerExpr_correct hn hm e L.tmp env (Nat.le_refl _) he hw.1
    simp only [Stmt.exec, lowerStmt]
    cases hr : e.eval st with
    | error c => rw [hr] at h; exact ⟨m, Exec.appendErr h, .rfl'⟩
    | ok v =>
      rw [hr] at h; obtain ⟨env1, x1, hv, g⟩ := h
      dsimp only
      split
      · rename_i h0; exact ⟨m, x1.append (.requireErr (hv.trans h0)), .rfl'⟩
      · rename_i h0
        exact ⟨env1, m, x1.append (.requireOk (by rwa [hv]) .nil), he.agree g, hm, .rfl'⟩
  | .ite c t e =>
    simp only [Stmt.wf, Bool.and_eq_true] at hw
    have h := lowerExpr_correct hn hm c L.tmp env (Nat.le_refl _) he hw.1.1
    simp only [Stmt.exec, lowerStmt]
    cases hr : c.eval st with
    | error c => rw [hr] at h; exact ⟨m, Exec.appendErr h, .rfl'⟩
    | ok v =>
      rw [hr] at h; obtain ⟨env1, x1, hv, g⟩ := h
      have he1 := he.agree g
      have ht := lowerStmts_correct t st env1 m he1 hm hw.1.2
      have hee := lowerStmts_correct e st env1 m he1 hm hw.2
      dsimp only
      have key : ∀ (b : List SolanaStmt) (r : Except UInt64 State),
          (if env1 L.tmp ≠ 0 then lowerStmts L t else lowerStmts L e) = b →
          Implements L n bases env1 m b r →
          Implements L n bases env m
            (lowerExpr L c L.tmp ++ [.ifElse L.tmp (lowerStmts L t) (lowerStmts L e)]) r := by
        intro b r hb hi
        apply Implements.seq x1 .rfl'
        cases r with
        | error c => obtain ⟨m', x, f⟩ := hi; exact ⟨m', .iteErr (by rw [hb]; exact x), f⟩
        | ok st' =>
          obtain ⟨e', m', x, a, b, f⟩ := hi
          exact ⟨e', m', .ite (by rw [hb]; exact x) .nil, a, b, f⟩
      split
      · rename_i h0; exact key _ _ (ite_eq_right (by simp [hv, h0])) hee
      · rename_i h0; exact key _ _ (ite_eq_left (by rwa [hv])) ht

theorem lowerStmts_correct (ss : List Stmt) (st : State) (env : Env) (m : Mem)
    (he : EnvRel L bases st env) (hm : MemRel n bases st m) (hw : wfList n L.nVars ss = true) :
    Implements L n bases env m (lowerStmts L ss) (execList st ss) := by
  match ss with
  | [] => exact ⟨env, m, .nil, he, hm, .rfl'⟩
  | s :: rest =>
    simp only [wfList, Bool.and_eq_true] at hw
    have h := lowerStmt_correct s st env m he hm hw.1
    simp only [execList, lowerStmts]
    cases hr : s.exec st with
    | error c => rw [hr] at h; obtain ⟨m', x, f⟩ := h; exact ⟨m', x.appendErr, f⟩
    | ok st1 =>
      rw [hr] at h; obtain ⟨env1, m1, x1, he1, hm1, f1⟩ := h
      exact .seq x1 f1 (lowerStmts_correct rest st1 env1 m1 he1 hm1 hw.2)
end
end

/-! ## The entry walk -/

theorem accSize_bounds {len : UInt64} (h : len ≤ maxDataLen) :
    stride ≤ (accSize len).toNat ∧ (accSize len).toNat < 2 ^ 24 := by
  have hl : len.toNat ≤ 10485760 := by simpa [UInt64.le_iff_toNat_le, maxDataLen] using h
  have h1 : (len + 10343).toNat = len.toNat + 10343 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have h2 : ((len + 10343) % 8).toNat = (len.toNat + 10343) % 8 := by
    rw [UInt64.toNat_mod, h1, show (8 : UInt64).toNat = 8 from rfl]
  have h3 : (accSize len).toNat = (len.toNat + 10343) - (len.toNat + 10343) % 8 := by
    unfold accSize
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1, h2]; omega), h1, h2]
  rw [h3]; unfold stride; exact ⟨by omega, by omega⟩

/-- Geometry established by a successful walk. -/
theorem walk_spec (m : Mem) (n : UInt64) : ∀ (k i : Nat) (cur : UInt64) (bs bases : Nat → UInt64),
    cur.toNat + k * 2 ^ 24 < 2 ^ 63 → walk m n k i cur bs = .ok bases →
    (∀ j, j < i → bases j = bs j) ∧ bases i = cur ∧
    (∀ j, i ≤ j → j < i + k → UInt64.ofNat j < n →
      (bases j).toNat + stride ≤ (bases (j + 1)).toNat) ∧
    (∀ j, i ≤ j → j < i + k → ¬ UInt64.ofNat j < n → bases (j + 1) = bases j) ∧
    (∀ j, i ≤ j → j ≤ i + k → (bases j).toNat < 2 ^ 63) := by
  intro k
  induction k with
  | zero =>
    intro i cur bs bases hc h
    simp only [walk, Except.ok.injEq] at h
    subst h
    refine ⟨fun j hj => by simp [show j ≠ i by omega], by simp, fun j _ _ => by omega,
      fun j _ _ => by omega, fun j h1 h2 => ?_⟩
    rw [show j = i by omega]; simp; omega
  | succ k ih =>
    intro i cur bs bases hc h
    simp only [walk] at h
    split at h
    · cases h
    · rename_i cur' hstep
      have hcur : cur'.toNat < cur.toNat + 2 ^ 24 + 1 ∧
          (UInt64.ofNat i < n → cur.toNat + stride ≤ cur'.toNat) ∧
          (¬ UInt64.ofNat i < n → cur' = cur) := by
        unfold walkStep at hstep
        split at hstep
        · rename_i hlt
          split at hstep
          · split at hstep
            · rename_i hle
              have hstep := Except.ok.inj hstep
              subst hstep
              have hb := accSize_bounds hle
              have := toNat_add_of_lt (a := cur) (b := accSize (load64 m (addr cur 80))) (by omega)
              refine ⟨by omega, fun _ => by omega, fun h => absurd hlt h⟩
            · cases hstep
          · cases hstep
        · rename_i hlt; have hstep := Except.ok.inj hstep; subst hstep
          exact ⟨by omega, fun h => absurd h hlt, fun _ => rfl⟩
      obtain ⟨p1, p2, p3, p4, p5⟩ := ih (i + 1) cur' _ bases (by omega) h
      have hbi : bases i = cur := by rw [p1 i (by omega)]; simp
      refine ⟨fun j hj => ?_, hbi, ?_, ?_, ?_⟩
      · rw [p1 j (by omega)]; simp [show j ≠ i by omega]
      · intro j h1 h2 h3
        rcases Nat.lt_or_eq_of_le h1 with h4 | h4
        · exact p3 j (by omega) (by omega) h3
        · subst h4; rw [hbi, p2]; exact hcur.2.1 h3
      · intro j h1 h2 h3
        rcases Nat.lt_or_eq_of_le h1 with h4 | h4
        · exact p4 j (by omega) (by omega) h3
        · subst h4; rw [hbi, p2]; exact hcur.2.2 h3
      · intro j h1 h2
        rcases Nat.lt_or_eq_of_le h1 with h4 | h4
        · exact p5 j (by omega) (by omega)
        · subst h4; rw [hbi]; omega

/-- Slots an entry-walk step may touch. -/
def WalkSlot (i j : Nat) : Prop := j = vCur ∨ j = vA ∨ j = vB ∨ j = vBase i

theorem bool_word_ne {p : Prop} [Decidable p] (h : p) : (if p then (1 : UInt64) else 0) ≠ 0 := by
  simp [h]
theorem bool_word_eq {p : Prop} [Decidable p] (h : ¬ p) : (if p then (1 : UInt64) else 0) = 0 := by
  simp [h]

theorem lowerWalkStep_correct (m : Mem) (n cur : UInt64) (i : Nat) (env : Env)
    (hc : env vCur = cur) (hN : env vN = n) :
    match walkStep m n i cur with
    | .ok cur' => ∃ env', Exec env m (lowerWalkStep i) (.done env' m) ∧ env' vCur = cur' ∧
        env' (vBase i) = cur ∧ ∀ j, ¬ WalkSlot i j → env' j = env j
    | .error c => Exec env m (lowerWalkStep i) (.err c m) := by
  have o0 : signExt16 (off 0) = UInt64.ofNat 0 := signExt16_off (by omega)
  have o80 : signExt16 (off 80) = UInt64.ofNat 80 := signExt16_off (by omega)
  have b0 : ∀ x, x < 6 → x ≠ vBase i := by intro x hx; simp only [vBase]; omega
  let e1 := updateEnv env (vBase i) cur
  have e1C : e1 vCur = cur := by simp only [e1]; rw [updateEnv_ne _ _ (b0 _ (by decide)), hc]
  have e1N : e1 vN = n := by simp only [e1]; rw [updateEnv_ne _ _ (b0 _ (by decide)), hN]
  let e2 := updateEnv e1 vA (if UInt64.ofNat i < n then 1 else 0)
  have e2C : e2 vCur = cur := by simp only [e2]; rw [updateEnv_ne _ _ (by decide), e1C]
  have x2 : (SolanaExpr.cmp .ult (.const (UInt64.ofNat i)) (.var vN)).eval e1 =
      some (if UInt64.ofNat i < n then 1 else 0) := by
    rw [eval_cmp .ult rfl (eval_var e1N)]; simp [CmpOp.evalU64]
  have start : ∀ r, Exec e2 m [.ifElse vA _ _] r → Exec env m (lowerWalkStep i) r :=
    fun r h => .assign (eval_var hc) (.assign x2 h)
  unfold walkStep
  by_cases h1 : UInt64.ofNat i < n
  · rw [ite_eq_left h1]
    have hA : e2 vA ≠ 0 := by simp only [e2, updateEnv_same]; exact bool_word_ne h1
    let t := load8 m (addr cur 0)
    let len := load64 m (addr cur 80)
    let e3 := updateEnv e2 vA t
    have e3C : e3 vCur = cur := by simp only [e3]; rw [updateEnv_ne _ _ (by decide), e2C]
    have l3 : updateEnv e2 vA (loadBytes m (e2 vCur + signExt16 (off 0)) .b1) = e3 := by
      rw [e2C, o0]; rfl
    let e4 := updateEnv e3 vA (if t = 255 then 1 else 0)
    have x4 : (SolanaExpr.cmp .eq (.var vA) (.const 255)).eval e3 = some (if t = 255 then 1 else 0) := by
      rw [eval_cmp .eq (eval_var (a := t) (by simp [e3])) rfl]; simp [CmpOp.evalU64]
    have e4C : e4 vCur = cur := by simp only [e4]; rw [updateEnv_ne _ _ (by decide), e3C]
    by_cases h2 : t = 255
    · rw [ite_eq_left h2]
      let e5 := updateEnv e4 vB len
      have l5 : updateEnv e4 vB (loadBytes m (e4 vCur + signExt16 (off 80)) .b8) = e5 := by
        rw [e4C, o80]; rfl
      have e5C : e5 vCur = cur := by simp only [e5]; rw [updateEnv_ne _ _ (by decide), e4C]
      let e6 := updateEnv e5 vA (if len ≤ maxDataLen then 1 else 0)
      have x6 : (SolanaExpr.cmp .ule (.var vB) (.const maxDataLen)).eval e5 =
          some (if len ≤ maxDataLen then 1 else 0) := by
        rw [eval_cmp .ule (eval_var (a := len) (by simp [e5])) rfl]; simp [CmpOp.evalU64]
      have e6C : e6 vCur = cur := by simp only [e6]; rw [updateEnv_ne _ _ (by decide), e5C]
      have e6B : e6 vB = len := by simp only [e6]; rw [updateEnv_ne _ _ (by decide)]; simp [e5]
      by_cases h3 : len ≤ maxDataLen
      · rw [ite_eq_left h3]
        let e7 := updateEnv e6 vB (len + 10343)
        have e7C : e7 vCur = cur := by simp only [e7]; rw [updateEnv_ne _ _ (by decide), e6C]
        have e7B : e7 vB = len + 10343 := by simp [e7]
        have x8 := eval_add (eval_var e7C) (eval_sub (eval_var e7B)
          (eval_mod (r := .const 8) (b := 8) (eval_var e7B) rfl (by decide)))
        refine ⟨updateEnv e7 vCur (cur + accSize len), start _ (.ite (by
          rw [ite_eq_left hA]
          refine .load (l3 ▸ .assign x4 (.requireOk ?_ (.load (l5 ▸ .assign x6 (.requireOk ?_
            (.assign (eval_add (eval_var e6B) rfl) (.assign x8 .nil)))))))
          · rw [updateEnv_same]; exact bool_word_ne h2
          · rw [updateEnv_same]; exact bool_word_ne h3) .nil), by simp [len], ?_, ?_⟩
        · have q : ∀ x, x < 6 → vBase i ≠ x := fun x hx => (b0 x hx).symm
          simp only [e7, e6, e5, e4, e3, e2, e1]
          rw [updateEnv_ne _ _ (q _ (by decide)), updateEnv_ne _ _ (q _ (by decide)),
            updateEnv_ne _ _ (q _ (by decide)), updateEnv_ne _ _ (q _ (by decide)),
            updateEnv_ne _ _ (q _ (by decide)), updateEnv_ne _ _ (q _ (by decide)),
            updateEnv_ne _ _ (q _ (by decide)), updateEnv_same]
        · intro j hj
          simp only [WalkSlot, not_or] at hj
          simp only [e7, e6, e5, e4, e3, e2, e1]
          rw [updateEnv_ne _ _ hj.1, updateEnv_ne _ _ hj.2.2.1, updateEnv_ne _ _ hj.2.1,
            updateEnv_ne _ _ hj.2.2.1, updateEnv_ne _ _ hj.2.1, updateEnv_ne _ _ hj.2.1,
            updateEnv_ne _ _ hj.2.1, updateEnv_ne _ _ hj.2.2.2]
      · rw [ite_eq_right h3]
        refine start _ (.iteErr (by
          rw [ite_eq_left hA]
          refine .load (l3 ▸ .assign x4 (.requireOk ?_ (.load (l5 ▸ .assign x6 (.requireErr ?_)))))
          · rw [updateEnv_same]; exact bool_word_ne h2
          · rw [updateEnv_same]; exact bool_word_eq h3))
    · rw [ite_eq_right h2]
      refine start _ (.iteErr (by
        rw [ite_eq_left hA]
        refine .load (l3 ▸ .assign x4 (.requireErr ?_))
        rw [updateEnv_same]; exact bool_word_eq h2))
  · rw [ite_eq_right h1]
    have hA : e2 vA = 0 := by simp only [e2, updateEnv_same]; exact bool_word_eq h1
    refine ⟨e2, start _ (.ite (by rw [ite_eq_right (by simp [hA])]; exact .nil) .nil), e2C, ?_, ?_⟩
    · simp only [e2, e1]; rw [updateEnv_ne _ _ (b0 _ (by decide)).symm, updateEnv_same]
    · intro j hj
      simp only [WalkSlot, not_or] at hj
      simp only [e2, e1]; rw [updateEnv_ne _ _ hj.2.1, updateEnv_ne _ _ hj.2.2.2]

theorem lowerWalk_correct (m : Mem) (n : UInt64) : ∀ (k i : Nat) (cur : UInt64)
    (bs : Nat → UInt64) (env : Env), env vCur = cur → env vN = n →
    (∀ j, j < i → env (vBase j) = bs j) →
    match walk m n k i cur bs with
    | .ok bases => ∃ env', Exec env m (lowerWalk k i) (.done env' m) ∧
        (∀ j, j ≤ i + k → env' (vBase j) = bases j) ∧ env' vCur = bases (i + k) ∧
        env' vPtr = env vPtr ∧ env' vRet = env vRet ∧ ∀ j, vBase (i + k) < j → env' j = env j
    | .error c => Exec env m (lowerWalk k i) (.err c m) := by
  intro k
  induction k with
  | zero =>
    intro i cur bs env hc hN hb
    simp only [walk, lowerWalk]
    refine ⟨_, .assign (eval_var hc) .nil, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases h : j = i
      · subst h; simp
      · rw [updateEnv_ne _ _ (by simp only [vBase]; omega), hb j (by omega)]; simp [h]
    · rw [updateEnv_ne _ _ (by simp only [vBase, vCur]; omega)]; simp [hc]
    · rw [updateEnv_ne _ _ (by simp only [vBase, vPtr]; omega)]
    · rw [updateEnv_ne _ _ (by simp only [vBase, vRet]; omega)]
    · intro j hj; rw [updateEnv_ne _ _ (by simp only [vBase] at *; omega)]
  | succ k ih =>
    intro i cur bs env hc hN hb
    have h1 := lowerWalkStep_correct m n cur i env hc hN
    simp only [walk, lowerWalk]
    cases hr : walkStep m n i cur with
    | error c => rw [hr] at h1; exact Exec.appendErr h1
    | ok cur' =>
      rw [hr] at h1; obtain ⟨env1, x1, hc1, hb1, hf1⟩ := h1
      have h2 := ih (i + 1) cur' (fun j => if j = i then cur else bs j) env1 hc1
        ((hf1 _ (by simp only [WalkSlot, vBase, vN, vCur, vA, vB]; omega)).trans hN) (by
          intro j hj
          by_cases h : j = i
          · subst h; simp [hb1]
          · rw [hf1 _ (by simp only [WalkSlot, vBase, vCur, vA, vB]; omega), hb j (by omega)]
            simp [h])
      dsimp only
      cases hw : walk m n k (i + 1) cur' (fun j => if j = i then cur else bs j) with
      | error c => rw [hw] at h2; exact x1.append h2
      | ok bases =>
        rw [hw] at h2
        obtain ⟨env2, x2, p1, p2, p3, p4, p5⟩ := h2
        rw [show i + 1 + k = i + (k + 1) by omega] at p1 p2 p5
        refine ⟨env2, x1.append x2, p1, p2, p3.trans ?_, p4.trans ?_, fun j hj => (p5 j hj).trans ?_⟩
        · exact hf1 _ (by simp only [WalkSlot, vBase, vPtr, vCur, vA, vB]; omega)
        · exact hf1 _ (by simp only [WalkSlot, vBase, vRet, vCur, vA, vB]; omega)
        · exact hf1 _ (by simp only [WalkSlot, vBase, vCur, vA, vB] at *; omega)

/-! ## Handlers, dispatch and the whole program -/

/-- What the caller observes: exit code `0` with the prescribed final accounts, or the error code. -/
def Realizes (env : Env) (m : Mem) (code : List SolanaStmt) : Except UInt64 Success → Prop
  | .ok s => ∃ env' m', Exec env m code (.done env' m') ∧ env' vRet = 0 ∧
      MemRel s.handler.nAccs s.bases s.post m' ∧ Frame s.handler.nAccs s.bases m m'
  | .error c => ∃ m', Exec env m code (.err c m')

theorem ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a < UInt64.ofNat b ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_of_lt ha, toNat_ofNat_of_lt hb]

/-- Facts available once the walk has finished. -/
structure Entered (L : Layout) (m : Mem) (ptr n ix : UInt64) (bases : Nat → UInt64) (env : Env) :
    Prop where
  slots : L.slots ≤ maxAccounts
  base  : ∀ a, a ≤ L.slots → env (vBase a) = bases a
  cur   : env vCur = ix
  ptrEq : env vPtr = ptr
  num   : load64 m (addr ptr 0) = n
  ret   : env vRet = 0
  zero  : ∀ x, x < L.nVars → env (L.var x) = 0
  ixEq  : ix = bases L.slots
  sep   : ∀ j, j < L.slots → UInt64.ofNat j < n →
    (bases j).toNat + stride ≤ (bases (j + 1)).toNat
  same  : ∀ j, j < L.slots → ¬ UInt64.ofNat j < n → bases (j + 1) = bases j
  top   : (bases L.slots).toNat < 2 ^ 63

theorem Entered.scratch {L m ptr n ix bases env} (h : Entered L m ptr n ix bases env) {i : Nat}
    (hi : i = vA ∨ i = vB ∨ i = vN) (v : UInt64) : Entered L m ptr n ix bases (updateEnv env i v) := by
  have hi : i = 4 ∨ i = 5 ∨ i = 2 := hi
  refine ⟨h.slots, fun a ha => ?_, ?_, ?_, h.num, ?_, fun x hx => ?_, h.ixEq, h.sep, h.same, h.top⟩
  · rw [updateEnv_ne _ _ (by simp only [vBase]; omega)]; exact h.base a ha
  · rw [updateEnv_ne _ _ (by simp only [vCur]; omega)]; exact h.cur
  · rw [updateEnv_ne _ _ (by simp only [vPtr]; omega)]; exact h.ptrEq
  · rw [updateEnv_ne _ _ (by simp only [vRet]; omega)]; exact h.ret
  · rw [updateEnv_ne _ _ (by simp only [Layout.var]; omega)]; exact h.zero x hx

theorem Entered.sepOf {L m ptr n ix bases env} (h : Entered L m ptr n ix bases env) {k : Nat}
    (hk : k ≤ L.slots) (hn : n = UInt64.ofNat k) : Sep k bases ∧ bases k = bases L.slots := by
  have hs := h.slots; simp only [maxAccounts] at hs
  have hsame : ∀ d, k + d ≤ L.slots → bases (k + d) = bases k := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc, h.same (k + d) (by omega) (by
        rw [hn, ofNat_lt_iff (by omega) (by omega)]; omega)]
      exact ih (by omega)
  have he : bases k = bases L.slots := by
    have := hsame (L.slots - k) (by omega)
    rw [show k + (L.slots - k) = L.slots by omega] at this; exact this.symm
  refine ⟨⟨fun a ha => h.sep a (by omega) (by rw [hn, ofNat_lt_iff (by omega) (by omega)]; exact ha), ?_⟩, he⟩
  rw [he]; have := h.top; simp only [stride]; omega

theorem lowerHandler_correct {L : Layout} {m : Mem} {ptr n ix : UInt64} {bases : Nat → UInt64}
    {env : Env} (h : Handler) (he : Entered L m ptr n ix bases env) (hw : h.wf = true)
    (ha : h.nAccs ≤ L.slots)
    (hmono : wfList h.nAccs h.nVars h.body = true → wfList h.nAccs L.nVars h.body = true) :
    Realizes env m (lowerHandler L h) (h.run m n ix bases) := by
  simp only [Handler.wf, Bool.and_eq_true] at hw
  have hbody := hmono hw.2
  unfold Handler.run lowerHandler
  have l0 : updateEnv env vN (loadBytes m (env vPtr + signExt16 (off 0)) .b8) =
      updateEnv env vN n := by
    rw [he.ptrEq, signExt16_off (by omega), ← he.num]; rfl
  have he := he.scratch (.inr (.inr rfl)) n
  generalize henv0 : updateEnv env vN n = env0 at he l0
  have hN : env0 vN = n := by rw [← henv0, updateEnv_same]
  have start : ∀ {code r}, Exec env0 m code r →
      Exec env m (.load .b8 vN vPtr (off 0) :: code) r := fun h => .load (l0 ▸ h)
  have x1 : (SolanaExpr.cmp .eq (.var vN) (.const (UInt64.ofNat h.nAccs))).eval env0 =
      some (if n = UInt64.ofNat h.nAccs then 1 else 0) := by
    rw [eval_cmp .eq (eval_var hN) rfl]; simp [CmpOp.evalU64]
  have he1 := he.scratch (.inr (.inl rfl)) (if n = UInt64.ofNat h.nAccs then 1 else 0)
  by_cases h1 : n = UInt64.ofNat h.nAccs
  · rw [ite_eq_left h1]
    have he2 := he1.scratch (.inr (.inl rfl)) (load64 m (addr ix 0))
    generalize henv1 : updateEnv env0 vB (if n = UInt64.ofNat h.nAccs then 1 else 0) = env1 at he1 he2
    have l2 : updateEnv env1 vB (loadBytes m (env1 vCur + signExt16 (off 0)) .b8) =
        updateEnv env1 vB (load64 m (addr ix 0)) := by
      rw [he1.cur, signExt16_off (by omega)]; rfl
    have r1 : env1 vB ≠ 0 := by rw [← henv1, updateEnv_same]; exact bool_word_ne h1
    generalize henv2 : updateEnv env1 vB (load64 m (addr ix 0)) = env2 at he2 l2
    have x3 : (SolanaExpr.cmp .eq (.var vB) (.const h.ixLen)).eval env2 =
        some (if load64 m (addr ix 0) = h.ixLen then 1 else 0) := by
      rw [eval_cmp .eq (eval_var (a := load64 m (addr ix 0)) (by rw [← henv2]; simp)) rfl]
      simp [CmpOp.evalU64]
    have he3 := he2.scratch (.inr (.inl rfl)) (if load64 m (addr ix 0) = h.ixLen then 1 else 0)
    by_cases h2 : load64 m (addr ix 0) = h.ixLen
    · rw [ite_eq_left h2]
      generalize henv3 : updateEnv env2 vB
        (if load64 m (addr ix 0) = h.ixLen then 1 else 0) = env3 at he3
      have r3 : env3 vB ≠ 0 := by rw [← henv3, updateEnv_same]; exact bool_word_ne h2
      have pre : ∀ r, Exec env3 m (lowerStmts L h.body ++ [.assign vRet (.const 0)]) r → Exec env m
          (.load .b8 vN vPtr (off 0) :: .assign vB (.cmp .eq (.var vN) (.const (UInt64.ofNat h.nAccs))) ::
            .require vB errKeys :: .load .b8 vB vCur (off 0) ::
            .assign vB (.cmp .eq (.var vB) (.const h.ixLen)) :: .require vB errIx ::
            (lowerStmts L h.body ++ [.assign vRet (.const 0)])) r := by
        intro r hr
        exact start <| .assign x1 (henv1 ▸ .requireOk r1 (.load (l2 ▸ .assign x3 (henv3 ▸ .requireOk r3 hr))))
      have hs := (he.sepOf ha h1).1
      have hb := lowerStmts_correct ha hs h.body (State.ofMem m bases) env3 m
        ⟨he3.base, he3.zero, he3.ret⟩ ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ hbody
      cases hr : execList (State.ofMem m bases) h.body with
      | error c => rw [hr] at hb; obtain ⟨m', x, _⟩ := hb; exact ⟨m', pre _ x.appendErr⟩
      | ok post =>
        rw [hr] at hb; obtain ⟨env', m', x, e, mm, f⟩ := hb
        exact ⟨_, m', pre _ (x.append (.assign rfl .nil)), by simp, mm, f⟩
    · rw [ite_eq_right h2]
      exact ⟨m, start <| .assign x1 (henv1 ▸ .requireOk r1 (.load (l2 ▸ .assign x3 (.requireErr (by
        rw [updateEnv_same]; exact bool_word_eq h2)))))⟩
  · rw [ite_eq_right h1]
    exact ⟨m, start <| .assign x1 (.requireErr (by rw [updateEnv_same]; exact bool_word_eq h1))⟩

/-- Handler side conditions relative to a layout. -/
def Fits (L : Layout) (h : Handler) : Prop :=
  h.wf = true ∧ h.nAccs ≤ L.slots ∧ h.nVars ≤ L.nVars

mutual
theorem Expr.wf_mono' {n nv nv' : Nat} (h : nv ≤ nv') (e : Expr) (hw : e.wf n nv = true) :
    e.wf n nv' = true := by
  match e with
  | .lit _ => rfl
  | .var x => simp only [Expr.wf, decide_eq_true_eq] at *; omega
  | .cell _ _ | .flag _ _ => exact hw
  | .arith _ a b | .rel _ a b | .and a b | .or a b =>
    simp only [Expr.wf, Bool.and_eq_true] at *
    exact ⟨Expr.wf_mono' h a hw.1, Expr.wf_mono' h b hw.2⟩
  | .not a => simp only [Expr.wf] at *; exact Expr.wf_mono' h a hw
  | .ite c a b =>
    simp only [Expr.wf, Bool.and_eq_true] at *
    exact ⟨⟨Expr.wf_mono' h c hw.1.1, Expr.wf_mono' h a hw.1.2⟩, Expr.wf_mono' h b hw.2⟩
end

mutual
theorem Stmt.wf_mono' {n nv nv' : Nat} (h : nv ≤ nv') (s : Stmt) (hw : s.wf n nv = true) :
    s.wf n nv' = true := by
  match s with
  | .set x e =>
    simp only [Stmt.wf, Bool.and_eq_true, decide_eq_true_eq] at *
    exact ⟨by omega, Expr.wf_mono' h e hw.2⟩
  | .store a w e =>
    simp only [Stmt.wf, Bool.and_eq_true] at *; exact ⟨hw.1, Expr.wf_mono' h e hw.2⟩
  | .require e c =>
    simp only [Stmt.wf, Bool.and_eq_true] at *; exact ⟨Expr.wf_mono' h e hw.1, hw.2⟩
  | .ite c t e =>
    simp only [Stmt.wf, Bool.and_eq_true] at *
    exact ⟨⟨Expr.wf_mono' h c hw.1.1, wfList_mono' h t hw.1.2⟩, wfList_mono' h e hw.2⟩

theorem wfList_mono' {n nv nv' : Nat} (h : nv ≤ nv') (ss : List Stmt)
    (hw : wfList n nv ss = true) : wfList n nv' ss = true := by
  match ss with
  | [] => rfl
  | s :: rest =>
    simp only [wfList, Bool.and_eq_true] at *
    exact ⟨Stmt.wf_mono' h s hw.1, wfList_mono' h rest hw.2⟩
end

theorem lowerDispatch_correct {L : Layout} {m : Mem} {ptr n ix : UInt64} {bases : Nat → UInt64} :
    ∀ (hs : List Handler) (env : Env), (∀ h ∈ hs, Fits L h) → Entered L m ptr n ix bases env →
      Realizes env m (lowerDispatch L hs) (dispatch hs m n ix bases) := by
  intro hs
  induction hs with
  | nil => intro env _ _; exact ⟨m, .fail⟩
  | cons h rest ih =>
    intro env hf he
    have hh := hf h (by simp)
    have l0 : updateEnv env vA (loadBytes m (env vCur + signExt16 (off 8)) .b8) =
        updateEnv env vA (load64 m (addr ix 8)) := by
      rw [he.cur, signExt16_off (by omega)]; rfl
    have he := he.scratch (.inl rfl) (load64 m (addr ix 8))
    generalize henv0 : updateEnv env vA (load64 m (addr ix 8)) = env0 at he l0
    have hA : env0 vA = load64 m (addr ix 8) := by rw [← henv0, updateEnv_same]
    have x1 : (SolanaExpr.cmp .eq (.var vA) (.const h.disc)).eval env0 =
        some (if load64 m (addr ix 8) = h.disc then 1 else 0) := by
      rw [eval_cmp .eq (eval_var hA) rfl]; simp [CmpOp.evalU64]
    have he1 := he.scratch (.inr (.inl rfl)) (if load64 m (addr ix 8) = h.disc then 1 else 0)
    unfold dispatch lowerDispatch
    have wrap : ∀ (b : List SolanaStmt) (env1 : Env) (r : Except UInt64 Success),
        (if env1 vB ≠ 0 then lowerHandler L h else lowerDispatch L rest) = b →
        Realizes env1 m b r → Realizes env1 m
          [.ifElse vB (lowerHandler L h) (lowerDispatch L rest)] r := by
      intro b env1 r hb hr
      cases r with
      | error c => obtain ⟨m', x⟩ := hr; exact ⟨m', .iteErr (by rw [hb]; exact x)⟩
      | ok s =>
        obtain ⟨e', m', x, a, b', f⟩ := hr
        exact ⟨e', m', .ite (by rw [hb]; exact x) .nil, a, b', f⟩
    have pre : ∀ (c : List SolanaStmt) (r : Except UInt64 Success),
        Realizes (updateEnv env0 vB (if load64 m (addr ix 8) = h.disc then 1 else 0)) m c r →
        Realizes env m (.load .b8 vA vCur (off 8) :: .assign vB (.cmp .eq (.var vA) (.const h.disc)) :: c) r := by
      intro c r hr
      cases r with
      | error c => obtain ⟨m', x⟩ := hr; exact ⟨m', .load (l0 ▸ .assign x1 x)⟩
      | ok s => obtain ⟨e', m', x, k⟩ := hr; exact ⟨e', m', .load (l0 ▸ .assign x1 x), k⟩
    apply pre
    by_cases h1 : load64 m (addr ix 8) = h.disc
    · rw [ite_eq_left h1] at he1 ⊢
      rw [ite_eq_left h1]
      exact wrap _ _ _ (ite_eq_left (by simp))
        (lowerHandler_correct h (by simpa using he1) hh.1 hh.2.1 (wfList_mono' hh.2.2 _))
    · rw [ite_eq_right h1] at he1 ⊢
      rw [ite_eq_right h1]
      exact wrap _ _ _ (ite_eq_right (by simp))
        (ih _ (fun h' hm => hf h' (by simp [hm])) (by simpa using he1))

theorem foldl_max_ge {α} (f : α → Nat) : ∀ (l : List α) (k : Nat),
    k ≤ l.foldl (fun k h => max k (f h)) k ∧
    ∀ h ∈ l, f h ≤ l.foldl (fun k h => max k (f h)) k := by
  intro l
  induction l with
  | nil => intro k; simp
  | cons a l ih =>
    intro k
    have h := ih (max k (f a))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, by omega, h.2⟩

/-- Input pointers for which addresses cannot wrap. The runtime always passes `0x400000000`. -/
def PtrOk (ptr : UInt64) : Prop := ptr.toNat < 2 ^ 40

/-- **Lowering correctness** at the level of structured target code. -/
theorem lowerEntry_correct (p : Program) (hw : p.wf = true) (m : Mem) (ptr : UInt64)
    (hp : PtrOk ptr) :
    Realizes (initLocalEnv 1 [ptr]) m (lowerEntry p) (p.run m ptr) := by
  simp only [Program.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  unfold PtrOk at hp
  have hslots : p.slots ≤ 16 := hw.1
  generalize henv0 : initLocalEnv 1 [ptr] = env0
  have e0 : env0 vPtr = ptr := by rw [← henv0]; rfl
  have ez : ∀ j, 0 < j → env0 j = 0 := by
    intro j hj; rw [← henv0]; simp [initLocalEnv, show ¬ j < 1 by omega]
  have o0 : signExt16 (off 0) = UInt64.ofNat 0 := signExt16_off (by omega)
  unfold Program.run lowerEntry
  dsimp only
  generalize hn : load64 m (addr ptr 0) = n
  let e1 := updateEnv env0 vN n
  have l1 : updateEnv env0 vN (loadBytes m (env0 vPtr + signExt16 (off 0)) .b8) = e1 := by
    rw [e0, o0]; show updateEnv env0 vN (load64 m (addr ptr 0)) = _; rw [hn]
  have x2 : (SolanaExpr.cmp .ule (.var vN) (.const (UInt64.ofNat p.slots))).eval e1 =
      some (if n ≤ UInt64.ofNat p.slots then 1 else 0) := by
    rw [eval_cmp .ule (eval_var (a := n) (by simp [e1])) rfl]; simp [CmpOp.evalU64]
  let e2 := updateEnv e1 vA (if n ≤ UInt64.ofNat p.slots then 1 else 0)
  by_cases h1 : n ≤ UInt64.ofNat p.slots
  · rw [ite_eq_left h1]
    have r2 : e2 vA ≠ 0 := by simp only [e2, updateEnv_same]; exact bool_word_ne h1
    have e2P : e2 vPtr = ptr := by
      simp only [e2, e1]; rw [updateEnv_ne _ _ (by decide), updateEnv_ne _ _ (by decide), e0]
    let e3 := updateEnv e2 vCur (addr ptr 8)
    have x3 : (SolanaExpr.binOp .add64 (.var vPtr) (.const 8)).eval e2 = some (addr ptr 8) :=
      eval_add (eval_var e2P) rfl
    have pre : ∀ r, Exec e3 m (lowerWalk p.slots 0 ++
        lowerDispatch (layoutOf p) p.handlers) r →
        Exec env0 m (.load .b8 vN vPtr (off 0) ::
          .assign vA (.cmp .ule (.var vN) (.const (UInt64.ofNat p.slots))) ::
          .require vA errKeys :: .assign vCur (.binOp .add64 (.var vPtr) (.const 8)) ::
          (lowerWalk p.slots 0 ++ lowerDispatch (layoutOf p) p.handlers)) r :=
      fun r hr => .load (l1 ▸ .assign x2 (.requireOk r2 (.assign x3 hr)))
    have e3P : e3 vPtr = ptr := by simp only [e3]; rw [updateEnv_ne _ _ (by decide), e2P]
    have e3z : ∀ j, j ≠ vPtr → j ≠ vN → j ≠ vA → j ≠ vCur → e3 j = 0 := by
      intro j a b c d
      simp only [e3, e2, e1]
      rw [updateEnv_ne _ _ d, updateEnv_ne _ _ c, updateEnv_ne _ _ b]
      exact ez j (by simp only [vPtr] at a; omega)
    have hwalk := lowerWalk_correct m n p.slots 0 (addr ptr 8) (fun _ => 0) e3 (by simp [e3])
      (by simp only [e3, e2, e1]
          rw [updateEnv_ne _ _ (by decide), updateEnv_ne _ _ (by decide), updateEnv_same])
      (fun j hj => by omega)
    cases hr : walk m n p.slots 0 (addr ptr 8) (fun _ => 0) with
    | error c => rw [hr] at hwalk; exact ⟨m, pre _ (Exec.appendErr hwalk)⟩
    | ok bases =>
      rw [hr] at hwalk
      obtain ⟨env4, x4, p1, p2, p3, p4, p5⟩ := hwalk
      have hcur : (addr ptr 8).toNat = ptr.toNat + 8 := addr_toNat (by omega)
      obtain ⟨_, _, q3, q4, q5⟩ := walk_spec m n p.slots 0 (addr ptr 8) _ bases (by omega) hr
      simp only [Nat.zero_add] at p1 p2 p5 q3 q4 q5
      have hent : Entered (layoutOf p) m ptr n (bases p.slots) bases env4 := by
        refine ⟨hw.1, p1, p2, p3.trans e3P, hn, ?_, ?_, rfl, fun j hj => q3 j (by omega) hj,
          fun j hj => q4 j (by omega) hj, q5 p.slots (by omega) (by omega)⟩
        · rw [p4]; exact e3z _ (by decide) (by decide) (by decide) (by decide)
        · intro x hx
          rw [p5 _ (by simp only [vBase, Layout.var, layoutOf]; omega)]
          apply e3z <;> simp only [Layout.var, vPtr, vN, vA, vCur] <;> omega
      have hd := lowerDispatch_correct (L := layoutOf p) p.handlers env4
        (fun h hh => ⟨hw.2 h hh, (foldl_max_ge Handler.nAccs p.handlers 0).2 h hh,
          (foldl_max_ge Handler.nVars p.handlers 0).2 h hh⟩) hent
      dsimp only
      cases hdr : dispatch p.handlers m n (bases p.slots) bases with
      | error c => rw [hdr] at hd; obtain ⟨m', x⟩ := hd; exact ⟨m', pre _ (x4.append x)⟩
      | ok s =>
        rw [hdr] at hd; obtain ⟨e', m', x, k⟩ := hd; exact ⟨e', m', pre _ (x4.append x), k⟩
  · rw [ite_eq_right h1]
    exact ⟨m, .load (l1 ▸ .assign x2 (.requireErr (by
      rw [updateEnv_same]; exact bool_word_eq h1)))⟩

/-- Exit code of a run: `0` exactly for success. -/
def exitCode : Except UInt64 Success → UInt64
  | .ok _ => 0
  | .error c => c

/-- The account state after a successful run is the one the source semantics computed, and
    nothing outside the accounts changed. (On failure the runtime discards all writes.) -/
def FinalMem (m m' : Mem) : Except UInt64 Success → Prop
  | .ok s => MemRel s.handler.nAccs s.bases s.post m' ∧ Frame s.handler.nAccs s.bases m m'
  | .error _ => True

/-- **Lowering correctness** against lean-svm's executable semantics of the target language. -/
theorem lowerProgram_correct (p : Program) (hw : p.wf = true) (ptr : UInt64) (hp : PtrOk ptr)
    (s0 : SvmState) :
    ∃ fuel m', evalSolanaProg (lowerProgram p) fuel ptr s0 =
        some (exitCode (p.run s0.mem ptr), SvmState.ofMemMeta m' s0.toMeta) ∧
      FinalMem s0.mem m' (p.run s0.mem ptr) := by
  have h := lowerEntry_correct p hw s0.mem ptr hp
  have fin : ∀ r, Exec (initLocalEnv 1 [ptr]) s0.mem (lowerEntry p) r →
      ∃ fuel, evalSolanaStmts [] fuel (initLocalEnv 1 [ptr]) (lowerEntry p) s0 =
        Exec.toStep s0.toMeta r := fun r hr => by
    have := hr.sound s0.toMeta; rwa [SvmState.ofMemMeta_toMeta] at this
  cases hr : p.run s0.mem ptr with
  | error c =>
    rw [hr] at h; obtain ⟨m', x⟩ := h
    obtain ⟨fuel, hf⟩ := fin _ x
    refine ⟨fuel, m', ?_, trivial⟩
    simp only [evalSolanaProg, evalSolanaFunc, lowerProgram, hf, Exec.toStep, exitCode]
  | ok s =>
    rw [hr] at h; obtain ⟨env', m', x, h0, k⟩ := h
    obtain ⟨fuel, hf⟩ := fin _ x
    refine ⟨fuel, m', ?_, k⟩
    simp only [evalSolanaProg, evalSolanaFunc, lowerProgram, hf, Exec.toStep, exitCode, h0]

/-! ## Success and failure are distinguishable -/

theorem ArithOp.eval_err {op a b c} (h : ArithOp.eval op a b = .error c) : c = errArith := by
  cases op <;> simp only [ArithOp.eval] at h <;> split at h <;> cases h <;> rfl

theorem Expr.eval_err {st : State} : ∀ {e : Expr} {c}, e.eval st = .error c → c = errArith := by
  intro e
  induction e with
  | lit | var | cell | flag => intro c h; cases h
  | arith op a b iha ihb =>
    intro c h; simp only [Expr.eval] at h
    split at h
    · rename_i h'; cases h; exact iha h'
    · split at h
      · rename_i h'; cases h; exact ihb h'
      · exact ArithOp.eval_err h
  | rel op a b iha ihb =>
    intro c h; simp only [Expr.eval] at h
    split at h
    · rename_i h'; cases h; exact iha h'
    · split at h
      · rename_i h'; cases h; exact ihb h'
      · cases h
  | not a iha =>
    intro c h; simp only [Expr.eval] at h
    split at h
    · rename_i h'; cases h; exact iha h'
    · cases h
  | and a b iha ihb | or a b iha ihb =>
    intro c h; simp only [Expr.eval] at h
    split at h
    · rename_i h'; cases h; exact iha h'
    · split at h <;> first | cases h; done | exact ihb h
  | ite c a b ihc iha ihb =>
    intro c h; simp only [Expr.eval] at h
    split at h
    · rename_i h'; cases h; exact ihc h'
    · split at h
      · exact ihb h
      · exact iha h

theorem errArith_ne : errArith ≠ 0 := by decide

mutual
theorem Stmt.exec_err {n nv} (s : Stmt) (st : State) (c : UInt64) (hw : s.wf n nv = true)
    (h : s.exec st = .error c) : c ≠ 0 := by
  match s with
  | .set _ _ | .store _ _ _ =>
    simp only [Stmt.exec] at h
    split at h
    · rename_i h'; cases h; rw [Expr.eval_err h']; exact errArith_ne
    · cases h
  | .require _ code =>
    simp only [Stmt.wf, Bool.and_eq_true, bne_iff_ne] at hw
    simp only [Stmt.exec] at h
    split at h
    · rename_i h'; cases h; rw [Expr.eval_err h']; exact errArith_ne
    · split at h
      · cases h; exact hw.2
      · cases h
  | .ite _ t e =>
    simp only [Stmt.wf, Bool.and_eq_true] at hw
    simp only [Stmt.exec] at h
    split at h
    · rename_i h'; cases h; rw [Expr.eval_err h']; exact errArith_ne
    · split at h
      · exact execList_err e st c hw.2 h
      · exact execList_err t st c hw.1.2 h

theorem execList_err {n nv} (ss : List Stmt) (st : State) (c : UInt64)
    (hw : wfList n nv ss = true) (h : execList st ss = .error c) : c ≠ 0 := by
  match ss with
  | [] => cases h
  | s :: rest =>
    simp only [wfList, Bool.and_eq_true] at hw
    simp only [execList] at h
    split at h
    · rename_i h'; cases h; exact Stmt.exec_err s st _ hw.1 h'
    · exact execList_err rest _ c hw.2 h
end

theorem walk_err {m n} : ∀ {k i cur bs c}, walk m n k i cur bs = .error c → c ≠ 0 := by
  intro k
  induction k with
  | zero => intro i cur bs c h; cases h
  | succ k ih =>
    intro i cur bs c h
    simp only [walk] at h
    split at h
    · rename_i h'; cases h
      unfold walkStep at h'
      split at h'
      · split at h'
        · split at h' <;> cases h'; decide
        · cases h'; decide
      · cases h'
    · exact ih h

/-- A program never reports success for a failed run. -/
theorem run_error_ne_zero (p : Program) (hw : p.wf = true) {m ptr c}
    (h : p.run m ptr = .error c) : c ≠ 0 := by
  simp only [Program.wf, Bool.and_eq_true, List.all_eq_true] at hw
  unfold Program.run at h
  dsimp only at h
  split at h
  · split at h
    · rename_i h'; cases h; exact walk_err h'
    · have key : ∀ (hs : List Handler), (∀ x ∈ hs, x.wf = true) → ∀ {n ix bases c},
          dispatch hs m n ix bases = .error c → c ≠ 0 := by
        intro hs
        induction hs with
        | nil => intro _ n ix bases c h; cases h; decide
        | cons x rest ih =>
          intro hx n ix bases c h
          unfold dispatch at h
          split at h
          · unfold Handler.run at h
            split at h
            · split at h
              · split at h
                · rename_i h'; cases h
                  have hwx := hx x (by simp)
                  simp only [Handler.wf, Bool.and_eq_true] at hwx
                  exact execList_err _ _ _ hwx.2 h'
                · cases h
              · cases h; decide
            · cases h; decide
          · exact ih (fun y hy => hx y (by simp [hy])) h
      exact key _ hw.2 h
  · cases h; decide

theorem exitCode_eq_zero_iff (p : Program) (hw : p.wf = true) (m : Mem) (ptr : UInt64) :
    exitCode (p.run m ptr) = 0 ↔ ∃ s, p.run m ptr = .ok s := by
  cases h : p.run m ptr with
  | ok s => simp [exitCode]
  | error c => simp [exitCode, run_error_ne_zero p hw h]

end CrustSVM
