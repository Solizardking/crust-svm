import CrustSVM.Exec

/-! # Correctness of expression lowering -/

namespace CrustSVM

open CrustSVM.Core CrustSVM.Lower
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs CrustSVM.SolanaIR

/-! ## Word-level facts -/

theorem toNat_add_of_lt {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_ofNat_of_lt {k : Nat} (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem addr_toNat {b : UInt64} {k : Nat} (h : b.toNat + k < 2 ^ 64) :
    (addr b k).toNat = b.toNat + k := by
  have hk : (UInt64.ofNat k).toNat = k := toNat_ofNat_of_lt (by omega)
  rw [addr, toNat_add_of_lt (by omega), hk]

theorem signExt16_off {k : Nat} (h : k < 32768) : signExt16 (off k) = UInt64.ofNat k := by
  have h1 : (off k).toInt = (k : Int) := by
    unfold off
    rw [Int16.toInt_ofNat']
    simp only [Int.bmod_def, show Int16.size = 65536 from rfl]; omega
  unfold signExt16
  rw [h1]
  rfl

theorem ovf_check (a b : UInt64) : (a ≤ a + b) ↔ a.toNat + b.toNat < 2 ^ 64 := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
  have := a.toNat_lt; have := b.toNat_lt; omega

theorem mul_check (a b : UInt64) (ha : a ≠ 0) :
    ((a * b) / a = b) ↔ a.toNat * b.toNat < 2 ^ 64 := by
  have ha' : 0 < a.toNat := by
    rcases Nat.eq_zero_or_pos a.toNat with h | h
    · exact absurd (UInt64.toNat_inj.mp (by simpa using h)) ha
    · exact h
  constructor
  · intro h
    have h := congrArg UInt64.toNat h
    rw [UInt64.toNat_div, UInt64.toNat_mul] at h
    have h2 : a.toNat * b.toNat ≤ (a.toNat * b.toNat) % 2 ^ 64 := by
      conv => lhs; rw [← h]
      exact Nat.mul_div_le _ _
    exact Nat.lt_of_le_of_lt h2 (Nat.mod_lt _ (by decide))
  · intro h
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ ha']

/-! ## Evaluating target operators -/

section
variable {env : Env} {l r : SolanaExpr} {a b : UInt64}

theorem eval_add (hl : l.eval env = some a) (hr : r.eval env = some b) :
    (SolanaExpr.binOp .add64 l r).eval env = some (a + b) := by
  simp only [SolanaExpr.eval, hl, hr]; rfl
theorem eval_sub (hl : l.eval env = some a) (hr : r.eval env = some b) :
    (SolanaExpr.binOp .sub64 l r).eval env = some (a - b) := by
  simp only [SolanaExpr.eval, hl, hr]; rfl
theorem eval_mul (hl : l.eval env = some a) (hr : r.eval env = some b) :
    (SolanaExpr.binOp .mul64 l r).eval env = some (a * b) := by
  simp only [SolanaExpr.eval, hl, hr]; rfl
theorem eval_div (hl : l.eval env = some a) (hr : r.eval env = some b) (h : b ≠ 0) :
    (SolanaExpr.binOp .div64 l r).eval env = some (a / b) := by
  have hb : (b == 0) = false := by simpa using h
  simp only [SolanaExpr.eval, hl, hr, hb]
  show some (if b == 0 then 0 else a / b) = _
  rw [hb]; rfl
theorem eval_mod (hl : l.eval env = some a) (hr : r.eval env = some b) (h : b ≠ 0) :
    (SolanaExpr.binOp .mod64 l r).eval env = some (a % b) := by
  have hb : (b == 0) = false := by simpa using h
  simp only [SolanaExpr.eval, hl, hr, hb]
  show some (if b == 0 then 0 else a % b) = _
  rw [hb]; rfl
theorem eval_cmp (op : CmpOp) (hl : l.eval env = some a) (hr : r.eval env = some b) :
    (SolanaExpr.cmp op l r).eval env = some (if op.evalU64 a b then 1 else 0) := by
  simp only [SolanaExpr.eval, hl, hr]
end

theorem eval_var {env : Env} {i : Nat} {a : UInt64} (h : env i = a) :
    (SolanaExpr.var i).eval env = some a := by rw [SolanaExpr.eval, h]

/-! ## Relating target environments and memory to source states -/

/-- Slots that survive the whole body: bases, locals, and the zero return slot. -/
structure EnvRel (L : Layout) (bases : Nat → UInt64) (st : State) (env : Env) : Prop where
  base : ∀ a, a ≤ L.slots → env (vBase a) = bases a
  var  : ∀ x, x < L.nVars → env (L.var x) = st.vars x
  ret  : env vRet = 0

/-- Memory holds the source cells and flags of `n` accounts and the instruction data. -/
structure MemRel (n : Nat) (bases : Nat → UInt64) (st : State) (m : Mem) : Prop where
  cell : ∀ a w, a ≤ n → w < maxWords → load64 m (addr (bases a) (8 * w)) = st.cells a w
  flag : ∀ a k, a < n → k < 8 → load8 m (addr (bases a) k) = st.flags a k

/-- `env'` agrees with `env` below slot `t`. -/
def AgreeBelow (t : Nat) (env env' : Env) : Prop := ∀ i, i < t → env' i = env i

theorem AgreeBelow.rfl' {t env} : AgreeBelow t env env := fun _ _ => rfl
theorem AgreeBelow.trans {t e1 e2 e3} (h : AgreeBelow t e1 e2) (k : AgreeBelow t e2 e3) :
    AgreeBelow t e1 e3 := fun i hi => (k i hi).trans (h i hi)
theorem AgreeBelow.weaken {t t' e1 e2} (h : AgreeBelow t' e1 e2) (ht : t ≤ t') :
    AgreeBelow t e1 e2 := fun i hi => h i (Nat.lt_of_lt_of_le hi ht)
theorem AgreeBelow.update {t i env v} (h : t ≤ i) : AgreeBelow t env (updateEnv env i v) := by
  intro j hj; simp [updateEnv, show j ≠ i by omega]

theorem EnvRel.agree {L bases st env env'} (h : EnvRel L bases st env)
    (ha : AgreeBelow L.tmp env env') : EnvRel L bases st env' where
  base a h1 := by rw [ha _ (by simp only [vBase, Layout.tmp]; omega)]; exact h.base a h1
  var x h1 := by rw [ha _ (by simp only [Layout.var, Layout.tmp]; omega)]; exact h.var x h1
  ret := by rw [ha _ (by simp only [vRet, Layout.tmp]; omega)]; exact h.ret

@[simp] theorem updateEnv_same (env : Env) (i : Nat) (v : UInt64) : updateEnv env i v i = v := by
  simp [updateEnv]
theorem updateEnv_ne (env : Env) {i j : Nat} (v : UInt64) (h : j ≠ i) :
    updateEnv env i v j = env j := by simp [updateEnv, h]

/-- What a code fragment computing into slot `t` must do. -/
def Computes (t : Nat) (env : Env) (m : Mem) (code : List SolanaStmt) :
    Except UInt64 UInt64 → Prop
  | .ok v => ∃ env', Exec env m code (.done env' m) ∧ env' t = v ∧ AgreeBelow t env env'
  | .error c => Exec env m code (.err c m)

/-! ## Arithmetic -/

theorem lowerArith_correct (op : ArithOp) (t : Nat) (env : Env) (m : Mem) (r : SolanaExpr)
    (a b : UInt64) (ha : env t = a)
    (hr : ∀ env', (∀ i, i ≠ t → i ≠ t + 2 → i ≠ t + 3 → env' i = env i) → r.eval env' = some b) :
    Computes t env m (lowerArith t r op) (op.eval a b) := by
  have hb := hr env (fun _ _ _ _ => rfl)
  cases op with
  | add =>
    simp only [ArithOp.eval, lowerArith]
    have hc : (if (CmpOp.ule).evalU64 a (a + b) then (1 : UInt64) else 0) =
        if a.toNat + b.toNat < 2 ^ 64 then 1 else 0 := by
      simp only [CmpOp.evalU64, decide_eq_true_eq, ovf_check]
    split
    · rename_i h
      refine ⟨_, .assign (v := a + b) (eval_add (eval_var ha) hb)
        (.assign (v := 1) (by
          simp only [SolanaExpr.eval, updateEnv_ne _ _ (show t ≠ t + 2 by omega), updateEnv_same, ha, hc, ite_eq_left h])
        (.requireOk (by simp) (.assign rfl .nil))), ?_, ?_⟩
      · simp [updateEnv]
      · intro i hi; simp [updateEnv, show i ≠ t by omega, show i ≠ t + 1 by omega, show i ≠ t + 2 by omega]
    · rename_i h
      exact .assign (v := a + b) (eval_add (eval_var ha) hb)
        (.assign (v := 0) (by
          simp only [SolanaExpr.eval, updateEnv_ne _ _ (show t ≠ t + 2 by omega), updateEnv_same, ha, hc, ite_eq_right h])
        (.requireErr (by simp)))
  | sub =>
    simp only [ArithOp.eval, lowerArith]
    have hc : (if (CmpOp.ule).evalU64 b a then (1 : UInt64) else 0) =
        if b.toNat ≤ a.toNat then 1 else 0 := by
      simp only [CmpOp.evalU64, decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split
    · rename_i h
      refine ⟨_, .assign (v := 1) (by rw [eval_cmp .ule hb (eval_var ha), hc, ite_eq_left h])
        (.requireOk (by simp) (.assign (v := a - b) (eval_sub (eval_var (by simp [updateEnv, ha])) (hr _ (fun i _ h2 _ => by simp [updateEnv, h2]))) .nil)), ?_, ?_⟩
      · simp
      · intro i hi; simp [updateEnv, show i ≠ t by omega, show i ≠ t + 2 by omega]
    · rename_i h
      exact .assign (v := 0) (by rw [eval_cmp .ule hb (eval_var ha), hc, ite_eq_right h]) (.requireErr (by simp))
  | mul =>
    simp only [ArithOp.eval, lowerArith]
    have h1 : (SolanaExpr.binOp .mul64 (.var t) r).eval env = some (a * b) :=
      eval_mul (eval_var ha) hb
    by_cases h0 : a = 0
    · subst h0
      rw [ite_eq_left (by simp)]
      refine ⟨_, .assign h1 (.ite (env1 := updateEnv env (t + 2) (0 * b)) (m1 := m)
        (by rw [ite_eq_right (by simp [updateEnv, ha])]; exact .nil) (.assign rfl .nil)), ?_, ?_⟩
      · simp [updateEnv]
      · intro i hi; simp [updateEnv, show i ≠ t by omega, show i ≠ t + 2 by omega]
    · have h2 : (SolanaExpr.cmp .eq (.binOp .div64 (.var (t + 2)) (.var t)) r).eval
          (updateEnv env (t + 2) (a * b)) = some (if a.toNat * b.toNat < 2 ^ 64 then 1 else 0) := by
        simp only [← mul_check a b h0]
        rw [eval_cmp .eq (eval_div (a := a * b) (b := a) (eval_var (by simp [updateEnv]))
          (eval_var (by simp [updateEnv, ha])) h0) (hr _ (fun i _ h2 _ => by simp [updateEnv, h2]))]
        simp [CmpOp.evalU64]
      split
      · rename_i h
        rw [ite_eq_left h] at h2
        refine ⟨_, .assign h1 (.ite (by
          rw [ite_eq_left (by simpa [updateEnv, ha] using h0)]
          exact .assign h2 (.requireOk (by simp) .nil)) (.assign rfl .nil)), ?_, ?_⟩
        · simp [updateEnv]
        · intro i hi; simp [updateEnv, show i ≠ t by omega, show i ≠ t + 2 by omega, show i ≠ t + 3 by omega]
      · rename_i h
        rw [ite_eq_right h] at h2
        exact .assign h1 (.iteErr (by
          rw [ite_eq_left (by simpa [updateEnv, ha] using h0)]
          exact .assign h2 (.requireErr (by simp))))
  | div =>
    simp only [ArithOp.eval, lowerArith]
    have hc : (SolanaExpr.cmp .ne r (.const 0)).eval env = some (if b = 0 then 0 else 1) := by
      rw [eval_cmp .ne hb rfl]; by_cases h : b = 0 <;> simp [CmpOp.evalU64, h]
    split
    · rename_i h; exact .assign hc (.requireErr (by simp [h]))
    · rename_i h
      refine ⟨_, .assign hc (.requireOk (by simp [h]) (.assign (v := a / b)
        (eval_div (eval_var (by simp [updateEnv, ha])) (hr _ (fun i _ h2 _ => by simp [updateEnv, h2])) h)
        .nil)), by simp, ?_⟩
      intro i hi; simp [updateEnv, show i ≠ t by omega, show i ≠ t + 2 by omega]
  | mod =>
    simp only [ArithOp.eval, lowerArith]
    have hc : (SolanaExpr.cmp .ne r (.const 0)).eval env = some (if b = 0 then 0 else 1) := by
      rw [eval_cmp .ne hb rfl]; by_cases h : b = 0 <;> simp [CmpOp.evalU64, h]
    split
    · rename_i h; exact .assign hc (.requireErr (by simp [h]))
    · rename_i h
      refine ⟨_, .assign hc (.requireOk (by simp [h]) (.assign (v := a % b)
        (eval_mod (eval_var (by simp [updateEnv, ha])) (hr _ (fun i _ h2 _ => by simp [updateEnv, h2])) h)
        .nil)), by simp, ?_⟩
      intro i hi; simp [updateEnv, show i ≠ t by omega, show i ≠ t + 2 by omega]

theorem relOp_correct (op : RelOp) (a b : UInt64) : (relOp op).evalU64 a b = op.holds a b := by
  cases op <;> rfl

/-! ## Expressions -/

theorem operand_correct {L : Layout} {n : Nat} {st : State} {b : Expr} {r : SolanaExpr}
    (h : operand L b = some r) (hw : b.wf n L.nVars = true) :
    ∃ y, b.eval st = .ok y ∧ ∀ (bases : Nat → UInt64) (env env' : Env), EnvRel L bases st env →
      AgreeBelow L.tmp env env' → r.eval env' = some y := by
  cases b with
  | lit v => cases h; exact ⟨v, rfl, fun _ _ _ _ _ => rfl⟩
  | var x =>
    cases h
    simp only [Expr.wf, decide_eq_true_eq] at hw
    exact ⟨_, rfl, fun _ _ _ he ha => eval_var ((he.agree ha).var x hw)⟩
  | _ => cases h

/-- **Expression lowering is correct**: values, short-circuiting and trap codes all agree. -/
theorem lowerExpr_correct {L : Layout} {n : Nat} {bases : Nat → UInt64} {st : State} {m : Mem}
    (hn : n ≤ L.slots) (hm : MemRel n bases st m) (e : Expr) :
    ∀ (t : Nat) (env : Env), L.tmp ≤ t → EnvRel L bases st env → e.wf n L.nVars = true →
      Computes t env m (lowerExpr L e t) (e.eval st) := by
  induction e with
  | lit v => intro t env _ _ _; exact ⟨_, .assign rfl .nil, by simp, .update (Nat.le_refl t)⟩
  | var x =>
    intro t env _ he hw
    simp only [Expr.wf, decide_eq_true_eq] at hw
    exact ⟨_, .assign rfl .nil, by simp [he.var x hw], .update (Nat.le_refl t)⟩
  | cell a w =>
    intro t env _ he hw
    simp only [Expr.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hw2 : 8 * w < 32768 := by have := hw.2; unfold maxWords at this; omega
    refine ⟨_, .load .nil, ?_, .update (Nat.le_refl t)⟩
    rw [updateEnv_same, signExt16_off hw2, he.base a (by omega)]
    exact hm.cell a w hw.1 hw.2
  | flag a k =>
    intro t env _ he hw
    simp only [Expr.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨_, .load .nil, ?_, .update (Nat.le_refl t)⟩
    rw [updateEnv_same, signExt16_off (by omega), he.base a (by omega)]
    exact hm.flag a k hw.1 hw.2
  | arith op a b iha ihb =>
    intro t env ht he hw
    simp only [Expr.wf, Bool.and_eq_true] at hw
    have ha := iha t env ht he hw.1
    simp only [Expr.eval, lowerExpr]
    cases hop : operand L b with
    | some r =>
      dsimp only
      obtain ⟨y, hy, hr⟩ := operand_correct (st := st) hop hw.2
      rw [hy]
      cases hea : a.eval st with
      | error c => rw [hea] at ha; exact ha.appendErr
      | ok x =>
        rw [hea] at ha
        obtain ⟨env1, x1, hx, g1⟩ := ha
        have he1 := he.agree (g1.weaken ht)
        have hc := lowerArith_correct op t env1 m r x y hx (fun env' h => hr bases env1 env' he1
          (fun i hi => h i (by omega) (by omega) (by omega)))
        dsimp only
        cases hv : op.eval x y with
        | error c => rw [hv] at hc; exact x1.append hc
        | ok v =>
          rw [hv] at hc
          obtain ⟨env3, x3, hv, g3⟩ := hc
          exact ⟨env3, x1.append x3, hv, g1.trans g3⟩
    | none =>
    dsimp only
    cases hea : a.eval st with
    | error c => rw [hea] at ha; exact ha.appendErr
    | ok x =>
      rw [hea] at ha
      obtain ⟨env1, x1, hx, g1⟩ := ha
      have hb := ihb (t + 1) env1 (by omega) (he.agree (g1.weaken ht)) hw.2
      cases heb : b.eval st with
      | error c => rw [heb] at hb; exact x1.append (Exec.appendErr hb)
      | ok y =>
        rw [heb] at hb
        obtain ⟨env2, x2, hy, g2⟩ := hb
        have hx2 : env2 t = x := (g2 t (by omega)).trans hx
        have hc := lowerArith_correct op t env2 m (.var (t + 1)) x y hx2 (fun env' h =>
          eval_var ((h _ (by omega) (by omega) (by omega)).trans hy))
        cases hr : op.eval x y with
        | error c => rw [hr] at hc; simp only [hr]; exact x1.append (x2.append hc)
        | ok v =>
          rw [hr] at hc; simp only [hr]
          obtain ⟨env3, x3, hv, g3⟩ := hc
          exact ⟨env3, x1.append (x2.append x3), hv, (g1.trans (g2.weaken (by omega))).trans g3⟩
  | rel op a b iha ihb =>
    intro t env ht he hw
    simp only [Expr.wf, Bool.and_eq_true] at hw
    have ha := iha t env ht he hw.1
    simp only [Expr.eval, lowerExpr]
    cases hop : operand L b with
    | some r =>
      dsimp only
      obtain ⟨y, hy, hr⟩ := operand_correct (st := st) hop hw.2
      rw [hy]
      cases hea : a.eval st with
      | error c => rw [hea] at ha; exact ha.appendErr
      | ok x =>
        rw [hea] at ha
        obtain ⟨env1, x1, hx, g1⟩ := ha
        have he1 := he.agree (g1.weaken ht)
        exact ⟨_, x1.append (.assign (v := ofBool (op.holds x y)) (by
            rw [eval_cmp _ (eval_var hx) (hr bases env1 env1 he1 .rfl'), relOp_correct]; rfl) .nil),
          by simp, g1.trans (.update (Nat.le_refl t))⟩
    | none =>
    dsimp only
    cases hea : a.eval st with
    | error c => rw [hea] at ha; exact ha.appendErr
    | ok x =>
      rw [hea] at ha
      obtain ⟨env1, x1, hx, g1⟩ := ha
      have hb := ihb (t + 1) env1 (by omega) (he.agree (g1.weaken ht)) hw.2
      cases heb : b.eval st with
      | error c => rw [heb] at hb; exact x1.append (Exec.appendErr hb)
      | ok y =>
        rw [heb] at hb
        obtain ⟨env2, x2, hy, g2⟩ := hb
        have hx2 : env2 t = x := (g2 t (by omega)).trans hx
        exact ⟨_, x1.append (x2.append (.assign (v := ofBool (op.holds x y)) (by
            simp only [SolanaExpr.eval, hx2, hy, relOp_correct]; rfl) .nil)),
          by simp, (g1.trans (g2.weaken (by omega))).trans (.update (Nat.le_refl t))⟩
  | not a iha =>
    intro t env ht he hw
    have ha := iha t env ht he hw
    simp only [Expr.eval, lowerExpr]
    cases hea : a.eval st with
    | error c => rw [hea] at ha; exact ha.appendErr
    | ok x =>
      rw [hea] at ha
      obtain ⟨env1, x1, hx, g1⟩ := ha
      exact ⟨_, x1.append (.assign (v := ofBool (x == 0)) (by
        simp only [SolanaExpr.eval, hx, CmpOp.evalU64]; rfl) .nil), by simp,
        g1.trans (.update (Nat.le_refl t))⟩
  | and a b iha ihb =>
    intro t env ht he hw
    simp only [Expr.wf, Bool.and_eq_true] at hw
    have ha := iha t env ht he hw.1
    simp only [Expr.eval, lowerExpr]
    cases hea : a.eval st with
    | error c => rw [hea] at ha; exact ha.appendErr
    | ok x =>
      rw [hea] at ha
      obtain ⟨env1, x1, hx, g1⟩ := ha
      by_cases h0 : x = 0
      · simp only [h0, ite_true]
        exact ⟨env1, x1.append (.ite (by rw [ite_eq_right (by simp [hx, h0])]; exact .nil) .nil), hx.trans h0, g1⟩
      · simp only [ite_eq_right h0]
        have hb := ihb t env1 ht (he.agree (g1.weaken ht)) hw.2
        cases heb : b.eval st with
        | error c => rw [heb] at hb; exact x1.append (.iteErr (by rw [ite_eq_left (by rwa [hx])]; exact hb))
        | ok y =>
          rw [heb] at hb
          obtain ⟨env2, x2, hy, g2⟩ := hb
          exact ⟨env2, x1.append (.ite (by rw [ite_eq_left (by rwa [hx])]; exact x2) .nil), hy, g1.trans g2⟩
  | or a b iha ihb =>
    intro t env ht he hw
    simp only [Expr.wf, Bool.and_eq_true] at hw
    have ha := iha t env ht he hw.1
    simp only [Expr.eval, lowerExpr]
    cases hea : a.eval st with
    | error c => rw [hea] at ha; exact ha.appendErr
    | ok x =>
      rw [hea] at ha
      obtain ⟨env1, x1, hx, g1⟩ := ha
      by_cases h0 : x = 0
      · simp only [h0, ite_true]
        have hb := ihb t env1 ht (he.agree (g1.weaken ht)) hw.2
        cases heb : b.eval st with
        | error c => rw [heb] at hb; exact x1.append (.iteErr (by rw [ite_eq_right (by simp [hx, h0])]; exact hb))
        | ok y =>
          rw [heb] at hb
          obtain ⟨env2, x2, hy, g2⟩ := hb
          exact ⟨env2, x1.append (.ite (by rw [ite_eq_right (by simp [hx, h0])]; exact x2) .nil), hy, g1.trans g2⟩
      · simp only [ite_eq_right h0]
        exact ⟨_, x1.append (.ite (by rw [ite_eq_left (by rwa [hx])]; exact .assign rfl .nil) .nil),
          by simp, g1.trans (.update (Nat.le_refl t))⟩
  | ite c a b ihc iha ihb =>
    intro t env ht he hw
    simp only [Expr.wf, Bool.and_eq_true] at hw
    have hcc := ihc t env ht he hw.1.1
    simp only [Expr.eval, lowerExpr]
    cases hec : c.eval st with
    | error c => rw [hec] at hcc; exact hcc.appendErr
    | ok x =>
      rw [hec] at hcc
      obtain ⟨env1, x1, hx, g1⟩ := hcc
      have he1 := he.agree (g1.weaken ht)
      by_cases h0 : x = 0
      · simp only [h0, ite_true]
        have hb := ihb t env1 ht he1 hw.2
        cases heb : b.eval st with
        | error c => rw [heb] at hb; exact x1.append (.iteErr (by rw [ite_eq_right (by simp [hx, h0])]; exact hb))
        | ok y =>
          rw [heb] at hb
          obtain ⟨env2, x2, hy, g2⟩ := hb
          exact ⟨env2, x1.append (.ite (by rw [ite_eq_right (by simp [hx, h0])]; exact x2) .nil), hy, g1.trans g2⟩
      · simp only [ite_eq_right h0]
        have hb := iha t env1 ht he1 hw.1.2
        cases heb : a.eval st with
        | error c => rw [heb] at hb; exact x1.append (.iteErr (by rw [ite_eq_left (by rwa [hx])]; exact hb))
        | ok y =>
          rw [heb] at hb
          obtain ⟨env2, x2, hy, g2⟩ := hb
          exact ⟨env2, x1.append (.ite (by rw [ite_eq_left (by rwa [hx])]; exact x2) .nil), hy, g1.trans g2⟩

end CrustSVM
