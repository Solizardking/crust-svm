import CrustSVM.Lower

/-!
# Big-step execution of the lowered fragment

`Exec` is a fuel-free relational semantics for the straight-line/branching `SolanaStmt` fragment
the Crust lowering emits. `Exec.sound` ties it to lean-svm's executable `evalSolanaStmts`.
-/

namespace CrustSVM

open CrustSVM.Core
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs CrustSVM.SolanaIR

abbrev Env := Nat → UInt64

inductive Res where
  | done (env : Env) (m : Mem)
  | err  (code : UInt64) (m : Mem)

inductive Exec : Env → Mem → List SolanaStmt → Res → Prop where
  | nil {env m} : Exec env m [] (.done env m)
  | assign {env m dst e v rest r} (h : e.eval env = some v)
      (k : Exec (updateEnv env dst v) m rest r) : Exec env m (.assign dst e :: rest) r
  | load {env m sz dst base o rest r}
      (k : Exec (updateEnv env dst (loadBytes m (env base + signExt16 o) sz)) m rest r) :
      Exec env m (.load sz dst base o :: rest) r
  | store {env m sz base o val rest r}
      (k : Exec env (storeBytes m (env base + signExt16 o) sz (env val)) rest r) :
      Exec env m (.store sz base o val :: rest) r
  | requireOk {env m c code rest r} (h : env c ≠ 0) (k : Exec env m rest r) :
      Exec env m (.require c code :: rest) r
  | requireErr {env m c code rest} (h : env c = 0) :
      Exec env m (.require c code :: rest) (.err code m)
  | fail {env m code rest} : Exec env m (.fail code :: rest) (.err code m)
  | ite {env m c t e env1 m1 rest r}
      (h : Exec env m (if env c ≠ 0 then t else e) (.done env1 m1)) (k : Exec env1 m1 rest r) :
      Exec env m (.ifElse c t e :: rest) r
  | iteErr {env m c t e code m1 rest}
      (h : Exec env m (if env c ≠ 0 then t else e) (.err code m1)) :
      Exec env m (.ifElse c t e :: rest) (.err code m1)

namespace Exec

theorem append {env m xs ys env1 m1 r} (h : Exec env m xs (.done env1 m1))
    (k : Exec env1 m1 ys r) : Exec env m (xs ++ ys) r := by
  generalize hr : Res.done env1 m1 = r1 at h
  induction h with
  | nil => cases hr; exact k
  | assign h _ ih => exact .assign h (ih hr)
  | load _ ih => exact .load (ih hr)
  | store _ ih => exact .store (ih hr)
  | requireOk h _ ih => exact .requireOk h (ih hr)
  | requireErr _ => cases hr
  | fail => cases hr
  | ite h _ _ ih => exact .ite h (ih hr)
  | iteErr _ => cases hr

theorem appendErr {env m xs ys code m1} (h : Exec env m xs (.err code m1)) :
    Exec env m (xs ++ ys) (.err code m1) := by
  generalize hr : Res.err code m1 = r1 at h
  induction h with
  | nil => cases hr
  | assign h _ ih => exact .assign h (ih hr)
  | load _ ih => exact .load (ih hr)
  | store _ ih => exact .store (ih hr)
  | requireOk h _ ih => exact .requireOk h (ih hr)
  | requireErr h => cases hr; exact .requireErr h
  | fail => cases hr; exact .fail
  | ite h _ _ ih => exact .ite h (ih hr)
  | iteErr h => cases hr; exact .iteErr h

/-- The `SolanaM` outcome a `Res` stands for, with untouched host metadata `md`. -/
def toStep (md : SvmMeta) : Res → SvmStep (Option Env)
  | .done env m => .ok (some env) (SvmState.ofMemMeta m md)
  | .err c m => .err c (SvmState.ofMemMeta m md)

theorem mono {f1 f2 env ss s md r} (h : f1 ≤ f2)
    (h1 : evalSolanaStmts [] f1 env ss s = toStep md r) :
    evalSolanaStmts [] f2 env ss s = toStep md r := by
  cases r with
  | done e m => exact (evalSolanaStmts_fuel_mono [] h).1 _ _ h1
  | err c m => exact (evalSolanaStmts_fuel_mono [] h).2 _ _ h1

/-- `Exec` is realized by the executable semantics for some fuel. -/
theorem sound (md : SvmMeta) {env m ss r} (h : Exec env m ss r) :
    ∃ fuel, evalSolanaStmts [] fuel env ss (SvmState.ofMemMeta m md) = toStep md r := by
  induction h with
  | nil => exact ⟨1, rfl⟩
  | assign h _ ih => obtain ⟨f, ih⟩ := ih; exact ⟨f + 1, by simpa [evalSolanaStmts, h] using ih⟩
  | load _ ih =>
    obtain ⟨f, ih⟩ := ih
    exact ⟨f + 1, by
      simp only [evalSolanaStmts, Bind.bind, SolanaM.bind, solanaLoad_eq_loadBytes,
        SvmState.mem_ofMemMeta]
      exact ih⟩
  | store _ ih =>
    obtain ⟨f, ih⟩ := ih
    exact ⟨f + 1, by
      simp only [evalSolanaStmts, Bind.bind, SolanaM.bind, solanaStore_eq_storeBytes,
        SvmState.mem_ofMemMeta, SvmState.toMeta_ofMemMeta]
      exact ih⟩
  | requireOk h _ ih =>
    obtain ⟨f, ih⟩ := ih
    exact ⟨f + 1, by
      simpa [evalSolanaStmts, Bind.bind, SolanaM.bind, SolanaM.require, Pure.pure, SolanaM.pure, h] using ih⟩
  | requireErr h =>
    exact ⟨1, by simp [evalSolanaStmts, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, h, toStep]⟩
  | fail => exact ⟨1, by simp [evalSolanaStmts, SolanaM.fail, toStep]⟩
  | @ite env m c t e env1 m1 rest r _ _ ih1 ih2 =>
    obtain ⟨f1, h1⟩ := ih1
    obtain ⟨f2, h2⟩ := ih2
    refine ⟨max f1 f2 + 1, ?_⟩
    have h1 := mono (Nat.le_max_left f1 f2) h1
    have h2 := mono (Nat.le_max_right f1 f2) h2
    simp only [evalSolanaStmts, Bind.bind, SolanaM.bind, bne_iff_ne] at h1 ⊢
    rw [h1]; simpa [toStep] using h2
  | iteErr _ ih =>
    obtain ⟨f, h1⟩ := ih
    refine ⟨f + 1, ?_⟩
    simp only [evalSolanaStmts, Bind.bind, SolanaM.bind, bne_iff_ne] at h1 ⊢
    rw [h1]; rfl

end Exec
end CrustSVM
