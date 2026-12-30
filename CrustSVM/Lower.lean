import CrustSVM.Core
import CrustSVM.SolanaIR

/-!
# Lowering Crust Core to structured sBPF statements

A total, syntax-directed translation to `SolanaProg`, the structured statement language whose
SSA construction is proved correct in lean-svm. Correctness of *this* pass is
`CrustSVM.LowerCorrect`.

Slots: 0 input pointer, 1 constant zero (the success return value), 2 account count, 3 cursor,
4 and 5 scratch, then one base per account slot, the Crust locals, and expression temporaries.
-/

namespace CrustSVM.Lower

open CrustSVM.Core
open LeanSVM.Compiler (BinOp CmpOp)
open CrustSVM.SolanaIR (SolanaExpr SolanaStmt SolanaFunc SolanaProg)

def vPtr : Nat := 0
def vRet : Nat := 1
def vN   : Nat := 2
def vCur : Nat := 3
def vA   : Nat := 4
def vB   : Nat := 5
/-- Slot holding the base address of account `a`. -/
def vBase (a : Nat) : Nat := 6 + a

/-- Slot assignment, determined by the number of account slots and of locals. -/
structure Layout where
  slots : Nat
  nVars : Nat

def Layout.var (L : Layout) (x : Nat) : Nat := 6 + (L.slots + 1) + x
def Layout.tmp (L : Layout) : Nat := 6 + (L.slots + 1) + L.nVars

def off (k : Nat) : Int16 := Int16.ofNat k

def relOp : RelOp → CmpOp
  | .eq => .eq | .ne => .ne | .lt => .ult | .le => .ule | .gt => .ugt | .ge => .uge

/-- Combine slot `t` with operand `r` into `t`, trapping on arithmetic failure. -/
def lowerArith (t : Nat) (r : SolanaExpr) : ArithOp → List SolanaStmt
  | .add => [
      .assign (t + 2) (.binOp .add64 (.var t) r),
      .assign (t + 1) (.cmp .ule (.var t) (.var (t + 2))),
      .require (t + 1) errArith,
      .assign t (.var (t + 2))]
  | .sub => [
      .assign (t + 2) (.cmp .ule r (.var t)),
      .require (t + 2) errArith,
      .assign t (.binOp .sub64 (.var t) r)]
  | .mul => [
      .assign (t + 2) (.binOp .mul64 (.var t) r),
      .ifElse t [
        .assign (t + 3) (.cmp .eq (.binOp .div64 (.var (t + 2)) (.var t)) r),
        .require (t + 3) errArith] [],
      .assign t (.var (t + 2))]
  | .div => [
      .assign (t + 2) (.cmp .ne r (.const 0)),
      .require (t + 2) errArith,
      .assign t (.binOp .div64 (.var t) r)]
  | .mod => [
      .assign (t + 2) (.cmp .ne r (.const 0)),
      .require (t + 2) errArith,
      .assign t (.binOp .mod64 (.var t) r)]

/-- Expressions usable as an operand without a temporary. -/
def operand (L : Layout) : Expr → Option SolanaExpr
  | .lit v => some (.const v)
  | .var x => some (.var (L.var x))
  | _ => none

/-- Evaluate `e` into slot `t`, using only slots `≥ t` as scratch. -/
def lowerExpr (L : Layout) : Expr → Nat → List SolanaStmt
  | .lit v, t => [.assign t (.const v)]
  | .var x, t => [.assign t (.var (L.var x))]
  | .cell a w, t => [.load .b8 t (vBase a) (off (8 * w))]
  | .flag a k, t => [.load .b1 t (vBase a) (off k)]
  | .arith op a b, t =>
    match operand L b with
    | some r => lowerExpr L a t ++ lowerArith t r op
    | none => lowerExpr L a t ++ (lowerExpr L b (t + 1) ++ lowerArith t (.var (t + 1)) op)
  | .rel op a b, t =>
    match operand L b with
    | some r => lowerExpr L a t ++ [.assign t (.cmp (relOp op) (.var t) r)]
    | none => lowerExpr L a t ++ (lowerExpr L b (t + 1) ++
        [.assign t (.cmp (relOp op) (.var t) (.var (t + 1)))])
  | .not a, t => lowerExpr L a t ++ [.assign t (.cmp .eq (.var t) (.const 0))]
  | .and a b, t => lowerExpr L a t ++ [.ifElse t (lowerExpr L b t) []]
  | .or a b, t => lowerExpr L a t ++ [.ifElse t [.assign t (.const 1)] (lowerExpr L b t)]
  | .ite c a b, t => lowerExpr L c t ++ [.ifElse t (lowerExpr L a t) (lowerExpr L b t)]

/-- Temporaries needed by `lowerExpr`. -/
def temps : Expr → Nat
  | .lit _ | .var _ | .cell .. | .flag .. => 1
  | .arith _ a b => max 4 (max (temps a) (1 + temps b))
  | .rel _ a b => max (temps a) (1 + temps b)
  | .not a => temps a
  | .and a b | .or a b => max (temps a) (temps b)
  | .ite c a b => max (temps c) (max (temps a) (temps b))

mutual
def lowerStmt (L : Layout) : Stmt → List SolanaStmt
  | .set x e => lowerExpr L e L.tmp ++ [.assign (L.var x) (.var L.tmp)]
  | .store a w e => lowerExpr L e L.tmp ++ [.store .b8 (vBase a) (off (8 * w)) L.tmp]
  | .require e code => lowerExpr L e L.tmp ++ [.require L.tmp code]
  | .ite c t e => lowerExpr L c L.tmp ++ [.ifElse L.tmp (lowerStmts L t) (lowerStmts L e)]

def lowerStmts (L : Layout) : List Stmt → List SolanaStmt
  | [] => []
  | s :: rest => lowerStmt L s ++ lowerStmts L rest
end

mutual
def stmtTemps : Stmt → Nat
  | .set _ e | .store _ _ e | .require e _ => temps e
  | .ite c t e => max (temps c) (max (stmtsTemps t) (stmtsTemps e))

def stmtsTemps : List Stmt → Nat
  | [] => 1
  | s :: rest => max (stmtTemps s) (stmtsTemps rest)
end

/-- Record the base of slot `i`; if the account exists, validate it and advance the cursor. -/
def lowerWalkStep (i : Nat) : List SolanaStmt := [
  .assign (vBase i) (.var vCur),
  .assign vA (.cmp .ult (.const (UInt64.ofNat i)) (.var vN)),
  .ifElse vA [
    .load .b1 vA vCur (off 0),
    .assign vA (.cmp .eq (.var vA) (.const 255)),
    .require vA errDup,
    .load .b8 vB vCur (off 80),
    .assign vA (.cmp .ule (.var vB) (.const maxDataLen)),
    .require vA errData,
    .assign vB (.binOp .add64 (.var vB) (.const 10343)),
    .assign vCur (.binOp .add64 (.var vCur)
      (.binOp .sub64 (.var vB) (.binOp .mod64 (.var vB) (.const 8))))] []]

def lowerWalk : Nat → Nat → List SolanaStmt
  | 0, i => [.assign (vBase i) (.var vCur)]
  | k + 1, i => lowerWalkStep i ++ lowerWalk k (i + 1)

/-- The account count and the discriminator are reloaded where needed rather than kept in
    registers across the whole program; that is what keeps typical programs free of spills. -/
def lowerHandler (L : Layout) (h : Handler) : List SolanaStmt :=
  .load .b8 vN vPtr (off 0) ::
  .assign vB (.cmp .eq (.var vN) (.const (UInt64.ofNat h.nAccs))) ::
  .require vB errKeys ::
  .load .b8 vB vCur (off 0) ::
  .assign vB (.cmp .eq (.var vB) (.const h.ixLen)) ::
  .require vB errIx ::
  (lowerStmts L h.body ++ [.assign vRet (.const 0)])

def lowerDispatch (L : Layout) : List Handler → List SolanaStmt
  | [] => [.fail errIx]
  | h :: rest => [
      .load .b8 vA vCur (off 8),
      .assign vB (.cmp .eq (.var vA) (.const h.disc)),
      .ifElse vB (lowerHandler L h) (lowerDispatch L rest)]

def layoutOf (p : Program) : Layout where
  slots := p.slots
  nVars := p.handlers.foldl (fun k h => max k h.nVars) 0

def lowerEntry (p : Program) : List SolanaStmt :=
  let L := layoutOf p
  .load .b8 vN vPtr (off 0) ::
  .assign vA (.cmp .ule (.var vN) (.const (UInt64.ofNat p.slots))) ::
  .require vA errKeys ::
  .assign vCur (.binOp .add64 (.var vPtr) (.const 8)) ::
  (lowerWalk p.slots 0 ++ lowerDispatch L p.handlers)

def lowerProgram (p : Program) : SolanaProg :=
  let L := layoutOf p
  { entry := {
      name := "entrypoint"
      labelPrefix := "entrypoint"
      numVars := L.tmp + p.handlers.foldl (fun k h => max k (stmtsTemps h.body)) 4
      numParams := 1
      body := lowerEntry p
      retVar := vRet }
    helpers := [] }

end CrustSVM.Lower
