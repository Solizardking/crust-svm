import CrustSVM.Frontend.Syntax
import CrustSVM.Spec
import LeanSVM.Sha256

/-!
# Type checking and elaboration to Core

Turns a parsed program into `Core.Program` plus its specifications, inserting the account checks
the declarations ask for. This pass is not verified: what is proved is proved about the Core it
produces, which `crust-svm core` prints for review.
-/

namespace CrustSVM.Frontend

open CrustSVM.Core (Expr Stmt Handler ArithOp RelOp)

/-! ## Account-check error codes, shared with Anchor so existing tools decode them -/

def codeAlreadyInit : UInt64 := 3000
def codeBadDisc     : UInt64 := 3002
def codeBadLen      : UInt64 := 3003
def codeNotMutable  : UInt64 := 3006
def codeBadOwner    : UInt64 := 3007
def codeNotSigner   : UInt64 := 3010
def codeBadSysvar   : UInt64 := 3015
/-- First user-declared error. -/
def codeUser        : UInt64 := 6000

/-! ## Account layout -/

def wKey : Nat := 1
def wOwner : Nat := 5
def wLamports : Nat := 9
def wLen : Nat := 10
def wDisc : Nat := 11
def wFields : Nat := 12

def closedDisc : UInt64 := 0xffffffffffffffff

private def le64 (bs : List UInt8) : UInt64 :=
  bs.foldr (fun b acc => acc * 256 + b.toUInt64) 0

/-- First eight bytes of `sha256(tag:name)`, as Anchor computes discriminators. -/
def discriminator (tag name : String) : List UInt8 :=
  (LeanSVM.Sha256.hash s!"{tag}:{name}".toUTF8.toList).take 8

def base58Decode (s : String) : Option (List UInt8) := do
  let alphabet := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList
  let n ← s.toList.foldlM (init := 0) fun n c => do
    return n * 58 + (← alphabet.findIdx? (· == c))
  let zeros := (s.toList.takeWhile (· == '1')).length
  let bytes := (List.range 32).map fun i => UInt8.ofNat (n / 256 ^ (31 - i))
  guard (n < 256 ^ 32)
  let lead := (bytes.takeWhile (· == 0)).length
  guard (zeros == lead)
  return bytes

/-- The four little-endian words of a 32-byte key. -/
def keyWords (bs : List UInt8) : List UInt64 :=
  (List.range 4).map fun i => le64 ((bs.drop (8 * i)).take 8)

def clockId : String := "SysvarC1ock11111111111111111111111111111111"

/-- Predefined value names documented in `docs/LANGUAGE.md`; cannot be redefined or shadowed. -/
def builtinValues : List String := ["U64_MAX", "program_id"]

inductive Kind where
  | state (s : StateDecl)
  | signer
  | account
  | clock
  deriving Inhabited

structure AccInfo where
  decl : AccountDecl
  idx  : Nat
  kind : Kind
  deriving Inhabited

/-- Typed Core value. -/
inductive Val where
  | word (e : Expr) (isBool : Bool)
  | key  (ws : List Expr)
  deriving Inhabited

def Val.ty : Val → Ty
  | .word _ true => .bool | .word _ false => .u64 | .key _ => .pubkey

/-- What a name in scope stands for. -/
inductive Binding where
  | loc (slot : Nat) (ty : Ty) (isMut : Bool)
  | const (v : Val)
  deriving Inhabited

structure Ctx where
  errors : List (String × UInt64)
  consts : List (String × Val)
  states : List StateDecl
  fns    : List FnDecl
  accs   : List AccInfo := []
  args   : List (String × Ty × Nat) := []
  nAccs  : Nat := 0
  nArgs  : Nat := 0

structure St where
  /-- Statements hoisted out of the expression being elaborated. -/
  pre     : Array Stmt := #[]
  scope   : List (String × Binding) := []
  nextVar : Nat := 0
  maxVar  : Nat := 0
  warns   : Array Diag := #[]
  used    : List String := []
  /-- Accounts whose data or balance the body changes. -/
  touched : List String := []

abbrev M := ReaderT Ctx (StateT St (Except Diag))

private def err {α} (p : Pos) (m : String) : M α := throw ⟨p, m⟩
private def emit (s : Stmt) : M Unit := modify fun st => { st with pre := st.pre.push s }
private def markUsed (s : String) : M Unit := modify fun st => { st with used := s :: st.used }

private def freshSlots (k : Nat) : M Nat := do
  let s ← get
  set { s with nextVar := s.nextVar + k, maxVar := max s.maxVar (s.nextVar + k) }
  return s.nextVar

/-- Run `x`, returning the statements it hoisted instead of emitting them. -/
private def captured {α} (x : M α) : M (α × List Stmt) := do
  let saved := (← get).pre
  modify fun s => { s with pre := #[] }
  let a ← x
  let mine := (← get).pre
  modify fun s => { s with pre := saved }
  return (a, mine.toList)

private def inScope {α} (x : M α) : M α := do
  let s ← get
  let a ← x
  modify fun t => { t with scope := s.scope, nextVar := s.nextVar }
  return a

/-! ## Expressions -/

private def arithOp? : BinOp → Option ArithOp
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | .mod => some .mod | _ => none

private def relOp? : BinOp → Option RelOp
  | .eq => some .eq | .ne => some .ne | .lt => some .lt | .le => some .le
  | .gt => some .gt | .ge => some .ge | _ => none

private def mkArith (p : Pos) (op : ArithOp) : Expr → Expr → M Expr
  | .lit a, .lit b =>
    match op.eval a b with
    | .ok v => return .lit v
    | .error _ => err p "this constant arithmetic always fails (overflow, underflow or division by zero)"
  | a, b => do
    if let .lit 0 := b then
      if op == .div || op == .mod then err p "division by zero"
    return .arith op a b

private def arith (p : Pos) (op : ArithOp) (a b : Expr) : M Expr :=
  match op, b with
  | .add, .lit 0 | .sub, .lit 0 => return a
  | .mul, .lit 0 => match a with
    | .lit _ => return .lit 0
    | _ => return .arith op a b
  | _, _ => mkArith p op a b

private def word (p : Pos) (what : Ty) (v : Val) : M Expr :=
  match v, what with
  | .word e false, .u64 => return e
  | .word e true, .bool => return e
  | v, t => err p s!"expected {t.name}, found {v.ty.name}"

private def boolLit : Bool → Expr
  | true => .lit 1 | false => .lit 0

private def andE : Expr → Expr → Expr
  | .lit 1, b => b
  | a, b => .and a b

private def keyEq (a b : List Expr) : Expr :=
  (List.zip a b).foldl (fun acc (x, y) => andE acc (.rel .eq x y)) (.lit 1)

/-- Read `ty` at word `w` of account `a`. Stored booleans are true when nonzero. -/
private def readCell (a w : Nat) : Ty → Val
  | .u64 => .word (.cell a w) false
  | .bool => .word (.rel .ne (.cell a w) (.lit 0)) true
  | .pubkey => .key ((List.range 4).map fun i => .cell a (w + i))

def fieldOffset (s : StateDecl) (f : String) : Option (Nat × Ty) :=
  go s.fields wFields
where go : List Param → Nat → Option (Nat × Ty)
  | [], _ => none
  | x :: rest, w => if x.name == f then some (w, x.ty) else go rest (w + x.ty.words)

def stateWords (s : StateDecl) : Nat := s.fields.foldl (fun n f => n + f.ty.words) 0
def stateBytes (s : StateDecl) : Nat := 8 + 8 * stateWords s

private def findAcc (p : Pos) (n : String) : M AccInfo := do
  match (← read).accs.find? (·.decl.name == n) with
  | some a => markUsed s!"acc {n}"; return a
  | none => err p s!"unknown account `{n}`"

/-- Word offset and type of `acc.f`, shared by code and specs. -/
def accField (a : AccInfo) (f : String) : Except String (Nat × Ty) :=
  match f with
  | "key" => .ok (wKey, .pubkey)
  | "owner" => .ok (wOwner, .pubkey)
  | "lamports" => .ok (wLamports, .u64)
  | _ =>
    match a.kind with
    | .state s =>
      match fieldOffset s f with
      | some r => .ok r
      | none => .error s!"`{s.name}` has no field `{f}`"
    | .clock =>
      match f with
      | "slot" => .ok (11, .u64)
      | "epoch" => .ok (13, .u64)
      | "unix_timestamp" => .ok (15, .u64)
      | _ => .error s!"`Clock` has fields slot, epoch and unix_timestamp, not `{f}`"
    | _ => .error s!"`{a.decl.name}` has no field `{f}`"

private def store (slot : Nat) : Val → M Unit
  | .word e _ => emit (.set slot e)
  | .key ws => ws.zipIdx.forM fun (e, i) => emit (.set (slot + i) e)

private def readSlot (slot : Nat) : Ty → Val
  | .u64 => .word (.var slot) false
  | .bool => .word (.var slot) true
  | .pubkey => .key ((List.range 4).map fun i => .var (slot + i))

private def isAtom : Expr → Bool
  | .lit _ | .var _ => true
  | _ => false

/-- Bind a value so it is evaluated exactly once. -/
private def atomize (v : Val) : M Val := do
  match v with
  | .word e _ => if isAtom e then return v
  | .key ws => if ws.all isAtom then return v
  let slot ← freshSlots v.ty.words
  store slot v
  return readSlot slot v.ty

/-- Choose between values whose evaluation may need hoisted statements. -/
private def select (p : Pos) (c : Expr) (a : Val × List Stmt) (b : Val × List Stmt) : M Val := do
  if a.1.ty != b.1.ty then
    err p s!"the branches of this `if` have different types ({a.1.ty.name} and {b.1.ty.name})"
  match a, b with
  | (.word x t, []), (.word y _, []) => return .word (.ite c x y) t
  | (x, px), (y, py) =>
    let slot ← freshSlots x.ty.words
    let ((), sx) ← captured (store slot x)
    let ((), sy) ← captured (store slot y)
    emit (.ite c (px ++ sx) (py ++ sy))
    return readSlot slot x.ty

mutual
partial def elabExpr (e : SExpr) : M Val := do
  match e with
  | .int _ n => return .word (.lit (UInt64.ofNat n)) false
  | .bool _ b => return .word (boolLit b) true
  | .str p s =>
    match base58Decode s with
    | some bs => return .key ((keyWords bs).map .lit)
    | none => err p s!"\"{s}\" is not a base58 32-byte address"
  | .name p s =>
    let ctx ← read
    if let some b := (← get).scope.lookup s then
      match b with
      | .loc slot t _ => return readSlot slot t
      | .const v => return v
    if let some (t, w) := ctx.args.lookup s then
      markUsed s!"arg {s}"
      return match readCell ctx.nAccs w t with
        | .word (.rel ..) _ => .word (.cell ctx.nAccs w) true  -- checked to be 0 or 1 on entry
        | v => v
    if let some v := ctx.consts.lookup s then return v
    if s == "U64_MAX" then return .word (.lit 0xffffffffffffffff) false
    if s == "program_id" then
      return .key ((List.range 4).map fun i => .cell ctx.nAccs (2 + ctx.nArgs + i))
    if (ctx.accs.find? (·.decl.name == s)).isSome then
      err p s!"`{s}` is an account; use `{s}.key`, `{s}.lamports` or one of its fields"
    err p s!"unknown name `{s}`"
  | .field p (.name _ a) f =>
    let acc ← findAcc p a
    if f == "key" then markUsed s!"{a}.key"
    match f with
    | "is_signer" => return .word (.rel .ne (.flag acc.idx 1) (.lit 0)) true
    | "is_writable" => return .word (.rel .ne (.flag acc.idx 2) (.lit 0)) true
    | _ => match accField acc f with
      | .ok (w, t) => return readCell acc.idx w t
      | .error m => err p m
  | .field p _ f => err p s!"`.{f}` can only be applied to an account"
  | .not p a =>
    let x ← word p .bool (← elabExpr a)
    return .word (match x with | .lit v => boolLit (v == 0) | x => .not x) true
  | .bin p .imp .. => err p "`==>` is only available in `ensures` and `invariant`"
  | .bin p op a b =>
    if op == .and || op == .or then
      let x ← word a.pos .bool (← elabExpr a)
      let (y, pre) ← captured (do word b.pos .bool (← elabExpr b))
      if pre.isEmpty then return .word (if op == .and then .and x y else .or x y) true
      let slot ← freshSlots 1
      if op == .and then emit (.ite x (pre ++ [.set slot y]) [.set slot (.lit 0)])
      else emit (.ite x [.set slot (.lit 1)] (pre ++ [.set slot y]))
      return .word (.var slot) true
    let va ← elabExpr a
    let vb ← elabExpr b
    if let some o := arithOp? op then
      return .word (← arith p o (← word a.pos .u64 va) (← word b.pos .u64 vb)) false
    let some o := relOp? op | err p "unsupported operator"
    if va.ty != vb.ty then
      err p s!"cannot compare {va.ty.name} with {vb.ty.name}"
    match va, vb with
    | .key xs, .key ys =>
      match o with
      | .eq => return .word (keyEq xs ys) true
      | .ne => return .word (.not (keyEq xs ys)) true
      | _ => err p "pubkeys can only be compared with == and !="
    | .word x _, .word y _ =>
      if va.ty == .bool && o != .eq && o != .ne then err p "booleans can only be compared with == and !="
      return .word (.rel o x y) true
    | _, _ => err p "unsupported comparison"
  | .ite p c a b =>
    let c ← word c.pos .bool (← elabExpr c)
    let va ← captured (elabExpr a)
    let vb ← captured (elabExpr b)
    select p c va vb
  | .block _ lets body =>
    let saved := (← get).scope
    for (q, n, t, e) in lets do
      if builtinValues.contains n then err q s!"`{n}` is a built-in value and cannot be shadowed"
      if (← read).accs.any (·.decl.name == n) then err q s!"`{n}` is already the name of an account"
      let v ← elabExpr e
      if let some t := t then
        if t != v.ty then err e.pos s!"`{n}` is declared {t.name}, found {v.ty.name}"
      let v ← atomize v
      modify fun s => { s with scope := (n, .const v) :: s.scope }
    let v ← elabExpr body
    modify fun s => { s with scope := saved }
    return v
  | .call p "old" _ => err p "`old(...)` is only available in `ensures`"
  | .call p "min" [a, b] | .call p "max" [a, b] =>
    let isMin := match e with | .call _ "min" _ => true | _ => false
    let .word x _ ← atomize (.word (← word a.pos .u64 (← elabExpr a)) false) | err p "expected u64"
    let .word y _ ← atomize (.word (← word b.pos .u64 (← elabExpr b)) false) | err p "expected u64"
    return .word (.ite (.rel (if isMin then .le else .ge) x y) x y) false
  | .call p "min" args => err p s!"`min` takes 2 arguments, found {args.length}"
  | .call p "max" args => err p s!"`max` takes 2 arguments, found {args.length}"
  | .call p f args =>
    let ctx ← read
    let some fn := ctx.fns.find? (·.name == f) | err p s!"unknown function `{f}`"
    if fn.params.length != args.length then
      err p s!"`{f}` takes {fn.params.length} argument(s), found {args.length}"
    let mut binds := []
    for (q, a) in fn.params.zip args do
      let v ← elabExpr a
      if v.ty != q.ty then err a.pos s!"`{q.name}` is {q.ty.name}, found {v.ty.name}"
      binds := (q.name, Binding.const (← atomize v)) :: binds
    -- functions see only their parameters, constants and functions declared before them
    let saved := (← get).scope
    modify fun s => { s with scope := binds }
    let v ← withReader (fun c => { c with
        accs := [], args := [], fns := c.fns.takeWhile (·.name != f) }) (elabExpr fn.body)
    modify fun s => { s with scope := saved }
    if v.ty != fn.ret then err fn.pos s!"`{f}` is declared to return {fn.ret.name} but returns {v.ty.name}"
    return v
end

/-! ## Statements -/

private def elabCond (e : SExpr) : M Expr := do word e.pos .bool (← elabExpr e)

private def errCode (p : Pos) (n : String) : M UInt64 := do
  match (← read).errors.lookup n with
  | some c => markUsed s!"error {n}"; return c
  | none => err p s!"unknown error `{n}`; declare it in `error \{ ... }`"

private def mutAcc (p : Pos) (n why : String) : M AccInfo := do
  let a ← findAcc p n
  unless a.decl.isMut do err p s!"`{n}` must be declared `mut` {why}"
  return a

private def touch (n : String) : M Unit := modify fun s => { s with touched := n :: s.touched }

private def writeCell (a w : Nat) : Val → M Unit
  | .word e _ => emit (.store a w e)
  | .key ws => do
    -- read the whole key before writing any of it
    let ws ← if ws.length > 1 && ws.any (fun e => match e with | .cell b _ => b == a | _ => false) then do
        match ← atomize (.key ws) with
        | .key ws => pure ws
        | _ => pure ws
      else pure ws
    ws.zipIdx.forM fun (e, i) => emit (.store a (w + i) e)

private def owned (p : Pos) (a : AccInfo) : M Unit :=
  match a.kind with
  | .state _ => pure ()
  | _ => err p s!"lamports can only leave an account this program owns; `{a.decl.name}` is not a state account"

private def moveLamports (src dst : AccInfo) (amt : Expr) : M Unit := do
  emit (.store src.idx wLamports (.arith .sub (.cell src.idx wLamports) amt))
  emit (.store dst.idx wLamports (.arith .add (.cell dst.idx wLamports) amt))

mutual
partial def elabStmts (ss : List SStmt) : M Unit := inScope (ss.forM elabStmt)

partial def elabStmt (s : SStmt) : M Unit := do
  match s with
  | .let p m n t e =>
    if builtinValues.contains n then err p s!"`{n}` is a built-in value and cannot be shadowed"
    let v ← elabExpr e
    if let some t := t then
      if t != v.ty then err e.pos s!"`{n}` is declared {t.name}, found {v.ty.name}"
    if (← read).accs.any (·.decl.name == n) then err p s!"`{n}` is already the name of an account"
    let slot ← freshSlots v.ty.words
    store slot v
    modify fun s => { s with scope := (n, .loc slot v.ty m) :: s.scope }
  | .assign p target op e =>
    let rhs : SExpr := match op with
      | some o => .bin p o target e
      | none => e
    match target with
    | .name q n =>
      match (← get).scope.lookup n with
      | some (.loc slot t true) =>
        let v ← elabExpr rhs
        if v.ty != t then err e.pos s!"`{n}` is {t.name}, found {v.ty.name}"
        store slot (← match v with | .key _ => atomize v | v => pure v)
      | some (.loc ..) => err q s!"`{n}` is not mutable; declare it with `let mut`"
      | some (.const _) => err q s!"`{n}` cannot be assigned"
      | none => err q s!"cannot assign to `{n}`"
    | .field q (.name _ a) f =>
      if f == "lamports" then
        err q s!"assigning lamports directly could create or destroy them; use `move_lamports(from, to, amount)`"
      let acc ← mutAcc q a s!"to assign `{a}.{f}`"
      let .state sd := acc.kind | err q s!"`{a}` is not a state account of this program"
      let some (w, t) := fieldOffset sd f | err q s!"`{sd.name}` has no field `{f}` that can be assigned"
      let v ← elabExpr rhs
      if v.ty != t then err e.pos s!"`{a}.{f}` is {t.name}, found {v.ty.name}"
      touch a
      writeCell acc.idx w v
    | t => err t.pos "expected a variable or an account field on the left of the assignment"
  | .require p e n =>
    let c ← elabCond e
    emit (.require c (← errCode p n))
  | .fail p n => emit (.require (.lit 0) (← errCode p n))
  | .ite _ c t e =>
    let c ← elabCond c
    let ((), t) ← captured (elabStmts t)
    let ((), e) ← captured (elabStmts e)
    emit (.ite c t e)
  | .for p v lo hi body =>
    let lit (e : SExpr) : M Nat := do
      match ← elabExpr e with
      | .word (.lit n) false => return n.toNat
      | _ => err e.pos "loop bounds must be constants, so every loop is bounded at compile time"
    let a ← lit lo
    let b ← lit hi
    if b - a > 64 then err p s!"this loop runs {b - a} times; at most 64 iterations are unrolled"
    if builtinValues.contains v then err p s!"`{v}` is a built-in value and cannot be shadowed"
    if (← read).accs.any (·.decl.name == v) then err p s!"`{v}` is already the name of an account"
    for i in [a:b] do
      let saved := (← get).scope
      modify fun s => { s with scope := (v, .const (.word (.lit (UInt64.ofNat i)) false)) :: s.scope }
      elabStmts body
      modify fun s => { s with scope := saved }
  | .move p a b e =>
    let src ← mutAcc p a "to move lamports out of it"
    let dst ← mutAcc p b "to move lamports into it"
    owned p src
    if src.idx == dst.idx then err p "source and destination are the same account"
    let .word amt _ ← atomize (.word (← word e.pos .u64 (← elabExpr e)) false) | err p "expected u64"
    touch a; touch b
    moveLamports src dst amt
  | .close p a b =>
    let src ← mutAcc p a "to close it"
    let dst ← mutAcc p b "to receive its lamports"
    owned p src
    if src.idx == dst.idx then err p "source and destination are the same account"
    touch a; touch b
    let .word amt _ ← atomize (.word (.cell src.idx wLamports) false) | err p "expected u64"
    moveLamports src dst amt
    emit (.store src.idx wDisc (.lit closedDisc))
end

/-! ## Specifications -/

private def specErr {α} (p : Pos) (m : String) : Except Diag α := .error ⟨p, m⟩

/-- Typed spec value: integers and formulas, with pubkeys as four words. -/
inductive SVal where
  | int (t : Term)
  | fml (f : Fml)
  | key (ws : List Term)

private def SVal.what : SVal → String
  | .int _ => "a number" | .fml _ => "a formula" | .key _ => "a pubkey"

/-- Names a specification can mention. In an invariant bare names are fields of `self`. -/
structure SpecCtx where
  ctx  : Ctx
  self : Option (StateDecl × Nat) := none

private def specCell (old : Bool) (a w : Nat) : Ty → SVal
  | .u64 => .int (if old then .old a w else .cell a w)
  | .bool => .fml (.rel .ne (if old then .old a w else .cell a w) (.lit 0))
  | .pubkey => .key ((List.range 4).map fun i => if old then .old a (w + i) else .cell a (w + i))

private def constSpec : Val → SVal
  | .word (.lit v) false => .int (.lit v.toNat)
  | .word (.lit v) true => .fml (if v == 0 then .not .tru else .tru)
  | .key ws => .key (ws.map fun | .lit v => .lit v.toNat | _ => .lit 0)
  | _ => .int (.lit 0)

partial def elabSpec (c : SpecCtx) (old : Bool) (e : SExpr) : Except Diag SVal := do
  let int (e : SExpr) : Except Diag Term := do
    match ← elabSpec c old e with
    | .int t => return t
    | v => specErr e.pos s!"expected a number, found {v.what}"
  let fml (e : SExpr) : Except Diag Fml := do
    match ← elabSpec c old e with
    | .fml f => return f
    | v => specErr e.pos s!"expected a formula, found {v.what}"
  match e with
  | .int _ n => return .int (.lit n)
  | .bool _ b => return .fml (if b then .tru else .not .tru)
  | .str p s =>
    match base58Decode s with
    | some bs => return .key ((keyWords bs).map fun w => .lit w.toNat)
    | none => specErr p s!"\"{s}\" is not a base58 32-byte address"
  | .name p s =>
    if let some (sd, a) := c.self then
      if let some (w, t) := fieldOffset sd s then return specCell old a w t
    if let some (t, w) := c.ctx.args.lookup s then return specCell true c.ctx.nAccs w t
    if let some v := c.ctx.consts.lookup s then return constSpec v
    if s == "U64_MAX" then return .int (.lit 18446744073709551615)
    if s == "program_id" then
      if c.self.isSome then specErr p "an invariant can only mention the fields of its own state"
      return specCell true c.ctx.nAccs (2 + c.ctx.nArgs) .pubkey
    specErr p s!"unknown name `{s}` in a specification"
  | .field p (.name _ a) f =>
    if c.self.isSome then specErr p "an invariant can only mention the fields of its own state"
    let some acc := c.ctx.accs.find? (·.decl.name == a) | specErr p s!"unknown account `{a}`"
    if f == "is_signer" then return .fml (.rel .ne (.flag acc.idx 1) (.lit 0))
    if f == "is_writable" then return .fml (.rel .ne (.flag acc.idx 2) (.lit 0))
    match accField acc f with
    | .ok (w, t) => return specCell old acc.idx w t
    | .error m => specErr p m
  | .call p "old" [e] =>
    if c.self.isSome then specErr p "`old(...)` has no meaning in an invariant"
    elabSpec c true e
  | .call p "old" args => specErr p s!"`old` takes 1 argument, found {args.length}"
  | .call p f _ => specErr p s!"`{f}` cannot be used in a specification; write the formula out"
  | .not _ a => return .fml (.not (← fml a))
  | .bin p op a b =>
    match op with
    | .and => return .fml (.and (← fml a) (← fml b))
    | .or => return .fml (.or (← fml a) (← fml b))
    | .imp => return .fml (.imp (← fml a) (← fml b))
    | .add => return .int (.add (← int a) (← int b))
    | .sub => return .int (.sub (← int a) (← int b))
    | .mul => return .int (.mul (← int a) (← int b))
    | .div => return .int (.div (← int a) (← int b))
    | .mod => return .int (.mod (← int a) (← int b))
    | _ =>
      let some o := relOp? op | specErr p "unsupported operator"
      match ← elabSpec c old a, ← elabSpec c old b with
      | .int x, .int y => return .fml (.rel o x y)
      | .key xs, .key ys =>
        let eqs := (List.zip xs ys).map fun (x, y) => Fml.rel .eq x y
        let all := match eqs with | [] => Fml.tru | f :: fs => fs.foldl .and f
        match o with
        | .eq => return .fml all
        | .ne => return .fml (.not all)
        | _ => specErr p "pubkeys can only be compared with == and !="
      | .fml x, .fml y =>
        match o with
        | .eq => return .fml (.and (.imp x y) (.imp y x))
        | .ne => return .fml (.not (.and (.imp x y) (.imp y x)))
        | _ => specErr p "formulas can only be compared with == and !="
      | x, y => specErr p s!"cannot compare {x.what} with {y.what}"
  | .field p .. => specErr p "expected `account.field`"
  | .ite p .. | .block p .. => specErr p "use `==>` instead of `if` in a specification"

private def elabFml (c : SpecCtx) (e : SExpr) : Except Diag Fml := do
  match ← elabSpec c false e with
  | .fml f => return f
  | v => specErr e.pos s!"expected a formula, found {v.what}"

/-! ## Instructions -/

/-- An elaborated instruction, with what the IDL, tester and CLI need to know about it. -/
structure Instr where
  decl    : InstrDecl
  accs    : List AccInfo
  args    : List (String × Ty × Nat)
  handler : Handler
  spec    : HandlerSpec
  /-- Source position of each clause of `spec.ensures`. -/
  clausePos : List Pos
  deriving Inhabited

structure Output where
  decl    : ProgramDecl
  errors  : List (String × UInt64)
  instrs  : List Instr
  program : Core.Program
  specs   : List HandlerSpec
  warns   : List Diag
  deriving Inhabited

def stateDisc (s : StateDecl) : UInt64 := le64 (discriminator "account" s.name)

private def requireEq (a : Expr) (b : Expr) (code : UInt64) : Stmt := .require (.rel .eq a b) code

/-- Checks implied by the account declarations. -/
private def accountChecks (nAccs nArgs : Nat) (a : AccInfo) : List Stmt :=
  let i := a.idx
  let writable := if a.decl.isMut then [Stmt.require (.flag i 2) codeNotMutable] else []
  match a.kind with
  | .signer => .require (.flag i 1) codeNotSigner :: writable
  | .account => writable
  | .clock => writable ++ match base58Decode clockId with
    | some bs => (keyWords bs).zipIdx.map fun (w, k) => requireEq (.cell i (wKey + k)) (.lit w) codeBadSysvar
    | none => [.require (.lit 0) codeBadSysvar]
  | .state s =>
    writable ++
    ((List.range 4).map fun k => requireEq (.cell i (wOwner + k)) (.cell nAccs (2 + nArgs + k)) codeBadOwner) ++
    [requireEq (.cell i wLen) (.lit (UInt64.ofNat (stateBytes s))) codeBadLen] ++
    if a.decl.isInit then
      requireEq (.cell i wDisc) (.lit 0) codeAlreadyInit :: .store i wDisc (.lit (stateDisc s)) ::
        (List.range (stateWords s)).map fun k => .store i (wFields + k) (.lit 0)
    else [requireEq (.cell i wDisc) (.lit (stateDisc s)) codeBadDisc]

private def noDup (what : String) (xs : List (Pos × String)) : Except Diag Unit :=
  let rec go (seen : List String) : List (Pos × String) → Except Diag Unit
    | [] => .ok ()
    | (p, n) :: rest => if seen.contains n then .error ⟨p, s!"duplicate {what} `{n}`"⟩ else go (n :: seen) rest
  go [] xs

private def invariantName (s : StateDecl) (i : Nat) (c : SClause) : String :=
  c.name.getD s!"{s.name.toLower}_invariant_{i + 1}"

private partial def mentionsAcc (n : String) : SExpr → Bool
  | .field _ (.name _ m) _ => n == m
  | .field _ e _ | .not _ e => mentionsAcc n e
  | .bin _ _ a b => mentionsAcc n a || mentionsAcc n b
  | .call _ _ as => as.any (mentionsAcc n)
  | .ite _ a b c => mentionsAcc n a || mentionsAcc n b || mentionsAcc n c
  | .block _ ls b => ls.any (fun l => mentionsAcc n l.2.2.2) || mentionsAcc n b
  | _ => false

private def elabInstr (base : Ctx) (d : InstrDecl) : Except Diag (Instr × List Diag × List String) := do
  noDup "account" (d.accounts.map fun a => (a.pos, a.name))
  noDup "argument" (d.args.map fun a => (a.pos, a.name))
  if d.accounts.length > Core.maxAccounts then
    throw ⟨d.pos, s!"an instruction can take at most {Core.maxAccounts} accounts"⟩
  let mut accArr : Array AccInfo := #[]
  for (a, i) in d.accounts.zipIdx do
    if builtinValues.contains a.name then
      throw ⟨a.pos, s!"`{a.name}` is a built-in value and cannot be an account name"⟩
    if d.args.any (·.name == a.name) then
      throw ⟨a.pos, s!"`{a.name}` is both an account and an argument"⟩
    let kind ← match a.kind with
      | "Signer" => pure Kind.signer
      | "Account" => pure .account
      | "Clock" => pure .clock
      | k => match base.states.find? (·.name == k) with
        | some s => pure (.state s)
        | none => throw ⟨a.pos, s!"unknown account kind `{k}`; expected a state name, Signer, Account or Clock"⟩
    if a.isInit then
      let .state _ := kind | throw ⟨a.pos, "only state accounts can be `init`"⟩
    if a.isMut then
      if let .clock := kind then throw ⟨a.pos, "the clock is read-only"⟩
    accArr := accArr.push ⟨a, i, kind⟩
  let accs := accArr.toList
  let nAccs := accs.length
  let mut args := []
  let mut w := 2
  for a in d.args do
    if builtinValues.contains a.name then
      throw ⟨a.pos, s!"`{a.name}` is a built-in value and cannot be an argument name"⟩
    args := args ++ [(a.name, a.ty, w)]
    w := w + a.ty.words
  let nArgs := w - 2
  if nArgs > 64 then throw ⟨d.pos, "instruction arguments are limited to 512 bytes"⟩
  let ctx := { base with accs, args, nAccs, nArgs }
  let argChecks := args.filterMap fun (_, t, w) =>
    if t == .bool then some (Stmt.require (.rel .le (.cell nAccs w) (.lit 1)) Core.errIx) else none
  let ((), st) ← (elabStmts d.body).run ctx |>.run {}
  let body := argChecks ++ accs.flatMap (accountChecks nAccs nArgs) ++ st.pre.toList
  let handler : Handler := {
    name := d.name, disc := le64 (discriminator "global" d.name), nAccs, nArgs, nVars := st.maxVar, body }
  -- specification
  let sctx : SpecCtx := { ctx }
  let mut clauses := #[]
  let mut poss := #[]
  for (c, i) in d.ensures.zipIdx do
    clauses := clauses.push { name := c.name.getD s!"ensures_{i + 1}", isInvariant := false, fml := ← elabFml sctx c.expr : Clause }
    poss := poss.push c.pos
  let mut assumes := #[]
  for a in accs do
    let .state s := a.kind | continue
    for (c, i) in s.invariants.zipIdx do
      let f ← elabFml { ctx := base, self := some (s, a.idx) } c.expr
      unless a.decl.isInit do assumes := assumes.push f
      if a.decl.isMut then
        clauses := clauses.push {
          name := s!"{a.decl.name}_{invariantName s i c}", isInvariant := true
          fml := .imp (.rel .eq (.cell a.idx wDisc) (.lit (stateDisc s).toNat)) f }
        poss := poss.push c.pos
  -- Every declared signer signed. Stated separately from `accountChecks`, so a missing check is a
  -- failed proof instead of a silent hole.
  for a in accs do
    if let .signer := a.kind then
      clauses := clauses.push {
        name := s!"{a.decl.name}_signed", isInvariant := false
        fml := .rel .ne (.flag a.idx 1) (.lit 0) }
      poss := poss.push a.decl.pos
  noDup "clause name" (clauses.toList.zip poss.toList |>.map fun (c, p) => (p, c.name))
  -- lints
  let mut warns := st.warns
  let signers := accs.filter fun a => match a.kind with | .signer => true | _ => false
  let touchedState := accs.filter fun a =>
    (match a.kind with | .state _ => true | _ => false) && !a.decl.isInit && st.touched.contains a.decl.name
  if !touchedState.isEmpty && !d.permissionless then
    if signers.isEmpty then
      warns := warns.push ⟨d.pos, s!"`{d.name}` changes `{(touchedState.map (·.decl.name)).headD ""}` but requires no Signer, so anyone can call it; add a Signer or write `permissionless instruction`"⟩
    else if signers.all fun a => !st.used.contains s!"{a.decl.name}.key" then
      warns := warns.push ⟨d.pos, s!"`{d.name}` requires a signature but never compares the signer's key with stored state, so any signer is accepted"⟩
  for a in accs do
    if let .signer := a.kind then continue
    let spec := d.ensures.any fun c => mentionsAcc a.decl.name c.expr
    unless st.used.contains s!"acc {a.decl.name}" || spec || a.decl.isInit do
      warns := warns.push ⟨a.decl.pos, s!"account `{a.decl.name}` is never used"⟩
  for a in d.args do
    unless st.used.contains s!"arg {a.name}" do warns := warns.push ⟨a.pos, s!"argument `{a.name}` is never used"⟩
  if clauses.size == signers.length then
    warns := warns.push ⟨d.pos, s!"`{d.name}` has no `ensures` or invariant, so `prove` has nothing to say about it"⟩
  return (⟨d, accs, args, handler, ⟨assumes.toList, clauses.toList⟩, poss.toList⟩, warns.toList, st.used)

/-- Elaborate a whole program. -/
def elaborate (d : ProgramDecl) : Except Diag Output := do
  noDup "error" d.errors
  noDup "state" (d.states.map fun s => (s.pos, s.name))
  noDup "function" (d.fns.map fun f => (f.pos, f.name))
  noDup "constant" (d.consts.map fun (p, n, _) => (p, n))
  noDup "instruction" (d.instrs.map fun i => (i.pos, i.name))
  if d.instrs.isEmpty then throw ⟨d.pos, "a program needs at least one instruction"⟩
  for s in d.states do
    noDup "field" (s.fields.map fun f => (f.pos, f.name))
    if ["Signer", "Account", "Clock"].contains s.name then throw ⟨s.pos, s!"`{s.name}` is a built-in account kind"⟩
    for f in s.fields do
      if ["key", "owner", "lamports", "is_signer", "is_writable"].contains f.name then
        throw ⟨f.pos, s!"`{f.name}` is a built-in account property and cannot be a field name"⟩
      if builtinValues.contains f.name then
        throw ⟨f.pos, s!"`{f.name}` is a built-in value and cannot be a field name"⟩
    if wFields + stateWords s > 1024 then throw ⟨s.pos, s!"`{s.name}` is too large (at most 1012 words)"⟩
  for f in d.fns do
    noDup "parameter" (f.params.map fun q => (q.pos, q.name))
    if ["min", "max", "move_lamports", "close"].contains f.name then
      throw ⟨f.pos, s!"`{f.name}` is a built-in function"⟩
    if builtinValues.contains f.name then
      throw ⟨f.pos, s!"`{f.name}` is a built-in value"⟩
    for q in f.params do
      if builtinValues.contains q.name then
        throw ⟨q.pos, s!"`{q.name}` is a built-in value and cannot be a parameter name"⟩
  let errors := d.errors.zipIdx.map fun ((_, n), i) => (n, codeUser + UInt64.ofNat i)
  let mut ctx : Ctx := { errors, consts := [], states := d.states, fns := d.fns }
  for (p, n, t, e) in d.consts do
    if builtinValues.contains n then
      throw ⟨p, s!"`{n}` is a built-in value and cannot be redefined"⟩
    let (v, st) ← (elabExpr e).run { ctx with fns := [] } |>.run {}
    if v.ty != t then throw ⟨e.pos, s!"`{n}` is declared {t.name}, found {v.ty.name}"⟩
    let isLit := st.pre.isEmpty && match v with
      | .word (.lit _) _ => true
      | .key ws => ws.all fun | .lit _ => true | _ => false
      | _ => false
    unless isLit do throw ⟨p, s!"`{n}` is not a constant expression"⟩
    ctx := { ctx with consts := (n, v) :: ctx.consts }
  -- check functions even if they are never called
  for f in d.fns do
    let binds := f.params.map fun q => (q.name, Binding.const (readSlot 0 q.ty))
    let (v, _) ← (elabExpr f.body).run { ctx with fns := d.fns.takeWhile (·.name != f.name) } |>.run { scope := binds }
    if v.ty != f.ret then throw ⟨f.pos, s!"`{f.name}` is declared to return {f.ret.name} but returns {v.ty.name}"⟩
  -- check state invariants even if no instruction uses that state
  for s in d.states do
    let mut seen : List (Pos × String) := []
    for (c, i) in s.invariants.zipIdx do
      discard <| elabFml { ctx, self := some (s, 0) } c.expr
      seen := seen ++ [(c.pos, invariantName s i c)]
    noDup "invariant name" seen
  let mut instrArr := #[]
  let mut warns := #[]
  let mut used := []
  for i in d.instrs do
    let (x, ws, us) ← elabInstr ctx i
    instrArr := instrArr.push x
    warns := warns ++ ws.toArray
    used := us ++ used
  for (p, n) in d.errors do
    unless used.contains s!"error {n}" do warns := warns.push ⟨p, s!"error `{n}` is never used"⟩
  let instrs := instrArr.toList
  return { decl := d, errors, instrs
           program := { name := d.name, handlers := instrs.map (·.handler) }
           specs := instrs.map (·.spec), warns := warns.toList }

def compileSource (src : String) : Except Diag Output := do elaborate (← parse src)

end CrustSVM.Frontend
