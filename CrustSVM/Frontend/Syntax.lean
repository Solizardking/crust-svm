/-!
# Surface syntax of `.crust` programs

Lexer and recursive-descent parser. Every error carries `file:line:col`.
-/

namespace CrustSVM.Frontend

structure Pos where
  line : Nat := 1
  col  : Nat := 1
  deriving Repr, Inhabited, BEq

/-- A diagnostic. `warning`s do not stop compilation. -/
structure Diag where
  pos  : Pos
  msg  : String
  deriving Repr, Inhabited

def Diag.render (file : String) (sev : String) (d : Diag) : String :=
  s!"{file}:{d.pos.line}:{d.pos.col}: {sev}: {d.msg}"

inductive Ty where
  | u64 | bool | pubkey
  deriving Repr, BEq, Inhabited, DecidableEq

def Ty.name : Ty → String
  | .u64 => "u64" | .bool => "bool" | .pubkey => "pubkey"

/-- Size in 8-byte words. -/
def Ty.words : Ty → Nat
  | .pubkey => 4 | _ => 1

inductive BinOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
  | and | or | imp
  deriving Repr, BEq, Inhabited

inductive SExpr where
  | int   (pos : Pos) (n : Nat)
  | bool  (pos : Pos) (b : Bool)
  | str   (pos : Pos) (s : String)
  | name  (pos : Pos) (s : String)
  | field (pos : Pos) (e : SExpr) (f : String)
  | not   (pos : Pos) (e : SExpr)
  | bin   (pos : Pos) (op : BinOp) (a b : SExpr)
  | call  (pos : Pos) (f : String) (args : List SExpr)
  | ite   (pos : Pos) (c a b : SExpr)
  /-- `{ let x = e; ...; body }` -/
  | block (pos : Pos) (lets : List (Pos × String × Option Ty × SExpr)) (body : SExpr)
  deriving Repr, Inhabited

def SExpr.pos : SExpr → Pos
  | .int p _ | .bool p _ | .str p _ | .name p _ | .field p _ _ | .not p _ | .bin p _ _ _
  | .call p _ _ | .ite p _ _ _ | .block p _ _ => p

inductive SStmt where
  | «let»   (pos : Pos) (isMut : Bool) (name : String) (ty : Option Ty) (e : SExpr)
  | assign  (pos : Pos) (target : SExpr) (op : Option BinOp) (e : SExpr)
  | require (pos : Pos) (e : SExpr) (err : String)
  | fail    (pos : Pos) (err : String)
  | ite     (pos : Pos) (c : SExpr) (t e : List SStmt)
  | «for»   (pos : Pos) (var : String) (lo hi : SExpr) (body : List SStmt)
  | move    (pos : Pos) (src dst : String) (amount : SExpr)
  | close   (pos : Pos) (acc dst : String)
  deriving Repr, Inhabited

structure Param where
  pos : Pos
  name : String
  ty : Ty
  deriving Repr, Inhabited

/-- `[name:] formula` in `ensures` and `invariant`. -/
structure SClause where
  pos : Pos
  name : Option String
  expr : SExpr
  deriving Repr, Inhabited

structure StateDecl where
  pos : Pos
  name : String
  fields : List Param
  invariants : List SClause
  deriving Repr, Inhabited

structure FnDecl where
  pos : Pos
  name : String
  params : List Param
  ret : Ty
  body : SExpr
  deriving Repr, Inhabited

structure AccountDecl where
  pos : Pos
  isMut : Bool
  isInit : Bool
  name : String
  kind : String
  deriving Repr, Inhabited

structure InstrDecl where
  pos : Pos
  permissionless : Bool
  name : String
  args : List Param
  accounts : List AccountDecl
  ensures : List SClause
  body : List SStmt
  deriving Repr, Inhabited

structure ProgramDecl where
  pos : Pos
  name : String
  errors : List (Pos × String)
  consts : List (Pos × String × Ty × SExpr)
  states : List StateDecl
  fns : List FnDecl
  instrs : List InstrDecl
  deriving Repr, Inhabited

/-! ## Lexer -/

inductive Tok where
  | ident (s : String)
  | int (n : Nat)
  | str (s : String)
  | sym (s : String)
  | eof
  deriving Repr, BEq, Inhabited

def Tok.show : Tok → String
  | .ident s => s!"`{s}`" | .int n => s!"`{n}`" | .str s => s!"\"{s}\"" | .sym s => s!"`{s}`"
  | .eof => "end of file"

private def symbols : List String :=
  ["==>", "->", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=", "/=", "%=", "..",
   "{", "}", "(", ")", ",", ";", ":", ".", "+", "-", "*", "/", "%", "<", ">", "=", "!"]

private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isId (c : Char) : Bool := c.isAlphanum || c == '_'

private def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none

partial def lex (src : String) : Except Diag (Array (Pos × Tok)) :=
  go src.toList ⟨1, 1⟩ #[]
where
  adv (p : Pos) (k : Nat) : Pos := { p with col := p.col + k }
  go (cs : List Char) (p : Pos) (acc : Array (Pos × Tok)) : Except Diag (Array (Pos × Tok)) := do
    match cs with
    | [] => return acc.push (p, .eof)
    | '\n' :: rest => go rest ⟨p.line + 1, 1⟩ acc
    | '/' :: '/' :: rest => go (rest.dropWhile (· != '\n')) p acc
    | c :: rest =>
      if c == ' ' || c == '\t' || c == '\r' then go rest (adv p 1) acc
      else if isIdStart c then
        let w := cs.takeWhile isId
        go (cs.drop w.length) (adv p w.length) (acc.push (p, .ident (String.ofList w)))
      else if c.isDigit then
        let w := cs.takeWhile isId
        let digits := w.filter (· != '_')
        let n ← match digits with
          | '0' :: 'x' :: hs =>
            if hs.isEmpty then throw ⟨p, "expected hexadecimal digits after `0x`"⟩
            hs.foldlM (init := 0) fun a h => match hexVal h with
              | some v => pure (a * 16 + v)
              | none => throw ⟨p, s!"invalid number `{String.ofList w}`"⟩
          | ds => ds.foldlM (init := 0) fun a d =>
              if d.isDigit then pure (a * 10 + (d.toNat - 48))
              else throw ⟨p, s!"invalid number `{String.ofList w}`"⟩
        if n ≥ 2 ^ 64 then throw ⟨p, s!"`{String.ofList w}` does not fit in u64"⟩
        go (cs.drop w.length) (adv p w.length) (acc.push (p, .int n))
      else if c == '"' then
        let w := rest.takeWhile (fun c => c != '"' && c != '\n')
        match rest.drop w.length with
        | '"' :: tail => go tail (adv p (w.length + 2)) (acc.push (p, .str (String.ofList w)))
        | _ => throw ⟨p, "unterminated string"⟩
      else
        match symbols.find? (fun s => s.toList.isPrefixOf cs) with
        | some s => go (cs.drop s.length) (adv p s.length) (acc.push (p, .sym s))
        | none => throw ⟨p, s!"unexpected character `{c}`"⟩

/-! ## Parser -/

structure PState where
  toks : Array (Pos × Tok)
  i : Nat := 0

abbrev P := StateT PState (Except Diag)

private def peek : P Tok := do let s ← get; return (s.toks.getD s.i default).2
private def peek2 : P Tok := do
  let s ← get; return (s.toks[s.i + 1]?.map (·.2)).getD .eof
private def here : P Pos := do let s ← get; return (s.toks.getD s.i default).1
private def next : P Tok := do let t ← peek; modify fun s => { s with i := s.i + 1 }; return t
private def failAt {α} (p : Pos) (m : String) : P α := throw ⟨p, m⟩

private def isSym (s : String) : P Bool := return (← peek) == .sym s
private def isKw (s : String) : P Bool := return (← peek) == .ident s
private def eatSym (s : String) : P Bool := do
  if ← isSym s then discard next; return true else return false
private def eatKw (s : String) : P Bool := do
  if ← isKw s then discard next; return true else return false
private def expectSym (s : String) : P Unit := do
  unless ← eatSym s do failAt (← here) s!"expected `{s}`, found {(← peek).show}"
private def expectKw (s : String) : P Unit := do
  unless ← eatKw s do failAt (← here) s!"expected `{s}`, found {(← peek).show}"

def reserved : List String :=
  ["program", "error", "const", "state", "invariant", "fn", "instruction", "permissionless",
   "accounts", "ensures", "mut", "init", "let", "if", "else", "for", "in", "require", "fail",
   "true", "false", "old", "return"]

private def ident (what : String) : P (Pos × String) := do
  let p ← here
  match ← next with
  | .ident s =>
    if reserved.contains s then failAt p s!"expected {what}, found keyword `{s}`"
    return (p, s)
  | t => failAt p s!"expected {what}, found {t.show}"

private def ty : P Ty := do
  let (p, s) ← ident "a type"
  match s with
  | "u64" => return .u64
  | "bool" => return .bool
  | "pubkey" => return .pubkey
  | _ => failAt p s!"unknown type `{s}` (types are u64, bool and pubkey)"

/-- Comma-separated items up to `close`, trailing comma allowed. -/
private partial def sepList {α} (close : String) (item : P α) : P (List α) := do
  let mut out : Array α := #[]
  repeat
    if ← eatSym close then break
    out := out.push (← item)
    unless ← eatSym "," do
      expectSym close
      break
  return out.toList

private def param : P Param := do
  let (p, n) ← ident "a name"
  expectSym ":"
  return ⟨p, n, ← ty⟩

private def binLevels : List (List (String × BinOp)) :=
  [ [("==>", .imp)], [("||", .or)], [("&&", .and)],
    [("==", .eq), ("!=", .ne), ("<=", .le), (">=", .ge), ("<", .lt), (">", .gt)],
    [("+", .add), ("-", .sub)], [("*", .mul), ("/", .div), ("%", .mod)] ]

mutual
partial def expr : P SExpr := level binLevels

private partial def level : List (List (String × BinOp)) → P SExpr
  | [] => unary
  | ops :: tighter => do
    let mut lhs ← level tighter
    let isCmp := ops.any (·.1 == "==")
    let mut count := 0
    repeat
      let p ← here
      match ← peek with
      | .sym s =>
        match ops.find? (·.1 == s) with
        | some (_, op) =>
          if isCmp && count > 0 then
            failAt p "comparisons cannot be chained; join them with `&&`"
          discard next
          if op == .imp then
            return .bin p op lhs (← level (ops :: tighter))
          lhs := .bin p op lhs (← level tighter)
          count := count + 1
        | none => break
      | _ => break
    return lhs

private partial def unary : P SExpr := do
  let p ← here
  if ← eatSym "!" then return .not p (← unary)
  if ← isSym "-" then failAt p "values are unsigned; there is no unary minus"
  let mut e ← atom
  while ← isSym "." do
    let p ← here
    discard next
    let q ← here
    match ← next with
    | .ident f => e := .field p e f
    | t => failAt q s!"expected a field name, found {t.show}"
  return e

private partial def atom : P SExpr := do
  let p ← here
  match ← next with
  | .int n => return .int p n
  | .str s => return .str p s
  | .ident "true" => return .bool p true
  | .ident "false" => return .bool p false
  | .ident "if" => iteTail p
  | .ident s =>
    if ← eatSym "(" then
      if reserved.contains s && s != "old" then failAt p s!"unexpected keyword `{s}`"
      return .call p s (← sepList ")" expr)
    if reserved.contains s then failAt p s!"expected an expression, found keyword `{s}`"
    return .name p s
  | .sym "(" => let e ← expr; expectSym ")"; return e
  | t => failAt p s!"expected an expression, found {t.show}"

private partial def iteTail (p : Pos) : P SExpr := do
  let c ← expr
  let a ← block
  unless ← eatKw "else" do failAt (← here) "an `if` used as a value needs an `else`"
  let q ← here
  let b ← if ← eatKw "if" then iteTail q else block
  return .ite p c a b

/-- `{ let x = e; ... value }` -/
partial def block : P SExpr := do
  let p ← here
  expectSym "{"
  let mut lets := #[]
  while ← isKw "let" do
    discard next
    let (q, n) ← ident "a variable name"
    let t ← if ← eatSym ":" then some <$> ty else pure none
    expectSym "="
    let e ← expr
    expectSym ";"
    lets := lets.push (q, n, t, e)
  let e ← expr
  expectSym "}"
  return if lets.isEmpty then e else .block p lets.toList e
end

mutual
private partial def stmts : P (List SStmt) := do
  expectSym "{"
  let mut out := #[]
  repeat
    if ← eatSym "}" then break
    out := out.push (← stmt)
  return out.toList

private partial def ifStmt (p : Pos) : P SStmt := do
  let c ← expr
  let t ← stmts
  if ← eatKw "else" then
    let q ← here
    if ← eatKw "if" then return .ite p c t [← ifStmt q]
    return .ite p c t (← stmts)
  return .ite p c t []

private partial def stmt : P SStmt := do
  let p ← here
  if ← eatKw "let" then
    let m ← eatKw "mut"
    let (_, n) ← ident "a variable name"
    let t ← if ← eatSym ":" then some <$> ty else pure none
    expectSym "="
    let e ← expr
    expectSym ";"
    return .let p m n t e
  if ← eatKw "require" then
    let e ← expr
    unless ← eatKw "else" do failAt (← here) "expected `else ErrorName` after the condition"
    let (_, n) ← ident "an error name"
    expectSym ";"
    return .require p e n
  if ← eatKw "fail" then
    let (_, n) ← ident "an error name"
    expectSym ";"
    return .fail p n
  if ← eatKw "if" then return ← ifStmt p
  if ← eatKw "for" then
    let (_, v) ← ident "a loop variable"
    expectKw "in"
    let lo ← expr
    expectSym ".."
    let hi ← expr
    return .for p v lo hi (← stmts)
  if (← peek2) == .sym "(" then
    if ← eatKw "move_lamports" then
      expectSym "("
      let (_, a) ← ident "an account"; expectSym ","
      let (_, b) ← ident "an account"; expectSym ","
      let e ← expr
      expectSym ")"; expectSym ";"
      return .move p a b e
    if ← eatKw "close" then
      expectSym "("
      let (_, a) ← ident "an account"; expectSym ","
      let (_, b) ← ident "an account"
      expectSym ")"; expectSym ";"
      return .close p a b
  let target ← unary
  let q ← here
  let op ← match ← next with
    | .sym "=" => pure none
    | .sym "+=" => pure (some .add)
    | .sym "-=" => pure (some .sub)
    | .sym "*=" => pure (some .mul)
    | .sym "/=" => pure (some .div)
    | .sym "%=" => pure (some .mod)
    | t => failAt q s!"expected an assignment, found {t.show}"
  let e ← expr
  expectSym ";"
  return .assign p target op e
end

private def clause : P SClause := do
  let p ← here
  let mut name := none
  if let .ident s := ← peek then
    if (← peek2) == .sym ":" then
      discard next; discard next
      name := some s
  return ⟨p, name, ← expr⟩

private partial def stateDecl (p : Pos) : P StateDecl := do
  let (_, n) ← ident "a state name"
  expectSym "{"
  let mut fields := #[]
  let mut invs := #[]
  repeat
    if ← eatSym "}" then break
    if ← eatKw "invariant" then invs := invs.push (← clause)
    else fields := fields.push (← param)
    unless ← eatSym "," do
      expectSym "}"
      break
  return ⟨p, n, fields.toList, invs.toList⟩

private def account : P AccountDecl := do
  let p ← here
  let init ← eatKw "init"
  let m ← eatKw "mut"
  let (_, n) ← ident "an account name"
  expectSym ":"
  let (_, k) ← ident "an account kind"
  return ⟨p, m || init, init, n, k⟩

private partial def instrDecl (p : Pos) (permissionless : Bool) : P InstrDecl := do
  let (_, n) ← ident "an instruction name"
  let args ← if ← eatSym "(" then sepList ")" param else pure []
  expectKw "accounts"
  expectSym "{"
  let accs ← sepList "}" account
  let mut ens := #[]
  while ← eatKw "ensures" do
    ens := ens.push (← clause)
    discard <| eatSym ","
  return ⟨p, permissionless, n, args, accs, ens.toList, ← stmts⟩

private partial def programDecl : P ProgramDecl := do
  let p ← here
  expectKw "program"
  let (_, name) ← ident "a program name"
  expectSym "{"
  let mut d : ProgramDecl := ⟨p, name, [], [], [], [], []⟩
  repeat
    if ← eatSym "}" then break
    let q ← here
    match ← next with
    | .ident "error" =>
      expectSym "{"
      d := { d with errors := d.errors ++ (← sepList "}" (ident "an error name")) }
    | .ident "const" =>
      let (_, n) ← ident "a constant name"
      expectSym ":"
      let t ← ty
      expectSym "="
      let e ← expr
      expectSym ";"
      d := { d with consts := d.consts ++ [(q, n, t, e)] }
    | .ident "state" => d := { d with states := d.states ++ [← stateDecl q] }
    | .ident "fn" =>
      let (_, n) ← ident "a function name"
      expectSym "("
      let ps ← sepList ")" param
      expectSym "->"
      let r ← ty
      d := { d with fns := d.fns ++ [⟨q, n, ps, r, ← block⟩] }
    | .ident "instruction" => d := { d with instrs := d.instrs ++ [← instrDecl q false] }
    | .ident "permissionless" =>
      expectKw "instruction"
      d := { d with instrs := d.instrs ++ [← instrDecl q true] }
    | t => failAt q s!"expected a declaration (error, const, state, fn, instruction), found {t.show}"
  unless (← peek) == .eof do failAt (← here) s!"unexpected {(← peek).show} after the program"
  return d

def parse (src : String) : Except Diag ProgramDecl := do
  let toks ← lex src
  let (d, _) ← programDecl.run { toks }
  return d

end CrustSVM.Frontend
