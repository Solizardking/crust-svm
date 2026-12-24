import CrustSVM.Frontend.Elab
import CrustSVM.Tester

/-! # Anchor-format IDL and human-readable Core -/

namespace CrustSVM.Idl

open CrustSVM.Core CrustSVM.Frontend
open Lean (Json)

/-- `bool` is stored and passed as an 8-byte word, so clients must encode it as `u64`. -/
private def tyJson : Ty → Json
  | .pubkey => "pubkey" | _ => "u64"

private def disc (tag n : String) : Json :=
  Json.arr ((discriminator tag n).map fun (b : UInt8) => (Json.num b.toNat)).toArray

def idl (out : Output) (address : String) : Json :=
  let fields (ps : List Param) := Json.arr <| (ps.map fun p =>
    Json.mkObj [("name", p.name), ("type", tyJson p.ty)]).toArray
  Json.mkObj [
    ("address", address),
    ("metadata", Json.mkObj [("name", out.program.name), ("version", "0.1.0"), ("spec", "0.1.0"),
      ("description", "Compiled by crust-svm")]),
    ("instructions", Json.arr (out.instrs.map fun i => Json.mkObj [
      ("name", i.handler.name), ("discriminator", disc "global" i.handler.name),
      ("accounts", Json.arr (i.accs.map fun a => Json.mkObj <|
        [("name", Json.str a.decl.name)] ++
        (if a.decl.isMut then [("writable", Json.bool true)] else []) ++
        match a.kind with
        | .signer => [("signer", Json.bool true)]
        | .clock => [("address", Json.str clockId)]
        | _ => []).toArray),
      ("args", fields i.decl.args)]).toArray),
    ("accounts", Json.arr (out.decl.states.map fun s => Json.mkObj [
      ("name", s.name), ("discriminator", disc "account" s.name)]).toArray),
    ("types", Json.arr (out.decl.states.map fun s => Json.mkObj [
      ("name", s.name), ("type", Json.mkObj [("kind", "struct"), ("fields", fields s.fields)])]).toArray),
    ("errors", Json.arr (out.errors.map fun (n, c) => Json.mkObj [
      ("code", Json.num c.toNat), ("name", n)]).toArray)]

/-! ## Core printer -/

def cellName (i : Instr) (a w : Nat) : String :=
  if a == i.accs.length then
    match i.args.find? (fun (_, t, k) => k ≤ w && w < k + t.words) with
    | some (n, t, k) => if t.words == 1 then n else s!"{n}[{w - k}]"
    | none => if w == 0 then "ix.len" else if w == 1 then "ix.discriminator"
      else s!"program_id[{w - 2 - i.handler.nArgs}]"
  else match i.accs[a]? with
    | none => s!"account{a}[{w}]"
    | some x =>
      let n := x.decl.name
      if w ≥ wKey && w < wKey + 4 then s!"{n}.key[{w - wKey}]"
      else if w ≥ wOwner && w < wOwner + 4 then s!"{n}.owner[{w - wOwner}]"
      else if w == wLamports then s!"{n}.lamports"
      else if w == wLen then s!"{n}.data_len"
      else match x.kind with
        | .clock => if w == 15 then s!"{n}.unix_timestamp" else s!"{n}.data[{w - 11}]"
        | .state s =>
          if w == wDisc then s!"{n}.discriminator"
          else match s.fields.find? (fun f => match fieldOffset s f.name with
              | some (k, t) => k ≤ w && w < k + t.words | none => false) with
            | some f => match fieldOffset s f.name with
              | some (k, t) => if t.words == 1 then s!"{n}.{f.name}" else s!"{n}.{f.name}[{w - k}]"
              | none => s!"{n}[{w}]"
            | none => s!"{n}[{w}]"
        | _ => s!"{n}.data[{w - 11}]"

private def arithSym : ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
private def relSym : RelOp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def expr (i : Instr) : Expr → String
  | .lit v => toString v
  | .var x => s!"%{x}"
  | .cell a w => cellName i a w
  | .flag a k =>
    let n := (i.accs[a]?.map (·.decl.name)).getD s!"account{a}"
    s!"{n}.{if k == 1 then "is_signer" else if k == 2 then "is_writable" else s!"flag{k}"}"
  | .arith op a b => s!"({expr i a} {arithSym op} {expr i b})"
  | .rel op a b => s!"({expr i a} {relSym op} {expr i b})"
  | .not a => s!"!{expr i a}"
  | .and a b => s!"({expr i a} && {expr i b})"
  | .or a b => s!"({expr i a} || {expr i b})"
  | .ite c a b => s!"(if {expr i c} then {expr i a} else {expr i b})"

partial def stmt (i : Instr) (ind : String) : Stmt → String
  | .set x e => s!"{ind}%{x} := {expr i e}\n"
  | .store a w e => s!"{ind}{cellName i a w} := {expr i e}\n"
  | .require e c => s!"{ind}require {expr i e} else {c}\n"
  | .ite c t e =>
    let body := fun ss => String.join (ss.map (stmt i (ind ++ "  ")))
    s!"{ind}if {expr i c}\n{body t}" ++ (if e.isEmpty then "" else s!"{ind}else\n{body e}")

/-- The Core program, which is the input to every theorem, with source names restored. -/
def core (out : Output) : String :=
  String.join <| out.instrs.map fun i =>
    s!"instruction {i.handler.name}  // discriminator {Tester.hex (discriminator "global" i.handler.name)}\n" ++
    String.join (i.handler.body.map (stmt i "  ")) ++ "\n"

/-- Make a failed proof goal readable: source names for state words, no solver diagnostics, and no
    repeated or purely bounding hypotheses. -/
def explainGoal (i : Instr) (t : String) : String := Id.run do
  let mut t := ((t.splitOn "[grind] Goal diagnostics").head?).getD t
  t := (((t.replace "`grind` failed" "").replace "↑" "").replace "CrustSVM." "")
  for a in [0:i.accs.length + 1] do
    for k in [0:80] do
      let w := 79 - k
      let n := cellName i a w
      for (st, tag) in [("s", ""), ("pre", ""), ("post", "'")] do
        t := (t.replace s!"({st}.cells {a} {w})" (n ++ tag)).replace s!"{st}.cells {a} {w}" (n ++ tag)
  for a in i.accs do
    for (k, f) in [(1, "is_signer"), (2, "is_writable")] do
      for st in ["s", "pre", "post"] do
        t := (t.replace s!"({st}.flags {a.idx} {k})" s!"{a.decl.name}.{f}").replace
          s!"{st}.flags {a.idx} {k}" s!"{a.decl.name}.{f}"
  let mut seen : List String := []
  for l in t.splitOn "\n" do
    let body := match l.splitOn " : " with | h :: r@(_ :: _) => if h.startsWith "h" then " : ".intercalate r else l | _ => l
    let noise := body.trimAscii.isEmpty || body.startsWith "case " || seen.contains body ||
      (l.startsWith "h" && ((body.splitOn "< 18446744073709551616").length > 1 ||
        ["discriminator", "data_len", ".owner[", ".vars", ".key["].any
          fun k => (body.splitOn k).length > 1))
    unless noise do seen := seen ++ [body]
  return "\n".intercalate (seen.map ("    " ++ ·))

end CrustSVM.Idl
