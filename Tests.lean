import CrustSVM

/-! # Test suite (`lake test`)

Frontend diagnostics, compile-time semantics, and negative tests of the artifact checker and of
the prover: a checker that accepts everything would pass every positive test. -/

open CrustSVM CrustSVM.Core CrustSVM.Frontend
open LeanSVM.Compiler.CertifiedElf (checkElfImage)

initialize failures : IO.Ref Nat ← IO.mkRef 0

def expect (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  let _ ← (← IO.getStdout).flush
  if ok then IO.println s!"ok    {name}"
  else
    failures.modify (· + 1)
    IO.println s!"FAIL  {name}  {detail}"

def rejects (name src want : String) : IO Unit :=
  match compileSource src with
  | .ok _ => expect name false "was accepted"
  | .error d => expect name ((d.msg.splitOn want).length > 1) s!"got: {d.msg}"

/-- A program with one state account and the given instruction tail. -/
def prog (tail : String) : String :=
  "program t { error { E } state S { a: u64, k: pubkey, on: bool, }\n" ++ tail ++ "\n}"
def withBody (body : String) (ens : String := "") : String :=
  prog s!"instruction go(x: u64) accounts \{ mut s: S, k: Signer } {ens} \{ {body} }"

/-- Run instruction `go(x)` on a state whose `a` is `a0`; `none` on failure. -/
def eval (src : String) (a0 x : UInt64) : Option UInt64 := do
  let out ← (compileSource src).toOption
  let i ← out.instrs.head?
  let pid := List.replicate 32 (3 : UInt8)
  let sd ← out.decl.states.head?
  let key (b : UInt8) := List.replicate 32 b
  let s : Tester.Acct := ⟨key 1, pid, 5, Tester.bytesOf (stateDisc sd) ++ Tester.bytesOf a0 ++ key 2 ++ Tester.bytesOf 0, false, true⟩
  let k : Tester.Acct := ⟨key 2, key 0, 5, [], true, false⟩
  let c : Tester.Case := ⟨"go", "", [s, k], none, Tester.bytesOf i.handler.disc ++ Tester.bytesOf x⟩
  match (Tester.runCase out.program c pid).1 with
  | .ok st => some (st.post.cells 0 12)
  | .error _ => none

def evals (name body : String) (cases : List (UInt64 × UInt64 × Option UInt64)) : IO Unit :=
  for (a, x, want) in cases do
    let got := eval (withBody body) a x
    expect s!"{name} a={a} x={x}" (got == want) s!"got {got}, want {want}"

def max64 : UInt64 := 0xffffffffffffffff

def frontendTests : IO Unit := do
  rejects "unknown field" (withBody "s.nope = 1;") "nope"
  rejects "unknown name" (withBody "s.a = y;") "y"
  rejects "type mismatch" (withBody "s.a = true;") "u64"
  rejects "assign to immutable" (withBody "let y = 1; y = 2;") "mut"
  rejects "write to read-only account"
    (prog "instruction go accounts { s: S, k: Signer } { s.a = 1; }") "mut"
  rejects "unknown error" (withBody "require x > 0 else Nope;") "Nope"
  rejects "loop bound" (withBody "for i in 0..100 { s.a += i; }") "64"
  rejects "literal too large" (withBody "s.a = 18446744073709551616;") "does not fit"
  rejects "old outside a spec" (withBody "s.a = old(s.a);") "old"
  rejects "missing brace" "program t { state S { a: u64 " "end of file"
  rejects "built-in field name" "program t { state S { owner: pubkey, } instruction go accounts { mut s: S } { } }" "built-in"
  match compileSource (prog "instruction go accounts { mut s: S } { s.a = 1; }") with
  | .ok o => expect "missing signer is linted" (o.warns.any fun w => (w.msg.splitOn "igner").length > 1)
  | .error d => expect "missing signer is linted" false d.msg

def semanticsTests : IO Unit := do
  evals "add" "s.a += x;" [(1, 2, some 3), (max64, 0, some max64), (max64, 1, none)]
  evals "sub" "s.a -= x;" [(3, 3, some 0), (3, 4, none)]
  evals "mul" "s.a *= x;" [(3, 4, some 12), (0, max64, some 0), (0x100000000, 0x100000000, none), (max64, 1, some max64)]
  evals "div" "s.a /= x;" [(7, 2, some 3), (7, 0, none)]
  evals "mod" "s.a %= x;" [(7, 2, some 1), (7, 0, none)]
  evals "loop" "let mut t = 0; for i in 0..4 { t += i * x; } s.a = t;" [(0, 5, some 30)]
  evals "if" "if x > 10 { s.a = 1; } else { s.a = 2; }" [(0, 11, some 1), (0, 10, some 2)]
  evals "require" "require x != 7 else E; s.a = x;" [(0, 7, none), (0, 8, some 8)]
  evals "min max" "s.a = min(max(s.a, x), 100);" [(1, 50, some 50), (500, 1, some 100)]

def signerTests : IO Unit := do
  let src := withBody "s.a += x;"
  let some out := (compileSource src).toOption | expect "signer setup" false
  let pid := List.replicate 32 (3 : UInt8)
  let clauses := (Tester.testProgram · pid 500 1 1 |>.violations.map (·.clause))
  expect "each Signer gets an obligation" <|
    out.instrs.map (·.spec.ensures.map (·.name)) == [["k_signed"]]
  expect "signature clause holds" (clauses out).isEmpty
  -- Simulate a frontend that forgets the check: the generated clause has to notice.
  let drop (h : Handler) : Handler := { h with body := h.body.filter fun
    | .require (.flag 1 1) _ => false | _ => true }
  let broken := { out with program := { out.program with handlers := out.program.handlers.map drop } }
  expect "a forgotten signature check is caught" (clauses broken == ["k_signed"])
  rejects "signature property in an invariant"
    "program t { state S { a: u64, invariant i: a.is_signer } instruction go accounts { mut s: S } { } }"
    "invariant"

/-- Every bit of evidence in an artifact has to matter to `check`. -/
def checkerTests : IO Unit := do
  let some out := (compileSource (withBody "s.a += x;")).toOption | expect "checker setup" false
  let p := out.program
  let .ok a := build p | expect "checker setup" false "did not build"
  expect "artifact accepted" (a.check p)
  -- ELF: flip one bit at a time through the header and code.
  let mut missed := []
  for i in [0:a.elf.size] do
    let b := a.elf.data[i]!
    let bad := { a with elf := ⟨a.elf.data.set! i (b ^^^ 1)⟩ }
    if checkElfImage bad.elf a.insns a.optProg.rodata then missed := i :: missed
  expect s!"every one-bit ELF change rejected ({a.elf.size} positions)" missed.isEmpty s!"accepted at {missed}"
  expect "truncated ELF rejected" (!{ a with elf := a.elf.extract 0 (a.elf.size - 8) }.check p)
  -- A valid artifact for a different program is not an artifact for this one.
  for (n, body) in [("wrong operator", "s.a -= x;"), ("missing store", "let y = s.a + x;"),
      ("extra check", "require x > 0 else E; s.a += x;")] do
    match compileSource (withBody body) with
    | .ok o =>
      match build o.program with
      | .ok a' => expect s!"swapped artifact rejected: {n}" (!a'.check p)
      | .error e => expect s!"swapped artifact rejected: {n}" false e
    | .error d => expect s!"swapped artifact rejected: {n}" false d.msg
  match build p with
  | .ok a' => expect "build is deterministic" (a'.elf.data == a.elf.data)
  | .error e => expect "build is deterministic" false e

/-- Each case runs the real command in its own process: one Lean environment per run. -/
def proverTests : IO Unit := IO.FS.withTempDir fun dir => do
  let some bin := (← IO.appPath).parent | return
  let run (stem src : String) (proofs : Option String := none) : IO (Bool × String) := do
    let f := dir / s!"{stem}.crust"
    IO.FS.writeFile f src
    if let some t := proofs then IO.FS.writeFile (dir / s!"{stem}.proof.lean") t
    let r ← IO.Process.output { cmd := (bin / "crust-svm").toString, args := #["prove", f.toString] }
    return (r.exitCode == 0, r.stdout ++ r.stderr)
  let has (s t : String) := (s.splitOn t).length > 1
  let good := withBody "s.a += x;" "ensures up: s.a == old(s.a) + x"
  let bad := withBody "s.a += x;" "ensures up: s.a == old(s.a) + x ensures wrong: s.a > old(s.a)"
  let hdr (f : String) := s!"import CrustSVM\ncrust_file \"{f}.crust\"\n"
  let refused (name stem src : String) (proofs : Option String) (why : String) : IO Unit := do
    let (ok, log) ← run stem src proofs
    -- insist on the intended reason, so that a typo in the proof file cannot pass the test
    expect name (!ok && has log "NOT verified" && has log why) log
  let (ok, log) ← run "good" good
  expect "true clause proved" (ok && has log "verified: 2/2") log
  let (ok, log) ← run "bad" bad
  expect "false clause not proved" (!ok && has log "proved  go.up" && has log "FAILED  go.wrong") log
  expect "false clause has a counterexample" <| (compileSource bad).toOption.any fun o =>
    (Tester.testProgram o (List.replicate 32 3) 500 1 1).violations.map (·.clause) == ["wrong"]
  let (ok, log) ← run "manual" good (some <| hdr "manual" ++
    "theorem t.go.up.proof : t.go.up := by crust_unfold t.go.up; crust_finish\ncrust_verify t\n")
  expect "manual proof accepted" (ok && has log "using proofs from") log
  refused "sorry rejected" "sorried" bad (some <| hdr "sorried" ++
    "theorem t.go.wrong.proof : t.go.wrong := sorry\ncrust_verify t\n") "FAILED  go.wrong"
  refused "axiom rejected" "axiomatic" bad (some <| hdr "axiomatic" ++
    "axiom t.go.wrong.proof : t.go.wrong\ncrust_verify t\n") "FAILED  go.wrong"
  refused "forged `verified` rejected" "forged" bad (some <| hdr "forged" ++
    "axiom cheat : False\ntheorem t.verified : CrustSVM.Verified t.program t.specs := cheat.elim\n") "0/3"
  -- `Account` promises nothing about signatures, so a clause that claims one needs a real check.
  let acct (body : String) := prog s!"permissionless instruction go accounts \{ mut s: S, k: Account } \
    ensures signed: s.k == k.key && k.is_signer \{ require s.k == k.key else E; {body} s.a = 1; }"
  refused "unchecked signature not provable" "unsigned" (acct "") none "FAILED  go.signed"
  let (ok, log) ← run "signed" (acct "require k.is_signer else E;")
  expect "checked signature provable" (ok && has log "verified: 1/1") log
  -- Proving a different, true specification must not count for this file.
  IO.FS.writeFile (dir / "other.crust") good
  refused "proof about another program rejected" "swap" bad (some <| hdr "other" ++ "crust_verify t\n")
    "did not load"

def main : IO UInt32 := do
  frontendTests
  semanticsTests
  signerTests
  checkerTests
  proverTests
  let n ← failures.get
  IO.println (if n == 0 then "all tests passed" else s!"{n} test(s) failed")
  return if n == 0 then 0 else 1
