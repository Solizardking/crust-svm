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
  let pidSpec := prog "permissionless instruction go accounts { mut s: S } ensures pid_ok: s.k == program_id && s.owner == program_id { s.k = program_id; }"
  let (ok, log) ← run "pidspec" pidSpec
  expect "program_id in ensures proved end-to-end" (ok && has log "verified: 1/1") log


def warnsWith (name src want : String) : IO Unit :=
  match compileSource src with
  | .ok o => expect name (o.warns.any fun w => (w.msg.splitOn want).length > 1) s!"warns: {o.warns.map (·.msg)}"
  | .error d => expect name false d.msg

def noWarnWith (name src unwanted : String) : IO Unit :=
  match compileSource src with
  | .ok o => expect name (!(o.warns.any fun w => (w.msg.splitOn unwanted).length > 1)) s!"unexpected warnings: {o.warns.map (·.msg)}"
  | .error d => expect name false d.msg

def runErr (p : Core.Program) (c : Tester.Case) (pid : List UInt8) : Option UInt64 :=
  match (Tester.runCase p c pid).1 with
  | .error code => some code
  | .ok _ => none

def tcbAuditTests : IO Unit := do
  -- 1. Confirmed elaborator bug regressions & paired positive controls
  -- F1: `program_id` in `ensures` + built-in `U64_MAX` / `program_id` reservation across all scopes
  rejects "program_id in state invariant rejected"
    (prog "state BadInv { k: pubkey, invariant p: k == program_id, } instruction go accounts { mut s: S, k: Signer } { s.a = 1; }")
    "only mention the fields of its own state"
  rejects "const redefines U64_MAX"
    (prog "const U64_MAX: u64 = 0; instruction go accounts { mut s: S, k: Signer } { s.a = U64_MAX; }")
    "built-in"
  rejects "const redefines program_id"
    (prog "const program_id: pubkey = \"11111111111111111111111111111111\"; instruction go accounts { mut s: S, k: Signer } { s.k = program_id; }")
    "built-in"
  rejects "state field named U64_MAX"
    "program t { state Bad { U64_MAX: u64, } instruction go accounts { mut s: Bad } { } }"
    "built-in"
  rejects "fn named U64_MAX"
    (prog "fn U64_MAX(x: u64) -> u64 { x } instruction go accounts { mut s: S, k: Signer } { s.a = 1; }")
    "built-in"
  rejects "fn param named program_id"
    (prog "fn f(program_id: pubkey) -> pubkey { program_id } instruction go accounts { mut s: S, k: Signer } { s.a = 1; }")
    "built-in"
  rejects "account named program_id"
    (prog "instruction go accounts { mut s: S, program_id: Signer } { s.a = 1; }")
    "built-in"
  rejects "argument named U64_MAX"
    (prog "instruction go(U64_MAX: u64) accounts { mut s: S, k: Signer } { s.a = U64_MAX; }")
    "built-in"
  rejects "stmt let shadows U64_MAX"
    (withBody "let U64_MAX = 0; s.a = U64_MAX;")
    "built-in"
  rejects "block let shadows program_id"
    (withBody "s.a = if true { let program_id = 1; program_id } else { 0 };")
    "built-in"
  rejects "for loop shadows U64_MAX"
    (withBody "for U64_MAX in 0..2 { s.a += U64_MAX; }")
    "built-in"

  -- F2: expression-block `let` type annotation & account-name shadowing + `for` account shadowing
  rejects "block let type annotation mismatch"
    (prog "fn bad(x: u64) -> u64 { let y: bool = x + 1; 0 } instruction go(x: u64) accounts { mut s: S, k: Signer } { s.a = bad(x); }")
    "declared bool, found u64"
  evals "block let matching type annotation"
    "s.a = if true { let y: u64 = x + 2; y * 3 } else { 0 };" [(0, 4, some 18)]
  rejects "block let shadows account"
    (withBody "s.a = if true { let s = 5; s } else { 0 };")
    "already the name of an account"
  rejects "for variable shadows account"
    (withBody "for s in 0..3 { s.a += s; }")
    "already the name of an account"

  -- F3: dead state invariants validated even when no instruction uses that state
  rejects "unused state invariant unknown identifier"
    (prog "state Unused { x: u64, invariant bad: missing == 1, } instruction go accounts { mut s: S, k: Signer } { s.a = 1; }")
    "unknown name"
  rejects "unused state invariant non-formula"
    (prog "state Unused { x: u64, invariant bad: x + 1, } instruction go accounts { mut s: S, k: Signer } { s.a = 1; }")
    "expected a formula"
  rejects "unused state duplicate invariant name"
    (prog "state Unused { x: u64, invariant dup: x > 0, invariant dup: x < 10, } instruction go accounts { mut s: S, k: Signer } { s.a = 1; }")
    "duplicate invariant name"

  -- F4: scope-isolated unused-argument and unused-account lints
  warnsWith "let-shadowed unused argument is linted"
    (prog "permissionless instruction go(x: u64) accounts { mut s: S } ensures s.a == 1 { let x = 1; s.a = x; }")
    "argument `x` is never used"
  noWarnWith "argument read on RHS of shadowing let is not linted"
    (prog "permissionless instruction go(x: u64) accounts { mut s: S } ensures s.a == x + 1 { let x = x + 1; s.a = x; }")
    "argument `x` is never used"
  warnsWith "for-shadowed unused argument is linted"
    (prog "permissionless instruction go(x: u64) accounts { mut s: S } ensures s.a >= old(s.a) { for x in 0..2 { s.a += x; } }")
    "argument `x` is never used"
  warnsWith "inlined fn parameter does not mask unused caller argument"
    (prog "fn inc(x: u64) -> u64 { x + 1 } permissionless instruction go(x: u64) accounts { mut s: S } ensures s.a == 2 { s.a = inc(1); }")
    "argument `x` is never used"
  warnsWith "constant in ensures does not mask unused account of same name"
    (prog "const c: u64 = 7; permissionless instruction go accounts { mut s: S, c: Account } ensures s.a == c { s.a = 7; }")
    "account `c` is never used"
  noWarnWith "account field in ensures counts as account use"
    (prog "permissionless instruction go accounts { mut s: S, c: Account } ensures c.lamports == old(c.lamports) && s.a == 7 { s.a = 7; }")
    "account `c` is never used"

  -- F5: accurate arity diagnostics on built-in `min`, `max` and `old`
  rejects "min wrong arity reports argument count"
    (withBody "s.a = min(1, 2, 3);")
    "takes 2 arguments, found 3"
  rejects "max wrong arity reports argument count"
    (withBody "s.a = max(1);")
    "takes 2 arguments, found 1"
  rejects "old wrong arity reports argument count"
    (withBody "s.a = 1;" "ensures old(s.a, s.a) == 1")
    "takes 1 argument, found 2"

  -- 2. Parser, lexer, duplicate & boundary adversarial checks
  rejects "chained comparison rejected" (withBody "require 0 < x < 10 else E;") "chained"
  rejects "unary minus rejected" (withBody "s.a = -1;") "unsigned"
  rejects "hex u64 overflow rejected" (withBody "s.a = 0x1_0000_0000_0000_0000;") "does not fit"
  evals "hex u64 max with underscores" "s.a = 0xffff_ffff_ffff_ffff - x;" [(0, 5, some (max64 - 5))]
  rejects "invalid base58 address rejected" (withBody "s.k = \"0OIl1111111111111111111111111111\";") "base58"
  rejects "non-constant initializer rejected" (prog "const C: u64 = if true { 1 } else { 2 }; instruction go accounts { mut s: S } { s.a = C; }") "not a constant expression"
  rejects "constant arithmetic overflow rejected" (prog "const C: u64 = U64_MAX + 1; instruction go accounts { mut s: S } { s.a = C; }") "always fails"
  rejects "duplicate error name" "program t { error { E, E } instruction go accounts { a: Account } { } }" "duplicate error"
  rejects "duplicate const name" (prog "const C: u64 = 1; const C: u64 = 2; instruction go accounts { mut s: S } { s.a = C; }") "duplicate constant"
  rejects "duplicate state name" "program t { state A { x: u64 } state A { y: u64 } instruction go accounts { s: A } { } }" "duplicate state"
  rejects "duplicate account name" (prog "instruction go accounts { s: S, s: S } { }") "duplicate account"
  rejects "duplicate argument name" (prog "instruction go(x: u64, x: u64) accounts { s: S } { }") "duplicate argument"
  rejects "account and argument share name" (prog "instruction go(s: u64) accounts { s: S } { }") "both an account and an argument"
  rejects "more than 16 accounts rejected"
    (prog "instruction go accounts { a0: Account, a1: Account, a2: Account, a3: Account, a4: Account, a5: Account, a6: Account, a7: Account, a8: Account, a9: Account, a10: Account, a11: Account, a12: Account, a13: Account, a14: Account, a15: Account, a16: Account } { }")
    "at most 16 accounts"
  rejects "forward fn call rejected"
    (prog "fn a(x: u64) -> u64 { b(x) } fn b(x: u64) -> u64 { x } instruction go(x: u64) accounts { mut s: S } { s.a = a(x); }")
    "unknown function"
  rejects "mutable Clock rejected"
    (prog "instruction go accounts { mut c: Clock } { }")
    "clock is read-only"
  rejects "init non-state rejected"
    (prog "instruction go accounts { init a: Account } { }")
    "only state accounts"
  rejects "move_lamports from non-state rejected"
    (prog "instruction go accounts { mut a: Account, mut s: S } { move_lamports(a, s, 1); }")
    "not a state account"

  -- 3. Checked arithmetic traps, non-erasure of `expr * 0`, short-circuiting & pubkey self-aliasing
  evals "trapping lhs in mul-by-zero still aborts" "s.a = (s.a + x) * 0;"
    [(10, 20, some 0), (max64, 1, none)]
  evals "short-circuit and guards div-by-zero" "s.a = if x != 0 && 100 / x > 5 { 1 } else { 2 };"
    [(0, 0, some 2), (0, 10, some 1), (0, 50, some 2)]
  evals "short-circuit or guards div-by-zero" "s.a = if x == 0 || 100 / x > 5 { 1 } else { 2 };"
    [(0, 0, some 1), (0, 10, some 1), (0, 50, some 2)]
  evals "hoisted if branch guards overflow" "s.a = if x == 0 { 9 } else { let y = U64_MAX / x; y - y + 4 };"
    [(0, 0, some 9), (0, 2, some 4)]

  -- 4. Account checks, ABI entry walk, Clock sysvar, bool normalization, close tombstoning & multi-handler slots
  let abiSrc :=
    "program abi {\n" ++
    "  error { E1, E2 }\n" ++
    "  state Box { v: u64, k1: pubkey, k2: pubkey, flag: bool, }\n" ++
    "  permissionless instruction init_box(flag: bool)\n" ++
    "    accounts { init b: Box }\n" ++
    "    ensures b.v == 0 && b.k1 == program_id\n" ++
    "  { b.k1 = program_id; b.flag = flag; }\n" ++
    "  instruction use_box(delta: u64)\n" ++
    "    accounts { mut b: Box, who: Signer, clk: Clock, mut sink: Account }\n" ++
    "    ensures b.owner == program_id\n" ++
    "  {\n" ++
    "    require who.key == who.key && b.k1 == b.k1 else E1;\n" ++
    "    b.k2 = b.k1;\n" ++
    "    b.k1 = b.k2;\n" ++
    "    b.v = (if b.flag { 10 } else { 0 }) + clk.slot + clk.epoch + clk.unix_timestamp + delta;\n" ++
    "  }\n" ++
    "  instruction shut\n" ++
    "    accounts { mut b: Box, who: Signer, mut dst: Account }\n" ++
    "    ensures b.lamports == 0\n" ++
    "  { require who.key == who.key else E2; close(b, dst); }\n" ++
    "}\n"
  match compileSource abiSrc with
  | .error d => expect "ABI test program compiles" false d.msg
  | .ok out =>
    expect "user error codes assign 6000, 6001" (out.errors == [("E1", 6000), ("E2", 6001)])
    let pid := List.replicate 32 (9 : UInt8)
    let key (b : UInt8) := List.replicate 32 b
    let clkKey := (base58Decode clockId).getD []
    let sd := out.decl.states.head!
    let hInit := (out.instrs[0]!).handler
    let hUse  := (out.instrs[1]!).handler
    let hShut := (out.instrs[2]!).handler

    -- 4a. Multi-handler slot cursor (`p.slots = 4`, `hInit.nAccs = 1`): `init_box` reads its bool arg & `program_id` accurately
    let dirtyBox : Tester.Acct := ⟨key 1, pid, 500, Tester.bytesOf 0 ++ Tester.bytesOf 999 ++ key 7 ++ key 8 ++ Tester.bytesOf 1, false, true⟩
    let cInitOk : Tester.Case := ⟨"init_box", "", [dirtyBox], none, Tester.bytesOf hInit.disc ++ Tester.bytesOf 1⟩
    match (Tester.runCase out.program cInitOk pid).1 with
    | .ok st =>
      expect "init zeroes dirty state fields" (st.post.cells 0 12 == 0)
      expect "multi-handler program_id matches pid" ((List.range 4).all fun k => st.post.cells 0 (13 + k) == (keyWords pid)[k]!)
      expect "multi-handler bool arg written" (st.post.cells 0 21 == 1)
    | .error e => expect "multi-handler init_box succeeds" false s!"err {e}"

    let cBadBool : Tester.Case := ⟨"init_box", "", [dirtyBox], none, Tester.bytesOf hInit.disc ++ Tester.bytesOf 2⟩
    expect "bool arg > 1 rejected with errIx" (runErr out.program cBadBool pid == some errIx)

    let cEmptyIx : Tester.Case := ⟨"init_box", "", [dirtyBox], none, []⟩
    expect "empty ix data rejected with errIx" (runErr out.program cEmptyIx pid == some errIx)

    let initAlready : Tester.Acct := { dirtyBox with data := Tester.bytesOf (stateDisc sd) ++ List.replicate 80 0 }
    expect "init rejects non-zero disc (3000)"
      (runErr out.program { cInitOk with accts := [initAlready] } pid == some codeAlreadyInit)

    -- 4b. `use_box`: test non-zero stored bool (`42` -> `true`), Clock fields (11, 13, 15), and every Anchor check code
    let validBoxData := Tester.bytesOf (stateDisc sd) ++ Tester.bytesOf 0 ++ pid ++ key 4 ++ Tester.bytesOf 42
    let accBox : Tester.Acct := ⟨key 1, pid, 500, validBoxData, false, true⟩
    let accWho : Tester.Acct := ⟨key 2, key 0, 100, [], true, false⟩
    let clkData := Tester.bytesOf 100 ++ Tester.bytesOf 0 ++ Tester.bytesOf 20 ++ Tester.bytesOf 0 ++ Tester.bytesOf 3000
    let accClk : Tester.Acct := ⟨clkKey, key 0, 1, clkData, false, false⟩
    let accSink : Tester.Acct := ⟨key 5, key 0, 50, [], false, true⟩
    let useIx := Tester.bytesOf hUse.disc ++ Tester.bytesOf 7
    let cUseOk : Tester.Case := ⟨"use_box", "", [accBox, accWho, accClk, accSink], none, useIx⟩
    match (Tester.runCase out.program cUseOk pid).1 with
    | .ok st =>
      expect "stored non-zero bool & Clock words (11,13,15) read accurately"
        (st.post.cells 0 12 == 10 + 100 + 20 + 3000 + 7)
      expect "pubkey self-copy preserves all 4 words"
        ((List.range 4).all fun k => st.post.cells 0 (13 + k) == (keyWords pid)[k]!)
    | .error e => expect "use_box valid case succeeds" false s!"err {e}"

    expect "missing account rejected (errKeys)"
      (runErr out.program { cUseOk with accts := [accBox, accWho, accClk] } pid == some errKeys)
    expect "too many accounts rejected (errKeys)"
      (runErr out.program { cUseOk with accts := [accBox, accWho, accClk, accSink, accSink] } pid == some errKeys)
    expect "duplicate account marker rejected (errDup)"
      (runErr out.program { cUseOk with dup := some (3, 0) } pid == some errDup)
    expect "wrong owner rejected (3007)"
      (runErr out.program { cUseOk with accts := [{ accBox with owner := key 8 }, accWho, accClk, accSink] } pid == some codeBadOwner)
    expect "wrong data length rejected (3003)"
      (runErr out.program { cUseOk with accts := [{ accBox with data := validBoxData ++ List.replicate 8 0 }, accWho, accClk, accSink] } pid == some codeBadLen)
    expect "wrong state discriminator rejected (3002)"
      (runErr out.program { cUseOk with accts := [{ accBox with data := Tester.bytesOf 12345 ++ validBoxData.drop 8 }, accWho, accClk, accSink] } pid == some codeBadDisc)
    expect "read-only mutable account rejected (3006)"
      (runErr out.program { cUseOk with accts := [{ accBox with writable := false }, accWho, accClk, accSink] } pid == some codeNotMutable)
    expect "unsigned Signer rejected (3010)"
      (runErr out.program { cUseOk with accts := [accBox, { accWho with signer := false }, accClk, accSink] } pid == some codeNotSigner)
    expect "fake Clock address rejected (3015)"
      (runErr out.program { cUseOk with accts := [accBox, accWho, { accClk with key := key 6 }, accSink] } pid == some codeBadSysvar)

    let baseMem := Tester.memOf (Tester.serialize cInitOk pid)
    let overLenBytes := Tester.bytesOf (maxDataLen + 1)
    let overMem : Mem := fun a =>
      let off := (a - Tester.inputPtr).toNat
      if 88 ≤ off && off < 96 then overLenBytes[off - 88]! else baseMem a
    expect "account data > 10 MiB rejected (errData)"
      (match out.program.run overMem Tester.inputPtr with | .error c => c == errData | .ok _ => false)

    let cShut : Tester.Case := ⟨"shut", "", [accBox, accWho, accSink], none, Tester.bytesOf hShut.disc⟩
    match Tester.runCase out.program cShut pid with
    | (.ok st, .ok [(l0, d0), _, (l2, _)]) =>
      expect "close drains source lamports and credits destination" (l0 == 0 && l2 == 550)
      expect "close writes closedDisc tombstone" (st.post.cells 0 11 == closedDisc)
      let closedAcct : Tester.Acct := { accBox with lamports := 0, data := d0 }
      expect "closed account cannot be re-initialized in same tx (3000)"
        (runErr out.program { cInitOk with accts := [closedAcct] } pid == some codeAlreadyInit)
      expect "closed account cannot be used as live state (3002)"
        (runErr out.program { cUseOk with accts := [closedAcct, accWho, accClk, accSink] } pid == some codeBadDisc)
    | _ => expect "close execution succeeds" false

def main : IO UInt32 := do
  frontendTests
  semanticsTests
  signerTests
  tcbAuditTests
  checkerTests
  proverTests
  let n ← failures.get
  IO.println (if n == 0 then "all tests passed" else s!"{n} test(s) failed")
  return if n == 0 then 0 else 1
