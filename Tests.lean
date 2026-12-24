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
  expect "true clause proved" (ok && has log "verified: 1/1") log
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
    "axiom cheat : False\ntheorem t.verified : CrustSVM.Verified t.program t.specs := cheat.elim\n") "0/2"
  -- Proving a different, true specification must not count for this file.
  IO.FS.writeFile (dir / "other.crust") good
  refused "proof about another program rejected" "swap" bad (some <| hdr "other" ++ "crust_verify t\n")
    "did not load"


/-- Compile a single-instruction program once and return a fast `(a0, x) -> Option UInt64` evaluator. -/
def compileEval (src : String) : Option (UInt64 → UInt64 → Option UInt64) := do
  let out ← (compileSource src).toOption
  let i ← out.instrs.head?
  let sd ← out.decl.states.head?
  let pid := List.replicate 32 (3 : UInt8)
  let key (b : UInt8) := List.replicate 32 b
  let discBytes := Tester.bytesOf (stateDisc sd)
  let k : Tester.Acct := ⟨key 2, key 0, 5, [], true, false⟩
  let hdisc := Tester.bytesOf i.handler.disc
  pure fun a0 x =>
    let s : Tester.Acct := ⟨key 1, pid, 5, discBytes ++ Tester.bytesOf a0 ++ key 2 ++ Tester.bytesOf 0, false, true⟩
    let c : Tester.Case := ⟨"go", "", [s, k], none, hdisc ++ Tester.bytesOf x⟩
    match (Tester.runCase out.program c pid).1 with
    | .ok st => some (st.post.cells 0 12)
    | .error _ => none

/-- Part A adversarial suite: u64 boundary matrix, rent-exempt boundaries, multi-byte ELF
    corruptions, and specification + receipt mutation checks. -/
def u64BoundaryMatrixTests : IO Unit := do
  let some fAdd := compileEval (withBody "s.a += x;") | expect "u64 setup add" false
  let some fSub := compileEval (withBody "s.a -= x;") | expect "u64 setup sub" false
  let some fMul := compileEval (withBody "s.a *= x;") | expect "u64 setup mul" false
  let some fDiv := compileEval (withBody "s.a /= x;") | expect "u64 setup div" false
  let some fMod := compileEval (withBody "s.a %= x;") | expect "u64 setup mod" false
  let edges := Tester.u64Edges
  let mut checked := 0
  let mut bad := 0
  for a in edges do
    for x in edges do
      checked := checked + 5
      -- Addition overflow boundary
      let wantAdd : Option UInt64 := if a.toNat + x.toNat < 18446744073709551616 then some (a + x) else none
      if fAdd a x != wantAdd then bad := bad + 1
      -- Subtraction underflow boundary
      let wantSub : Option UInt64 := if x.toNat ≤ a.toNat then some (a - x) else none
      if fSub a x != wantSub then bad := bad + 1
      -- Multiplication 64-bit overflow boundary (including 2^32 * 2^32 == 2^64)
      let wantMul : Option UInt64 := if a.toNat * x.toNat < 18446744073709551616 then some (a * x) else none
      if fMul a x != wantMul then bad := bad + 1
      -- Division by zero & boundary quotients
      let wantDiv : Option UInt64 := if x == 0 then none else some (a / x)
      if fDiv a x != wantDiv then bad := bad + 1
      -- Modulo by zero & boundary remainders
      let wantMod : Option UInt64 := if x == 0 then none else some (a % x)
      if fMod a x != wantMod then bad := bad + 1
  expect s!"u64 edge matrix ({checked} boundary evaluations across +,-,*,/,%)" (bad == 0) s!"{bad} mismatches"

def rentAndExamplePropertyFuzzTests : IO Unit := do
  -- Confirm exact rent-exempt constant parity with vault.crust RESERVE ((128 + 56) * 6960 = 1280640)
  expect "rent-exempt formula matches 56-byte state reserve (1280640)" (Tester.rentExemptMin 56 == 1280640)
  for f in ["examples/counter.crust", "examples/ledger.crust", "examples/pool.crust", "examples/vault.crust"] do
    let src ← IO.FS.readFile f
    match compileSource src with
    | .error d => expect s!"fuzz compile {f}" false d.msg
    | .ok out =>
      let mut totalCases := 0
      let mut subRentSeen := 0
      let mut exactRentSeen := 0
      let mut viols := 0
      for seed in [11, 29, 47, 83] do
        let r := Tester.testProgram out (List.replicate 32 9) 600 120 seed
        viols := viols + r.violations.length
        for (c, _) in r.cases do
          totalCases := totalCases + 1
          for a in c.accts do
            let rmin := Tester.rentExemptMin a.data.length
            if a.lamports > 0 && a.lamports < rmin then subRentSeen := subRentSeen + 1
            if a.lamports == rmin then exactRentSeen := exactRentSeen + 1
      expect s!"property fuzz {f} (2400/instr, 4 seeds, {totalCases} kept vectors)" (viols == 0) s!"{viols} violations"
      expect s!"rent-exempt boundaries sampled in {f}" (subRentSeen > 0 && exactRentSeen > 0)
        s!"subRent={subRentSeen} exactRent={exactRentSeen}"

def multiByteElfMutationTests : IO Unit := do
  let some out := (compileSource (withBody "require x > 0 else E; s.a += x;")).toOption
    | expect "multibyte setup" false
  let p := out.program
  let .ok a := build p | expect "multibyte build" false
  let sz := a.elf.size
  let mut missed := 0
  let mut trials := 0
  -- 1. Sliding multi-byte XOR windows (2, 4, 8, 16 bytes) across header, phdr, shdr, and .text
  for width in [2, 4, 8, 16] do
    let mut pos := 0
    while pos + width ≤ sz do
      let mut d := a.elf.data
      for k in [0:width] do
        let mask : UInt8 := UInt8.ofNat (((k * 73 + width * 19) % 255) + 1)
        d := d.set! (pos + k) (d[pos + k]! ^^^ mask)
      let bad := { a with elf := ⟨d⟩ }
      trials := trials + 1
      if checkElfImage bad.elf a.insns a.optProg.rodata || (trials % 100 == 0 && bad.check p) then missed := missed + 1
      pos := pos + 3
  -- 2. Appended trailing bytes (+1, +8, +64 zero padding) and truncations
  for extra in [1, 8, 64] do
    let mut pad := a.elf
    for _ in [0:extra] do pad := pad.push 0
    let bad := { a with elf := pad }
    trials := trials + 1
    if checkElfImage bad.elf a.insns a.optProg.rodata || bad.check p then missed := missed + 1
  for cut in [0, 1, 16, 64, sz / 2, sz - 1] do
    let bad := { a with elf := a.elf.extract 0 cut }
    trials := trials + 1
    if checkElfImage bad.elf a.insns a.optProg.rodata || bad.check p then missed := missed + 1
  -- 3. Seeded random multi-site (2..16 scattered positions) corruptions (500 trials)
  let mut g := mkStdGen 20261224
  for _ in [0:500] do
    let (k, g1) := randNat g 2 16
    g := g1
    let mut d := a.elf.data
    for _ in [0:k] do
      let (idx, g2) := randNat g 0 (sz - 1)
      let (msk, g3) := randNat g2 1 255
      g := g3
      d := d.set! idx (d[idx]! ^^^ UInt8.ofNat msk)
    -- guard against accidental self-canceling XOR at identical index
    if d != a.elf.data then
      let bad := { a with elf := ⟨d⟩ }
      trials := trials + 1
      if checkElfImage bad.elf a.insns a.optProg.rodata || (trials % 100 == 0 && bad.check p) then missed := missed + 1
  expect s!"multi-byte ELF mutations rejected ({trials} multi-byte/padding/truncation trials)" (missed == 0)
    s!"{missed} accepted"

def specAndReceiptMutationTests : IO Unit := IO.FS.withTempDir fun dir => do
  let some bin := (← IO.appPath).parent | return
  let crustExe := (bin / "crust-svm").toString
  let src := withBody "s.a += x;" "ensures exact: s.a == old(s.a) + x"
  let f := dir / "t.crust"
  let outDir := dir / "out"
  IO.FS.writeFile f src
  let bRes ← IO.Process.output { cmd := crustExe, args := #["build", f.toString, "-o", outDir.toString] }
  expect "receipt baseline build" (bRes.exitCode == 0) (bRes.stdout ++ bRes.stderr)
  let soPath := outDir / "t.so"
  let recPath := outDir / "t.receipt.json"
  let vRes ← IO.Process.output {
    cmd := crustExe,
    args := #["verify", f.toString, soPath.toString, "--receipt", recPath.toString]
  }
  expect "valid receipt accepted by verify --receipt" (vRes.exitCode == 0) (vRes.stdout ++ vRes.stderr)
  let origRec ← IO.FS.readFile recPath
  let elfSz := (← IO.FS.readBinFile soPath).size
  let shaTail := (origRec.splitOn "\"sha256\": \"").getD 1 ""
  let origSha := (shaTail.splitOn "\"").headD ""
  -- 9 structured field mutations + 1 malformed JSON mutation
  let recMuts : List (String × String) := [
    ("schema", origRec.replace "crust-svm/receipt/v1" "crust-svm/receipt/v2"),
    ("compiler", origRec.replace "crust-svm 0.1.0" "crust-svm 9.9.9"),
    ("program", origRec.replace "\"program\": \"t\"" "\"program\": \"evil\""),
    ("source.file", origRec.replace "\"file\": \"t.crust\"" "\"file\": \"other.crust\""),
    ("source.sha256", origRec.replace s!"\"sha256\": \"{origSha}\"" "\"sha256\": \"0000000000000000000000000000000000000000000000000000000000000000\""),
    ("elf.bytes", origRec.replace s!"\"bytes\": {elfSz}" "\"bytes\": 999999"),
    ("checks.spill-free", origRec.replace "\"spill-free\": true" "\"spill-free\": false"),
    ("obligations", origRec.replace "\"go.exact\"" "\"go.forged\""),
    ("obligations-stripped", origRec.replace "\"go.exact\"" ""),
    ("malformed-json", "{ broken json")
  ]
  for (mname, body) in recMuts do
    let mp := dir / s!"mut_{mname}.receipt.json"
    IO.FS.writeFile mp body
    let mr ← IO.Process.output {
      cmd := crustExe,
      args := #["verify", f.toString, soPath.toString, "--receipt", mp.toString]
    }
    expect s!"receipt mutation rejected ({mname})" (mr.exitCode != 0) (mr.stdout ++ mr.stderr)
  -- Falsifying specification mutations: must be rejected by prover & caught by property tester
  for (sname, badSpec) in [
    ("rel-flip", "ensures exact: s.a != old(s.a) + x"),
    ("off-by-one", "ensures exact: s.a == old(s.a) + x + 1"),
    ("op-flip", "ensures exact: s.a == old(s.a) - x")
  ] do
    let sf := dir / s!"spec_{sname}.crust"
    let ssrc := withBody "s.a += x;" badSpec
    IO.FS.writeFile sf ssrc
    let pr ← IO.Process.output { cmd := crustExe, args := #["prove", sf.toString] }
    let hasCx := (compileSource ssrc).toOption.any fun o =>
      !(Tester.testProgram o (List.replicate 32 5) 500 10 1).violations.isEmpty
    expect s!"falsifying spec mutation caught ({sname})" (pr.exitCode != 0 && hasCx) (pr.stdout ++ pr.stderr)
  -- Documented uncaught boundary: spec weakening leaves ELF bytes identical and still proves
  let weakSrc := withBody "s.a += x;" "ensures weak: s.a >= old(s.a)"
  let wf := dir / "weak.crust"
  IO.FS.writeFile wf weakSrc
  let wr ← IO.Process.output { cmd := crustExe, args := #["verify", wf.toString, soPath.toString] }
  expect "documented boundary: weakened true spec shares identical ELF & passes without original receipt"
    (wr.exitCode == 0) (wr.stdout ++ wr.stderr)
  let wrRec ← IO.Process.output {
    cmd := crustExe,
    args := #["verify", wf.toString, soPath.toString, "--receipt", recPath.toString]
  }
  expect "original receipt catches weakened spec swap via source.sha256 & obligations"
    (wrRec.exitCode != 0) (wrRec.stdout ++ wrRec.stderr)

def main : IO UInt32 := do
  frontendTests
  semanticsTests
  checkerTests
  proverTests
  u64BoundaryMatrixTests
  rentAndExamplePropertyFuzzTests
  multiByteElfMutationTests
  specAndReceiptMutationTests
  let n ← failures.get
  IO.println (if n == 0 then "all tests passed" else s!"{n} test(s) failed")
  return if n == 0 then 0 else 1
