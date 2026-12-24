import CrustSVM

/-! # The `crust-svm` command-line tool -/

open CrustSVM CrustSVM.Frontend

def version : String := "0.1.0"

def usage : String := s!"crust-svm {version}: compile and verify Crust programs for Solana

usage: crust-svm <command> [options]

  new <name>             create <name>.crust from a working template
  check <file>           parse, type-check and lint
  prove <file>           prove every `ensures` and `invariant` (uses <file>.proof.lean if present)
  test <file>            search for counterexamples; write replay vectors
  build <file>           compile to a validated sBPF ELF, IDL and receipt
  verify <file> <so>     prove, recompile, and compare with an existing ELF byte for byte
  core <file>            print the elaborated program the theorems are about
  asm <file>             print the sBPF instructions

options:
  -o, --out <dir>        output directory (default: build)
  --program-id <key>     address to put in the IDL
  --cases <n>            inputs per instruction for `test` (default 2000)
  --seed <n>             random seed for `test` (default 1)
  --receipt <file>       verify build receipt JSON during `verify`
  --deny-warnings        treat lints as errors"

structure Opts where
  pos     : List String := []
  out     : System.FilePath := "build"
  address : String := "11111111111111111111111111111111"
  cases   : Nat := 2000
  seed    : Nat := 1
  receipt : Option String := none
  deny    : Bool := false

def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "-o" :: d :: r, o | "--out" :: d :: r, o => parseArgs r { o with out := d }
  | "--program-id" :: k :: r, o =>
    if (base58Decode k).isSome then parseArgs r { o with address := k }
    else .error s!"`{k}` is not a base58 32-byte address"
  | "--cases" :: n :: r, o => match n.toNat? with
    | some n => parseArgs r { o with cases := n } | none => .error "--cases needs a number"
  | "--seed" :: n :: r, o => match n.toNat? with
    | some n => parseArgs r { o with seed := n } | none => .error "--seed needs a number"
  | "--receipt" :: f :: r, o => parseArgs r { o with receipt := some f }
  | "--deny-warnings" :: r, o => parseArgs r { o with deny := true }
  | a :: r, o =>
    if a.startsWith "-" then .error s!"unknown or incomplete option `{a}`"
    else parseArgs r { o with pos := o.pos ++ [a] }

def sha256 (b : ByteArray) : String := Tester.hex (LeanSVM.Sha256.hash b.toList)

/-- Exit with a message; user errors are not exceptions with stack traces. -/
def die {α} (m : String) : IO α := do IO.eprintln m; IO.Process.exit 1

def load (o : Opts) (file : String) : IO (String × Output) := do
  let src ← try IO.FS.readFile file catch _ => die s!"cannot read {file}"
  match compileSource src with
  | .error d =>
    IO.eprintln (d.render file "error")
    if let some l := (src.splitOn "\n")[d.pos.line - 1]? then
      IO.eprintln s!"  | {l}\n  | {"".pushn ' ' (d.pos.col - 1)}^"
    IO.Process.exit 1
  | .ok out =>
    for w in out.warns do IO.eprintln (w.render file "warning")
    if o.deny && !out.warns.isEmpty then die s!"{out.warns.length} warning(s) denied"
    return (src, out)

def compile (file : String) (out : Output) : IO Artifact :=
  match build out.program with
  | .ok r => return r
  | .error e => die s!"{file}: error: {e}"

def doProve (file : String) (out : Output) : IO Bool := do
  let r ← Prover.prove file out
  for x in r.results do
    IO.println s!"  {if x.proved then "proved" else "FAILED"}  {x.instr}.{x.clause}  ({file}:{x.pos.line})"
  unless r.verified do for m in r.messages do IO.eprintln m
  let n := r.results.length
  let k := (r.results.filter (·.proved)).length
  match r.proofFile with
  | some f => IO.println s!"using proofs from {f}"
  | none => pure ()
  if r.verified then
    IO.println s!"verified: {k}/{n} obligations, kernel-checked, no extra axioms"
  else
    IO.println s!"NOT verified: {k}/{n} obligations proved"
    if r.proofFile.isNone then
      IO.println s!"next: `crust-svm test {file}` looks for a counterexample; if the claim is true, prove it in {System.FilePath.withExtension file "proof.lean"}"
  return r.verified

def receipt (file src : String) (out : Output) (a : Artifact) (o : Opts) : Lean.Json :=
  Lean.Json.mkObj [
    ("schema", "crust-svm/receipt/v1"),
    ("compiler", s!"crust-svm {version}"),
    ("program", out.program.name),
    ("source", Lean.Json.mkObj [("file", (System.FilePath.mk file).fileName.getD file), ("sha256", sha256 src.toUTF8)]),
    ("core", Lean.Json.mkObj [("sha256", sha256 (Idl.core out).toUTF8)]),
    ("elf", Lean.Json.mkObj [("sha256", sha256 a.elf), ("bytes", a.elf.size), ("instructions", a.insnCount)]),
    ("idlAddress", o.address),
    ("checks", Lean.Json.mkObj ((a.checks out.program).map fun (n, b) => (n, Lean.Json.bool b))),
    ("obligations", Lean.Json.arr (out.instrs.flatMap fun i => i.spec.ensures.map fun c =>
      Lean.Json.str s!"{i.handler.name}.{c.name}").toArray),
    ("note", "Checks were run by this build. Obligations are listed, not claimed: run `crust-svm verify`.")]

def template (name : String) : String := s!"program {name} \{
  error \{ Unauthorized }

  state Counter \{
    authority: pubkey,
    count: u64,
  }

  instruction initialize
    accounts \{ init counter: Counter, authority: Signer }
    ensures counter.count == 0 && counter.authority == authority.key
  \{
    counter.authority = authority.key;
  }

  instruction increment(by: u64)
    accounts \{ mut counter: Counter, authority: Signer }
    ensures only_authority: old(counter.authority) == authority.key
    ensures exact: counter.count == old(counter.count) + by
  \{
    require counter.authority == authority.key else Unauthorized;
    counter.count += by;
  }
}
"

def cmdBuild (o : Opts) (file : String) : IO Unit := do
  let (src, out) ← load o file
  let a ← compile file out
  IO.FS.createDirAll o.out
  let stem := out.program.name
  IO.FS.writeBinFile (o.out / s!"{stem}.so") a.elf
  IO.FS.writeFile (o.out / s!"{stem}.json") ((Idl.idl out o.address).pretty ++ "\n")
  IO.FS.writeFile (o.out / s!"{stem}.receipt.json") ((receipt file src out a o).pretty ++ "\n")
  for (n, _) in a.checks out.program do IO.println s!"  ok  {n}"
  IO.println s!"{o.out / s!"{stem}.so"}  {a.elf.size} bytes, {a.insnCount} instructions"
  IO.println s!"sha256 {sha256 a.elf}"

def cmdTest (o : Opts) (file : String) : IO Unit := do
  let (_, out) ← load o file
  let (pid, _) := (Tester.randKey).run (mkStdGen 7)
  let r := Tester.testProgram out pid o.cases 40 o.seed
  for (n, ok, bad) in r.stats do
    IO.println s!"  {n}: {ok} succeeded, {bad} rejected"
    if ok == 0 then IO.eprintln s!"{file}: warning: no generated input made `{n}` succeed, so its clauses were not exercised"
  for v in r.violations do
    IO.println s!"{file}:{v.pos.line}:{v.pos.col}: COUNTEREXAMPLE to `{v.instr}.{v.clause}`"
    for d in v.detail do IO.println s!"    {d}"
  let a ← compile file out
  IO.FS.createDirAll o.out
  let path := o.out / s!"{out.program.name}.vectors.json"
  IO.FS.writeFile path ((r.vectors out.program.name pid (sha256 a.elf)).compress ++ "\n")
  IO.println s!"{path}  {r.cases.size} replay vectors"
  unless r.violations.isEmpty do IO.Process.exit 1

def checkReceipt (file src : String) (out : Output) (a : Artifact) (raw : String) : Except String Unit := do
  let j ← Lean.Json.parse raw |>.mapError fun e => s!"invalid receipt JSON: {e}"
  let strField (obj : Lean.Json) (k : String) : Except String String :=
    (obj.getObjVal? k >>= (·.getStr?)).mapError fun _ => s!"missing or non-string `{k}`"
  let natField (obj : Lean.Json) (k : String) : Except String Nat :=
    (obj.getObjVal? k >>= (·.getNat?)).mapError fun _ => s!"missing or non-nat `{k}`"
  if (← strField j "schema") != "crust-svm/receipt/v1" then throw "receipt schema mismatch"
  if (← strField j "compiler") != s!"crust-svm {version}" then throw "receipt compiler version mismatch"
  if (← strField j "program") != out.program.name then throw "receipt program name mismatch"
  let srcObj ← j.getObjVal? "source" |>.mapError fun _ => "missing `source`"
  let wantFile := (System.FilePath.mk file).fileName.getD file
  if (← strField srcObj "file") != wantFile then throw "receipt source.file mismatch"
  if (← strField srcObj "sha256") != sha256 src.toUTF8 then throw "receipt source.sha256 mismatch"
  let coreObj ← j.getObjVal? "core" |>.mapError fun _ => "missing `core`"
  if (← strField coreObj "sha256") != sha256 (Idl.core out).toUTF8 then throw "receipt core.sha256 mismatch"
  let elfObj ← j.getObjVal? "elf" |>.mapError fun _ => "missing `elf`"
  if (← strField elfObj "sha256") != sha256 a.elf then throw "receipt elf.sha256 mismatch"
  if (← natField elfObj "bytes") != a.elf.size then throw "receipt elf.bytes mismatch"
  if (← natField elfObj "instructions") != a.insnCount then throw "receipt elf.instructions mismatch"
  let chkObj ← j.getObjVal? "checks" |>.mapError fun _ => "missing `checks`"
  for (n, want) in a.checks out.program do
    let got ← (chkObj.getObjVal? n >>= (·.getBool?)).mapError fun _ => s!"missing check `{n}`"
    if got != want || !got then throw s!"receipt check `{n}` failed or tampered"
  let obArr ← (j.getObjVal? "obligations" >>= (·.getArr?)).mapError fun _ => "missing `obligations`"
  let gotObs ← obArr.toList.mapM fun x => x.getStr?.mapError fun _ => "non-string obligation"
  let wantObs := out.instrs.flatMap fun i => i.spec.ensures.map fun c => s!"{i.handler.name}.{c.name}"
  if gotObs != wantObs then throw "receipt obligations mismatch"

def cmdVerify (o : Opts) (file so : String) : IO Unit := do
  let (src, out) ← load o file
  let bytes ← try IO.FS.readBinFile so catch _ => die s!"cannot read {so}"
  let proved ← doProve file out
  let a ← compile file out
  let same := a.elf.data == bytes.data
  IO.println s!"  {if same then "ok" else "FAILED"}  {so} is the image this compiler produces for {file}"
  let mut receiptOk := true
  if let some rp := o.receipt then
    let rraw ← try IO.FS.readFile rp catch _ => die s!"cannot read receipt {rp}"
    match checkReceipt file src out a rraw with
    | .ok () => IO.println s!"  ok  {rp} matches source, core, ELF and obligations"
    | .error e =>
      receiptOk := false
      IO.eprintln s!"  FAILED  {rp}: {e}"
  IO.println s!"sha256 {sha256 bytes}"
  unless proved && same && receiptOk do die "verification failed"
  IO.println "verification succeeded"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] => IO.println usage; return 0
  | ["--version"] => IO.println s!"crust-svm {version}"; return 0
  | cmd :: rest =>
    let o ← match parseArgs rest {} with
      | .ok o => pure o
      | .error e => die s!"error: {e}"
    match cmd, o.pos with
    | "new", [n] =>
      let path : System.FilePath := s!"{n}.crust"
      if (parse (template n)).toOption.isNone then die s!"`{n}` is not a valid program name"
      if ← path.pathExists then die s!"{path} already exists"
      IO.FS.writeFile path (template n)
      IO.println s!"created {path}"
    | "check", [f] =>
      let (_, out) ← load o f
      IO.println s!"{f}: ok ({out.instrs.length} instructions, {(out.specs.map (·.ensures.length)).sum} obligations)"
    | "prove", [f] =>
      let (_, out) ← load o f
      unless ← doProve f out do return 1
    | "build", [f] => cmdBuild o f
    | "test", [f] => cmdTest o f
    | "verify", [f, so] => cmdVerify o f so
    | "core", [f] => let (_, out) ← load o f; IO.print (Idl.core out)
    | "asm", [f] =>
      let (_, out) ← load o f
      let a ← compile f out
      for i in a.insns do
        match i with
        | .label l => IO.println s!"{l}:"
        | i => IO.println s!"    {(((repr i).pretty 1000).replace "LeanSVM.SBPF." "").replace "Insn." ""}"
    | _, _ => IO.eprintln usage; return 2
    return 0
