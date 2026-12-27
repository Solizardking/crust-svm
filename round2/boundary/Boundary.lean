import CrustSVM

/-! Isolated functional fixtures. No theorem or checker is changed. Each vector is evaluated by
the existing source semantics, independently checked against Nat arithmetic, then bound to the
actual compiler ELF. Run from the repository root with `lake env lean --run ...`. -/

open CrustSVM CrustSVM.Core CrustSVM.Frontend CrustSVM.Tester

def fail {α} (msg : String) : IO α := throw (IO.userError msg)
def key (n : UInt8) : List UInt8 := List.replicate 32 n
def pid : List UInt8 := key 7
def sha (b : ByteArray) : String := Tester.hex (LeanSVM.Sha256.hash b.toList)

def loadFixture (path : String) : IO (Output × Artifact) := do
  let src ← IO.FS.readFile path
  let out ← match compileSource src with
    | .ok o => pure o
    | .error d => fail d.msg
  let artifact ← match build out.program with
    | .ok a => pure a
    | .error e => fail e
  return (out, artifact)

def instruction (o : Output) (name : String) : IO Instr :=
  match o.instrs.find? (·.handler.name == name) with
  | some i => pure i
  | none => fail s!"missing instruction {name}"

def cell (o : Output) (value lamports : UInt64) : IO Acct := do
  let some sd := o.decl.states.head? | fail "missing Cell state"
  return ⟨key 8, pid, lamports, bytesOf (stateDisc sd) ++ bytesOf value, false, true⟩

def independent (op : String) (a b : Nat) : Option Nat :=
  let max := 2 ^ 64 - 1
  if op == "add" then if a + b ≤ max then some (a + b) else none
  else if op == "sub" then if b ≤ a then some (a - b) else none
  else if op == "mul" then if a * b ≤ max then some (a * b) else none
  else if op == "div" then if b != 0 then some (a / b) else none
  else if b != 0 then some (a % b) else none

def checkedCase (o : Output) (c : Case) (want : Option Nat) : IO (Case × Outcome) := do
  let (r, outcome) := runCase o.program c pid
  match want, r with
  | some n, .ok s =>
    unless s.post.cells 0 12 == UInt64.ofNat n do fail s!"wrong source result: {c.defect}"
    let i ← instruction o c.instr
    unless (checkSpec i s).isEmpty do fail s!"spec violation: {c.defect}"
  | none, .error e => unless e == errArith do fail s!"wrong source error {e}: {c.defect}"
  | _, _ => fail s!"independent arithmetic/source disagreement: {c.defect}"
  return (c, outcome)

def writeVectors (path : System.FilePath) (o : Output) (a : Artifact)
    (cases : Array (Case × Outcome)) : IO Unit := do
  let r : Report := { cases := cases }
  IO.FS.writeFile path ((r.vectors o.program.name pid (sha a.elf)).compress ++ "\n")

def edges : List UInt64 := [0, 1, 0x100000000, 0x8000000000000000, 0xffffffffffffffff]
def neighbors : List UInt64 := [2, 0xffffffff, 0x100000001, 0x7fffffffffffffff,
  0x8000000000000001, 0xfffffffffffffffe]

def checkerNegatives (o : Output) (artifact : Artifact) : IO Unit := do
  unless artifact.check o.program do fail "original artifact was not accepted"
  let n := artifact.elf.size
  let positions : List (List Nat) := [[0, 1], [n / 2, n / 2 + 1], [n - 2, n - 1],
    [4, n / 2, n - 8]]
  for (indices, number) in positions.zipIdx do
    let mut bytes := artifact.elf.data
    for index in indices do
      bytes := bytes.set! index (bytes[index]! ^^^ 1)
    let bad := { artifact with elf := ⟨bytes⟩ }
    if bad.check o.program then fail s!"artifact checker accepted multi-byte change {number}"
  if { artifact with elf := artifact.elf.extract 0 (n - 2) }.check o.program then
    fail "artifact checker accepted two-byte truncation"
  if { artifact with elf := (artifact.elf.push 0).push 0 }.check o.program then
    fail "artifact checker accepted two-byte extension"
  IO.println "checker: original accepted; 6 multi-byte/truncation/extension changes rejected"

def arithmetic (dir : System.FilePath) (seed : UInt64) : IO Unit := do
  let (o, artifact) ← loadFixture "round2/boundary/arithmetic.crust"
  checkerNegatives o artifact
  let mut cases := #[]
  let mut pairs := edges.flatMap fun a => edges.map fun b => (a, b)
  pairs := pairs ++ neighbors.flatMap (fun a => [(a, 0), (a, 1), (a, 2), (a, a)])
  -- Fixed LCG, explicitly wrapping u64, only chooses test data. Not a security primitive.
  let mut state := seed
  for _ in [0:32] do
    state := state * 6364136223846793005 + 1442695040888963407
    let a := state
    state := state * 6364136223846793005 + 1442695040888963407
    pairs := pairs ++ [(a, state)]
  for op in ["add", "sub", "mul", "div", "mod"] do
    let i ← instruction o op
    for (a, b) in pairs do
      let account ← cell o a 10000000
      let c : Case := ⟨op, s!"{op}: a={a}, x={b}", [account], none,
        bytesOf i.handler.disc ++ bytesOf b⟩
      cases := cases.push (← checkedCase o c (independent op a.toNat b.toNat))
  writeVectors (dir / "arithmetic.vectors.json") o artifact cases
  IO.println s!"arithmetic: {cases.size} independently checked source cases, seed {seed}"

def rent (dir : System.FilePath) (rent16 rent0 : UInt64) : IO Unit := do
  let (o, artifact) ← loadFixture "round2/boundary/rent.crust"
  let i ← instruction o "transfer"
  let rows : List (String × UInt64 × UInt64 × UInt64) := [
    ("source-below", rent16 + 1000, rent0 + 10000, 1001),
    ("source-exact", rent16 + 1000, rent0 + 10000, 1000),
    ("source-above", rent16 + 1000, rent0 + 10000, 999),
    ("source-zero", rent16 + 1000, rent0 + 10000, rent16 + 1000),
    ("dest-below", 10000000, 0, rent0 - 1),
    ("dest-exact", 10000000, 0, rent0),
    ("dest-above", 10000000, 0, rent0 + 1),
    ("dest-zero", 10000000, 0, 0),
    ("source-underflow", rent16, rent0, rent16 + 1),
    ("dest-overflow", 10000000, 0xffffffffffffffff, 1),
    -- Preserve the original assumption as explicit controls. These are source semantics only;
    -- the Python driver separately compares the actual runtime boundary and observations.
    ("legacy-source-below", (128 + 16) * 6960 + 1000, 128 * 6960 + 10000, 1001),
    ("legacy-dest-below", 10000000, 0, 128 * 6960 - 1)]
  for (name, sourceL, destL, amount) in rows do
    let source ← cell o 0 sourceL
    let dest : Acct := ⟨key 9, key 0, destL, [], false, true⟩
    let c : Case := ⟨"transfer", name, [source, dest], none,
      bytesOf i.handler.disc ++ bytesOf amount⟩
    let (r, outcome) := runCase o.program c pid
    let expectError := amount > sourceL || destL.toNat + amount.toNat ≥ 2 ^ 64
    match r with
    | .error e => unless expectError && e == errArith do fail s!"unexpected source error {name}: {e}"
    | .ok s =>
      if expectError then fail s!"missing arithmetic rejection {name}"
      unless s.post.cells 0 wLamports == sourceL - amount &&
          s.post.cells 1 wLamports == destL + amount do fail s!"wrong source transfer: {name}"
      unless (checkSpec i s).isEmpty do fail s!"rent spec violation: {name}"
    writeVectors (dir / s!"rent-{name}.vectors.json") o artifact #[(c, outcome)]
  IO.println s!"rent: {rows.length} source-checked cases; observed runtime minimum(16)={rent16}, minimum(0)={rent0}"

def main (args : List String) : IO UInt32 := do
  let [out, seedText, rent16Text, rent0Text] := args |
    fail "usage: Boundary.lean <output-directory> <seed> <observed-rent16> <observed-rent0>"
  let some seed := seedText.toNat? | fail "seed must be a natural number"
  let some rent16 := rent16Text.toNat? | fail "rent16 must be a natural number"
  let some rent0 := rent0Text.toNat? | fail "rent0 must be a natural number"
  let dir : System.FilePath := out
  IO.FS.createDirAll dir
  arithmetic dir (UInt64.ofNat seed)
  rent dir (UInt64.ofNat rent16) (UInt64.ofNat rent0)
  return 0
