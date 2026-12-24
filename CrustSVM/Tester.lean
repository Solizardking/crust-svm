import CrustSVM.Frontend.Elab

/-!
# Property testing and replay vectors

Generates serialized Solana inputs for a program, runs the source semantics on them, checks the
specification, and records the expected exit code and account contents so `harness/` can replay
the same inputs against the compiled ELF in a real SVM.
-/

namespace CrustSVM.Tester

open CrustSVM.Core CrustSVM.Frontend

structure Acct where
  key      : List UInt8
  owner    : List UInt8
  lamports : UInt64
  data     : List UInt8
  signer   : Bool
  writable : Bool
  deriving Inhabited

structure Case where
  instr   : String
  /-- The deliberate defect injected into this input, if any. -/
  defect  : String
  accts   : List Acct
  /-- Slot `i` repeats an earlier slot. -/
  dup     : Option (Nat × Nat)
  ix      : List UInt8
  deriving Inhabited

inductive Outcome where
  | ok (post : List (UInt64 × List UInt8))
  | err (code : UInt64)

def bytesOf (v : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (v >>> UInt64.ofNat (8 * i)).toUInt8

/-- The runtime's input serialization (loader v3, ABI v1). -/
def serialize (c : Case) (programId : List UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  let add (b : ByteArray) (xs : List UInt8) := xs.foldl ByteArray.push b
  let zeros (b : ByteArray) (n : Nat) := n.fold (fun _ _ b => b.push 0) b
  b := add b (bytesOf (UInt64.ofNat c.accts.length))
  for (a, i) in c.accts.zipIdx do
    if let some (j, k) := c.dup then
      if j == i then
        b := add (b.push (UInt8.ofNat k)) (List.replicate 7 0)
        continue
    b := add b [255, if a.signer then 1 else 0, if a.writable then 1 else 0, 0, 0, 0, 0, 0]
    b := add b (a.key ++ a.owner ++ bytesOf a.lamports ++ bytesOf (UInt64.ofNat a.data.length) ++ a.data)
    b := zeros b 10240
    b := zeros b ((8 - a.data.length % 8) % 8)
    b := add b (bytesOf 0xffffffffffffffff)
  b := add b (bytesOf (UInt64.ofNat c.ix.length) ++ c.ix ++ programId)
  return b

def inputPtr : UInt64 := 0x400000000

def memOf (b : ByteArray) : Mem := fun a => b.data.getD (a - inputPtr).toNat 0

/-- Run the source semantics on a case. -/
def runCase (p : Core.Program) (c : Case) (programId : List UInt8) :
    Except UInt64 Success × Outcome :=
  let mem := memOf (serialize c programId)
  let r := p.run mem inputPtr
  (r, match r with
    | .error e => .err e
    | .ok s => .ok <| c.accts.zipIdx.map fun (a, i) =>
      (s.post.cells i wLamports,
        ((List.range (a.data.length / 8)).flatMap fun k => bytesOf (s.post.cells i (wDisc + k))) ++
          a.data.drop (a.data.length / 8 * 8)))

/-! ## Generation -/

abbrev G := StateM StdGen

def below (n : Nat) : G Nat := do
  let (v, g) := randNat (← get) 0 (n - 1); set g; return v
def oneOf {α} [Inhabited α] (xs : List α) : G α := do return xs.getD (← below xs.length) default
def chance (pct : Nat) : G Bool := do return (← below 100) < pct
def randKey : G (List UInt8) := do (List.range 32).mapM fun _ => do return UInt8.ofNat (← below 256)

/-- Canonical u64 boundary values: 0, 1, 2, 2^32±1, 2^32, 2^63-1, 2^63, 2^64-2, 2^64-1. -/
def u64Edges : List UInt64 :=
  [0, 1, 2, 0xffffffff, 0x100000000, 0x100000001,
   0x7ffffffffffffffe, 0x7fffffffffffffff, 0x8000000000000000,
   0xfffffffffffffffe, 0xffffffffffffffff]

/-- Default Solana rent-exempt minimum in lamports for an account holding `dataLen` bytes. -/
def rentExemptMin (dataLen : Nat) : UInt64 :=
  UInt64.ofNat ((128 + dataLen) * 6960)

/-- Integers near u64 and pairwise arithmetic overflow/underflow boundaries. -/
def randU64 (pool : List UInt64) : G UInt64 := do
  match ← below 12 with
  | 0 => return 0
  | 1 => return 1
  | 2 | 3 => oneOf u64Edges
  | 4 | 5 => return UInt64.ofNat (← below 1000)
  | 6 => return UInt64.ofNat (← below 1000000000000)
  | _ => if pool.isEmpty then oneOf u64Edges else
    let v ← oneOf pool
    let hi : UInt64 := 0xffffffffffffffff
    match ← below 8 with
    | 0 => return v + 1
    | 1 => return v - 1
    | 2 => return v / 2
    | 3 => return hi - v
    | 4 => return (hi - v) + 1
    | 5 => return if v > 1 then hi / v else hi
    | 6 => return if v > 1 then (hi / v) + 1 else 0
    | _ => return v

/-- Account lamports covering normal balances and exact rent-exempt thresholds. -/
def randLamports (dataLen : Nat) (pool : List UInt64) : G UInt64 := do
  let rmin := rentExemptMin dataLen
  match ← below 10 with
  | 0 => oneOf (if dataLen == 0 then [0, 1, rmin - 1, rmin, rmin + 1] else [1, rmin - 1, rmin, rmin + 1])
  | 1 =>
    if pool.isEmpty then oneOf [rmin - 1, rmin, rmin + 1]
    else
      let amt ← oneOf pool
      oneOf [rmin + amt - 1, rmin + amt, rmin + amt + 1]
  | _ => return rmin + UInt64.ofNat (← below 10000000000)

def systemId : List UInt8 := List.replicate 32 0

def genCase (i : Instr) (programId : List UInt8) : G Case := do
  let keys ← i.accs.mapM fun a => match a.kind with
    | .clock => pure ((base58Decode clockId).getD [])
    | _ => randKey
  let signerKeys := (i.accs.zip keys).filterMap fun (a, k) =>
    match a.kind with | .signer => some k | _ => none
  let shared ← randKey
  let pickKey : G (List UInt8) := do
    match ← below 10 with
    | 0 => randKey
    | 1 => oneOf (shared :: keys)
    | n => if signerKeys.isEmpty || n < 4 then return (← oneOf (shared :: keys)) else oneOf signerKeys
  -- repeated fields across accounts tend to be compared, so often reuse the first value seen
  let mut byName : List (String × List UInt8) := []
  let mut pool : List UInt64 := []
  let mut args : List UInt8 := []
  for (_, t, _) in i.args do
    match t with
    | .pubkey => args := args ++ (← pickKey)
    | .bool => args := args ++ bytesOf (UInt64.ofNat (← below (if ← chance 5 then 3 else 2)))
    | .u64 =>
      let v ← randU64 pool
      pool := v :: pool
      args := args ++ bytesOf v
  let mut accts := #[]
  for (a, k) in i.accs.zip keys do
    let mut owner := systemId
    let mut data : List UInt8 := []
    match a.kind with
    | .clock =>
      owner := (base58Decode "Sysvar1111111111111111111111111111111111111").getD []
      let t := (← randU64 pool) &&& 0x3fffffffffffffff
      pool := t :: pool
      data := bytesOf (UInt64.ofNat (← below 1000000)) ++ bytesOf 0 ++ bytesOf 5 ++ bytesOf 6 ++ bytesOf t
    | .state s =>
      owner := programId
      let mut fs := if a.decl.isInit then bytesOf 0 else bytesOf (stateDisc s)
      for f in s.fields do
        if a.decl.isInit then fs := fs ++ List.replicate (8 * f.ty.words) 0
        else match f.ty with
          | .pubkey =>
            let v ← match byName.lookup f.name with
              | some v => if ← chance 80 then pure v else pickKey
              | none =>
                -- a field named after an account usually refers to it
                match (i.accs.zip keys).find? (·.1.decl.name == f.name) with
                | some (_, k) => if ← chance 80 then pure k else pickKey
                | none => pickKey
            byName := (f.name, v) :: byName
            fs := fs ++ v
          | .bool => fs := fs ++ bytesOf (UInt64.ofNat (← below 2))
          | .u64 =>
            let v ← randU64 pool
            pool := v :: pool
            fs := fs ++ bytesOf v
      data := fs
    | _ => if ← chance 20 then owner := ← randKey
    let lamports ← randLamports data.length pool
    let signer := match a.kind with | .signer => true | _ => false
    accts := accts.push ⟨k, owner, lamports, data, signer, a.decl.isMut⟩
  let mut c : Case := ⟨i.handler.name, "", accts.toList, none, bytesOf i.handler.disc ++ args⟩
  if ← chance 25 then
    let n := c.accts.length
    let j ← below (max n 1)
    let set (f : Acct → Acct) : List Acct := c.accts.zipIdx.map fun (a, k) => if k == j then f a else a
    let real := match (i.accs.map (·.kind)).getD j .clock with | .clock => false | _ => true
    match ← below 9 with
    | 0 => if real then c := { c with accts := set fun a => { a with signer := false }, defect := "missing signature" }
    | 1 => if real then c := { c with accts := set fun a => { a with writable := false }, defect := "not writable" }
    | 2 => if real then c := { c with accts := set fun a => { a with owner := shared }, defect := "wrong owner" }
    | 3 => if real then c := { c with accts := set fun a => { a with data := a.data ++ [0, 0, 0, 0, 0, 0, 0, 0] }, defect := "wrong size" }
    | 4 => if real then c := { c with accts := set fun a => { a with data := match a.data with | b :: r => (b + 1) :: r | [] => [] }, defect := "wrong discriminator" }
    | 5 => if n > 0 then c := { c with accts := c.accts.dropLast, defect := "missing account" }
    | 6 => c := { c with ix := c.ix.dropLast, defect := "short instruction data" }
    | 7 => c := { c with ix := c.ix ++ [0, 0, 0, 0, 0, 0, 0, 0], defect := "long instruction data" }
    | _ =>
      if j > 0 then
        let k ← below j
        let a := c.accts.getD k default
        let b := c.accts.getD j default
        let m := { a with signer := a.signer || b.signer, writable := a.writable || b.writable }
        c := { c with accts := c.accts.zipIdx.map fun (x, q) => if q == j || q == k then m else x
                      dup := some (j, k), defect := "duplicate account" }
  return c

/-! ## Running -/

structure Violation where
  instr  : String
  clause : String
  pos    : Pos
  detail : List String

structure Report where
  cases      : Array (Case × Outcome) := #[]
  violations : List Violation := []
  /-- Per instruction: successes and failures seen. -/
  stats      : List (String × Nat × Nat) := []

def hex (bs : List UInt8) : String :=
  let d (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
  String.ofList (bs.flatMap fun b => [d (b.toNat / 16), d (b.toNat % 16)])

/-- Render the concrete values of a counterexample with their source names. -/
def describe (i : Instr) (s : Success) : List String :=
  let args := i.args.filterMap fun (n, t, w) =>
    if t == .pubkey then none else some s!"{n} = {s.pre.cells i.accs.length w}"
  let accs := i.accs.flatMap fun a =>
    let fields := match a.kind with
      | .state d => d.fields.filterMap fun f => do
          let (w, t) ← fieldOffset d f.name
          if t == .pubkey then none else some (s!"{a.decl.name}.{f.name}", w)
      | .clock => [(s!"{a.decl.name}.unix_timestamp", 15)]
      | _ => []
    ((s!"{a.decl.name}.lamports", wLamports) :: fields).filterMap fun (n, w) =>
      let x := s.pre.cells a.idx w
      let y := s.post.cells a.idx w
      if x == y then (if n.endsWith "lamports" then none else some s!"{n} = {x}") else some s!"{n}: {x} -> {y}"
  args ++ accs

def checkSpec (i : Instr) (s : Success) : List Violation :=
  let pre := s.pre.toN
  let post := s.post.toN
  if !(i.spec.assumes.all (·.test pre pre)) then [] else
  (i.spec.ensures.zip i.clausePos).filterMap fun (c, p) =>
    if c.fml.test pre post then none else some ⟨i.handler.name, c.name, p, describe i s⟩

def testProgram (out : Output) (programId : List UInt8) (perInstr keep seed : Nat) : Report := Id.run do
  let mut g := mkStdGen seed
  let mut r : Report := {}
  for i in out.instrs do
    let mut oks := 0
    let mut errs := 0
    let mut keptOk := 0
    let mut keptErr : List (UInt64 × Nat) := []
    let mut found : List String := []
    for _ in [0:perInstr] do
      let (c, g') := (genCase i programId).run g
      g := g'
      let (res, o) := runCase out.program c programId
      match res, o with
      | .ok s, _ =>
        oks := oks + 1
        for v in checkSpec i s do
          unless found.contains v.clause do
            found := v.clause :: found
            r := { r with violations := r.violations ++ [v] }
        if keptOk < keep then
          keptOk := keptOk + 1
          r := { r with cases := r.cases.push (c, o) }
      | .error code, _ =>
        errs := errs + 1
        let k := (keptErr.lookup code).getD 0
        if k * 4 < keep then
          keptErr := (code, k + 1) :: keptErr.filter (·.1 != code)
          r := { r with cases := r.cases.push (c, o) }
    r := { r with stats := r.stats ++ [(i.handler.name, oks, errs)] }
  return r

/-! ## JSON -/

open Lean (Json)

def Acct.toJson (a : Acct) : Json := Json.mkObj [
  ("key", hex a.key), ("owner", hex a.owner), ("lamports", toString a.lamports),
  ("data", hex a.data), ("signer", a.signer), ("writable", a.writable)]

def caseJson (c : Case) (o : Outcome) : Json := Json.mkObj <| [
  ("instruction", Json.str c.instr), ("defect", Json.str c.defect),
  ("accounts", Json.arr (c.accts.map Acct.toJson).toArray), ("data", Json.str (hex c.ix))] ++
  match o with
  | .err e => [("code", Json.str (toString e))]
  | .ok post => [("code", Json.str "0"), ("post", Json.arr (post.map fun (l, d) =>
      Json.mkObj [("lamports", toString l), ("data", hex d)]).toArray)]

def Report.vectors (r : Report) (name : String) (programId : List UInt8) (elfSha : String) : Json :=
  Json.mkObj [("schema", "crust-svm/vectors/v1"), ("program", name), ("programId", hex programId),
    ("elfSha256", elfSha), ("cases", Json.arr (r.cases.map fun (c, o) => caseJson c o))]

end CrustSVM.Tester
