/-
  CrustSVM.SolanaIR

  Structured imperative IR (`SolanaProg`) and its proved SSA lowering
  (`compileSolanaProg` + `compileSolanaProg_refines_evalIRProg`) to
  `LeanSVM.Compiler.Program` (SbfIR).

  Adapted from `aeyakovenko/lean-svm` commit `3f43b6c9~1`
  (`LeanSVM/Compiler/CompileProofs.lean`, Apache-2.0 License) before upstream
  removed `SolanaProg` in commit `3f43b6c9` (#124). Maintained locally in
  Crust-SVM so Crust-SVM can depend directly on upstream `aeyakovenko/lean-svm`
  without a fork pin or transitive `iris`/`batteries`/`Qq` dependencies.
-/
import LeanSVM.Compiler.CompileProofs

namespace CrustSVM.SolanaIR

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs

inductive SolanaExpr where
  | var   (idx : Nat)
  | const (val : UInt64)
  | binOp (op : BinOp) (lhs rhs : SolanaExpr)
  | cmp   (op : CmpOp) (lhs rhs : SolanaExpr)
  deriving Repr, BEq

/-- Imperative `SolanaM` statements supporting memory loads/stores, `require`/`fail` early exits,
    structured `ifElse`, unbounded `whileLoop`, Solana syscalls/CPIs, and internal helper `call`s. -/
inductive SolanaStmt where
  | assign    (dst : Nat) (e : SolanaExpr)
  | load      (sz : MemSize) (dst base : Nat) (off : Int16)
  | store     (sz : MemSize) (base : Nat) (off : Int16) (val : Nat)
  | require   (cond : Nat) (errCode : UInt64)
  | fail      (errCode : UInt64)
  | ifElse    (cond : Nat) (thenBody elseBody : List SolanaStmt)
  | whileLoop (cond : Nat) (body : List SolanaStmt)
  | syscall   (dst? : Option Nat) (sym : String) (args : List Nat)
  | call      (dst? : Option Nat) (fnLabel : String) (args : List Nat)
  deriving Repr

/-- Structured `SolanaM` function with `numVars` local slots (`0 .. numParams-1` are parameters). -/
structure SolanaFunc where
  name        : String
  labelPrefix : String
  numVars     : Nat
  numParams   : Nat
  body        : List SolanaStmt
  retVar      : Nat
  deriving Repr

/-- Complete multi-function `SolanaM` program (`entry` + `helpers`). -/
structure SolanaProg where
  entry   : SolanaFunc
  helpers : List SolanaFunc
  deriving Repr

/-- Pure expression evaluation (returns `none` only on div/mod by 0, matching `evalIRStmt`). -/
def SolanaExpr.eval (env : Nat → UInt64) : SolanaExpr → Option UInt64
  | .var i => some (env i)
  | .const v => some v
  | .binOp op l r =>
    match l.eval env, r.eval env with
    | some lv, some rv =>
      if (op == .div64 || op == .mod64) && rv == 0 then none
      else if (op == .div32 || op == .mod32) && rv.toUInt32 == 0 then none
      else some (evalBinOp op lv rv)
    | _, _ => none
  | .cmp op l r =>
    match l.eval env, r.eval env with
    | some lv, some rv => some (if op.evalU64 lv rv then 1 else 0)
    | _, _ => none

/-- Exact `SolanaM` syscall dispatch matching `solanaSyscallSem` on `SvmState`. -/
def evalSolanaSyscall (sym : String) (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :
    SolanaM (Option UInt64) := fun s =>
  match solanaSyscallSem.call sym args s.mem s.toMeta with
  | none => .ok none s
  | some (rv, mem', meta') => .ok (some rv) (SvmState.ofMemMeta mem' meta')

def findSolanaHelper? (helpers : List SolanaFunc) (lbl : String) : Option SolanaFunc :=
  helpers.find? (fun f => f.labelPrefix == lbl)

def packArgs5 (vals : List UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (vals.getD 0 0, vals.getD 1 0, vals.getD 2 0, vals.getD 3 0, vals.getD 4 0)

def updateEnv (env : Nat → UInt64) (idx : Nat) (v : UInt64) : Nat → UInt64 :=
  fun i => if i == idx then v else env i

def initLocalEnv (numParams : Nat) (argVals : List UInt64) : Nat → UInt64 :=
  fun i => if i < numParams then argVals.getD i 0 else 0

/-- Exact fuel-indexed `SolanaM` denotational semantics of `SolanaStmt` lists (mutual with `SolanaFunc` calls). -/
def evalSolanaStmts (helpers : List SolanaFunc) :
    Nat → (Nat → UInt64) → List SolanaStmt → SolanaM (Option (Nat → UInt64))
  | 0, _, _ => pure none
  | fuel + 1, env, stmts =>
    match stmts with
    | [] => pure (some env)
    | stmt :: rest =>
      match stmt with
      | .assign dst e =>
        match e.eval env with
        | none => pure none
        | some v => evalSolanaStmts helpers fuel (updateEnv env dst v) rest
      | .load sz dst base off => do
        let v ← solanaLoad sz (env base + signExt16 off)
        evalSolanaStmts helpers fuel (updateEnv env dst v) rest
      | .store sz base off val => do
        solanaStore sz (env base + signExt16 off) (env val)
        evalSolanaStmts helpers fuel env rest
      | .require cond errCode => do
        SolanaM.require (env cond != 0) errCode
        evalSolanaStmts helpers fuel env rest
      | .fail errCode =>
        SolanaM.fail errCode
      | .ifElse cond tBody eBody => do
        let branchRes ← evalSolanaStmts helpers fuel env (if env cond != 0 then tBody else eBody)
        match branchRes with
        | none => pure none
        | some env1 => evalSolanaStmts helpers fuel env1 rest
      | .whileLoop cond body => do
        if env cond != 0 then
          let bodyRes ← evalSolanaStmts helpers fuel env body
          match bodyRes with
          | none => pure none
          | some env1 => evalSolanaStmts helpers fuel env1 (.whileLoop cond body :: rest)
        else
          evalSolanaStmts helpers fuel env rest
      | .syscall dst? sym args => do
        let rv? ← evalSolanaSyscall sym (packArgs5 (args.map env))
        match rv? with
        | none => pure none
        | some rv =>
          let env1 := match dst? with | some d => updateEnv env d rv | none => env
          evalSolanaStmts helpers fuel env1 rest
      | .call dst? fnLabel args =>
        match findSolanaHelper? helpers fnLabel with
        | none => pure none
        | some hf =>
          if args.length == hf.numParams then fun s =>
            match evalSolanaStmts helpers fuel (initLocalEnv hf.numParams (args.map env)) hf.body s with
            | .ok none s' => .ok none s'
            | .ok (some cEnv) s' =>
              let rv := cEnv hf.retVar
              let env1 := match dst? with | some d => updateEnv env d rv | none => env
              evalSolanaStmts helpers fuel env1 rest s'
            | .err code s' =>
              let env1 := match dst? with | some d => updateEnv env d code | none => env
              evalSolanaStmts helpers fuel env1 rest s'
          else pure none

/-- Raw-word execution of a `SolanaFunc`, preserving its explicit return and error payloads. -/
def evalSolanaFunc (helpers : List SolanaFunc) (fuel : Nat) (fn : SolanaFunc) (argVals : List UInt64)
    (s0 : SvmState) : Option (UInt64 × SvmState) :=
  match evalSolanaStmts helpers fuel (initLocalEnv fn.numParams argVals) fn.body s0 with
  | .ok none _ => none
  | .ok (some env') s' => some (env' fn.retVar, s')
  | .err code s' => some (code, s')

/-- Exact `SolanaM` execution of a complete `SolanaProg` entrypoint! -/
def evalSolanaProg (sp : SolanaProg) (fuel : Nat) (inputPtr : UInt64) (s0 : SvmState) :
    Option (UInt64 × SvmState) :=
  evalSolanaFunc sp.helpers fuel sp.entry [inputPtr] s0

/-! ## 4. Total Strict-SSA CPS Compiler (`compileSolanaProg : SolanaProg → Program`) -/

/-- Well-formedness of a `SolanaFunc`: all local variable indices `< numVars`,
    all syscall/call arities `≤ 5`, and `numParams ≤ numVars`, `numParams ≤ 5`, `retVar < numVars`. -/
def SolanaExpr.wf (numVars : Nat) : SolanaExpr → Bool
  | .var i => i < numVars
  | .const _ => true
  | .binOp _ l r => l.wf numVars && r.wf numVars
  | .cmp _ l r => l.wf numVars && r.wf numVars

def SolanaStmt.wf (numVars : Nat) : SolanaStmt → Bool
  | .assign dst e => dst < numVars && e.wf numVars
  | .load _ dst base _ => dst < numVars && base < numVars
  | .store _ base _ val => base < numVars && val < numVars
  | .require cond _ => cond < numVars
  | .fail _ => true
  | .ifElse cond t e => cond < numVars && t.all (SolanaStmt.wf numVars) && e.all (SolanaStmt.wf numVars)
  | .whileLoop cond b => cond < numVars && b.all (SolanaStmt.wf numVars)
  | .syscall dst? _ args =>
    (match dst? with | some d => d < numVars | none => true) &&
    args.length ≤ 5 && args.all (· < numVars)
  | .call dst? _ args =>
    (match dst? with | some d => d < numVars | none => true) &&
    args.length ≤ 5 && args.all (· < numVars)

def SolanaFunc.wf (fn : SolanaFunc) : Bool :=
  fn.numParams ≤ fn.numVars &&
  fn.numParams ≤ 5 &&
  fn.retVar < fn.numVars &&
  fn.body.all (SolanaStmt.wf fn.numVars)

def SolanaProg.wf (sp : SolanaProg) : Bool :=
  sp.entry.wf &&
  sp.entry.numParams == 1 &&
  sp.helpers.all SolanaFunc.wf

/-- Pure SSA builder state for compiling one `SolanaFunc` into `SbfIR.Func`. -/
structure BuildSt where
  blocks   : List Block
  nextBid  : Nat
  nextVReg : Nat
  deriving Repr

def BuildSt.freshReg (st : BuildSt) : VReg × BuildSt :=
  (st.nextVReg, { st with nextVReg := st.nextVReg + 1 })

def BuildSt.freshRegs : Nat → BuildSt → List VReg × BuildSt
  | 0, st => ([], st)
  | k + 1, st =>
    let (r, st1) := st.freshReg
    let (rs, st2) := BuildSt.freshRegs k st1
    (r :: rs, st2)

def BuildSt.freshBid (st : BuildSt) : BlockId × BuildSt :=
  (st.nextBid, { st with nextBid := st.nextBid + 1 })

def BuildSt.emitBlock (st : BuildSt) (blk : Block) : BuildSt :=
  { st with blocks := st.blocks ++ [blk] }

def listSet (l : List VReg) (idx : Nat) (v : VReg) : List VReg :=
  l.set idx v

/-- Compile a `SolanaExpr` to straight-line `SbfIR` statements returning the result `VReg`. -/
def compileExpr (varMap : List VReg) (e : SolanaExpr) (st : BuildSt) :
    VReg × List Stmt × BuildSt :=
  match e with
  | .var i => (varMap.getD i 0, [], st)
  | .const v =>
    let (r, st1) := st.freshReg
    (r, [.constImm r v], st1)
  | .binOp op l r =>
    let (rl, sl, st1) := compileExpr varMap l st
    let (rr, sr, st2) := compileExpr varMap r st1
    let (rd, st3) := st2.freshReg
    (rd, sl ++ sr ++ [.binOp op rd rl rr], st3)
  | .cmp op l r =>
    let (rl, sl, st1) := compileExpr varMap l st
    let (rr, sr, st2) := compileExpr varMap r st1
    let (rd, st3) := st2.freshReg
    (rd, sl ++ sr ++ [.cmp op rd rl rr], st3)

/-- Total CPS compiler for a list of `SolanaStmt`s:
    - `entryBid` is a freshly reserved (not yet emitted) `BlockId` taking `entryParams` (`length = numVars`),
    - `contBid` is a continuation `BlockId` taking `numVars` params (representing normal exit),
    - Emits all closed blocks into `st.blocks` (starting with `entryBid`) and returns the extended `BuildSt`. -/
def compileStmts (numVars : Nat) :
    List SolanaStmt → BlockId → List VReg → BlockId → BuildSt → BuildSt
  | [], entryBid, entryParams, contBid, st =>
    st.emitBlock { id := entryBid, params := entryParams.toArray, stmts := #[],
                   term := .jmp contBid entryParams.toArray }
  | stmt :: rest, entryBid, entryParams, contBid, st =>
    match stmt with
    | .assign dst e =>
      let (rVal, eStmts, st1) := compileExpr entryParams e st
      let (midBid, st2) := st1.freshBid
      let (midParams, st3) := BuildSt.freshRegs numVars st2
      let nextArgs := listSet entryParams dst rVal
      let st4 := st3.emitBlock {
        id := entryBid, params := entryParams.toArray, stmts := eStmts.toArray,
        term := .jmp midBid nextArgs.toArray }
      compileStmts numVars rest midBid midParams contBid st4
    | .load sz dst base off =>
      let (rVal, st1) := st.freshReg
      let (midBid, st2) := st1.freshBid
      let (midParams, st3) := BuildSt.freshRegs numVars st2
      let nextArgs := listSet entryParams dst rVal
      let st4 := st3.emitBlock {
        id := entryBid, params := entryParams.toArray,
        stmts := #[.load sz rVal (entryParams.getD base 0) off],
        term := .jmp midBid nextArgs.toArray }
      compileStmts numVars rest midBid midParams contBid st4
    | .store sz base off val =>
      let (midBid, st1) := st.freshBid
      let (midParams, st2) := BuildSt.freshRegs numVars st1
      let st3 := st2.emitBlock {
        id := entryBid, params := entryParams.toArray,
        stmts := #[.store sz (entryParams.getD base 0) off (entryParams.getD val 0)],
        term := .jmp midBid entryParams.toArray }
      compileStmts numVars rest midBid midParams contBid st3
    | .fail errCode =>
      let (rErr, st1) := st.freshReg
      st1.emitBlock {
        id := entryBid, params := entryParams.toArray,
        stmts := #[.constImm rErr errCode],
        term := .ret rErr }
    | .require cond errCode =>
      let (okBid, st1) := st.freshBid
      let (okParams, st2) := BuildSt.freshRegs numVars st1
      let (failBid, st3) := st2.freshBid
      let (rErr, st4) := st3.freshReg
      let st5 := st4.emitBlock {
        id := entryBid, params := entryParams.toArray, stmts := #[],
        term := .br (entryParams.getD cond 0) okBid entryParams.toArray failBid #[] }
      let st6 := st5.emitBlock {
        id := failBid, params := #[],
        stmts := #[.constImm rErr errCode],
        term := .ret rErr }
      compileStmts numVars rest okBid okParams contBid st6
    | .ifElse cond tBody eBody =>
      let (tBid, st1) := st.freshBid
      let (tParams, st2) := BuildSt.freshRegs numVars st1
      let (eBid, st3) := st2.freshBid
      let (eParams, st4) := BuildSt.freshRegs numVars st3
      let (joinBid, st5) := st4.freshBid
      let (joinParams, st6) := BuildSt.freshRegs numVars st5
      let st7 := st6.emitBlock {
        id := entryBid, params := entryParams.toArray, stmts := #[],
        term := .br (entryParams.getD cond 0) tBid entryParams.toArray eBid entryParams.toArray }
      let st8 := compileStmts numVars tBody tBid tParams joinBid st7
      let st9 := compileStmts numVars eBody eBid eParams joinBid st8
      compileStmts numVars rest joinBid joinParams contBid st9
    | .whileLoop cond body =>
      let (hdrBid, st1) := st.freshBid
      let (hdrParams, st2) := BuildSt.freshRegs numVars st1
      let (bodyBid, st3) := st2.freshBid
      let (bodyParams, st4) := BuildSt.freshRegs numVars st3
      let (exitBid, st5) := st4.freshBid
      let (exitParams, st6) := BuildSt.freshRegs numVars st5
      let st7 := st6.emitBlock {
        id := entryBid, params := entryParams.toArray, stmts := #[],
        term := .jmp hdrBid entryParams.toArray }
      let st8 := st7.emitBlock {
        id := hdrBid, params := hdrParams.toArray, stmts := #[],
        term := .br (hdrParams.getD cond 0) bodyBid hdrParams.toArray exitBid hdrParams.toArray }
      let st9 := compileStmts numVars body bodyBid bodyParams hdrBid st8
      compileStmts numVars rest exitBid exitParams contBid st9
    | .syscall dst? sym args =>
      let argRegs := (args.map (fun i => entryParams.getD i 0)).toArray
      let (rDst?, st1) := match dst? with
        | some _ => let (r, s') := st.freshReg; (some r, s')
        | none => (none, st)
      let (midBid, st2) := st1.freshBid
      let (midParams, st3) := BuildSt.freshRegs numVars st2
      let nextArgs := match dst?, rDst? with
        | some d, some r => listSet entryParams d r
        | _, _ => entryParams
      let st4 := st3.emitBlock {
        id := entryBid, params := entryParams.toArray,
        stmts := #[.syscall rDst? sym argRegs],
        term := .jmp midBid nextArgs.toArray }
      compileStmts numVars rest midBid midParams contBid st4
    | .call dst? fnLabel args =>
      let argRegs := (args.map (fun i => entryParams.getD i 0)).toArray
      let (rDst?, st1) := match dst? with
        | some _ => let (r, s') := st.freshReg; (some r, s')
        | none => (none, st)
      let (midBid, st2) := st1.freshBid
      let (midParams, st3) := BuildSt.freshRegs numVars st2
      let nextArgs := match dst?, rDst? with
        | some d, some r => listSet entryParams d r
        | _, _ => entryParams
      let st4 := st3.emitBlock {
        id := entryBid, params := entryParams.toArray,
        stmts := #[.call rDst? fnLabel argRegs],
        term := .jmp midBid nextArgs.toArray }
      compileStmts numVars rest midBid midParams contBid st4

/-- Emit zero-initialization statements for non-parameter locals `numParams .. numVars - 1`. -/
def emitZeroLocals : Nat → BuildSt → List VReg × List Stmt × BuildSt
  | 0, st => ([], [], st)
  | k + 1, st =>
    let (r, st1) := st.freshReg
    let (rs, ss, st2) := emitZeroLocals k st1
    (r :: rs, .constImm r 0 :: ss, st2)

/-- Compile a `SolanaFunc` into a strict-SSA `SbfIR.Func` with block `0` as entry (0 block params,
    no incoming edges to block 0). -/
def compileSolanaFunc (fn : SolanaFunc) (isEntry : Bool := true) : Func :=
  let st0 : BuildSt := { blocks := [], nextBid := 1, nextVReg := 0 }
  let (fnParams, st1) := BuildSt.freshRegs fn.numParams st0
  let (zeroRegs, zeroStmts, st2) := emitZeroLocals (fn.numVars - fn.numParams) st1
  let initMap := fnParams ++ zeroRegs
  let (bodyBid, st3) := st2.freshBid
  let (bodyParams, st4) := BuildSt.freshRegs fn.numVars st3
  let (retBid, st5) := st4.freshBid
  let (retParams, st6) := BuildSt.freshRegs fn.numVars st5
  let st7 := st6.emitBlock {
    id := 0, params := #[], stmts := zeroStmts.toArray,
    term := .jmp bodyBid initMap.toArray }
  let st8 := st7.emitBlock {
    id := retBid, params := retParams.toArray, stmts := #[],
    term := .ret (retParams.getD fn.retVar 0) }
  let st9 := compileStmts fn.numVars fn.body bodyBid bodyParams retBid st8
  { name := fn.name
    labelPrefix := fn.labelPrefix
    isEntry := isEntry
    params := fnParams.toArray
    blocks := st9.blocks.toArray
    nextVReg := st9.nextVReg
    stackAllocBytes := 0 }

/-- Compile a complete multi-function `SolanaProg` into an `SbfIR.Program`! -/
def compileSolanaProg (sp : SolanaProg) : Program :=
  { entry := compileSolanaFunc sp.entry true
    helpers := (sp.helpers.map (fun h => compileSolanaFunc h false)).toArray
    rodata := ByteArray.empty }

/-! ## 5. Monotonicity & Structural Lemmas for the CPS Compiler -/

/-- `BuildSt` invariant: every block in `st.blocks` has ID `< st.nextBid`, and every block
    in `st.blocks` has a unique ID (no duplicate IDs). -/
def BuildInv (st : BuildSt) : Prop :=
  (∀ b ∈ st.blocks, b.id < st.nextBid) ∧
  listNoDup (st.blocks.map (·.id)) = true

/-- Monotone block-table extension: every lookup in `bs1` is preserved in `bs2`. -/
def BlocksExtend (bs1 bs2 : List Block) : Prop :=
  ∀ bid blk, findBlock? bs1 bid = some blk → findBlock? bs2 bid = some blk

private theorem blocksExtend_refl (bs : List Block) : BlocksExtend bs bs :=
  fun _ _ h => h

private theorem blocksExtend_trans {bs1 bs2 bs3 : List Block}
    (h1 : BlocksExtend bs1 bs2) (h2 : BlocksExtend bs2 bs3) : BlocksExtend bs1 bs3 :=
  fun bid blk h => h2 bid blk (h1 bid blk h)

private theorem findBlock_append_left (bs1 bs2 : List Block) (bid : BlockId) (blk : Block)
    (h : findBlock? bs1 bid = some blk) : findBlock? (bs1 ++ bs2) bid = some blk := by
  induction bs1 with
  | nil => cases h
  | cons b rest ih =>
    unfold findBlock? at h ⊢
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hb : (b.id == bid) with
    | true => rw [hb] at h; exact h
    | false => rw [hb] at h; exact ih h

private theorem findBlock_append_right_fresh (bs : List Block) (blk : Block)
    (hFresh : ∀ b ∈ bs, b.id ≠ blk.id) :
    findBlock? (bs ++ [blk]) blk.id = some blk := by
  induction bs with
  | nil => simp [findBlock?]
  | cons b rest ih =>
    unfold findBlock?
    simp only [List.cons_append, List.find?_cons]
    have hNe : (b.id == blk.id) = false := beq_false_of_ne (hFresh b (List.mem_cons_self ..))
    rw [hNe]
    exact ih (fun x hx => hFresh x (List.mem_cons_of_mem b hx))

private theorem buildSt_freshRegs_spec (k : Nat) (st : BuildSt) :
    (BuildSt.freshRegs k st).1.length = k ∧
    (BuildSt.freshRegs k st).2.blocks = st.blocks ∧
    (BuildSt.freshRegs k st).2.nextBid = st.nextBid ∧
    st.nextVReg ≤ (BuildSt.freshRegs k st).2.nextVReg ∧
    (∀ r ∈ (BuildSt.freshRegs k st).1, st.nextVReg ≤ r ∧ r < (BuildSt.freshRegs k st).2.nextVReg) ∧
    listNoDup (BuildSt.freshRegs k st).1 = true := by
  induction k generalizing st with
  | zero => exact ⟨rfl, rfl, rfl, Nat.le_refl _, (fun _ h => by cases h), rfl⟩
  | succ k ih =>
    unfold BuildSt.freshRegs BuildSt.freshReg; dsimp only
    rcases ih { st with nextVReg := st.nextVReg + 1 } with ⟨hLen, hBlk, hBid, hVReg, hMem, hND⟩
    dsimp only at hLen hBlk hBid hVReg hMem hND
    refine ⟨by simp [hLen], hBlk, hBid, Nat.le_trans (Nat.le_succ _) hVReg, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hIn
      · exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hVReg⟩
      · have h := hMem r hIn; exact ⟨Nat.le_trans (Nat.le_succ _) h.1, h.2⟩
    · simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not]
      refine ⟨fun hIn => ?_, hND⟩
      have h := hMem st.nextVReg hIn; exact Nat.not_lt.mpr h.1 (Nat.lt_succ_self _)

private theorem emitZeroLocals_spec (k : Nat) (st : BuildSt) :
    (emitZeroLocals k st).1.length = k ∧
    (emitZeroLocals k st).2.2.blocks = st.blocks ∧
    (emitZeroLocals k st).2.2.nextBid = st.nextBid ∧
    st.nextVReg ≤ (emitZeroLocals k st).2.2.nextVReg ∧
    (∀ r ∈ (emitZeroLocals k st).1, st.nextVReg ≤ r ∧ r < (emitZeroLocals k st).2.2.nextVReg) ∧
    (∀ (prog : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat) (irst : IRState) (env : SvmMeta),
      ∃ irst',
        evalIRProgBlocks.evalIRProgStmts prog sys fuel (emitZeroLocals k st).2.1 irst env = some (irst', env) ∧
        (∀ r ∈ (emitZeroLocals k st).1, irst'.vregs r = 0) ∧
        (∀ u, u < st.nextVReg → irst'.vregs u = irst.vregs u) ∧
        irst'.mem = irst.mem ∧ irst'.stackPtr = irst.stackPtr ∧ irst'.rodataBase = irst.rodataBase) := by
  induction k generalizing st with
  | zero =>
    refine ⟨rfl, rfl, rfl, Nat.le_refl _, (fun _ h => by cases h),
           fun _ _ _ irst env => ⟨irst, ?_, (fun _ h => by cases h), (fun _ _ => rfl), rfl, rfl, rfl⟩⟩
    simp [emitZeroLocals, evalIRProgBlocks.evalIRProgStmts]
  | succ k ih =>
    unfold emitZeroLocals BuildSt.freshReg; dsimp only
    rcases ih { st with nextVReg := st.nextVReg + 1 } with ⟨hLen, hBlk, hBid, hVReg, hMem, hEval⟩
    dsimp only at hLen hBlk hBid hVReg hMem hEval
    refine ⟨by simp [hLen], hBlk, hBid, Nat.le_trans (Nat.le_succ _) hVReg, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hIn
      · exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hVReg⟩
      · have h := hMem r hIn; exact ⟨Nat.le_trans (Nat.le_succ _) h.1, h.2⟩
    · intro prog sys fuel irst env
      rcases hEval prog sys fuel (irst.setVReg st.nextVReg 0) env with
        ⟨irst', hEv, hZ, hPres, hMem', hSp, hRo⟩
      refine ⟨irst', ?_, ?_, ?_, hMem', hSp, hRo⟩
      · simpa [evalIRProgBlocks.evalIRProgStmts, evalIRStmt] using hEv
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hIn
        · rw [hPres st.nextVReg (Nat.lt_succ_self _)]; simp [IRState.setVReg]
        · exact hZ r hIn
      · intro u hu
        rw [hPres u (Nat.lt_succ_of_lt hu)]; exact IRState.setVReg_ne irst st.nextVReg u 0 (Nat.ne_of_lt hu)

private theorem evalIRProgStmts_append {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (fuel : Nat)
    (ss1 ss2 : List Stmt) (irst : IRState) (env : σ) :
    evalIRProgBlocks.evalIRProgStmts prog sys fuel (ss1 ++ ss2) irst env =
      match evalIRProgBlocks.evalIRProgStmts prog sys fuel ss1 irst env with
      | none => none
      | some (irst1, env1) => evalIRProgBlocks.evalIRProgStmts prog sys fuel ss2 irst1 env1 := by
  induction ss1 generalizing irst env with
  | nil => simp [evalIRProgBlocks.evalIRProgStmts]
  | cons s rest ih =>
    rw [List.cons_append, evalIRProgStmts_cons_eq, evalIRProgStmts_cons_eq]
    cases s with
    | syscall dst? sym args =>
      dsimp only
      cases sys.call sym (evalCallArgs irst args) irst.mem env with
      | none => rfl
      | some res => exact ih _ _
    | call dst? fnLabel args =>
      dsimp only
      cases findHelper? prog.helpers.toList fnLabel with
      | none => rfl
      | some hf =>
        by_cases hEq : (args.size == hf.params.size) = true
        · simp only [hEq, ↓reduceIte]
          cases evalIRProgBlocks prog sys hf fuel 0
              (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                irst.rodataBase irst.rodataBytes) env with
          | stuck => rfl
          | halted rv m' e' => exact ih _ _
          | haltedTagWord _ _ _ _ => rfl
        · have hF : (args.size == hf.params.size) = false := Bool.eq_false_iff.mpr hEq
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
    | callTagWord tag word fnLabel args =>
      dsimp only
      cases findHelper? prog.helpers.toList fnLabel with
      | none => rfl
      | some hf =>
        by_cases hEq : (args.size == hf.params.size) = true
        · simp only [hEq, ↓reduceIte]
          cases evalIRProgBlocks prog sys hf fuel 0
              (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                irst.rodataBase irst.rodataBytes) env with
          | stuck => rfl
          | halted _ _ _ => rfl
          | haltedTagWord a b m' e' => exact ih _ _
        · have hF : (args.size == hf.params.size) = false := Bool.eq_false_iff.mpr hEq
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
    | _ =>
      dsimp only
      cases evalIRStmt _ irst with
      | none => rfl
      | some irst1 => exact ih irst1 env

private theorem compileExpr_meta (varMap : List VReg) (e : SolanaExpr) (st : BuildSt) :
    (compileExpr varMap e st).2.2.blocks = st.blocks ∧
    (compileExpr varMap e st).2.2.nextBid = st.nextBid ∧
    st.nextVReg ≤ (compileExpr varMap e st).2.2.nextVReg ∧
    ((∀ u ∈ varMap, u < st.nextVReg) → e.wf varMap.length = true →
      (compileExpr varMap e st).1 < (compileExpr varMap e st).2.2.nextVReg) := by
  induction e generalizing st with
  | var i =>
    refine ⟨rfl, rfl, Nat.le_refl _, fun hBound hWf => ?_⟩
    simp only [SolanaExpr.wf, decide_eq_true_eq] at hWf
    have hGet : varMap.getD i 0 = varMap[i] := by simp [List.getD, hWf]
    rw [compileExpr]; dsimp only; rw [hGet]
    exact hBound varMap[i] (List.getElem_mem hWf)
  | const v =>
    exact ⟨rfl, rfl, Nat.le_succ _, fun _ _ => Nat.lt_succ_self _⟩
  | binOp op l r ihL ihR =>
    unfold compileExpr; dsimp only
    have hL := ihL st
    have hR := ihR (compileExpr varMap l st).2.2
    refine ⟨hR.1.trans hL.1, hR.2.1.trans hL.2.1,
            Nat.le_trans hL.2.2.1 (Nat.le_trans hR.2.2.1 (Nat.le_succ _)),
            fun _ _ => Nat.lt_succ_self _⟩
  | cmp op l r ihL ihR =>
    unfold compileExpr; dsimp only
    have hL := ihL st
    have hR := ihR (compileExpr varMap l st).2.2
    refine ⟨hR.1.trans hL.1, hR.2.1.trans hL.2.1,
            Nat.le_trans hL.2.2.1 (Nat.le_trans hR.2.2.1 (Nat.le_succ _)),
            fun _ _ => Nat.lt_succ_self _⟩

private theorem compileExpr_eval (varMap : List VReg) (e : SolanaExpr) (st : BuildSt)
    (prog : Program) (sys : IRSyscallSem SvmMeta) (fuel : Nat)
    (env : Nat → UInt64) (val : UInt64) (irst : IRState) (md : SvmMeta)
    (hBound : ∀ u ∈ varMap, u < st.nextVReg)
    (hWf : e.wf varMap.length = true)
    (hEnv : ∀ i < varMap.length, irst.vregs (varMap.getD i 0) = env i)
    (hEval : e.eval env = some val) :
    ∃ irst',
      evalIRProgBlocks.evalIRProgStmts prog sys fuel (compileExpr varMap e st).2.1 irst md = some (irst', md) ∧
      irst'.vregs (compileExpr varMap e st).1 = val ∧
      (∀ u < st.nextVReg, irst'.vregs u = irst.vregs u) ∧
      irst'.mem = irst.mem ∧ irst'.stackPtr = irst.stackPtr ∧ irst'.rodataBase = irst.rodataBase := by
  induction e generalizing st val irst with
  | var i =>
    simp only [SolanaExpr.wf, decide_eq_true_eq] at hWf
    simp only [SolanaExpr.eval, Option.some.injEq] at hEval
    subst hEval
    exact ⟨irst, by simp [compileExpr, evalIRProgBlocks.evalIRProgStmts], hEnv i hWf, fun _ _ => rfl, rfl, rfl, rfl⟩
  | const v =>
    simp only [SolanaExpr.eval, Option.some.injEq] at hEval
    subst hEval
    refine ⟨irst.setVReg st.nextVReg v, ?_, by simp [compileExpr, BuildSt.freshReg],
            fun u hu => IRState.setVReg_ne irst st.nextVReg u v (Nat.ne_of_lt hu), rfl, rfl, rfl⟩
    simp only [compileExpr, BuildSt.freshReg]
    rw [evalIRProgStmts_cons_eq]; simp [evalIRStmt, evalIRProgBlocks.evalIRProgStmts]
  | binOp op l r ihL ihR =>
    simp only [SolanaExpr.wf, Bool.and_eq_true] at hWf
    simp only [SolanaExpr.eval] at hEval
    cases hlE : l.eval env with
    | none => rw [hlE] at hEval; cases hEval
    | some lv =>
      rw [hlE] at hEval
      cases hrE : r.eval env with
      | none => rw [hrE] at hEval; cases hEval
      | some rv =>
        rw [hrE] at hEval; dsimp only at hEval
        by_cases hD64 : ((op == .div64 || op == .mod64) && rv == 0) = true
        · simp only [hD64, ↓reduceIte] at hEval; cases hEval
        · have hD64f : ((op == .div64 || op == .mod64) && rv == 0) = false := Bool.eq_false_iff.mpr hD64
          simp only [hD64f, Bool.false_eq_true, ↓reduceIte] at hEval
          by_cases hD32 : ((op == .div32 || op == .mod32) && rv.toUInt32 == 0) = true
          · simp only [hD32, ↓reduceIte] at hEval; cases hEval
          · have hD32f : ((op == .div32 || op == .mod32) && rv.toUInt32 == 0) = false := Bool.eq_false_iff.mpr hD32
            simp only [hD32f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEval
            subst hEval
            unfold compileExpr; dsimp only
            have hMetaL := compileExpr_meta varMap l st
            have hMetaR := compileExpr_meta varMap r (compileExpr varMap l st).2.2
            have hRlLt : (compileExpr varMap l st).1 < (compileExpr varMap l st).2.2.nextVReg :=
              hMetaL.2.2.2 hBound hWf.1
            rcases ihL st lv irst hBound hWf.1 hEnv hlE with
              ⟨irst1, hEv1, hVal1, hPres1, hM1, hSp1, hRo1⟩
            have hBound1 : ∀ u ∈ varMap, u < (compileExpr varMap l st).2.2.nextVReg :=
              fun u hu => Nat.lt_of_lt_of_le (hBound u hu) hMetaL.2.2.1
            have hEnv1 : ∀ i < varMap.length, irst1.vregs (varMap.getD i 0) = env i := fun i hi => by
              have hMem : varMap.getD i 0 ∈ varMap := by
                have hG : varMap.getD i 0 = varMap[i] := by simp [List.getD, hi]
                rw [hG]; exact List.getElem_mem hi
              exact (hPres1 _ (hBound _ hMem)).trans (hEnv i hi)
            rcases ihR (compileExpr varMap l st).2.2 rv irst1 hBound1 hWf.2 hEnv1 hrE with
              ⟨irst2, hEv2, hVal2, hPres2, hM2, hSp2, hRo2⟩
            have hRlVal2 : irst2.vregs (compileExpr varMap l st).1 = lv :=
              (hPres2 _ hRlLt).trans hVal1
            let rd := (compileExpr varMap r (compileExpr varMap l st).2.2).2.2.nextVReg
            refine ⟨irst2.setVReg rd (evalBinOp op lv rv), ?_, by simp [BuildSt.freshReg, rd], ?_,
                    by rw [IRState.setVReg_mem, hM2, hM1],
                    by rw [IRState.setVReg_stackPtr, hSp2, hSp1],
                    by rw [IRState.setVReg_rodata, hRo2, hRo1]⟩
            · rw [evalIRProgStmts_append, evalIRProgStmts_append, hEv1]
              dsimp only
              rw [hEv2]
              dsimp only
              rw [evalIRProgStmts_cons_eq]
              simp only [evalIRStmt, hRlVal2, hVal2, hD64f, hD32f, Bool.false_eq_true, ↓reduceIte,
                evalIRProgBlocks.evalIRProgStmts, BuildSt.freshReg, rd]
            · intro u hu
              have hu1 : u < (compileExpr varMap l st).2.2.nextVReg := Nat.lt_of_lt_of_le hu hMetaL.2.2.1
              have hu2 : u < rd := Nat.lt_of_lt_of_le hu1 hMetaR.2.2.1
              rw [IRState.setVReg_ne _ rd u _ (Nat.ne_of_lt hu2), hPres2 u hu1, hPres1 u hu]
  | cmp op l r ihL ihR =>
    simp only [SolanaExpr.wf, Bool.and_eq_true] at hWf
    simp only [SolanaExpr.eval] at hEval
    cases hlE : l.eval env with
    | none => rw [hlE] at hEval; cases hEval
    | some lv =>
      rw [hlE] at hEval
      cases hrE : r.eval env with
      | none => rw [hrE] at hEval; cases hEval
      | some rv =>
        rw [hrE] at hEval; simp only [Option.some.injEq] at hEval
        subst hEval
        unfold compileExpr; dsimp only
        have hMetaL := compileExpr_meta varMap l st
        have hMetaR := compileExpr_meta varMap r (compileExpr varMap l st).2.2
        have hRlLt : (compileExpr varMap l st).1 < (compileExpr varMap l st).2.2.nextVReg :=
          hMetaL.2.2.2 hBound hWf.1
        rcases ihL st lv irst hBound hWf.1 hEnv hlE with
          ⟨irst1, hEv1, hVal1, hPres1, hM1, hSp1, hRo1⟩
        have hBound1 : ∀ u ∈ varMap, u < (compileExpr varMap l st).2.2.nextVReg :=
          fun u hu => Nat.lt_of_lt_of_le (hBound u hu) hMetaL.2.2.1
        have hEnv1 : ∀ i < varMap.length, irst1.vregs (varMap.getD i 0) = env i := fun i hi => by
          have hMem : varMap.getD i 0 ∈ varMap := by
            have hG : varMap.getD i 0 = varMap[i] := by simp [List.getD, hi]
            rw [hG]; exact List.getElem_mem hi
          exact (hPres1 _ (hBound _ hMem)).trans (hEnv i hi)
        rcases ihR (compileExpr varMap l st).2.2 rv irst1 hBound1 hWf.2 hEnv1 hrE with
          ⟨irst2, hEv2, hVal2, hPres2, hM2, hSp2, hRo2⟩
        have hRlVal2 : irst2.vregs (compileExpr varMap l st).1 = lv :=
          (hPres2 _ hRlLt).trans hVal1
        let rd := (compileExpr varMap r (compileExpr varMap l st).2.2).2.2.nextVReg
        refine ⟨irst2.setVReg rd (if op.evalU64 lv rv then 1 else 0), ?_, by simp [BuildSt.freshReg, rd], ?_,
                by rw [IRState.setVReg_mem, hM2, hM1],
                by rw [IRState.setVReg_stackPtr, hSp2, hSp1],
                by rw [IRState.setVReg_rodata, hRo2, hRo1]⟩
        · rw [evalIRProgStmts_append, evalIRProgStmts_append, hEv1]
          dsimp only
          rw [hEv2]
          dsimp only
          rw [evalIRProgStmts_cons_eq]
          simp only [evalIRStmt, hRlVal2, hVal2, evalIRProgBlocks.evalIRProgStmts, BuildSt.freshReg, rd]
        · intro u hu
          have hu1 : u < (compileExpr varMap l st).2.2.nextVReg := Nat.lt_of_lt_of_le hu hMetaL.2.2.1
          have hu2 : u < rd := Nat.lt_of_lt_of_le hu1 hMetaR.2.2.1
          rw [IRState.setVReg_ne _ rd u _ (Nat.ne_of_lt hu2), hPres2 u hu1, hPres1 u hu]

private theorem listNoDup_append_singleton {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α)
    (hNoDup : listNoDup l = true) (hFresh : x ∉ l) :
    listNoDup (l ++ [x]) = true := by
  induction l with
  | nil => simp [listNoDup]
  | cons a rest ih =>
    simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.cons_append, List.mem_append, List.mem_singleton] at hNoDup ⊢
    refine ⟨?_, ih hNoDup.2 (fun hIn => hFresh (List.mem_cons_of_mem a hIn))⟩
    rintro (hIn | rfl)
    · exact hNoDup.1 hIn
    · exact hFresh (List.mem_cons_self ..)

private theorem emitBlock_meta (st : BuildSt) (blk : Block)
    (hInv : BuildInv st) (hIdLt : blk.id < st.nextBid) (hFresh : ∀ b ∈ st.blocks, b.id ≠ blk.id) :
    BuildInv (st.emitBlock blk) ∧
    BlocksExtend st.blocks (st.emitBlock blk).blocks ∧
    findBlock? (st.emitBlock blk).blocks blk.id = some blk := by
  refine ⟨⟨?_, ?_⟩, fun bid b h => findBlock_append_left st.blocks [blk] bid b h,
          findBlock_append_right_fresh st.blocks blk hFresh⟩
  · intro b hb
    simp only [BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
    rcases hb with hOld | rfl
    · exact hInv.1 b hOld
    · exact hIdLt
  · simp only [BuildSt.emitBlock, List.map_append, List.map_cons, List.map_nil]
    apply listNoDup_append_singleton _ _ hInv.2
    intro hIn
    rcases List.mem_map.mp hIn with ⟨b, hb, hEq⟩
    exact hFresh b hb hEq

private theorem compileStmts_meta_full (numVars : Nat) :
    ∀ (stmts : List SolanaStmt) (entryBid : BlockId) (entryParams : List VReg)
      (contBid : BlockId) (st : BuildSt),
      BuildInv st →
      entryBid < st.nextBid →
      (∀ b ∈ st.blocks, b.id ≠ entryBid) →
      let st' := compileStmts numVars stmts entryBid entryParams contBid st
      BuildInv st' ∧
      BlocksExtend st.blocks st'.blocks ∧
      st.nextBid ≤ st'.nextBid ∧
      st.nextVReg ≤ st'.nextVReg ∧
      (∀ b ∈ st'.blocks, b ∈ st.blocks ∨ b.id = entryBid ∨ st.nextBid ≤ b.id) ∧
      (∃ blk, findBlock? st'.blocks entryBid = some blk ∧ blk.params.toList = entryParams)
  | [], eb, ep, cb, st, hInv, hLt, hFresh => by
    unfold compileStmts; dsimp only
    have hE := emitBlock_meta st { id := eb, params := ep.toArray, stmts := #[],
                                   term := .jmp cb ep.toArray } hInv hLt hFresh
    refine ⟨hE.1, hE.2.1, Nat.le_refl _, Nat.le_refl _, fun b hb => ?_, ⟨_, hE.2.2, by simp⟩⟩
    simp only [BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
    rcases hb with hOld | rfl
    · exact Or.inl hOld
    · exact Or.inr (Or.inl rfl)
  | .assign dst e :: r, eb, ep, cb, st, hInv, hLt, hFresh => by
    unfold compileStmts; dsimp only
    have hEM := compileExpr_meta ep e st
    let st1 := (compileExpr ep e st).2.2
    have hBlk1 : st1.blocks = st.blocks := hEM.1
    have hBid1 : st1.nextBid = st.nextBid := hEM.2.1
    have hVReg1 : st.nextVReg ≤ st1.nextVReg := hEM.2.2.1
    have hInv1 : BuildInv st1 := by rw [BuildInv, hBlk1, hBid1]; exact hInv
    let midBid := st1.nextBid
    let st2 := st1.freshBid.2
    have hFR := buildSt_freshRegs_spec numVars st2
    let st3 := (BuildSt.freshRegs numVars st2).2
    have hBlk3 : st3.blocks = st.blocks := hFR.2.1.trans hBlk1
    have hBid3 : st3.nextBid = st.nextBid + 1 := by
      have h1 : st3.nextBid = st2.nextBid := hFR.2.2.1
      have h2 : st2.nextBid = st1.nextBid + 1 := rfl
      omega
    have hInv3 : BuildInv st3 :=
      ⟨fun b hb => by rw [hBlk3] at hb; rw [hBid3]; exact Nat.lt_succ_of_lt (hInv.1 b hb), by rw [hBlk3]; exact hInv.2⟩
    let blkE : Block :=
      { id := eb, params := ep.toArray, stmts := (compileExpr ep e st).2.1.toArray,
        term := .jmp midBid (listSet ep dst (compileExpr ep e st).1).toArray }
    have hE := emitBlock_meta st3 blkE
      hInv3 (by show eb < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_of_lt hLt) (fun b hb => by rw [hBlk3] at hb; exact hFresh b hb)
    have hMidFresh : ∀ b ∈ (st3.emitBlock blkE).blocks, b.id ≠ midBid := by
      intro b hb; simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hb
      rcases hb with hOld | rfl
      · rw [hBlk3] at hOld; have := hInv.1 b hOld; show b.id ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt this
      · show eb ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt hLt
    have hR := compileStmts_meta_full numVars r midBid (BuildSt.freshRegs numVars st2).1 cb (st3.emitBlock blkE) hE.1
      (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega) hMidFresh
    refine ⟨hR.1, blocksExtend_trans (by rw [← hBlk3]; exact hE.2.1) hR.2.1, ?_, ?_, ?_,
            ⟨_, hR.2.1 _ _ hE.2.2, by simp [blkE]⟩⟩
    · exact Nat.le_trans (by show st.nextBid ≤ st3.nextBid; rw [hBid3]; exact Nat.le_succ _) hR.2.2.1
    · exact Nat.le_trans (Nat.le_trans hVReg1 hFR.2.2.2.1) hR.2.2.2.1
    · intro b hb
      rcases hR.2.2.2.2.1 b hb with hIn4 | hEqMid | hGe
      · simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hIn4
        rcases hIn4 with hOld | rfl
        · rw [hBlk3] at hOld; exact Or.inl hOld
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqMid]; show st.nextBid ≤ st1.nextBid; rw [hBid1]; exact Nat.le_refl _))
      · exact Or.inr (Or.inr (Nat.le_trans (by show st.nextBid ≤ st3.nextBid; rw [hBid3]; exact Nat.le_succ _) hGe))
  | .load sz dst base off :: r, eb, ep, cb, st, hInv, hLt, hFresh => by
    unfold compileStmts; dsimp only
    let st1 := st.freshReg.2
    let midBid := st1.nextBid
    let st2 := st1.freshBid.2
    have hFR := buildSt_freshRegs_spec numVars st2
    let st3 := (BuildSt.freshRegs numVars st2).2
    have hBlk3 : st3.blocks = st.blocks := hFR.2.1
    have hBid3 : st3.nextBid = st.nextBid + 1 := by
      have h1 : st3.nextBid = st2.nextBid := hFR.2.2.1
      have h2 : st2.nextBid = st.nextBid + 1 := rfl
      omega
    have hInv3 : BuildInv st3 :=
      ⟨fun b hb => by rw [hBlk3] at hb; rw [hBid3]; exact Nat.lt_succ_of_lt (hInv.1 b hb), by rw [hBlk3]; exact hInv.2⟩
    let blkE : Block :=
      { id := eb, params := ep.toArray,
        stmts := #[.load sz st.freshReg.1 (ep.getD base 0) off],
        term := .jmp midBid (listSet ep dst st.freshReg.1).toArray }
    have hE := emitBlock_meta st3 blkE
      hInv3 (by show eb < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_of_lt hLt) (fun b hb => by rw [hBlk3] at hb; exact hFresh b hb)
    have hMidFresh : ∀ b ∈ (st3.emitBlock blkE).blocks, b.id ≠ midBid := by
      intro b hb; simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hb
      rcases hb with hOld | rfl
      · rw [hBlk3] at hOld; exact Nat.ne_of_lt (hInv.1 b hOld)
      · exact Nat.ne_of_lt hLt
    have hR := compileStmts_meta_full numVars r midBid (BuildSt.freshRegs numVars st2).1 cb (st3.emitBlock blkE) hE.1
      (by show st.nextBid < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_self _) hMidFresh
    refine ⟨hR.1, blocksExtend_trans (by rw [← hBlk3]; exact hE.2.1) hR.2.1, ?_, ?_, ?_,
            ⟨_, hR.2.1 _ _ hE.2.2, by simp [blkE]⟩⟩
    · exact Nat.le_trans (by show st.nextBid ≤ st3.nextBid; rw [hBid3]; exact Nat.le_succ _) hR.2.2.1
    · exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) hFR.2.2.2.1) hR.2.2.2.1
    · intro b hb
      rcases hR.2.2.2.2.1 b hb with hIn4 | hEqMid | hGe
      · simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hIn4
        rcases hIn4 with hOld | rfl
        · rw [hBlk3] at hOld; exact Or.inl hOld
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqMid]; exact Nat.le_refl _))
      · exact Or.inr (Or.inr (Nat.le_trans (by show st.nextBid ≤ st3.nextBid; rw [hBid3]; exact Nat.le_succ _) hGe))
  | .store sz base off val :: r, eb, ep, cb, st, hInv, hLt, hFresh => by
    unfold compileStmts; dsimp only
    let midBid := st.nextBid
    let st1 := st.freshBid.2
    have hFR := buildSt_freshRegs_spec numVars st1
    let st2 := (BuildSt.freshRegs numVars st1).2
    have hBlk2 : st2.blocks = st.blocks := hFR.2.1
    have hBid2 : st2.nextBid = st.nextBid + 1 := by
      have h1 : st2.nextBid = st1.nextBid := hFR.2.2.1
      have h2 : st1.nextBid = st.nextBid + 1 := rfl
      omega
    have hInv2 : BuildInv st2 :=
      ⟨fun b hb => by rw [hBlk2] at hb; rw [hBid2]; exact Nat.lt_succ_of_lt (hInv.1 b hb), by rw [hBlk2]; exact hInv.2⟩
    let blkE : Block :=
      { id := eb, params := ep.toArray,
        stmts := #[.store sz (ep.getD base 0) off (ep.getD val 0)],
        term := .jmp midBid ep.toArray }
    have hE := emitBlock_meta st2 blkE
      hInv2 (by show eb < st2.nextBid; rw [hBid2]; exact Nat.lt_succ_of_lt hLt) (fun b hb => by rw [hBlk2] at hb; exact hFresh b hb)
    have hMidFresh : ∀ b ∈ (st2.emitBlock blkE).blocks, b.id ≠ midBid := by
      intro b hb; simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hb
      rcases hb with hOld | rfl
      · rw [hBlk2] at hOld; exact Nat.ne_of_lt (hInv.1 b hOld)
      · exact Nat.ne_of_lt hLt
    have hR := compileStmts_meta_full numVars r midBid (BuildSt.freshRegs numVars st1).1 cb (st2.emitBlock blkE) hE.1
      (by show st.nextBid < st2.nextBid; rw [hBid2]; exact Nat.lt_succ_self _) hMidFresh
    refine ⟨hR.1, blocksExtend_trans (by rw [← hBlk2]; exact hE.2.1) hR.2.1, ?_, ?_, ?_,
            ⟨_, hR.2.1 _ _ hE.2.2, by simp [blkE]⟩⟩
    · exact Nat.le_trans (by show st.nextBid ≤ st2.nextBid; rw [hBid2]; exact Nat.le_succ _) hR.2.2.1
    · exact Nat.le_trans hFR.2.2.2.1 hR.2.2.2.1
    · intro b hb
      rcases hR.2.2.2.2.1 b hb with hIn3 | hEqMid | hGe
      · simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hIn3
        rcases hIn3 with hOld | rfl
        · rw [hBlk2] at hOld; exact Or.inl hOld
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqMid]; exact Nat.le_refl _))
      · exact Or.inr (Or.inr (Nat.le_trans (by show st.nextBid ≤ st2.nextBid; rw [hBid2]; exact Nat.le_succ _) hGe))
  | .fail errCode :: _, eb, ep, _, st, hInv, hLt, hFresh => by
    unfold compileStmts; dsimp only
    have hE := emitBlock_meta st.freshReg.2
      { id := eb, params := ep.toArray, stmts := #[.constImm st.freshReg.1 errCode], term := .ret st.freshReg.1 }
      hInv hLt hFresh
    refine ⟨hE.1, hE.2.1, Nat.le_refl _, Nat.le_succ _, fun b hb => ?_, ⟨_, hE.2.2, by simp⟩⟩
    simp only [BuildSt.emitBlock, BuildSt.freshReg, List.mem_append, List.mem_singleton] at hb
    rcases hb with hOld | rfl
    · exact Or.inl hOld
    · exact Or.inr (Or.inl rfl)
  | .require cond errCode :: r, eb, ep, cb, st, hInv, hLt, hFresh => by
    unfold compileStmts; dsimp only
    let okBid := st.nextBid
    let st1 := st.freshBid.2
    have hFR := buildSt_freshRegs_spec numVars st1
    let st2 := (BuildSt.freshRegs numVars st1).2
    let failBid := st2.nextBid
    let st3 := st2.freshBid.2
    let st4 := st3.freshReg.2
    have hBlk4 : st4.blocks = st.blocks := hFR.2.1
    have hFailEq : failBid = st.nextBid + 1 := by
      have h1 : st2.nextBid = st1.nextBid := hFR.2.2.1
      have h2 : st1.nextBid = st.nextBid + 1 := rfl
      omega
    have hBid4 : st4.nextBid = st.nextBid + 2 := by
      have h1 : st4.nextBid = failBid + 1 := rfl; omega
    have hInv4 : BuildInv st4 :=
      ⟨fun b hb => by rw [hBlk4] at hb; rw [hBid4]; exact Nat.lt_trans (hInv.1 b hb) (by omega), by rw [hBlk4]; exact hInv.2⟩
    let blkE : Block :=
      { id := eb, params := ep.toArray, stmts := #[],
        term := .br (ep.getD cond 0) okBid ep.toArray failBid #[] }
    have hE1 := emitBlock_meta st4 blkE
      hInv4 (by show eb < st4.nextBid; rw [hBid4]; exact Nat.lt_trans hLt (by omega)) (fun b hb => by rw [hBlk4] at hb; exact hFresh b hb)
    have hFailFresh : ∀ b ∈ (st4.emitBlock blkE).blocks, b.id ≠ failBid := by
      intro b hb; simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hb
      rcases hb with hOld | rfl
      · rw [hBlk4] at hOld; exact Nat.ne_of_lt (Nat.lt_trans (hInv.1 b hOld) (by rw [hFailEq]; exact Nat.lt_succ_self _))
      · exact Nat.ne_of_lt (Nat.lt_trans hLt (by rw [hFailEq]; exact Nat.lt_succ_self _))
    let blkF : Block :=
      { id := failBid, params := #[], stmts := #[.constImm st3.freshReg.1 errCode], term := .ret st3.freshReg.1 }
    have hE2 := emitBlock_meta (st4.emitBlock blkE) blkF
      hE1.1 (by show failBid < st4.nextBid; rw [hFailEq, hBid4]; omega) hFailFresh
    have hOkFresh : ∀ b ∈ ((st4.emitBlock blkE).emitBlock blkF).blocks, b.id ≠ okBid := by
      intro b hb; simp only [BuildSt.emitBlock, blkE, blkF, List.mem_append, List.mem_singleton] at hb
      rcases hb with (hOld | rfl) | rfl
      · rw [hBlk4] at hOld; exact Nat.ne_of_lt (hInv.1 b hOld)
      · exact Nat.ne_of_lt hLt
      · show failBid ≠ st.nextBid; rw [hFailEq]; omega
    have hR := compileStmts_meta_full numVars r okBid (BuildSt.freshRegs numVars st1).1 cb ((st4.emitBlock blkE).emitBlock blkF) hE2.1
      (by show st.nextBid < st4.nextBid; rw [hBid4]; omega) hOkFresh
    refine ⟨hR.1, blocksExtend_trans (blocksExtend_trans (by rw [← hBlk4]; exact hE1.2.1) hE2.2.1) hR.2.1, ?_, ?_, ?_,
            ⟨_, hR.2.1 _ _ (hE2.2.1 _ _ hE1.2.2), by simp [blkE]⟩⟩
    · exact Nat.le_trans (by show st.nextBid ≤ st4.nextBid; rw [hBid4]; omega) hR.2.2.1
    · exact Nat.le_trans (Nat.le_trans hFR.2.2.2.1 (Nat.le_succ _)) hR.2.2.2.1
    · intro b hb
      rcases hR.2.2.2.2.1 b hb with hIn6 | hEqOk | hGe
      · simp only [BuildSt.emitBlock, blkE, blkF, List.mem_append, List.mem_singleton] at hIn6
        rcases hIn6 with (hOld | rfl) | rfl
        · rw [hBlk4] at hOld; exact Or.inl hOld
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by show st.nextBid ≤ failBid; rw [hFailEq]; omega))
      · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqOk]; exact Nat.le_refl _))
      · exact Or.inr (Or.inr (Nat.le_trans (by show st.nextBid ≤ st4.nextBid; rw [hBid4]; omega) hGe))
  | .ifElse cond tBody eBody :: r, eb, ep, cb, st, hInv, hLt, hFresh => by
    unfold compileStmts; dsimp only
    let tBid := st.nextBid
    let st1 := st.freshBid.2
    have hFR1 := buildSt_freshRegs_spec numVars st1
    let st2 := (BuildSt.freshRegs numVars st1).2
    let eBid := st2.nextBid
    let st3 := st2.freshBid.2
    have hFR2 := buildSt_freshRegs_spec numVars st3
    let st4 := (BuildSt.freshRegs numVars st3).2
    let joinBid := st4.nextBid
    let st5 := st4.freshBid.2
    have hFR3 := buildSt_freshRegs_spec numVars st5
    let st6 := (BuildSt.freshRegs numVars st5).2
    have hBlk6 : st6.blocks = st.blocks := hFR3.2.1.trans (hFR2.2.1.trans hFR1.2.1)
    have hEBid : eBid = st.nextBid + 1 := by
      have h1 : st2.nextBid = st1.nextBid := hFR1.2.2.1; have h2 : st1.nextBid = st.nextBid + 1 := rfl; omega
    have hJBid : joinBid = st.nextBid + 2 := by
      have h1 : st4.nextBid = st3.nextBid := hFR2.2.2.1; have h2 : st3.nextBid = eBid + 1 := rfl; omega
    have hN6 : st6.nextBid = st.nextBid + 3 := by
      have h1 : st6.nextBid = st5.nextBid := hFR3.2.2.1; have h2 : st5.nextBid = joinBid + 1 := rfl; omega
    have hInv6 : BuildInv st6 := ⟨fun b hb => by rw [hBlk6] at hb; rw [hN6]; exact Nat.lt_trans (hInv.1 b hb) (by omega), by rw [hBlk6]; exact hInv.2⟩
    let blkE : Block :=
      { id := eb, params := ep.toArray, stmts := #[],
        term := .br (ep.getD cond 0) tBid ep.toArray eBid ep.toArray }
    have hE := emitBlock_meta st6 blkE
      hInv6 (by show eb < st6.nextBid; rw [hN6]; exact Nat.lt_trans hLt (by omega)) (fun b hb => by rw [hBlk6] at hb; exact hFresh b hb)
    let st7 := st6.emitBlock blkE
    have hTFresh : ∀ b ∈ st7.blocks, b.id ≠ tBid := by
      intro b hb; simp only [st7, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
      rcases hb with hOld | rfl
      · rw [hBlk6] at hOld; exact Nat.ne_of_lt (hInv.1 b hOld)
      · exact Nat.ne_of_lt hLt
    have hT := compileStmts_meta_full numVars tBody tBid (BuildSt.freshRegs numVars st1).1 joinBid st7
      hE.1 (by show st.nextBid < st6.nextBid; rw [hN6]; omega) hTFresh
    let st8 := compileStmts numVars tBody tBid (BuildSt.freshRegs numVars st1).1 joinBid st7
    have hEFresh : ∀ b ∈ st8.blocks, b.id ≠ eBid := by
      intro b hb
      rcases hT.2.2.2.2.1 b hb with hIn7 | hEqT | hGe
      · simp only [st7, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hIn7
        rcases hIn7 with hOld | rfl
        · rw [hBlk6] at hOld; exact Nat.ne_of_lt (Nat.lt_trans (hInv.1 b hOld) (by rw [hEBid]; omega))
        · exact Nat.ne_of_lt (Nat.lt_trans hLt (by rw [hEBid]; omega))
      · rw [hEqT]; show st.nextBid ≠ eBid; rw [hEBid]; omega
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by show eBid < st6.nextBid; rw [hEBid, hN6]; omega) hGe)
    have hEB := compileStmts_meta_full numVars eBody eBid (BuildSt.freshRegs numVars st3).1 joinBid st8
      hT.1 (Nat.lt_of_lt_of_le (by show eBid < st6.nextBid; rw [hEBid, hN6]; omega) hT.2.2.1) hEFresh
    let st9 := compileStmts numVars eBody eBid (BuildSt.freshRegs numVars st3).1 joinBid st8
    have hJFresh : ∀ b ∈ st9.blocks, b.id ≠ joinBid := by
      intro b hb
      rcases hEB.2.2.2.2.1 b hb with hIn8 | hEqE | hGe
      · rcases hT.2.2.2.2.1 b hIn8 with hIn7 | hEqT | hGe7
        · simp only [st7, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hIn7
          rcases hIn7 with hOld | rfl
          · rw [hBlk6] at hOld; exact Nat.ne_of_lt (Nat.lt_trans (hInv.1 b hOld) (by rw [hJBid]; omega))
          · exact Nat.ne_of_lt (Nat.lt_trans hLt (by rw [hJBid]; omega))
        · rw [hEqT]; show st.nextBid ≠ joinBid; rw [hJBid]; omega
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by show joinBid < st6.nextBid; rw [hJBid, hN6]; omega) hGe7)
      · rw [hEqE]; show eBid ≠ joinBid; rw [hEBid, hJBid]; omega
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by show joinBid < st6.nextBid; rw [hJBid, hN6]; omega) hT.2.2.1) hGe)
    have hR := compileStmts_meta_full numVars r joinBid (BuildSt.freshRegs numVars st5).1 cb st9
      hEB.1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by show joinBid < st6.nextBid; rw [hJBid, hN6]; omega) hT.2.2.1) hEB.2.2.1) hJFresh
    refine ⟨hR.1,
            blocksExtend_trans (by rw [← hBlk6]; exact hE.2.1) (blocksExtend_trans hT.2.1 (blocksExtend_trans hEB.2.1 hR.2.1)),
            ?_, ?_, ?_, ⟨_, hR.2.1 _ _ (hEB.2.1 _ _ (hT.2.1 _ _ hE.2.2)), by simp [blkE]⟩⟩
    · exact Nat.le_trans (by show st.nextBid ≤ st6.nextBid; rw [hN6]; omega) (Nat.le_trans hT.2.2.1 (Nat.le_trans hEB.2.2.1 hR.2.2.1))
    · exact Nat.le_trans hFR1.2.2.2.1 (Nat.le_trans hFR2.2.2.2.1 (Nat.le_trans hFR3.2.2.2.1 (Nat.le_trans hT.2.2.2.1 (Nat.le_trans hEB.2.2.2.1 hR.2.2.2.1))))
    · intro b hb
      have hSt6Le : st.nextBid ≤ st6.nextBid := by rw [hN6]; omega
      rcases hR.2.2.2.2.1 b hb with hIn9 | hEqJ | hGe9
      · rcases hEB.2.2.2.2.1 b hIn9 with hIn8 | hEqE | hGe8
        · rcases hT.2.2.2.2.1 b hIn8 with hIn7 | hEqT | hGe7
          · simp only [st7, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hIn7
            rcases hIn7 with hOld | rfl
            · rw [hBlk6] at hOld; exact Or.inl hOld
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqT]; exact Nat.le_refl _))
          · exact Or.inr (Or.inr (Nat.le_trans hSt6Le hGe7))
        · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqE, hEBid]; omega))
        · exact Or.inr (Or.inr (Nat.le_trans hSt6Le (Nat.le_trans hT.2.2.1 hGe8)))
      · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqJ, hJBid]; omega))
      · exact Or.inr (Or.inr (Nat.le_trans hSt6Le (Nat.le_trans hT.2.2.1 (Nat.le_trans hEB.2.2.1 hGe9))))
  | .whileLoop cond body :: r, eb, ep, cb, st, hInv, hLt, hFresh => by
    unfold compileStmts; dsimp only
    let hdrBid := st.nextBid
    let st1 := st.freshBid.2
    have hFR1 := buildSt_freshRegs_spec numVars st1
    let st2 := (BuildSt.freshRegs numVars st1).2
    let bodyBid := st2.nextBid
    let st3 := st2.freshBid.2
    have hFR2 := buildSt_freshRegs_spec numVars st3
    let st4 := (BuildSt.freshRegs numVars st3).2
    let exitBid := st4.nextBid
    let st5 := st4.freshBid.2
    have hFR3 := buildSt_freshRegs_spec numVars st5
    let st6 := (BuildSt.freshRegs numVars st5).2
    have hBlk6 : st6.blocks = st.blocks := hFR3.2.1.trans (hFR2.2.1.trans hFR1.2.1)
    have hBBid : bodyBid = st.nextBid + 1 := by
      have h1 : st2.nextBid = st1.nextBid := hFR1.2.2.1; have h2 : st1.nextBid = st.nextBid + 1 := rfl; omega
    have hXBid : exitBid = st.nextBid + 2 := by
      have h1 : st4.nextBid = st3.nextBid := hFR2.2.2.1; have h2 : st3.nextBid = bodyBid + 1 := rfl; omega
    have hN6 : st6.nextBid = st.nextBid + 3 := by
      have h1 : st6.nextBid = st5.nextBid := hFR3.2.2.1; have h2 : st5.nextBid = exitBid + 1 := rfl; omega
    have hInv6 : BuildInv st6 := ⟨fun b hb => by rw [hBlk6] at hb; rw [hN6]; exact Nat.lt_trans (hInv.1 b hb) (by omega), by rw [hBlk6]; exact hInv.2⟩
    let blkE : Block :=
      { id := eb, params := ep.toArray, stmts := #[], term := .jmp hdrBid ep.toArray }
    have hE1 := emitBlock_meta st6 blkE
      hInv6 (by show eb < st6.nextBid; rw [hN6]; exact Nat.lt_trans hLt (by omega)) (fun b hb => by rw [hBlk6] at hb; exact hFresh b hb)
    let st7 := st6.emitBlock blkE
    have hHdrFresh : ∀ b ∈ st7.blocks, b.id ≠ hdrBid := by
      intro b hb; simp only [st7, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
      rcases hb with hOld | rfl
      · rw [hBlk6] at hOld; exact Nat.ne_of_lt (hInv.1 b hOld)
      · exact Nat.ne_of_lt hLt
    let blkH : Block :=
      { id := hdrBid, params := (BuildSt.freshRegs numVars st1).1.toArray, stmts := #[],
        term := .br ((BuildSt.freshRegs numVars st1).1.getD cond 0)
          bodyBid (BuildSt.freshRegs numVars st1).1.toArray
          exitBid (BuildSt.freshRegs numVars st1).1.toArray }
    have hE2 := emitBlock_meta st7 blkH
      hE1.1 (by show st.nextBid < st6.nextBid; rw [hN6]; omega) hHdrFresh
    let st8 := st7.emitBlock blkH
    have hBFresh : ∀ b ∈ st8.blocks, b.id ≠ bodyBid := by
      intro b hb; simp only [st8, st7, blkE, blkH, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
      rcases hb with (hOld | rfl) | rfl
      · rw [hBlk6] at hOld; exact Nat.ne_of_lt (Nat.lt_trans (hInv.1 b hOld) (by rw [hBBid]; omega))
      · exact Nat.ne_of_lt (Nat.lt_trans hLt (by rw [hBBid]; omega))
      · show st.nextBid ≠ bodyBid; rw [hBBid]; omega
    have hB := compileStmts_meta_full numVars body bodyBid (BuildSt.freshRegs numVars st3).1 hdrBid st8
      hE2.1 (by show bodyBid < st6.nextBid; rw [hBBid, hN6]; omega) hBFresh
    let st9 := compileStmts numVars body bodyBid (BuildSt.freshRegs numVars st3).1 hdrBid st8
    have hXFresh : ∀ b ∈ st9.blocks, b.id ≠ exitBid := by
      intro b hb
      rcases hB.2.2.2.2.1 b hb with hIn8 | hEqB | hGe
      · simp only [st8, st7, blkE, blkH, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hIn8
        rcases hIn8 with (hOld | rfl) | rfl
        · rw [hBlk6] at hOld; exact Nat.ne_of_lt (Nat.lt_trans (hInv.1 b hOld) (by rw [hXBid]; omega))
        · exact Nat.ne_of_lt (Nat.lt_trans hLt (by rw [hXBid]; omega))
        · show st.nextBid ≠ exitBid; rw [hXBid]; omega
      · rw [hEqB]; show bodyBid ≠ exitBid; rw [hBBid, hXBid]; omega
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by show exitBid < st6.nextBid; rw [hXBid, hN6]; omega) hGe)
    have hR := compileStmts_meta_full numVars r exitBid (BuildSt.freshRegs numVars st5).1 cb st9
      hB.1 (Nat.lt_of_lt_of_le (by show exitBid < st6.nextBid; rw [hXBid, hN6]; omega) hB.2.2.1) hXFresh
    refine ⟨hR.1,
            blocksExtend_trans (by rw [← hBlk6]; exact hE1.2.1) (blocksExtend_trans hE2.2.1 (blocksExtend_trans hB.2.1 hR.2.1)),
            ?_, ?_, ?_, ⟨_, hR.2.1 _ _ (hB.2.1 _ _ (hE2.2.1 _ _ hE1.2.2)), by simp [blkE]⟩⟩
    · exact Nat.le_trans (by show st.nextBid ≤ st6.nextBid; rw [hN6]; omega) (Nat.le_trans hB.2.2.1 hR.2.2.1)
    · exact Nat.le_trans hFR1.2.2.2.1 (Nat.le_trans hFR2.2.2.2.1 (Nat.le_trans hFR3.2.2.2.1 (Nat.le_trans hB.2.2.2.1 hR.2.2.2.1)))
    · intro b hb
      have hSt6Le : st.nextBid ≤ st6.nextBid := by rw [hN6]; omega
      rcases hR.2.2.2.2.1 b hb with hIn9 | hEqX | hGe9
      · rcases hB.2.2.2.2.1 b hIn9 with hIn8 | hEqB | hGe8
        · simp only [st8, st7, blkE, blkH, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hIn8
          rcases hIn8 with (hOld | rfl) | rfl
          · rw [hBlk6] at hOld; exact Or.inl hOld
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Nat.le_refl _))
        · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqB, hBBid]; omega))
        · exact Or.inr (Or.inr (Nat.le_trans hSt6Le hGe8))
      · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqX, hXBid]; omega))
      · exact Or.inr (Or.inr (Nat.le_trans hSt6Le (Nat.le_trans hB.2.2.1 hGe9)))
  | .syscall dst? sym args :: r, eb, ep, cb, st, hInv, hLt, hFresh => by
    unfold compileStmts; dsimp only
    let p1 := match dst? with | some _ => (some st.freshReg.1, st.freshReg.2) | none => (none, st)
    let st1 : BuildSt := p1.2
    have hBlk1 : st1.blocks = st.blocks := by cases dst? <;> rfl
    have hBid1 : st1.nextBid = st.nextBid := by cases dst? <;> rfl
    have hVReg1 : st.nextVReg ≤ st1.nextVReg := by cases dst? <;> simp [st1, p1, BuildSt.freshReg]
    let midBid := st1.nextBid
    let st2 := st1.freshBid.2
    have hFR := buildSt_freshRegs_spec numVars st2
    let st3 := (BuildSt.freshRegs numVars st2).2
    have hBlk3 : st3.blocks = st.blocks := hFR.2.1.trans hBlk1
    have hBid3 : st3.nextBid = st.nextBid + 1 := by
      have h1 : st3.nextBid = st2.nextBid := hFR.2.2.1
      have h2 : st2.nextBid = st1.nextBid + 1 := rfl
      omega
    have hInv3 : BuildInv st3 :=
      ⟨fun b hb => by rw [hBlk3] at hb; rw [hBid3]; exact Nat.lt_succ_of_lt (hInv.1 b hb), by rw [hBlk3]; exact hInv.2⟩
    let blkE : Block :=
      { id := eb, params := ep.toArray,
        stmts := #[.syscall p1.1 sym (args.map (fun i => ep.getD i 0)).toArray],
        term := .jmp midBid (match dst?, p1.1 with | some d, some r => listSet ep d r | _, _ => ep).toArray }
    have hE := emitBlock_meta st3 blkE
      hInv3 (by show eb < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_of_lt hLt) (fun b hb => by rw [hBlk3] at hb; exact hFresh b hb)
    have hMidFresh : ∀ b ∈ (st3.emitBlock blkE).blocks, b.id ≠ midBid := by
      intro b hb; simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hb
      rcases hb with hOld | rfl
      · rw [hBlk3] at hOld; show b.id ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt (hInv.1 b hOld)
      · show eb ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt hLt
    have hR := compileStmts_meta_full numVars r midBid (BuildSt.freshRegs numVars st2).1 cb (st3.emitBlock blkE) hE.1
      (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega) hMidFresh
    refine ⟨hR.1, blocksExtend_trans (by rw [← hBlk3]; exact hE.2.1) hR.2.1, ?_, ?_, ?_,
            ⟨_, hR.2.1 _ _ hE.2.2, by simp [blkE]⟩⟩
    · exact Nat.le_trans (by show st.nextBid ≤ st3.nextBid; rw [hBid3]; exact Nat.le_succ _) hR.2.2.1
    · exact Nat.le_trans (Nat.le_trans hVReg1 hFR.2.2.2.1) hR.2.2.2.1
    · intro b hb
      rcases hR.2.2.2.2.1 b hb with hIn4 | hEqMid | hGe
      · simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hIn4
        rcases hIn4 with hOld | rfl
        · rw [hBlk3] at hOld; exact Or.inl hOld
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqMid]; show st.nextBid ≤ st1.nextBid; rw [hBid1]; exact Nat.le_refl _))
      · exact Or.inr (Or.inr (Nat.le_trans (by show st.nextBid ≤ st3.nextBid; rw [hBid3]; exact Nat.le_succ _) hGe))
  | .call dst? fnLabel args :: r, eb, ep, cb, st, hInv, hLt, hFresh => by
    unfold compileStmts; dsimp only
    let p1 := match dst? with | some _ => (some st.freshReg.1, st.freshReg.2) | none => (none, st)
    let st1 : BuildSt := p1.2
    have hBlk1 : st1.blocks = st.blocks := by cases dst? <;> rfl
    have hBid1 : st1.nextBid = st.nextBid := by cases dst? <;> rfl
    have hVReg1 : st.nextVReg ≤ st1.nextVReg := by cases dst? <;> simp [st1, p1, BuildSt.freshReg]
    let midBid := st1.nextBid
    let st2 := st1.freshBid.2
    have hFR := buildSt_freshRegs_spec numVars st2
    let st3 := (BuildSt.freshRegs numVars st2).2
    have hBlk3 : st3.blocks = st.blocks := hFR.2.1.trans hBlk1
    have hBid3 : st3.nextBid = st.nextBid + 1 := by
      have h1 : st3.nextBid = st2.nextBid := hFR.2.2.1
      have h2 : st2.nextBid = st1.nextBid + 1 := rfl
      omega
    have hInv3 : BuildInv st3 :=
      ⟨fun b hb => by rw [hBlk3] at hb; rw [hBid3]; exact Nat.lt_succ_of_lt (hInv.1 b hb), by rw [hBlk3]; exact hInv.2⟩
    let blkE : Block :=
      { id := eb, params := ep.toArray,
        stmts := #[.call p1.1 fnLabel (args.map (fun i => ep.getD i 0)).toArray],
        term := .jmp midBid (match dst?, p1.1 with | some d, some r => listSet ep d r | _, _ => ep).toArray }
    have hE := emitBlock_meta st3 blkE
      hInv3 (by show eb < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_of_lt hLt) (fun b hb => by rw [hBlk3] at hb; exact hFresh b hb)
    have hMidFresh : ∀ b ∈ (st3.emitBlock blkE).blocks, b.id ≠ midBid := by
      intro b hb; simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hb
      rcases hb with hOld | rfl
      · rw [hBlk3] at hOld; show b.id ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt (hInv.1 b hOld)
      · show eb ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt hLt
    have hR := compileStmts_meta_full numVars r midBid (BuildSt.freshRegs numVars st2).1 cb (st3.emitBlock blkE) hE.1
      (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega) hMidFresh
    refine ⟨hR.1, blocksExtend_trans (by rw [← hBlk3]; exact hE.2.1) hR.2.1, ?_, ?_, ?_,
            ⟨_, hR.2.1 _ _ hE.2.2, by simp [blkE]⟩⟩
    · exact Nat.le_trans (by show st.nextBid ≤ st3.nextBid; rw [hBid3]; exact Nat.le_succ _) hR.2.2.1
    · exact Nat.le_trans (Nat.le_trans hVReg1 hFR.2.2.2.1) hR.2.2.2.1
    · intro b hb
      rcases hR.2.2.2.2.1 b hb with hIn4 | hEqMid | hGe
      · simp only [BuildSt.emitBlock, blkE, List.mem_append, List.mem_singleton] at hIn4
        rcases hIn4 with hOld | rfl
        · rw [hBlk3] at hOld; exact Or.inl hOld
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by show st.nextBid ≤ b.id; rw [hEqMid]; show st.nextBid ≤ st1.nextBid; rw [hBid1]; exact Nat.le_refl _))
      · exact Or.inr (Or.inr (Nat.le_trans (by show st.nextBid ≤ st3.nextBid; rw [hBid3]; exact Nat.le_succ _) hGe))

private theorem compileStmts_meta (numVars : Nat) (stmts : List SolanaStmt)
    (entryBid : BlockId) (entryParams : List VReg) (contBid : BlockId) (st : BuildSt)
    (hInv : BuildInv st) (hLt : entryBid < st.nextBid) (hFresh : ∀ b ∈ st.blocks, b.id ≠ entryBid) :
    let st' := compileStmts numVars stmts entryBid entryParams contBid st
    BuildInv st' ∧
    BlocksExtend st.blocks st'.blocks ∧
    st.nextBid ≤ st'.nextBid ∧
    st.nextVReg ≤ st'.nextVReg ∧
    (∀ b ∈ st'.blocks, b ∈ st.blocks ∨ b.id = entryBid ∨ st.nextBid ≤ b.id) :=
  let h := compileStmts_meta_full numVars stmts entryBid entryParams contBid st hInv hLt hFresh
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem compileStmts_entry_block (numVars : Nat) (stmts : List SolanaStmt)
    (eb : BlockId) (ep : List VReg) (cb : BlockId) (s0 : BuildSt)
    (hI : BuildInv s0) (hL : eb < s0.nextBid) (hF : ∀ b ∈ s0.blocks, b.id ≠ eb) :
    ∃ blk, findBlock? (compileStmts numVars stmts eb ep cb s0).blocks eb = some blk ∧
      blk.params.toList = ep :=
  (compileStmts_meta_full numVars stmts eb ep cb s0 hI hL hF).2.2.2.2.2

/-! ## 6. Frontend Semantic Soundness (`SolanaM` → `SbfIR` `evalIRProg`) -/

private theorem findHelper_map_compileSolanaFunc (helpers : List SolanaFunc) (lbl : String) :
    findHelper? (helpers.map (fun h => compileSolanaFunc h false)) lbl =
      (findSolanaHelper? helpers lbl).map (fun h => compileSolanaFunc h false) := by
  induction helpers with
  | nil => rfl
  | cons h rest ih =>
    unfold findHelper? findSolanaHelper? at ih ⊢
    simp only [List.map_cons, List.find?_cons]
    have hLbl : (compileSolanaFunc h false).labelPrefix = h.labelPrefix := rfl
    rw [hLbl]
    cases (h.labelPrefix == lbl)
    · exact ih
    · rfl

private theorem listSet_length (l : List VReg) (idx : Nat) (v : VReg) :
    (listSet l idx v).length = l.length := by
  simp [listSet]

private theorem listSet_getD (l : List VReg) (idx : Nat) (v : VReg) (i : Nat)
    (hi : i < l.length) :
    (listSet l idx v).getD i 0 = if i == idx then v else l.getD i 0 := by
  have hiS : i < (l.set idx v).length := by simp [hi]
  simp only [listSet, List.getD, hiS, hi, List.getElem?_eq_getElem, Option.getD_some, List.getElem_set]
  by_cases hEq : i = idx
  · subst hEq; simp
  · simp [hEq, Ne.symm hEq]

private theorem packArgs5_eq_evalCallArgs (env : Nat → UInt64) (numVars : Nat)
    (ep : List VReg) (irst : IRState) (args : List Nat)
    (hEnv : ∀ i < numVars, irst.vregs (ep.getD i 0) = env i)
    (hArgsWf : args.all (· < numVars) = true) :
    packArgs5 (args.map env) = evalCallArgs irst (args.map (fun i => ep.getD i 0)).toArray := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hArgsWf
  have hAt : ∀ k : Nat, (args.map env).getD k 0 =
      if h : k < (args.map (fun i => ep.getD i 0)).toArray.size then
        irst.vregs ((args.map (fun i => ep.getD i 0)).toArray[k])
      else 0 := by
    intro k
    by_cases hk : k < args.length
    · have hkA : k < (args.map (fun i => ep.getD i 0)).toArray.size := by simp [hk]
      rw [dite_eq_left hkA]
      have hL : (args.map env).getD k 0 = env args[k] := by
        simp [List.getD, List.getElem?_eq_getElem hk]
      have hR : (args.map (fun i => ep.getD i 0)).toArray[k]'hkA = ep.getD args[k] 0 := by simp
      rw [hL, hR]
      exact (hEnv args[k] (hArgsWf args[k] (List.getElem_mem hk))).symm
    · have hkA : ¬ k < (args.map (fun i => ep.getD i 0)).toArray.size := by simp; omega
      rw [dite_eq_right hkA]
      have hNone : (args.map env)[k]? = none := List.getElem?_eq_none (by simp; omega)
      simp [List.getD, hNone]
  unfold packArgs5 evalCallArgs
  rw [hAt 0, hAt 1, hAt 2, hAt 3, hAt 4]

private theorem map_args_vregs_eq (env : Nat → UInt64) (numVars : Nat)
    (ep : List VReg) (irst : IRState) (args : List Nat)
    (hEnv : ∀ i < numVars, irst.vregs (ep.getD i 0) = env i)
    (hArgsWf : args.all (· < numVars) = true) :
    (args.map (fun i => ep.getD i 0)).map irst.vregs = args.map env := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hArgsWf
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  exact hEnv a (hArgsWf a ha)

private theorem bindBlockParams_env_match (numVars : Nat) (params args : List VReg)
    (irst : IRState) (env : Nat → UInt64)
    (hLenP : params.length = numVars) (hLenA : args.length = numVars)
    (hNoDup : listNoDup params = true)
    (hArgsEnv : ∀ i < numVars, irst.vregs (args.getD i 0) = env i) :
    ∀ i < numVars, (bindBlockParams params.toArray args.toArray irst).vregs (params.getD i 0) = env i := by
  intro i hi
  have hiP : i < params.length := by omega
  have hiA : i < args.length := by omega
  have hGP : params.getD i 0 = params[i] := by simp [List.getD, hiP]
  have hGA : args.getD i 0 = args[i] := by simp [List.getD, hiA]
  rw [hGP]
  have hBind := bindBlockParams_lookup irst params.toArray args.toArray (by simp [hLenP, hLenA]) (by simpa using hNoDup)
  have hEq : (bindBlockParams params.toArray args.toArray irst).vregs params[i] = irst.vregs args[i] := by
    simpa using hBind.1 i (by simpa using hiP)
  rw [hEq, ← hGA]
  exact hArgsEnv i hi

/-- Given a soundness witness for `fn.body` starting at `bodyBid` with continuation `retBid`,
    wraps it with block `0` (zero-initializing locals `numParams..numVars-1`) and `retBid`
    (returning `retVar`) to get full `evalIRProgBlocks` execution of `compileSolanaFunc fn`! -/
private theorem compileSolanaFunc_from_body (sp : SolanaProg) (fn : SolanaFunc) (isEntry : Bool)
    (evalFuel : Nat) (argVals : List UInt64) (s0 : SvmState) (stackPtr rodataBase : UInt64)
    {rodataBytes : ByteArray}
    (hWf : fn.wf = true) (hArgLen : argVals.length = fn.numParams)
    (hBody :
      let st0 : BuildSt := { blocks := [], nextBid := 1, nextVReg := 0 }
      let (fnParams, st1) := BuildSt.freshRegs fn.numParams st0
      let (_, _, st2) := emitZeroLocals (fn.numVars - fn.numParams) st1
      let (bodyBid, st3) := st2.freshBid
      let (bodyParams, st4) := BuildSt.freshRegs fn.numVars st3
      let (retBid, st5) := st4.freshBid
      let (retParams, st6) := BuildSt.freshRegs fn.numVars st5
      let st7 := st6.emitBlock { id := 0, params := #[], stmts := (emitZeroLocals (fn.numVars - fn.numParams) st1).2.1.toArray,
                                 term := .jmp bodyBid (fnParams ++ (emitZeroLocals (fn.numVars - fn.numParams) st1).1).toArray }
      let st8 := st7.emitBlock { id := retBid, params := retParams.toArray, stmts := #[],
                                 term := .ret (retParams.getD fn.retVar 0) }
      ∀ (irstB : IRState),
        BuildInv st8 →
        bodyBid < st8.nextBid →
        (∀ b ∈ st8.blocks, b.id ≠ bodyBid) →
        bodyParams.length = fn.numVars →
        listNoDup bodyParams = true →
        (∀ r ∈ bodyParams, r < st8.nextVReg) →
        BlocksExtend (compileStmts fn.numVars fn.body bodyBid bodyParams retBid st8).blocks (compileSolanaFunc fn isEntry).blocks.toList →
        (∀ blk, findBlock? (compileSolanaFunc fn isEntry).blocks.toList retBid = some blk → blk.params.toList = retParams) →
        retParams.length = fn.numVars →
        listNoDup retParams = true →
        (∀ i < fn.numVars, irstB.vregs (bodyParams.getD i 0) = initLocalEnv fn.numParams argVals i) →
        irstB.mem = s0.mem →
        (match evalSolanaStmts sp.helpers evalFuel (initLocalEnv fn.numParams argVals) fn.body s0 with
         | .ok none _ => True
         | .err code s' =>
           ∃ irFuel,
             evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem (compileSolanaFunc fn isEntry) irFuel bodyBid irstB s0.toMeta =
               .halted code s'.mem s'.toMeta
         | .ok (some env') s' =>
           ∀ (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
             (∃ contBlk, findBlock? (compileSolanaFunc fn isEntry).blocks.toList retBid = some contBlk) →
             (∀ irstC,
               (∀ i < fn.numVars, irstC.vregs (retParams.getD i 0) = env' i) →
               irstC.mem = s'.mem →
               irstC.stackPtr = irstB.stackPtr →
               irstC.rodataBase = irstB.rodataBase →
               ∃ contFuel,
                 evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem (compileSolanaFunc fn isEntry) contFuel retBid irstC s'.toMeta =
                   .halted rv mF eF) →
             ∃ irFuel,
               evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem (compileSolanaFunc fn isEntry) irFuel bodyBid irstB s0.toMeta =
                 .halted rv mF eF)) :
    ∀ rv s1,
      evalSolanaFunc sp.helpers evalFuel fn argVals s0 = some (rv, s1) →
      ∃ irFuel,
        evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem (compileSolanaFunc fn isEntry)
          irFuel 0 (initFuncIRState (compileSolanaFunc fn isEntry) argVals s0.mem stackPtr rodataBase
            rodataBytes) s0.toMeta =
          .halted rv s1.mem s1.toMeta := by
  intro rv s1 hFn
  simp only [SolanaFunc.wf, Bool.and_eq_true, decide_eq_true_eq] at hWf
  rcases hWf with ⟨⟨⟨hPLeV, _⟩, hRetLt⟩, _⟩
  let st0 : BuildSt := { blocks := [], nextBid := 1, nextVReg := 0 }
  let fnParams := (BuildSt.freshRegs fn.numParams st0).1
  let st1 := (BuildSt.freshRegs fn.numParams st0).2
  let zeroRegs := (emitZeroLocals (fn.numVars - fn.numParams) st1).1
  let zeroStmts := (emitZeroLocals (fn.numVars - fn.numParams) st1).2.1
  let st2 := (emitZeroLocals (fn.numVars - fn.numParams) st1).2.2
  let initMap := fnParams ++ zeroRegs
  let bodyBid := st2.nextBid
  let st3 := st2.freshBid.2
  let bodyParams := (BuildSt.freshRegs fn.numVars st3).1
  let st4 := (BuildSt.freshRegs fn.numVars st3).2
  let retBid := st4.nextBid
  let st5 := st4.freshBid.2
  let retParams := (BuildSt.freshRegs fn.numVars st5).1
  let st6 := (BuildSt.freshRegs fn.numVars st5).2
  have hFR0 := buildSt_freshRegs_spec fn.numParams st0
  have hEZ := emitZeroLocals_spec (fn.numVars - fn.numParams) st1
  have hFRB := buildSt_freshRegs_spec fn.numVars st3
  have hFRR := buildSt_freshRegs_spec fn.numVars st5
  have hBlk6 : st6.blocks = [] := hFRR.2.1.trans (hFRB.2.1.trans (hEZ.2.1.trans hFR0.2.1))
  have hBBid : bodyBid = 1 := hEZ.2.2.1.trans hFR0.2.2.1
  have hRBid : retBid = 2 := by
    have h1 : st4.nextBid = st3.nextBid := hFRB.2.2.1; have h2 : st3.nextBid = bodyBid + 1 := rfl; omega
  have hN6 : st6.nextBid = 3 := by
    have h1 : st6.nextBid = st5.nextBid := hFRR.2.2.1; have h2 : st5.nextBid = retBid + 1 := rfl; omega
  have hInv6 : BuildInv st6 := ⟨(fun b hb => by rw [hBlk6] at hb; cases hb), by rw [hBlk6]; rfl⟩
  let blk0 : Block := { id := 0, params := #[], stmts := zeroStmts.toArray, term := .jmp bodyBid initMap.toArray }
  have hE0 := emitBlock_meta st6 blk0
    hInv6 (by show (0 : Nat) < st6.nextBid; omega) (fun b hb => by rw [hBlk6] at hb; cases hb)
  let st7 := st6.emitBlock blk0
  have hRetFresh : ∀ b ∈ st7.blocks, b.id ≠ retBid := by
    intro b hb; simp only [st7, blk0, BuildSt.emitBlock, hBlk6, List.nil_append, List.mem_singleton] at hb
    rw [hb]; show (0 : Nat) ≠ retBid; omega
  let blkR : Block := { id := retBid, params := retParams.toArray, stmts := #[], term := .ret (retParams.getD fn.retVar 0) }
  have hER := emitBlock_meta st7 blkR
    hE0.1 (by show retBid < st6.nextBid; omega) hRetFresh
  let st8 := st7.emitBlock blkR
  have hBodyFresh : ∀ b ∈ st8.blocks, b.id ≠ bodyBid := by
    intro b hb
    simp only [st8, st7, BuildSt.emitBlock, hBlk6, List.nil_append, List.mem_append, List.mem_singleton] at hb
    rcases hb with hEq | hEq
    · rw [hEq]; show (0 : Nat) ≠ bodyBid; omega
    · rw [hEq]; show retBid ≠ bodyBid; omega
  have hBodyMeta := compileStmts_meta fn.numVars fn.body bodyBid bodyParams retBid st8
    hER.1 (by show bodyBid < st6.nextBid; omega) hBodyFresh
  have hExtSelf : BlocksExtend (compileStmts fn.numVars fn.body bodyBid bodyParams retBid st8).blocks
      (compileSolanaFunc fn isEntry).blocks.toList := by
    intro bid blk hF
    have hEqB : (compileSolanaFunc fn isEntry).blocks.toList = (compileStmts fn.numVars fn.body bodyBid bodyParams retBid st8).blocks := by
      simp only [compileSolanaFunc, List.toList_toArray]; rfl
    rw [hEqB]; exact hF
  have hBlk0InF : findBlock? (compileSolanaFunc fn isEntry).blocks.toList 0 =
      some blk0 :=
    hExtSelf _ _ (hBodyMeta.2.1 _ _ (hER.2.1 _ _ hE0.2.2))
  have hRetInF : findBlock? (compileSolanaFunc fn isEntry).blocks.toList retBid =
      some blkR :=
    hExtSelf _ _ (hBodyMeta.2.1 _ _ hER.2.2)
  rcases compileStmts_entry_block fn.numVars fn.body bodyBid bodyParams retBid st8 hER.1
      (by show bodyBid < st6.nextBid; omega) hBodyFresh with ⟨bodyBlk, hBodyBlkRaw, hBodyBlkP⟩
  have hBodyInF := hExtSelf _ _ hBodyBlkRaw
  -- Evaluate block 0: `zeroStmts` on `initFuncIRState`
  let irst0 := initFuncIRState (compileSolanaFunc fn isEntry) argVals s0.mem stackPtr rodataBase
    rodataBytes
  rcases hEZ.2.2.2.2.2 (compileSolanaProg sp) solanaSyscallSem 0 irst0 s0.toMeta with
    ⟨irst1, hEvZero, hZeroVals, hZeroPres, hZMem, hZSp, hZRo⟩
  have hInitMapLen : initMap.length = fn.numVars := by
    have hL1 : fnParams.length = fn.numParams := hFR0.1
    have hL2 : zeroRegs.length = fn.numVars - fn.numParams := hEZ.1
    simp only [initMap, List.length_append, hL1, hL2]; omega
  have hIrst0Mem : irst0.mem = s0.mem := by
    simp [irst0, initFuncIRState]
  have hInitMapEnv : ∀ i < fn.numVars, irst1.vregs (initMap.getD i 0) = initLocalEnv fn.numParams argVals i := by
    intro i hi
    unfold initLocalEnv
    by_cases hiP : i < fn.numParams
    · simp only [hiP, ↓reduceIte]
      have hiFP : i < fnParams.length := by rw [hFR0.1]; exact hiP
      have hGet : initMap.getD i 0 = fnParams[i]'hiFP := by
        simp [initMap, List.getD, List.getElem?_append_left hiFP, List.getElem?_eq_getElem hiFP]
      rw [hGet]
      have hLt1 : fnParams[i]'hiFP < st1.nextVReg :=
        (hFR0.2.2.2.2.1 _ (List.getElem_mem _)).2
      rw [hZeroPres _ hLt1]
      have hFP : (compileSolanaFunc fn isEntry).params.toList = fnParams := by
        simp [compileSolanaFunc, st0, fnParams]
      have hLookup := bindParallelVals_vregs_mem_nodup
        { vregs := fun _ => 0, mem := s0.mem, stackPtr, rodataBase, rodataBytes }
        fnParams argVals (by rw [hFR0.1, hArgLen]) hFR0.2.2.2.2.2 i hiFP
      have hArgGet : argVals.getD i 0 = argVals[i]'(by omega) := by simp [List.getD, show i < argVals.length by omega]
      rw [hArgGet]
      simpa [irst0, initFuncIRState, hFP] using hLookup
    · simp only [hiP, ↓reduceIte]
      have hL1 : fnParams.length = fn.numParams := hFR0.1
      have hL2 : zeroRegs.length = fn.numVars - fn.numParams := hEZ.1
      have hj : i - fn.numParams < zeroRegs.length := by omega
      have hGet : initMap.getD i 0 = zeroRegs[i - fn.numParams]'hj := by
        have hGe : fnParams.length ≤ i := by omega
        simp [initMap, List.getD, List.getElem?_append_right hGe, hL1, List.getElem?_eq_getElem hj]
      rw [hGet]
      exact hZeroVals _ (List.getElem_mem hj)
  let irstBody := bindBlockParams bodyBlk.params initMap.toArray irst1
  have hBindB := bindBlockParams_lookup irst1 bodyBlk.params initMap.toArray
    (by rw [← Array.length_toList, hBodyBlkP, hFRB.1]; simp [hInitMapLen])
    (by rw [hBodyBlkP]; exact hFRB.2.2.2.2.2)
  have hBodyEnv : ∀ i < fn.numVars, irstBody.vregs (bodyParams.getD i 0) = initLocalEnv fn.numParams argVals i := fun i hi => by
    simpa [irstBody, ← hBodyBlkP] using
      bindBlockParams_env_match fn.numVars bodyParams initMap irst1 (initLocalEnv fn.numParams argVals)
        hFRB.1 hInitMapLen hFRB.2.2.2.2.2 hInitMapEnv i hi
  have hBodyBound : ∀ r ∈ bodyParams, r < st8.nextVReg := fun r hr => by
    have h1 : r < st4.nextVReg := (hFRB.2.2.2.2.1 r hr).2
    have h2 : st4.nextVReg ≤ st6.nextVReg := hFRR.2.2.2.1
    exact Nat.lt_of_lt_of_le h1 h2
  have hRetPAll : ∀ blk, findBlock? (compileSolanaFunc fn isEntry).blocks.toList retBid = some blk → blk.params.toList = retParams := by
    intro blk hB; rw [hRetInF] at hB; injection hB with hEq; rw [← hEq]
  have hBRes := hBody irstBody hER.1 (by show bodyBid < st6.nextBid; omega) hBodyFresh
    hFRB.1 hFRB.2.2.2.2.2 hBodyBound hExtSelf hRetPAll hFRR.1 hFRR.2.2.2.2.2 hBodyEnv
    (by rw [hBindB.2.2.1, hZMem, hIrst0Mem])
  have hWrap0 : ∀ irFuel,
      evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem (compileSolanaFunc fn isEntry) irFuel bodyBid irstBody s0.toMeta =
        .halted rv s1.mem s1.toMeta →
      evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem (compileSolanaFunc fn isEntry) (irFuel + 1) 0 irst0 s0.toMeta =
        .halted rv s1.mem s1.toMeta := by
    intro irFuel hRunB
    unfold evalIRProgBlocks; rw [hBlk0InF]; dsimp only [blk0]
    have hZeroMono := (evalIRProgBlocks_fuel_mono (compileSolanaProg sp) solanaSyscallSem 0 irFuel (Nat.zero_le _)).2
      zeroStmts irst0 s0.toMeta irst1 s0.toMeta hEvZero
    simp only [hZeroMono, evalIRTerm, hBodyInF]
    have hSz : (initMap.toArray.size == bodyBlk.params.size) = true := by
      simp [hInitMapLen, ← Array.length_toList, hBodyBlkP, bodyParams, hFRB.1]
    simp only [hSz, ↓reduceIte]; exact hRunB
  unfold evalSolanaFunc at hFn
  cases hEv : evalSolanaStmts sp.helpers evalFuel (initLocalEnv fn.numParams argVals) fn.body s0 with
  | ok opt s' =>
    cases opt with
    | none => rw [hEv] at hFn; cases hFn
    | some env' =>
      rw [hEv] at hFn hBRes
      simp only [Option.some.injEq, Prod.mk.injEq] at hFn
      rcases hFn with ⟨rfl, rfl⟩
      rcases hBRes (env' fn.retVar) s'.mem s'.toMeta ⟨_, hRetInF⟩ (fun irstC hCE hCM _ _ => by
        refine ⟨1, ?_⟩
        unfold evalIRProgBlocks; erw [hRetInF]
        simp only [blkR, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, hCM]
        erw [hCE fn.retVar hRetLt]) with ⟨irF, hRunB⟩
      exact ⟨irF + 1, hWrap0 irF hRunB⟩
  | err code s' =>
    rw [hEv] at hFn hBRes
    simp only [Option.some.injEq, Prod.mk.injEq] at hFn
    rcases hFn with ⟨rfl, rfl⟩
    rcases hBRes with ⟨irF, hRunB⟩
    exact ⟨irF + 1, hWrap0 irF hRunB⟩

/-- **Core CPS Compiler Soundness Theorem (`compileStmts_sound`)**:
    Proves by strong induction on `evalFuel` that EVERY terminating `SolanaM` execution
    of `evalSolanaStmts` — covering `assign`, `load`, `store`, `require`, `fail`, `ifElse`,
    `whileLoop`, `syscall` (with `SvmMeta` updates!), and internal helper `call`s — refines
    `evalIRProgBlocks` on the compiled `SbfIR` blocks! -/
theorem compileStmts_sound (sp : SolanaProg) (hHelpersWf : sp.helpers.all SolanaFunc.wf = true) :
    ∀ (evalFuel : Nat) (numVars : Nat) (f : Func) (stmts : List SolanaStmt)
      (entryBid : BlockId) (entryParams : List VReg) (contBid : BlockId) (contParams : List VReg)
      (st : BuildSt) (env : Nat → UInt64) (s : SvmState) (irst : IRState),
      stmts.all (SolanaStmt.wf numVars) = true →
      BuildInv st →
      entryBid < st.nextBid →
      (∀ b ∈ st.blocks, b.id ≠ entryBid) →
      entryParams.length = numVars →
      listNoDup entryParams = true →
      (∀ r ∈ entryParams, r < st.nextVReg) →
      BlocksExtend (compileStmts numVars stmts entryBid entryParams contBid st).blocks f.blocks.toList →
      (∀ blk, findBlock? f.blocks.toList contBid = some blk → blk.params.toList = contParams) →
      contParams.length = numVars →
      listNoDup contParams = true →
      (∀ i < numVars, irst.vregs (entryParams.getD i 0) = env i) →
      irst.mem = s.mem →
      (match evalSolanaStmts sp.helpers evalFuel env stmts s with
       | .ok none _ => True
       | .err code s' =>
         ∃ irFuel,
           evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel entryBid irst s.toMeta =
             .halted code s'.mem s'.toMeta
       | .ok (some env') s' =>
         ∀ (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
           (∃ contBlk, findBlock? f.blocks.toList contBid = some contBlk) →
           (∀ irstC,
             (∀ i < numVars, irstC.vregs (contParams.getD i 0) = env' i) →
             irstC.mem = s'.mem →
             irstC.stackPtr = irst.stackPtr →
             irstC.rodataBase = irst.rodataBase →
             ∃ contFuel,
               evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f contFuel contBid irstC s'.toMeta =
                 .halted rv mF eF) →
           ∃ irFuel,
             evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel entryBid irst s.toMeta =
               .halted rv mF eF) := by
  intro evalFuel
  induction evalFuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      intros; simp [evalSolanaStmts, Pure.pure, SolanaM.pure]
    | succ k =>
      intro numVars f stmts entryBid entryParams contBid contParams st env s irst
        hStmtsWf hInv hEntryLt hEntryFresh hEpLen hEpNoDup hEpBound hExt hContP hCpLen hCpNoDup hEnv hMem
      cases stmts with
      | nil =>
        simp only [evalSolanaStmts, Pure.pure, SolanaM.pure]
        unfold compileStmts at hExt
        intro rv mF eF ⟨contBlk, hContBlk⟩ hContRun
        have hContParams : contBlk.params.toList = contParams := hContP contBlk hContBlk
        have hE := emitBlock_meta st
          { id := entryBid, params := entryParams.toArray, stmts := #[],
            term := .jmp contBid entryParams.toArray } hInv hEntryLt hEntryFresh
        have hEntryInF : findBlock? f.blocks.toList entryBid =
            some { id := entryBid, params := entryParams.toArray, stmts := #[],
                   term := .jmp contBid entryParams.toArray } := hExt _ _ hE.2.2
        have hBind := bindBlockParams_lookup irst contBlk.params entryParams.toArray
          (by rw [← Array.length_toList, hContParams, hCpLen]; simp [hEpLen])
          (by rw [hContParams]; exact hCpNoDup)
        rcases hContRun (bindBlockParams contBlk.params entryParams.toArray irst)
            (fun i hi => by
              have hEq := bindBlockParams_env_match numVars contParams entryParams irst env hCpLen hEpLen hCpNoDup hEnv i hi
              simpa [← hContParams] using hEq)
            (by rw [hBind.2.2.1, hMem]) hBind.2.2.2.1 hBind.2.2.2.2 with ⟨contFuel, hContEval⟩
        refine ⟨contFuel + 1, ?_⟩
        unfold evalIRProgBlocks
        rw [hEntryInF]; simp only [evalIRProgBlocks.evalIRProgStmts, evalIRTerm, hContBlk]
        have hSz : (entryParams.toArray.size == contBlk.params.size) = true := by
          simp [hEpLen, ← Array.length_toList, hContParams, hCpLen]
        simp only [hSz, ↓reduceIte]
        exact hContEval
      | cons stmt rest =>
        simp only [List.all_cons, Bool.and_eq_true] at hStmtsWf
        rcases hStmtsWf with ⟨hStmtWf, hRestWf⟩
        cases stmt with
        | assign dst e =>
          simp only [SolanaStmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hStmtWf
          simp only [evalSolanaStmts]
          cases hEv : e.eval env with
          | none => simp [Pure.pure, SolanaM.pure]
          | some v =>
            dsimp only
            unfold compileStmts at hExt; dsimp only at hExt
            let rVal := (compileExpr entryParams e st).1
            let eStmts := (compileExpr entryParams e st).2.1
            let st1 := (compileExpr entryParams e st).2.2
            let midBid := st1.nextBid
            let st2 := st1.freshBid.2
            let midParams := (BuildSt.freshRegs numVars st2).1
            let st3 := (BuildSt.freshRegs numVars st2).2
            let nextArgs := listSet entryParams dst rVal
            have hEM := compileExpr_meta entryParams e st
            have hFR := buildSt_freshRegs_spec numVars st2
            have hBlk3 : st3.blocks = st.blocks := hFR.2.1.trans hEM.1
            have hBid1 : st1.nextBid = st.nextBid := hEM.2.1
            have hBid3 : st3.nextBid = st.nextBid + 1 := by
              have h1 : st3.nextBid = st2.nextBid := hFR.2.2.1
              have h2 : st2.nextBid = st1.nextBid + 1 := rfl
              omega
            have hInv3 : BuildInv st3 :=
              ⟨fun b hb => by rw [hBlk3] at hb; rw [hBid3]; exact Nat.lt_succ_of_lt (hInv.1 b hb),
               by rw [hBlk3]; exact hInv.2⟩
            let blkE : Block :=
              { id := entryBid, params := entryParams.toArray, stmts := eStmts.toArray,
                term := .jmp midBid nextArgs.toArray }
            have hE := emitBlock_meta st3 blkE
              hInv3 (by show entryBid < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_of_lt hEntryLt)
              (fun b hb => by rw [hBlk3] at hb; exact hEntryFresh b hb)
            let st4 := st3.emitBlock blkE
            have hMidFresh : ∀ b ∈ st4.blocks, b.id ≠ midBid := by
              intro b hb; simp only [st4, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
              rcases hb with hOld | rfl
              · rw [hBlk3] at hOld; show b.id ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt (hInv.1 b hOld)
              · show entryBid ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt hEntryLt
            have hRestMeta := compileStmts_meta numVars rest midBid midParams contBid st4
              hE.1 (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega) hMidFresh
            have hEntryInF : findBlock? f.blocks.toList entryBid = some blkE :=
              hExt _ _ (hRestMeta.2.1 _ _ hE.2.2)
            rcases compileStmts_entry_block numVars rest midBid midParams contBid st4 hE.1
                (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega) hMidFresh with
              ⟨midBlk, hMidBlkRaw, hMidBlkP⟩
            have hMidBlkInF : findBlock? f.blocks.toList midBid = some midBlk := hExt _ _ hMidBlkRaw
            rcases compileExpr_eval entryParams e st (compileSolanaProg sp) solanaSyscallSem 0 env v irst s.toMeta
                hEpBound (by rw [hEpLen]; exact hStmtWf.2) (by rw [hEpLen]; exact hEnv) hEv with
              ⟨irst1, hEvExpr, hVal1, hPres1, hM1, hSp1, hRo1⟩
            have hNextArgsEnv : ∀ i < numVars, irst1.vregs (nextArgs.getD i 0) = updateEnv env dst v i := by
              intro i hi
              rw [listSet_getD entryParams dst rVal i (by omega)]
              unfold updateEnv
              by_cases hEq : (i == dst) = true
              · simp only [hEq, ↓reduceIte]; exact hVal1
              · have hF : (i == dst) = false := Bool.eq_false_iff.mpr hEq
                simp only [hF, Bool.false_eq_true, ↓reduceIte]
                have hMem : entryParams.getD i 0 ∈ entryParams := by
                  have hG : entryParams.getD i 0 = entryParams[i]'(by omega) := by simp [List.getD, show i < entryParams.length by omega]
                  rw [hG]; exact List.getElem_mem _
                exact (hPres1 _ (hEpBound _ hMem)).trans (hEnv i hi)
            let irstMid := bindBlockParams midBlk.params nextArgs.toArray irst1
            have hBindMid := bindBlockParams_lookup irst1 midBlk.params nextArgs.toArray
              (by rw [← Array.length_toList, hMidBlkP, hFR.1]; simp [nextArgs, listSet_length, hEpLen])
              (by rw [hMidBlkP]; exact hFR.2.2.2.2.2)
            have hMidEnv : ∀ i < numVars, irstMid.vregs (midParams.getD i 0) = updateEnv env dst v i := fun i hi => by
              simpa [irstMid, ← hMidBlkP] using
                bindBlockParams_env_match numVars midParams nextArgs irst1 (updateEnv env dst v)
                  hFR.1 (by simp [nextArgs, listSet_length, hEpLen]) hFR.2.2.2.2.2 hNextArgsEnv i hi
            have hIH := ih k (Nat.lt_succ_self k) numVars f rest midBid midParams contBid contParams st4
              (updateEnv env dst v) s irstMid hRestWf hE.1
              (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega)
              hMidFresh hFR.1 hFR.2.2.2.2.2
              (fun r hr => (hFR.2.2.2.2.1 r hr).2)
              hExt hContP hCpLen hCpNoDup hMidEnv (by rw [hBindMid.2.2.1, hM1, hMem])
            have hStepToMid : ∀ (irFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
                evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel midBid irstMid s.toMeta = .halted rv mF eF →
                evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (irFuel + 1) entryBid irst s.toMeta = .halted rv mF eF := by
              intro irFuel rv mF eF hMidRun
              unfold evalIRProgBlocks; rw [hEntryInF]; dsimp only [blkE]
              have hEvMono := (evalIRProgBlocks_fuel_mono (compileSolanaProg sp) solanaSyscallSem 0 irFuel (Nat.zero_le _)).2
                eStmts irst s.toMeta irst1 s.toMeta hEvExpr
              simp only [hEvMono, evalIRTerm, hMidBlkInF]
              have hSz : (nextArgs.toArray.size == midBlk.params.size) = true := by
                simp [nextArgs, listSet_length, hEpLen, ← Array.length_toList, hMidBlkP, midParams, hFR.1]
              simp only [hSz, ↓reduceIte]; exact hMidRun
            cases hRes : evalSolanaStmts sp.helpers k (updateEnv env dst v) rest s with
            | ok opt s' =>
              cases opt with
              | none => trivial
              | some env' =>
                rw [hRes] at hIH
                intro rv mF eF hContEx hContRun
                rcases hIH rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                  hContRun irstC hCE hCM (by rw [hCSp, hBindMid.2.2.2.1, hSp1]) (by rw [hCRo, hBindMid.2.2.2.2, hRo1])) with
                  ⟨irF, hMidRun⟩
                exact ⟨irF + 1, hStepToMid irF rv mF eF hMidRun⟩
            | err code s' =>
              rw [hRes] at hIH
              rcases hIH with ⟨irF, hMidRun⟩
              exact ⟨irF + 1, hStepToMid irF code s'.mem s'.toMeta hMidRun⟩
        | load sz dst base off =>
          simp only [SolanaStmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hStmtWf
          simp only [evalSolanaStmts, Bind.bind, SolanaM.bind, solanaLoad_eq_loadBytes]
          unfold compileStmts at hExt; dsimp only at hExt
          let rVal := st.freshReg.1
          let st1 := st.freshReg.2
          let midBid := st1.nextBid
          let st2 := st1.freshBid.2
          let midParams := (BuildSt.freshRegs numVars st2).1
          let st3 := (BuildSt.freshRegs numVars st2).2
          let nextArgs := listSet entryParams dst rVal
          have hFR := buildSt_freshRegs_spec numVars st2
          have hBlk3 : st3.blocks = st.blocks := hFR.2.1
          have hBid3 : st3.nextBid = st.nextBid + 1 := by
            have h1 : st3.nextBid = st2.nextBid := hFR.2.2.1; have h2 : st2.nextBid = st.nextBid + 1 := rfl; omega
          have hInv3 : BuildInv st3 :=
            ⟨fun b hb => by rw [hBlk3] at hb; rw [hBid3]; exact Nat.lt_succ_of_lt (hInv.1 b hb),
             by rw [hBlk3]; exact hInv.2⟩
          let blkE : Block :=
            { id := entryBid, params := entryParams.toArray,
              stmts := #[.load sz rVal (entryParams.getD base 0) off],
              term := .jmp midBid nextArgs.toArray }
          have hE := emitBlock_meta st3 blkE
            hInv3 (by show entryBid < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_of_lt hEntryLt)
            (fun b hb => by rw [hBlk3] at hb; exact hEntryFresh b hb)
          let st4 := st3.emitBlock blkE
          have hMidFresh : ∀ b ∈ st4.blocks, b.id ≠ midBid := by
            intro b hb; simp only [st4, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
            rcases hb with hOld | rfl
            · rw [hFR.2.1] at hOld; exact Nat.ne_of_lt (hInv.1 b hOld)
            · exact Nat.ne_of_lt hEntryLt
          have hRestMeta := compileStmts_meta numVars rest midBid midParams contBid st4
            hE.1 (by show st.nextBid < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_self _) hMidFresh
          have hEntryInF : findBlock? f.blocks.toList entryBid = some blkE :=
            hExt _ _ (hRestMeta.2.1 _ _ hE.2.2)
          rcases compileStmts_entry_block numVars rest midBid midParams contBid st4 hE.1
              (by show st.nextBid < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_self _) hMidFresh with
            ⟨midBlk, hMidBlkRaw, hMidBlkP⟩
          have hMidBlkInF : findBlock? f.blocks.toList midBid = some midBlk := hExt _ _ hMidBlkRaw
          let v := loadBytes s.mem (env base + signExt16 off) sz
          let irst1 := irst.setVReg rVal v
          have hBaseEq : irst.vregs (entryParams.getD base 0) = env base := hEnv base hStmtWf.2
          have hNextArgsEnv : ∀ i < numVars, irst1.vregs (nextArgs.getD i 0) = updateEnv env dst v i := by
            intro i hi
            rw [listSet_getD entryParams dst rVal i (by omega)]
            unfold updateEnv
            by_cases hEq : (i == dst) = true
            · simp only [hEq, ↓reduceIte, irst1, IRState.setVReg_same]
            · have hF : (i == dst) = false := Bool.eq_false_iff.mpr hEq
              simp only [hF, Bool.false_eq_true, ↓reduceIte]
              have hMemEp : entryParams.getD i 0 ∈ entryParams := by
                have hG : entryParams.getD i 0 = entryParams[i]'(by omega) := by simp [List.getD, show i < entryParams.length by omega]
                rw [hG]; exact List.getElem_mem _
              have hLtR : entryParams.getD i 0 < rVal := hEpBound _ hMemEp
              rw [IRState.setVReg_ne irst rVal _ v (Nat.ne_of_lt hLtR)]
              exact hEnv i hi
          let irstMid := bindBlockParams midBlk.params nextArgs.toArray irst1
          have hBindMid := bindBlockParams_lookup irst1 midBlk.params nextArgs.toArray
            (by rw [← Array.length_toList, hMidBlkP, hFR.1]; simp [nextArgs, listSet_length, hEpLen])
            (by rw [hMidBlkP]; exact hFR.2.2.2.2.2)
          have hMidEnv : ∀ i < numVars, irstMid.vregs (midParams.getD i 0) = updateEnv env dst v i := fun i hi => by
            simpa [irstMid, ← hMidBlkP] using
              bindBlockParams_env_match numVars midParams nextArgs irst1 (updateEnv env dst v)
                hFR.1 (by simp [nextArgs, listSet_length, hEpLen]) hFR.2.2.2.2.2 hNextArgsEnv i hi
          have hIH := ih k (Nat.lt_succ_self k) numVars f rest midBid midParams contBid contParams st4
            (updateEnv env dst v) s irstMid hRestWf hE.1
            (by show st.nextBid < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_self _)
            hMidFresh hFR.1 hFR.2.2.2.2.2
            (fun r hr => (hFR.2.2.2.2.1 r hr).2)
            hExt hContP hCpLen hCpNoDup hMidEnv (by rw [hBindMid.2.2.1, IRState.setVReg_mem, hMem])
          have hStepToMid : ∀ (irFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
              evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel midBid irstMid s.toMeta = .halted rv mF eF →
              evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (irFuel + 1) entryBid irst s.toMeta = .halted rv mF eF := by
            intro irFuel rv mF eF hMidRun
            unfold evalIRProgBlocks; rw [hEntryInF]; dsimp only
            have hStm : evalIRProgBlocks.evalIRProgStmts (compileSolanaProg sp) solanaSyscallSem irFuel
                [.load sz rVal (entryParams.getD base 0) off] irst s.toMeta = some (irst1, s.toMeta) := by
              rw [evalIRProgStmts_cons_eq]
              simp only [evalIRStmt, hBaseEq, hMem, evalIRProgBlocks.evalIRProgStmts, irst1, v]
            rw [show blkE.stmts.toList = [.load sz rVal (entryParams.getD base 0) off] from rfl, hStm]
            dsimp only [blkE]
            simp only [evalIRTerm, hMidBlkInF]
            have hSz : (nextArgs.toArray.size == midBlk.params.size) = true := by
              simp [nextArgs, listSet_length, hEpLen, ← Array.length_toList, hMidBlkP, midParams, hFR.1]
            simp only [hSz, ↓reduceIte]; exact hMidRun
          cases hRes : evalSolanaStmts sp.helpers k (updateEnv env dst v) rest s with
          | ok opt s' =>
            cases opt with
            | none => trivial
            | some env' =>
              rw [hRes] at hIH
              intro rv mF eF hContEx hContRun
              rcases hIH rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                hContRun irstC hCE hCM (by rw [hCSp, hBindMid.2.2.2.1, IRState.setVReg_stackPtr])
                  (by rw [hCRo, hBindMid.2.2.2.2, IRState.setVReg_rodata])) with ⟨irF, hMidRun⟩
              exact ⟨irF + 1, hStepToMid irF rv mF eF hMidRun⟩
          | err code s' =>
            rw [hRes] at hIH
            rcases hIH with ⟨irF, hMidRun⟩
            exact ⟨irF + 1, hStepToMid irF code s'.mem s'.toMeta hMidRun⟩
        | store sz base off val =>
          simp only [SolanaStmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hStmtWf
          simp only [evalSolanaStmts, Bind.bind, SolanaM.bind, solanaStore_eq_storeBytes]
          unfold compileStmts at hExt; dsimp only at hExt
          let midBid := st.nextBid
          let st1 := st.freshBid.2
          let midParams := (BuildSt.freshRegs numVars st1).1
          let st2 := (BuildSt.freshRegs numVars st1).2
          have hFR := buildSt_freshRegs_spec numVars st1
          have hBlk2 : st2.blocks = st.blocks := hFR.2.1
          have hBid2 : st2.nextBid = st.nextBid + 1 := by
            have h1 : st2.nextBid = st1.nextBid := hFR.2.2.1; have h2 : st1.nextBid = st.nextBid + 1 := rfl; omega
          have hInv2 : BuildInv st2 :=
            ⟨fun b hb => by rw [hBlk2] at hb; rw [hBid2]; exact Nat.lt_succ_of_lt (hInv.1 b hb),
             by rw [hBlk2]; exact hInv.2⟩
          let blkE : Block :=
            { id := entryBid, params := entryParams.toArray,
              stmts := #[.store sz (entryParams.getD base 0) off (entryParams.getD val 0)],
              term := .jmp midBid entryParams.toArray }
          have hE := emitBlock_meta st2 blkE
            hInv2 (by show entryBid < st2.nextBid; rw [hBid2]; exact Nat.lt_succ_of_lt hEntryLt)
            (fun b hb => by rw [hBlk2] at hb; exact hEntryFresh b hb)
          let st3 := st2.emitBlock blkE
          have hMidFresh : ∀ b ∈ st3.blocks, b.id ≠ midBid := by
            intro b hb; simp only [st3, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
            rcases hb with hOld | rfl
            · rw [hFR.2.1] at hOld; exact Nat.ne_of_lt (hInv.1 b hOld)
            · exact Nat.ne_of_lt hEntryLt
          have hRestMeta := compileStmts_meta numVars rest midBid midParams contBid st3
            hE.1 (by show st.nextBid < st2.nextBid; rw [hBid2]; exact Nat.lt_succ_self _) hMidFresh
          have hEntryInF : findBlock? f.blocks.toList entryBid = some blkE :=
            hExt _ _ (hRestMeta.2.1 _ _ hE.2.2)
          rcases compileStmts_entry_block numVars rest midBid midParams contBid st3 hE.1
              (by show st.nextBid < st2.nextBid; rw [hBid2]; exact Nat.lt_succ_self _) hMidFresh with
            ⟨midBlk, hMidBlkRaw, hMidBlkP⟩
          have hMidBlkInF : findBlock? f.blocks.toList midBid = some midBlk := hExt _ _ hMidBlkRaw
          let m1 := storeBytes s.mem (env base + signExt16 off) sz (env val)
          let s1 := SvmState.ofMemMeta m1 s.toMeta
          have hS1Meta : s1.toMeta = s.toMeta := SvmState.toMeta_ofMemMeta m1 s.toMeta
          have hBaseEq : irst.vregs (entryParams.getD base 0) = env base := hEnv base hStmtWf.1
          have hValEq : irst.vregs (entryParams.getD val 0) = env val := hEnv val hStmtWf.2
          let irst1 := irst.setMem m1
          let irstMid := bindBlockParams midBlk.params entryParams.toArray irst1
          have hBindMid := bindBlockParams_lookup irst1 midBlk.params entryParams.toArray
            (by rw [← Array.length_toList, hMidBlkP, hFR.1]; simp [hEpLen])
            (by rw [hMidBlkP]; exact hFR.2.2.2.2.2)
          have hMidEnv : ∀ i < numVars, irstMid.vregs (midParams.getD i 0) = env i := fun i hi => by
            simpa [irstMid, ← hMidBlkP] using
              bindBlockParams_env_match numVars midParams entryParams irst1 env
                hFR.1 hEpLen hFR.2.2.2.2.2 (fun j hj => hEnv j hj) i hi
          have hIH := ih k (Nat.lt_succ_self k) numVars f rest midBid midParams contBid contParams st3
            env s1 irstMid hRestWf hE.1
            (by show st.nextBid < st2.nextBid; rw [hBid2]; exact Nat.lt_succ_self _)
            hMidFresh hFR.1 hFR.2.2.2.2.2
            (fun r hr => (hFR.2.2.2.2.1 r hr).2)
            hExt hContP hCpLen hCpNoDup hMidEnv (by rw [hBindMid.2.2.1]; rfl)
          have hStepToMid : ∀ (irFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
              evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel midBid irstMid s1.toMeta = .halted rv mF eF →
              evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (irFuel + 1) entryBid irst s.toMeta = .halted rv mF eF := by
            intro irFuel rv mF eF hMidRun
            unfold evalIRProgBlocks; rw [hEntryInF]; dsimp only
            have hStm : evalIRProgBlocks.evalIRProgStmts (compileSolanaProg sp) solanaSyscallSem irFuel
                [.store sz (entryParams.getD base 0) off (entryParams.getD val 0)] irst s.toMeta = some (irst1, s.toMeta) := by
              rw [evalIRProgStmts_cons_eq]
              simp only [evalIRStmt, hBaseEq, hValEq, hMem, evalIRProgBlocks.evalIRProgStmts, irst1, m1]
            rw [show blkE.stmts.toList = [.store sz (entryParams.getD base 0) off (entryParams.getD val 0)] from rfl, hStm]
            dsimp only [blkE]
            simp only [evalIRTerm, hMidBlkInF]
            have hSz : (entryParams.toArray.size == midBlk.params.size) = true := by
              simp [hEpLen, ← Array.length_toList, hMidBlkP, midParams, hFR.1]
            simp only [hSz, ↓reduceIte]; rw [← hS1Meta]; exact hMidRun
          cases hRes : evalSolanaStmts sp.helpers k env rest s1 with
          | ok opt s' =>
            cases opt with
            | none => trivial
            | some env' =>
              rw [hRes] at hIH
              intro rv mF eF hContEx hContRun
              rcases hIH rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                hContRun irstC hCE hCM (by rw [hCSp, hBindMid.2.2.2.1, IRState.setMem_stackPtr])
                  (by rw [hCRo, hBindMid.2.2.2.2, IRState.setMem_rodata])) with ⟨irF, hMidRun⟩
              exact ⟨irF + 1, hStepToMid irF rv mF eF hMidRun⟩
          | err code s' =>
            rw [hRes] at hIH
            rcases hIH with ⟨irF, hMidRun⟩
            exact ⟨irF + 1, hStepToMid irF code s'.mem s'.toMeta hMidRun⟩
        | fail errCode =>
          simp only [evalSolanaStmts, SolanaM.fail]
          unfold compileStmts at hExt; dsimp only at hExt
          have hE := emitBlock_meta st.freshReg.2
            { id := entryBid, params := entryParams.toArray,
              stmts := #[.constImm st.freshReg.1 errCode], term := .ret st.freshReg.1 }
            hInv hEntryLt hEntryFresh
          have hEntryInF := hExt _ _ hE.2.2
          refine ⟨1, ?_⟩
          unfold evalIRProgBlocks
          rw [hEntryInF]
          simp [evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, hMem]
        | require cond errCode =>
          simp only [SolanaStmt.wf, decide_eq_true_eq] at hStmtWf
          simp only [evalSolanaStmts, Bind.bind, SolanaM.bind, SolanaM.require]
          unfold compileStmts at hExt; dsimp only at hExt
          let okBid := st.nextBid
          let st1 := st.freshBid.2
          let okParams := (BuildSt.freshRegs numVars st1).1
          let st2 := (BuildSt.freshRegs numVars st1).2
          let failBid := st2.nextBid
          let st3 := st2.freshBid.2
          let rErr := st3.freshReg.1
          let st4 := st3.freshReg.2
          have hFR := buildSt_freshRegs_spec numVars st1
          have hBlk4 : st4.blocks = st.blocks := hFR.2.1
          have hFailEq : failBid = st.nextBid + 1 := by
            have h1 : st2.nextBid = st1.nextBid := hFR.2.2.1; have h2 : st1.nextBid = st.nextBid + 1 := rfl; omega
          have hBid4 : st4.nextBid = st.nextBid + 2 := by
            have h1 : st4.nextBid = failBid + 1 := rfl; omega
          have hInv4 : BuildInv st4 :=
            ⟨fun b hb => by rw [hBlk4] at hb; rw [hBid4]; exact Nat.lt_trans (hInv.1 b hb) (by omega),
             by rw [hBlk4]; exact hInv.2⟩
          let blkE : Block :=
            { id := entryBid, params := entryParams.toArray, stmts := #[],
              term := .br (entryParams.getD cond 0) okBid entryParams.toArray failBid #[] }
          have hE1 := emitBlock_meta st4 blkE
            hInv4 (by show entryBid < st4.nextBid; rw [hBid4]; exact Nat.lt_trans hEntryLt (by omega))
            (fun b hb => by rw [hBlk4] at hb; exact hEntryFresh b hb)
          let st5 := st4.emitBlock blkE
          have hFailFresh : ∀ b ∈ st5.blocks, b.id ≠ failBid := by
            intro b hb; simp only [st5, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
            rcases hb with hOld | rfl
            · rw [show st4.blocks = st.blocks from hFR.2.1] at hOld
              exact Nat.ne_of_lt (Nat.lt_trans (hInv.1 b hOld) (by rw [hFailEq]; exact Nat.lt_succ_self _))
            · exact Nat.ne_of_lt (Nat.lt_trans hEntryLt (by rw [hFailEq]; exact Nat.lt_succ_self _))
          let blkF : Block :=
            { id := failBid, params := #[], stmts := #[.constImm rErr errCode], term := .ret rErr }
          have hE2 := emitBlock_meta st5 blkF
            hE1.1 (by show failBid < st4.nextBid; rw [hFailEq, hBid4]; omega)
            hFailFresh
          let st6 := st5.emitBlock blkF
          have hOkFresh : ∀ b ∈ st6.blocks, b.id ≠ okBid := by
            intro b hb; simp only [st6, st5, blkE, blkF, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
            rcases hb with (hOld | rfl) | rfl
            · rw [show st4.blocks = st.blocks from hFR.2.1] at hOld; exact Nat.ne_of_lt (hInv.1 b hOld)
            · exact Nat.ne_of_lt hEntryLt
            · show failBid ≠ st.nextBid; rw [hFailEq]; omega
          have hRestMeta := compileStmts_meta numVars rest okBid okParams contBid st6
            hE2.1 (by show st.nextBid < st4.nextBid; rw [hBid4]; omega) hOkFresh
          have hEntryInF : findBlock? f.blocks.toList entryBid = some blkE :=
            hExt _ _ (hRestMeta.2.1 _ _ (hE2.2.1 _ _ hE1.2.2))
          have hFailInF : findBlock? f.blocks.toList failBid = some blkF :=
            hExt _ _ (hRestMeta.2.1 _ _ hE2.2.2)
          have hCondEq : irst.vregs (entryParams.getD cond 0) = env cond := hEnv cond hStmtWf
          by_cases hCond : (env cond != 0) = true
          · simp only [hCond, ↓reduceIte, SolanaM.pure]
            rcases compileStmts_entry_block numVars rest okBid okParams contBid st6 hE2.1
                (by show st.nextBid < st4.nextBid; rw [hBid4]; omega) hOkFresh with
              ⟨okBlk, hOkBlkRaw, hOkBlkP⟩
            have hOkBlkInF := hExt _ _ hOkBlkRaw
            let irstOk := bindBlockParams okBlk.params entryParams.toArray irst
            have hBindOk := bindBlockParams_lookup irst okBlk.params entryParams.toArray
              (by rw [← Array.length_toList, hOkBlkP, hFR.1]; simp [hEpLen])
              (by rw [hOkBlkP]; exact hFR.2.2.2.2.2)
            have hOkEnv : ∀ i < numVars, irstOk.vregs (okParams.getD i 0) = env i := fun i hi => by
              simpa [irstOk, ← hOkBlkP] using
                bindBlockParams_env_match numVars okParams entryParams irst env hFR.1 hEpLen hFR.2.2.2.2.2 hEnv i hi
            have hOkBound : ∀ r ∈ okParams, r < st6.nextVReg := fun r hr =>
              Nat.lt_succ_of_lt (hFR.2.2.2.2.1 r hr).2
            have hIH := ih k (Nat.lt_succ_self k) numVars f rest okBid okParams contBid contParams st6
              env s irstOk hRestWf hE2.1
              (by show st.nextBid < st4.nextBid; rw [hBid4]; omega)
              hOkFresh hFR.1 hFR.2.2.2.2.2 hOkBound hExt hContP hCpLen hCpNoDup hOkEnv (by rw [hBindOk.2.2.1, hMem])
            have hStepOk : ∀ (irFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
                evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel okBid irstOk s.toMeta = .halted rv mF eF →
                evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (irFuel + 1) entryBid irst s.toMeta = .halted rv mF eF := by
              intro irFuel rv mF eF hOkRun
              unfold evalIRProgBlocks; rw [hEntryInF]; dsimp only [blkE]
              simp only [evalIRProgBlocks.evalIRProgStmts, evalIRTerm, hCondEq, hCond, ↓reduceIte, hOkBlkInF]
              have hSz : (entryParams.toArray.size == okBlk.params.size) = true := by
                simp [hEpLen, ← Array.length_toList, hOkBlkP, okParams, hFR.1]
              simp only [hSz, ↓reduceIte]; exact hOkRun
            cases hRes : evalSolanaStmts sp.helpers k env rest s with
            | ok opt s' =>
              cases opt with
              | none => trivial
              | some env' =>
                rw [hRes] at hIH
                intro rv mF eF hContEx hContRun
                rcases hIH rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                  hContRun irstC hCE hCM (by rw [hCSp, hBindOk.2.2.2.1]) (by rw [hCRo, hBindOk.2.2.2.2])) with ⟨irF, hOkRun⟩
                exact ⟨irF + 1, hStepOk irF rv mF eF hOkRun⟩
            | err code s' =>
              rw [hRes] at hIH
              rcases hIH with ⟨irF, hOkRun⟩
              exact ⟨irF + 1, hStepOk irF code s'.mem s'.toMeta hOkRun⟩
          · have hCondF : (env cond != 0) = false := Bool.eq_false_iff.mpr hCond
            simp only [hCondF, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
            refine ⟨2, ?_⟩
            unfold evalIRProgBlocks; rw [hEntryInF]; dsimp only [blkE]
            simp only [evalIRProgBlocks.evalIRProgStmts, evalIRTerm,
              hCondEq, hCondF, Bool.false_eq_true, ↓reduceIte, hFailInF, blkF, Array.size_empty, beq_self_eq_true]
            unfold evalIRProgBlocks; rw [hFailInF]; dsimp only
            have hStmF : evalIRProgBlocks.evalIRProgStmts (compileSolanaProg sp) solanaSyscallSem 0
                [.constImm rErr errCode] (bindBlockParams #[] #[] irst) s.toMeta =
                some ((bindBlockParams #[] #[] irst).setVReg rErr errCode, s.toMeta) := by
              rw [evalIRProgStmts_cons_eq]
              simp only [evalIRStmt, evalIRProgBlocks.evalIRProgStmts]
            rw [show blkF.stmts.toList = [.constImm rErr errCode] from rfl, hStmF]
            simp [blkF, evalIRTerm, bindBlockParams_empty, hMem]
        | ifElse cond tBody eBody =>
          simp only [SolanaStmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hStmtWf
          rcases hStmtWf with ⟨⟨hCondLt, hTWf⟩, hEWf⟩
          simp only [evalSolanaStmts, Bind.bind, SolanaM.bind]
          unfold compileStmts at hExt; dsimp only at hExt
          let tBid := st.nextBid
          let st1 := st.freshBid.2
          let tParams := (BuildSt.freshRegs numVars st1).1
          let st2 := (BuildSt.freshRegs numVars st1).2
          let eBid := st2.nextBid
          let st3 := st2.freshBid.2
          let eParams := (BuildSt.freshRegs numVars st3).1
          let st4 := (BuildSt.freshRegs numVars st3).2
          let joinBid := st4.nextBid
          let st5 := st4.freshBid.2
          let joinParams := (BuildSt.freshRegs numVars st5).1
          let st6 := (BuildSt.freshRegs numVars st5).2
          have hFR1 := buildSt_freshRegs_spec numVars st1
          have hFR2 := buildSt_freshRegs_spec numVars st3
          have hFR3 := buildSt_freshRegs_spec numVars st5
          have hBlk6 : st6.blocks = st.blocks := hFR3.2.1.trans (hFR2.2.1.trans hFR1.2.1)
          have hEBid : eBid = st.nextBid + 1 := by
            have h1 : st2.nextBid = st1.nextBid := hFR1.2.2.1; have h2 : st1.nextBid = st.nextBid + 1 := rfl; omega
          have hJBid : joinBid = st.nextBid + 2 := by
            have h1 : st4.nextBid = st3.nextBid := hFR2.2.2.1; have h2 : st3.nextBid = eBid + 1 := rfl; omega
          have hN6 : st6.nextBid = st.nextBid + 3 := by
            have h1 : st6.nextBid = st5.nextBid := hFR3.2.2.1; have h2 : st5.nextBid = joinBid + 1 := rfl; omega
          have hInv6 : BuildInv st6 := ⟨fun b hb => by rw [hBlk6] at hb; rw [hN6]; exact Nat.lt_trans (hInv.1 b hb) (by omega), by rw [hBlk6]; exact hInv.2⟩
          let blkE : Block :=
            { id := entryBid, params := entryParams.toArray, stmts := #[],
              term := .br (entryParams.getD cond 0) tBid entryParams.toArray eBid entryParams.toArray }
          have hE := emitBlock_meta st6 blkE
            hInv6 (by show entryBid < st6.nextBid; rw [hN6]; exact Nat.lt_trans hEntryLt (by omega)) (fun b hb => by rw [hBlk6] at hb; exact hEntryFresh b hb)
          let st7 := st6.emitBlock blkE
          have hTFresh : ∀ b ∈ st7.blocks, b.id ≠ tBid := by
            intro b hb; simp only [st7, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
            rcases hb with hOld | rfl
            · rw [hBlk6] at hOld; exact Nat.ne_of_lt (hInv.1 b hOld)
            · exact Nat.ne_of_lt hEntryLt
          have hTM := compileStmts_meta numVars tBody tBid tParams joinBid st7
            hE.1 (by show st.nextBid < st6.nextBid; rw [hN6]; omega) hTFresh
          let st8 := compileStmts numVars tBody tBid tParams joinBid st7
          have hEFresh : ∀ b ∈ st8.blocks, b.id ≠ eBid := by
            intro b hb
            rcases hTM.2.2.2.2 b hb with hIn7 | hEqT | hGe
            · simp only [st7, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hIn7
              rcases hIn7 with hOld | rfl
              · rw [hBlk6] at hOld; exact Nat.ne_of_lt (Nat.lt_trans (hInv.1 b hOld) (by rw [hEBid]; omega))
              · exact Nat.ne_of_lt (Nat.lt_trans hEntryLt (by rw [hEBid]; omega))
            · rw [hEqT]; show st.nextBid ≠ eBid; rw [hEBid]; omega
            · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by show eBid < st6.nextBid; rw [hEBid, hN6]; omega) hGe)
          have hEM := compileStmts_meta numVars eBody eBid eParams joinBid st8
            hTM.1 (Nat.lt_of_lt_of_le (by show eBid < st6.nextBid; rw [hEBid, hN6]; omega) hTM.2.2.1) hEFresh
          let st9 := compileStmts numVars eBody eBid eParams joinBid st8
          have hJFresh : ∀ b ∈ st9.blocks, b.id ≠ joinBid := by
            intro b hb
            rcases hEM.2.2.2.2 b hb with hIn8 | hEqE | hGe
            · rcases hTM.2.2.2.2 b hIn8 with hIn7 | hEqT | hGe7
              · simp only [st7, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hIn7
                rcases hIn7 with hOld | rfl
                · rw [hBlk6] at hOld; exact Nat.ne_of_lt (Nat.lt_trans (hInv.1 b hOld) (by rw [hJBid]; omega))
                · exact Nat.ne_of_lt (Nat.lt_trans hEntryLt (by rw [hJBid]; omega))
              · rw [hEqT]; show st.nextBid ≠ joinBid; rw [hJBid]; omega
              · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by show joinBid < st6.nextBid; rw [hJBid, hN6]; omega) hGe7)
            · rw [hEqE]; show eBid ≠ joinBid; rw [hEBid, hJBid]; omega
            · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by show joinBid < st6.nextBid; rw [hJBid, hN6]; omega) hTM.2.2.1) hGe)
          have hJSt9Lt : joinBid < st9.nextBid :=
            Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by show joinBid < st6.nextBid; rw [hJBid, hN6]; omega) hTM.2.2.1) hEM.2.2.1
          have hRM := compileStmts_meta numVars rest joinBid joinParams contBid st9
            hEM.1 hJSt9Lt hJFresh
          have hEntryInF : findBlock? f.blocks.toList entryBid = some blkE :=
            hExt _ _ (hRM.2.1 _ _ (hEM.2.1 _ _ (hTM.2.1 _ _ hE.2.2)))
          rcases compileStmts_entry_block numVars rest joinBid joinParams contBid st9 hEM.1
              hJSt9Lt hJFresh with
            ⟨joinBlk, hJoinBlkRaw, hJoinBlkP⟩
          have hJoinBlkInF := hExt _ _ hJoinBlkRaw
          have hJoinPAll : ∀ blk, findBlock? f.blocks.toList joinBid = some blk → blk.params.toList = joinParams := by
            intro blk hB; rw [hJoinBlkInF] at hB; injection hB with hEq; rw [← hEq]; exact hJoinBlkP
          have hJoinBound : ∀ r ∈ joinParams, r < st9.nextVReg := fun r hr =>
            Nat.lt_of_lt_of_le (hFR3.2.2.2.2.1 r hr).2 (Nat.le_trans hTM.2.2.2.1 hEM.2.2.2.1)
          have hCondEq : irst.vregs (entryParams.getD cond 0) = env cond := hEnv cond hCondLt
          by_cases hCond : (env cond != 0) = true
          · simp only [hCond, ↓reduceIte]
            rcases compileStmts_entry_block numVars tBody tBid tParams joinBid st7 hE.1
                (by show st.nextBid < st6.nextBid; rw [hN6]; omega) hTFresh with ⟨tBlk, hTBlkRaw, hTBlkP⟩
            have hTBlkInF := hExt _ _ (hRM.2.1 _ _ (hEM.2.1 _ _ hTBlkRaw))
            let irstT := bindBlockParams tBlk.params entryParams.toArray irst
            have hBindT := bindBlockParams_lookup irst tBlk.params entryParams.toArray
              (by rw [← Array.length_toList, hTBlkP, hFR1.1]; simp [hEpLen])
              (by rw [hTBlkP]; exact hFR1.2.2.2.2.2)
            have hTEnv : ∀ i < numVars, irstT.vregs (tParams.getD i 0) = env i := fun i hi => by
              simpa [irstT, ← hTBlkP] using
                bindBlockParams_env_match numVars tParams entryParams irst env hFR1.1 hEpLen hFR1.2.2.2.2.2 hEnv i hi
            have hTBound : ∀ r ∈ tParams, r < st7.nextVReg := fun r hr =>
              Nat.lt_of_lt_of_le (hFR1.2.2.2.2.1 r hr).2 (Nat.le_trans hFR2.2.2.2.1 hFR3.2.2.2.1)
            have hExtT : BlocksExtend st8.blocks f.blocks.toList :=
              blocksExtend_trans hEM.2.1 (blocksExtend_trans hRM.2.1 hExt)
            have hIHT := ih k (Nat.lt_succ_self k) numVars f tBody tBid tParams joinBid joinParams st7
              env s irstT hTWf hE.1 (by show st.nextBid < st6.nextBid; rw [hN6]; omega) hTFresh
              hFR1.1 hFR1.2.2.2.2.2 hTBound hExtT hJoinPAll hFR3.1 hFR3.2.2.2.2.2 hTEnv (by rw [hBindT.2.2.1, hMem])
            have hStepT : ∀ (irFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
                evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel tBid irstT s.toMeta = .halted rv mF eF →
                evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (irFuel + 1) entryBid irst s.toMeta = .halted rv mF eF := by
              intro irFuel rv mF eF hTRun
              unfold evalIRProgBlocks; rw [hEntryInF]; dsimp only [blkE]
              simp only [evalIRProgBlocks.evalIRProgStmts, evalIRTerm, hCondEq, hCond, ↓reduceIte, hTBlkInF]
              have hSz : (entryParams.toArray.size == tBlk.params.size) = true := by
                simp [hEpLen, ← Array.length_toList, hTBlkP, tParams, hFR1.1]
              simp only [hSz, ↓reduceIte]; exact hTRun
            cases hTRes : evalSolanaStmts sp.helpers k env tBody s with
            | err code s' =>
              rw [hTRes] at hIHT
              rcases hIHT with ⟨irF, hTRun⟩
              exact ⟨irF + 1, hStepT irF code s'.mem s'.toMeta hTRun⟩
            | ok opt s1 =>
              cases opt with
              | none => simp [Pure.pure, SolanaM.pure]
              | some env1 =>
                dsimp only
                rw [hTRes] at hIHT
                cases hRRes : evalSolanaStmts sp.helpers k env1 rest s1 with
                | ok opt2 s2 =>
                  cases opt2 with
                  | none => trivial
                  | some env2 =>
                    intro rv mF eF hContEx hContRun
                    rcases hIHT rv mF eF ⟨joinBlk, hJoinBlkInF⟩ (fun irstJ hJE hJM hJSp hJRo => by
                      have hIHR := ih k (Nat.lt_succ_self k) numVars f rest joinBid joinParams contBid contParams st9
                        env1 s1 irstJ hRestWf hEM.1 hJSt9Lt
                        hJFresh hFR3.1 hFR3.2.2.2.2.2 hJoinBound hExt hContP hCpLen hCpNoDup hJE hJM
                      rw [hRRes] at hIHR
                      exact hIHR rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                        hContRun irstC hCE hCM (by rw [hCSp, hJSp, hBindT.2.2.2.1]) (by rw [hCRo, hJRo, hBindT.2.2.2.2]))) with
                      ⟨irF, hTRun⟩
                    exact ⟨irF + 1, hStepT irF rv mF eF hTRun⟩
                | err code s2 =>
                  rcases hIHT code s2.mem s2.toMeta ⟨joinBlk, hJoinBlkInF⟩ (fun irstJ hJE hJM _ _ => by
                    have hIHR := ih k (Nat.lt_succ_self k) numVars f rest joinBid joinParams contBid contParams st9
                      env1 s1 irstJ hRestWf hEM.1 hJSt9Lt
                      hJFresh hFR3.1 hFR3.2.2.2.2.2 hJoinBound hExt hContP hCpLen hCpNoDup hJE hJM
                    rw [hRRes] at hIHR
                    exact hIHR) with ⟨irF, hTRun⟩
                  exact ⟨irF + 1, hStepT irF code s2.mem s2.toMeta hTRun⟩
          · have hCondF : (env cond != 0) = false := Bool.eq_false_iff.mpr hCond
            simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
            have hESt8Lt : eBid < st8.nextBid :=
              Nat.lt_of_lt_of_le (by show eBid < st6.nextBid; rw [hEBid, hN6]; omega) hTM.2.2.1
            rcases compileStmts_entry_block numVars eBody eBid eParams joinBid st8 hTM.1
                hESt8Lt hEFresh with ⟨eBlk, hEBlkRaw, hEBlkP⟩
            have hEBlkInF := hExt _ _ (hRM.2.1 _ _ hEBlkRaw)
            let irstE := bindBlockParams eBlk.params entryParams.toArray irst
            have hBindE := bindBlockParams_lookup irst eBlk.params entryParams.toArray
              (by rw [← Array.length_toList, hEBlkP, hFR2.1]; simp [hEpLen])
              (by rw [hEBlkP]; exact hFR2.2.2.2.2.2)
            have hEEnv : ∀ i < numVars, irstE.vregs (eParams.getD i 0) = env i := fun i hi => by
              simpa [irstE, ← hEBlkP] using
                bindBlockParams_env_match numVars eParams entryParams irst env hFR2.1 hEpLen hFR2.2.2.2.2.2 hEnv i hi
            have hEBound : ∀ r ∈ eParams, r < st8.nextVReg := fun r hr =>
              Nat.lt_of_lt_of_le (hFR2.2.2.2.2.1 r hr).2 (Nat.le_trans hFR3.2.2.2.1 hTM.2.2.2.1)
            have hExtE : BlocksExtend st9.blocks f.blocks.toList := blocksExtend_trans hRM.2.1 hExt
            have hIHE := ih k (Nat.lt_succ_self k) numVars f eBody eBid eParams joinBid joinParams st8
              env s irstE hEWf hTM.1 hESt8Lt hEFresh
              hFR2.1 hFR2.2.2.2.2.2 hEBound hExtE hJoinPAll hFR3.1 hFR3.2.2.2.2.2 hEEnv (by rw [hBindE.2.2.1, hMem])
            have hStepE : ∀ (irFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
                evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel eBid irstE s.toMeta = .halted rv mF eF →
                evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (irFuel + 1) entryBid irst s.toMeta = .halted rv mF eF := by
              intro irFuel rv mF eF hERun
              unfold evalIRProgBlocks; rw [hEntryInF]; dsimp only [blkE]
              simp only [evalIRProgBlocks.evalIRProgStmts, evalIRTerm,
                hCondEq, hCondF, Bool.false_eq_true, ↓reduceIte, hEBlkInF]
              have hSz : (entryParams.toArray.size == eBlk.params.size) = true := by
                simp [hEpLen, ← Array.length_toList, hEBlkP, eParams, hFR2.1]
              simp only [hSz, ↓reduceIte]; exact hERun
            cases hERes : evalSolanaStmts sp.helpers k env eBody s with
            | err code s' =>
              rw [hERes] at hIHE
              rcases hIHE with ⟨irF, hERun⟩
              exact ⟨irF + 1, hStepE irF code s'.mem s'.toMeta hERun⟩
            | ok opt s1 =>
              cases opt with
              | none => simp [Pure.pure, SolanaM.pure]
              | some env1 =>
                dsimp only
                rw [hERes] at hIHE
                cases hRRes : evalSolanaStmts sp.helpers k env1 rest s1 with
                | ok opt2 s2 =>
                  cases opt2 with
                  | none => trivial
                  | some env2 =>
                    intro rv mF eF hContEx hContRun
                    rcases hIHE rv mF eF ⟨joinBlk, hJoinBlkInF⟩ (fun irstJ hJE hJM hJSp hJRo => by
                      have hIHR := ih k (Nat.lt_succ_self k) numVars f rest joinBid joinParams contBid contParams st9
                        env1 s1 irstJ hRestWf hEM.1 hJSt9Lt
                        hJFresh hFR3.1 hFR3.2.2.2.2.2 hJoinBound hExt hContP hCpLen hCpNoDup hJE hJM
                      rw [hRRes] at hIHR
                      exact hIHR rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                        hContRun irstC hCE hCM (by rw [hCSp, hJSp, hBindE.2.2.2.1]) (by rw [hCRo, hJRo, hBindE.2.2.2.2]))) with
                      ⟨irF, hERun⟩
                    exact ⟨irF + 1, hStepE irF rv mF eF hERun⟩
                | err code s2 =>
                  rcases hIHE code s2.mem s2.toMeta ⟨joinBlk, hJoinBlkInF⟩ (fun irstJ hJE hJM _ _ => by
                    have hIHR := ih k (Nat.lt_succ_self k) numVars f rest joinBid joinParams contBid contParams st9
                      env1 s1 irstJ hRestWf hEM.1 hJSt9Lt
                      hJFresh hFR3.1 hFR3.2.2.2.2.2 hJoinBound hExt hContP hCpLen hCpNoDup hJE hJM
                    rw [hRRes] at hIHR
                    exact hIHR) with ⟨irF, hERun⟩
                  exact ⟨irF + 1, hStepE irF code s2.mem s2.toMeta hERun⟩
        | whileLoop cond body =>
          simp only [SolanaStmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hStmtWf
          rcases hStmtWf with ⟨hCondLt, hBodyWf⟩
          unfold compileStmts at hExt; dsimp only at hExt
          let hdrBid := st.nextBid
          let st1 := st.freshBid.2
          let hdrParams := (BuildSt.freshRegs numVars st1).1
          let st2 := (BuildSt.freshRegs numVars st1).2
          let bodyBid := st2.nextBid
          let st3 := st2.freshBid.2
          let bodyParams := (BuildSt.freshRegs numVars st3).1
          let st4 := (BuildSt.freshRegs numVars st3).2
          let exitBid := st4.nextBid
          let st5 := st4.freshBid.2
          let exitParams := (BuildSt.freshRegs numVars st5).1
          let st6 := (BuildSt.freshRegs numVars st5).2
          have hFR1 := buildSt_freshRegs_spec numVars st1
          have hFR2 := buildSt_freshRegs_spec numVars st3
          have hFR3 := buildSt_freshRegs_spec numVars st5
          have hBlk6 : st6.blocks = st.blocks := hFR3.2.1.trans (hFR2.2.1.trans hFR1.2.1)
          have hBBid : bodyBid = st.nextBid + 1 := by
            have h1 : st2.nextBid = st1.nextBid := hFR1.2.2.1; have h2 : st1.nextBid = st.nextBid + 1 := rfl; omega
          have hXBid : exitBid = st.nextBid + 2 := by
            have h1 : st4.nextBid = st3.nextBid := hFR2.2.2.1; have h2 : st3.nextBid = bodyBid + 1 := rfl; omega
          have hN6 : st6.nextBid = st.nextBid + 3 := by
            have h1 : st6.nextBid = st5.nextBid := hFR3.2.2.1; have h2 : st5.nextBid = exitBid + 1 := rfl; omega
          have hInv6 : BuildInv st6 := ⟨fun b hb => by rw [hBlk6] at hb; rw [hN6]; exact Nat.lt_trans (hInv.1 b hb) (by omega), by rw [hBlk6]; exact hInv.2⟩
          let blkE : Block :=
            { id := entryBid, params := entryParams.toArray, stmts := #[], term := .jmp hdrBid entryParams.toArray }
          have hE1 := emitBlock_meta st6 blkE
            hInv6 (by show entryBid < st6.nextBid; rw [hN6]; exact Nat.lt_trans hEntryLt (by omega)) (fun b hb => by rw [hBlk6] at hb; exact hEntryFresh b hb)
          let st7 := st6.emitBlock blkE
          have hHdrFresh : ∀ b ∈ st7.blocks, b.id ≠ hdrBid := by
            intro b hb; simp only [st7, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
            rcases hb with hOld | rfl
            · rw [hBlk6] at hOld; exact Nat.ne_of_lt (hInv.1 b hOld)
            · exact Nat.ne_of_lt hEntryLt
          let blkH : Block :=
            { id := hdrBid, params := hdrParams.toArray, stmts := #[],
              term := .br (hdrParams.getD cond 0) bodyBid hdrParams.toArray exitBid hdrParams.toArray }
          have hE2 := emitBlock_meta st7 blkH
            hE1.1 (by show st.nextBid < st6.nextBid; rw [hN6]; omega) hHdrFresh
          let st8 := st7.emitBlock blkH
          have hBFresh : ∀ b ∈ st8.blocks, b.id ≠ bodyBid := by
            intro b hb; simp only [st8, st7, blkE, blkH, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
            rcases hb with (hOld | rfl) | rfl
            · rw [hBlk6] at hOld; exact Nat.ne_of_lt (Nat.lt_trans (hInv.1 b hOld) (by rw [hBBid]; omega))
            · exact Nat.ne_of_lt (Nat.lt_trans hEntryLt (by rw [hBBid]; omega))
            · show st.nextBid ≠ bodyBid; rw [hBBid]; omega
          have hBM := compileStmts_meta numVars body bodyBid bodyParams hdrBid st8
            hE2.1 (by show bodyBid < st6.nextBid; rw [hBBid, hN6]; omega) hBFresh
          let st9 := compileStmts numVars body bodyBid bodyParams hdrBid st8
          have hXFresh : ∀ b ∈ st9.blocks, b.id ≠ exitBid := by
            intro b hb
            rcases hBM.2.2.2.2 b hb with hIn8 | hEqB | hGe
            · simp only [st8, st7, blkE, blkH, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hIn8
              rcases hIn8 with (hOld | rfl) | rfl
              · rw [hBlk6] at hOld; exact Nat.ne_of_lt (Nat.lt_trans (hInv.1 b hOld) (by rw [hXBid]; omega))
              · exact Nat.ne_of_lt (Nat.lt_trans hEntryLt (by rw [hXBid]; omega))
              · show st.nextBid ≠ exitBid; rw [hXBid]; omega
            · rw [hEqB]; show bodyBid ≠ exitBid; rw [hBBid, hXBid]; omega
            · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by show exitBid < st6.nextBid; rw [hXBid, hN6]; omega) hGe)
          have hXSt9Lt : exitBid < st9.nextBid :=
            Nat.lt_of_lt_of_le (by show exitBid < st6.nextBid; rw [hXBid, hN6]; omega) hBM.2.2.1
          have hRM := compileStmts_meta numVars rest exitBid exitParams contBid st9
            hBM.1 hXSt9Lt hXFresh
          have hEntryInF : findBlock? f.blocks.toList entryBid = some blkE :=
            hExt _ _ (hRM.2.1 _ _ (hBM.2.1 _ _ (hE2.2.1 _ _ hE1.2.2)))
          have hHdrInF : findBlock? f.blocks.toList hdrBid = some blkH :=
            hExt _ _ (hRM.2.1 _ _ (hBM.2.1 _ _ hE2.2.2))
          have hHdrPAll : ∀ blk, findBlock? f.blocks.toList hdrBid = some blk → blk.params.toList = hdrParams := by
            intro blk hB; rw [hHdrInF] at hB; injection hB with hEq; rw [← hEq]
          rcases compileStmts_entry_block numVars body bodyBid bodyParams hdrBid st8 hE2.1
              (by show bodyBid < st6.nextBid; rw [hBBid, hN6]; omega) hBFresh with ⟨bodyBlk, hBodyBlkRaw, hBodyBlkP⟩
          have hBodyInF := hExt _ _ (hRM.2.1 _ _ hBodyBlkRaw)
          rcases compileStmts_entry_block numVars rest exitBid exitParams contBid st9 hBM.1
              hXSt9Lt hXFresh with
            ⟨exitBlk, hExitBlkRaw, hExitBlkP⟩
          have hExitInF := hExt _ _ hExitBlkRaw
          have hBBound : ∀ r ∈ bodyParams, r < st8.nextVReg := fun r hr =>
            Nat.lt_of_lt_of_le (hFR2.2.2.2.2.1 r hr).2 hFR3.2.2.2.1
          have hXBound : ∀ r ∈ exitParams, r < st9.nextVReg := fun r hr =>
            Nat.lt_of_lt_of_le (hFR3.2.2.2.2.1 r hr).2 hBM.2.2.2.1
          have hExtBody : BlocksExtend st9.blocks f.blocks.toList := blocksExtend_trans hRM.2.1 hExt
          have hLoop : ∀ (m : Nat), m ≤ k →
              ∀ (envM : Nat → UInt64) (sM : SvmState) (irstH : IRState),
                (∀ i < numVars, irstH.vregs (hdrParams.getD i 0) = envM i) →
                irstH.mem = sM.mem →
                (match evalSolanaStmts sp.helpers (m + 1) envM (.whileLoop cond body :: rest) sM with
                 | .ok none _ => True
                 | .err code s' =>
                   ∃ irFuel,
                     evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel hdrBid irstH sM.toMeta =
                       .halted code s'.mem s'.toMeta
                 | .ok (some env') s' =>
                   ∀ (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
                     (∃ contBlk, findBlock? f.blocks.toList contBid = some contBlk) →
                     (∀ irstC,
                       (∀ i < numVars, irstC.vregs (contParams.getD i 0) = env' i) →
                       irstC.mem = s'.mem →
                       irstC.stackPtr = irstH.stackPtr →
                       irstC.rodataBase = irstH.rodataBase →
                       ∃ contFuel,
                         evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f contFuel contBid irstC s'.toMeta =
                           .halted rv mF eF) →
                     ∃ irFuel,
                       evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel hdrBid irstH sM.toMeta =
                         .halted rv mF eF) := by
            intro m
            induction m with
            | zero =>
              intro _ envM sM irstH _ _
              unfold evalSolanaStmts; dsimp only
              by_cases hC : (envM cond != 0) = true
              · simp [hC, evalSolanaStmts, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
              · have hCF : (envM cond != 0) = false := Bool.eq_false_iff.mpr hC
                simp [hCF, evalSolanaStmts, Pure.pure, SolanaM.pure]
            | succ m' ihM =>
              intro hmLe envM sM irstH hHEnv hHMem
              unfold evalSolanaStmts; dsimp only
              have hCondEqH : irstH.vregs (hdrParams.getD cond 0) = envM cond := hHEnv cond hCondLt
              by_cases hC : (envM cond != 0) = true
              · simp only [hC, ↓reduceIte, Bind.bind, SolanaM.bind]
                let irstB := bindBlockParams bodyBlk.params hdrParams.toArray irstH
                have hBindB := bindBlockParams_lookup irstH bodyBlk.params hdrParams.toArray
                  (by rw [← Array.length_toList, hBodyBlkP, hFR2.1]; simp [hdrParams, hFR1.1])
                  (by rw [hBodyBlkP]; exact hFR2.2.2.2.2.2)
                have hBEnv : ∀ i < numVars, irstB.vregs (bodyParams.getD i 0) = envM i := fun i hi => by
                  simpa [irstB, ← hBodyBlkP] using
                    bindBlockParams_env_match numVars bodyParams hdrParams irstH envM hFR2.1 hFR1.1 hFR2.2.2.2.2.2 hHEnv i hi
                have hIHB := ih (m' + 1) (by omega) numVars f body bodyBid bodyParams hdrBid hdrParams st8
                  envM sM irstB hBodyWf hE2.1 (by show bodyBid < st6.nextBid; rw [hBBid, hN6]; omega) hBFresh
                  hFR2.1 hFR2.2.2.2.2.2 hBBound hExtBody hHdrPAll hFR1.1 hFR1.2.2.2.2.2 hBEnv (by rw [hBindB.2.2.1, hHMem])
                have hStepB : ∀ (irFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
                    evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel bodyBid irstB sM.toMeta = .halted rv mF eF →
                    evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (irFuel + 1) hdrBid irstH sM.toMeta = .halted rv mF eF := by
                  intro irFuel rv mF eF hBRun
                  unfold evalIRProgBlocks; rw [hHdrInF]; dsimp only [blkH]
                  simp only [evalIRProgBlocks.evalIRProgStmts, evalIRTerm, hCondEqH, hC, ↓reduceIte, hBodyInF]
                  have hSz : (hdrParams.toArray.size == bodyBlk.params.size) = true := by
                    simp [hdrParams, hFR1.1, ← Array.length_toList, hBodyBlkP, bodyParams, hFR2.1]
                  simp only [hSz, ↓reduceIte]; exact hBRun
                cases hBRes : evalSolanaStmts sp.helpers (m' + 1) envM body sM with
                | err code s' =>
                  rw [hBRes] at hIHB
                  rcases hIHB with ⟨irF, hBRun⟩
                  exact ⟨irF + 1, hStepB irF code s'.mem s'.toMeta hBRun⟩
                | ok opt s1 =>
                  cases opt with
                  | none => simp [Pure.pure, SolanaM.pure]
                  | some env1 =>
                    dsimp only
                    rw [hBRes] at hIHB
                    cases hNext : evalSolanaStmts sp.helpers (m' + 1) env1 (.whileLoop cond body :: rest) s1 with
                    | ok opt2 s2 =>
                      cases opt2 with
                      | none => trivial
                      | some env2 =>
                        intro rv mF eF hContEx hContRun
                        rcases hIHB rv mF eF ⟨_, hHdrInF⟩ (fun irstH2 hH2E hH2M hH2Sp hH2Ro => by
                          have hRec := ihM (by omega) env1 s1 irstH2 hH2E hH2M
                          rw [hNext] at hRec
                          exact hRec rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                            hContRun irstC hCE hCM (by rw [hCSp, hH2Sp, hBindB.2.2.2.1]) (by rw [hCRo, hH2Ro, hBindB.2.2.2.2]))) with
                          ⟨irF, hBRun⟩
                        exact ⟨irF + 1, hStepB irF rv mF eF hBRun⟩
                    | err code s2 =>
                      rcases hIHB code s2.mem s2.toMeta ⟨_, hHdrInF⟩ (fun irstH2 hH2E hH2M _ _ => by
                        have hRec := ihM (by omega) env1 s1 irstH2 hH2E hH2M
                        rw [hNext] at hRec
                        exact hRec) with ⟨irF, hBRun⟩
                      exact ⟨irF + 1, hStepB irF code s2.mem s2.toMeta hBRun⟩
              · have hCF : (envM cond != 0) = false := Bool.eq_false_iff.mpr hC
                simp only [hCF, Bool.false_eq_true, ↓reduceIte]
                let irstX := bindBlockParams exitBlk.params hdrParams.toArray irstH
                have hBindX := bindBlockParams_lookup irstH exitBlk.params hdrParams.toArray
                  (by rw [← Array.length_toList, hExitBlkP, hFR3.1]; simp [hdrParams, hFR1.1])
                  (by rw [hExitBlkP]; exact hFR3.2.2.2.2.2)
                have hXEnv : ∀ i < numVars, irstX.vregs (exitParams.getD i 0) = envM i := fun i hi => by
                  simpa [irstX, ← hExitBlkP] using
                    bindBlockParams_env_match numVars exitParams hdrParams irstH envM hFR3.1 hFR1.1 hFR3.2.2.2.2.2 hHEnv i hi
                have hIHX := ih (m' + 1) (by omega) numVars f rest exitBid exitParams contBid contParams st9
                  envM sM irstX hRestWf hBM.1 hXSt9Lt hXFresh
                  hFR3.1 hFR3.2.2.2.2.2 hXBound hExt hContP hCpLen hCpNoDup hXEnv (by rw [hBindX.2.2.1, hHMem])
                have hStepX : ∀ (irFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
                    evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel exitBid irstX sM.toMeta = .halted rv mF eF →
                    evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (irFuel + 1) hdrBid irstH sM.toMeta = .halted rv mF eF := by
                  intro irFuel rv mF eF hXRun
                  unfold evalIRProgBlocks; rw [hHdrInF]; dsimp only [blkH]
                  simp only [evalIRProgBlocks.evalIRProgStmts, evalIRTerm,
                    hCondEqH, hCF, Bool.false_eq_true, ↓reduceIte, hExitInF]
                  have hSz : (hdrParams.toArray.size == exitBlk.params.size) = true := by
                    simp [hdrParams, hFR1.1, ← Array.length_toList, hExitBlkP, exitParams, hFR3.1]
                  simp only [hSz, ↓reduceIte]; exact hXRun
                cases hXRes : evalSolanaStmts sp.helpers (m' + 1) envM rest sM with
                | ok opt s' =>
                  cases opt with
                  | none => trivial
                  | some env' =>
                    rw [hXRes] at hIHX
                    intro rv mF eF hContEx hContRun
                    rcases hIHX rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                      hContRun irstC hCE hCM (by rw [hCSp, hBindX.2.2.2.1]) (by rw [hCRo, hBindX.2.2.2.2])) with
                      ⟨irF, hXRun⟩
                    exact ⟨irF + 1, hStepX irF rv mF eF hXRun⟩
                | err code s' =>
                  rw [hXRes] at hIHX
                  rcases hIHX with ⟨irF, hXRun⟩
                  exact ⟨irF + 1, hStepX irF code s'.mem s'.toMeta hXRun⟩
          let irstHdr0 := bindBlockParams hdrParams.toArray entryParams.toArray irst
          have hBindH0 := bindBlockParams_lookup irst hdrParams.toArray entryParams.toArray
            (by simp [hdrParams, hFR1.1, hEpLen]) (by simpa using hFR1.2.2.2.2.2)
          have hH0Env : ∀ i < numVars, irstHdr0.vregs (hdrParams.getD i 0) = env i :=
            bindBlockParams_env_match numVars hdrParams entryParams irst env hFR1.1 hEpLen hFR1.2.2.2.2.2 hEnv
          have hTop := hLoop k (Nat.le_refl k) env s irstHdr0 hH0Env (by rw [hBindH0.2.2.1, hMem])
          have hStepEntry : ∀ (irFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
              evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel hdrBid irstHdr0 s.toMeta = .halted rv mF eF →
              evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (irFuel + 1) entryBid irst s.toMeta = .halted rv mF eF := by
            intro irFuel rv mF eF hHRun
            unfold evalIRProgBlocks; rw [hEntryInF]; dsimp only [blkE]
            simp only [evalIRProgBlocks.evalIRProgStmts, evalIRTerm, hHdrInF]
            have hSz : (entryParams.toArray.size == blkH.params.size) = true := by
              simp [blkH, hdrParams, hEpLen, hFR1.1]
            simp only [hSz, ↓reduceIte]; exact hHRun
          cases hWRes : evalSolanaStmts sp.helpers (k + 1) env (.whileLoop cond body :: rest) s with
          | ok opt s' =>
            cases opt with
            | none => trivial
            | some env' =>
              rw [hWRes] at hTop
              intro rv mF eF hContEx hContRun
              rcases hTop rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                hContRun irstC hCE hCM (hCSp.trans hBindH0.2.2.2.1) (hCRo.trans hBindH0.2.2.2.2)) with ⟨irF, hHRun⟩
              exact ⟨irF + 1, hStepEntry irF rv mF eF hHRun⟩
          | err code s' =>
            rw [hWRes] at hTop
            rcases hTop with ⟨irF, hHRun⟩
            exact ⟨irF + 1, hStepEntry irF code s'.mem s'.toMeta hHRun⟩
        | syscall dst? sym args =>
          unfold SolanaStmt.wf at hStmtWf; simp only [Bool.and_eq_true] at hStmtWf
          rcases hStmtWf with ⟨⟨hDstWf, _⟩, hArgsWf⟩
          simp only [evalSolanaStmts, Bind.bind, SolanaM.bind, evalSolanaSyscall]
          have hPackEq : packArgs5 (args.map env) = evalCallArgs irst (args.map (fun i => entryParams.getD i 0)).toArray :=
            packArgs5_eq_evalCallArgs env numVars entryParams irst args hEnv hArgsWf
          cases hSys : solanaSyscallSem.call sym (packArgs5 (args.map env)) s.mem s.toMeta with
          | none => simp [Pure.pure, SolanaM.pure]
          | some sysRes =>
            rcases sysRes with ⟨rvSys, mem1, meta1⟩
            dsimp only
            unfold compileStmts at hExt; dsimp only at hExt
            let argRegs := (args.map (fun i => entryParams.getD i 0)).toArray
            let p1 := match dst? with | some _ => (some st.freshReg.1, st.freshReg.2) | none => (none, st)
            let rDst? : Option VReg := p1.1
            let st1 : BuildSt := p1.2
            have hBlk1 : st1.blocks = st.blocks := by cases dst? <;> rfl
            have hBid1 : st1.nextBid = st.nextBid := by cases dst? <;> rfl
            let midBid := st1.nextBid
            let st2 := st1.freshBid.2
            let midParams := (BuildSt.freshRegs numVars st2).1
            let st3 := (BuildSt.freshRegs numVars st2).2
            let nextArgs := match dst?, rDst? with | some d, some r => listSet entryParams d r | _, _ => entryParams
            have hFR := buildSt_freshRegs_spec numVars st2
            have hBlk3 : st3.blocks = st.blocks := hFR.2.1.trans hBlk1
            have hBid3 : st3.nextBid = st.nextBid + 1 := by
              have h1 : st3.nextBid = st2.nextBid := hFR.2.2.1
              have h2 : st2.nextBid = st1.nextBid + 1 := rfl; omega
            have hInv3 : BuildInv st3 :=
              ⟨fun b hb => by rw [hBlk3] at hb; rw [hBid3]; exact Nat.lt_succ_of_lt (hInv.1 b hb),
               by rw [hBlk3]; exact hInv.2⟩
            let blkE : Block := {
              id := entryBid, params := entryParams.toArray,
              stmts := #[.syscall rDst? sym argRegs],
              term := .jmp midBid nextArgs.toArray }
            have hE := emitBlock_meta st3 blkE
              hInv3 (by show entryBid < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_of_lt hEntryLt)
              (fun b hb => by rw [hBlk3] at hb; exact hEntryFresh b hb)
            let st4 := st3.emitBlock blkE
            have hMidFresh : ∀ b ∈ st4.blocks, b.id ≠ midBid := by
              intro b hb; simp only [st4, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
              rcases hb with hOld | rfl
              · rw [hBlk3] at hOld; have := hInv.1 b hOld; show b.id ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt this
              · show entryBid ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt hEntryLt
            have hRestMeta := compileStmts_meta numVars rest midBid midParams contBid st4
              hE.1 (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega) hMidFresh
            have hEntryInF := hExt _ _ (hRestMeta.2.1 _ _ hE.2.2)
            rcases compileStmts_entry_block numVars rest midBid midParams contBid st4 hE.1
                (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega) hMidFresh with
              ⟨midBlk, hMidBlkRaw, hMidBlkP⟩
            have hMidBlkInF := hExt _ _ hMidBlkRaw
            let s1 := SvmState.ofMemMeta mem1 meta1
            have hS1Meta : s1.toMeta = meta1 := SvmState.toMeta_ofMemMeta mem1 meta1
            let env1 := match dst? with | some d => updateEnv env d rvSys | none => env
            let irst1 := irst.setMem mem1
            let irst2 := match rDst? with | some r => irst1.setVReg r rvSys | none => irst1
            have hNextArgsLen : nextArgs.length = numVars := by
              cases dst? with
              | none => exact hEpLen
              | some d => simp [nextArgs, rDst?, p1, listSet_length, hEpLen]
            have hNextArgsEnv : ∀ i < numVars, irst2.vregs (nextArgs.getD i 0) = env1 i := by
              intro i hi
              cases dst? with
              | none => exact hEnv i hi
              | some d =>
                simp only [nextArgs, rDst?, p1, irst2, env1]
                rw [listSet_getD entryParams d st.freshReg.1 i (by omega)]
                unfold updateEnv
                by_cases hEq : (i == d) = true
                · simp only [hEq, ↓reduceIte, IRState.setVReg_same]
                · have hF : (i == d) = false := Bool.eq_false_iff.mpr hEq
                  simp only [hF, Bool.false_eq_true, ↓reduceIte]
                  have hMemEp : entryParams.getD i 0 ∈ entryParams := by
                    have hG : entryParams.getD i 0 = entryParams[i]'(by omega) := by simp [List.getD, show i < entryParams.length by omega]
                    rw [hG]; exact List.getElem_mem _
                  have hLtR : entryParams.getD i 0 < st.freshReg.1 := hEpBound _ hMemEp
                  rw [IRState.setVReg_ne _ st.freshReg.1 _ rvSys (Nat.ne_of_lt hLtR)]
                  exact hEnv i hi
            have hIrst2Mem : irst2.mem = mem1 := by cases dst? <;> rfl
            have hIrst2Sp : irst2.stackPtr = irst.stackPtr := by cases dst? <;> rfl
            have hIrst2Ro : irst2.rodataBase = irst.rodataBase := by cases dst? <;> rfl
            let irstMid := bindBlockParams midBlk.params nextArgs.toArray irst2
            have hBindMid := bindBlockParams_lookup irst2 midBlk.params nextArgs.toArray
              (by rw [← Array.length_toList, hMidBlkP, hFR.1]; simp [hNextArgsLen])
              (by rw [hMidBlkP]; exact hFR.2.2.2.2.2)
            have hMidEnv : ∀ i < numVars, irstMid.vregs (midParams.getD i 0) = env1 i := fun i hi => by
              simpa [irstMid, ← hMidBlkP] using
                bindBlockParams_env_match numVars midParams nextArgs irst2 env1
                  hFR.1 hNextArgsLen hFR.2.2.2.2.2 hNextArgsEnv i hi
            have hIH := ih k (Nat.lt_succ_self k) numVars f rest midBid midParams contBid contParams st4
              env1 s1 irstMid hRestWf hE.1
              (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega)
              hMidFresh hFR.1 hFR.2.2.2.2.2 (fun r hr => (hFR.2.2.2.2.1 r hr).2)
              hExt hContP hCpLen hCpNoDup hMidEnv (by rw [hBindMid.2.2.1, hIrst2Mem]; rfl)
            have hStepSys : ∀ (irFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
                evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel midBid irstMid s1.toMeta = .halted rv mF eF →
                evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (irFuel + 1) entryBid irst s.toMeta = .halted rv mF eF := by
              intro irFuel rv mF eF hMidRun
              unfold evalIRProgBlocks; rw [hEntryInF]; dsimp only [blkE]
              have hStm : evalIRProgBlocks.evalIRProgStmts (compileSolanaProg sp) solanaSyscallSem irFuel
                  [.syscall rDst? sym argRegs] irst s.toMeta = some (irst2, meta1) := by
                rw [evalIRProgStmts_cons_eq]
                simp only [argRegs, ← hPackEq, hMem, hSys, evalIRProgBlocks.evalIRProgStmts, irst2, irst1]
                rfl
              simp only [hStm, evalIRTerm, hMidBlkInF]
              have hSz : (nextArgs.toArray.size == midBlk.params.size) = true := by
                simp [hNextArgsLen, ← Array.length_toList, hMidBlkP, midParams, hFR.1]
              simp only [hSz, ↓reduceIte]; rw [← hS1Meta]; exact hMidRun
            cases hRes : evalSolanaStmts sp.helpers k env1 rest s1 with
            | ok opt s' =>
              cases opt with
              | none => trivial
              | some env' =>
                rw [hRes] at hIH
                intro rv mF eF hContEx hContRun
                rcases hIH rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                  hContRun irstC hCE hCM (by rw [hCSp, hBindMid.2.2.2.1, hIrst2Sp])
                    (by rw [hCRo, hBindMid.2.2.2.2, hIrst2Ro])) with ⟨irF, hMidRun⟩
                exact ⟨irF + 1, hStepSys irF rv mF eF hMidRun⟩
            | err code s' =>
              rw [hRes] at hIH
              rcases hIH with ⟨irF, hMidRun⟩
              exact ⟨irF + 1, hStepSys irF code s'.mem s'.toMeta hMidRun⟩
        | call dst? fnLabel args =>
          unfold SolanaStmt.wf at hStmtWf; simp only [Bool.and_eq_true] at hStmtWf
          rcases hStmtWf with ⟨⟨hDstWf, _⟩, hArgsWf⟩
          simp only [evalSolanaStmts]
          cases hFind : findSolanaHelper? sp.helpers fnLabel with
          | none => simp [Pure.pure, SolanaM.pure]
          | some hf =>
            dsimp only
            by_cases hArity : (args.length == hf.numParams) = true
            · simp only [hArity, ↓reduceIte]
              have hArityEq : args.length = hf.numParams := eq_of_beq hArity
              have hHfMem : hf ∈ sp.helpers := List.mem_of_find?_eq_some hFind
              have hHfWf : hf.wf = true := List.all_eq_true.mp hHelpersWf hf hHfMem
              have hFindIR : findHelper? (compileSolanaProg sp).helpers.toList fnLabel = some (compileSolanaFunc hf false) := by
                simp only [compileSolanaProg, List.toList_toArray, findHelper_map_compileSolanaFunc, hFind, Option.map_some]
              have hHfParamsSize : (compileSolanaFunc hf false).params.size = hf.numParams := by
                simp only [compileSolanaFunc, List.size_toArray]
                exact (buildSt_freshRegs_spec hf.numParams { blocks := [], nextBid := 1, nextVReg := 0 }).1
              have hArgsMapEq : (args.map (fun i => entryParams.getD i 0)).map irst.vregs = args.map env :=
                map_args_vregs_eq env numVars entryParams irst args hEnv hArgsWf
              unfold compileStmts at hExt; dsimp only at hExt
              let argRegs := (args.map (fun i => entryParams.getD i 0)).toArray
              let p1 := match dst? with | some _ => (some st.freshReg.1, st.freshReg.2) | none => (none, st)
              let rDst? : Option VReg := p1.1
              let st1 : BuildSt := p1.2
              have hBlk1 : st1.blocks = st.blocks := by cases dst? <;> rfl
              have hBid1 : st1.nextBid = st.nextBid := by cases dst? <;> rfl
              let midBid := st1.nextBid
              let st2 := st1.freshBid.2
              let midParams := (BuildSt.freshRegs numVars st2).1
              let st3 := (BuildSt.freshRegs numVars st2).2
              let nextArgs := match dst?, rDst? with | some d, some r => listSet entryParams d r | _, _ => entryParams
              have hFR := buildSt_freshRegs_spec numVars st2
              have hBlk3 : st3.blocks = st.blocks := hFR.2.1.trans hBlk1
              have hBid3 : st3.nextBid = st.nextBid + 1 := by
                have h1 : st3.nextBid = st2.nextBid := hFR.2.2.1
                have h2 : st2.nextBid = st1.nextBid + 1 := rfl; omega
              have hInv3 : BuildInv st3 :=
                ⟨fun b hb => by rw [hBlk3] at hb; rw [hBid3]; exact Nat.lt_succ_of_lt (hInv.1 b hb),
                 by rw [hBlk3]; exact hInv.2⟩
              let blkE : Block :=
                { id := entryBid, params := entryParams.toArray,
                  stmts := #[.call rDst? fnLabel argRegs],
                  term := .jmp midBid nextArgs.toArray }
              have hE := emitBlock_meta st3 blkE
                hInv3 (by show entryBid < st3.nextBid; rw [hBid3]; exact Nat.lt_succ_of_lt hEntryLt)
                (fun b hb => by rw [hBlk3] at hb; exact hEntryFresh b hb)
              let st4 := st3.emitBlock blkE
              have hMidFresh : ∀ b ∈ st4.blocks, b.id ≠ midBid := by
                intro b hb; simp only [st4, blkE, BuildSt.emitBlock, List.mem_append, List.mem_singleton] at hb
                rcases hb with hOld | rfl
                · rw [hBlk3] at hOld; have := hInv.1 b hOld; show b.id ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt this
                · show entryBid ≠ st1.nextBid; rw [hBid1]; exact Nat.ne_of_lt hEntryLt
              have hRestMeta := compileStmts_meta numVars rest midBid midParams contBid st4
                hE.1 (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega) hMidFresh
              have hEntryInF := hExt _ _ (hRestMeta.2.1 _ _ hE.2.2)
              rcases compileStmts_entry_block numVars rest midBid midParams contBid st4 hE.1
                  (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega) hMidFresh with
                ⟨midBlk, hMidBlkRaw, hMidBlkP⟩
              have hMidBlkInF := hExt _ _ hMidBlkRaw
              have hRunHf : ∀ rvC s1,
                  evalSolanaFunc sp.helpers k hf (args.map env) s = some (rvC, s1) →
                  ∃ callFuel,
                    evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem (compileSolanaFunc hf false) callFuel 0
                      (initFuncIRState (compileSolanaFunc hf false) (args.map env) s.mem (irst.stackPtr + 4096)
                        irst.rodataBase irst.rodataBytes) s.toMeta =
                      .halted rvC s1.mem s1.toMeta := by
                have hHfBodyWf : hf.body.all (SolanaStmt.wf hf.numVars) = true := by
                  simp only [SolanaFunc.wf, Bool.and_eq_true] at hHfWf; exact hHfWf.2
                exact compileSolanaFunc_from_body sp hf false k (args.map env) s (irst.stackPtr + 4096) irst.rodataBase
                  hHfWf (by simp [hArityEq]) (fun irstB hI hL hF hPL hPND hPB hEx hCP hCPL hCPND hEn hM =>
                    ih k (Nat.lt_succ_self k) hf.numVars (compileSolanaFunc hf false) hf.body _ _ _ _ _
                      (initLocalEnv hf.numParams (args.map env)) s irstB
                      hHfBodyWf hI hL hF hPL hPND hPB hEx hCP hCPL hCPND hEn hM)
              have hContinue : ∀ (rvC : UInt64) (s1 : SvmState),
                  (∃ callFuel,
                    evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem (compileSolanaFunc hf false) callFuel 0
                      (initFuncIRState (compileSolanaFunc hf false) (args.map env) s.mem (irst.stackPtr + 4096)
                        irst.rodataBase irst.rodataBytes) s.toMeta =
                      .halted rvC s1.mem s1.toMeta) →
                  (match evalSolanaStmts sp.helpers k
                    (Option.casesOn dst? env (fun d => updateEnv env d rvC)) rest s1 with
                   | .ok none _ => True
                   | .err code s' =>
                     ∃ irFuel,
                       evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel entryBid irst s.toMeta =
                         .halted code s'.mem s'.toMeta
                   | .ok (some env') s' =>
                     ∀ (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
                       (∃ contBlk, findBlock? f.blocks.toList contBid = some contBlk) →
                       (∀ irstC,
                         (∀ i < numVars, irstC.vregs (contParams.getD i 0) = env' i) →
                         irstC.mem = s'.mem →
                         irstC.stackPtr = irst.stackPtr →
                         irstC.rodataBase = irst.rodataBase →
                         ∃ contFuel,
                           evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f contFuel contBid irstC s'.toMeta =
                             .halted rv mF eF) →
                       ∃ irFuel,
                         evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f irFuel entryBid irst s.toMeta =
                           .halted rv mF eF) := by
                intro rvC s1 ⟨callFuel, hCallEval⟩
                let env1 : Nat → UInt64 := Option.casesOn dst? env (fun d => updateEnv env d rvC)
                let irst1 := irst.setMem s1.mem
                let irst2 := match rDst? with | some r => irst1.setVReg r rvC | none => irst1
                have hNextArgsLen : nextArgs.length = numVars := by
                  cases dst? with
                  | none => exact hEpLen
                  | some d => simp [nextArgs, rDst?, p1, listSet_length, hEpLen]
                have hNextArgsEnv : ∀ i < numVars, irst2.vregs (nextArgs.getD i 0) = env1 i := by
                  intro i hi
                  cases dst? with
                  | none => exact hEnv i hi
                  | some d =>
                    simp only [nextArgs, rDst?, p1, irst2, env1]
                    rw [listSet_getD entryParams d st.freshReg.1 i (by omega)]
                    unfold updateEnv
                    by_cases hEq : (i == d) = true
                    · simp only [hEq, ↓reduceIte, IRState.setVReg_same]
                    · have hF : (i == d) = false := Bool.eq_false_iff.mpr hEq
                      simp only [hF, Bool.false_eq_true, ↓reduceIte]
                      have hMemEp : entryParams.getD i 0 ∈ entryParams := by
                        have hG : entryParams.getD i 0 = entryParams[i]'(by omega) := by simp [List.getD, show i < entryParams.length by omega]
                        rw [hG]; exact List.getElem_mem _
                      have hLtR : entryParams.getD i 0 < st.freshReg.1 := hEpBound _ hMemEp
                      rw [IRState.setVReg_ne _ st.freshReg.1 _ rvC (Nat.ne_of_lt hLtR)]
                      exact hEnv i hi
                have hIrst2Mem : irst2.mem = s1.mem := by cases dst? <;> rfl
                have hIrst2Sp : irst2.stackPtr = irst.stackPtr := by cases dst? <;> rfl
                have hIrst2Ro : irst2.rodataBase = irst.rodataBase := by cases dst? <;> rfl
                let irstMid := bindBlockParams midBlk.params nextArgs.toArray irst2
                have hBindMid := bindBlockParams_lookup irst2 midBlk.params nextArgs.toArray
                  (by rw [← Array.length_toList, hMidBlkP, hFR.1]; simp [hNextArgsLen])
                  (by rw [hMidBlkP]; exact hFR.2.2.2.2.2)
                have hMidEnv : ∀ i < numVars, irstMid.vregs (midParams.getD i 0) = env1 i := fun i hi => by
                  simpa [irstMid, ← hMidBlkP] using
                    bindBlockParams_env_match numVars midParams nextArgs irst2 env1
                      hFR.1 hNextArgsLen hFR.2.2.2.2.2 hNextArgsEnv i hi
                have hIH := ih k (Nat.lt_succ_self k) numVars f rest midBid midParams contBid contParams st4
                  env1 s1 irstMid hRestWf hE.1
                  (by show st1.nextBid < st3.nextBid; rw [hBid1, hBid3]; omega)
                  hMidFresh hFR.1 hFR.2.2.2.2.2 (fun r hr => (hFR.2.2.2.2.1 r hr).2)
                  hExt hContP hCpLen hCpNoDup hMidEnv (by rw [hBindMid.2.2.1, hIrst2Mem])
                have hStepCall : ∀ (restFuel : Nat) (rv : UInt64) (mF : UInt64 → UInt8) (eF : SvmMeta),
                    evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f restFuel midBid irstMid s1.toMeta = .halted rv mF eF →
                    evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem f (max callFuel restFuel + 1) entryBid irst s.toMeta = .halted rv mF eF := by
                  intro restFuel rv mF eF hMidRun
                  let maxF := max callFuel restFuel
                  have hCallMono := (evalIRProgBlocks_fuel_mono (compileSolanaProg sp) solanaSyscallSem callFuel maxF (Nat.le_max_left _ _)).1
                    (compileSolanaFunc hf false) 0 _ s.toMeta rvC s1.mem s1.toMeta hCallEval
                  have hRestMono := (evalIRProgBlocks_fuel_mono (compileSolanaProg sp) solanaSyscallSem restFuel maxF (Nat.le_max_right _ _)).1
                    f midBid irstMid s1.toMeta rv mF eF hMidRun
                  unfold evalIRProgBlocks; rw [hEntryInF]; dsimp only
                  have hArSz : (argRegs.size == (compileSolanaFunc hf false).params.size) = true := by
                    simp [argRegs, hHfParamsSize, hArityEq]
                  have hStm : evalIRProgBlocks.evalIRProgStmts (compileSolanaProg sp) solanaSyscallSem maxF
                      [.call rDst? fnLabel argRegs] irst s.toMeta = some (irst2, s1.toMeta) := by
                    rw [evalIRProgStmts_cons_eq]
                    simp only [hFindIR, hArSz, ↓reduceIte, argRegs, hArgsMapEq, hMem,
                      hCallMono, evalIRProgBlocks.evalIRProgStmts, irst2, irst1]
                    rfl
                  rw [show blkE.stmts.toList = [.call rDst? fnLabel argRegs] from rfl, hStm]
                  dsimp only [blkE]
                  simp only [evalIRTerm, hMidBlkInF]
                  have hSz : (nextArgs.toArray.size == midBlk.params.size) = true := by
                    simp [hNextArgsLen, ← Array.length_toList, hMidBlkP, midParams, hFR.1]
                  simp only [hSz, ↓reduceIte]; exact hRestMono
                cases hRes : evalSolanaStmts sp.helpers k env1 rest s1 with
                | ok opt s' =>
                  cases opt with
                  | none => trivial
                  | some env' =>
                    rw [hRes] at hIH
                    intro rv mF eF hContEx hContRun
                    rcases hIH rv mF eF hContEx (fun irstC hCE hCM hCSp hCRo =>
                      hContRun irstC hCE hCM (by rw [hCSp, hBindMid.2.2.2.1, hIrst2Sp])
                        (by rw [hCRo, hBindMid.2.2.2.2, hIrst2Ro])) with ⟨irF, hMidRun⟩
                    exact ⟨max callFuel irF + 1, hStepCall irF rv mF eF hMidRun⟩
                | err code s' =>
                  rw [hRes] at hIH
                  rcases hIH with ⟨irF, hMidRun⟩
                  exact ⟨max callFuel irF + 1, hStepCall irF code s'.mem s'.toMeta hMidRun⟩
              cases hCallee : evalSolanaStmts sp.helpers k (initLocalEnv hf.numParams (args.map env)) hf.body s with
              | ok opt s1 =>
                cases opt with
                | none => trivial
                | some cEnv =>
                  dsimp only
                  have hEqEnv : (match dst? with | some d => updateEnv env d (cEnv hf.retVar) | none => env) =
                      Option.casesOn dst? env (fun d => updateEnv env d (cEnv hf.retVar)) := by cases dst? <;> rfl
                  rw [hEqEnv]
                  exact hContinue (cEnv hf.retVar) s1 (hRunHf (cEnv hf.retVar) s1 (by unfold evalSolanaFunc; rw [hCallee]))
              | err code s1 =>
                dsimp only
                have hEqEnv : (match dst? with | some d => updateEnv env d code | none => env) =
                    Option.casesOn dst? env (fun d => updateEnv env d code) := by cases dst? <;> rfl
                rw [hEqEnv]
                exact hContinue code s1 (hRunHf code s1 (by unfold evalSolanaFunc; rw [hCallee]))
            · have hAF : (args.length == hf.numParams) = false := Bool.eq_false_iff.mpr hArity
              simp [hAF, Pure.pure, SolanaM.pure]

/-- Soundness of compiling ANY well-formed `SolanaFunc` inside `sp`! -/
theorem compileSolanaFunc_sound (sp : SolanaProg) (fn : SolanaFunc) (isEntry : Bool := true)
    (evalFuel : Nat) (argVals : List UInt64) (s0 : SvmState) (stackPtr rodataBase : UInt64)
    {rodataBytes : ByteArray}
    (hHelpersWf : sp.helpers.all SolanaFunc.wf = true)
    (hFnWf : fn.wf = true)
    (hArgLen : argVals.length = fn.numParams)
    (rv : UInt64) (s1 : SvmState)
    (hEval : evalSolanaFunc sp.helpers evalFuel fn argVals s0 = some (rv, s1)) :
    ∃ irFuel,
      evalIRProgBlocks (compileSolanaProg sp) solanaSyscallSem (compileSolanaFunc fn isEntry)
        irFuel 0 (initFuncIRState (compileSolanaFunc fn isEntry) argVals s0.mem stackPtr rodataBase
          rodataBytes) s0.toMeta =
        .halted rv s1.mem s1.toMeta := by
  have hBodyWf : fn.body.all (SolanaStmt.wf fn.numVars) = true := by
    simp only [SolanaFunc.wf, Bool.and_eq_true] at hFnWf; exact hFnWf.2
  exact compileSolanaFunc_from_body sp fn isEntry evalFuel argVals s0 stackPtr rodataBase hFnWf hArgLen
    (fun irstB hI hL hF hPL hPND hPB hEx hCP hCPL hCPND hEn hM =>
      compileStmts_sound sp hHelpersWf evalFuel fn.numVars (compileSolanaFunc fn isEntry) fn.body _ _ _ _ _
        (initLocalEnv fn.numParams argVals) s0 irstB
        hBodyWf hI hL hF hPL hPND hPB hEx hCP hCPL hCPND hEn hM)
    rv s1 hEval

/-- **HEADLINE FRONTEND SOUNDNESS THEOREM (`compileSolanaProg_refines_evalIRProg`)**:
    For ANY well-formed multi-function `SolanaProg` `sp` (supporting pure arithmetic/comparisons,
    memory `load`/`store` across `b1/b2/b4/b8`, `require`/`fail` error exits, nested `ifElse`,
    `whileLoop`, Solana `syscall`/CPIs updating `SvmMeta`, and internal `call`s to helper functions):
    ANY terminating `SolanaM` execution `evalSolanaProg sp evalFuel inputPtr s0 = some (rv, s1)`
    is **mathematically guaranteed** to refine `evalIRProg (compileSolanaProg sp) solanaSyscallSem`
    with bit-exact return value `rv`, byte memory `s1.mem`, and host metadata `s1.toMeta`! -/
theorem compileSolanaProg_refines_evalIRProg (sp : SolanaProg) (evalFuel : Nat)
    (inputPtr stackPtr rodataBase : UInt64) (s0 s1 : SvmState) (rv : UInt64)
    (hWf : sp.wf = true)
    (hEval : evalSolanaProg sp evalFuel inputPtr s0 = some (rv, s1)) :
    ∃ irFuel,
      evalIRProg (compileSolanaProg sp) solanaSyscallSem irFuel
        inputPtr s0.mem stackPtr rodataBase s0.toMeta =
        .halted rv s1.mem s1.toMeta := by
  simp only [SolanaProg.wf, Bool.and_eq_true, beq_iff_eq] at hWf
  rcases hWf with ⟨⟨hEntryWf, hEntryParams⟩, hHelpersWf⟩
  exact compileSolanaFunc_sound sp sp.entry true evalFuel [inputPtr] s0 stackPtr rodataBase
    hHelpersWf hEntryWf (by simp [hEntryParams]) rv s1 hEval

/-! ## 7. Fuel Monotonicity & Multi-Handler Opcode Dispatch Combinator (`SolanaStmt.dispatch`) -/

/-- Fuel monotonicity for `evalSolanaStmts`: any non-`none` terminating execution
    (`.ok (some env') s'` or `.err code s'`) continues to produce the exact same result
    under any larger fuel bound `f2 ≥ f1`. -/
theorem evalSolanaStmts_fuel_mono (helpers : List SolanaFunc) :
    ∀ {f1 f2 : Nat} {env : Nat → UInt64} {stmts : List SolanaStmt} {s : SvmState},
      f1 ≤ f2 →
      (∀ env' s', evalSolanaStmts helpers f1 env stmts s = .ok (some env') s' →
        evalSolanaStmts helpers f2 env stmts s = .ok (some env') s') ∧
      (∀ code s', evalSolanaStmts helpers f1 env stmts s = .err code s' →
        evalSolanaStmts helpers f2 env stmts s = .err code s')
  | 0, _, _, _, _, _ =>
    ⟨fun _ _ h => by simp [evalSolanaStmts, Pure.pure, SolanaM.pure] at h,
     fun _ _ h => by simp [evalSolanaStmts, Pure.pure, SolanaM.pure] at h⟩
  | f1 + 1, f2, env, stmts, s, hLe => by
    obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
    have hLe' : f1 ≤ f2' := by omega
    have hLift : ∀ {env1 : Nat → UInt64} {ss : List SolanaStmt} {s1 : SvmState}
        {res : SvmStep (Option (Nat → UInt64))},
        (∀ s0, res ≠ .ok none s0) →
        evalSolanaStmts helpers f1 env1 ss s1 = res →
        evalSolanaStmts helpers f2' env1 ss s1 = res := by
      intro env1 ss s1 res hNe hEq
      have ih := evalSolanaStmts_fuel_mono helpers (f1 := f1) (f2 := f2') (env := env1) (stmts := ss) (s := s1) hLe'
      cases res with
      | ok opt s' =>
        cases opt with
        | none => exact absurd rfl (hNe s')
        | some e' => exact ih.1 e' s' hEq
      | err c s' => exact ih.2 c s' hEq
    suffices hBoth : ∀ res, (∀ s0, res ≠ .ok none s0) →
        evalSolanaStmts helpers (f1 + 1) env stmts s = res →
        evalSolanaStmts helpers (f2' + 1) env stmts s = res by
      exact ⟨fun e' s' h => hBoth _ (fun _ hC => by cases hC) h,
             fun c s' h => hBoth _ (fun _ hC => by cases hC) h⟩
    intro res hNe hEq
    cases stmts with
    | nil =>
      simpa [evalSolanaStmts, Pure.pure, SolanaM.pure] using hEq
    | cons stmt rest =>
      cases stmt with
      | assign dst e =>
        unfold evalSolanaStmts at hEq ⊢
        dsimp only at hEq ⊢
        cases hE : e.eval env with
        | none =>
          rw [hE] at hEq
          exact absurd hEq.symm (hNe s)
        | some v =>
          rw [hE] at hEq
          exact hLift hNe hEq
      | load sz dst base off =>
        unfold evalSolanaStmts at hEq ⊢
        simp only [Bind.bind, SolanaM.bind] at hEq ⊢
        cases hL : solanaLoad sz (env base + signExt16 off) s with
        | ok v s1 =>
          rw [hL] at hEq; exact hLift hNe hEq
        | err c s1 =>
          rw [hL] at hEq; exact hEq
      | store sz base off val =>
        unfold evalSolanaStmts at hEq ⊢
        simp only [Bind.bind, SolanaM.bind] at hEq ⊢
        cases hS : solanaStore sz (env base + signExt16 off) (env val) s with
        | ok u s1 =>
          rw [hS] at hEq; exact hLift hNe hEq
        | err c s1 =>
          rw [hS] at hEq; exact hEq
      | require cond errCode =>
        unfold evalSolanaStmts at hEq ⊢
        simp only [Bind.bind, SolanaM.bind, SolanaM.require] at hEq ⊢
        by_cases hC : (env cond != 0) = true
        · simp only [hC, ↓reduceIte, SolanaM.pure] at hEq ⊢
          exact hLift hNe hEq
        · simp only [hC, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hEq ⊢
          exact hEq
      | fail errCode =>
        simpa [evalSolanaStmts] using hEq
      | ifElse cond tBody eBody =>
        unfold evalSolanaStmts at hEq ⊢
        simp only [Bind.bind, SolanaM.bind] at hEq ⊢
        cases hB : evalSolanaStmts helpers f1 env (if (env cond != 0) = true then tBody else eBody) s with
        | err c s1 =>
          rw [hB] at hEq
          have hB2 := (evalSolanaStmts_fuel_mono helpers hLe').2 c s1 hB
          rw [hB2]; exact hEq
        | ok opt s1 =>
          cases opt with
          | none =>
            rw [hB] at hEq
            exact absurd hEq.symm (hNe s1)
          | some env1 =>
            rw [hB] at hEq
            have hB2 := (evalSolanaStmts_fuel_mono helpers hLe').1 env1 s1 hB
            rw [hB2]
            exact hLift hNe hEq
      | whileLoop cond body =>
        unfold evalSolanaStmts at hEq ⊢
        dsimp only at hEq ⊢
        by_cases hC : (env cond != 0) = true
        · simp only [hC, ↓reduceIte, Bind.bind, SolanaM.bind] at hEq ⊢
          cases hB : evalSolanaStmts helpers f1 env body s with
          | err c s1 =>
            rw [hB] at hEq
            have hB2 := (evalSolanaStmts_fuel_mono helpers hLe').2 c s1 hB
            rw [hB2]; exact hEq
          | ok opt s1 =>
            cases opt with
            | none =>
              rw [hB] at hEq
              exact absurd hEq.symm (hNe s1)
            | some env1 =>
              rw [hB] at hEq
              have hB2 := (evalSolanaStmts_fuel_mono helpers hLe').1 env1 s1 hB
              rw [hB2]
              exact hLift hNe hEq
        · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
          exact hLift hNe hEq
      | syscall dst? sym args =>
        unfold evalSolanaStmts at hEq ⊢
        simp only [Bind.bind, SolanaM.bind] at hEq ⊢
        cases hSys : evalSolanaSyscall sym (packArgs5 (args.map env)) s with
        | err c s1 =>
          rw [hSys] at hEq; exact hEq
        | ok opt s1 =>
          cases opt with
          | none =>
            rw [hSys] at hEq
            exact absurd hEq.symm (hNe s1)
          | some rv =>
            rw [hSys] at hEq
            exact hLift hNe hEq
      | call dst? fnLabel args =>
        unfold evalSolanaStmts at hEq ⊢
        dsimp only at hEq ⊢
        cases hFind : findSolanaHelper? helpers fnLabel with
        | none =>
          rw [hFind] at hEq
          exact absurd hEq.symm (hNe s)
        | some hf =>
          rw [hFind] at hEq; dsimp only at hEq ⊢
          by_cases hAr : (args.length == hf.numParams) = true
          · simp only [hAr, ↓reduceIte] at hEq ⊢
            cases hCallee : evalSolanaStmts helpers f1 (initLocalEnv hf.numParams (args.map env)) hf.body s with
            | ok opt s1 =>
              cases opt with
              | none =>
                rw [hCallee] at hEq
                exact absurd hEq.symm (hNe s1)
              | some cEnv =>
                rw [hCallee] at hEq
                have hC2 := (evalSolanaStmts_fuel_mono helpers hLe').1 cEnv s1 hCallee
                rw [hC2]
                exact hLift hNe hEq
            | err code s1 =>
              rw [hCallee] at hEq
              have hC2 := (evalSolanaStmts_fuel_mono helpers hLe').2 code s1 hCallee
              rw [hC2]
              exact hLift hNe hEq
          · simp only [hAr, Bool.false_eq_true, ↓reduceIte] at hEq
            exact absurd hEq.symm (hNe s)

/-- Multi-handler opcode dispatch combinator: tests `tagVar == tag` across `branches` in order,
    executing the first matching handler or returning `.err defaultErr`. -/
def SolanaStmt.dispatch (tagVar tmpVar : Nat) :
    List (UInt64 × List SolanaStmt) → UInt64 → List SolanaStmt
  | [], defaultErr => [.fail defaultErr]
  | (tag, handler) :: rest, defaultErr =>
    [ .assign tmpVar (.cmp .eq (.var tagVar) (.const tag)),
      .ifElse tmpVar handler (SolanaStmt.dispatch tagVar tmpVar rest defaultErr) ]

/-- Well-formedness of `SolanaStmt.dispatch`: holds whenever `tagVar, tmpVar < numVars` and
    every branch handler is well-formed. -/
theorem SolanaStmt.dispatch_wf (numVars tagVar tmpVar : Nat)
    (branches : List (UInt64 × List SolanaStmt)) (defaultErr : UInt64)
    (hTag : tagVar < numVars) (hTmp : tmpVar < numVars)
    (hBranches : ∀ b ∈ branches, b.2.all (SolanaStmt.wf numVars) = true) :
    (SolanaStmt.dispatch tagVar tmpVar branches defaultErr).all (SolanaStmt.wf numVars) = true := by
  induction branches with
  | nil =>
    simp [SolanaStmt.dispatch, SolanaStmt.wf]
  | cons hd tl ih =>
    rcases hd with ⟨tag, handler⟩
    have hH : handler.all (SolanaStmt.wf numVars) = true :=
      hBranches (tag, handler) (List.mem_cons_self ..)
    have hTl : (SolanaStmt.dispatch tagVar tmpVar tl defaultErr).all (SolanaStmt.wf numVars) = true :=
      ih (fun b hb => hBranches b (List.mem_cons_of_mem _ hb))
    simp [SolanaStmt.dispatch, SolanaStmt.wf, SolanaExpr.wf, hTag, hTmp, hH, hTl]

private theorem updateEnv_overwrite_same (env : Nat → UInt64) (idx : Nat) (v1 v2 : UInt64) :
    updateEnv (updateEnv env idx v1) idx v2 = updateEnv env idx v2 := by
  funext i
  unfold updateEnv
  by_cases h : (i == idx) = true <;> simp [h]

/-- Exact compositional evaluation of `SolanaStmt.dispatch` on a matching opcode branch:
    if `branches.find? (fun b => b.1 == env tagVar) = some (tag, handler)` and `handler`
    terminates in `handlerFuel` steps from `updateEnv env tmpVar 1`, then `SolanaStmt.dispatch`
    terminates in `handlerFuel + 2 * branches.length + 2` steps with the exact same outcome! -/
theorem evalSolanaStmts_dispatch_hit (helpers : List SolanaFunc) (tagVar tmpVar : Nat)
    (hNe : tmpVar ≠ tagVar) (defaultErr : UInt64) :
    ∀ (branches : List (UInt64 × List SolanaStmt)) (handlerFuel : Nat)
      (env : Nat → UInt64) (s : SvmState) (tag : UInt64) (handler : List SolanaStmt),
      branches.find? (fun b => b.1 == env tagVar) = some (tag, handler) →
      (∀ env' s',
        evalSolanaStmts helpers handlerFuel (updateEnv env tmpVar 1) handler s = .ok (some env') s' →
        evalSolanaStmts helpers (handlerFuel + 2 * branches.length + 2) env
          (SolanaStmt.dispatch tagVar tmpVar branches defaultErr) s = .ok (some env') s') ∧
      (∀ code s',
        evalSolanaStmts helpers handlerFuel (updateEnv env tmpVar 1) handler s = .err code s' →
        evalSolanaStmts helpers (handlerFuel + 2 * branches.length + 2) env
          (SolanaStmt.dispatch tagVar tmpVar branches defaultErr) s = .err code s')
  | [], _, _, _, _, _, hFind => by cases hFind
  | (bTag, bHandler) :: rest, handlerFuel, env, s, tag, handler, hFind => by
    simp only [List.find?_cons] at hFind
    have hFuelEq : handlerFuel + 2 * ((bTag, bHandler) :: rest).length + 2 =
        (handlerFuel + 2 * rest.length + 2) + 1 + 1 := by simp; omega
    by_cases hHit : (bTag == env tagVar) = true
    · rw [hHit] at hFind; injection hFind with hPair
      have hTagEq : bTag = tag := congrArg Prod.fst hPair
      have hHandlerEq : bHandler = handler := congrArg Prod.snd hPair
      subst hTagEq; subst hHandlerEq
      have hEqU : (env tagVar == bTag) = true := by
        rw [beq_iff_eq] at hHit ⊢; exact hHit.symm
      have hCmp : CmpOp.eq.evalU64 (env tagVar) bTag = true := by
        simp [CmpOp.evalU64, eq_of_beq hEqU]
      have hLe : handlerFuel ≤ handlerFuel + 2 * rest.length + 2 := by omega
      constructor
      · intro env' s' hRun
        rw [hFuelEq]; unfold SolanaStmt.dispatch
        conv => lhs; unfold evalSolanaStmts
        simp only [SolanaExpr.eval, hCmp, ↓reduceIte]
        conv => lhs; unfold evalSolanaStmts
        have hTmp1 : (updateEnv env tmpVar 1 tmpVar != 0) = true := by simp [updateEnv]
        simp only [Bind.bind, SolanaM.bind, hTmp1, ↓reduceIte]
        have hRun2 := (evalSolanaStmts_fuel_mono helpers hLe).1 env' s' hRun
        rw [hRun2]
        have hPos : ∃ k, handlerFuel + 2 * rest.length + 2 = k + 1 := ⟨handlerFuel + 2 * rest.length + 1, by omega⟩
        rcases hPos with ⟨k, hk⟩
        rw [hk]; simp [evalSolanaStmts, Pure.pure, SolanaM.pure]
      · intro code s' hRun
        rw [hFuelEq]; unfold SolanaStmt.dispatch
        conv => lhs; unfold evalSolanaStmts
        simp only [SolanaExpr.eval, hCmp, ↓reduceIte]
        conv => lhs; unfold evalSolanaStmts
        have hTmp1 : (updateEnv env tmpVar 1 tmpVar != 0) = true := by simp [updateEnv]
        simp only [Bind.bind, SolanaM.bind, hTmp1, ↓reduceIte]
        have hRun2 := (evalSolanaStmts_fuel_mono helpers hLe).2 code s' hRun
        rw [hRun2]
    · have hMiss : (bTag == env tagVar) = false := Bool.eq_false_iff.mpr hHit
      rw [hMiss] at hFind
      have hNeVal : env tagVar ≠ bTag := fun h => hHit (beq_iff_eq.mpr h.symm)
      have hCmpF : CmpOp.eq.evalU64 (env tagVar) bTag = false := by
        simp [CmpOp.evalU64, hNeVal]
      have hTagPres : updateEnv env tmpVar 0 tagVar = env tagVar := by
        simp [updateEnv, beq_false_of_ne hNe.symm]
      have hFind0 : rest.find? (fun b => b.1 == updateEnv env tmpVar 0 tagVar) = some (tag, handler) := by
        rw [hTagPres]; exact hFind
      have ih := evalSolanaStmts_dispatch_hit helpers tagVar tmpVar hNe defaultErr
        rest handlerFuel (updateEnv env tmpVar 0) s tag handler hFind0
      have hUpd : updateEnv (updateEnv env tmpVar 0) tmpVar 1 = updateEnv env tmpVar 1 :=
        updateEnv_overwrite_same env tmpVar 0 1
      have hTmp0 : (updateEnv env tmpVar 0 tmpVar != 0) = false := by simp [updateEnv]
      constructor
      · intro env' s' hRun
        rw [hFuelEq]; unfold SolanaStmt.dispatch
        conv => lhs; unfold evalSolanaStmts
        simp only [SolanaExpr.eval, hCmpF, Bool.false_eq_true, ↓reduceIte]
        conv => lhs; unfold evalSolanaStmts
        simp only [Bind.bind, SolanaM.bind, hTmp0, Bool.false_eq_true, ↓reduceIte]
        have hRest := ih.1 env' s' (by rw [hUpd]; exact hRun)
        rw [hRest]
        have hPos : ∃ k, handlerFuel + 2 * rest.length + 2 = k + 1 := ⟨handlerFuel + 2 * rest.length + 1, by omega⟩
        rcases hPos with ⟨k, hk⟩
        rw [hk]; simp [evalSolanaStmts, Pure.pure, SolanaM.pure]
      · intro code s' hRun
        rw [hFuelEq]; unfold SolanaStmt.dispatch
        conv => lhs; unfold evalSolanaStmts
        simp only [SolanaExpr.eval, hCmpF, Bool.false_eq_true, ↓reduceIte]
        conv => lhs; unfold evalSolanaStmts
        simp only [Bind.bind, SolanaM.bind, hTmp0, Bool.false_eq_true, ↓reduceIte]
        have hRest := ih.2 code s' (by rw [hUpd]; exact hRun)
        rw [hRest]

/-- Exact compositional evaluation of `SolanaStmt.dispatch` when no opcode tag matches:
    always terminates with `.err defaultErr s` (leaving memory and metadata completely untouched)! -/
theorem evalSolanaStmts_dispatch_miss (helpers : List SolanaFunc) (tagVar tmpVar : Nat)
    (hNe : tmpVar ≠ tagVar) (defaultErr : UInt64) :
    ∀ (branches : List (UInt64 × List SolanaStmt)) (env : Nat → UInt64) (s : SvmState),
      branches.find? (fun b => b.1 == env tagVar) = none →
      evalSolanaStmts helpers (2 * branches.length + 1) env
        (SolanaStmt.dispatch tagVar tmpVar branches defaultErr) s = .err defaultErr s
  | [], env, s, _ => by
    simp [SolanaStmt.dispatch, evalSolanaStmts, SolanaM.fail]
  | (bTag, bHandler) :: rest, env, s, hFind => by
    simp only [List.find?_cons] at hFind
    have hMiss : (bTag == env tagVar) = false := by
      cases h : (bTag == env tagVar)
      · rfl
      · rw [h] at hFind; cases hFind
    rw [hMiss] at hFind
    have hNeVal : env tagVar ≠ bTag := fun h => by
      have : (bTag == env tagVar) = true := beq_iff_eq.mpr h.symm
      rw [this] at hMiss; cases hMiss
    have hCmpF : CmpOp.eq.evalU64 (env tagVar) bTag = false := by
      simp [CmpOp.evalU64, hNeVal]
    have hTagPres : updateEnv env tmpVar 0 tagVar = env tagVar := by
      simp [updateEnv, beq_false_of_ne hNe.symm]
    have hFuelEq : 2 * ((bTag, bHandler) :: rest).length + 1 = (2 * rest.length + 1) + 1 + 1 := by
      simp; omega
    have hTmp0 : (updateEnv env tmpVar 0 tmpVar != 0) = false := by simp [updateEnv]
    rw [hFuelEq]; unfold SolanaStmt.dispatch
    conv => lhs; unfold evalSolanaStmts
    simp only [SolanaExpr.eval, hCmpF, Bool.false_eq_true, ↓reduceIte]
    conv => lhs; unfold evalSolanaStmts
    simp only [Bind.bind, SolanaM.bind, hTmp0, Bool.false_eq_true, ↓reduceIte]
    have ih := evalSolanaStmts_dispatch_miss helpers tagVar tmpVar hNe defaultErr rest (updateEnv env tmpVar 0) s
      (by rw [hTagPres]; exact hFind)
    rw [ih]

end CrustSVM.SolanaIR
