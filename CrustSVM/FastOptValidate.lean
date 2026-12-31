import LeanSVM.Compiler.OptimizeEndToEnd
import LeanSVM.Compiler.Validate

namespace CrustSVM.FastOptValidate

open LeanSVM
open LeanSVM.Compiler
open LeanSVM.Compiler.OptimizeProofs
open LeanSVM.Compiler.Proofs

def buildAliasMap : List SymFact → Std.HashMap VReg VReg
  | [] => {}
  | f :: rest =>
    let m := buildAliasMap rest
    match f with
    | .isAlias x src => m.insert x src
    | _ => m

theorem buildAliasMap_getElem? (facts : List SymFact) (r : VReg) :
    (buildAliasMap facts)[r]? =
      match facts.find? (fun f => match f with | .isAlias x _ => x == r | _ => false) with
      | some (.isAlias _ src) => some src
      | _ => none := by
  induction facts with
  | nil => simp [buildAliasMap]
  | cons f rest ih =>
    unfold buildAliasMap List.find?
    cases f with
    | isAlias x src =>
      by_cases hxr : x = r
      · subst hxr; simp
      · have hne : (x == r) = false := beq_eq_false_iff_ne.mpr hxr
        simp [Std.HashMap.getElem?_insert, hne, ih]

    | isConst _ _ | isAddOff _ _ _ | isStackOff _ _ | isCmp _ _ _ _ | inRange _ _ => simp [ih]

def resolveAliasFromMap (m : Std.HashMap VReg VReg) : Nat → VReg → VReg
  | 0, r => r
  | n + 1, r =>
    match m[r]? with
    | some src => resolveAliasFromMap m n src
    | none => r

theorem resolveAliasFromMap_eq (facts : List SymFact) (fuel : Nat) (r : VReg) :
    resolveAliasFromMap (buildAliasMap facts) fuel r = resolveFactAlias facts fuel r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ n ih =>
    unfold resolveAliasFromMap resolveFactAlias
    rw [buildAliasMap_getElem?]
    cases facts.find? (fun f => match f with | .isAlias x _ => x == r | _ => false) with
    | none => rfl
    | some f => cases f <;> simp [ih]

def symFactReg : SymFact → VReg

  | .isConst x _ | .isAlias x _ | .isAddOff x _ _ | .isStackOff x _
  | .isCmp x _ _ _ | .inRange x _ => x

def buildByRegMap : List SymFact → Std.HashMap VReg (List SymFact)
  | [] => {}
  | f :: rest =>
    let m := buildByRegMap rest
    let r := symFactReg f
    m.insert r (f :: m.getD r [])

theorem buildByRegMap_getD (facts : List SymFact) (r : VReg) :
    (buildByRegMap facts).getD r [] = facts.filter (fun f => symFactReg f == r) := by
  induction facts with
  | nil => simp [buildByRegMap]
  | cons f rest ih =>
    simp only [buildByRegMap, List.filter_cons]
    by_cases hr : symFactReg f = r
    · subst hr; simp [ih]
    · have hne : (symFactReg f == r) = false := beq_eq_false_iff_ne.mpr hr
      simp [Std.HashMap.getD_insert, hne, ih]

theorem find?_filter_eq {α : Type} (l : List α) (q p : α → Bool) :
    (l.filter q).find? p = l.find? (fun x => q x && p x) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.find?]
    cases hq : q x <;> simp [List.find?, ih]

structure EndFactsIndex where
  aliasMap : Std.HashMap VReg VReg
  byReg    : Std.HashMap VReg (List SymFact)

def buildEndFactsIndex (facts : List SymFact) : EndFactsIndex :=
  { aliasMap := buildAliasMap facts
    byReg    := buildByRegMap facts }

def idxFindFact (facts : List SymFact) (idx : EndFactsIndex) (r : VReg) (p : SymFact → Bool) : Option SymFact :=
  let r' := resolveAliasFromMap idx.aliasMap 16 r
  if r == r' then
    (idx.byReg.getD r []).find? p
  else
    facts.find? (fun f => (symFactReg f == r || symFactReg f == r') && p f)

theorem idxFindFact_eq (facts : List SymFact) (r : VReg) (p : SymFact → Bool) :
    idxFindFact facts (buildEndFactsIndex facts) r p =
      facts.find? (fun f => (symFactReg f == r || symFactReg f == resolveFactAlias facts 16 r) && p f) := by
  unfold idxFindFact
  simp only [buildEndFactsIndex, resolveAliasFromMap_eq, buildByRegMap_getD, find?_filter_eq]
  by_cases h : r == resolveFactAlias facts 16 r
  · simp only [h, ↓reduceIte]
    have heq : r = resolveFactAlias facts 16 r := beq_iff_eq.mp h
    rw [← heq]
    have hfn : (fun x => (symFactReg x == r) && p x) = (fun f => (symFactReg f == r || symFactReg f == r) && p f) := by
      funext x; simp
    rw [hfn]
  · simp [h]

def idxFactsEq (idx : EndFactsIndex) (a b : VReg) : Bool :=
  a == b || resolveAliasFromMap idx.aliasMap 16 a == resolveAliasFromMap idx.aliasMap 16 b

theorem idxFactsEq_eq (facts : List SymFact) (a b : VReg) :
    idxFactsEq (buildEndFactsIndex facts) a b = factsEq facts a b := by
  simp [idxFactsEq, factsEq, buildEndFactsIndex, resolveAliasFromMap_eq]

def idxFactsConst? (facts : List SymFact) (idx : EndFactsIndex) (r : VReg) : Option UInt64 :=
  match idxFindFact facts idx r (fun f => match f with | .isConst _ _ => true | _ => false) with
  | some (.isConst _ v) => some v
  | _ => none

theorem idxFactsConst?_eq (facts : List SymFact) (r : VReg) :
    idxFactsConst? facts (buildEndFactsIndex facts) r = factsConst? facts r := by
  unfold idxFactsConst? factsConst?
  rw [idxFindFact_eq]
  have hfn : (fun f => (symFactReg f == r || symFactReg f == resolveFactAlias facts 16 r) &&
      match f with | .isConst _ _ => true | _ => false) =
      (fun f => match f with | .isConst x _ => x == r || x == resolveFactAlias facts 16 r | _ => false) := by
    funext f; cases f <;> simp [symFactReg]
  rw [hfn]; rfl

def idxFactsAddOff? (facts : List SymFact) (idx : EndFactsIndex) (r : VReg) : Option (VReg × Int32) :=
  match idxFindFact facts idx r (fun f => match f with | .isAddOff _ _ _ => true | _ => false) with
  | some (.isAddOff _ b o) => some (b, o)
  | _ => none

theorem idxFactsAddOff?_eq (facts : List SymFact) (r : VReg) :
    idxFactsAddOff? facts (buildEndFactsIndex facts) r = factsAddOff? facts r := by
  unfold idxFactsAddOff? factsAddOff?
  rw [idxFindFact_eq]
  have hfn : (fun f => (symFactReg f == r || symFactReg f == resolveFactAlias facts 16 r) &&
      match f with | .isAddOff _ _ _ => true | _ => false) =
      (fun f => match f with | .isAddOff x _ _ => x == r || x == resolveFactAlias facts 16 r | _ => false) := by
    funext f; cases f <;> simp [symFactReg]
  rw [hfn]; rfl

def idxFactsStackOff? (facts : List SymFact) (idx : EndFactsIndex) (r : VReg) : Option Int16 :=
  match idxFindFact facts idx r (fun f => match f with | .isStackOff _ _ => true | _ => false) with
  | some (.isStackOff _ o) => some o
  | _ => none

theorem idxFactsStackOff?_eq (facts : List SymFact) (r : VReg) :
    idxFactsStackOff? facts (buildEndFactsIndex facts) r = factsStackOff? facts r := by
  unfold idxFactsStackOff? factsStackOff?
  rw [idxFindFact_eq]
  have hfn : (fun f => (symFactReg f == r || symFactReg f == resolveFactAlias facts 16 r) &&
      match f with | .isStackOff _ _ => true | _ => false) =
      (fun f => match f with | .isStackOff x _ => x == r || x == resolveFactAlias facts 16 r | _ => false) := by
    funext f; cases f <;> simp [symFactReg]
  rw [hfn]; rfl

def idxFactsCmp? (facts : List SymFact) (idx : EndFactsIndex) (r : VReg) : Option (CmpOp × VReg × VReg) :=
  match idxFindFact facts idx r (fun f => match f with | .isCmp _ _ _ _ => true | _ => false) with
  | some (.isCmp _ op l rhs) => some (op, l, rhs)
  | _ => none

theorem idxFactsCmp?_eq (facts : List SymFact) (r : VReg) :
    idxFactsCmp? facts (buildEndFactsIndex facts) r = factsCmp? facts r := by
  unfold idxFactsCmp? factsCmp?
  rw [idxFindFact_eq]
  have hfn : (fun f => (symFactReg f == r || symFactReg f == resolveFactAlias facts 16 r) &&
      match f with | .isCmp _ _ _ _ => true | _ => false) =
      (fun f => match f with | .isCmp x _ _ _ => x == r || x == resolveFactAlias facts 16 r | _ => false) := by
    funext f; cases f <;> simp [symFactReg]
  rw [hfn]; rfl

def idxFactsRange (facts : List SymFact) (idx : EndFactsIndex) (r : VReg) : VRange :=
  match idxFactsConst? facts idx r with
  | some c => VRange.exact c
  | none =>
    let r' := resolveAliasFromMap idx.aliasMap 16 r
    if r == r' && (idx.byReg.getD r []).isEmpty then VRange.top
    else meetInRangeFacts r r' facts VRange.top

theorem idxFactsRange_eq (facts : List SymFact) (r : VReg) :
    idxFactsRange facts (buildEndFactsIndex facts) r = factsRange facts r := by
  unfold idxFactsRange factsRange
  rw [idxFactsConst?_eq]
  cases factsConst? facts r with
  | some c => rfl
  | none =>
    simp only [buildEndFactsIndex, resolveAliasFromMap_eq, buildByRegMap_getD]
    by_cases hCond : (r == resolveFactAlias facts 16 r) && (facts.filter (fun f => symFactReg f == r)).isEmpty
    · simp only [hCond, ↓reduceIte]
      rcases Bool.and_eq_true_iff.mp hCond with ⟨hrEq, hEmpty⟩
      have heq : r = resolveFactAlias facts 16 r := beq_iff_eq.mp hrEq
      have hNil : facts.filter (fun f => symFactReg f == r) = [] := List.isEmpty_iff.mp hEmpty
      rw [← heq]
      clear hCond hrEq hEmpty heq
      suffices hMeet : ∀ acc, meetInRangeFacts r r facts acc = acc from (hMeet _).symm
      intro acc
      induction facts generalizing acc with
      | nil => rfl
      | cons f rest ih =>
        simp only [List.filter_cons] at hNil
        unfold meetInRangeFacts
        by_cases hfr : symFactReg f = r
        · have hbe : (symFactReg f == r) = true := beq_iff_eq.mpr hfr
          simp [hbe] at hNil
        · have hbe : (symFactReg f == r) = false := beq_eq_false_iff_ne.mpr hfr
          simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hNil
          simp [symFactReg] at hfr
          cases f <;> simp_all
    · simp [hCond]

def checkSymFactEdgeOneFast (endFacts : List SymFact) (idx : EndFactsIndex)
    (edgeMap : Std.HashMap VReg VReg) (fact : SymFact) : Bool :=
  let s (r : VReg) : VReg := edgeMap.getD r r
  match fact with
  | .isConst r v =>
    match idxFactsConst? endFacts idx (s r) with | some v' => v' == v | none => false
  | .isAlias r src =>
    idxFactsEq idx (s r) (s src)
  | .isAddOff r base off =>
    match idxFactsAddOff? endFacts idx (s r) with
    | some (b', o') => idxFactsEq idx b' (s base) && signExt32 o' == signExt32 off
    | none => false
  | .isStackOff r off =>
    match idxFactsStackOff? endFacts idx (s r) with
    | some o' => signExt16 o' == signExt16 off
    | none => false
  | .isCmp r op l rhs =>
    match idxFactsCmp? endFacts idx (s r) with
    | some (op', l', rhs') =>
      decide (op' = op) && idxFactsEq idx l' (s l) && idxFactsEq idx rhs' (s rhs)
    | none => false
  | .inRange r rng =>
    let rr := idxFactsRange endFacts idx (s r)
    decide (rng.lo ≤ rr.lo && rr.hi ≤ rng.hi)

def buildEdgeMap : List (VReg × VReg) → Std.HashMap VReg VReg
  | [] => {}
  | (p, a) :: rest => (buildEdgeMap rest).insert p a

theorem buildEdgeMap_getD (pairs : List (VReg × VReg)) (r : VReg) :
    (buildEdgeMap pairs).getD r r =
      match pairs.find? (fun pa => pa.1 == r) with
      | some (_, a) => a
      | none => r := by
  induction pairs with
  | nil => simp [buildEdgeMap]
  | cons pa rest ih =>
    rcases pa with ⟨p, a⟩
    simp only [buildEdgeMap, List.find?]
    by_cases hp : p = r
    · subst hp; simp
    · have hne : (p == r) = false := beq_eq_false_iff_ne.mpr hp
      simp [Std.HashMap.getD_insert, hne, ih]

theorem checkSymFactEdgeOneFast_eq (endFacts : List SymFact) (tbParams args : List VReg) (fact : SymFact) :
    checkSymFactEdgeOneFast endFacts (buildEndFactsIndex endFacts) (buildEdgeMap (tbParams.zip args)) fact =
      checkSymFactEdgeOne endFacts tbParams args fact := by
  have hSub : ∀ r, (buildEdgeMap (tbParams.zip args)).getD r r = substEdgeReg tbParams args r := by
    intro r; rw [buildEdgeMap_getD]; rfl
  unfold checkSymFactEdgeOneFast checkSymFactEdgeOne
  cases fact <;> (simp only [hSub, idxFactsConst?_eq, idxFactsEq_eq, idxFactsAddOff?_eq,
    idxFactsStackOff?_eq, idxFactsCmp?_eq, idxFactsRange_eq]; try rfl)

def buildVRegSet : List VReg → Std.HashSet VReg
  | [] => {}
  | id :: rest => (buildVRegSet rest).insert id

theorem buildVRegSet_contains (regs : List VReg) (r : VReg) :
    (buildVRegSet regs).contains r = regs.contains r := by
  induction regs with
  | nil => simp [buildVRegSet]
  | cons x rest ih =>
    simp only [buildVRegSet, Std.HashSet.contains_insert, List.contains_cons]
    by_cases h : x = r
    · subst h; simp
    · have h1 : (r == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      have h2 : (x == r) = false := beq_eq_false_iff_ne.mpr h
      simp [h1, h2, ih]

def checkForwardOptStepFast (f f' : Func)
    (factMap : List (BlockId × List SymFact)) (reach : List BlockId) : Bool :=
  let factIdx := indexFirst Prod.fst factMap
  let blockIdx := indexFirst (·.id) f.blocks.toList
  let reachSet := buildVRegSet reach
  let getFacts (bid : BlockId) : List SymFact :=
    match factIdx[bid]? with
    | some (_, fs) => fs
    | none => []
  (f.params == f'.params) &&
  checkBlocksCFGFast f.params f.blocks.toList &&
  checkBlocksCFGFast f'.params f'.blocks.toList &&
  (f.blocks.size == f'.blocks.size) &&
  reachSet.contains 0 &&
  (getFacts 0).isEmpty &&
  (List.zip f.blocks.toList f'.blocks.toList).all fun (b, b') =>
    (b.id == b'.id) &&
    (b.params == b'.params) &&
    if !reachSet.contains b.id then true
    else
      match checkForwardStmts (getFacts b.id) [] b.stmts.toList b'.stmts.toList with
      | none => false
      | some endFacts =>
        let endIdx := buildEndFactsIndex endFacts
        checkForwardTerm endFacts b.term b'.term &&
        b'.term.edges.all fun (tgt, args) =>
          reachSet.contains tgt &&
          match blockIdx[tgt]? with
          | some tb =>
            listNoDup tb.params.toList &&
            (tb.params.size == args.size) &&
            let edgeMap := buildEdgeMap (tb.params.toList.zip args.toList)
            (getFacts tgt).all (checkSymFactEdgeOneFast endFacts endIdx edgeMap)
          | none => false

theorem checkForwardOptStepFast_eq (f f' : Func)
    (factMap : List (BlockId × List SymFact)) (reach : List BlockId) :
    checkForwardOptStepFast f f' factMap reach = checkForwardOptStep f f' factMap reach := by
  simp only [checkForwardOptStep, checkForwardOptStepFast, checkBlocksCFG_eq_fast,
    lookupSymFacts, findBlock?, indexFirst_getElem?, buildVRegSet_contains]
  have hEdge : ∀ (endFacts : List SymFact) (tbParams args : List VReg),
      checkSymFactEdgeOneFast endFacts (buildEndFactsIndex endFacts) (buildEdgeMap (tbParams.zip args)) =
      checkSymFactEdgeOne endFacts tbParams args := by
    intro endFacts tbParams args; funext fact; exact checkSymFactEdgeOneFast_eq endFacts tbParams args fact
  simp only [hEdge]
  rfl

def fastValidateOptStepWithCert (step : OptStep) (cert : OptStepCert) : Bool :=
  match step.kind, cert with
  | .forwardOpt, .forwardOpt factMap reach => checkForwardOptStepFast step.before step.after factMap reach
  | .jumpThread, .jumpThread constMap dParams => checkJumpThreadStep step.before step.after constMap dParams
  | .dce, .dce live => checkDceStep step.before step.after live
  | .cfgCleanup, .cfgCleanup dead => checkCfgCleanupStep step.before step.after dead
  | .switchDispatch, .switchDispatch => checkSwitchDispatchStep step.before step.after
  | _, _ => false

theorem fastValidateOptStepWithCert_eq (step : OptStep) (cert : OptStepCert) :
    fastValidateOptStepWithCert step cert = validateOptStepWithCert step cert := by
  unfold fastValidateOptStepWithCert validateOptStepWithCert
  cases step.kind <;> cases cert <;> simp [checkForwardOptStepFast_eq]

theorem array_beq_eq_decide {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : Array α) :
    (a == b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : (a == b) = false := beq_eq_false_iff_ne.mpr h
    have h2 : decide (a = b) = false := decide_eq_false h
    rw [h1, h2]

def fastValidateFuncOptTrace (fRaw fOpt : Func) : List (OptStep × OptStepCert) → Bool
  | [] => (fRaw.params == fOpt.params) && (fRaw.blocks == fOpt.blocks) &&
          (fRaw.labelPrefix == fOpt.labelPrefix)
  | (s, c) :: rest =>
    (fRaw.params == s.before.params) && (fRaw.blocks == s.before.blocks) &&
    (fRaw.labelPrefix == s.before.labelPrefix) &&
    (s.before.labelPrefix == s.after.labelPrefix) &&
    fastValidateOptStepWithCert s c &&
    fastValidateFuncOptTrace s.after fOpt rest

theorem fastValidateFuncOptTrace_eq (fRaw fOpt : Func) (trace : List (OptStep × OptStepCert)) :
    fastValidateFuncOptTrace fRaw fOpt trace = validateFuncOptTrace fRaw fOpt trace := by
  induction trace generalizing fRaw with
  | nil =>
    simp [fastValidateFuncOptTrace, validateFuncOptTrace, array_beq_eq_decide]
  | cons hd rest ih =>
    rcases hd with ⟨s, c⟩
    simp [fastValidateFuncOptTrace, validateFuncOptTrace, fastValidateOptStepWithCert_eq,
      array_beq_eq_decide, ih]

def fastValidateOptProgram (rawProg optProg : Program) (cert : OptProgramCert) : Bool :=
  let midProg : Program := { rawProg with entry := optProg.entry, helpers := cert.optHelpers }
  let pruned := removeDeadHelpers midProg
  (rawProg.helpers.size == cert.optHelpers.size) &&
  (cert.helperTraces.length == rawProg.helpers.size) &&
  fastValidateFuncOptTrace rawProg.entry optProg.entry cert.entryTrace &&
  (List.zip (rawProg.helpers.toList.zip cert.optHelpers.toList) cert.helperTraces).all
    (fun ((hRaw, hOpt), tr) =>
      (hRaw.stackAllocBytes == hOpt.stackAllocBytes) &&
      fastValidateFuncOptTrace hRaw hOpt tr) &&
  (optProg.entry.params == pruned.entry.params) &&
  (optProg.entry.blocks == pruned.entry.blocks) &&
  (optProg.helpers.size == pruned.helpers.size) &&
  (List.zip optProg.helpers.toList pruned.helpers.toList).all
    (fun (h1, h2) =>
      (h1.labelPrefix == h2.labelPrefix) &&
      (h1.params == h2.params) &&
      (h1.blocks == h2.blocks) &&
      (h1.stackAllocBytes == h2.stackAllocBytes)) &&
  (rawProg.rodata.data == optProg.rodata.data) &&
  (rawProg.entry.stackAllocBytes == optProg.entry.stackAllocBytes)

theorem fastValidateOptProgram_eq (rawProg optProg : Program) (cert : OptProgramCert) :
    fastValidateOptProgram rawProg optProg cert = validateOptProgram rawProg optProg cert := by
  simp [fastValidateOptProgram, validateOptProgram, fastValidateFuncOptTrace_eq, array_beq_eq_decide]

end CrustSVM.FastOptValidate
