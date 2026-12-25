import JuliaLean.Proofs.base.complex.evaluation.arcsine_arccosine
import JuliaLean.Proofs.base.complex.ieee.scaled_squares
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

private def arcFieldIndex : FieldIndex → Nat
  | .first => 0
  | .second => 1

private def arcSlotResult {E V : Type} : Option (FieldSlot V) → Except (Error E) V
  | none => .error (.jl .boundsError)
  | some .nullReference => .error .undefRefError
  | some (.value value) => .ok value

private def arcFieldResult {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) : Except (Error E) V :=
  match view value with
  | .moduleValue => .error (.typeError "getglobal")
  | .immutableValue storage => arcSlotResult storage.slots[arcFieldIndex index]?
  | .mutableValue ref => arcSlotResult (heap.objects ref).slots[arcFieldIndex index]?

private theorem arcFieldResultError {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) (error : Error E)
    (h : arcFieldResult heap view value index = .error error) : FieldLocalError error := by
  unfold arcFieldResult at h
  split at h
  · cases h; simp [FieldLocalError]
  all_goals
    unfold arcSlotResult at h
    split at h
    · cases h; simp [FieldLocalError]
    · cases h; simp [FieldLocalError]
    · cases h

private theorem acosIdentityDecides {V : Type} (decode : V → Option F64)
    (value : V) (literal : F64) :
    identicalFloat64 decode value literal = decide (decode value = some literal) := by
  cases h : decode value with
  | none => simp [identicalFloat64, h]
  | some actual =>
      simp [identicalFloat64, h, F64.toBits, UInt64.toNat_inj, BitVec.toNat_inj]

private theorem acosZeroIdentities {V : Type} (decode : V → Option F64) (value : V) :
    identicalFloat64 decode value Fl64.pzero =
      decide (AcosClassifyZero decode value = .positive) ∧
    identicalFloat64 decode value (F64.neg Fl64.pzero) =
      decide (AcosClassifyZero decode value = .negative) := by
  have negZero : F64.neg Fl64.pzero = Fl64.nzero := by decide
  rw [negZero]
  simp only [acosIdentityDecides]
  cases hv : decode value with
  | none => simp [AcosClassifyZero, hv]
  | some actual =>
      cases hz : F64.iszero actual with
      | false =>
          have positive : actual ≠ Fl64.pzero := by
            rintro rfl
            exact (by decide : F64.iszero Fl64.pzero ≠ false) hz
          have negative : actual ≠ Fl64.nzero := by
            rintro rfl
            exact (by decide : F64.iszero Fl64.nzero ≠ false) hz
          simp [AcosClassifyZero, hv, hz, positive, negative]
      | true =>
          have exactZero := JuliaLean.Derived.Topic10.Group1.Scale.zero_value actual hz
          have different : Fl64.pzero ≠ Fl64.nzero := by decide
          cases hs : F64.signbit actual with
          | false =>
              have eq : actual = Fl64.pzero := by
                simpa only [hs, Fl64.pzero] using exactZero
              subst actual
              simp [AcosClassifyZero, hv, hz, hs, different]
          | true =>
              have eq : actual = Fl64.nzero := by
                simpa only [hs, Fl64.nzero] using exactZero
              subst actual
              simp [AcosClassifyZero, hv, hz, hs, Ne.symm different]

private instance acosTraceValidDecidable (trace : AcosTrace) : Decidable (AcosTraceValid trace) := by
  cases trace <;> unfold AcosTraceValid <;> infer_instance

private def acosFlags : List Bool := [false, true]
private def acosClasses : List AcosZeroClass := [.positive, .negative, .other]
private def acosZeroFailures : List AcosZeroFailure := [.different, .sameNonzero]

private def acosWords : List (List ExpToken) :=
  let traces : List AcosTrace := acosClasses.flatMap fun re =>
    (acosFlags.map (.nanReal re)) ++
    (acosClasses.flatMap fun im =>
      [.nanImagInfinite re im, .nanImagZero re im, .nanImagOther re im, .bothZero re im]) ++
    (acosZeroFailures.flatMap fun failedZero =>
      [.positiveInfinite re failedZero] ++
      acosFlags.map (.negativeInfinite re failedZero) ++
      (acosClasses.flatMap fun im =>
        acosFlags.flatMap fun p =>
        acosFlags.flatMap fun n =>
        [.regular re im failedZero p n false false,
         .regular re im failedZero p n true false,
         .regular re im failedZero p n true true]))
  (traces.filter fun trace => decide (AcosTraceValid trace)).map AcosTraceTokens

private theorem acosPathsOfMember (word : List ExpToken) (h : word ∈ acosWords) :
    AcosPaths word := by
  unfold acosWords at h
  obtain ⟨trace, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨trace, of_decide_eq_true (List.mem_filter.mp hm).2, rfl⟩

private theorem acosPrefixOfAny (before : List ExpToken)
    (found : acosWords.any (fun word => decide (before = word.take before.length)) = true) :
    ∃ expected, AcosPaths expected ∧ ExpTokenPrefix before expected := by
  obtain ⟨word, hm, hw⟩ := List.any_eq_true.mp found
  refine ⟨word, acosPathsOfMember word hm, word.drop before.length, ?_⟩
  exact (List.take_append_drop before.length word).symm.trans
    (congrArg (· ++ word.drop before.length) (of_decide_eq_true hw).symm)

private def acosNextMatch (before : List ExpToken) (label : String) (accepts : String → Bool)
    (word : List ExpToken) : Bool :=
  before.isPrefixOf word &&
    match word.drop before.length with
    | [] => false
    | (nextLabel, detail) :: _ => (nextLabel == label) && accepts detail

private theorem acosNextOfAny (before : List ExpToken) (label : String) (accepts : String → Bool)
    (found : acosWords.any (acosNextMatch before label accepts) = true) :
    ∃ expected detail after, AcosPaths expected ∧
      expected = before ++ [(label, detail)] ++ after ∧ accepts detail = true := by
  obtain ⟨word, hm, hw⟩ := List.any_eq_true.mp found
  unfold acosNextMatch at hw
  obtain ⟨hp, hnext⟩ := Bool.and_eq_true_iff.mp hw
  cases hd : word.drop before.length with
  | nil => simp [hd] at hnext
  | cons token rest =>
      obtain ⟨nextLabel, detail⟩ := token
      simp only [hd, Bool.and_eq_true, beq_iff_eq] at hnext
      obtain ⟨heq, hdetail⟩ := hnext
      subst nextLabel
      have hprefix := List.prefix_iff_eq_take.mp (List.isPrefixOf_iff_prefix.mp hp)
      refine ⟨word, detail, rest, acosPathsOfMember word hm, ?_, hdetail⟩
      calc
        word = word.take before.length ++ word.drop before.length := (List.take_append_drop _ _).symm
        _ = before ++ ((label, detail) :: rest) := by rw [← hprefix, hd]
        _ = before ++ [(label, detail)] ++ rest :=
          (List.append_assoc before [(label, detail)] rest).symm

private abbrev AcosWorld (E Ref V S : Type) :=
  MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)

private theorem acosBindRun {E S A B : Type} (action : MiddleM E S A)
    (next : A → MiddleM E S B) (state : S) :
    (action >>= next).run state =
      match action.run state with
      | none => none
      | some (.error error) => some (.error error)
      | some (.ok (value, after)) => (next value).run after := rfl

private theorem acosBindAssoc {E S A B C : Type} (action : MiddleM E S A)
    (next : A → MiddleM E S B) (last : B → MiddleM E S C) (state : S) :
    ((action >>= next) >>= last).run state =
      (action >>= fun value => next value >>= last).run state := by
  cases h : action.run state with
  | none => simp only [acosBindRun, h]
  | some outcome => cases outcome <;> rename_i pair <;> cases pair <;> simp only [acosBindRun, h]

private theorem acosPureRun {E S A : Type} (value : A) (state : S) :
    (pure value : MiddleM E S A).run state = some (.ok (value, state)) := rfl

private theorem acosPureBind {E S A B : Type} (value : A)
    (next : A → MiddleM E S B) (state : S) :
    ((pure value : MiddleM E S A) >>= next).run state = (next value).run state := rfl

private theorem acosCarryBind {E S A B R : Type} (label : String) (detail : A → String)
    (act : MiddleM E S A) (next : A → MiddleM E (MiddleWorld E (S × Option R)) B)
    (state : S) (receipt : Option R) (history : List (MiddleCall E (S × Option R))) :
    (MiddleObserveInfo label detail (LateCarry act) >>= next).run ((state, receipt), history) =
      match act.run state with
      | none => none
      | some (.error (error, after)) =>
          some (.error (error, ((after, receipt),
            history ++ [⟨label, some error, (after, receipt), ""⟩])))
      | some (.ok (value, after)) =>
          (next value).run ((after, receipt),
            history ++ [⟨label, none, (after, receipt), detail value⟩]) := by
  rw [middleObserveInfoBindRun]
  cases h : act.run state with
  | none => simp [LateCarry, h]
  | some outcome =>
      cases outcome <;> rename_i result <;> cases result <;> simp [LateCarry, h]

private theorem acosConstructRun {E S V : Type} (act : MiddleM E S V)
    (state : S) (receipt : Option V) (history : List (MiddleCall E (S × Option V))) :
    (LateReturned "construct" act).run ((state, receipt), history) =
      match act.run state with
      | none => none
      | some (.error (error, after)) =>
          some (.error (error, ((after, receipt),
            history ++ [⟨"construct", some error, (after, receipt), ""⟩])))
      | some (.ok (value, after)) =>
          some (.ok (value, ((after, some value),
            history ++ [⟨"construct", none, (after, some value), ""⟩]))) := by
  simp only [LateReturned, MiddleObserve, middleObserveInfoRun]
  cases h : act.run state with
  | none => simp [LateCapture, h]
  | some outcome =>
      cases outcome <;> rename_i result <;> cases result <;> simp [LateCapture, h]

private theorem acosIndexBind {E Ref V S A : Type} (label : String) (index : JInt .i64)
    (act : ReopenedBase E Ref V S V) (next : V → ReopenedObserved E Ref V S A)
    (state : FieldHeap Ref V × S) (receipt : Option V)
    (history : List (MiddleCall (Error E) ((FieldHeap Ref V × S) × Option V))) :
    (ReopenedObserveIndex label index act >>= next).run ((state, receipt), history) =
      match act.run state with
      | none => none
      | some (.error (error, after)) =>
          some (.error (error, ((after, receipt),
            history ++ [⟨label, some error, (after, receipt), toString index.val⟩])))
      | some (.ok (value, after)) =>
          (next value).run ((after, receipt),
            history ++ [⟨label, none, (after, receipt), toString index.val⟩]) := by
  cases h : act.run state with
  | none => simp [acosBindRun, ReopenedObserveIndex, LateCarry, h]
  | some outcome =>
      cases outcome <;> rename_i result <;> cases result <;>
        simp [acosBindRun, ReopenedObserveIndex, LateCarry, h]

private theorem acosConditionBind {E Ref V S A : Type} (pred : PredicateValue V)
    (next : Bool → ReopenedObserved E Ref V S A) (world : AcosWorld E Ref V S) :
    ((exponentialCondition (E := E) pred : ReopenedObserved E Ref V S Bool) >>= next).run world =
      match pred with
      | .boolean false => (next false).run world
      | .boolean true => (next true).run world
      | .other _ => some (.error (.typeError "if", world)) := by
  cases pred with
  | boolean truth => cases truth <;> rfl
  | other value => rfl

private theorem acosReadBind {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → ReopenedObserved E Ref V S A) (world : AcosWorld E Ref V S) :
    ((getfieldFixed (m := ReopenedObserved E Ref V S) (E := E) view value index) >>= next).run world =
      match arcFieldResult (E := E) world.1.1.1 view value index with
      | .error error => some (.error (error, world))
      | .ok actual => (next actual).run world := by
  rcases world with ⟨⟨⟨heap, state⟩, receipt⟩, history⟩
  cases hv : view value with
  | moduleValue => simp only [getfieldFixed, arcFieldResult, hv]; rfl
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, arcFieldResult, arcFieldIndex, hv,
        acosBindAssoc, acosBindRun, acosPureRun]
      · cases hs : storage.slots[0]? with
        | none => simp only [arcSlotResult, hs] <;> rfl
        | some slot => cases slot <;> simp only [arcSlotResult, hs] <;> rfl
      · cases hs : storage.slots[1]? with
        | none => simp only [arcSlotResult, hs] <;> rfl
        | some slot => cases slot <;> simp only [arcSlotResult, hs] <;> rfl
  | mutableValue ref =>
      have hget : (getThe (FieldHeap Ref V) : ReopenedObserved E Ref V S (FieldHeap Ref V)).run
          (((heap, state), receipt), history) = some (.ok (heap, (((heap, state), receipt), history))) := rfl
      cases index <;> simp only [getfieldFixed, arcFieldResult, arcFieldIndex, hv,
        acosBindAssoc, acosBindRun, acosPureRun, hget]
      · cases hs : (heap.objects ref).slots[0]? with
        | none => simp only [arcSlotResult, hs] <;> rfl
        | some slot => cases slot <;> simp only [arcSlotResult, hs] <;> rfl
      · cases hs : (heap.objects ref).slots[1]? with
        | none => simp only [arcSlotResult, hs] <;> rfl
        | some slot => cases slot <;> simp only [arcSlotResult, hs] <;> rfl

private theorem acosSuccess {E S R : Type} (result : R) (state : S)
    (history : List (MiddleCall (Error E) S)) (h : ExpReceiptTokens history ∈ acosWords) :
    AcosTraceAudit (some (.ok (result, (state, history)))) :=
  acosPathsOfMember _ h

private theorem acosSelectedError {E S R : Type} (error : Error E) (state : S)
    (history : List (MiddleCall (Error E) S)) (hne : history ≠ [])
    (hfail : (history.getLast hne).failure = some error)
    (hfound : acosWords.any
      (acosNextMatch (ExpReceiptTokens history.dropLast) (history.getLast hne).label (fun _ => true)) = true) :
    AcosTraceAudit (Result := R) (some (.error (error, (state, history)))) := by
  obtain ⟨word, detail, rest, hword, heq, _⟩ := acosNextOfAny _ _ _ hfound
  exact Or.inl ⟨history.dropLast, history.getLast hne, word, detail, rest,
    (List.dropLast_concat_getLast hne).symm, hfail, hword, heq⟩

private theorem acosNativeError {E S R : Type} (error : Error E) (state : S)
    (history : List (MiddleCall (Error E) S))
    (herror : FieldLocalError error)
    (hlast : ∃ last, history.getLast? = some last ∧
      (last.label = "indexedFirst" ∨ last.label = "indexedNext"))
    (hfound : acosWords.any (fun word =>
      decide (ExpReceiptTokens history = word.take (ExpReceiptTokens history).length)) = true) :
    AcosTraceAudit (Result := R) (some (.error (error, (state, history)))) :=
  Or.inr (Or.inl ⟨herror, hlast, acosPrefixOfAny _ hfound⟩)

private theorem acosBoolError {E S R : Type} (state : S)
    (history : List (MiddleCall (Error E) S)) (hne : history ≠ [])
    (hfail : (history.getLast hne).failure = none)
    (hdetail : (history.getLast hne).detail = "other")
    (hlabel : (history.getLast hne).label ∈
      ["isnanPositiveZero", "isnanNegativeZero", "isnanOther", "isinf",
        "equalSame", "equalZero", "equalInf", "equalNInf"])
    (hfound : acosWords.any (acosNextMatch (ExpReceiptTokens history.dropLast)
      (history.getLast hne).label (fun detail => detail == "true" || detail == "false")) = true) :
    AcosTraceAudit (Result := R) (some (.error (.typeError "if", (state, history)))) := by
  obtain ⟨word, detail, rest, hword, heq, hallowed⟩ := acosNextOfAny _ _ _ hfound
  refine Or.inr (Or.inr ⟨rfl, history.dropLast, history.getLast hne, word, detail, rest,
    (List.dropLast_concat_getLast hne).symm, hfail, hdetail, hlabel, hword, heq, ?_⟩)
  simpa using hallowed

private theorem acosPosZero {V : Type} (decode : V → Option F64) (value : V) :
    identicalFloat64 decode value Fl64.pzero = decide (AcosClassifyZero decode value = .positive) :=
  (acosZeroIdentities decode value).1

private theorem acosNegZero {V : Type} (decode : V → Option F64) (value : V) :
    identicalFloat64 decode value (F64.neg Fl64.pzero) = decide (AcosClassifyZero decode value = .negative) :=
  (acosZeroIdentities decode value).2

private theorem acosIndexOne : (JInt.lit .i64 1).val = 1 := by decide
private theorem acosIndexTwo : (JInt.lit .i64 2).val = 2 := by decide
private theorem acosIndexOneText : toString (JInt.lit .i64 1).val = "1" := by decide
private theorem acosIndexTwoText : toString (JInt.lit .i64 2).val = "2" := by decide
private theorem acosIndexZero : (JInt.lit .i64 0).val = 0 := by decide
private theorem acosIndexFour : (JInt.lit .i64 4).val = 4 := by decide
private theorem acosInf : ExpFloatLabel Fl64.inf = "equalInf" := by decide
private theorem acosNegInf : ExpFloatLabel (F64.neg Fl64.inf) = "equalNInf" := by decide

private theorem acosIteRun {E S A : Type} (p : Prop) [Decidable p]
    (yes no : MiddleM E S A) (state : S) :
    (if p then yes else no).run state = if p then yes.run state else no.run state := by
  by_cases h : p <;> simp only [h, ite_true, ite_false]

private theorem acosIteBind {E S A B : Type} (p : Prop) [Decidable p]
    (yes no : MiddleM E S A) (next : A → MiddleM E S B) (state : S) :
    ((if p then yes else no) >>= next).run state =
      if p then (yes >>= next).run state else (no >>= next).run state := by
  by_cases h : p <;> simp only [h, ite_true, ite_false]

open Lean Elab Tactic in
elab "acos_split_class" : tactic => withMainContext do
  let some term := (← getMainTarget).find? (fun e => e.isAppOfArity ``AcosClassifyZero 3)
    | throwError "No unresolved native zero classification"
  let term ← Term.exprToSyntax term
  evalTactic (← `(tactic|
    cases hclass : $term <;>
      simp_all (config := { failIfUnchanged := false }) only
        [AcosNaNLabel, decide_eq_true_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false]))

open Lean Elab Tactic in
elab "acos_step" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let .app _ observed := target | throwError "Expected an acos audit"
  let run := observed.consumeMData.headBeta
  let head := run.getAppFn'
  if head.isConstOf ``Option.some || head.isConstOf ``Option.none then
    throwError "The acos execution is complete"
  unless head.isConstOf ``MiddleM.run do
    return ← evalTactic (← `(tactic| split))
  let .app (.app _ action) _ := run | throwError "Expected an acos action and state"
  let action := action.consumeMData.headBeta
  let step : TSyntax `tactic ← match action.getAppFn' with
    | .const ``Bind.bind _ =>
        let .app (.app _ first) _ := action | throwError "Expected an acos bind"
        match first.consumeMData.headBeta.getAppFn' with
        | .const ``Bind.bind _ => `(tactic| rewrite [acosBindAssoc])
        | .const ``MiddleObserveInfo _ => `(tactic|
            (rewrite [acosCarryBind]; split <;> (rename_i hcall; clear hcall)))
        | .const ``ReopenedObserveIndex _ => `(tactic|
            (rewrite [acosIndexBind]; split <;> (rename_i hcall; clear hcall)))
        | .const ``getfieldFixed _ => `(tactic| (rewrite [acosReadBind]; split))
        | .const ``exponentialCondition _ => `(tactic|
            (rewrite [acosConditionBind]; split <;> try simp only [eq_self, Bool.false_eq_true,
              Bool.true_eq_false, Bool.true_and, Bool.false_and, decide_eq_true_eq, ite_true, ite_false]))
        | .const ``ite _ => `(tactic| (rewrite [acosIteBind]; split <;> try contradiction))
        | .const ``Pure.pure _ => `(tactic| rewrite [acosPureBind])
        | .const ``Functor.map _ => `(tactic| rewrite [map_eq_pure_bind])
        | _ => `(tactic| split)
    | .const ``LateReturned _ => `(tactic| (rewrite [acosConstructRun]; split))
    | .const ``ite _ => `(tactic| (rewrite [acosIteRun]; split <;> try contradiction))
    | .const ``Pure.pure _ => `(tactic| rewrite [acosPureRun])
    | .const ``Functor.map _ => `(tactic| rewrite [map_eq_pure_bind])
    | _ => `(tactic| split)
  evalTactic step

local macro "acos_replay" : tactic => `(tactic|
  (unfold arccosineComplex
   dsimp only [AcosObserve, ReopenedObserveIteration, LateObserved, LateObservedInfo,
     MiddleObserve, destructureTwo]
   simp only [acosIndexZero, acosIndexOne, acosIndexTwo, acosIndexFour,
     acosInf, acosNegInf, acosPosZero, acosNegZero, ite_true, ite_false]
   repeat' acos_step
   all_goals simp (config := { failIfUnchanged := false }) only
     [acosIndexOneText, acosIndexTwoText, List.nil_append, List.cons_append]))

local macro "acos_normalize_word" : tactic => `(tactic|
  (simp (config := { failIfUnchanged := false }) [ExpReceiptTokens, MiddlePredicateInfo]
   all_goals repeat' acos_split_class
   all_goals first | rfl | decide))

local macro "finish_acos_trace" : tactic => `(tactic|
  (first
   | exact True.intro
   | apply acosSuccess
   | refine acosSelectedError _ _ _ (List.cons_ne_nil _ _) rfl ?_
   | refine acosNativeError _ _ _ (by apply arcFieldResultError; assumption) ⟨_, rfl, by simp⟩ ?_
   | refine acosBoolError _ _ (List.cons_ne_nil _ _) rfl rfl ?_ ?_
   all_goals acos_normalize_word))

private def acosLabels (labels : List String) : Prop :=
  ∃ trace, AcosTraceValid trace ∧ labels = (AcosTraceTokens trace).map Prod.fst

private def acosLabelFacts {E S R : Type}
    (observation : Option (Except (Error E × MiddleWorld (Error E) S)
      (R × MiddleWorld (Error E) S))) : Prop :=
  match observation with
  | none => True
  | some (.ok (_, (_, history))) => acosLabels (MiddleLabels history)
  | some (.error (_, (_, history))) => MiddlePrefix acosLabels (MiddleLabels history)

private theorem acosTraceLabels {E S R : Type}
    (observed : Option (Except (Error E × MiddleWorld (Error E) S)
      (R × MiddleWorld (Error E) S))) (h : AcosTraceAudit observed) : acosLabelFacts observed := by
  cases observed with
  | none => exact True.intro
  | some outcome =>
      cases outcome with
      | ok pair =>
          rcases pair with ⟨value, state, history⟩
          rcases h with ⟨trace, hvalid, ht⟩
          exact ⟨trace, hvalid, by
            simpa [ExpReceiptTokens, MiddleLabels, List.map_map, Function.comp_def] using
              congrArg (List.map Prod.fst) ht⟩
      | error pair =>
          rcases pair with ⟨error, state, history⟩
          rcases h with h | h | h
          · rcases h with ⟨earlier, last, expected, detail, after, hh, _, hp, ht⟩
            rcases hp with ⟨trace, hvalid, htrace⟩
            refine ⟨after.map Prod.fst, trace, hvalid, ?_⟩
            rw [← htrace, ht, hh]
            simp [ExpReceiptTokens, MiddleLabels, List.map_map, List.append_assoc, Function.comp_def]
          · rcases h with ⟨_, _, expected, hp, suffix, hs⟩
            rcases hp with ⟨trace, hvalid, htrace⟩
            refine ⟨suffix.map Prod.fst, trace, hvalid, ?_⟩
            rw [← htrace, hs]
            simp [ExpReceiptTokens, MiddleLabels, List.map_map, Function.comp_def]
          · rcases h with ⟨_, earlier, last, expected, detail, after, hh, _, _, _, hp, ht, _⟩
            rcases hp with ⟨trace, hvalid, htrace⟩
            refine ⟨after.map Prod.fst, trace, hvalid, ?_⟩
            rw [← htrace, ht, hh]
            simp [ExpReceiptTokens, MiddleLabels, List.map_map, List.append_assoc, Function.comp_def]

private abbrev AcosObservation (E Ref V S : Type) :=
  Option (Except (Error E × AcosWorld E Ref V S) (V × AcosWorld E Ref V S))

private def acosStateAudit {E Ref V S : Type} (initial : (FieldHeap Ref V × S) × Option V)
    (observed : AcosObservation E Ref V S) : Prop :=
  match observed with
  | none => True
  | some (.ok (_, (final, history))) =>
      (∀ call ∈ history, call.failure = none) ∧ MiddleLastState initial final history
  | some (.error (error, (final, history))) =>
      (∃ earlier last, history = earlier ++ [last] ∧
        (∀ call ∈ earlier, call.failure = none) ∧ last.failure = some error ∧ final = last.after) ∨
      ((∀ call ∈ history, call.failure = none) ∧
        ExpLocalError error (MiddleLabels history) ∧ MiddleLastState initial final history)

private theorem acosStateFromLast {E S : Type} (error : Error E) (final : S)
    (history : List (MiddleCall (Error E) S)) (hne : history ≠ [])
    (hprior : ∀ receipt ∈ history.dropLast, receipt.failure = none)
    (hfailure : (history.getLast hne).failure = some error)
    (hfinal : final = (history.getLast hne).after) :
    ∃ earlier last, history = earlier ++ [last] ∧
      (∀ receipt ∈ earlier, receipt.failure = none) ∧ last.failure = some error ∧ final = last.after :=
  ⟨history.dropLast, history.getLast hne, (List.dropLast_concat_getLast hne).symm,
    hprior, hfailure, hfinal⟩

private theorem acosNaNNotFirst (c : AcosZeroClass) : AcosNaNLabel c ≠ "indexedFirst" := by
  cases c <;> decide

private theorem acosNaNNotNext (c : AcosZeroClass) : AcosNaNLabel c ≠ "indexedNext" := by
  cases c <;> decide

private def acosAudit {E Ref V S : Type} (initial : (FieldHeap Ref V × S) × Option V)
    (observed : AcosObservation E Ref V S) : Prop :=
  AcosTraceAudit observed ∧ acosStateAudit initial observed ∧
    LateFinalResult observed ∧ ReopenedIndexArguments observed

private theorem acosAudit_correct {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (ops : ArccosineOps (ReopenedBase E Ref V S) V) (z : Complex V)
    (heap : FieldHeap Ref V) (state : S) :
    acosAudit ((heap, state), none)
      ((arccosineComplex (E := E) view (AcosObserve ops) z).run (((heap, state), none), [])) := by
  acos_replay
  all_goals as_aux_lemma =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · finish_acos_trace
    · dsimp only [acosStateAudit] <;>
        first
        | (solve | simp [MiddleLastState, List.mem_cons])
        | (apply Or.inl
           refine acosStateFromLast _ _ _ ?_ ?_ ?_ ?_
           · simp
           · simp [List.mem_cons]
           · rfl
           · rfl)
        | (apply Or.inr
           refine ⟨?_, ?_, ?_⟩
           · simp [List.mem_cons]
           · first
             | exact Or.inl rfl
             | (apply Or.inr; constructor
                · apply arcFieldResultError; assumption
                · simp [MiddleLabels])
           · simp [MiddleLastState])
    · simp [LateFinalResult]
    · simp [ReopenedIndexArguments, MiddleOutcomeCheck, List.mem_cons,
        acosIndexOne, acosIndexTwo, acosNaNNotFirst, acosNaNNotNext]

private theorem acosTotalBind {E S A B : Type} (action : MiddleM E S A)
    (next : A → MiddleM E S B) (ha : MiddleTotal action) (hn : ∀ value, MiddleTotal (next value)) :
    MiddleTotal (action >>= next) := by
  intro state
  obtain ⟨outcome, ha⟩ := ha state
  cases outcome with
  | error error => exact ⟨.error error, by simp only [acosBindRun, ha]⟩
  | ok pair =>
      obtain ⟨value, after⟩ := pair
      obtain ⟨result, hrun⟩ := hn value after
      exact ⟨result, by simp only [acosBindRun, ha, hrun]⟩

private theorem acosTotalField {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (index : FieldIndex) :
    MiddleTotal (getfieldFixed (m := ReopenedObserved E Ref V S) (E := E) view value index) := by
  intro world
  cases h : (getfieldFixed (m := ReopenedObserved E Ref V S) (E := E) view value index).run world with
  | some outcome => exact ⟨outcome, rfl⟩
  | none =>
      have he := acosReadBind view value index (fun actual => pure actual) world
      simp only [acosBindRun, h] at he
      cases hf : arcFieldResult (E := E) world.1.1.1 view value index <;>
        simp [hf, acosPureRun] at he

private theorem acosTotalPure {E S A : Type} (value : A) :
    MiddleTotal (pure value : MiddleM E S A) := fun _ => ⟨_, rfl⟩

private theorem acosTotalCondition {E Ref V S : Type} (pred : PredicateValue V) :
    MiddleTotal (exponentialCondition (E := E) pred : ReopenedObserved E Ref V S Bool) := by
  intro world
  cases pred <;> exact ⟨_, rfl⟩

private theorem acosTotalCarry {E S A R : Type} (label : String) (detail : A → String)
    (action : MiddleM E S A) (ht : MiddleTotal action) :
    MiddleTotal (MiddleObserveInfo label detail (LateCarry (Result := R) action)) := by
  rintro ⟨⟨state, receipt⟩, history⟩
  obtain ⟨outcome, hr⟩ := ht state
  cases outcome <;> rename_i pair <;> cases pair <;>
    exact ⟨_, by simp [MiddleObserveInfo, LateCarry, hr] <;> rfl⟩

private theorem acosTotalIndex {E Ref V S : Type} (label : String) (index : JInt .i64)
    (action : ReopenedBase E Ref V S V) (ht : MiddleTotal action) :
    MiddleTotal (ReopenedObserveIndex label index action) := by
  rintro ⟨⟨state, receipt⟩, history⟩
  obtain ⟨outcome, hr⟩ := ht state
  cases outcome <;> rename_i pair <;> cases pair <;>
    exact ⟨_, by simp [ReopenedObserveIndex, LateCarry, hr] <;> rfl⟩

private theorem acosTotalConstruct {E S V : Type} (action : MiddleM E S V) (ht : MiddleTotal action) :
    MiddleTotal (LateReturned "construct" action) := by
  rintro ⟨⟨state, receipt⟩, history⟩
  obtain ⟨outcome, hr⟩ := ht state
  cases outcome <;> rename_i pair <;> cases pair <;>
    exact ⟨_, by simp [acosConstructRun, hr] <;> rfl⟩

private theorem acosTotal {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (ops : ArccosineOps (ReopenedBase E Ref V S) V) (z : Complex V) (ht : AcosOperationsTotal ops) :
    MiddleTotal (arccosineComplex (E := E) view (AcosObserve ops) z) := by
  rcases ht with ⟨hfloat, hreim, ⟨hfirst, hnext⟩, hnan, hinf, hsame, hzero, hfloatEq, hneg,
    habs, hpi, hdivideInt, hsubOne, haddOne, hsqrt, hreal, hatan, hmulInt, hconj, hmul,
    himag, hasinh, hsign, hsub, hconstruct⟩
  unfold arccosineComplex
  dsimp only [AcosObserve, ReopenedObserveIteration, LateObserved, LateObservedInfo,
    MiddleObserve, destructureTwo]
  repeat' (first
  | with_reducible apply acosTotalCarry
  | with_reducible apply acosTotalIndex
  | with_reducible apply acosTotalConstruct
  | with_reducible apply acosTotalField
  | with_reducible apply acosTotalCondition
  | with_reducible apply acosTotalPure
  | with_reducible apply acosTotalBind
  | split
  | exact hfloat _
  | exact hreim _
  | exact hfirst _ _
  | exact hnext _ _ _
  | exact hnan _
  | exact hinf _
  | exact hsame _ _
  | exact hzero _ _
  | exact hfloatEq _ _
  | exact hneg _
  | exact habs _
  | exact hpi _
  | exact hdivideInt _ _
  | exact hsubOne _ _
  | exact haddOne _ _
  | exact hsqrt _
  | exact hreal _
  | exact hatan _ _
  | exact hmulInt _ _
  | exact hconj _
  | exact hmul _ _
  | exact himag _
  | exact hasinh _
  | exact hsign _
  | exact hsub _ _
  | exact hconstruct _ _
  | (intro))

theorem AcosCompleteAuditReasonable_proven : AcosCompleteAudit := by
  intro E Ref V S view ops z heap state
  let observed := (arccosineComplex (E := E) view (AcosObserve ops) z).run (((heap, state), none), [])
  obtain ⟨ht, hs⟩ := acosAudit_correct view ops z heap state
  have hl := acosTraceLabels observed ht
  refine ⟨?_, ht, hs.2.1, hs.2.2, ?_⟩
  · change MiddleAudit acosLabels ExpLocalError ((heap, state), none) observed
    change acosStateAudit ((heap, state), none) observed ∧ _ at hs
    cases he : observed with
    | none => exact True.intro
    | some outcome =>
        rw [he] at hl hs
        cases outcome with
        | ok pair => obtain ⟨result, final, history⟩ := pair; exact ⟨hl, hs.1⟩
        | error pair => obtain ⟨error, final, history⟩ := pair; exact ⟨hl, hs.1⟩
  · intro hnone htotal
    obtain ⟨result, hr⟩ := acosTotal view ops z htotal (((heap, state), none), [])
    have h : none = some result := hnone.symm.trans hr
    cases h

theorem AcosCompleteAudit_proven : AcosCompleteAudit :=
  AcosCompleteAuditReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
