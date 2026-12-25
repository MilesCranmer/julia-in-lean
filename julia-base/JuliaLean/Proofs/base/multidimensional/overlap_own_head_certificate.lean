import JuliaLean.Proofs.base.multidimensional.index_overlap_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] overlapObservationError overlapObservationRangeError

private theorem middle_overlap_native_equal
    (left right : Models1Group6.NativePrechecked.IntegerValue) :
    Models1Group6.NativeOverlap.equal left right =
      decide (overlapIntegerMathematical left = overlapIntegerMathematical right) := by
  cases left with
  | bits leftType left =>
      cases right with
      | bits rightType right =>
          exact JuliaLean.Proofs.base.int.eq_eq left right
      | boolean right =>
          simp only [Models1Group6.NativeOverlap.equal, JuliaLean.Proofs.base.int.eq_eq,
            JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.rt_ofBool_val,
            overlapIntegerMathematical]
          rfl
  | boolean left =>
      cases right with
      | bits rightType right =>
          simp only [Models1Group6.NativeOverlap.equal, JuliaLean.Proofs.base.int.eq_eq,
            JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.rt_ofBool_val,
            overlapIntegerMathematical]
          rfl
      | boolean right => cases left <;> cases right <;> decide

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] overlapObservationError overlapObservationRangeError

private def middle_keeps_log {E S Event A : Type}
    (action : ExceptT E (StateT (S × List (S × S × Event)) Option) A) : Prop :=
  ∀ initial prior,
    match action.run (initial, prior) with
    | none => True
    | some (_, (_, records)) => ∃ suffix, records = prior ++ suffix

private theorem middle_flat_bind_run {E S A B : Type}
    (action : ExceptT E (StateT S Option) A)
    (next : A → ExceptT E (StateT S Option) B) (initial : S) :
    (action >>= next).run initial =
      match action.run initial with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => (next value).run final := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, StateT.pure]
  cases action initial with
  | none => rfl
  | some pair => rcases pair with ⟨reply, final⟩; cases reply <;> rfl

private theorem middle_keeps_pure {E S Event A : Type} (value : A) :
    middle_keeps_log (pure value : ExceptT E (StateT (S × List (S × S × Event)) Option) A) := by
  intro initial prior
  exact ⟨[], (List.append_nil prior).symm⟩

private theorem middle_keeps_throw {E S Event A : Type} (error : E) :
    middle_keeps_log
      (ExceptT.mk (fun state => some (.error error, state)) :
        ExceptT E (StateT (S × List (S × S × Event)) Option) A) := by
  intro initial prior
  exact ⟨[], (List.append_nil prior).symm⟩

private theorem middle_keeps_bind {E S Event A B : Type}
    (action : ExceptT E (StateT (S × List (S × S × Event)) Option) A)
    (next : A → ExceptT E (StateT (S × List (S × S × Event)) Option) B)
    (first : middle_keeps_log action) (rest : ∀ value, middle_keeps_log (next value)) :
    middle_keeps_log (action >>= next) := by
  intro initial prior
  rw [middle_flat_bind_run]
  have firstRun := first initial prior
  cases executed : action.run (initial, prior) with
  | none => trivial
  | some outcome =>
      rcases outcome with ⟨reply, after, records⟩
      simp only [executed] at firstRun
      cases reply with
      | error error => exact firstRun
      | ok value =>
          obtain ⟨suffix, rfl⟩ := firstRun
          dsimp only
          have nextRun := rest value after (prior ++ suffix)
          cases continued : (next value).run (after, prior ++ suffix) with
          | none => trivial
          | some outcome =>
              rcases outcome with ⟨reply, final, records⟩
              simp only [continued] at nextRun
              obtain ⟨remaining, rfl⟩ := nextRun
              exact ⟨suffix ++ remaining, List.append_assoc ..⟩

private theorem middle_keeps_observe {E S Event A : Type}
    (action : OverlapObservationM E S A)
    (event : Except (OverlapObservedError E) A → Event) :
    middle_keeps_log (observeOverlapAction action event) := by
  intro initial prior
  unfold observeOverlapAction
  simp only [ExceptT.run, ExceptT.mk]
  cases action initial with
  | none => trivial
  | some outcome =>
      rcases outcome with ⟨reply, final⟩
      exact ⟨[(initial, final, event reply)], rfl⟩

private theorem middle_keeps_truth {E S Event O : Type} (value : RegionTruth O) :
    middle_keeps_log
      (Models1Group6.maskRequireBool value :
        OverlapObservationM E (S × List (S × S × Event)) Bool) := by
  cases value with
  | bool value => exact middle_keeps_pure value
  | missing => exact middle_keeps_throw (E := OverlapObservedError E) (.inl (.inl .typeError))
  | other value => exact middle_keeps_throw (E := OverlapObservedError E) (.inl (.inl .typeError))

private theorem middle_keeps_decision {E S Event O : Type} (value : RegionTruth O) :
    middle_keeps_log
      (overlapDecision value :
        OverlapObservationM E (S × List (S × S × Event)) OverlapDecision) := by
  unfold overlapDecision
  apply middle_keeps_bind _ _ (middle_keeps_truth value)
  intro value
  cases value <;> exact middle_keeps_pure _

private theorem middle_keeps_equal {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapValue V) :
    middle_keeps_log (overlapEqual (observeOverlapOps ops) left right) := by
  cases left <;> cases right
  · exact middle_keeps_pure _
  all_goals exact middle_keeps_observe _ _

private theorem middle_keeps_arrays {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapArray A U R) :
    middle_keeps_log (overlapArraysDecision (observeOverlapOps ops) left right) := by
  unfold overlapArraysDecision
  apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
  intro leftLength
  apply middle_keeps_bind _ _ (middle_keeps_equal ops leftLength _)
  intro leftEqual
  apply middle_keeps_bind _ _ (middle_keeps_truth leftEqual)
  intro leftOne
  cases leftOne with
  | true =>
      apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
      intro value
      apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
      exact middle_keeps_decision
  | false =>
      apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
      intro rightLength
      apply middle_keeps_bind _ _ (middle_keeps_equal ops rightLength _)
      intro rightEqual
      apply middle_keeps_bind _ _ (middle_keeps_truth rightEqual)
      intro rightOne
      cases rightOne with
      | false => exact middle_keeps_pure _
      | true =>
          apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
          intro value
          apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
          exact middle_keeps_decision

private theorem middle_keeps_entry {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (entry : OverlapEntry V A U R) :
    middle_keeps_log (overlapEntryDecision (observeOverlapOps ops) entry) := by
  cases entry with
  | scalars left right =>
      apply middle_keeps_bind _ _ (middle_keeps_equal ops left right)
      exact middle_keeps_decision
  | scalarArray left right =>
      apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
      exact middle_keeps_decision
  | arrayScalar left right =>
      apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
      exact middle_keeps_decision
  | arrays left right => exact middle_keeps_arrays ops left right

private theorem middle_keeps_range_lift {E S Event A : Type}
    (action : JuliaLean.base.range.JlX A) :
    middle_keeps_log
      (regionConversionLift action :
        OverlapObservationM E (S × List (S × S × Event)) A) := by
  cases action with
  | ok value => exact middle_keeps_pure value
  | error error => exact middle_keeps_throw (E := OverlapObservedError E) (.inl (.inr error))

private theorem middle_keeps_maximum {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapValue V) :
    middle_keeps_log (overlapMaximum (observeOverlapOps ops) left right) := by
  cases left <;> cases right
  · apply middle_keeps_bind _ _ (middle_keeps_range_lift _)
    intro value
    exact middle_keeps_pure _
  all_goals exact middle_keeps_observe _ _

private theorem middle_keeps_minimum {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapValue V) :
    middle_keeps_log (overlapMinimum (observeOverlapOps ops) left right) := by
  cases left <;> cases right
  · apply middle_keeps_bind _ _ (middle_keeps_range_lift _)
    intro value
    exact middle_keeps_pure _
  all_goals exact middle_keeps_observe _ _

private theorem middle_keeps_le {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapValue V) :
    middle_keeps_log (overlapLessEqual (observeOverlapOps ops) left right) := by
  cases left <;> cases right
  · exact middle_keeps_pure _
  all_goals exact middle_keeps_observe _ _

private theorem middle_keeps_not {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O) (value : RegionTruth O) :
    middle_keeps_log (overlapNot (observeOverlapOps ops) value) := by
  cases value with
  | bool value => exact middle_keeps_pure _
  | missing => exact middle_keeps_pure _
  | other value => exact middle_keeps_observe _ _

private theorem middle_keeps_units {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O) (left right : U) :
    middle_keeps_log (overlapUnitsDecision (observeOverlapOps ops) left right) := by
  unfold overlapUnitsDecision
  apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
  intro leftFirst
  apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
  intro rightFirst
  apply middle_keeps_bind _ _ (middle_keeps_maximum ops leftFirst rightFirst)
  intro lower
  apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
  intro leftLast
  apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
  intro rightLast
  apply middle_keeps_bind _ _ (middle_keeps_minimum ops leftLast rightLast)
  intro upper
  apply middle_keeps_bind _ _ (middle_keeps_le ops lower upper)
  exact middle_keeps_decision

private theorem middle_keeps_ranges {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O) (left right : Sum U R) :
    middle_keeps_log (overlapRangesDecision (observeOverlapOps ops) left right) := by
  unfold overlapRangesDecision
  apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
  intro intersection
  apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
  intro empty
  apply middle_keeps_bind _ _ (middle_keeps_not ops empty)
  exact middle_keeps_decision

private theorem middle_keeps_dispatch {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : List (OverlapIndex V A U R C)) :
    middle_keeps_log (overlapDispatch (observeOverlapOps ops) left right) := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rw [overlapDispatch]; exact middle_keeps_pure _
      | cons head tail =>
          rw [overlapDispatch]
          cases Models1Group6.indicesOverlapLeftEmptyClosed head tail with
          | ok value => exact middle_keeps_pure _
          | error error => exact middle_keeps_throw (E := OverlapObservedError E) (.inl (.inl error))
  | cons left leftTail ih =>
      cases right with
      | nil =>
          rw [overlapDispatch]
          cases Models1Group6.indicesOverlapRightEmptyClosed left leftTail with
          | ok value => exact middle_keeps_pure _
          | error error => exact middle_keeps_throw (E := OverlapObservedError E) (.inl (.inl error))
      | cons right rightTail =>
          rw [overlapDispatch]
          by_cases custom : (overlapHasCustom (left :: leftTail) ||
              overlapHasCustom (right :: rightTail)) = true
          · simp only [custom, ↓reduceIte, observeOverlapOps]
            cases selected : ops.selected (left :: leftTail) (right :: rightTail) with
            | some action => exact middle_keeps_observe _ _
            | none =>
                simp only [Option.map_none]
                split <;> apply middle_keeps_bind
                all_goals first
                  | exact middle_keeps_units ops _ _
                  | exact middle_keeps_ranges ops _ _
                  | exact middle_keeps_arrays ops _ _
                  | exact middle_keeps_entry ops (.scalars _ _)
                  | exact middle_keeps_entry ops (.scalarArray _ _)
                  | exact middle_keeps_entry ops (.arrayScalar _ _)
                  | exact middle_keeps_pure _
                  | intro decision; cases decision
                    · exact ih rightTail
                    · exact middle_keeps_pure _
          · simp only [if_neg custom]
            split <;> apply middle_keeps_bind
            all_goals first
              | exact middle_keeps_units ops _ _
              | exact middle_keeps_ranges ops _ _
              | exact middle_keeps_arrays ops _ _
              | exact middle_keeps_entry ops (.scalars _ _)
              | exact middle_keeps_entry ops (.scalarArray _ _)
              | exact middle_keeps_entry ops (.arrayScalar _ _)
              | exact middle_keeps_pure _
              | intro decision; cases decision
                · exact ih rightTail
                · exact middle_keeps_pure _

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] overlapObservationError overlapObservationRangeError

private theorem middle_keeps_spec {E S Event A : Type}
    (action : ExceptT E (StateT (S × List (S × S × Event)) Option) A)
    (keeps : middle_keeps_log action) (initial : S)
    (prior : List (S × S × Event))
    (property : Except E A → List (S × S × Event) → Prop)
    (all : ∀ reply suffix, property reply (prior ++ suffix)) :
    match action.run (initial, prior) with
    | none => True
    | some (reply, (_, records)) => property reply records := by
  have invariant := keeps initial prior
  cases run : action.run (initial, prior) with
  | none => trivial
  | some outcome =>
      rcases outcome with ⟨reply, final, records⟩
      rw [run] at invariant
      obtain ⟨suffix, rfl⟩ := invariant
      exact all reply suffix

private theorem middle_observe_spec {E S Event A B : Type}
    (action : OverlapObservationM E S A)
    (event : Except (OverlapObservedError E) A → Event)
    (next : A → OverlapObservationM E (S × List (S × S × Event)) B)
    (keeps : ∀ value, middle_keeps_log (next value)) (initial : S)
    (prior : List (S × S × Event))
    (property : Except (OverlapObservedError E) B → List (S × S × Event) → Prop)
    (all : ∀ observed after reply suffix,
      property reply (prior ++ (initial, after, event observed) :: suffix)) :
    match (observeOverlapAction action event >>= next).run (initial, prior) with
    | none => True
    | some (reply, (_, records)) => property reply records := by
  rw [middle_flat_bind_run]
  unfold observeOverlapAction
  simp only [ExceptT.run, ExceptT.mk]
  cases action initial with
  | none => trivial
  | some outcome =>
      rcases outcome with ⟨reply, after⟩
      cases reply with
      | error error => exact all (.error error) after (.error error) []
      | ok value =>
          have verified := middle_keeps_spec _ (keeps value) after
            (prior ++ [(initial, after, event (.ok value))]) property (by
            intro reply suffix
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using
              all (.ok value) after reply suffix)
          dsimp only
          simp only [ExceptT.run] at verified
          cases h : next value (after, prior ++ [(initial, after, event (.ok value))]) with
          | none => trivial
          | some outcome =>
              rcases outcome with ⟨result, final, records⟩
              rw [h] at verified
              exact verified

private theorem middle_observe_overlap_bind {E S Event A B : Type}
    (action : OverlapObservationM E S A)
    (event : Except (OverlapObservedError E) A → Event)
    (next : A → OverlapObservationM E (S × List (S × S × Event)) B)
    (initial : S) (prior : List (S × S × Event)) :
    (observeOverlapAction action event >>= next).run (initial, prior) =
      match action.run initial with
      | none => none
      | some (.error error, final) =>
          some (.error error, (final, prior ++ [(initial, final, event (.error error))]))
      | some (.ok value, final) =>
          (next value).run (final, prior ++ [(initial, final, event (.ok value))]) := by
  rw [middle_flat_bind_run]
  unfold observeOverlapAction
  simp only [ExceptT.run, ExceptT.mk]
  cases action initial with
  | none => rfl
  | some pair => rcases pair with ⟨reply, final⟩; cases reply <;> rfl

private theorem middle_bind_if {m : Type → Type} [Monad m] {A B : Type}
    (condition : Bool) (yes no : m A) (next : A → m B) :
    ((if condition then yes else no) >>= next) =
      if condition then yes >>= next else no >>= next := by
  cases condition <;> rfl

private def middle_overlap_finish {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C)) : OverlapDecision →
      OverlapObservationM E (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O)
  | .recurse => overlapDispatch (observeOverlapOps ops) leftTail rightTail
  | .stop answer => pure (.bool answer)

private def middle_overlap_guard {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C)) (value : RegionTruth O) :=
  overlapDecision value >>= middle_overlap_finish ops leftTail rightTail

private def middle_overlap_read {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (source target : OverlapArray A U R) := do
  let value ← (observeOverlapOps ops).getindex source (int 1)
  let truth ← (observeOverlapOps ops).contains value target
  middle_overlap_guard ops leftTail rightTail truth

private def middle_overlap_right_length {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (left right : OverlapArray A U R) (length : OverlapValue V) := do
  let truth ← overlapEqual (observeOverlapOps ops) length (.native (.bits .i64 (int 1)))
  let singleton ← Models1Group6.maskRequireBool truth
  if singleton then middle_overlap_read ops leftTail rightTail right left
  else pure (Models1Group6.MaskTruth.bool true)

private def middle_overlap_left_length {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (left right : OverlapArray A U R) (length : OverlapValue V) := do
  let truth ← overlapEqual (observeOverlapOps ops) length (.native (.bits .i64 (int 1)))
  let singleton ← Models1Group6.maskRequireBool truth
  if singleton then middle_overlap_read ops leftTail rightTail left right
  else do
    let length ← (observeOverlapOps ops).length right
    middle_overlap_right_length ops leftTail rightTail left right length

private theorem middle_overlap_arrays_body {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (left right : OverlapArray A U R) :
    overlapMethod (observeOverlapOps ops) (.arrays left right) leftTail rightTail = (do
      let length ← (observeOverlapOps ops).length left
      middle_overlap_left_length ops leftTail rightTail left right length) := by
  simp only [overlapMethod, overlapEntryDecision, overlapArraysDecision,
    middle_overlap_left_length, middle_overlap_right_length, middle_overlap_read,
    middle_overlap_guard, middle_overlap_finish, bind_assoc, middle_bind_if, pure_bind]
  unfold middle_overlap_finish
  rfl

private theorem middle_keeps_finish {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C)) (decision : OverlapDecision) :
    middle_keeps_log (middle_overlap_finish ops leftTail rightTail decision) := by
  cases decision with
  | recurse => exact middle_keeps_dispatch ops leftTail rightTail
  | stop answer => exact middle_keeps_pure _

private theorem middle_keeps_guard {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C)) (value : RegionTruth O) :
    middle_keeps_log (middle_overlap_guard ops leftTail rightTail value) := by
  exact middle_keeps_bind _ _ (middle_keeps_decision value)
    (middle_keeps_finish ops leftTail rightTail)

private theorem middle_keeps_read {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C)) (left right : OverlapArray A U R) :
    middle_keeps_log (middle_overlap_read ops leftTail rightTail left right) := by
  apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
  intro value
  apply middle_keeps_bind _ _ (middle_keeps_observe _ _)
  exact middle_keeps_guard ops leftTail rightTail

private theorem middle_keeps_right_length {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (left right : OverlapArray A U R) (length : OverlapValue V) :
    middle_keeps_log (middle_overlap_right_length ops leftTail rightTail left right length) := by
  apply middle_keeps_bind _ _ (middle_keeps_equal ops length _)
  intro truth
  apply middle_keeps_bind _ _ (middle_keeps_truth truth)
  intro singleton
  cases singleton with
  | true => exact middle_keeps_read ops leftTail rightTail right left
  | false => exact middle_keeps_pure _

private theorem middle_array_prefix {E V A U R C I O : Type}
    (left right : OverlapArray A U R)
    (events : List (OverlapEvent E V A U R C I O))
    (actual : Except (OverlapObservedError E) (RegionTruth O))
    (length : Except (OverlapObservedError E) (OverlapValue V))
    (first : events[0]? = some (.length left length))
    (native : ∀ result, events[1]? = some (.getindex left (int 1) result) →
      ∃ value, length = .ok (.native value) ∧ overlapIntegerMathematical value = 1)
    (one : ∀ value, events[1]? = some (.getindex left (int 1) (.ok value)) →
      ∃ result, events[2]? = some (.contains value right result))
    (two : ∀ value, events[2]? = some (.getindex left (int 1) (.ok value)) →
      ∃ result, events[3]? = some (.contains value right result)) :
    OverlapEntryPrefix (.arrays left right) events actual := by
  refine ⟨length, first, native, ?_⟩
  intro position value present allowed
  rcases allowed with rfl | rfl
  · exact one value present
  · exact two value present

private theorem middle_native_one (value : Models1Group6.NativePrechecked.IntegerValue) :
    Models1Group6.NativeOverlap.equal value (.bits .i64 (int 1)) =
      decide (overlapIntegerMathematical value = 1) := by
  rw [middle_overlap_native_equal]
  rfl

private theorem middle_overlap_read_spec {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (source target : OverlapArray A U R) (initial : S)
    (prior : List (S × S × OverlapEvent E V A U R C I O))
    (property : Except (OverlapObservedError E) (RegionTruth O) →
      List (S × S × OverlapEvent E V A U R C I O) → Prop)
    (error : ∀ failure after,
      property (.error failure) (prior ++ [(initial, after, .getindex source (int 1) (.error failure))]))
    (success : ∀ value after returned afterMembership reply suffix,
      property reply (prior ++
        (initial, after, .getindex source (int 1) (.ok value)) ::
        (after, afterMembership, .contains value target returned) :: suffix)) :
    match (middle_overlap_read ops leftTail rightTail source target).run (initial, prior) with
    | none => True
    | some (reply, (_, records)) => property reply records := by
  unfold middle_overlap_read
  simp only [observeOverlapOps]
  rw [middle_observe_overlap_bind]
  cases called : (ops.getindex source (int 1)).run initial with
  | none => trivial
  | some outcome =>
      rcases outcome with ⟨reply, after⟩
      cases reply with
      | error failure => exact error failure after
      | ok value =>
          have verified := middle_observe_spec (ops.contains value target) (.contains value target)
            (middle_overlap_guard ops leftTail rightTail) (middle_keeps_guard ops leftTail rightTail)
            after (prior ++ [(initial, after, .getindex source (int 1) (.ok value))]) property (by
              intro returned afterMembership reply suffix
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                success value after returned afterMembership reply suffix)
          dsimp only
          cases h : (observeOverlapAction (ops.contains value target) (.contains value target) >>= middle_overlap_guard ops leftTail rightTail).run (after, prior ++ [(initial, after, .getindex source (int 1) (.ok value))]) with
          | none => trivial
          | some outcome =>
              rcases outcome with ⟨result, final, records⟩
              rw [h] at verified
              exact verified

private theorem middle_array_native_read {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (left right : OverlapArray A U R) (initial middle : S)
    (length : Models1Group6.NativePrechecked.IntegerValue)
    (one : overlapIntegerMathematical length = 1) :
    match (middle_overlap_read ops leftTail rightTail left right).run
        (middle, [(initial, middle, .length left (.ok (.native length)))]) with
    | none => True
    | some (reply, (_, records)) =>
        OverlapEntryPrefix (.arrays left right) (records.map fun record => record.2.2) reply := by
  apply middle_overlap_read_spec
  · intro failure after
    apply middle_array_prefix _ _ _ _ (.ok (.native length)) rfl
    · intro _ _
      exact ⟨length, rfl, one⟩
    · intro value present
      cases present
    · intro value present
      cases present
  · intro value after returned afterMembership reply suffix
    apply middle_array_prefix _ _ _ _ (.ok (.native length)) rfl
    · intro _ _
      exact ⟨length, rfl, one⟩
    · intro observed present
      have equal : value = observed := by simpa using present
      subst observed
      exact ⟨returned, rfl⟩
    · intro observed present
      cases present

private theorem middle_array_other_read {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (left right : OverlapArray A U R) (initial middle afterEqual : S)
    (length : V) :
    match (middle_overlap_read ops leftTail rightTail left right).run
        (afterEqual, [(initial, middle, .length left (.ok (.other length))),
          (middle, afterEqual, .equal (.other length) (.native (.bits .i64 (int 1))) (.ok (.bool true)))]) with
    | none => True
    | some (reply, (_, records)) =>
        OverlapEntryPrefix (.arrays left right) (records.map fun record => record.2.2) reply := by
  apply middle_overlap_read_spec
  · intro failure after
    apply middle_array_prefix _ _ _ _ (.ok (.other length)) rfl
    · intro result present
      cases present
    · intro value present
      cases present
    · intro value present
      cases present
  · intro value after returned afterMembership reply suffix
    apply middle_array_prefix _ _ _ _ (.ok (.other length)) rfl
    · intro result present
      cases present
    · intro observed present
      cases present
    · intro observed present
      have equal : value = observed := by simpa using present
      subst observed
      exact ⟨returned, rfl⟩

private theorem middle_array_right_read {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (left right : OverlapArray A U R) (initial middle afterLength : S)
    (leftLength rightLength : Models1Group6.NativePrechecked.IntegerValue) :
    match (middle_overlap_read ops leftTail rightTail right left).run
        (afterLength, [(initial, middle, .length left (.ok (.native leftLength))),
          (middle, afterLength, .length right (.ok (.native rightLength)))]) with
    | none => True
    | some (reply, (_, records)) =>
        OverlapEntryPrefix (.arrays left right) (records.map fun record => record.2.2) reply := by
  apply middle_overlap_read_spec
  · intro failure after
    apply middle_array_prefix _ _ _ _ (.ok (.native leftLength)) rfl
    · intro result present
      cases present
    · intro value present
      cases present
    · intro value present
      cases present
  · intro value after returned afterMembership reply suffix
    apply middle_array_prefix _ _ _ _ (.ok (.native leftLength)) rfl
    · intro result present
      cases present
    · intro observed present
      cases present
    · intro observed present
      have equal : right = left ∧ value = observed := by simpa using present
      rcases equal with ⟨rfl, rfl⟩
      exact ⟨returned, rfl⟩

private theorem middle_array_head {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (left right : OverlapArray A U R) (initial : S) :
    match (overlapMethod (observeOverlapOps ops) (.arrays left right) leftTail rightTail).run
        (initial, []) with
    | none => True
    | some (reply, (_, records)) =>
        OverlapEntryPrefix (.arrays left right) (records.map fun record => record.2.2) reply := by
  rw [middle_overlap_arrays_body]
  simp only [observeOverlapOps]
  rw [middle_observe_overlap_bind]
  cases called : (ops.length left).run initial with
  | none => trivial
  | some outcome =>
      rcases outcome with ⟨reply, middle⟩
      cases reply with
      | error failure =>
          apply middle_array_prefix _ _ _ _ (.error failure) rfl
          · intro result present; cases present
          · intro value present; cases present
          · intro value present; cases present
      | ok length =>
          cases length with
          | native length =>
              by_cases one : overlapIntegerMathematical length = 1
              · simpa only [middle_overlap_left_length, overlapEqual, middle_native_one,
                  one, decide_true, Models1Group6.maskRequireBool, pure_bind, ↓reduceIte, List.nil_append]
                  using middle_array_native_read ops leftTail rightTail left right initial middle length one
              · simp only [middle_overlap_left_length, overlapEqual, middle_native_one,
                  one, decide_false, Models1Group6.maskRequireBool, pure_bind, Bool.false_eq_true,
                  ↓reduceIte, observeOverlapOps]
                rw [middle_observe_overlap_bind]
                cases second : (ops.length right).run middle with
                | none => trivial
                | some outcome =>
                    rcases outcome with ⟨reply, afterLength⟩
                    cases reply with
                    | error failure =>
                        apply middle_array_prefix _ _ _ _ (.ok (.native length)) rfl
                        · intro result present; cases present
                        · intro value present; cases present
                        · intro value present; cases present
                    | ok rightLength =>
                        cases rightLength with
                        | native rightLength =>
                            by_cases rightOne : overlapIntegerMathematical rightLength = 1
                            · simpa only [middle_overlap_right_length, overlapEqual, middle_native_one,
                                rightOne, decide_true, Models1Group6.maskRequireBool, pure_bind, ↓reduceIte,
                                List.nil_append, List.cons_append]
                                using middle_array_right_read ops leftTail rightTail left right
                                  initial middle afterLength length rightLength
                            · simp only [middle_overlap_right_length, overlapEqual, middle_native_one,
                                rightOne, decide_false, Models1Group6.maskRequireBool, pure_bind,
                                Bool.false_eq_true, ↓reduceIte]
                              apply middle_array_prefix _ _ _ _ (.ok (.native length)) rfl
                              · intro result present; cases present
                              · intro value present; cases present
                              · intro value present; cases present
                        | other rightLength =>
                            unfold middle_overlap_right_length
                            simp only [overlapEqual, observeOverlapOps]
                            let next (truth : RegionTruth O) := do
                              let singleton ← Models1Group6.maskRequireBool truth
                              if singleton then middle_overlap_read ops leftTail rightTail right left
                              else pure (.bool true)
                            let prior : List (S × S × OverlapEvent E V A U R C I O) :=
                              [] ++ [(initial, middle, .length left (.ok (.native length)))] ++
                                [(middle, afterLength, .length right (.ok (.other rightLength)))]
                            have keeps : ∀ truth, middle_keeps_log (next truth) := by
                              intro truth
                              apply middle_keeps_bind _ _ (middle_keeps_truth truth)
                              intro singleton
                              cases singleton with
                              | true => exact middle_keeps_read ops leftTail rightTail right left
                              | false => exact middle_keeps_pure _
                            have verified := middle_observe_spec
                              (ops.equal (.other rightLength) (.native (.bits .i64 (int 1))))
                              (.equal (.other rightLength) (.native (.bits .i64 (int 1))))
                              next keeps afterLength prior
                              (fun reply records => OverlapEntryPrefix (.arrays left right)
                                (records.map fun record => record.2.2) reply) (by
                                  intro returned afterEqual reply suffix
                                  apply middle_array_prefix _ _ _ _ (.ok (.native length)) rfl
                                  · intro result present; cases present
                                  · intro value present; cases present
                                  · intro value present; cases present)
                            cases h : (observeOverlapAction
                                (ops.equal (.other rightLength) (.native (.bits .i64 (int 1))))
                                (.equal (.other rightLength) (.native (.bits .i64 (int 1)))) >>= next).run
                                (afterLength, prior) with
                            | none => trivial
                            | some outcome =>
                                rcases outcome with ⟨result, final, records⟩
                                rw [h] at verified
                                exact verified
          | other length =>
              unfold middle_overlap_left_length
              simp only [overlapEqual, observeOverlapOps]
              rw [middle_observe_overlap_bind]
              cases equal : (ops.equal (.other length) (.native (.bits .i64 (int 1)))).run middle with
              | none => trivial
              | some outcome =>
                  rcases outcome with ⟨reply, afterEqual⟩
                  cases reply with
                  | error failure =>
                      apply middle_array_prefix _ _ _ _ (.ok (.other length)) rfl
                      · intro result present; cases present
                      · intro value present; cases present
                      · intro value present; cases present
                  | ok truth =>
                      cases truth with
                      | missing =>
                          apply middle_array_prefix _ _ _ _ (.ok (.other length)) rfl
                          · intro result present; cases present
                          · intro value present; cases present
                          · intro value present; cases present
                      | other other =>
                          apply middle_array_prefix _ _ _ _ (.ok (.other length)) rfl
                          · intro result present; cases present
                          · intro value present; cases present
                          · intro value present; cases present
                      | bool truth =>
                          cases truth with
                          | true =>
                              simpa only [Models1Group6.maskRequireBool, pure_bind, ↓reduceIte,
                                List.nil_append, List.cons_append]
                                using middle_array_other_read ops leftTail rightTail left right
                                  initial middle afterEqual length
                          | false =>
                              simp only [Models1Group6.maskRequireBool, pure_bind, Bool.false_eq_true,
                                ↓reduceIte, observeOverlapOps]
                              let prior : List (S × S × OverlapEvent E V A U R C I O) :=
                                [] ++ [(initial, middle, .length left (.ok (.other length)))] ++
                                  [(middle, afterEqual, .equal (.other length) (.native (.bits .i64 (int 1)))
                                    (.ok (.bool false)))]
                              have verified := middle_observe_spec (ops.length right) (.length right)
                                (middle_overlap_right_length ops leftTail rightTail left right)
                                (middle_keeps_right_length ops leftTail rightTail left right) afterEqual prior
                                (fun reply records => OverlapEntryPrefix (.arrays left right)
                                  (records.map fun record => record.2.2) reply) (by
                                    intro returned afterLength reply suffix
                                    apply middle_array_prefix _ _ _ _ (.ok (.other length)) rfl
                                    · intro result present; cases present
                                    · intro value present; cases present
                                    · intro value present; cases present)
                              cases h : (observeOverlapAction (ops.length right) (.length right) >>=
                                  middle_overlap_right_length ops leftTail rightTail left right).run
                                  (afterEqual, prior) with
                              | none => trivial
                              | some outcome =>
                                  rcases outcome with ⟨result, final, records⟩
                                  rw [h] at verified
                                  exact verified

private theorem middle_scalar_head {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C))
    (left right : OverlapValue V) (initial : S) :
    match (observeOverlapAction (ops.equal left right) (.equal left right) >>=
        middle_overlap_guard ops leftTail rightTail).run (initial, []) with
    | none => True
    | some (reply, (_, records)) =>
        ∃ result, (records.map fun record => record.2.2)[0]? = some (.equal left right result) ∧
          (result = .ok (.bool false) → records.length = 1 ∧ reply = .ok (.bool false)) := by
  rw [middle_observe_overlap_bind]
  cases called : (ops.equal left right).run initial with
  | none => trivial
  | some outcome =>
      rcases outcome with ⟨reply, afterEqual⟩
      cases reply with
      | error error => exact ⟨.error error, rfl, by intro impossible; cases impossible⟩
      | ok truth =>
          cases truth with
          | missing => exact ⟨.ok .missing, rfl, by intro impossible; cases impossible⟩
          | other other => exact ⟨.ok (.other other), rfl, by intro impossible; cases impossible⟩
          | bool truth =>
              cases truth with
              | false => exact ⟨.ok (.bool false), rfl, by intro _; exact ⟨rfl, rfl⟩⟩
              | true =>
                  change (match (overlapDispatch (observeOverlapOps ops) leftTail rightTail).run
                      (afterEqual, [(initial, afterEqual, .equal left right (.ok (.bool true)))]) with
                    | none => True
                    | some (reply, (_, records)) => _)
                  have verified := middle_keeps_spec _ (middle_keeps_dispatch ops leftTail rightTail) afterEqual
                    [(initial, afterEqual, .equal left right (.ok (.bool true)))]
                    (fun reply records => ∃ result,
                      (records.map (fun record => record.2.2))[0]? = some (.equal left right result) ∧
                      (result = .ok (.bool false) → records.length = 1 ∧ reply = .ok (.bool false)))
                    (by
                      intro reply suffix
                      exact ⟨.ok (.bool true), rfl, by intro impossible; cases impossible⟩)
                  cases h : (overlapDispatch (observeOverlapOps ops) leftTail rightTail).run (afterEqual, [(initial, afterEqual, .equal left right (.ok (.bool true)))]) with
                  | none => trivial
                  | some outcome =>
                      rcases outcome with ⟨result, final, records⟩
                      rw [h] at verified
                      exact verified

private theorem middle_overlap_own_head : OverlapOwnHeadProtocol := by
  intro E S V A U R C I O ops entry leftTail rightTail initial _ _
  cases entry with
  | arrays left right => exact middle_array_head ops leftTail rightTail left right initial
  | scalarArray value array =>
      simp only [overlapMethod, overlapEntryDecision, observeOverlapOps, bind_assoc]
      change (match (observeOverlapAction (ops.contains value array) (.contains value array) >>=
          middle_overlap_guard ops leftTail rightTail).run (initial, []) with
        | none => True
        | some (reply, (_, records)) => _)
      have verified := middle_observe_spec (ops.contains value array) (.contains value array) (middle_overlap_guard ops leftTail rightTail)
        (middle_keeps_guard ops leftTail rightTail) initial []
        (fun reply records => OverlapEntryPrefix (.scalarArray value array)
          (records.map fun record => record.2.2) reply)
        (by intro returned after reply suffix; exact ⟨returned, rfl⟩)
      cases h : (observeOverlapAction (ops.contains value array) (.contains value array) >>= middle_overlap_guard ops leftTail rightTail).run (initial, []) with
      | none => trivial
      | some outcome =>
          rcases outcome with ⟨result, final, records⟩
          rw [h] at verified
          exact verified
  | arrayScalar array value =>
      simp only [overlapMethod, overlapEntryDecision, observeOverlapOps, bind_assoc]
      change (match (observeOverlapAction (ops.contains value array) (.contains value array) >>=
          middle_overlap_guard ops leftTail rightTail).run (initial, []) with
        | none => True
        | some (reply, (_, records)) => _)
      have verified := middle_observe_spec (ops.contains value array) (.contains value array) (middle_overlap_guard ops leftTail rightTail)
        (middle_keeps_guard ops leftTail rightTail) initial []
        (fun reply records => OverlapEntryPrefix (.arrayScalar array value)
          (records.map fun record => record.2.2) reply)
        (by intro returned after reply suffix; exact ⟨returned, rfl⟩)
      cases h : (observeOverlapAction (ops.contains value array) (.contains value array) >>= middle_overlap_guard ops leftTail rightTail).run (initial, []) with
      | none => trivial
      | some outcome =>
          rcases outcome with ⟨result, final, records⟩
          rw [h] at verified
          exact verified
  | scalars left right =>
      cases left with
      | native left =>
          cases right with
          | native right =>
              cases (overlapMethod (observeOverlapOps ops) (.scalars (.native left) (.native right))
                leftTail rightTail).run (initial, []) with
              | none => trivial
              | some outcome => rcases outcome with ⟨reply, final, records⟩; trivial
          | other right =>
              simp only [overlapMethod, overlapEntryDecision, overlapEqual, observeOverlapOps,
                bind_assoc, OverlapEntryPrefix, List.length_map]
              have result := middle_scalar_head ops leftTail rightTail (.native left) (.other right) initial
              unfold middle_overlap_guard middle_overlap_finish at result
              exact result
      | other left =>
          cases right with
          | native right =>
              simp only [overlapMethod, overlapEntryDecision, overlapEqual, observeOverlapOps,
                bind_assoc, OverlapEntryPrefix, List.length_map]
              have result := middle_scalar_head ops leftTail rightTail (.other left) (.native right) initial
              unfold middle_overlap_guard middle_overlap_finish at result
              exact result
          | other right =>
              simp only [overlapMethod, overlapEntryDecision, overlapEqual, observeOverlapOps,
                bind_assoc, OverlapEntryPrefix, List.length_map]
              have result := middle_scalar_head ops leftTail rightTail (.other left) (.other right) initial
              unfold middle_overlap_guard middle_overlap_finish at result
              exact result

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem OverlapOwnHeadProtocolReasonable_proven : OverlapOwnHeadProtocolReasonable :=
  OverlapOwnHeadProtocolReasonable_weaken middle_overlap_own_head

theorem OverlapOwnHeadProtocol_proven : OverlapOwnHeadProtocol :=
  middle_overlap_own_head

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

private theorem middle_access_thread_cons {S Event : Type} (initial middle final : S)
    (event : Event) (records : List (S × S × Event))
    (thread : AccessStateThread middle final records) :
    AccessStateThread initial final ((initial, middle, event) :: records) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro record last
    cases records with
    | nil =>
        have same : (initial, middle, event) = record := Option.some.inj last
        subst record
        exact thread.1
    | cons first rest => exact thread.2.1 record last
  · intro k left right hleft hright
    cases k with
    | zero =>
        have same : (initial, middle, event) = left := Option.some.inj hleft
        subst left
        cases records with
        | nil => cases hright
        | cons first rest =>
            have same : first = right := Option.some.inj hright
            subst right
            exact thread.1.symm
    | succ k => exact thread.2.2 k left right hleft hright

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] indexObservationError

private theorem middle_region_access {S Event : Type} (initial final : S)
    (records : List (S × S × Event)) :
    RegionConversionStateThread initial final records ↔ AccessStateThread initial final records := by
  constructor
  · intro thread
    refine ⟨?_, ?_, thread.2.2.1⟩
    · cases records with
      | nil => exact thread.1 rfl
      | cons first rest => exact thread.2.1 first rfl
    · intro record last
      exact (thread.2.2.2 record last).symm
  · intro thread
    refine ⟨?_, ?_, thread.2.2, ?_⟩
    · intro empty
      subst records
      exact thread.1
    · intro record present
      cases records with
      | nil => cases present
      | cons first rest =>
          have same : first = record := Option.some.inj present
          subst record
          exact thread.1
    · intro record last
      exact (thread.2.1 record last).symm

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] overlapObservationError overlapObservationRangeError

private def middleOverlapStop {E V A U R C I O : Type} :
    OverlapEvent E V A U R C I O → Option (Except (OverlapObservedError E) (RegionTruth O))
  | .selected _ _ reply => some reply
  | .equal _ _ (.error error) | .contains _ _ (.error error)
  | .length _ (.error error) | .getindex _ _ (.error error)
  | .first _ (.error error) | .last _ (.error error)
  | .maximum _ _ (.error error) | .minimum _ _ (.error error)
  | .lessEqual _ _ (.error error) | .intersect _ _ (.error error)
  | .isempty _ (.error error) | .logicalNot _ (.error error) => some (.error error)
  | .equal _ _ (.ok .missing) | .equal _ _ (.ok (.other _))
  | .contains _ _ (.ok .missing) | .contains _ _ (.ok (.other _))
  | .lessEqual _ _ (.ok .missing) | .lessEqual _ _ (.ok (.other _))
  | .logicalNot _ (.ok .missing) | .logicalNot _ (.ok (.other _))
  | .isempty _ (.ok .missing) => some (.error (.inl (.inl .typeError)))
  | .contains _ _ (.ok (.bool false)) | .lessEqual _ _ (.ok (.bool false))
  | .logicalNot _ (.ok (.bool false)) | .isempty _ (.ok (.bool true)) =>
      some (.ok (.bool false))
  | _ => none

private def middleOverlapTerminal {E V A U R C I O : Type}
    (events : List (OverlapEvent E V A U R C I O))
    (reply : Except (OverlapObservedError E) (RegionTruth O)) : Prop :=
  ∀ position event, events[position]? = some event → ∀ stopped,
    middleOverlapStop event = some stopped → position + 1 = events.length ∧ reply = stopped

private def middleOverlapAllowed {E V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop) :
    OverlapEvent E V A U R C I O → Prop
  | .length receiver _ => receiver ∈ arrays
  | .getindex receiver index _ => receiver ∈ arrays ∧ index = int 1
  | .contains _ receiver _ => receiver ∈ arrays
  | .first receiver _ | .last receiver _ => receiver ∈ units
  | .selected left right _ => selection left right
  | _ => True

private def middleOverlapFollowing {E V A U R C I O : Type}
    (event : OverlapEvent E V A U R C I O)
    (following : Option (OverlapEvent E V A U R C I O)) : Prop :=
  match event with
  | .intersect _ _ (.ok intersection) => ∃ reply, following = some (.isempty intersection reply)
  | .isempty _ (.ok (.other value)) => ∃ reply, following = some (.logicalNot value reply)
  | _ => True

private def middleOverlapTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (initial final : S) (reply : Except (OverlapObservedError E) (RegionTruth O))
    (records : List (S × S × OverlapEvent E V A U R C I O)) : Prop :=
  AccessStateThread initial final records ∧
  middleOverlapTerminal (records.map (fun record => record.2.2)) reply ∧
  (∀ event ∈ records.map (fun record => record.2.2), middleOverlapAllowed arrays units selection event) ∧
  (∀ position event, (records.map (fun record => record.2.2))[position]? = some event →
    middleOverlapFollowing event ((records.map (fun record => record.2.2))[position + 1]?))

private theorem middleOverlapTerminalTail {E V A U R C I O : Type}
    (head : OverlapEvent E V A U R C I O) (tail : List (OverlapEvent E V A U R C I O))
    (reply : Except (OverlapObservedError E) (RegionTruth O))
    (terminal : middleOverlapTerminal (head :: tail) reply) :
    middleOverlapTerminal tail reply := by
  intro position event present stopped stop
  have atTail := terminal (position + 1) event present stopped stop
  refine ⟨?_, atTail.2⟩
  have lengthEq := atTail.1
  simp only [List.length_cons] at lengthEq
  omega

private theorem middleOverlapTraceEmpty {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (state : S) (reply : Except (OverlapObservedError E) (RegionTruth O)) :
    middleOverlapTrace (I := I) arrays units selection state state reply [] := by
  simp [middleOverlapTrace, AccessStateThread, middleOverlapTerminal]

private theorem middleOverlapTraceCons {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (initial middle final : S) (event : OverlapEvent E V A U R C I O)
    (reply : Except (OverlapObservedError E) (RegionTruth O))
    (records : List (S × S × OverlapEvent E V A U R C I O))
    (safe : middleOverlapStop event = none)
    (allowed : middleOverlapAllowed arrays units selection event)
    (next : middleOverlapFollowing event ((records.map (fun record => record.2.2))[0]?))
    (tail : middleOverlapTrace arrays units selection middle final reply records) :
    middleOverlapTrace arrays units selection initial final reply ((initial, middle, event) :: records) := by
  refine ⟨middle_access_thread_cons initial middle final event records tail.1, ?_, ?_, ?_⟩
  · intro position observed present stopped stop
    cases position with
    | zero =>
        have same : event = observed := Option.some.inj present
        subst observed
        rw [safe] at stop
        cases stop
    | succ position =>
        have last := tail.2.1 position observed present stopped stop
        exact ⟨by simpa only [List.length_cons, List.length_map, Nat.add_assoc] using
          congrArg (fun n => n + 1) last.1, last.2⟩
  · intro observed present
    rcases List.mem_cons.mp present with same | later
    · subst observed; exact allowed
    · exact tail.2.2.1 observed later
  · intro position observed present
    cases position with
    | zero =>
        have same : event = observed := Option.some.inj present
        subst observed
        exact next
    | succ position => exact tail.2.2.2 position observed present

private theorem middleOverlapTraceOne {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (initial final : S) (event : OverlapEvent E V A U R C I O)
    (reply : Except (OverlapObservedError E) (RegionTruth O))
    (stops : ∀ stopped, middleOverlapStop event = some stopped → reply = stopped)
    (allowed : middleOverlapAllowed arrays units selection event)
    (next : middleOverlapFollowing event none) :
    middleOverlapTrace arrays units selection initial final reply [(initial, final, event)] := by
  refine ⟨dimensionStateThread_one _ _ _, ?_, ?_, ?_⟩
  · intro position observed present stopped stop
    cases position with
    | zero =>
        have same : event = observed := Option.some.inj present
        subst observed
        exact ⟨rfl, stops stopped stop⟩
    | succ position => cases present
  · intro observed present
    have same : observed = event := by simpa using present
    subst observed
    exact allowed
  · intro position observed present
    cases position with
    | zero =>
        have same : event = observed := Option.some.inj present
        subst observed
        exact next
    | succ position => cases present

private theorem middleOverlapErrorStop {E V A U R C I O : Type}
    (event : OverlapEvent E V A U R C I O) (error : OverlapObservedError E)
    (failed : overlapEventError event = some error) :
    middleOverlapStop event = some (.error error) := by
  cases event with
  | equal a b reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | contains a b reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | length a reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | getindex a b reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | first a reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | last a reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | maximum a b reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | minimum a b reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | lessEqual a b reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | intersect a b reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | isempty a reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | logicalNot a reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]
  | selected a b reply => cases reply <;> simp_all [overlapEventError, middleOverlapStop]

private theorem middleOverlapTruthStop {E V A U R C I O : Type}
    (event : OverlapEvent E V A U R C I O) (value : RegionTruth O)
    (observed : overlapAssertedTruth event = some value) (bad : ¬ OverlapTruthIsBool value) :
    middleOverlapStop event = some (.error (.inl (.inl .typeError))) := by
  cases event with
  | equal a b reply =>
      cases reply with
      | error error => cases observed
      | ok actual =>
          have same : actual = value := Option.some.inj observed
          subst actual
          cases value <;> simp_all [OverlapTruthIsBool, middleOverlapStop]
  | contains a b reply =>
      cases reply with
      | error error => cases observed
      | ok actual =>
          have same : actual = value := Option.some.inj observed
          subst actual
          cases value <;> simp_all [OverlapTruthIsBool, middleOverlapStop]
  | lessEqual a b reply =>
      cases reply with
      | error error => cases observed
      | ok actual =>
          have same : actual = value := Option.some.inj observed
          subst actual
          cases value <;> simp_all [OverlapTruthIsBool, middleOverlapStop]
  | logicalNot a reply =>
      cases reply with
      | error error => cases observed
      | ok actual =>
          have same : actual = value := Option.some.inj observed
          subst actual
          cases value <;> simp_all [OverlapTruthIsBool, middleOverlapStop]
  | length _ _ | getindex _ _ _ | first _ _ | last _ _ | maximum _ _ _
  | minimum _ _ _ | intersect _ _ _ | isempty _ _ | selected _ _ _ => cases observed

private theorem middleOverlapTerminalPublic {E V A U R C I O : Type}
    (events : List (OverlapEvent E V A U R C I O))
    (reply : Except (OverlapObservedError E) (RegionTruth O))
    (terminal : middleOverlapTerminal events reply) : OverlapTerminalObservations events reply := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro position event error present failed
    exact terminal position event present (.error error) (middleOverlapErrorStop event error failed)
  · intro position event value present observed bad
    exact terminal position event present _ (middleOverlapTruthStop event value observed bad)
  · intro position value array present
    exact terminal position _ present _ rfl
  · intro position left right present
    exact terminal position _ present _ rfl
  · intro position intersection present
    exact terminal position _ present _ rfl
  · intro position intersection present
    exact terminal position _ present _ rfl
  · intro position value present
    exact terminal position _ present _ rfl
  · intro position left right result present
    exact terminal position _ present result rfl

private theorem middleOverlapSelectedCount {E V A U R C I O : Type}
    (events : List (OverlapEvent E V A U R C I O))
    (reply : Except (OverlapObservedError E) (RegionTruth O))
    (terminal : middleOverlapTerminal events reply) :
    (events.filterMap (fun event => match event with | .selected _ _ _ => some () | _ => none)).length ≤ 1 := by
  revert terminal
  induction events with
  | nil => intro terminal; simp
  | cons event events ih =>
      intro terminal
      have remaining := ih (middleOverlapTerminalTail event events reply terminal)
      cases event <;> try simpa only [List.filterMap_cons] using remaining
      rename_i left right result
      have last := (terminal 0 (.selected left right result) rfl result rfl).1
      have empty : events = [] := by
        cases events with
        | nil => rfl
        | cons head tail => simp only [List.length_cons] at last; omega
      subst events
      simp

private def middleOverlapRun {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (action : OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O)) : Prop :=
  ∀ initial prior,
    match action.run (initial, prior) with
    | none => True
    | some (reply, (final, records)) => ∃ fresh, records = prior ++ fresh ∧
        middleOverlapTrace arrays units selection initial final reply fresh

private theorem middleOverlapPure {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (value : RegionTruth O) : middleOverlapRun (E := E) (S := S) (I := I)
      arrays units selection (pure value) := by
  intro initial prior
  exact ⟨[], (List.append_nil prior).symm,
    middleOverlapTraceEmpty arrays units selection initial (.ok value)⟩

private theorem middleOverlapThrow {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (error : OverlapObservedError E) : middleOverlapRun (E := E) (S := S) (I := I) (O := O)
      arrays units selection (ExceptT.mk fun state => some (.error error, state)) := by
  intro initial prior
  exact ⟨[], (List.append_nil prior).symm,
    middleOverlapTraceEmpty arrays units selection initial (.error error)⟩

private theorem middleOverlapRead {E S V A U R C I O X : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (action : OverlapObservationM E S X)
    (event : Except (OverlapObservedError E) X → OverlapEvent E V A U R C I O)
    (next : X → OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O))
    (allowed : ∀ reply, middleOverlapAllowed arrays units selection (event reply))
    (errorEvent : ∀ error, middleOverlapStop (event (.error error)) = some (.error error))
    (safe : ∀ value, middleOverlapStop (event (.ok value)) = none)
    (following : ∀ reply after, middleOverlapFollowing (event reply) after)
    (remaining : ∀ value, middleOverlapRun arrays units selection (next value)) :
    middleOverlapRun arrays units selection (observeOverlapAction action event >>= next) := by
  intro initial prior
  rw [middle_observe_overlap_bind]
  cases action.run initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, middle⟩
      cases reply with
      | error error =>
          refine ⟨[(initial, middle, event (.error error))], rfl,
            middleOverlapTraceOne arrays units selection initial middle _ _ ?_
              (allowed (.error error)) (following (.error error) none)⟩
          intro stopped equal
          rw [errorEvent error] at equal
          exact Option.some.inj equal
      | ok value =>
          dsimp only
          have invariant := remaining value middle (prior ++ [(initial, middle, event (.ok value))])
          cases executed : (next value).run (middle, prior ++ [(initial, middle, event (.ok value))]) with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final, records⟩
              rw [executed] at invariant
              obtain ⟨fresh, assembly, trace⟩ := invariant
              refine ⟨(initial, middle, event (.ok value)) :: fresh, ?_,
                middleOverlapTraceCons arrays units selection initial middle final _ reply fresh
                  (safe value) (allowed (.ok value)) (following (.ok value) _) trace⟩
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using assembly

private def middleOverlapReturn {E S V A U R C I O : Type}
    (reply : Except (OverlapObservedError E) (RegionTruth O)) :
    OverlapObservationM E (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O) :=
  ExceptT.mk fun state => some (reply, state)

private def middleOverlapRecordedRun {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (initial middle : S) (prior : List (S × S × OverlapEvent E V A U R C I O))
    (event : OverlapEvent E V A U R C I O)
    (action : OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O)) : Prop :=
  match action.run (middle, prior ++ [(initial, middle, event)]) with
  | none => True
  | some (reply, (final, records)) => ∃ fresh, records = prior ++ fresh ∧
      middleOverlapTrace arrays units selection initial final reply fresh

private theorem middleOverlapContinue {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (initial middle : S) (prior : List (S × S × OverlapEvent E V A U R C I O))
    (event : OverlapEvent E V A U R C I O)
    (action : OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O))
    (safe : middleOverlapStop event = none)
    (allowed : middleOverlapAllowed arrays units selection event)
    (following : ∀ after, middleOverlapFollowing event after)
    (remaining : middleOverlapRun arrays units selection action) :
    middleOverlapRecordedRun arrays units selection initial middle prior event action := by
  have invariant := remaining middle (prior ++ [(initial, middle, event)])
  unfold middleOverlapRecordedRun
  cases executed : action.run (middle, prior ++ [(initial, middle, event)]) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final, records⟩
      rw [executed] at invariant
      obtain ⟨fresh, assembly, trace⟩ := invariant
      refine ⟨(initial, middle, event) :: fresh, ?_,
        middleOverlapTraceCons arrays units selection initial middle final event reply fresh
          safe allowed (following _) trace⟩
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using assembly

private theorem middleOverlapRecordedReturn {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (initial final : S) (prior : List (S × S × OverlapEvent E V A U R C I O))
    (event : OverlapEvent E V A U R C I O)
    (reply : Except (OverlapObservedError E) (RegionTruth O))
    (stops : ∀ stopped, middleOverlapStop event = some stopped → reply = stopped)
    (allowed : middleOverlapAllowed arrays units selection event)
    (following : middleOverlapFollowing event none) :
    middleOverlapRecordedRun arrays units selection initial final prior event
      (middleOverlapReturn reply) := by
  exact ⟨[(initial, final, event)], rfl,
    middleOverlapTraceOne arrays units selection initial final event reply stops allowed following⟩

private def middleOverlapSwitch {E S V A U R C I O : Type} (value : RegionTruth O)
    (next : Bool → OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O)) := do
  let truth ← Models1Group6.maskRequireBool value
  next truth

private theorem middleOverlapControl {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (action : OverlapObservationM E S (RegionTruth O))
    (event : Except (OverlapObservedError E) (RegionTruth O) → OverlapEvent E V A U R C I O)
    (next : Bool → OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O))
    (allowed : ∀ reply, middleOverlapAllowed arrays units selection (event reply))
    (following : ∀ reply after, middleOverlapFollowing (event reply) after)
    (errors : ∀ error, middleOverlapStop (event (.error error)) = some (.error error))
    (missing : middleOverlapStop (event (.ok .missing)) = some (.error (.inl (.inl .typeError))))
    (other : ∀ value, middleOverlapStop (event (.ok (.other value))) = some (.error (.inl (.inl .typeError))))
    (boolean : ∀ truth initial middle prior,
      middleOverlapRecordedRun arrays units selection initial middle prior
        (event (.ok (.bool truth))) (next truth)) :
    middleOverlapRun arrays units selection
      (observeOverlapAction action event >>= fun value => middleOverlapSwitch value next) := by
  intro initial prior
  rw [middle_observe_overlap_bind]
  cases action.run initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final⟩
      cases reply with
      | error error =>
          refine ⟨[(initial, final, event (.error error))], rfl,
            middleOverlapTraceOne arrays units selection initial final _ _ ?_
              (allowed (.error error)) (following (.error error) none)⟩
          intro stopped equal
          rw [errors error] at equal
          exact Option.some.inj equal
      | ok value =>
          cases value with
          | bool truth => exact boolean truth initial final prior
          | missing =>
              apply middleOverlapRecordedReturn arrays units selection initial final prior _ _
              · intro stopped equal
                rw [missing] at equal
                exact Option.some.inj equal
              · exact allowed (.ok .missing)
              · exact following (.ok .missing) none
          | other value =>
              apply middleOverlapRecordedReturn arrays units selection initial final prior _ _
              · intro stopped equal
                rw [other value] at equal
                exact Option.some.inj equal
              · exact allowed (.ok (.other value))
              · exact following (.ok (.other value)) none

private theorem middleOverlapEqualControl {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapValue V)
    (next : Bool → OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O))
    (remaining : ∀ truth, middleOverlapRun arrays units selection (next truth)) :
    middleOverlapRun arrays units selection
      (overlapEqual (observeOverlapOps ops) left right >>= fun value => middleOverlapSwitch value next) := by
  cases left with
  | native left =>
      cases right with
      | native right => exact remaining (Models1Group6.NativeOverlap.equal left right)
      | other right =>
          apply middleOverlapControl arrays units selection (ops.equal (.native left) (.other right))
            (.equal (.native left) (.other right)) next
          · intro reply; trivial
          · intro reply after; trivial
          · intro error; rfl
          · rfl
          · intro value; rfl
          · intro truth initial middle prior
            exact middleOverlapContinue arrays units selection initial middle prior _ _ rfl trivial
              (by intro after; trivial) (remaining truth)
  | other left =>
      apply middleOverlapControl arrays units selection (ops.equal (.other left) right)
        (.equal (.other left) right) next
      · intro reply; trivial
      · intro reply after; trivial
      · intro error; rfl
      · rfl
      · intro value; rfl
      · intro truth initial middle prior
        exact middleOverlapContinue arrays units selection initial middle prior _ _ rfl trivial
          (by intro after; trivial) (remaining truth)

private theorem middleOverlapGuardRead {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (action : OverlapObservationM E S (RegionTruth O))
    (event : Except (OverlapObservedError E) (RegionTruth O) → OverlapEvent E V A U R C I O)
    (next : OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O))
    (remaining : middleOverlapRun arrays units selection next)
    (allowed : ∀ reply, middleOverlapAllowed arrays units selection (event reply))
    (following : ∀ reply after, middleOverlapFollowing (event reply) after)
    (errors : ∀ error, middleOverlapStop (event (.error error)) = some (.error error))
    (missing : middleOverlapStop (event (.ok .missing)) = some (.error (.inl (.inl .typeError))))
    (other : ∀ value, middleOverlapStop (event (.ok (.other value))) = some (.error (.inl (.inl .typeError))))
    (falseStop : middleOverlapStop (event (.ok (.bool false))) = some (.ok (.bool false)))
    (trueSafe : middleOverlapStop (event (.ok (.bool true))) = none) :
    middleOverlapRun arrays units selection
      (observeOverlapAction action event >>= fun value =>
        middleOverlapSwitch value (fun truth => if truth then next else pure (.bool false))) := by
  apply middleOverlapControl arrays units selection action event _ allowed following errors missing other
  intro truth initial middle prior
  cases truth with
  | true =>
      exact middleOverlapContinue arrays units selection initial middle prior _ _ trueSafe
        (allowed (.ok (.bool true))) (following (.ok (.bool true))) remaining
  | false =>
      apply middleOverlapRecordedReturn arrays units selection initial middle prior _ _
      · intro stopped equal
        rw [falseStop] at equal
        exact Option.some.inj equal
      · exact allowed (.ok (.bool false))
      · exact following (.ok (.bool false)) none

private theorem middleOverlapGuardEq {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : List (OverlapIndex V A U R C)) (value : RegionTruth O) :
    middle_overlap_guard ops left right value = middleOverlapSwitch value
      (fun truth => if truth then overlapDispatch (observeOverlapOps ops) left right
        else pure (.bool false)) := by
  simp only [middle_overlap_guard, overlapDecision, middle_overlap_finish,
    middleOverlapSwitch, bind_assoc, middle_bind_if, pure_bind]

private theorem middleOverlapContainsTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : List (OverlapIndex V A U R C)) (value : OverlapValue V)
    (array : OverlapArray A U R) (present : array ∈ arrays)
    (remaining : middleOverlapRun arrays units selection (overlapDispatch (observeOverlapOps ops) left right)) :
    middleOverlapRun arrays units selection (do
      let truth ← (observeOverlapOps ops).contains value array
      middle_overlap_guard ops left right truth) := by
  simp only [middleOverlapGuardEq]
  apply middleOverlapGuardRead arrays units selection (ops.contains value array) (.contains value array)
    _ remaining
  · intro reply; exact present
  · intro reply after; trivial
  · intro error; rfl
  · rfl
  · intro value; rfl
  · rfl
  · rfl

private theorem middleOverlapReadArrayTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : List (OverlapIndex V A U R C))
    (source target : OverlapArray A U R) (sourceIn : source ∈ arrays) (targetIn : target ∈ arrays)
    (remaining : middleOverlapRun arrays units selection (overlapDispatch (observeOverlapOps ops) left right)) :
    middleOverlapRun arrays units selection (middle_overlap_read ops left right source target) := by
  unfold middle_overlap_read
  apply middleOverlapRead arrays units selection (ops.getindex source (int 1))
    (.getindex source (int 1))
  · intro reply; exact ⟨sourceIn, rfl⟩
  · intro error; rfl
  · intro value; rfl
  · intro reply after; trivial
  · intro value
    exact middleOverlapContainsTrace arrays units selection ops left right value target targetIn remaining

private theorem middleOverlapRightLengthTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : List (OverlapIndex V A U R C))
    (source target : OverlapArray A U R) (sourceIn : source ∈ arrays) (targetIn : target ∈ arrays)
    (length : OverlapValue V)
    (remaining : middleOverlapRun arrays units selection (overlapDispatch (observeOverlapOps ops) left right)) :
    middleOverlapRun arrays units selection (middle_overlap_right_length ops left right source target length) := by
  unfold middle_overlap_right_length
  apply middleOverlapEqualControl arrays units selection ops length (.native (.bits .i64 (int 1)))
  intro truth
  cases truth with
  | false => exact middleOverlapPure arrays units selection (.bool true)
  | true => exact middleOverlapReadArrayTrace arrays units selection ops left right target source targetIn sourceIn remaining

private theorem middleOverlapLeftLengthTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : List (OverlapIndex V A U R C))
    (source target : OverlapArray A U R) (sourceIn : source ∈ arrays) (targetIn : target ∈ arrays)
    (length : OverlapValue V)
    (remaining : middleOverlapRun arrays units selection (overlapDispatch (observeOverlapOps ops) left right)) :
    middleOverlapRun arrays units selection (middle_overlap_left_length ops left right source target length) := by
  unfold middle_overlap_left_length
  apply middleOverlapEqualControl arrays units selection ops length (.native (.bits .i64 (int 1)))
  intro truth
  cases truth with
  | true => exact middleOverlapReadArrayTrace arrays units selection ops left right source target sourceIn targetIn remaining
  | false =>
      apply middleOverlapRead arrays units selection (ops.length target) (.length target)
      · intro reply; exact targetIn
      · intro error; rfl
      · intro value; rfl
      · intro reply after; trivial
      · intro length
        exact middleOverlapRightLengthTrace arrays units selection ops left right source target sourceIn targetIn length remaining

private theorem middleOverlapArraysTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : List (OverlapIndex V A U R C))
    (source target : OverlapArray A U R) (sourceIn : source ∈ arrays) (targetIn : target ∈ arrays)
    (remaining : middleOverlapRun arrays units selection (overlapDispatch (observeOverlapOps ops) left right)) :
    middleOverlapRun arrays units selection
      (overlapMethod (observeOverlapOps ops) (.arrays source target) left right) := by
  rw [middle_overlap_arrays_body]
  apply middleOverlapRead arrays units selection (ops.length source) (.length source)
  · intro reply; exact sourceIn
  · intro error; rfl
  · intro value; rfl
  · intro reply after; trivial
  · intro length
    exact middleOverlapLeftLengthTrace arrays units selection ops left right source target sourceIn targetIn length remaining

private def middleOverlapInputAllowed {V A U R C : Type}
    (arrays : List (OverlapArray A U R)) (units : List U) : OverlapIndex V A U R C → Prop
  | .array (.unit range) => .unit range ∈ arrays ∧ range ∈ units
  | .array array => array ∈ arrays
  | _ => True

private theorem middleOverlapArrayAllowed {V A U R C : Type}
    (arrays : List (OverlapArray A U R)) (units : List U) (array : OverlapArray A U R)
    (allowed : middleOverlapInputAllowed (V := V) (C := C) arrays units (.array array)) :
    array ∈ arrays := by
  cases array with
  | unit range => exact allowed.1
  | range range => exact allowed
  | array array => exact allowed

private theorem middleOverlapEntryTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (entry : OverlapEntry V A U R) (left right : List (OverlapIndex V A U R C))
    (leftAllowed : middleOverlapInputAllowed arrays units (overlapEntryHeads (C := C) entry).1)
    (rightAllowed : middleOverlapInputAllowed arrays units (overlapEntryHeads (C := C) entry).2)
    (remaining : middleOverlapRun arrays units selection (overlapDispatch (observeOverlapOps ops) left right)) :
    middleOverlapRun arrays units selection (overlapMethod (observeOverlapOps ops) entry left right) := by
  cases entry with
  | scalars a b =>
      simp only [overlapMethod, overlapEntryDecision, bind_assoc]
      change middleOverlapRun arrays units selection
        (overlapEqual (observeOverlapOps ops) a b >>= fun truth => middle_overlap_guard ops left right truth)
      simp only [middleOverlapGuardEq]
      apply middleOverlapEqualControl arrays units selection ops a b
      intro truth
      cases truth with
      | true => exact remaining
      | false => exact middleOverlapPure arrays units selection (.bool false)
  | scalarArray a b =>
      simp only [overlapMethod, overlapEntryDecision, bind_assoc]
      exact middleOverlapContainsTrace arrays units selection ops left right a b
        (middleOverlapArrayAllowed arrays units b rightAllowed) remaining
  | arrayScalar a b =>
      simp only [overlapMethod, overlapEntryDecision, bind_assoc]
      exact middleOverlapContainsTrace arrays units selection ops left right b a
        (middleOverlapArrayAllowed arrays units a leftAllowed) remaining
  | arrays a b =>
      exact middleOverlapArraysTrace arrays units selection ops left right a b
        (middleOverlapArrayAllowed arrays units a leftAllowed)
        (middleOverlapArrayAllowed arrays units b rightAllowed) remaining

private theorem middleOverlapMaximumTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapValue V)
    (next : OverlapValue V → OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O))
    (remaining : ∀ value, middleOverlapRun arrays units selection (next value)) :
    middleOverlapRun arrays units selection (overlapMaximum (observeOverlapOps ops) left right >>= next) := by
  cases left with
  | native a =>
      cases right with
      | native b =>
          cases result : Models1Group6.NativeOverlap.maximum a b with
          | error error =>
              simp only [overlapMaximum, result, regionConversionLift]
              exact middleOverlapThrow arrays units selection (.inl (.inr error))
          | ok value =>
              simpa only [overlapMaximum, result, regionConversionLift, pure_bind] using remaining (.native value)
      | other b =>
          apply middleOverlapRead arrays units selection (ops.maximum (.native a) (.other b))
            (.maximum (.native a) (.other b)) next
          · intro reply; trivial
          · intro error; rfl
          · intro value; rfl
          · intro reply after; trivial
          · exact remaining
  | other a =>
      apply middleOverlapRead arrays units selection (ops.maximum (.other a) right)
        (.maximum (.other a) right) next
      · intro reply; trivial
      · intro error; rfl
      · intro value; rfl
      · intro reply after; trivial
      · exact remaining

private theorem middleOverlapMinimumTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapValue V)
    (next : OverlapValue V → OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O))
    (remaining : ∀ value, middleOverlapRun arrays units selection (next value)) :
    middleOverlapRun arrays units selection (overlapMinimum (observeOverlapOps ops) left right >>= next) := by
  cases left with
  | native a =>
      cases right with
      | native b =>
          cases result : Models1Group6.NativeOverlap.minimum a b with
          | error error =>
              simp only [overlapMinimum, result, regionConversionLift]
              exact middleOverlapThrow arrays units selection (.inl (.inr error))
          | ok value =>
              simpa only [overlapMinimum, result, regionConversionLift, pure_bind] using remaining (.native value)
      | other b =>
          apply middleOverlapRead arrays units selection (ops.minimum (.native a) (.other b))
            (.minimum (.native a) (.other b)) next
          · intro reply; trivial
          · intro error; rfl
          · intro value; rfl
          · intro reply after; trivial
          · exact remaining
  | other a =>
      apply middleOverlapRead arrays units selection (ops.minimum (.other a) right)
        (.minimum (.other a) right) next
      · intro reply; trivial
      · intro error; rfl
      · intro value; rfl
      · intro reply after; trivial
      · exact remaining

private theorem middleOverlapLessEqualTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapValue V)
    (next : OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O))
    (remaining : middleOverlapRun arrays units selection next) :
    middleOverlapRun arrays units selection
      (overlapLessEqual (observeOverlapOps ops) left right >>= fun value =>
        middleOverlapSwitch value (fun truth => if truth then next else pure (.bool false))) := by
  cases left with
  | native a =>
      cases right with
      | native b =>
          simp only [overlapLessEqual]
          cases Models1Group6.NativeOverlap.lessEqual a b with
          | true => exact remaining
          | false => exact middleOverlapPure arrays units selection (.bool false)
      | other b =>
          apply middleOverlapGuardRead arrays units selection (ops.lessEqual (.native a) (.other b))
            (.lessEqual (.native a) (.other b)) next remaining
          · intro reply; trivial
          · intro reply after; trivial
          · intro error; rfl
          · rfl
          · intro value; rfl
          · rfl
          · rfl
  | other a =>
      apply middleOverlapGuardRead arrays units selection (ops.lessEqual (.other a) right)
        (.lessEqual (.other a) right) next remaining
      · intro reply; trivial
      · intro reply after; trivial
      · intro error; rfl
      · rfl
      · intro value; rfl
      · rfl
      · rfl

private theorem middleOverlapUnitsTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : List (OverlapIndex V A U R C)) (a b : U)
    (leftIn : a ∈ units) (rightIn : b ∈ units)
    (remaining : middleOverlapRun arrays units selection (overlapDispatch (observeOverlapOps ops) left right)) :
    middleOverlapRun arrays units selection
      (overlapUnitsDecision (observeOverlapOps ops) a b >>= middle_overlap_finish ops left right) := by
  simp only [overlapUnitsDecision, bind_assoc]
  apply middleOverlapRead arrays units selection (ops.first a) (.first a)
  · intro reply; exact leftIn
  · intro error; rfl
  · intro value; rfl
  · intro reply after; trivial
  · intro leftFirst
    apply middleOverlapRead arrays units selection (ops.first b) (.first b)
    · intro reply; exact rightIn
    · intro error; rfl
    · intro value; rfl
    · intro reply after; trivial
    · intro rightFirst
      apply middleOverlapMaximumTrace arrays units selection ops leftFirst rightFirst
      intro lower
      apply middleOverlapRead arrays units selection (ops.last a) (.last a)
      · intro reply; exact leftIn
      · intro error; rfl
      · intro value; rfl
      · intro reply after; trivial
      · intro leftLast
        apply middleOverlapRead arrays units selection (ops.last b) (.last b)
        · intro reply; exact rightIn
        · intro error; rfl
        · intro value; rfl
        · intro reply after; trivial
        · intro rightLast
          apply middleOverlapMinimumTrace arrays units selection ops leftLast rightLast
          intro upper
          change middleOverlapRun arrays units selection
            (overlapLessEqual (observeOverlapOps ops) lower upper >>= fun value =>
              middle_overlap_guard ops left right value)
          simp only [middleOverlapGuardEq]
          exact middleOverlapLessEqualTrace arrays units selection ops lower upper _ remaining

private theorem middleOverlapContinueMany {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (initial middle : S) (prior heads : List (S × S × OverlapEvent E V A U R C I O))
    (action : OverlapObservationM E
      (S × List (S × S × OverlapEvent E V A U R C I O)) (RegionTruth O))
    (remaining : middleOverlapRun arrays units selection action)
    (prepend : ∀ final reply records, middleOverlapTrace arrays units selection middle final reply records →
      middleOverlapTrace arrays units selection initial final reply (heads ++ records)) :
    match action.run (middle, prior ++ heads) with
    | none => True
    | some (reply, (final, records)) => ∃ fresh, records = prior ++ fresh ∧
        middleOverlapTrace arrays units selection initial final reply fresh := by
  have invariant := remaining middle (prior ++ heads)
  cases executed : action.run (middle, prior ++ heads) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final, records⟩
      rw [executed] at invariant
      obtain ⟨fresh, assembly, trace⟩ := invariant
      exact ⟨heads ++ fresh, by simpa only [List.append_assoc] using assembly,
        prepend final reply fresh trace⟩

private theorem middleOverlapRangeTwo {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (initial middle final : S) (left right : Sum U R) (intersection : I)
    (empty : Except (OverlapObservedError E) (RegionTruth O))
    (reply : Except (OverlapObservedError E) (RegionTruth O))
    (stops : ∀ stopped, middleOverlapStop (.isempty intersection empty : OverlapEvent E V A U R C I O) = some stopped → reply = stopped)
    (follows : middleOverlapFollowing (.isempty intersection empty : OverlapEvent E V A U R C I O) none) :
    middleOverlapTrace arrays units selection initial final reply
      [(initial, middle, .intersect left right (.ok intersection)),
       (middle, final, .isempty intersection empty)] := by
  apply middleOverlapTraceCons arrays units selection initial middle final
    (.intersect left right (.ok intersection)) reply _ rfl trivial
  · exact ⟨empty, rfl⟩
  · exact middleOverlapTraceOne arrays units selection middle final _ reply stops trivial follows

private theorem middleOverlapRangeThree {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (initial s1 s2 final : S) (left right : Sum U R) (intersection : I) (value : O)
    (negated reply : Except (OverlapObservedError E) (RegionTruth O))
    (stops : ∀ stopped, middleOverlapStop (.logicalNot value negated : OverlapEvent E V A U R C I O) = some stopped → reply = stopped) :
    middleOverlapTrace arrays units selection initial final reply
      [(initial, s1, .intersect left right (.ok intersection)),
       (s1, s2, .isempty intersection (.ok (.other value))),
       (s2, final, .logicalNot value negated)] := by
  apply middleOverlapTraceCons arrays units selection initial s1 final
    (.intersect left right (.ok intersection)) reply _ rfl trivial
  · exact ⟨.ok (.other value), rfl⟩
  · apply middleOverlapTraceCons arrays units selection s1 s2 final
      (.isempty intersection (.ok (.other value))) reply _ rfl trivial
    · exact ⟨negated, rfl⟩
    · exact middleOverlapTraceOne arrays units selection s2 final _ reply stops trivial trivial

private theorem middleOverlapRangesTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftTail rightTail : List (OverlapIndex V A U R C)) (left right : Sum U R)
    (remaining : middleOverlapRun arrays units selection
      (overlapDispatch (observeOverlapOps ops) leftTail rightTail)) :
    middleOverlapRun arrays units selection
      (overlapRangesDecision (observeOverlapOps ops) left right >>=
        middle_overlap_finish ops leftTail rightTail) := by
  intro initial prior
  simp only [overlapRangesDecision, observeOverlapOps, bind_assoc]
  rw [middle_observe_overlap_bind]
  cases (ops.intersect left right).run initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, s1⟩
      cases reply with
      | error error =>
          exact ⟨[(initial, s1, .intersect left right (.error error))], rfl,
            middleOverlapTraceOne arrays units selection initial s1 _ (.error error)
              (by intro stopped equal; exact Option.some.inj equal) trivial trivial⟩
      | ok intersection =>
          dsimp only
          rw [middle_observe_overlap_bind]
          cases (ops.isempty intersection).run s1 with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, s2⟩
              cases reply with
              | error error =>
                  refine ⟨[(initial, s1, .intersect left right (.ok intersection)),
                    (s1, s2, .isempty intersection (.error error))], ?_, ?_⟩
                  · simp [List.append_assoc]
                  · exact middleOverlapRangeTwo arrays units selection initial s1 s2 left right intersection
                      (.error error) (.error error) (by intro stopped equal; exact Option.some.inj equal) trivial
              | ok empty =>
                  cases empty with
                  | missing =>
                      refine ⟨[(initial, s1, .intersect left right (.ok intersection)),
                        (s1, s2, .isempty intersection (.ok .missing))], ?_, ?_⟩
                      · simp [List.append_assoc]
                      · exact middleOverlapRangeTwo arrays units selection initial s1 s2 left right intersection
                          (.ok .missing) (.error (.inl (.inl .typeError)))
                          (by intro stopped equal; exact Option.some.inj equal) trivial
                  | bool empty =>
                      cases empty with
                      | true =>
                          refine ⟨[(initial, s1, .intersect left right (.ok intersection)),
                            (s1, s2, .isempty intersection (.ok (.bool true)))], ?_, ?_⟩
                          · simp [List.append_assoc]
                          · exact middleOverlapRangeTwo arrays units selection initial s1 s2 left right intersection
                              (.ok (.bool true)) (.ok (.bool false))
                              (by intro stopped equal; exact Option.some.inj equal) trivial
                      | false =>
                          simp only [overlapNot, JuliaLean.base.bool.notBool, overlapDecision,
                            Models1Group6.maskRequireBool, pure_bind, ↓reduceIte, middle_overlap_finish]
                          simp only [List.append_assoc]
                          apply middleOverlapContinueMany arrays units selection initial s2 prior
                            [(initial, s1, .intersect left right (.ok intersection)),
                             (s1, s2, .isempty intersection (.ok (.bool false)))] _ remaining
                          intro final reply records trace
                          apply middleOverlapTraceCons arrays units selection initial s1 final
                            (.intersect left right (.ok intersection)) reply _ rfl trivial
                          · exact ⟨.ok (.bool false), rfl⟩
                          · exact middleOverlapTraceCons arrays units selection s1 s2 final
                              (.isempty intersection (.ok (.bool false))) reply records rfl trivial trivial trace
                  | other value =>
                      simp only [overlapNot, bind_assoc]
                      rw [middle_observe_overlap_bind]
                      cases (ops.logicalNot value).run s2 with
                      | none => trivial
                      | some pair =>
                          rcases pair with ⟨reply, s3⟩
                          cases reply with
                          | error error =>
                              refine ⟨[(initial, s1, .intersect left right (.ok intersection)),
                                (s1, s2, .isempty intersection (.ok (.other value))),
                                (s2, s3, .logicalNot value (.error error))], ?_, ?_⟩
                              · simp [List.append_assoc]
                              · exact middleOverlapRangeThree arrays units selection initial s1 s2 s3 left right intersection
                                  value (.error error) (.error error) (by intro stopped equal; exact Option.some.inj equal)
                          | ok negated =>
                              cases negated with
                              | missing =>
                                  refine ⟨[(initial, s1, .intersect left right (.ok intersection)),
                                    (s1, s2, .isempty intersection (.ok (.other value))),
                                    (s2, s3, .logicalNot value (.ok .missing))], ?_, ?_⟩
                                  · simp [List.append_assoc]
                                  · exact middleOverlapRangeThree arrays units selection initial s1 s2 s3 left right intersection
                                      value (.ok .missing) (.error (.inl (.inl .typeError)))
                                      (by intro stopped equal; exact Option.some.inj equal)
                              | other other =>
                                  refine ⟨[(initial, s1, .intersect left right (.ok intersection)),
                                    (s1, s2, .isempty intersection (.ok (.other value))),
                                    (s2, s3, .logicalNot value (.ok (.other other)))], ?_, ?_⟩
                                  · simp [List.append_assoc]
                                  · exact middleOverlapRangeThree arrays units selection initial s1 s2 s3 left right intersection
                                      value (.ok (.other other)) (.error (.inl (.inl .typeError)))
                                      (by intro stopped equal; exact Option.some.inj equal)
                              | bool truth =>
                                  cases truth with
                                  | false =>
                                      refine ⟨[(initial, s1, .intersect left right (.ok intersection)),
                                        (s1, s2, .isempty intersection (.ok (.other value))),
                                        (s2, s3, .logicalNot value (.ok (.bool false)))], ?_, ?_⟩
                                      · simp [List.append_assoc]
                                      · exact middleOverlapRangeThree arrays units selection initial s1 s2 s3 left right intersection
                                          value (.ok (.bool false)) (.ok (.bool false))
                                          (by intro stopped equal; exact Option.some.inj equal)
                                  | true =>
                                      simp only [overlapDecision, Models1Group6.maskRequireBool,
                                        pure_bind, ↓reduceIte, middle_overlap_finish, List.append_assoc]
                                      apply middleOverlapContinueMany arrays units selection initial s3 prior
                                        [(initial, s1, .intersect left right (.ok intersection)),
                                         (s1, s2, .isempty intersection (.ok (.other value))),
                                         (s2, s3, .logicalNot value (.ok (.bool true)))] _ remaining
                                      intro final reply records trace
                                      apply middleOverlapTraceCons arrays units selection initial s1 final
                                        (.intersect left right (.ok intersection)) reply _ rfl trivial
                                      · exact ⟨.ok (.other value), rfl⟩
                                      · apply middleOverlapTraceCons arrays units selection s1 s2 final
                                          (.isempty intersection (.ok (.other value))) reply _ rfl trivial
                                        · exact ⟨.ok (.bool true), rfl⟩
                                        · exact middleOverlapTraceCons arrays units selection s2 s3 final
                                            (.logicalNot value (.ok (.bool true))) reply records rfl trivial trivial trace

private def middleOverlapDefaultBody {E S V A U R C I O : Type}
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapIndex V A U R C) (leftTail rightTail : List (OverlapIndex V A U R C)) := do
  let decision ← match left, right with
    | .array (.unit a), .array (.unit b) => overlapUnitsDecision (observeOverlapOps ops) a b
    | .array (.unit a), .array (.range b) => overlapRangesDecision (observeOverlapOps ops) (.inl a) (.inr b)
    | .array (.range a), .array (.unit b) => overlapRangesDecision (observeOverlapOps ops) (.inr a) (.inl b)
    | .array (.range a), .array (.range b) => overlapRangesDecision (observeOverlapOps ops) (.inr a) (.inr b)
    | .scalar a, .scalar b => overlapEntryDecision (observeOverlapOps ops) (.scalars a b)
    | .scalar a, .array b => overlapEntryDecision (observeOverlapOps ops) (.scalarArray a b)
    | .array a, .scalar b => overlapEntryDecision (observeOverlapOps ops) (.arrayScalar a b)
    | .array a, .array b => overlapArraysDecision (observeOverlapOps ops) a b
    | _, _ => pure (.stop (indicesOverlapFallback left right))
  middle_overlap_finish ops leftTail rightTail decision

private theorem middleOverlapDefaultTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : OverlapIndex V A U R C) (leftTail rightTail : List (OverlapIndex V A U R C))
    (leftAllowed : middleOverlapInputAllowed arrays units left)
    (rightAllowed : middleOverlapInputAllowed arrays units right)
    (remaining : middleOverlapRun arrays units selection (overlapDispatch (observeOverlapOps ops) leftTail rightTail)) :
    middleOverlapRun arrays units selection (middleOverlapDefaultBody ops left right leftTail rightTail) := by
  cases left with
  | scalar a =>
      cases right with
      | scalar b =>
          exact middleOverlapEntryTrace arrays units selection ops (.scalars a b)
            leftTail rightTail leftAllowed rightAllowed remaining
      | array b =>
          exact middleOverlapEntryTrace arrays units selection ops (.scalarArray a b)
            leftTail rightTail leftAllowed rightAllowed remaining
      | other b => exact middleOverlapPure arrays units selection (.bool true)
  | other a => cases right <;> exact middleOverlapPure arrays units selection (.bool true)
  | array a =>
      cases right with
      | scalar b =>
          cases a <;> exact middleOverlapEntryTrace arrays units selection ops (.arrayScalar _ b)
            leftTail rightTail leftAllowed rightAllowed remaining
      | other b => cases a <;> exact middleOverlapPure arrays units selection (.bool true)
      | array b =>
          cases a with
          | array a =>
              cases b <;> exact middleOverlapArraysTrace arrays units selection ops leftTail rightTail
                (.array a) _ leftAllowed (middleOverlapArrayAllowed arrays units _ rightAllowed) remaining
          | unit a =>
              cases b with
              | array b =>
                  exact middleOverlapArraysTrace arrays units selection ops leftTail rightTail
                    (.unit a) (.array b) leftAllowed.1 rightAllowed remaining
              | unit b =>
                  exact middleOverlapUnitsTrace arrays units selection ops leftTail rightTail
                    a b leftAllowed.2 rightAllowed.2 remaining
              | range b =>
                  exact middleOverlapRangesTrace arrays units selection ops leftTail rightTail
                    (.inl a) (.inr b) remaining
          | range a =>
              cases b with
              | array b =>
                  exact middleOverlapArraysTrace arrays units selection ops leftTail rightTail
                    (.range a) (.array b) leftAllowed rightAllowed remaining
              | unit b =>
                  exact middleOverlapRangesTrace arrays units selection ops leftTail rightTail
                    (.inr a) (.inl b) remaining
              | range b =>
                  exact middleOverlapRangesTrace arrays units selection ops leftTail rightTail
                    (.inr a) (.inr b) remaining

private theorem middleOverlapSelectedTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (left right : List (OverlapIndex V A U R C))
    (selected : selection left right) (action : OverlapObservationM E S (RegionTruth O)) :
    middleOverlapRun (I := I) arrays units selection
      (observeOverlapAction action (.selected left right)) := by
  intro initial prior
  unfold observeOverlapAction
  simp only [ExceptT.run, ExceptT.mk]
  cases action initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final⟩
      exact ⟨[(initial, final, .selected left right reply)], rfl,
        middleOverlapTraceOne arrays units selection initial final _ reply
          (by intro stopped equal; exact Option.some.inj equal) selected trivial⟩

private theorem middleOverlapDispatchTrace {E S V A U R C I O : Type}
    (arrays : List (OverlapArray A U R)) (units : List U)
    (selection : List (OverlapIndex V A U R C) → List (OverlapIndex V A U R C) → Prop)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (left right : List (OverlapIndex V A U R C))
    (allowed : ∀ input ∈ left ++ right, middleOverlapInputAllowed arrays units input)
    (selected : ∀ position, left.drop position ≠ [] → right.drop position ≠ [] →
      selection (left.drop position) (right.drop position)) :
    middleOverlapRun arrays units selection (overlapDispatch (observeOverlapOps ops) left right) := by
  revert allowed selected
  induction left generalizing right with
  | nil =>
      intro allowed selected
      cases right with
      | nil => rw [overlapDispatch]; exact middleOverlapPure arrays units selection _
      | cons head tail =>
          rw [overlapDispatch]
          cases Models1Group6.indicesOverlapLeftEmptyClosed head tail with
          | ok value => exact middleOverlapPure arrays units selection _
          | error error => exact middleOverlapThrow arrays units selection (.inl (.inl error))
  | cons left leftTail ih =>
      intro allowed selected
      cases right with
      | nil =>
          rw [overlapDispatch]
          cases Models1Group6.indicesOverlapRightEmptyClosed left leftTail with
          | ok value => exact middleOverlapPure arrays units selection _
          | error error => exact middleOverlapThrow arrays units selection (.inl (.inl error))
      | cons right rightTail =>
          have tailAllowed : ∀ input ∈ leftTail ++ rightTail, middleOverlapInputAllowed arrays units input := by
            intro input present
            apply allowed input
            rcases List.mem_append.mp present with onLeft | onRight
            · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem left onLeft))
            · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem right onRight))
          have tailSelected : ∀ position, leftTail.drop position ≠ [] → rightTail.drop position ≠ [] →
              selection (leftTail.drop position) (rightTail.drop position) := by
            intro position leftNonempty rightNonempty
            simpa only [List.drop_succ_cons] using selected (position + 1) leftNonempty rightNonempty
          have remaining := ih rightTail tailAllowed tailSelected
          have body := middleOverlapDefaultTrace arrays units selection ops left right leftTail rightTail
            (allowed left (List.mem_append.mpr (Or.inl List.mem_cons_self)))
            (allowed right (List.mem_append.mpr (Or.inr List.mem_cons_self))) remaining
          rw [overlapDispatch.eq_def]
          by_cases custom : (overlapHasCustom (left :: leftTail) || overlapHasCustom (right :: rightTail)) = true
          · simp only [custom, ↓reduceIte, observeOverlapOps]
            cases chosen : ops.selected (left :: leftTail) (right :: rightTail) with
            | none => exact body
            | some action =>
                exact middleOverlapSelectedTrace arrays units selection (left :: leftTail) (right :: rightTail)
                  (selected 0 (by simp) (by simp)) action
          · simp only [if_neg custom]
            exact body

private theorem middleOverlapInputMembership {V A U R C : Type}
    (inputs : List (OverlapIndex V A U R C)) :
    ∀ input ∈ inputs, middleOverlapInputAllowed (overlapArrayReceivers inputs) (overlapUnitReceivers inputs) input := by
  induction inputs with
  | nil => simp
  | cons head tail ih =>
      intro input present
      rcases List.mem_cons.mp present with same | later
      · subst input
        cases head with
        | scalar value => trivial
        | other value => trivial
        | array array =>
            cases array <;> simp [middleOverlapInputAllowed, overlapArrayReceivers, overlapUnitReceivers]
      · have allowed := ih input later
        cases input with
        | scalar value => trivial
        | other value => trivial
        | array array =>
            cases array with
            | unit range =>
                rcases allowed with ⟨arrayIn, unitIn⟩
                cases head <;> try exact ⟨arrayIn, unitIn⟩
                rename_i previous
                cases previous <;>
                  simp_all [middleOverlapInputAllowed, overlapArrayReceivers, overlapUnitReceivers]
            | array array =>
                cases head <;> simp_all [middleOverlapInputAllowed, overlapArrayReceivers, overlapUnitReceivers]
            | range range =>
                cases head <;> simp_all [middleOverlapInputAllowed, overlapArrayReceivers, overlapUnitReceivers]

private theorem middleOverlapTracePublic {E S V A U R C I O : Type}
    (entry : OverlapEntry V A U R) (leftTail rightTail : List (OverlapIndex V A U R C))
    (initial final : S) (reply : Except (OverlapObservedError E) (RegionTruth O))
    (records : List (S × S × OverlapEvent E V A U R C I O))
    (trace : middleOverlapTrace
      (overlapArrayReceivers (((overlapEntryHeads entry).1 :: leftTail) ++ ((overlapEntryHeads entry).2 :: rightTail)))
      (overlapUnitReceivers (((overlapEntryHeads entry).1 :: leftTail) ++ ((overlapEntryHeads entry).2 :: rightTail)))
      (fun a b => ∃ position, a = leftTail.drop position ∧ b = rightTail.drop position ∧ a ≠ [] ∧ b ≠ [])
      initial final reply records) :
    RegionConversionStateThread initial final records ∧
    OverlapTerminalObservations (records.map (fun record => record.2.2)) reply ∧
    OverlapArgumentObservations entry leftTail rightTail (records.map (fun record => record.2.2)) := by
  refine ⟨(middle_region_access initial final records).mpr trace.1,
    middleOverlapTerminalPublic _ reply trace.2.1,
    middleOverlapSelectedCount _ reply trace.2.1, trace.2.2.1, ?_, ?_⟩
  · intro position a b intersection present
    exact trace.2.2.2 position (.intersect a b (.ok intersection)) present
  · intro position intersection value present
    exact trace.2.2.2 position (.isempty intersection (.ok (.other value))) present

private theorem middle_overlap_complete : OverlapCompleteProtocol := by
  intro E S V A U R C I O ops entry leftTail rightTail initial _ _
  let leftHead : OverlapIndex V A U R C := (overlapEntryHeads entry).1
  let rightHead : OverlapIndex V A U R C := (overlapEntryHeads entry).2
  let inputs := (leftHead :: leftTail) ++ (rightHead :: rightTail)
  let arrays := overlapArrayReceivers inputs
  let units := overlapUnitReceivers inputs
  let selection := fun (a b : List (OverlapIndex V A U R C)) =>
    ∃ position, a = leftTail.drop position ∧ b = rightTail.drop position ∧ a ≠ [] ∧ b ≠ []
  have allAllowed := middleOverlapInputMembership inputs
  have tailAllowed : ∀ input ∈ leftTail ++ rightTail, middleOverlapInputAllowed arrays units input := by
    intro input present
    apply allAllowed input
    rcases List.mem_append.mp present with onLeft | onRight
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem leftHead onLeft))
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem rightHead onRight))
  have tailSelected : ∀ position, leftTail.drop position ≠ [] → rightTail.drop position ≠ [] →
      selection (leftTail.drop position) (rightTail.drop position) := by
    intro position leftNonempty rightNonempty
    exact ⟨position, rfl, rfl, leftNonempty, rightNonempty⟩
  have remaining := middleOverlapDispatchTrace arrays units selection ops leftTail rightTail tailAllowed tailSelected
  have completed := middleOverlapEntryTrace arrays units selection ops entry leftTail rightTail
    (allAllowed leftHead (List.mem_append.mpr (Or.inl List.mem_cons_self)))
    (allAllowed rightHead (List.mem_append.mpr (Or.inr List.mem_cons_self))) remaining initial []
  cases executed : (overlapMethod (observeOverlapOps ops) entry leftTail rightTail).run (initial, []) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final, records⟩
      rw [executed] at completed
      obtain ⟨fresh, assembly, trace⟩ := completed
      simp only [List.nil_append] at assembly
      subst records
      exact middleOverlapTracePublic entry leftTail rightTail initial final reply fresh trace

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem OverlapCompleteProtocolReasonable_proven : OverlapCompleteProtocolReasonable :=
  OverlapCompleteProtocolReasonable_weaken middle_overlap_complete

theorem OverlapCompleteProtocol_proven : OverlapCompleteProtocol :=
  middle_overlap_complete

end JuliaLean.Proofs.base.multidimensional.Models2Group3
