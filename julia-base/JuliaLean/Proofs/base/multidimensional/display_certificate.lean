import JuliaLean.Proofs.base.multidimensional.access_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

private def earlyReasonableLength {A : Type} (xs : List A) : Prop :=
  ReasonableInt (xs.length : Int)

private def earlyReasonableCI (xs : CI) : Prop :=
  earlyReasonableLength xs ∧ ∀ value ∈ xs, ReasonableJInt value

private theorem earlyConstructorThreadCons {S Event : Type}
    (initial middle final : S) (event : Event) (records : List (S × S × Event))
    (thread : ConstructorStateThread middle final records) :
    ConstructorStateThread initial final ((initial, middle, event) :: records) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro record last
    cases records with
    | nil =>
        have same : (initial, middle, event) = record := Option.some.inj last
        subst record
        exact thread.1
    | cons next remaining => exact thread.2.1 record last
  · intro k left right leftAt rightAt
    cases k with
    | zero =>
        have same : (initial, middle, event) = left := Option.some.inj leftAt
        subst left
        cases records with
        | nil => cases rightAt
        | cons next remaining =>
            have same : next = right := Option.some.inj rightAt
            subst right
            exact thread.1.symm
    | succ k => exact thread.2.2 k left right leftAt rightAt

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3

local instance novemberParentError {E S : Type} :
    MonadExceptOf Error (ConstructorObservationM E S) := constructorObservationError

private theorem novemberForallGet_cons {A : Type} (head : A) (tail : List A)
    (property : Nat → A → Prop) :
    (∀ k value, (head :: tail)[k]? = some value → property k value) ↔
      property 0 head ∧ (∀ k value, tail[k]? = some value → property (k + 1) value) := by
  constructor
  · intro all
    refine ⟨all 0 head rfl, ?_⟩
    intro k value present
    exact all (k + 1) value present
  · rintro ⟨first, remaining⟩ k value present
    cases k with
    | zero =>
        have same : head = value := Option.some.inj present
        subst value
        exact first
    | succ k => exact remaining k value present

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

private theorem novemberShowPrepend {E S IORef V : Type}
    (io : IORef) (call : ShowCall IORef) (expected : List (ShowCall IORef))
    (initial middle final : S) (value : V) (result : Except E V)
    (records : List (ShowRecord E S IORef V))
    (later : ShowObservation expected io middle (some (result, (final, records)))) :
    ShowObservation (call :: expected) io initial
      (some (result, (final, (initial, middle, ⟨call, .ok value⟩) :: records))) := by
  rcases later with ⟨thread, ⟨remaining, prior⟩, errors, terminal⟩
  refine ⟨earlyConstructorThreadCons initial middle final _ records thread,
    ⟨remaining, congrArg (List.cons call) prior⟩, ?_, ?_⟩
  · intro k event present error failed
    cases k with
    | zero =>
        have same : (⟨call, .ok value⟩ : ShowEvent E IORef V) = event := Option.some.inj present
        subst event
        cases failed
    | succ k =>
        have old := errors k event present error failed
        exact ⟨by simpa only [List.map_cons, List.length_cons, Nat.add_assoc] using congrArg Nat.succ old.1,
          old.2⟩
  · cases result with
    | ok answer =>
        rcases terminal with ⟨complete, before, last⟩
        exact ⟨congrArg (List.cons call) complete,
          (⟨call, .ok value⟩ : ShowEvent E IORef V) :: before,
          congrArg (List.cons (⟨call, .ok value⟩ : ShowEvent E IORef V)) last⟩
    | error error =>
        rcases terminal with ⟨before, failedCall, last⟩
        exact ⟨(⟨call, .ok value⟩ : ShowEvent E IORef V) :: before, failedCall,
          congrArg (List.cons (⟨call, .ok value⟩ : ShowEvent E IORef V)) last⟩

private theorem novemberShowFailure {E S IORef V : Type}
    (io : IORef) (call : ShowCall IORef) (expected : List (ShowCall IORef))
    (initial final : S) (error : E) :
    ShowObservation (call :: expected) io initial
      (some (.error error, (final, [(initial, final, (⟨call, .error error⟩ : ShowEvent E IORef V))]))) := by
  refine ⟨dimensionStateThread_one _ _ _, ⟨expected, rfl⟩, ?_, ⟨[], call, rfl⟩⟩
  simp [novemberForallGet_cons]

private def novemberShowObserves {E S IORef V : Type}
    (expected : List (ShowCall IORef)) (io : IORef)
    (action : ShowObservationM E (S × List (ShowRecord E S IORef V)) V) : Prop :=
  ∀ state prior, match action.run (state, prior) with
    | none => True
    | some (result, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          ShowObservation expected io state (some (result, (final, fresh)))

private theorem novemberShowStep {E S IORef V : Type}
    (io : IORef) (call : ShowCall IORef) (expected : List (ShowCall IORef))
    (action : ShowObservationM E S V)
    (next : ShowObservationM E (S × List (ShowRecord E S IORef V)) V)
    (later : novemberShowObserves expected io next) :
    novemberShowObserves (call :: expected) io
      (do let _ ← observeShowAction action call; next) := by
  intro state prior
  change (match
    (observeDimensionAction action (fun result => (⟨call, result⟩ : ShowEvent E IORef V)) >>=
      fun _ => next).run (state, prior) with
    | none => True
    | some (result, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          ShowObservation (call :: expected) io state (some (result, (final, fresh))))
  rw [observeDimensionAction_bind_run]
  cases actual : action.run state with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, middle⟩
      cases reply with
      | error error =>
          exact ⟨[(state, middle, ⟨call, .error error⟩)], rfl,
            novemberShowFailure io call expected state middle error⟩
      | ok value =>
          dsimp only
          have invariant := later middle (prior ++ [(state, middle, ⟨call, .ok value⟩)])
          cases executed : next.run (middle, prior ++ [(state, middle, ⟨call, .ok value⟩)]) with
          | none => trivial
          | some pair =>
              rcases pair with ⟨result, final, records⟩
              rw [executed] at invariant
              obtain ⟨fresh, assembly, observed⟩ := invariant
              refine ⟨(state, middle, ⟨call, .ok value⟩) :: fresh, ?_, ?_⟩
              · rw [assembly, List.append_assoc]
                rfl
              · exact novemberShowPrepend io call expected state middle final value result fresh observed

private theorem novemberShowFinish {E S IORef V : Type}
    (ops : ShowOps (ShowObservationM E S) IORef V) (io : IORef) :
    novemberShowObserves [.text io ")"] io ((observeShowOps ops).printString io ")") := by
  intro state prior
  change (match
    (observeDimensionAction (ops.printString io ")")
      (fun result => (⟨.text io ")", result⟩ : ShowEvent E IORef V))).run (state, prior) with
    | none => True
    | some (result, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          ShowObservation [.text io ")"] io state (some (result, (final, fresh))))
  rw [observeDimensionAction_run]
  cases actual : (ops.printString io ")").run state with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final⟩
      refine ⟨[(state, final, ⟨.text io ")", reply⟩)], rfl, ?_⟩
      cases reply with
      | error error => exact novemberShowFailure io (.text io ")") [] state final error
      | ok value =>
          refine ⟨dimensionStateThread_one _ _ _, ⟨[], rfl⟩, ?_, rfl, ⟨[], rfl⟩⟩
          simp [novemberForallGet_cons]

private def novemberShowBody {IORef : Type} (io : IORef) : Bool → CI → List (ShowCall IORef)
  | _, [] => []
  | true, value :: rest => .integer io value :: novemberShowBody io false rest
  | false, value :: rest => .text io ", " :: .integer io value :: novemberShowBody io false rest

private theorem novemberShowZipPositive {IORef : Type} (io : IORef) (values : CI)
    (start : Nat) (positive : 0 < start) :
    ((values.zipIdx start).flatMap fun (value, position) =>
      if position = 0 then [.integer io value] else [.text io ", ", .integer io value]) =
      novemberShowBody io false values := by
  induction values generalizing start with
  | nil => rfl
  | cons head tail ih =>
      have nonzero : start ≠ 0 := by omega
      simp only [List.zipIdx_cons, List.flatMap_cons, nonzero, ↓reduceIte]
      rw [ih (start + 1) (by omega)]
      rfl

private theorem novemberShowZipZero {IORef : Type} (io : IORef) (values : CI) :
    (values.zipIdx.flatMap fun (value, position) =>
      if position = 0 then [.integer io value] else [.text io ", ", .integer io value]) =
      novemberShowBody io true values := by
  cases values with
  | nil => rfl
  | cons head tail =>
      simp only [List.zipIdx_cons, List.flatMap_cons, ↓reduceIte]
      rw [novemberShowZipPositive io tail 1 (by omega)]
      rfl

private theorem novemberShowDefaultExpected {IORef : Type} (io : IORef) (values : CI) :
    expectedShowCalls false io values =
      .text io "CartesianIndex(" :: (novemberShowBody io true values ++ [.text io ")"]) := by
  simp only [expectedShowCalls, Bool.false_eq_true, ↓reduceIte, novemberShowZipZero]
  rfl

private theorem novemberShowLoop {E S IORef V : Type}
    (ops : ShowOps (ShowObservationM E S) IORef V) (io : IORef) (values : CI) (first : Bool) :
    novemberShowObserves (novemberShowBody io first values ++ [.text io ")"]) io
      (do let _ ← showJoinLoop (observeShowOps ops) io ", " first values
          (observeShowOps ops).printString io ")") := by
  induction values generalizing first with
  | nil =>
      simpa only [showJoinLoop, novemberShowBody, List.nil_append, pure_bind]
        using novemberShowFinish ops io
  | cons head tail ih =>
      cases first with
      | true =>
          have integer : (observeShowOps ops).printInteger io head =
              observeShowAction (ops.printInteger io head) (.integer io head) := rfl
          simpa only [showJoinLoop, novemberShowBody, pure_bind, integer,
            bind_assoc, List.cons_append, ↓reduceIte]
            using novemberShowStep io (.integer io head)
              (novemberShowBody io false tail ++ [.text io ")"])
              (ops.printInteger io head) _ (ih false)
      | false =>
          have integer : (observeShowOps ops).printInteger io head =
              observeShowAction (ops.printInteger io head) (.integer io head) := rfl
          have delimiter : (observeShowOps ops).printString io ", " =
              observeShowAction (ops.printString io ", ") (.text io ", ") := rfl
          have printed := novemberShowStep io (.integer io head)
            (novemberShowBody io false tail ++ [.text io ")"])
            (ops.printInteger io head) _ (ih false)
          simpa only [showJoinLoop, novemberShowBody, pure_bind, integer, delimiter,
            bind_assoc, List.cons_append, Bool.false_eq_true, ↓reduceIte]
            using novemberShowStep io (.text io ", ")
              (.integer io head :: (novemberShowBody io false tail ++ [.text io ")"]))
              (ops.printString io ", ") _ printed

private theorem novemberShowFull : CartesianShowObservationsCorrect := by
  intro E S IORef V ops io values state _
  have complete : novemberShowObserves
      (expectedShowCalls (ops.selectedJoin io values ", ").isSome io values) io
      (showCartesianClosed (observeShowOps ops) io values) := by
    cases selected : ops.selectedJoin io values ", " with
    | none =>
        have tail := novemberShowLoop ops io values true
        have whole := novemberShowStep io (.text io "CartesianIndex(")
          (novemberShowBody io true values ++ [.text io ")"])
          (ops.printString io "CartesianIndex(") _ tail
        simpa only [showCartesianClosed, showJoinDefault, observeShowOps, selected,
          Option.map_none, Option.isSome_none, novemberShowDefaultExpected, bind_assoc]
          using whole
    | some action =>
        have tail := novemberShowStep io (.join io values ", ") [.text io ")"] action _
          (novemberShowFinish ops io)
        have whole := novemberShowStep io (.text io "CartesianIndex(")
          [.join io values ", ", .text io ")"] (ops.printString io "CartesianIndex(") _ tail
        simpa only [showCartesianClosed, observeShowOps, selected, Option.map_some,
          Option.isSome_some, expectedShowCalls, ↓reduceIte, bind_assoc, pure_bind]
          using whole
  dsimp only
  have observed := complete state []
  cases actual : (showCartesianClosed (observeShowOps ops) io values).run (state, []) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final, records⟩
      rw [actual] at observed
      obtain ⟨fresh, assembly, invariant⟩ := observed
      simp only [List.nil_append] at assembly
      subst records
      exact invariant

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem CartesianShowObservationsCorrectReasonable_proven : CartesianShowObservationsCorrectReasonable := by
  intro E S IORef V ops io index state _ arity
  exact novemberShowFull E S IORef V ops io index state arity

theorem CartesianShowObservationsCorrect_proven : CartesianShowObservationsCorrect :=
  novemberShowFull

end JuliaLean.Proofs.base.multidimensional.Models2Group3
