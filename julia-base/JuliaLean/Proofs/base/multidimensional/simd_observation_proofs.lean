import JuliaLean.Proofs.base.multidimensional.partition_dispatch_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable


end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

local instance simdObservationError {E S : Type} :
    MonadExceptOf Error (ConstructorObservationM E S) := constructorObservationError

private theorem novemberLastMember {A : Type} (xs : List A) (x : A) :
    xs.getLast? = some x → x ∈ xs := by
  induction xs with
  | nil => intro impossible; cases impossible
  | cons first rest inductionHypothesis =>
      cases rest with
      | nil =>
          intro equal
          have same : first = x := Option.some.inj equal
          subst x
          simp
      | cons second remaining =>
          intro equal
          exact List.mem_cons_of_mem first (inductionHypothesis equal)

private theorem novemberTupleHead {A : Type} (head : A) (tail : List A) :
    JuliaLean.base.tuple.getindexInt (head :: tail) (int 1) = .ok head := by
  unfold JuliaLean.base.tuple.getindexInt JuliaLean.base.tuple.getfield
  have one : (int 1).val = 1 := rfl
  rw [one]
  rfl

private def novemberSimdReturned {E R First Subscript Value Output : Type} :
    SimdIndexEvent E R First Subscript Value Output → Option (Except (Sum Error E) Output)
  | .construct _ _ reply => some reply
  | _ => none

private theorem constructorAction_eq_dimension {E S Event A : Type}
    (action : ConstructorObservationM E S A)
    (event : Except (Sum Error E) A → Event) :
    observeConstructorAction action event = observeDimensionAction action event := by
  unfold observeConstructorAction observeDimensionAction ExceptT.mk
  funext input
  rcases input with ⟨state, events⟩
  cases h : action.run state <;> simp [h]

private theorem novemberSimdTrace {E S R First Subscript Value Output : Type}
    (ops : RegionSimdIndexOps (ConstructorObservationM E S) R First Subscript Value Output)
    (check : Bool) (head : R) (tail : List R) (outer : CI) (inner : I64) (initial : S) :
    EarlySequenceObservation [0, 1, 2, 3] simdIndexPhase simdIndexError
      novemberSimdReturned (SimdIndexArguments check head outer inner) initial
      ((simdIndexGeneric (observeRegionSimdOps ops) check head tail outer inner).run (initial, [])) := by
  simp only [simdIndexGeneric, novemberTupleHead, Except.mapError, liftResult, pure_bind,
    observeRegionSimdOps, constructorAction_eq_dimension]
  exact earlySequence_four
    (phase := simdIndexPhase) (error := simdIndexError)
    (returned := novemberSimdReturned)
    (coherent := SimdIndexArguments check head outer inner)
    (a1 := ops.firstindex head) (ev1 := SimdIndexEvent.firstindex head)
    (a2 := fun first => ops.add inner first) (ev2 := fun first => SimdIndexEvent.add inner first)
    (a3 := fun _ subscript => ops.getindex check head subscript)
    (ev3 := fun _ subscript => SimdIndexEvent.getindex check head subscript)
    (a4 := fun _ _ coordinate => ops.construct coordinate outer)
    (ev4 := fun _ _ coordinate => SimdIndexEvent.construct coordinate outer)
    (hp1 := by intro reply; rfl) (hp2 := by intro first reply; rfl)
    (hp3 := by intro first subscript reply; rfl)
    (hp4 := by intro first subscript coordinate reply; rfl)
    (he1_ok := by intro first; rfl) (he1_err := by intro error; rfl)
    (he2_ok := by intro first subscript; rfl) (he2_err := by intro first error; rfl)
    (he3_ok := by intro first subscript coordinate; rfl)
    (he3_err := by intro first subscript error; rfl)
    (he4_ok := by intro first subscript coordinate value; rfl)
    (he4_err := by intro first subscript coordinate error; rfl)
    (hret := by intro first subscript coordinate reply; rfl)
    (hc1 := by intro error; simp [SimdIndexArguments])
    (hc2 := by intro first error; simp [SimdIndexArguments])
    (hc3 := by intro first subscript error; simp [SimdIndexArguments])
    (hc4 := by intro first subscript coordinate reply; simp [SimdIndexArguments])
    initial

private theorem novemberSimdConclusion {E S R First Subscript Value Output : Type}
    (check : Bool) (head : R) (outer : CI) (inner : I64) (initial : S)
    (outcome : Option (Except (Sum Error E) Output ×
      (S × List (S × S × SimdIndexEvent E R First Subscript Value Output))))
    (trace : EarlySequenceObservation [0, 1, 2, 3] simdIndexPhase simdIndexError
      novemberSimdReturned (SimdIndexArguments check head outer inner) initial outcome) :
    SimdIndexObservation check head outer inner initial outcome := by
  cases outcome with
  | none => trivial
  | some outcome =>
      rcases outcome with ⟨result, final, records⟩
      rcases trace with ⟨thread, arguments, prior, errors, terminal⟩
      refine ⟨thread, arguments, prior, errors, ?_⟩
      cases result with
      | error error => exact terminal
      | ok value =>
          rcases terminal with ⟨phases, event, last, returned⟩
          refine ⟨phases, ?_⟩
          cases event with
          | firstindex actual reply => cases returned
          | add actual first reply => cases returned
          | getindex actualCheck actualRange index reply => cases returned
          | construct coordinate actualOuter reply =>
              have same : reply = .ok value := Option.some.inj returned
              subst reply
              have used := arguments (.construct coordinate actualOuter (.ok value))
                (novemberLastMember _ _ last)
              have sameOuter : actualOuter = outer := used.1
              subst actualOuter
              exact ⟨coordinate, last⟩

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
attribute [local instance] simdObservationError

theorem SimdIndexObservationsReasonable_proven : SimdIndexObservationsReasonable := by
  intro E S R First Subscript Value Output ops check head tail outer inner initial _ _ _ _ _
  exact novemberSimdConclusion check head outer inner initial _
    (novemberSimdTrace ops check head tail outer inner initial)

theorem SimdIndexObservations_proven : SimdIndexObservations := by
  intro E S R First Subscript Value Output ops check head tail outer inner initial _ _
  exact novemberSimdConclusion check head outer inner initial _
    (novemberSimdTrace ops check head tail outer inner initial)

private theorem novemberResultMapRun {E S A B : Type}
    (action : ConstructorObservationM E S A) (f : A → B) (state : S) :
    (Bind.bind action (fun value => pure (f value))).run state =
      (action.run state).map (fun (reply, final) => (reply.map f, final)) := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
  cases action state with
  | none => rfl
  | some pair =>
      rcases pair with ⟨reply, final⟩
      cases reply <;> rfl

private theorem novemberPartitionSimdRelabel {E S R First Subscript Value Output : Type}
    (ops : PartitionSimdOps (ConstructorObservationM E S) R First Subscript Value Output)
    (check : Bool) (head : R) (tail : List R) (outer : CI) (inner : I64) (initial : S) :
    (simdIndexGeneric (observePartitionSimdOps ops).region
      check head tail outer inner).run (initial, []) =
    ((simdIndexGeneric (observeRegionSimdOps ops.region)
      check head tail outer inner).run (initial, [])).map
      (fun (reply, (final, records)) =>
        (reply, (final, records.map (fun record =>
          (record.1, record.2.1, PartitionSimdEvent.region record.2.2))))) := by
  simp only [simdIndexGeneric, novemberTupleHead, Except.mapError, liftResult, pure_bind,
    observePartitionSimdOps, observeRegionSimdOps,
    observeConstructorAction_bind_run, observeConstructorAction_run]
  cases (ops.region.firstindex head).run initial with
  | none => rfl
  | some pair =>
      rcases pair with ⟨reply, firstState⟩
      cases reply with
      | error error => rfl
      | ok first =>
          dsimp only
          cases (ops.region.add inner first).run firstState with
          | none => rfl
          | some pair =>
              rcases pair with ⟨reply, addState⟩
              cases reply with
              | error error => rfl
              | ok subscript =>
                  dsimp only
                  cases (ops.region.getindex check head subscript).run addState with
                  | none => rfl
                  | some pair =>
                      rcases pair with ⟨reply, getState⟩
                      cases reply with
                      | error error => rfl
                      | ok value =>
                          dsimp only
                          cases (ops.region.construct value outer).run getState with
                          | none => rfl
                          | some pair =>
                              rcases pair with ⟨reply, final⟩
                              rfl

private theorem novemberPartitionSimdUnlabel {E S R First Subscript Value Output : Type}
    (records : List (S × S × SimdIndexEvent E R First Subscript Value Output)) :
    (records.filterMap (fun record => some (record.1, record.2.1, record.2.2))) = records := by
  induction records with
  | nil => rfl
  | cons record records inductionHypothesis =>
      rcases record with ⟨before, after, event⟩
      change (before, after, event) :: _ = (before, after, event) :: records
      rw [inductionHypothesis]

private theorem novemberPartitionSimd : PartitionSimdIndexObservations := by
  intro E S R First Subscript Value Output ops check parent skip ignored n outer initial _ _
  have advanced : JuliaLean.base.int.add n skip = int (n.val + skip.val) := by
    apply Subtype.ext
    exact Models1Group6.Topic9Group19.bit_add_val n skip
  cases parent with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons head tail =>
      unfold partitionSimdIndexGeneric
      simp only [advanced]
      cases selected : ops.selected check (head :: tail) outer (int (n.val + skip.val)) with
      | some action =>
          simp only [observePartitionSimdOps, selected, Option.map_some]
          rw [observeConstructorAction_bind_run]
          cases action.run initial with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final⟩
              cases reply with
              | error error =>
                  simp only [PartitionSimdDispatchObservation, selected]
                  exact ⟨.error error, rfl, rfl⟩
              | ok value =>
                  simp only [PartitionSimdDispatchObservation, selected]
                  exact ⟨.ok value, rfl, rfl⟩
      | none =>
          simp only [observePartitionSimdOps, selected, Option.map_none]
          rw [novemberResultMapRun]
          have relabel := novemberPartitionSimdRelabel ops check head tail outer
            (int (n.val + skip.val)) initial
          simp only [observePartitionSimdOps] at relabel
          rw [relabel]
          have trace := novemberSimdConclusion check head outer
            (int (n.val + skip.val)) initial _
            (novemberSimdTrace ops.region check head tail outer (int (n.val + skip.val)) initial)
          cases actual : (simdIndexGeneric (observeRegionSimdOps ops.region)
              check head tail outer (int (n.val + skip.val))).run (initial, []) with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final, records⟩
              rw [actual] at trace
              simp only [Option.map_some, PartitionSimdDispatchObservation, selected]
              simp only [List.filterMap_map, Function.comp_def]
              rw [novemberPartitionSimdUnlabel records]
              cases reply <;> exact ⟨rfl, trace⟩

theorem PartitionSimdIndexObservationsReasonable_proven :
    PartitionSimdIndexObservationsReasonable := by
  intro E S R First Subscript Value Output ops check parent skip ignored n outer initial
    _ _ _ _ _ arity outerArity
  exact novemberPartitionSimd E S R First Subscript Value Output ops check parent
    skip ignored n outer initial arity outerArity

theorem PartitionSimdIndexObservations_proven : PartitionSimdIndexObservations :=
  novemberPartitionSimd

end JuliaLean.Proofs.base.multidimensional.Models2Group3
