import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic
import JuliaLean.Proofs.base.multidimensional.collection_allocation
import JuliaLean.Proofs.base.multidimensional.region_size_certificate

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9

/-- Embed the installed Array-heap action in the observation world. A closed
collection exception retains its exact existing error-family tag. The source
uses this lift only for the concrete rank-zero collection, whose valid layout
cannot fail after allocation; the inherited CollectM error representation has
no final heap on an error. All open calls use the outer exception/state
interface directly and retain every mutation before arbitrary throws. -/
local instance unitCollectObservedLift {Extra S Log : Type} :
    MonadLift CollectM
      (ConstructorObservationM (Sum CollectionFailure Extra) ((CollectionHeap × S) × Log)) where
  monadLift action := ExceptT.mk fun ((heap, state), log) =>
    match (action heap).run with
    | none => none
    | some (.error error) => some (.error (.inr (.inl error)), ((heap, state), log))
    | some (.ok (value, heap')) => some (.ok value, ((heap', state), log))

inductive UnitCollectEvent (Extra R Axis NotTuple Output : Type) where
  | axis (event : RegionEvent (Sum CollectionFailure Extra) R Axis NotTuple)
  | collect (axes : Sum (List Axis) NotTuple) (ranges : List R)
      (result : Except (Sum Error (Sum CollectionFailure Extra)) Output)

abbrev UnitCollectRecord (Extra S R Axis NotTuple Output : Type) :=
  (CollectionHeap × S) × (CollectionHeap × S) ×
    UnitCollectEvent Extra R Axis NotTuple Output

/-- Only the record tag changes; original state, effects, return and error
are preserved while the actual shared tuple traversal remains in the model. -/
def liftUnitCollectAxes {Extra S R Axis NotTuple Output A : Type}
    (action : ConstructorObservationM (Sum CollectionFailure Extra)
      ((CollectionHeap × S) ×
        List (RegionRecord (Sum CollectionFailure Extra) (CollectionHeap × S) R Axis NotTuple)) A) :
    ConstructorObservationM (Sum CollectionFailure Extra)
      ((CollectionHeap × S) × List (UnitCollectRecord Extra S R Axis NotTuple Output)) A :=
  ExceptT.mk fun (state, records) =>
    match action.run (state, []) with
    | none => none
    | some (result, (final, nested)) =>
        some (result, (final, records ++ nested.map fun record =>
          (record.1, record.2.1, UnitCollectEvent.axis record.2.2)))

def observeUnitCollectOps {Extra S R Axis NotTuple Output : Type}
    (ops : UnitRegionCollectOps
      (ConstructorObservationM (Sum CollectionFailure Extra) (CollectionHeap × S))
      R Axis NotTuple Output) :
    UnitRegionCollectOps
      (ConstructorObservationM (Sum CollectionFailure Extra)
        ((CollectionHeap × S) × List (UnitCollectRecord Extra S R Axis NotTuple Output)))
      R Axis NotTuple Output where
  axes :=
    let observed := observeRegionSizeOps ops.axes
    { element := fun range => liftUnitCollectAxes (observed.element range)
      selected := fun _ ranges =>
        (observed.selected observed.element ranges).map liftUnitCollectAxes
      applyIterateOther := fun head tail =>
        liftUnitCollectAxes (observed.applyIterateOther head tail) }
  collect := fun axes ranges =>
    observeConstructorAction (ops.collect axes ranges) (.collect axes ranges)

/-- The result is the exact final collector reply after a completed axes
map, or the actual failing axes operation with no collector call. This
trace relation uses the independent map prefix/suffix invariant and does
not rerun any selected method or tuple algorithm. -/
def UnitCollectNonemptyObservation {Extra S R Axis NotTuple Output : Type}
    (ranges : List R) (initial final : CollectionHeap × S)
    (result : Except (Sum Error (Sum CollectionFailure Extra)) (Sum CollectionArray Output))
    (records : List (UnitCollectRecord Extra S R Axis NotTuple Output)) : Prop :=
  (∃ (axes : Sum (List Axis) NotTuple)
      (middle : CollectionHeap × S)
      (nested : List (RegionRecord (Sum CollectionFailure Extra) (CollectionHeap × S) R Axis NotTuple))
      (reply : Except (Sum Error (Sum CollectionFailure Extra)) Output),
    records = (nested.map (fun record =>
      (record.1, record.2.1, UnitCollectEvent.axis record.2.2))) ++
      [(middle, final, .collect axes ranges reply)] ∧
    RegionSizeObservation ranges initial (some (.ok axes, (middle, nested))) ∧
    result = reply.map (Sum.inr : Output → Sum CollectionArray Output)) ∨
  (∃ (error : Sum Error (Sum CollectionFailure Extra))
      (nested : List (RegionRecord (Sum CollectionFailure Extra) (CollectionHeap × S) R Axis NotTuple)),
    records = nested.map (fun record =>
      (record.1, record.2.1, UnitCollectEvent.axis record.2.2)) ∧
    RegionSizeObservation ranges initial (some (.error error, (final, nested))) ∧
    result = .error error)

/-- Complete input domain: every machine-arity tuple of arbitrary
AbstractUnitRange{Int} subtypes, arbitrary axis and collection result types,
selected whole/tail maps, offset axes, all custom errors and shared mutations.
Only actual heap/tuple representation and zero-rank datatype layout
invariants are assumed. The concrete rank-zero branch specifies allocation
and contents directly; other branches retain exact dataflow and effects.
Source: base/multidimensional.jl:631-633; base/array.jl:788-797. -/
def UnitRegionCollectObservations : Prop :=
  ∀ (Extra S R Axis NotTuple Output : Type)
    (ops : UnitRegionCollectOps
      (ConstructorObservationM (Sum CollectionFailure Extra) (CollectionHeap × S))
      R Axis NotTuple Output)
    (layout : JuliaLean.base.array.MemoryLayout) (ranges : List R)
    (heap : CollectionHeap) (state : S),
    TupleArity ranges →
    (∀ slots ∈ heap, (slots.length : Int) ≤ IntTy.max .i64) →
    (ranges = [] → layout.size = 0 ∧ layout.isboxed = false ∧ layout.isunion = false) →
    match (collectUnitRegionGeneric (observeUnitCollectOps ops) layout ranges).run ((heap, state), []) with
    | none => ranges ≠ []
    | some (result, (final, records)) =>
        if ranges = [] then
          records = [] ∧ final.2 = state ∧
          ∃ array : CollectionArray,
            result = .ok (.inl array) ∧
            array.elementType = 0 ∧ array.dimensions = [] ∧ array.axes = [] ∧
            array.handle = heap.length ∧ final.1 = heap ++ [[some ([] : CI)]]
        else UnitCollectNonemptyObservation ranges (heap, state) final result records

private theorem unitCollectFreshSlot (heap : CollectionHeap) :
    (heap ++ [[none]])[heap.length]? = some [none] := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem unitCollectStoreEmpty (dest : CollectionArray) (heap : CollectionHeap)
    (fresh : dest.handle = heap.length) :
    setDestination dest [] (int 1) (heap ++ [[none]]) =
      .ok (dest, heap ++ [[some ([] : CI)]]) := by
  let before := heap ++ [[none]]
  have slot : before[dest.handle]? = some [none] := by
    rw [fresh]
    exact unitCollectFreshSlot heap
  have updated : before.set dest.handle [some ([] : CI)] = heap ++ [[some ([] : CI)]] := by
    simp only [before, fresh, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
    rfl
  have bounds : 1 ≤ (int 1).val ∧ (int 1).val ≤ ([none] : List (Option CI)).length := by decide
  have index : ((int 1).val - 1).toNat = 0 := by decide
  have stored : storeInbounds (dest.handle, int 1) [] before =
      .ok ((), heap ++ [[some ([] : CI)]]) := by
    simp only [storeInbounds, collect7_stored_bind_run, collect7_stored_get_run, slot,
      bounds, and_self, if_true, liftArray, JuliaLean.base.array.heapSet, collect7_loop_vector_bind_run,
      collect7_heapSlots_run, JuliaLean.base.array.vectorGet, index, List.getElem?_cons_zero,
      collect7_vector_lift_run, Except.map, Except.mapError, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, Pure.pure, Except.pure, List.set_cons_zero, updated]
  change ((storeInbounds (dest.handle, int 1) [] >>= fun _ => pure dest) before) = _
  rw [collect7_stored_bind_run, stored]
  rfl

private theorem unitCollectFillEmpty (dest : CollectionArray) (heap : CollectionHeap)
    (fresh : dest.handle = heap.length) :
    (fillDestination dest [] (int 0) (heap ++ [[none]])).run =
      some (.ok (dest, heap ++ [[some ([] : CI)]])) := by
  simp only [fillDestination, ExceptT.run_mk]
  rw [JuliaLean.base.reduce.whileLoop]
  have first : iterateFirst [] = .ok (some ([], .zero true)) := rfl
  have next : iterateNext [] (.zero true) = .ok none := rfl
  have counter : JuliaLean.base.int.add (int 0) (int 1) = int 1 := rfl
  simp only [first, Except.mapError, Bind.bind, Except.bind, counter, unitCollectStoreEmpty dest heap fresh,
    Pure.pure, Except.pure]
  rw [JuliaLean.base.reduce.whileLoop]
  simp only [next, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem unitCollectClosedEmpty (heap : CollectionHeap) :
    (collectIndices ⟨0, false, false⟩ [] [] heap).run =
      some (.ok (⟨heap.length, 0, [], []⟩, heap ++ [[some ([] : CI)]])) := by
  let dest : CollectionArray := ⟨heap.length, 0, [], []⟩
  have empty : Models1Group5.RegionSetDependencies.regionIsEmpty64 [] = .ok false := by decide
  have firstDest : firstLinear (destinationLinear dest) = .ok (int 1) := rfl
  have firstSource : firstLinear (Models1Group5.linearIndicesUnitStored []) = .ok (int 1) := rfl
  have lastSource : lastLinear (Models1Group5.linearIndicesUnitStored []) = .ok (int 1) := by decide
  have inside : linearBounds (destinationLinear dest) (int 1) = .ok true := by
    change linearBounds ⟨[]⟩ (int 1) = .ok true
    decide
  have delta : JuliaLean.base.int.sub (int 1) (int 1) = int 0 := rfl
  have aligned : JuliaLean.base.int.add (int 1) (int 0) = int 1 := rfl
  have allocated : allocate ⟨0, false, false⟩ [] [] heap = .ok (dest, heap ++ [[none]]) := rfl
  have runCopy (after : CollectionHeap) :
      (copyToFresh dest [] after).run = (fillDestination dest [] (int 0) after).run := by
    simp only [copyToFresh, collect7_collect_bind_run, liftStored, liftRegion, ExceptT.run_mk,
      Except.map, Except.mapError, Option.bind_some, empty, firstDest, firstSource, lastSource,
      delta, aligned, inside, Bool.false_eq_true, Bool.and_self, Bool.not_true, if_false]
  have extract : (collectIndices ⟨0, false, false⟩ [] [] heap).run =
      match allocate ⟨0, false, false⟩ [] [] heap with
      | .ok (dest, after) => (copyToFresh dest [] after).run
      | .error error => some (.error error) := by
    unfold collectIndices
    simp only [List.isEmpty_nil, if_true, JuliaLean.base.array.collectIndicesZero, collect7_collect_bind_run,
      liftStored, ExceptT.run_mk, Option.bind_some]
    cases allocate ⟨0, false, false⟩ [] [] heap with
    | error _ => rfl
    | ok pair => cases pair; rfl
  rw [extract, allocated]
  change (copyToFresh dest [] (heap ++ [[none]])).run = _
  rw [runCopy]
  exact unitCollectFillEmpty dest heap rfl

theorem unitRegionCollectEmptyObservation {Extra S R Axis NotTuple Output : Type}
    (ops : UnitRegionCollectOps
      (ConstructorObservationM (Sum CollectionFailure Extra) (CollectionHeap × S)) R Axis NotTuple Output)
    (layout : JuliaLean.base.array.MemoryLayout) (heap : CollectionHeap) (state : S)
    (valid : layout.size = 0 ∧ layout.isboxed = false ∧ layout.isunion = false) :
    (collectUnitRegionGeneric (observeUnitCollectOps ops) layout []).run ((heap, state), []) =
      some (.ok (.inl ⟨heap.length, 0, [], []⟩), ((heap ++ [[some ([] : CI)]], state), [])) := by
  obtain ⟨size, boxed, union⟩ := layout
  obtain ⟨rfl, rfl, rfl⟩ := valid
  unfold collectUnitRegionGeneric regionAxesGeneric
  rw [tupleMapDispatch.eq_def]
  simp only [List.isEmpty_nil, if_true, pure_bind]
  have ran := unitCollectClosedEmpty heap
  change collectIndices ⟨0, false, false⟩ [] [] heap = _ at ran
  simp only [MonadLiftT.monadLift, MonadLift.monadLift, unitCollectObservedLift,
    ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind, ran]
  rfl

private abbrev UnitAxisM (E S R A T : Type) :=
  ConstructorObservationM (Sum CollectionFailure E)
    ((CollectionHeap × S) × List (RegionRecord (Sum CollectionFailure E) (CollectionHeap × S) R A T))

private abbrev UnitCollectM (E S R A T O : Type) :=
  ConstructorObservationM (Sum CollectionFailure E)
    ((CollectionHeap × S) × List (UnitCollectRecord E S R A T O))

private def unitCollectTagState {E S R A T O : Type}
    (prior : List (UnitCollectRecord E S R A T O))
    (source : (CollectionHeap × S) × List (RegionRecord (Sum CollectionFailure E) (CollectionHeap × S) R A T)) :
    (CollectionHeap × S) × List (UnitCollectRecord E S R A T O) :=
  (source.1, prior ++ source.2.map fun (start, finish, event) => (start, finish, .axis event))

private def UnitCollectTags {E S R A T O V : Type}
    (source : UnitAxisM E S R A T V) (target : UnitCollectM E S R A T O V) : Prop :=
  ∀ state prior, target.run (unitCollectTagState prior state) =
    (source.run state).map fun (reply, final) => (reply, unitCollectTagState prior final)

private theorem unitCollectBindRun {E S A B : Type} (action : ConstructorObservationM E S A)
    (next : A → ConstructorObservationM E S B) (state : S) :
    (action >>= next).run state =
      match action.run state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => (next value).run final := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind]
  cases action state with
  | none => rfl
  | some pair => obtain ⟨reply, _⟩ := pair; cases reply <;> rfl

private theorem unitCollectTagsBind {E S R A T O V U : Type}
    {source : UnitAxisM E S R A T V} {target : UnitCollectM E S R A T O V}
    {left : V → UnitAxisM E S R A T U} {right : V → UnitCollectM E S R A T O U}
    (first : UnitCollectTags source target)
    (next : ∀ value, UnitCollectTags (left value) (right value)) :
    UnitCollectTags (source >>= left) (target >>= right) := by
  intro state before
  rw [unitCollectBindRun, unitCollectBindRun, first state before]
  cases source.run state with
  | none => rfl
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      cases reply with
      | error _ => rfl
      | ok value => exact next value final before

private theorem unitCollectTagsPure {E S R A T O V : Type} (value : V) :
    UnitCollectTags (E := E) (S := S) (R := R) (A := A) (T := T) (O := O) (pure value) (pure value) :=
  fun _ _ => rfl

private theorem unitCollectTagsAction {E S R A T O V : Type}
    (action : ConstructorObservationM (Sum CollectionFailure E) (CollectionHeap × S) V)
    (emit : Except (Sum Error (Sum CollectionFailure E)) V → RegionEvent (Sum CollectionFailure E) R A T) :
    UnitCollectTags (O := O) (observeConstructorAction action emit)
      (liftUnitCollectAxes (observeConstructorAction action emit)) := by
  intro state prior
  obtain ⟨initial, records⟩ := state
  simp only [unitCollectTagState, liftUnitCollectAxes, observeConstructorAction, ExceptT.run_mk]
  cases action.run initial with
  | none => rfl
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      simp [List.append_assoc]

private theorem unitCollectTagsMapM {E S R A T O : Type}
    (source : R → UnitAxisM E S R A T A) (target : R → UnitCollectM E S R A T O A)
    (tags : ∀ value, UnitCollectTags (source value) (target value)) (values : List R) :
    UnitCollectTags (values.mapM source) (values.mapM target) := by
  induction values with
  | nil => exact unitCollectTagsPure []
  | cons head tail ih =>
      simp only [List.mapM_cons]
      exact unitCollectTagsBind (tags head) (fun value =>
        unitCollectTagsBind ih (fun values => unitCollectTagsPure (value :: values)))

private theorem unitCollectTagsAxes {E S R A T O : Type}
    (ops : UnitRegionCollectOps (ConstructorObservationM (Sum CollectionFailure E) (CollectionHeap × S)) R A T O)
    (ranges : List R) :
    UnitCollectTags (regionSizeOpen (observeRegionSizeOps ops.axes) ranges)
      (regionAxesGeneric (observeUnitCollectOps ops).axes ranges) := by
  let src := observeRegionSizeOps ops.axes
  let dst := (observeUnitCollectOps ops).axes
  change UnitCollectTags (tupleMapDispatch src ranges) (tupleMapDispatch dst ranges)
  have element (range : R) : UnitCollectTags (src.element range) (dst.element range) :=
    unitCollectTagsAction _ _
  have splat (value : A) (other : T) :
      UnitCollectTags (src.applyIterateOther value other) (dst.applyIterateOther value other) :=
    unitCollectTagsAction _ _
  have scan (ranges : List R) := unitCollectTagsBind (unitCollectTagsMapM _ _ element ranges)
    (fun values => unitCollectTagsPure (Sum.inl values : Sum (List A) T))
  induction ranges with
  | nil =>
      rw [tupleMapDispatch.eq_def, tupleMapDispatch.eq_def]
      exact unitCollectTagsPure (Sum.inl [] : Sum (List A) T)
  | cons head tail ih =>
      rw [tupleMapDispatch.eq_def, tupleMapDispatch.eq_def]
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
      have selectDst : dst.selected dst.element (head :: tail) =
          (src.selected src.element (head :: tail)).map liftUnitCollectAxes := rfl
      rw [selectDst]
      cases selection : ops.axes.selected ops.axes.element (head :: tail) with
      | some action =>
          have chosen : src.selected src.element (head :: tail) =
              some (observeConstructorAction action (fun reply => .selectedMap (head :: tail) (reply.map sizeMappingTag))) := by
            simp only [src, observeRegionSizeOps, selection, Option.map_some]
          simp only [chosen, Option.map_some]
          exact unitCollectTagsAction _ _
      | none =>
          have chosen : src.selected src.element (head :: tail) = none := by
            simp only [src, observeRegionSizeOps, selection, Option.map_none]
          simp only [chosen, Option.map_none]
          by_cases large : 32 ≤ (head :: tail).length
          · simp only [if_pos large]
            exact scan _
          · simp only [if_neg large]
            cases tail with
            | nil =>
                simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head]
            | cons b rest =>
                cases rest with
                | nil =>
                    simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head, b]
                | cons c rest =>
                    cases rest with
                    | nil =>
                        simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head, b, c]
                    | cons d rest =>
                        dsimp only
                        apply unitCollectTagsBind (element head)
                        intro value
                        apply unitCollectTagsBind ih
                        intro returned
                        cases returned with
                        | inl values => exact unitCollectTagsPure (Sum.inl (value :: values) : Sum (List A) T)
                        | inr other =>
                            exact unitCollectTagsBind (splat value other)
                              (fun values => unitCollectTagsPure (Sum.inl values : Sum (List A) T))

private theorem unitCollectNonempty {E S R A T O : Type}
    (axesTrace : RegionSizeObservations)
    (ops : UnitRegionCollectOps (ConstructorObservationM (Sum CollectionFailure E) (CollectionHeap × S)) R A T O)
    (layout : JuliaLean.base.array.MemoryLayout) (head : R) (tail : List R)
    (initial : CollectionHeap × S) (arity : TupleArity (head :: tail)) :
    match (collectUnitRegionGeneric (observeUnitCollectOps ops) layout (head :: tail)).run (initial, []) with
    | none => True
    | some (reply, (final, records)) => UnitCollectNonemptyObservation (head :: tail) initial final reply records := by
  have tags := unitCollectTagsAxes ops (head :: tail) (initial, []) []
  have traced := axesTrace (Sum CollectionFailure E) (CollectionHeap × S) R A T ops.axes (head :: tail) initial arity
  simp only [unitCollectTagState, List.map_nil, List.nil_append] at tags
  unfold collectUnitRegionGeneric
  rw [unitCollectBindRun, tags]
  cases axes : (regionSizeOpen (observeRegionSizeOps ops.axes) (head :: tail)).run (initial, []) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, middle, nested⟩ := pair
      rw [axes] at traced
      cases reply with
      | error error =>
          exact Or.inr ⟨error, nested, rfl, traced, rfl⟩
      | ok value =>
          simp only [Option.map_some, observeUnitCollectOps]
          rw [observeConstructorAction_bind_run]
          cases ran : (ops.collect value (head :: tail)).run middle with
          | none => trivial
          | some pair =>
              obtain ⟨reply, final⟩ := pair
              cases reply with
              | error error => exact Or.inl ⟨value, middle, nested, .error error, rfl, traced, rfl⟩
              | ok result => exact Or.inl ⟨value, middle, nested, .ok result, rfl, traced, rfl⟩

theorem UnitRegionCollectObservations_ofSize (axesTrace : RegionSizeObservations) :
    UnitRegionCollectObservations := by
  intro E S R A T O ops layout ranges heap state arity _ valid
  cases ranges with
  | nil =>
      rw [unitRegionCollectEmptyObservation ops layout heap state (valid rfl)]
      exact ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons head tail =>
      have checked := unitCollectNonempty axesTrace ops layout head tail (heap, state) arity
      cases ran : (collectUnitRegionGeneric (observeUnitCollectOps ops) layout (head :: tail)).run
        ((heap, state), []) with
      | none => exact List.cons_ne_nil _ _
      | some pair =>
          obtain ⟨reply, final, records⟩ := pair
          rw [ran] at checked
          simpa only [List.cons_ne_nil, if_false] using checked

theorem UnitRegionCollectObservations_proven : UnitRegionCollectObservations :=
  UnitRegionCollectObservations_ofSize RegionSizeObservations_proven

open JuliaLean.Registry

def RegionCollectionEntries : List Entry := [
  { id := "multidimensional-unit-region-collect-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.collect(inds::CartesianIndices{N, R}) where {N,R<:NTuple{N, AbstractUnitRange}}"],
    statement := "Unit-range CartesianIndices collection finishes the actual axes map before _collect_indices receives those exact axes and the original region. Arbitrary positive-rank selected dispatch returns, throws and shared-state mutations are retained. The closed rank-zero case allocates a fresh zero-dimensional Array containing one empty CartesianIndex and preserves all old heap objects.",
    source := "base/multidimensional.jl:387,631-633; base/tuple.jl:358-401; base/array.jl:788-797",
    status := .proven, prop := ``UnitRegionCollectObservations, thm := some ``UnitRegionCollectObservations_proven,
    notes := "No axes/collection correctness law is assumed. Known tuple traversal is explicit and covered; rank-zero _collect_indices reuses the installed concrete heap collector through standard monad lifting. The existing MemoryLayout and physical allocation boundaries remain explicit. Only actual tuple/heap representation and datatype layout invariants are assumed." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3
