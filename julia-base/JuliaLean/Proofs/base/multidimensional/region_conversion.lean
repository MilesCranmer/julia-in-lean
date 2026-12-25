import JuliaLean.Proofs.base.multidimensional.except_decidability

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

abbrev RegionConversionNative := Models1Group5.RangeDependencies.OrdinalRange64

/-- Select a public entry without replacing any part of its implementation. -/
inductive RegionConversionEntry where
  | generated (target : RegionConversionKind)
  | abstractUnit | varargAbstractUnitInt | varargAbstractUnit

def regionConversionEntryKind : RegionConversionEntry → RegionConversionKind
  | .generated target => target
  | _ => .abstractUnit

def runRegionConversion {m : Type → Type} [Monad m]
    [MonadExceptOf JuliaLean.base.range.Exc m] {C O T : Type}
    (entry : RegionConversionEntry) (ops : RegionConversionOps m C O T)
    (fields : List (RegionConversionField C)) : m (RegionConvertedTuple C O T) :=
  match entry with
  | .generated target => regionConvertGenerated ops target fields
  | .abstractUnit => JuliaLean.base.multidimensional.Models2Group3.regionConvertAbstractUnit ops fields
  | .varargAbstractUnitInt => JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargAbstractUnitInt ops fields
  | .varargAbstractUnit => JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargAbstractUnit ops fields

/-- Mathematical/native subtype specification, independent of tuple map and
of all installed conversion/normalization implementations. Raw stored values,
including unchecked OneTo stops and all machine extrema, are included. -/
def RegionNativeConverted {C O : Type} (target : RegionConversionKind)
    (input : RegionConversionNative) (output : RegionConvertedValue C O) : Prop :=
  match target with
  | .ordinal => output = .inl (.inl input)
  | .abstractUnit =>
      match input with
      | .oneTo _ | .unit _ => output = .inl (.inl input)
      | .stepped _ => False
  | .stepped =>
      ∃ result : JuliaLean.base.range.StepRange I64 I64,
        output = .inl (.inl (.stepped result)) ∧
        match input with
        | .stepped original => result = original
        | .oneTo original =>
            result.start.val = 1 ∧ result.step.val = 1 ∧
              result.stop.val = max 0 original.stop.val
        | .unit original =>
            result.start = original.start ∧ result.step.val = 1 ∧
              result.stop.val = max original.stop.val (original.start.val - 1)

abbrev RegionConversionM (E S : Type) :=
  ExceptT (Sum JuliaLean.base.range.Exc E) (StateT S Option)

local instance regionConversionObservationError {E S : Type} :
    MonadExceptOf JuliaLean.base.range.Exc (RegionConversionM E S) where
  throw error := ExceptT.mk fun state => some (.error (.inl error), state)
  tryCatch action handler := ExceptT.mk fun state =>
    match action.run state with
    | none => none
    | some (.ok value, state') => some (.ok value, state')
    | some (.error (.inl error), state') => (handler error).run state'
    | some (.error (.inr error), state') => some (.error (.inr error), state')

inductive RegionConversionEvent (E C O T : Type) where
  | convert (target : RegionConversionKind) (field : C)
      (result : Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedValue C O))
  | map (target : RegionConversionKind) (fields : List (RegionConversionField C))
      (result : Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedTuple C O T))
  | splat (head : RegionConvertedValue C O) (tail : T)
      (result : Except (Sum JuliaLean.base.range.Exc E) (List (RegionConvertedValue C O)))
  | forward (target : RegionConversionTarget) (fields : List (RegionConversionField C))
      (result : Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedTuple C O T))

abbrev RegionConversionRecord (E S C O T : Type) :=
  S × S × RegionConversionEvent E C O T

def observeRegionConversionAction {E S Event A : Type}
    (action : RegionConversionM E S A)
    (event : Except (Sum JuliaLean.base.range.Exc E) A → Event) :
    RegionConversionM E (S × List (S × S × Event)) A :=
  ExceptT.mk fun (state, events) =>
    match action.run state with
    | none => none
    | some (result, state') =>
        some (result, (state', events ++ [(state, state', event result)]))

/-- A selected map is observed atomically, including its calls to the actual
original conversion function. Projecting its audited function back to that
original function leaves the arbitrary state/effects unchanged. -/
def observeRegionConversionOps {E S C O T : Type}
    (ops : RegionConversionOps (RegionConversionM E S) C O T) :
    RegionConversionOps
      (RegionConversionM E (S × List (RegionConversionRecord E S C O T))) C O T where
  customConvert := fun target field =>
    observeRegionConversionAction (ops.customConvert target field) (.convert target field)
  selectedMap := fun target _ fields =>
    (ops.selectedMap target (regionConvertField ops target) fields).map fun action =>
      observeRegionConversionAction action (.map target fields)
  applyIterateOther := fun head tail =>
    observeRegionConversionAction (ops.applyIterateOther head tail) (.splat head tail)
  selectedConvert := fun target fields => (ops.selectedConvert target fields).map fun action =>
    observeRegionConversionAction action (.forward target fields)

def regionConversionEventError {E C O T : Type} :
    RegionConversionEvent E C O T → Option (Sum JuliaLean.base.range.Exc E)
  | .convert _ _ (.error error) | .map _ _ (.error error)
  | .splat _ _ (.error error) | .forward _ _ (.error error) => some error
  | _ => none

def regionConversionCustomFields {C : Type} (fields : List (RegionConversionField C)) : List C :=
  fields.filterMap fun field => match field with
    | .inl _ => none
    | .inr custom => some custom

def regionConversionCalls {E C O T : Type} (events : List (RegionConversionEvent E C O T)) :=
  events.filterMap fun event => match event with
    | .convert target field result => some (target, field, result)
    | _ => none

def regionConversionMaps {E C O T : Type} (events : List (RegionConversionEvent E C O T)) :=
  events.filterMap fun event => match event with
    | .map target fields result => some (target, fields, result)
    | _ => none

def regionConversionForwards {E C O T : Type} (events : List (RegionConversionEvent E C O T)) :=
  events.filterMap fun event => match event with
    | .forward target fields result => some (target, fields, result)
    | _ => none

def RegionConversionStateThread {S Event : Type} (initial final : S)
    (records : List (S × S × Event)) : Prop :=
  (records = [] → final = initial) ∧
  (∀ record, records[0]? = some record → record.1 = initial) ∧
  (∀ i left right, records[i]? = some left → records[i + 1]? = some right →
    left.2.1 = right.1) ∧
  (∀ record, records.getLast? = some record → record.2.1 = final)

/-- The only legal nested conversion targets, expressed independently from
the forwarding functions and with mathematical tuple arity. -/
def RegionConversionForwardTarget (entry : RegionConversionEntry) (rank : Nat)
    (target : RegionConversionTarget) : Prop :=
  match entry, target with
  | .generated _, _ => False
  | .abstractUnit, .fixed actual .abstractUnit
  | .varargAbstractUnitInt, .fixed actual .abstractUnit
  | .varargAbstractUnit, .fixed actual .abstractUnit => actual.val = (rank : Int)
  | .varargAbstractUnit, .varargAbstractUnitInt => True
  | _, _ => False

/-- Source-order prefix and argument invariants. Selected map/convert are
atomic calls, and no laws or purity assumptions are imposed on them. -/
def RegionConversionCallOrder {E C O T : Type} (entry : RegionConversionEntry)
    (fields : List (RegionConversionField C))
    (events : List (RegionConversionEvent E C O T)) : Prop :=
  (∃ rest, regionConversionCustomFields fields =
    (regionConversionCalls events).map (fun call => call.2.1) ++ rest) ∧
  (regionConversionMaps events).length ≤ 1 ∧
  (regionConversionForwards events).length ≤ 1 ∧
  (∀ (i : Nat) (event : RegionConversionEvent E C O T), events[i]? = some event → match event with
    | .convert target _ _ =>
        target = regionConversionEntryKind entry ∧
        ∀ j earlier, j < i → events[j]? = some earlier →
          ∃ t c r, earlier = .convert t c r
    | .map target actual _ =>
        target = regionConversionEntryKind entry ∧ actual ≠ [] ∧
        regionConversionHasCustom actual = true ∧
        (∃ initialPart, fields = initialPart ++ actual) ∧
        (actual = fields ∨ (fields.length < 32 ∧ 3 ≤ actual.length)) ∧
        ∀ j earlier, j < i → events[j]? = some earlier →
          ∃ t c r, earlier = .convert t c r
    | .splat _ tail _ =>
        i + 1 = events.length ∧
        ∃ target actual, events[i - 1]? = some (.map target actual (.ok (.inr tail))) ∧
          actual ≠ fields
    | .forward target actual _ =>
        actual = fields ∧ regionConversionHasCustom fields = true ∧
        RegionConversionForwardTarget entry fields.length target ∧ events = [event])

/-- Pointwise conservation of a completed ordinary prefix. Native values
satisfy the mathematical target specification; custom values match the
actual call at their original ordinal position among custom fields. -/
def RegionConversionPrefix {E C O T : Type} (target : RegionConversionKind)
    (fields : List (RegionConversionField C))
    (events : List (RegionConversionEvent E C O T))
    (output : List (RegionConvertedValue C O)) : Prop :=
  output.length ≤ fields.length ∧
  ∀ (i : Nat) (input : RegionConversionField C) (value : RegionConvertedValue C O), fields[i]? = some input → output[i]? = some value →
    match input with
    | .inl native => RegionNativeConverted target native value
    | .inr custom =>
        (regionConversionCalls events)[(regionConversionCustomFields (fields.take i)).length]? =
          some (target, custom, .ok value)

/-- A successful map keeps its completed ordinary prefix and every selected
suffix result verbatim. The splat boundary is observed at its real call;
its arbitrary result remains the tail of the final tuple. -/
def RegionConversionReturn {E C O T : Type} (entry : RegionConversionEntry)
    (fields : List (RegionConversionField C))
    (events : List (RegionConversionEvent E C O T))
    (output : RegionConvertedTuple C O T) : Prop :=
  match regionConversionForwards events with
  | [(_, _, result)] => result = .ok output
  | [] =>
      match regionConversionMaps events with
      | [] => ∃ values, output = .inl values ∧ values.length = fields.length ∧
          RegionConversionPrefix (regionConversionEntryKind entry) fields events values
      | [(_, actual, .ok (.inl tail))] =>
          ∃ initialPart, output = .inl (initialPart ++ tail) ∧
            initialPart.length + actual.length = fields.length ∧
            RegionConversionPrefix (regionConversionEntryKind entry) fields events initialPart
      | [(_, actual, .ok (.inr tail))] =>
          (actual = fields → output = .inr tail) ∧
          (actual ≠ fields → ∃ initialPart head splatted,
            .splat head tail (.ok splatted) ∈ events ∧ output = .inl (initialPart ++ splatted) ∧
            initialPart.length + 1 + actual.length = fields.length ∧
            RegionConversionPrefix (regionConversionEntryKind entry) fields events (initialPart ++ [head]))
      | _ => False
  | _ => False

/-- Full-domain observational contract for all four public entries and all
three generated targets. It covers machine-sized arities, every custom
operation, arbitrary thrown values, aliasing and state mutation, arbitrary
non-Tuple or ill-typed returns, short and long tuple paths, and divergence.
The statement conserves independently observed values and input positions;
it does not supply a correctness law or rerun the map algorithm as an oracle.
Source: base/multidimensional.jl:359-364,369-372; base/tuple.jl:358-401. -/
def RegionConversionObservations : Prop :=
  ∀ (E S C O T : Type) (entry : RegionConversionEntry)
    (ops : RegionConversionOps (RegionConversionM E S) C O T)
    (fields : List (RegionConversionField C)) (initial : S),
    (fields.length : Int) ≤ IntTy.max .i64 →
    let observed := (runRegionConversion entry (observeRegionConversionOps ops) fields).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) =
      (runRegionConversion entry ops fields).run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map fun record => record.2.2
        RegionConversionStateThread initial final records ∧
        RegionConversionCallOrder entry fields events ∧
        (∀ i event error, events[i]? = some event →
          regionConversionEventError event = some error →
          i + 1 = events.length ∧ result = .error error) ∧
        (match result with
          | .error _ => True
          | .ok output => RegionConversionReturn entry fields events output)

def nativeRegionConversionOps :
    RegionConversionOps JuliaLean.base.range.JlX Empty Empty Empty where
  customConvert := fun _ impossible => nomatch impossible
  applyIterateOther := fun _ impossible => nomatch impossible

def RegionForall2 {α β : Type} (relation : α → β → Prop) (left : List α) (right : List β) : Prop :=
  left.length = right.length ∧ ∀ pair ∈ left.zip right, relation pair.1 pair.2

/-- Native conversions always retain tuple arity and positional values.
Ordinal targets preserve exact fields; AbstractUnitRange targets reject
StepRange even at step 1; StepRange targets preserve existing steps and
normalize unit emptiness mathematically. Every native stored value is
included, without a no-overflow, positive-length, or range-validity premise.
All forwarding methods are covered by this same independent specification.
Source: base/multidimensional.jl:359-364,369-372; base/range.jl:288,1354-1373. -/
def RegionConversionNativeCorrect : Prop :=
  ∀ (entry : RegionConversionEntry) (fields : List RegionConversionNative),
    (fields.length : Int) ≤ IntTy.max .i64 →
    match runRegionConversion entry nativeRegionConversionOps (fields.map Sum.inl) with
    | .ok (.inl output) =>
        RegionForall2 (RegionNativeConverted (regionConversionEntryKind entry)) fields output
    | .ok (.inr impossible) => nomatch impossible
    | .error error =>
        regionConversionEntryKind entry = .abstractUnit ∧
        error = .jl (.methodError "AbstractUnitRange{Int64}") ∧
        ∃ stepped, (.stepped stepped : RegionConversionNative) ∈ fields

/-- Rank zero is closed by the concrete empty tuple method, even when every
supplied selected operation would throw or diverge. No user callee can be
reached and arbitrary state is preserved. Source: base/multidimensional.jl:358-372;
base/tuple.jl:358. -/
def RegionConversionEmptyCorrect : Prop :=
  ∀ (E S C O T : Type) (entry : RegionConversionEntry)
    (ops : RegionConversionOps (RegionConversionM E S) C O T) (state : S),
    (runRegionConversion entry (observeRegionConversionOps ops) []).run (state, []) =
      some (.ok (.inl []), (state, []))

theorem RegionConversionEmptyCorrect_proven : RegionConversionEmptyCorrect := by
  intro E S C O T entry ops state
  cases entry <;>
    simp only [runRegionConversion,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertAbstractUnit,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargAbstractUnitInt,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargAbstractUnit,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertFixedCall,
      JuliaLean.base.multidimensional.Models2Group3.regionConversionHasCustom,
      List.any_nil, Bool.false_eq_true, ↓reduceIte,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertGenerated] <;>
    rw [JuliaLean.base.multidimensional.Models2Group3.tupleMapDispatch] <;>
    rfl

/-- Test instantiation whose selected map invokes its received function on
an arbitrary custom reference, including one absent from the input tuple.
It is a dispatch environment, not an implementation or a correctness law. -/
def probingRegionConversionOps {E S C O T : Type} (probe : C)
    (reply : RegionConversionKind → C → S →
      Option (Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedValue C O) × S)) :
    RegionConversionOps (RegionConversionM E S) C O T where
  customConvert := fun target field => ExceptT.mk (reply target field)
  selectedMap := fun _ f _ => some do
    let value ← f (.inr probe)
    return .inl [value]
  applyIterateOther := fun _ _ => pure []

/-- A selected map receives the actual generated function with its target
captured correctly. The chosen arbitrary reference is converted exactly as
requested; arbitrary results, errors, state changes, and nontermination are
retained. This detects a fake/unrelated function supplied to selected map,
or an invented result range/length assertion. Source: base/multidimensional.jl:359-372. -/
def RegionConversionSelectedFunctionCorrect : Prop :=
  ∀ (E S C O T : Type) (entry : RegionConversionEntry) (probe : C)
    (reply : RegionConversionKind → C → S →
      Option (Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedValue C O) × S))
    (fields : List (RegionConversionField C)) (state : S),
    (fields.length : Int) ≤ IntTy.max .i64 →
    regionConversionHasCustom fields = true →
    (runRegionConversion entry (probingRegionConversionOps (T := T) probe reply) fields).run state =
      (reply (regionConversionEntryKind entry) probe state).map fun (result, final) =>
        (result.map (fun value => Sum.inl [value]), final)

theorem regionConversionSelectedFunctionCorrect_proven :
    Models2Group3.RegionConversionSelectedFunctionCorrect := by
  intro E S C O T entry probe reply fields state _ hcustom
  have hne : fields.isEmpty = false := by
    cases fields with
    | nil => cases hcustom
    | cons _ _ => rfl
  cases entry <;>
    simp only [Models2Group3.runRegionConversion,
      Models2Group3.regionConversionEntryKind,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertAbstractUnit,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargAbstractUnitInt,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargAbstractUnit,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertFixedCall,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertGenerated,
      Models2Group3.probingRegionConversionOps, hcustom, ↓reduceIte] <;>
    rw [JuliaLean.base.multidimensional.Models2Group3.tupleMapDispatch.eq_def] <;>
    simp only [hne, hcustom, Bool.false_eq_true, ↓reduceIte,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertField,
      ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
      StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure, Option.map] <;>
    (cases reply _ probe state with
     | none => rfl
     | some p => rcases p with ⟨res, s'⟩; cases res <;> rfl)


inductive RegionUnitEntry where
  | int | unparameterized | varargInt | vararg

def regionUnitEntryTarget : RegionUnitEntry → RegionUnitTarget
  | .unparameterized => .unparameterized
  | _ => .int

def runRegionUnitConversion {m : Type → Type} [Monad m]
    [MonadExceptOf JuliaLean.base.range.Exc m] {C O T BC : Type}
    (entry : RegionUnitEntry) (ops : RegionUnitConversionOps m C O T BC)
    (fields : List (RegionConversionField C)) : m (RegionConvertedTuple C O T) :=
  match entry with
  | .int => JuliaLean.base.multidimensional.Models2Group3.regionConvertUnitInt ops fields
  | .unparameterized => JuliaLean.base.multidimensional.Models2Group3.regionConvertUnit ops fields
  | .varargInt => JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargUnitInt ops fields
  | .vararg => JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargUnit ops fields

inductive RegionUnitEvent (E C O T BC : Type) where
  | base (event : RegionConversionEvent E C O T)
  | broadcasted (target : RegionUnitTarget) (argument : RegionConvertedTuple C O T)
      (result : Except (Sum JuliaLean.base.range.Exc E) (RegionUnitBroadcast BC))
  | materialize (value : BC)
      (result : Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedTuple C O T))

def observeRegionUnitOps {E S C O T BC : Type}
    (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC) :
    RegionUnitConversionOps
      (RegionConversionM E (S × List (S × S × RegionUnitEvent E C O T BC))) C O T BC where
  customConvert := fun target field =>
    observeRegionConversionAction (ops.customConvert target field) (fun r => .base (.convert target field r))
  selectedMap := fun target _ fields =>
    (ops.selectedMap target (regionConvertField ops.toRegionConversionOps target) fields).map fun action =>
      observeRegionConversionAction action (fun r => .base (.map target fields r))
  applyIterateOther := fun head tail =>
    observeRegionConversionAction (ops.applyIterateOther head tail) (fun r => .base (.splat head tail r))
  selectedConvert := fun target fields => (ops.selectedConvert target fields).map fun action =>
    observeRegionConversionAction action (fun r => .base (.forward target fields r))
  broadcasted := fun target argument =>
    observeRegionConversionAction (ops.broadcasted target argument) (.broadcasted target argument)
  materialize := fun value => observeRegionConversionAction (ops.materialize value) (.materialize value)

def regionUnitEventError {E C O T BC : Type} :
    RegionUnitEvent E C O T BC → Option (Sum JuliaLean.base.range.Exc E)
  | .base event => regionConversionEventError event
  | .broadcasted _ _ (.error error) | .materialize _ (.error error) => some error
  | _ => none

def RegionUnitForwardTarget (entry : RegionUnitEntry) (rank : Nat)
    (target : RegionConversionTarget) : Prop :=
  match target with
  | .fixedAbstractUnit actual | .fixed actual .abstractUnit => actual.val = (rank : Int)
  | .fixedUnitInt actual =>
      (entry = .varargInt ∨ entry = .vararg) ∧ actual.val = (rank : Int)
  | .varargUnitInt => entry = .vararg
  | _ => False

def regionUnitRootForward : RegionConversionTarget → Bool
  | .fixedUnitInt _ | .varargUnitInt => true
  | _ => false

/-- UnitRange's two constructor targets differ on an existing UnitRange:
the Int target preserves the object, while the unparameterized constructor
normalizes empty stops. This is a mathematical endpoint specification. -/
def RegionNativeUnitConverted {C O : Type} (target : RegionUnitTarget)
    (input : RegionConversionNative) (output : RegionConvertedValue C O) : Prop :=
  ∃ result : JuliaLean.base.range.UnitRange I64,
    output = .inl (.inl (.unit result)) ∧
    match input with
    | .stepped _ => False
    | .oneTo original => result.start.val = 1 ∧ result.stop.val = max 0 original.stop.val
    | .unit original =>
        match target with
        | .int => result = original
        | .unparameterized =>
            result.start = original.start ∧
              result.stop.val = max original.stop.val (original.start.val - 1)

/-- All effects before broadcasting are conversion effects; every lowered
materialize receives the exact broadcasted return, and final custom results
are preserved without a tuple or element assertion. Selected root forwarding
returns before broadcasting. Native descriptor outputs obey independent
endpoint mathematics. All callable operations and thrown values are arbitrary.
Source: base/multidimensional.jl:365-368,373-376; base/broadcast.jl:921-922. -/
def RegionUnitConversionObservations : Prop :=
  ∀ (E S C O T BC : Type) (entry : RegionUnitEntry)
    (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (fields : List (RegionConversionField C)) (initial : S),
    (fields.length : Int) ≤ IntTy.max .i64 →
    let observed := (runRegionUnitConversion entry (observeRegionUnitOps ops) fields).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) =
      (runRegionUnitConversion entry ops fields).run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map fun record => record.2.2
        let ordinary := events.filterMap fun event => match event with
          | .base (.forward _ _ _) => none
          | .base event => some event
          | _ => none
        RegionConversionStateThread initial final records ∧
        RegionConversionCallOrder (.generated .abstractUnit) fields ordinary ∧
        (∀ i event error, events[i]? = some event → regionUnitEventError event = some error →
          i + 1 = events.length ∧ result = .error error) ∧
        (∀ (i : Nat) (event : RegionUnitEvent E C O T BC), events[i]? = some event → match event with
          | .base (.forward target actual reply) =>
              actual = fields ∧ regionConversionHasCustom fields = true ∧
              RegionUnitForwardTarget entry fields.length target ∧
              (regionUnitRootForward target = true → events = [event] ∧ result = reply) ∧
              ∀ j earlier, j < i → events[j]? = some earlier → False
          | .base _ => ∀ j earlier, j < i → events[j]? = some earlier →
              ∃ base, earlier = .base base
          | .broadcasted target argument reply =>
              target = regionUnitEntryTarget entry ∧ regionConvertedNative argument = none ∧
              (∀ j earlier, j < i → events[j]? = some earlier → ∃ base, earlier = .base base) ∧
              (∀ convertedTarget convertedReply,
                .base (.forward convertedTarget fields convertedReply) ∈ events →
                convertedReply = .ok argument) ∧
              (∀ bc, reply = .ok (.other bc) →
                ∀ output, result = .ok output → .materialize bc (.ok output) ∈ events) ∧
              (∀ nativeTarget nativeFields output,
                reply = .ok (.native nativeTarget nativeFields) → result = .ok output →
                ∃ values, output = .inl values ∧
                  RegionForall2 (RegionNativeUnitConverted nativeTarget) nativeFields values)
          | .materialize value reply =>
              i + 1 = events.length ∧ result = reply ∧
              ∃ target argument,
                events[i - 1]? = some (.broadcasted target argument (.ok (.other value))))

def regionNativeValue (value : RegionConvertedValue Empty Empty) : RegionConversionNative :=
  match value with
  | .inl (.inl native) => native
  | .inl (.inr impossible) | .inr impossible => nomatch impossible

def nativeRegionUnitOps :
    RegionUnitConversionOps JuliaLean.base.range.JlX Empty Empty Empty Empty where
  toRegionConversionOps := nativeRegionConversionOps
  broadcasted := fun target argument => match argument with
    | .inl values => pure (.native target (values.map regionNativeValue))
    | .inr impossible => nomatch impossible
  materialize := fun impossible => nomatch impossible

/-- Complete native result/error contract for all four UnitRange entries.
The whole AbstractUnitRange conversion precedes constructors, so any stored
StepRange causes its AbstractUnitRange MethodError even when earlier fields
could have been broadcast. Every machine-sized tuple and raw stored endpoint
is included. Source: base/multidimensional.jl:365-368,373-376. -/
def RegionUnitConversionNativeCorrect : Prop :=
  ∀ (entry : RegionUnitEntry) (fields : List RegionConversionNative),
    (fields.length : Int) ≤ IntTy.max .i64 →
    match runRegionUnitConversion entry nativeRegionUnitOps (fields.map Sum.inl) with
    | .ok (.inl output) =>
        RegionForall2 (RegionNativeUnitConverted (regionUnitEntryTarget entry)) fields output
    | .ok (.inr impossible) => nomatch impossible
    | .error error =>
        error = .jl (.methodError "AbstractUnitRange{Int64}") ∧
        ∃ stepped, (.stepped stepped : RegionConversionNative) ∈ fields

abbrev RegionConcreteM (E S : Type) := ExceptT (Sum Error E) (StateT S Option)

local instance regionConcreteObservationError {E S : Type} :
    MonadExceptOf Error (RegionConcreteM E S) where
  throw error := ExceptT.mk fun state => some (.error (.inl error), state)
  tryCatch action handler := ExceptT.mk fun state =>
    match action.run state with
    | none => none
    | some (.ok value, state') => some (.ok value, state')
    | some (.error (.inl error), state') => (handler error).run state'
    | some (.error (.inr error), state') => some (.error (.inr error), state')

inductive RegionConcreteEvent (E Tag C Converted Value Other : Type) where
  | convert (target : Tag) (fields : List (RegionConversionField C))
      (result : Except (Sum Error E) Converted)
  | construct (converted : Converted)
      (result : Except (Sum Error E) (RegionConstructedValue Tag Value Other))

def observeRegionConcreteAction {E S Event A : Type}
    (action : RegionConcreteM E S A) (event : Except (Sum Error E) A → Event) :
    RegionConcreteM E (S × List (S × S × Event)) A :=
  ExceptT.mk fun (state, events) =>
    match action.run state with
    | none => none
    | some (result, state') =>
        some (result, (state', events ++ [(state, state', event result)]))

def observeRegionConcreteOps {E S Tag C Converted Value Other : Type}
    (ops : RegionConcreteConversionOps (RegionConcreteM E S) Tag C Converted Value Other) :
    RegionConcreteConversionOps
      (RegionConcreteM E (S × List (S × S × RegionConcreteEvent E Tag C Converted Value Other)))
      Tag C Converted Value Other where
  convertTuple := fun target fields =>
    observeRegionConcreteAction (ops.convertTuple target fields) (.convert target fields)
  construct := fun converted =>
    observeRegionConcreteAction (ops.construct converted) (.construct converted)

/-- The final assertion uses exact invariant tuple-type identity and the
mathematical source rank. It runs after conversion and construction, retaining
their mutation even when the constructed value has a wrong type or rank.
Every selected return/error/divergence is quantified, including constructors
returning a non-region. Source: base/multidimensional.jl:378-379;
doc/src/manual/types.md:703-721 (invariance). -/
def RegionConcreteConversionObservations : Prop :=
  ∀ (E S Tag C Converted Value Other : Type) (inst : DecidableEq Tag),
    letI := inst
    ∀ (ops : RegionConcreteConversionOps (RegionConcreteM E S) Tag C Converted Value Other)
      (target : Tag) (fields : List (RegionConversionField C)) (initial : S),
      (fields.length : Int) ≤ IntTy.max .i64 →
      let observed :=
        (JuliaLean.base.multidimensional.Models2Group3.regionConvertConcrete
          (observeRegionConcreteOps ops) target fields).run (initial, [])
      (observed.map fun (result, (state, _)) => (result, state)) =
        (JuliaLean.base.multidimensional.Models2Group3.regionConvertConcrete ops target fields).run initial ∧
      match observed with
      | none => True
      | some (result, (final, records)) =>
          RegionConversionStateThread initial final records ∧
          match (records.map (fun record => record.2.2) : List (RegionConcreteEvent E Tag C Converted Value Other)) with
          | [.convert actual original (.error error)] =>
              actual = target ∧ original = fields ∧ result = .error error
          | [.convert actual original (.ok converted), .construct argument reply] =>
              actual = target ∧ original = fields ∧ argument = converted ∧
              match reply with
              | .error error => result = .error error
              | .ok (.other _) => result = .error (.inl .typeError)
              | .ok (.region rank fieldType value) =>
                  ((rank.val = (fields.length : Int) ∧ fieldType = target) → result = .ok value) ∧
                  ((rank.val ≠ (fields.length : Int) ∨ fieldType ≠ target) →
                    result = .error (.inl .typeError))
          | _ => False

private theorem regionConversionForwardOutcome {E S C O T : Type}
    (entry : RegionConversionEntry) (fields : List (RegionConversionField C))
    (target : RegionConversionTarget) (custom : regionConversionHasCustom fields = true)
    (legal : RegionConversionForwardTarget entry fields.length target)
    (action : RegionConversionM E S (RegionConvertedTuple C O T)) (initial : S) :
    let observed := (observeRegionConversionAction action (.forward target fields)).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) = action.run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map fun record => record.2.2
        RegionConversionStateThread initial final records ∧
        RegionConversionCallOrder entry fields events ∧
        (∀ i event error, events[i]? = some event →
          regionConversionEventError event = some error →
          i + 1 = events.length ∧ result = .error error) ∧
        (match result with
          | .error _ => True
          | .ok output => RegionConversionReturn entry fields events output) := by
  simp only [observeRegionConversionAction, ExceptT.run_mk]
  cases run : action.run initial with
  | none => exact ⟨rfl, trivial⟩
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        · intro record found
          cases found
          rfl
        · intro i first next reached adjacent
          cases i <;> simp at adjacent
        · intro record found
          cases found
          rfl
      · refine ⟨⟨regionConversionCustomFields fields, rfl⟩, Nat.zero_le _, Nat.le_refl _, ?_⟩
        intro i event found
        cases i with
        | zero =>
            cases found
            exact ⟨rfl, custom, legal, rfl⟩
        | succ i => simp at found
      · intro i event error found detected
        cases i with
        | zero => cases found; cases reply <;> simp_all [regionConversionEventError]
        | succ i => simp at found
      · cases reply <;> simp [RegionConversionReturn, regionConversionForwards]

private def RegionConversionOutcome {E S C O T : Type}
    (entry : RegionConversionEntry) (fields : List (RegionConversionField C)) (initial : S)
    (actual : RegionConversionM E S (RegionConvertedTuple C O T))
    (traced : RegionConversionM E (S × List (RegionConversionRecord E S C O T)) (RegionConvertedTuple C O T)) : Prop :=
  let observed := traced.run (initial, [])
  (observed.map fun (result, (state, _)) => (result, state)) = actual.run initial ∧
  match observed with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map fun record => record.2.2
      RegionConversionStateThread initial final records ∧
      RegionConversionCallOrder entry fields events ∧
      (∀ i event error, events[i]? = some event → regionConversionEventError event = some error →
        i + 1 = events.length ∧ result = .error error) ∧
      match result with
      | .error _ => True
      | .ok output => RegionConversionReturn entry fields events output

private theorem regionConversionOutcomeGenerated {E S C O T : Type}
    (entry : RegionConversionEntry) (fields : List (RegionConversionField C)) (initial : S)
    (kind : RegionConversionKind) (same : regionConversionEntryKind entry = kind)
    (actual : RegionConversionM E S (RegionConvertedTuple C O T))
    (traced : RegionConversionM E (S × List (RegionConversionRecord E S C O T)) (RegionConvertedTuple C O T))
    (proof : RegionConversionOutcome (.generated kind) fields initial actual traced) :
    RegionConversionOutcome entry fields initial actual traced := by
  unfold RegionConversionOutcome at *
  refine ⟨proof.1, ?_⟩
  have trace := proof.2
  cases ran : traced.run (initial, []) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [ran] at trace
      obtain ⟨thread, ⟨convertPrefix, maps, forwards, calls⟩, errors, returned⟩ := trace
      refine ⟨thread, ⟨convertPrefix, maps, forwards, ?_⟩, errors, ?_⟩
      · intro i event found
        have checked := calls i event found
        cases event with
        | convert target value reply =>
            simpa only [same, show regionConversionEntryKind (.generated kind) = kind from rfl] using checked
        | map target suffix reply =>
            simpa only [same, show regionConversionEntryKind (.generated kind) = kind from rfl] using checked
        | splat head tail reply => exact checked
        | forward target actual reply =>
            exact False.elim (by
              have legal := checked.2.2.1
              cases target <;> exact legal)
      · cases reply with
        | error _ => trivial
        | ok output =>
            simpa only [RegionConversionReturn, same,
              show regionConversionEntryKind (.generated kind) = kind from rfl] using returned

theorem RegionConversionObservations_ofGenerated
    (generated : ∀ (E S C O T : Type) (target : RegionConversionKind)
      (ops : RegionConversionOps (RegionConversionM E S) C O T)
      (fields : List (RegionConversionField C)) (initial : S),
      (fields.length : Int) ≤ IntTy.max .i64 →
      RegionConversionOutcome (.generated target) fields initial
        (regionConvertGenerated ops target fields)
        (regionConvertGenerated (observeRegionConversionOps ops) target fields)) :
    RegionConversionObservations := by
  intro E S C O T entry ops fields initial arity
  change RegionConversionOutcome entry fields initial (runRegionConversion entry ops fields)
    (runRegionConversion entry (observeRegionConversionOps ops) fields)
  have fixedRank : (JInt.wrap .i64 (fields.length : Int)).val = fields.length := by
    exact wrapInt_of_inRange .i64 _ ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), arity⟩
  have fallback (entry : RegionConversionEntry) (same : regionConversionEntryKind entry = .abstractUnit)
      (legal : RegionConversionForwardTarget entry fields.length
        (.fixed (JInt.wrap .i64 (fields.length : Int)) .abstractUnit)) :
      RegionConversionOutcome entry fields initial (regionConvertFixedCall ops .abstractUnit fields)
        (regionConvertFixedCall (observeRegionConversionOps ops) .abstractUnit fields) := by
    unfold regionConvertFixedCall
    by_cases custom : regionConversionHasCustom fields = true
    · simp only [if_pos custom, observeRegionConversionOps]
      cases selected : ops.selectedConvert (.fixed (JInt.wrap .i64 (fields.length : Int)) .abstractUnit) fields with
      | none =>
          simp only [selected, Option.map_none]
          exact regionConversionOutcomeGenerated entry fields initial _ same _ _
            (generated E S C O T .abstractUnit ops fields initial arity)
      | some action =>
          simp only [selected, Option.map_some]
          exact regionConversionForwardOutcome entry fields _ custom legal action initial
    · simp only [if_neg custom]
      exact regionConversionOutcomeGenerated entry fields initial _ same _ _
        (generated E S C O T .abstractUnit ops fields initial arity)
  cases entry with
  | generated target => exact generated E S C O T target ops fields initial arity
  | abstractUnit => exact fallback .abstractUnit rfl fixedRank
  | varargAbstractUnitInt => exact fallback .varargAbstractUnitInt rfl fixedRank
  | varargAbstractUnit =>
      simp only [runRegionConversion, regionConvertVarargAbstractUnit]
      by_cases custom : regionConversionHasCustom fields = true
      · simp only [if_pos custom, observeRegionConversionOps]
        cases selected : ops.selectedConvert .varargAbstractUnitInt fields with
        | none =>
            simp only [selected, Option.map_none]
            exact fallback .varargAbstractUnit rfl fixedRank
        | some action =>
            simp only [selected, Option.map_some]
            exact regionConversionForwardOutcome .varargAbstractUnit fields .varargAbstractUnitInt custom trivial action initial
      · simp only [if_neg custom]
        exact fallback .varargAbstractUnit rfl fixedRank

private def RegionConversionErases {E S R A : Type}
    (traced : RegionConversionM E (S × List R) A) (actual : RegionConversionM E S A) : Prop :=
  ∀ initial prior, ((traced.run (initial, prior)).map fun (reply, (final, _)) => (reply, final)) =
    actual.run initial

private theorem regionConversionBindRun {E S A B : Type} (action : RegionConversionM E S A)
    (next : A → RegionConversionM E S B) (state : S) :
    (action >>= next).run state =
      match action.run state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => (next value).run final := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind]
  cases action state with
  | none => rfl
  | some pair => obtain ⟨reply, _⟩ := pair; cases reply <;> rfl

private theorem regionConversionErasesBind {E S R A B : Type}
    {traced : RegionConversionM E (S × List R) A} {actual : RegionConversionM E S A}
    {tracedNext : A → RegionConversionM E (S × List R) B} {actualNext : A → RegionConversionM E S B}
    (head : RegionConversionErases traced actual)
    (tail : ∀ value, RegionConversionErases (tracedNext value) (actualNext value)) :
    RegionConversionErases (traced >>= tracedNext) (actual >>= actualNext) := by
  intro initial prior
  rw [regionConversionBindRun, regionConversionBindRun, ← head initial prior]
  cases traced.run (initial, prior) with
  | none => rfl
  | some pair =>
      obtain ⟨reply, middle, records⟩ := pair
      cases reply with
      | error _ => rfl
      | ok value => exact tail value middle records

private theorem regionConversionErasesPure {E S R A : Type} (value : A) :
    RegionConversionErases (E := E) (S := S) (R := R) (pure value) (pure value) :=
  fun _ _ => rfl

private theorem regionConversionErasesObserve {E S Event A : Type}
    (action : RegionConversionM E S A) (emit : Except (Sum JuliaLean.base.range.Exc E) A → Event) :
    RegionConversionErases (observeRegionConversionAction action emit) action := by
  intro initial prior
  simp only [observeRegionConversionAction, ExceptT.run_mk]
  cases action.run initial with
  | none => rfl
  | some pair => obtain ⟨reply, final⟩ := pair; rfl

private theorem regionConversionErasesMapM {E S R A B : Type}
    (traced : A → RegionConversionM E (S × List R) B) (actual : A → RegionConversionM E S B)
    (element : ∀ value, RegionConversionErases (traced value) (actual value)) (values : List A) :
    RegionConversionErases (values.mapM traced) (values.mapM actual) := by
  induction values with
  | nil => exact regionConversionErasesPure []
  | cons head tail ih =>
      simp only [List.mapM_cons]
      exact regionConversionErasesBind (element head) (fun value =>
        regionConversionErasesBind ih (fun values => regionConversionErasesPure (value :: values)))

private theorem regionConversionErasesTuple {E S Event A B T : Type}
    (traced : TupleMapOps (RegionConversionM E (S × List Event)) A B T)
    (actual : TupleMapOps (RegionConversionM E S) A B T)
    (element : ∀ value, RegionConversionErases (traced.element value) (actual.element value))
    (splat : ∀ value other, RegionConversionErases (traced.applyIterateOther value other) (actual.applyIterateOther value other))
    (select : ∀ input, match traced.selected traced.element input, actual.selected actual.element input with
      | some traced, some actual => RegionConversionErases traced actual
      | none, none => True
      | _, _ => False)
    (input : List A) :
    RegionConversionErases (tupleMapDispatch traced input) (tupleMapDispatch actual input) := by
  have scan (values : List A) := regionConversionErasesBind
    (regionConversionErasesMapM _ _ element values)
    (fun result => regionConversionErasesPure (Sum.inl result : Sum (List B) T))
  induction input with
  | nil =>
      rw [tupleMapDispatch.eq_def, tupleMapDispatch.eq_def]
      exact regionConversionErasesPure (Sum.inl [] : Sum (List B) T)
  | cons head tail ih =>
      rw [tupleMapDispatch.eq_def, tupleMapDispatch.eq_def]
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
      have selected := select (head :: tail)
      cases obs : traced.selected traced.element (head :: tail) <;>
        cases plain : actual.selected actual.element (head :: tail) <;> rw [obs, plain] at selected
      case some.some => exact selected
      case some.none | none.some => exact False.elim selected
      case none.none =>
        by_cases long : 32 ≤ (head :: tail).length
        · simp only [if_pos long]
          exact scan _
        · simp only [if_neg long]
          cases tail with
          | nil =>
              simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head]
          | cons second tail =>
              cases tail with
              | nil =>
                  simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head, second]
              | cons third tail =>
                  cases tail with
                  | nil =>
                      simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head, second, third]
                  | cons fourth tail =>
                      dsimp only
                      apply regionConversionErasesBind (element head)
                      intro first
                      apply regionConversionErasesBind ih
                      intro result
                      cases result with
                      | inl values => exact regionConversionErasesPure (Sum.inl (first :: values) : Sum (List B) T)
                      | inr other =>
                          exact regionConversionErasesBind (splat first other)
                            (fun result => regionConversionErasesPure (Sum.inl result : Sum (List B) T))

private theorem regionConversionErasesGenerated {E S C O T : Type}
    (ops : RegionConversionOps (RegionConversionM E S) C O T)
    (target : RegionConversionKind) (fields : List (RegionConversionField C)) :
    RegionConversionErases (regionConvertGenerated (observeRegionConversionOps ops) target fields)
      (regionConvertGenerated ops target fields) := by
  unfold regionConvertGenerated
  apply regionConversionErasesTuple
  · intro field
    cases field with
    | inl native =>
        simp only [regionConvertField, regionConversionLift]
        cases regionConvertNative target native
        · exact fun _ _ => rfl
        · exact regionConversionErasesPure _
    | inr custom => exact regionConversionErasesObserve _ _
  · intro head tail
    exact regionConversionErasesObserve _ _
  · intro input
    dsimp only
    by_cases custom : regionConversionHasCustom input = true
    · simp only [if_pos custom, observeRegionConversionOps]
      cases ops.selectedMap target (regionConvertField ops target) input with
      | none => trivial
      | some action => exact regionConversionErasesObserve _ _
    · simp only [if_neg custom]

theorem regionConversionObservationErases {E S C O T : Type}
    (ops : RegionConversionOps (RegionConversionM E S) C O T) (entry : RegionConversionEntry)
    (fields : List (RegionConversionField C)) (initial : S) :
    (((runRegionConversion entry (observeRegionConversionOps ops) fields).run (initial, [])).map
      fun (reply, (final, _)) => (reply, final)) = (runRegionConversion entry ops fields).run initial := by
  have fixed : RegionConversionErases
      (regionConvertFixedCall (observeRegionConversionOps ops) .abstractUnit fields)
      (regionConvertFixedCall ops .abstractUnit fields) := by
    unfold regionConvertFixedCall
    by_cases custom : regionConversionHasCustom fields = true
    · simp only [if_pos custom, observeRegionConversionOps]
      cases ops.selectedConvert (.fixed (JInt.wrap .i64 (fields.length : Int)) .abstractUnit) fields with
      | none => exact regionConversionErasesGenerated ops .abstractUnit fields
      | some action => exact regionConversionErasesObserve _ _
    · simpa only [if_neg custom] using regionConversionErasesGenerated ops .abstractUnit fields
  cases entry with
  | generated target => exact regionConversionErasesGenerated ops target fields initial []
  | abstractUnit | varargAbstractUnitInt => exact fixed initial []
  | varargAbstractUnit =>
      have wrapped : RegionConversionErases
          (regionConvertVarargAbstractUnit (observeRegionConversionOps ops) fields)
          (regionConvertVarargAbstractUnit ops fields) := by
        unfold regionConvertVarargAbstractUnit
        by_cases custom : regionConversionHasCustom fields = true
        · simp only [if_pos custom, observeRegionConversionOps]
          cases ops.selectedConvert .varargAbstractUnitInt fields with
          | none => exact fixed
          | some action => exact regionConversionErasesObserve _ _
        · simpa only [if_neg custom, regionConvertVarargAbstractUnitInt] using fixed
      exact wrapped initial []

private inductive RegionConversionChain {S Event : Type} :
    S → S → List (S × S × Event) → Prop where
  | nil (state : S) : RegionConversionChain state state []
  | cons {initial middle final event records} (tail : RegionConversionChain middle final records) :
      RegionConversionChain initial final ((initial, middle, event) :: records)

private theorem regionConversionChainAppend {S Event : Type}
    {initial middle final : S} {before after : List (S × S × Event)}
    (head : RegionConversionChain initial middle before) (tail : RegionConversionChain middle final after) :
    RegionConversionChain initial final (before ++ after) := by
  induction head with
  | nil => exact tail
  | cons _ ih => exact .cons (ih tail)

private theorem regionConversionChainThread {S Event : Type} {initial final : S}
    {records : List (S × S × Event)} (chain : RegionConversionChain initial final records) :
    RegionConversionStateThread initial final records := by
  induction chain with
  | nil _ => simp [RegionConversionStateThread]
  | @cons initial middle final event records chain ih =>
      refine ⟨by simp, ?_, ?_, ?_⟩
      · intro record found
        cases found
        rfl
      · intro i left right found later
        cases i with
        | zero => cases found; exact (ih.2.1 right later).symm
        | succ i => exact ih.2.2.1 i left right found later
      · intro record found
        cases records with
        | nil => cases found; exact (ih.1 rfl).symm
        | cons head tail => exact ih.2.2.2 record found

private def RegionConversionTrace {E S Event A : Type}
    (action : RegionConversionM E (S × List (S × S × Event)) A)
    (valid : List Event → Except (Sum JuliaLean.base.range.Exc E) A → Prop) : Prop :=
  ∀ initial prior, match action.run (initial, prior) with
  | none => True
  | some (reply, (final, records)) =>
      ∃ fresh, records = prior ++ fresh ∧ RegionConversionChain initial final fresh ∧
        valid (fresh.map fun record => record.2.2) reply

private theorem regionConversionTraceBind {E S Event A B : Type}
    {head : RegionConversionM E (S × List (S × S × Event)) A}
    {tail : A → RegionConversionM E (S × List (S × S × Event)) B}
    {first : List Event → Except (Sum JuliaLean.base.range.Exc E) A → Prop}
    {next : A → List Event → Except (Sum JuliaLean.base.range.Exc E) B → Prop}
    {valid : List Event → Except (Sum JuliaLean.base.range.Exc E) B → Prop}
    (front : RegionConversionTrace head first) (rest : ∀ value, RegionConversionTrace (tail value) (next value))
    (failed : ∀ events error, first events (.error error) → valid events (.error error))
    (continued : ∀ before after value reply, first before (.ok value) → next value after reply →
      valid (before ++ after) reply) :
    RegionConversionTrace (head >>= tail) valid := by
  intro initial prior
  have traced := front initial prior
  rw [regionConversionBindRun]
  cases ran : head.run (initial, prior) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, middle, records⟩ := pair
      rw [ran] at traced
      obtain ⟨before, assembly, chain, proof⟩ := traced
      cases reply with
      | error error => exact ⟨before, assembly, chain, failed _ _ proof⟩
      | ok value =>
          dsimp only
          have traced := rest value middle records
          cases ran : (tail value).run (middle, records) with
          | none => trivial
          | some pair =>
              obtain ⟨reply, final, records⟩ := pair
              rw [ran] at traced
              obtain ⟨after, finished, path, proof'⟩ := traced
              refine ⟨before ++ after, ?_, regionConversionChainAppend chain path, ?_⟩
              · rw [finished, assembly, List.append_assoc]
              · rw [List.map_append]
                exact continued _ _ _ _ proof proof'

private theorem regionConversionTraceObserve {E S Event A : Type}
    (action : RegionConversionM E S A) (emit : Except (Sum JuliaLean.base.range.Exc E) A → Event) :
    RegionConversionTrace (observeRegionConversionAction action emit)
      (fun events reply => events = [emit reply]) := by
  intro initial prior
  simp only [observeRegionConversionAction, ExceptT.run_mk]
  cases action.run initial with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      exact ⟨[(initial, final, emit reply)], rfl, .cons (.nil final), rfl⟩

private def RegionConversionFieldTrace {E C O T : Type}
    (target : RegionConversionKind) (field : RegionConversionField C)
    (events : List (RegionConversionEvent E C O T))
    (reply : Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedValue C O)) : Prop :=
  match field with
  | .inl native =>
      events = [] ∧ reply = match regionConvertNative target native with
        | .ok result => .ok (.inl (.inl result))
        | .error error => .error (.inl error)
  | .inr custom => events = [.convert target custom reply]

private theorem regionConversionTraceField {E S C O T : Type}
    (ops : RegionConversionOps (RegionConversionM E S) C O T)
    (target : RegionConversionKind) (field : RegionConversionField C) :
    RegionConversionTrace (regionConvertField (observeRegionConversionOps ops) target field)
      (RegionConversionFieldTrace target field) := by
  cases field with
  | inl native =>
      intro initial prior
      simp only [regionConvertField, regionConversionLift, RegionConversionFieldTrace]
      cases result : regionConvertNative target native <;> exact ⟨[], by simp, .nil initial, rfl, rfl⟩
  | inr custom =>
      exact regionConversionTraceObserve (ops.customConvert target custom)
        (RegionConversionEvent.convert (T := T) target custom)

private inductive RegionConversionScan {E C O T : Type} (target : RegionConversionKind) :
    List (RegionConversionField C) → List (RegionConversionEvent E C O T) →
    Except (Sum JuliaLean.base.range.Exc E) (List (RegionConvertedValue C O)) → Prop where
  | nil : RegionConversionScan target [] [] (.ok [])
  | failed {head tail events error} (trace : RegionConversionFieldTrace target head events (.error error)) :
      RegionConversionScan target (head :: tail) events (.error error)
  | cons {head tail before after value reply}
      (first : RegionConversionFieldTrace target head before (.ok value))
      (rest : RegionConversionScan target tail after reply) :
      RegionConversionScan target (head :: tail) (before ++ after) (reply.map (value :: ·))

private theorem regionConversionTraceMapResult {E S Event A B : Type}
    {action : RegionConversionM E (S × List (S × S × Event)) A}
    {valid : List Event → Except (Sum JuliaLean.base.range.Exc E) A → Prop}
    (f : A → B) (trace : RegionConversionTrace action valid) :
    RegionConversionTrace (action >>= fun value => pure (f value))
      (fun events reply => ∃ original, reply = original.map f ∧ valid events original) := by
  intro initial prior
  have checked := trace initial prior
  rw [regionConversionBindRun]
  cases ran : action.run (initial, prior) with
  | none => trivial
  | some pair =>
      obtain ⟨original, final, records⟩ := pair
      rw [ran] at checked
      obtain ⟨fresh, same, chain, checked⟩ := checked
      cases original <;> exact ⟨fresh, same, chain, _, rfl, checked⟩

private theorem regionConversionTraceScan {E S C O T : Type}
    (ops : RegionConversionOps (RegionConversionM E S) C O T)
    (target : RegionConversionKind) (fields : List (RegionConversionField C)) :
    RegionConversionTrace (fields.mapM (regionConvertField (observeRegionConversionOps ops) target))
      (RegionConversionScan target fields) := by
  induction fields with
  | nil => intro initial prior; exact ⟨[], by simp, .nil initial, .nil⟩
  | cons head rest ih =>
      rw [List.mapM_cons]
      apply regionConversionTraceBind (regionConversionTraceField ops target head)
      · intro value
        exact regionConversionTraceMapResult (value :: ·) ih
      · exact fun _ _ proof => .failed proof
      · intro before after value reply front traced
        obtain ⟨original, rfl, tail⟩ := traced
        exact .cons front tail

private abbrev RegionConversionReply (E C O T : Type) :=
  Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedTuple C O T)

private inductive RegionConversionMapTrace {E C O T : Type} (target : RegionConversionKind) :
    List (RegionConversionField C) → List (RegionConversionEvent E C O T) →
    RegionConversionReply E C O T → Prop where
  | scan {fields events reply} (trace : RegionConversionScan target fields events reply) :
      RegionConversionMapTrace target fields events (reply.map Sum.inl)
  | selected {fields} (nonempty : fields ≠ []) (custom : regionConversionHasCustom fields = true)
      (reply : RegionConversionReply E C O T) :
      RegionConversionMapTrace target fields [.map target fields reply] reply
  | failed {head tail events error}
      (trace : RegionConversionFieldTrace target head events (.error error)) :
      RegionConversionMapTrace target (head :: tail) events (.error error)
  | prepend {head tail before after value}
      {reply : Except (Sum JuliaLean.base.range.Exc E) (List (RegionConvertedValue C O))}
      (short : (head :: tail).length < 32)
      (tailRank : 3 ≤ tail.length)
      (front : RegionConversionFieldTrace target head before (.ok value))
      (rest : RegionConversionMapTrace target tail after (reply.map Sum.inl)) :
      RegionConversionMapTrace target (head :: tail) (before ++ after)
        ((reply.map (value :: ·)).map Sum.inl)
  | splat {head tail before value other} (short : (head :: tail).length < 32)
      (tailRank : 3 ≤ tail.length) (custom : regionConversionHasCustom tail = true)
      (front : RegionConversionFieldTrace target head before (.ok value))
      (reply : Except (Sum JuliaLean.base.range.Exc E) (List (RegionConvertedValue C O))) :
      RegionConversionMapTrace target (head :: tail)
        (before ++ [.map target tail (.ok (.inr other)), .splat value other reply])
        (reply.map Sum.inl)

private theorem regionConversionOpaqueRoot {E C O T : Type} {target : RegionConversionKind}
    {fields : List (RegionConversionField C)} {events : List (RegionConversionEvent E C O T)}
    {other : T} (trace : RegionConversionMapTrace target fields events (.ok (.inr other))) :
    regionConversionHasCustom fields = true ∧ events = [.map target fields (.ok (.inr other))] := by
  generalize equal : (Except.ok (Sum.inr other) : RegionConversionReply E C O T) = reply at trace
  cases trace with
  | scan trace => rename_i actual; cases actual <;> cases equal
  | selected _ custom result => cases equal; exact ⟨custom, rfl⟩
  | failed trace => cases equal
  | prepend short rank head tail => rename_i actual; cases actual <;> cases equal
  | splat short rank custom front actual => cases actual <;> cases equal

private theorem regionConversionTraceWeaken {E S Event A : Type}
    {action : RegionConversionM E (S × List (S × S × Event)) A}
    {first next : List Event → Except (Sum JuliaLean.base.range.Exc E) A → Prop}
    (trace : RegionConversionTrace action first) (imp : ∀ events reply, first events reply → next events reply) :
    RegionConversionTrace action next := by
  intro initial prior
  have checked := trace initial prior
  cases ran : action.run (initial, prior) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [ran] at checked
      obtain ⟨fresh, same, chain, valid⟩ := checked
      exact ⟨fresh, same, chain, imp _ _ valid⟩

private theorem regionConversionTraceMapStep {E S C O T : Type}
    (ops : RegionConversionOps (RegionConversionM E S) C O T)
    (target : RegionConversionKind) (head : RegionConversionField C) (tail : List (RegionConversionField C))
    (short : (head :: tail).length < 32) (rank : 3 ≤ tail.length)
    {action : RegionConversionM E (S × List (RegionConversionRecord E S C O T)) (RegionConvertedTuple C O T)}
    (rest : RegionConversionTrace action (RegionConversionMapTrace target tail)) :
    RegionConversionTrace (do
      let value ← regionConvertField (observeRegionConversionOps ops) target head
      match ← action with
      | .inl values => pure (.inl (value :: values))
      | .inr other => return .inl (← (observeRegionConversionOps ops).applyIterateOther value other))
      (RegionConversionMapTrace target (head :: tail)) := by
  apply regionConversionTraceBind (regionConversionTraceField ops target head)
    (next := fun value events reply => ∀ before, RegionConversionFieldTrace target head before (.ok value) →
      RegionConversionMapTrace target (head :: tail) (before ++ events) reply)
  · intro value
    apply regionConversionTraceBind rest
      (next := fun returned events reply => match returned with
        | .inl values => events = [] ∧ reply = .ok (.inl (value :: values))
        | .inr other => ∃ splatReply : Except (Sum JuliaLean.base.range.Exc E) (List (RegionConvertedValue C O)),
            reply = splatReply.map Sum.inl ∧ events = [.splat value other splatReply])
    · intro returned
      cases returned with
      | inl values => intro initial prior; exact ⟨[], by simp, .nil initial, rfl, rfl⟩
      | inr other =>
          exact regionConversionTraceMapResult Sum.inl
            (regionConversionTraceObserve (ops.applyIterateOther value other)
              (RegionConversionEvent.splat value other))
    · intro events error trace before front
      exact RegionConversionMapTrace.prepend (reply := .error error) short rank front trace
    · intro middle after returned reply traced finishing before front
      cases returned with
      | inl values =>
          obtain ⟨rfl, rfl⟩ := finishing
          simpa only [List.append_nil, Except.map] using
            (RegionConversionMapTrace.prepend (reply := .ok values) short rank front traced)
      | inr other =>
          obtain ⟨splatReply, rfl, rfl⟩ := finishing
          obtain ⟨custom, rfl⟩ := regionConversionOpaqueRoot traced
          simpa only [List.append_assoc, List.singleton_append] using
            (RegionConversionMapTrace.splat (other := other) short rank custom front splatReply)
  · exact fun _ _ proof => .failed proof
  · exact fun before _ _ _ first finishes => finishes before first

private theorem regionConversionTraceGenerated {E S C O T : Type}
    (ops : RegionConversionOps (RegionConversionM E S) C O T)
    (target : RegionConversionKind) (fields : List (RegionConversionField C)) :
    RegionConversionTrace (regionConvertGenerated (observeRegionConversionOps ops) target fields)
      (RegionConversionMapTrace target fields) := by
  have scan (fields : List (RegionConversionField C)) :=
    regionConversionTraceWeaken
      (regionConversionTraceMapResult (Sum.inl (β := T)) (regionConversionTraceScan ops target fields))
      (next := RegionConversionMapTrace target fields)
      (fun _ _ ⟨_, same, trace⟩ => same ▸ .scan trace)
  unfold regionConvertGenerated
  induction fields with
  | nil =>
      rw [tupleMapDispatch.eq_def]
      exact fun initial prior => ⟨[], by simp, .nil initial, .scan .nil⟩
  | cons head rest ih =>
      rw [tupleMapDispatch.eq_def]
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
      by_cases custom : regionConversionHasCustom (head :: rest) = true
      · simp only [if_pos custom, observeRegionConversionOps]
        cases selected : ops.selectedMap target (regionConvertField ops target) (head :: rest) with
        | some action =>
            simp only [selected, Option.map_some]
            apply regionConversionTraceWeaken
              (regionConversionTraceObserve action (RegionConversionEvent.map target (head :: rest)))
            intro events reply shape
            subst events
            exact .selected (by simp) custom _
        | none =>
            simp only [selected, Option.map_none]
            by_cases large : 32 ≤ (head :: rest).length
            · simp only [if_pos large]; exact scan _
            · simp only [if_neg large]
              cases rest with
              | nil =>
                  simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc, observeRegionConversionOps] using scan [head]
              | cons b rest =>
                  cases rest with
                  | nil =>
                      simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc, observeRegionConversionOps] using scan [head, b]
                  | cons c rest =>
                      cases rest with
                      | nil =>
                          simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc, observeRegionConversionOps] using scan [head, b, c]
                      | cons d rest =>
                          dsimp only
                          have mapped := regionConversionTraceMapStep ops target head _ (Nat.lt_of_not_ge large) (by simp) ih
                          refine Eq.mp (congrArg (fun action => RegionConversionTrace action _) ?_) mapped
                          apply bind_congr
                          intro value
                          apply bind_congr
                          intro returned
                          cases returned <;> rfl
      · simp only [if_neg custom]
        by_cases large : 32 ≤ (head :: rest).length
        · simp only [if_pos large]; exact scan _
        · simp only [if_neg large]
          cases rest with
          | nil => simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head]
          | cons b rest =>
              cases rest with
              | nil => simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head, b]
              | cons c rest =>
                  cases rest with
                  | nil => simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head, b, c]
                  | cons d rest =>
                      dsimp only
                      have mapped := regionConversionTraceMapStep ops target head _ (Nat.lt_of_not_ge large) (by simp) ih
                      refine Eq.mp (congrArg (fun action => RegionConversionTrace action _) ?_) mapped
                      apply bind_congr
                      intro value
                      apply bind_congr
                      intro returned
                      cases returned <;> rfl

private theorem regionConversionFieldCalls {E C O T : Type}
    {target : RegionConversionKind} {field : RegionConversionField C} {events : List (RegionConversionEvent E C O T)}
    {reply : Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedValue C O)}
    (trace : RegionConversionFieldTrace target field events reply) :
    regionConversionCalls events = (regionConversionCustomFields [field]).map (fun c => (target, c, reply)) ∧
    (∀ event ∈ events, ∃ c, event = .convert target c reply) := by
  cases field with
  | inl _ =>
      obtain ⟨rfl, _⟩ := trace
      simp [regionConversionCalls, regionConversionCustomFields]
  | inr _ =>
      change events = [_] at trace
      subst events
      simp [regionConversionCalls, regionConversionCustomFields]

private theorem regionConversionPrependCalls {E C O T : Type} {target : RegionConversionKind}
    (head : RegionConversionField C) (tail : List (RegionConversionField C))
    (before after : List (RegionConversionEvent E C O T))
    (value : Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedValue C O))
    (trace : RegionConversionFieldTrace target head before value) (remaining : List C)
    (last : regionConversionCustomFields tail =
      (regionConversionCalls after).map (fun call => call.2.1) ++ remaining) :
    regionConversionCustomFields (head :: tail) =
      (regionConversionCalls (before ++ after)).map (fun call => call.2.1) ++ remaining := by
  change regionConversionCustomFields ([head] ++ tail) = _
  rw [show regionConversionCustomFields ([head] ++ tail) =
    regionConversionCustomFields [head] ++ regionConversionCustomFields tail from List.filterMap_append]
  rw [show regionConversionCalls (before ++ after) =
    regionConversionCalls before ++ regionConversionCalls after from List.filterMap_append]
  rw [(regionConversionFieldCalls trace).1, List.map_append, List.map_map, last, List.append_assoc]
  simp [Function.comp_def]

private theorem regionConversionScanCalls {E C O T : Type}
    {target : RegionConversionKind} {fields : List (RegionConversionField C)}
    {events : List (RegionConversionEvent E C O T)}
    {reply : Except (Sum JuliaLean.base.range.Exc E) (List (RegionConvertedValue C O))}
    (trace : RegionConversionScan target fields events reply) :
    (∃ remaining, regionConversionCustomFields fields =
      (regionConversionCalls events).map (fun call => call.2.1) ++ remaining) ∧
    (∀ event ∈ events, ∃ c result, event = .convert target c result) := by
  induction trace with
  | nil => exact ⟨⟨[], rfl⟩, by simp⟩
  | @failed head tail events error front =>
      refine ⟨⟨regionConversionCustomFields tail, ?_⟩, ?_⟩
      · simpa only [List.append_nil] using regionConversionPrependCalls head tail events [] (.error error) front
          (regionConversionCustomFields tail) rfl
      · intro event member
        obtain ⟨c, same⟩ := (regionConversionFieldCalls front).2 event member
        exact ⟨c, .error error, same⟩
  | @cons head tail before after value reply front rest ih =>
      obtain ⟨⟨remaining, last⟩, callbacks⟩ := ih
      refine ⟨⟨remaining, regionConversionPrependCalls head tail before after (.ok value) front remaining last⟩, ?_⟩
      intro event member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨c, same⟩ := (regionConversionFieldCalls front).2 event member
        exact ⟨c, .ok value, same⟩
      · exact callbacks event member

private theorem regionConversionNativeField {C O : Type}
    (allNative : RegionConversionNativeCorrect) (target : RegionConversionKind)
    (range result : RegionConversionNative) (converted : regionConvertNative target range = .ok result) :
    RegionNativeConverted (C := C) (O := O) target range (.inl (.inl result)) := by
  have one := allNative (.generated target) [range] (by change (1 : Int) ≤ IntTy.max .i64; decide)
  have ran : runRegionConversion (.generated target) nativeRegionConversionOps
      (([range] : List RegionConversionNative).map Sum.inl) =
      .ok (.inl [.inl (.inl result)]) := by
    simp only [runRegionConversion, regionConvertGenerated, List.map_cons, List.map_nil]
    rw [tupleMapDispatch.eq_def]
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, nativeRegionConversionOps, ite_self,
      List.length_cons, List.length_nil, regionConvertField, regionConversionLift, converted]
    rfl
  rw [ran] at one
  have field := one.2 (range, (.inl (.inl result) : RegionConvertedValue Empty Empty)) (by simp)
  cases target <;> cases range <;> simpa [RegionNativeConverted, regionConversionEntryKind] using field

private theorem regionConversionPrefixCons {E C O T : Type}
    (allNative : RegionConversionNativeCorrect) {target : RegionConversionKind}
    {head : RegionConversionField C} {tail : List (RegionConversionField C)}
    {front after : List (RegionConversionEvent E C O T)} {value : RegionConvertedValue C O}
    {values : List (RegionConvertedValue C O)}
    (converted : RegionConversionFieldTrace target head front (.ok value))
    (remaining : RegionConversionPrefix target tail after values) :
    RegionConversionPrefix target (head :: tail) (front ++ after) (value :: values) := by
  have length := remaining.1
  refine ⟨by simp only [List.length_cons]; omega, ?_⟩
  intro i field output input returned
  cases head with
  | inl native =>
      obtain ⟨rfl, concrete⟩ := converted
      rw [List.nil_append]
      cases i with
      | zero =>
          cases input
          cases returned
          cases ran : regionConvertNative target native with
          | error error => rw [ran] at concrete; cases concrete
          | ok result =>
              rw [ran] at concrete
              cases concrete
              exact regionConversionNativeField allNative target native result ran
      | succ i =>
          have checked := remaining.2 i field output input returned
          cases field <;> exact checked
  | inr custom =>
      change front = [.convert target custom (.ok value)] at converted
      subst front
      cases i with
      | zero => cases input; cases returned; rfl
      | succ i =>
          have checked := remaining.2 i field output input returned
          cases field <;> exact checked

private theorem regionConversionScanReturn {E C O T : Type}
    (allNative : RegionConversionNativeCorrect) {target : RegionConversionKind}
    {fields : List (RegionConversionField C)} {events : List (RegionConversionEvent E C O T)}
    {reply : Except (Sum JuliaLean.base.range.Exc E) (List (RegionConvertedValue C O))}
    (trace : RegionConversionScan target fields events reply) :
    ∀ values, reply = .ok values →
      values.length = fields.length ∧ RegionConversionPrefix target fields events values := by
  induction trace with
  | nil => intro values equal; cases equal; exact ⟨rfl, Nat.le_refl _, by simp⟩
  | failed _ => intro values equal; cases equal
  | @cons head tail front after value reply converted rest ih =>
      intro values equal
      cases reply with
      | error _ => cases equal
      | ok remaining =>
          cases equal
          obtain ⟨size, pointwise⟩ := ih remaining rfl
          exact ⟨by simp only [List.length_cons, size], regionConversionPrefixCons allNative converted pointwise⟩

private def RegionConversionErrors {E C O T A : Type}
    (events : List (RegionConversionEvent E C O T)) (reply : Except (Sum JuliaLean.base.range.Exc E) A) : Prop :=
  ∀ i event error, events[i]? = some event → regionConversionEventError event = some error →
    i + 1 = events.length ∧ reply = .error error

private theorem regionConversionErrorPrefix {E C O T A : Type}
    {target : RegionConversionKind} {head : RegionConversionField C} {value : RegionConvertedValue C O}
    {before after : List (RegionConversionEvent E C O T)} {reply : Except (Sum JuliaLean.base.range.Exc E) A}
    (front : RegionConversionFieldTrace target head before (.ok value))
    (tail : RegionConversionErrors after reply) : RegionConversionErrors (before ++ after) reply := by
  intro i event error found detected
  by_cases early : i < before.length
  · rw [List.getElem?_append_left early] at found
    obtain ⟨custom, rfl⟩ := (regionConversionFieldCalls front).2 event (List.mem_of_getElem? found)
    cases detected
  · rw [List.getElem?_append_right (Nat.le_of_not_gt early)] at found
    obtain ⟨last, same⟩ := tail _ event error found detected
    exact ⟨by simp only [List.length_append]; omega, same⟩

private theorem regionConversionErrorFailed {E C O T A : Type}
    {target : RegionConversionKind} {head : RegionConversionField C}
    {events : List (RegionConversionEvent E C O T)} {error : Sum JuliaLean.base.range.Exc E}
    (trace : RegionConversionFieldTrace target head events (.error error)) :
    RegionConversionErrors (A := A) events (.error error) := by
  cases head with
  | inl _ =>
      obtain ⟨rfl, _⟩ := trace
      intro i event error found
      simp at found
  | inr custom =>
      change events = [_] at trace
      subst events
      intro i event actual found detected
      cases i with
      | zero => cases found; exact ⟨rfl, congrArg Except.error (Option.some.inj detected)⟩
      | succ i => simp at found

private theorem regionConversionErrorsMapResult {E C O T A B : Type}
    {events : List (RegionConversionEvent E C O T)} {reply : Except (Sum JuliaLean.base.range.Exc E) A}
    (trace : RegionConversionErrors events reply) (f : A → B) :
    RegionConversionErrors events (reply.map f) := by
  intro i event error found detected
  obtain ⟨last, same⟩ := trace i event error found detected
  exact ⟨last, by rw [same]; rfl⟩

private theorem regionConversionScanErrors {E C O T : Type}
    {target : RegionConversionKind} {fields : List (RegionConversionField C)}
    {events : List (RegionConversionEvent E C O T)}
    {reply : Except (Sum JuliaLean.base.range.Exc E) (List (RegionConvertedValue C O))}
    (trace : RegionConversionScan target fields events reply) : RegionConversionErrors events reply := by
  induction trace with
  | nil => intro i event error found; simp at found
  | failed trace => exact regionConversionErrorFailed trace
  | cons front _ ih => exact regionConversionErrorPrefix front (regionConversionErrorsMapResult ih _)

private theorem regionConversionMapErrors {E C O T : Type}
    {target : RegionConversionKind} {fields : List (RegionConversionField C)}
    {events : List (RegionConversionEvent E C O T)} {reply : RegionConversionReply E C O T}
    (trace : RegionConversionMapTrace target fields events reply) : RegionConversionErrors events reply := by
  induction trace with
  | scan trace => exact regionConversionErrorsMapResult (regionConversionScanErrors trace) _
  | selected _ _ reply =>
      intro i event error found detected
      cases i with
      | zero => cases found; cases reply <;> simp_all [regionConversionEventError]
      | succ i => simp at found
  | failed trace => exact regionConversionErrorFailed trace
  | @prepend head tail before after value reply _ _ front _ ih =>
      apply regionConversionErrorPrefix front
      intro i event error found detected
      obtain ⟨last, errorEq⟩ := ih i event error found detected
      refine ⟨last, ?_⟩
      cases reply <;> cases errorEq <;> rfl
  | splat _ _ _ front reply =>
      apply regionConversionErrorPrefix front
      intro i event error found detected
      cases i with
      | zero => cases found; cases detected
      | succ i =>
          cases i with
          | zero => cases found; cases reply <;> simp_all [regionConversionEventError, Except.map]
          | succ i => simp at found

private theorem regionConversionFieldDispatches {E C O T : Type}
    {target : RegionConversionKind} {head : RegionConversionField C}
    {before : List (RegionConversionEvent E C O T)}
    {reply : Except (Sum JuliaLean.base.range.Exc E) (RegionConvertedValue C O)}
    (trace : RegionConversionFieldTrace target head before reply)
    (after : List (RegionConversionEvent E C O T)) :
    regionConversionMaps (before ++ after) = regionConversionMaps after ∧
    regionConversionForwards (before ++ after) = regionConversionForwards after := by
  cases head with
  | inl _ => obtain ⟨rfl, _⟩ := trace; exact ⟨rfl, rfl⟩
  | inr _ => change before = [_] at trace; subst before; exact ⟨rfl, rfl⟩

private theorem regionConversionScanDispatches {E C O T : Type}
    {target : RegionConversionKind} {fields : List (RegionConversionField C)}
    {events : List (RegionConversionEvent E C O T)}
    {reply : Except (Sum JuliaLean.base.range.Exc E) (List (RegionConvertedValue C O))}
    (trace : RegionConversionScan target fields events reply) :
    regionConversionMaps events = [] ∧ regionConversionForwards events = [] := by
  obtain ⟨_, callbacks⟩ := regionConversionScanCalls trace
  constructor <;> apply List.filterMap_eq_nil_iff.mpr <;> intro event member <;>
    obtain ⟨_, _, rfl⟩ := callbacks event member <;> rfl

private theorem regionConversionMapDispatches {E C O T : Type}
    {target : RegionConversionKind} {fields : List (RegionConversionField C)}
    {events : List (RegionConversionEvent E C O T)} {reply : RegionConversionReply E C O T}
    (trace : RegionConversionMapTrace target fields events reply) :
    (regionConversionMaps events).length ≤ 1 ∧ regionConversionForwards events = [] := by
  induction trace with
  | scan trace =>
      obtain ⟨maps, forwards⟩ := regionConversionScanDispatches trace
      exact ⟨by simp [maps], forwards⟩
  | selected _ _ _ => exact ⟨Nat.le_refl _, rfl⟩
  | failed trace =>
      simpa only [List.append_nil] using
        (show (regionConversionMaps (_ ++ [])).length ≤ 1 ∧ regionConversionForwards (_ ++ []) = [] from
          by obtain ⟨maps, forwards⟩ := regionConversionFieldDispatches trace []
             simp only [maps, forwards]; exact ⟨Nat.zero_le _, rfl⟩)
  | @prepend head tail before after value reply short rank front trace ih =>
      obtain ⟨maps, forwards⟩ := regionConversionFieldDispatches front after
      rw [maps, forwards]
      exact ih
  | splat _ _ _ front _ =>
      obtain ⟨maps, forwards⟩ := regionConversionFieldDispatches front _
      rw [maps, forwards]
      exact ⟨Nat.le_refl _, rfl⟩

private theorem regionConversionMapSuffix {E C O T : Type}
    {target : RegionConversionKind} {fields : List (RegionConversionField C)}
    {events : List (RegionConversionEvent E C O T)} {reply : RegionConversionReply E C O T}
    (trace : RegionConversionMapTrace target fields events reply) :
    ∀ t suffix result, (t, suffix, result) ∈ regionConversionMaps events →
      t = target ∧ suffix ≠ [] ∧ regionConversionHasCustom suffix = true ∧
      (∃ before, fields = before ++ suffix) ∧
      (suffix = fields ∨ fields.length < 32 ∧ 3 ≤ suffix.length) := by
  induction trace with
  | scan trace =>
      rw [(regionConversionScanDispatches trace).1]
      simp
  | selected nonempty custom reply =>
      intro t suffix result member
      have equal := List.mem_singleton.mp member
      cases equal
      exact ⟨rfl, nonempty, custom, ⟨[], rfl⟩, Or.inl rfl⟩
  | @failed head tail events error trace =>
      have maps := (regionConversionFieldDispatches trace []).1
      rw [List.append_nil] at maps
      rw [maps]
      simp [regionConversionMaps]
  | @prepend head tail before after value reply short rank front trace ih =>
      rw [(regionConversionFieldDispatches front after).1]
      intro t suffix result member
      obtain ⟨kind, nonempty, custom, ⟨prior, shape⟩, origin⟩ := ih t suffix result member
      exact ⟨kind, nonempty, custom, ⟨head :: prior, congrArg (head :: ·) shape⟩,
        Or.inr ⟨short, origin.elim (fun equal => equal.symm ▸ rank) And.right⟩⟩
  | @splat head tail before value other short rank custom front reply =>
      rw [(regionConversionFieldDispatches front _).1]
      intro t suffix result member
      have equal := List.mem_singleton.mp member
      cases equal
      exact ⟨rfl, by intro empty; simp [empty] at rank, custom, ⟨[head], rfl⟩, Or.inr ⟨short, rank⟩⟩

private theorem regionConversionMapReturn {E C O T : Type}
    (allNative : RegionConversionNativeCorrect) {target : RegionConversionKind}
    {fields : List (RegionConversionField C)} {events : List (RegionConversionEvent E C O T)}
    {reply : RegionConversionReply E C O T} (trace : RegionConversionMapTrace target fields events reply) :
    ∀ output, reply = .ok output → RegionConversionReturn (.generated target) fields events output := by
  induction trace with
  | scan trace =>
      intro output equal
      rename_i reply
      cases reply with
      | error _ => cases equal
      | ok values =>
          cases equal
          obtain ⟨maps, forwards⟩ := regionConversionScanDispatches trace
          obtain ⟨len, pointwise⟩ := regionConversionScanReturn allNative trace values rfl
          simpa only [RegionConversionReturn, maps, forwards, regionConversionEntryKind] using
            (show ∃ out, Sum.inl values = (Sum.inl out : RegionConvertedTuple C O T) ∧
              out.length = _ ∧ RegionConversionPrefix target _ _ out from ⟨values, rfl, len, pointwise⟩)
  | selected nonempty custom reply =>
      intro output equal
      subst reply
      cases output with
      | inl values =>
          refine ⟨[], rfl, by simp, Nat.zero_le _, ?_⟩
          intro i input value found impossible
          simp at impossible
      | inr other =>
          refine ⟨fun _ => rfl, ?_⟩
          intro impossible
          exact False.elim (impossible rfl)
  | failed _ => intro output equal; cases equal
  | @prepend head tail before after value reply short rank front trace ih =>
      intro output equal
      cases reply with
      | error _ => cases equal
      | ok rest =>
          cases equal
          have back := ih (.inl rest) rfl
          obtain ⟨maps, forwards⟩ := regionConversionFieldDispatches front after
          have noForward := (regionConversionMapDispatches trace).2
          simp only [RegionConversionReturn, maps, forwards, noForward, regionConversionEntryKind] at back ⊢
          cases observed : regionConversionMaps after with
          | nil =>
              rw [observed] at back
              obtain ⟨values, same, len, pointwise⟩ := back
              cases same
              exact ⟨value :: rest, rfl, by simp only [List.length_cons, len],
                regionConversionPrefixCons allNative front pointwise⟩
          | cons selected restMaps =>
              have single : restMaps = [] := by
                have limit := (regionConversionMapDispatches trace).1
                rw [observed, List.length_cons] at limit
                exact List.length_eq_zero_iff.mp (by omega)
              subst restMaps
              obtain ⟨kind, suffix, returned⟩ := selected
              have origin := (regionConversionMapSuffix trace) kind suffix returned (by rw [observed]; simp)
              obtain ⟨_, _, _, ⟨prior, suffixEq⟩, _⟩ := origin
              have shorter : suffix.length < (head :: tail).length := by
                have len := congrArg List.length suffixEq
                simp only [List.length_append, List.length_cons] at len ⊢
                omega
              cases returned with
              | error _ => rw [observed] at back; exact False.elim back
              | ok returned =>
                  cases returned with
                  | inl values =>
                      rw [observed] at back
                      obtain ⟨part, shape, len, pointwise⟩ := back
                      cases shape
                      exact ⟨value :: part, rfl, by simp only [List.length_cons]; omega,
                        regionConversionPrefixCons allNative front pointwise⟩
                  | inr other =>
                      rw [observed] at back
                      have proper : suffix ≠ tail := by
                        intro impossible
                        cases back.1 impossible
                      refine ⟨fun equal => ?_, fun _ => ?_⟩
                      · have := congrArg List.length equal
                        omega
                      · obtain ⟨part, headValue, splatted, call, shape, len, pointwise⟩ := back.2 proper
                        cases shape
                        exact ⟨value :: part, headValue, splatted, List.mem_append_right before call,
                          rfl, by simp only [List.length_cons]; omega, regionConversionPrefixCons allNative front pointwise⟩
  | @splat head tail before value other short rank custom front reply =>
      intro output equal
      cases reply with
      | error _ => cases equal
      | ok splatted =>
          cases equal
          obtain ⟨maps, forwards⟩ := regionConversionFieldDispatches front
            [.map target tail (.ok (.inr other)), .splat value other (.ok splatted)]
          rw [RegionConversionReturn, maps, forwards]
          dsimp only [regionConversionEntryKind, regionConversionForwards, regionConversionMaps, List.filterMap]
          refine ⟨fun equal => ?_, fun _ => ?_⟩
          · have len := congrArg List.length equal
            simp at len
          · refine ⟨[], value, splatted, List.mem_append_right before (by simp), rfl,
              by simp only [List.length_nil, List.length_cons]; omega, ?_⟩
            exact regionConversionPrefixCons allNative front ⟨Nat.zero_le _, by simp⟩

private def RegionConversionBefore {E C O T : Type}
    (events : List (RegionConversionEvent E C O T)) (i : Nat) : Prop :=
  ∀ j event, j < i → events[j]? = some event → ∃ t c r, event = .convert t c r

private def RegionConversionPositions {E C O T : Type}
    (target : RegionConversionKind) (fields : List (RegionConversionField C))
    (events : List (RegionConversionEvent E C O T)) : Prop :=
  ∀ (i : Nat) (event : RegionConversionEvent E C O T), events[i]? = some event → match event with
  | .convert kind _ _ => kind = target ∧ RegionConversionBefore events i
  | .map _ _ _ => RegionConversionBefore events i
  | .splat _ other _ =>
      i + 1 = events.length ∧
      ∃ previous actual, previous + 1 = i ∧
        events[previous]? = some (.map target actual (.ok (.inr other))) ∧ actual ≠ fields
  | .forward _ _ _ => False

private theorem regionConversionPositionsOfScalar {E C O T : Type}
    {target : RegionConversionKind} {fields : List (RegionConversionField C)}
    {events : List (RegionConversionEvent E C O T)}
    (calls : ∀ event ∈ events, ∃ c reply, event = .convert target c reply) :
    RegionConversionPositions target fields events := by
  intro i event found
  obtain ⟨c, reply, rfl⟩ := calls event (List.mem_of_getElem? found)
  refine ⟨rfl, ?_⟩
  intro j earlier _ lookup
  obtain ⟨c, reply, same⟩ := calls earlier (List.mem_of_getElem? lookup)
  exact ⟨target, c, reply, same⟩

private theorem regionConversionPositionsCons {E C O T : Type}
    {target : RegionConversionKind} {head : RegionConversionField C}
    {fields localFields : List (RegionConversionField C)}
    {front rest : List (RegionConversionEvent E C O T)}
    {value : RegionConvertedValue C O}
    (converted : RegionConversionFieldTrace target head front (.ok value))
    (tail : RegionConversionPositions target localFields rest)
    (origins : ∀ actual other, (target, actual, .ok (.inr other)) ∈ regionConversionMaps rest →
      actual.length ≤ fields.length) :
    RegionConversionPositions target (head :: fields) (front ++ rest) := by
  intro i event found
  have calls := (regionConversionFieldCalls converted).2
  have liftOrder (atIndex : Nat) (suffix : RegionConversionBefore rest (atIndex - front.length)) :
      RegionConversionBefore (front ++ rest) atIndex := by
    intro j earlier precedes reached
    by_cases leading : j < front.length
    · rw [List.getElem?_append_left leading] at reached
      obtain ⟨custom, same⟩ := calls earlier (List.mem_of_getElem? reached)
      exact ⟨target, custom, .ok value, same⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt leading)] at reached
      exact suffix _ earlier (by omega) reached
  by_cases leading : i < front.length
  · rw [List.getElem?_append_left leading] at found
    obtain ⟨custom, rfl⟩ := calls event (List.mem_of_getElem? found)
    exact ⟨rfl, liftOrder i (by intro; omega)⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_gt leading)] at found
    have valid := tail _ event found
    cases event with
    | convert kind custom reply => exact ⟨valid.1, liftOrder i valid.2⟩
    | map kind slice reply => exact liftOrder i valid
    | forward _ _ _ => exact valid
    | splat value other reply =>
        obtain ⟨terminal, previous, actual, prev, reached, _⟩ := valid
        have len := origins actual other (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? reached, rfl⟩)
        refine ⟨by simp only [List.length_append]; omega, front.length + previous, actual, by omega, ?_, ?_⟩
        · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          exact reached
        · intro same
          simp only [same, List.length_cons] at len
          omega

private theorem regionConversionMapPositions {E C O T : Type}
    {target : RegionConversionKind} {fields : List (RegionConversionField C)}
    {events : List (RegionConversionEvent E C O T)} {reply : RegionConversionReply E C O T}
    (trace : RegionConversionMapTrace target fields events reply) :
    RegionConversionPositions target fields events := by
  induction trace with
  | scan trace => exact regionConversionPositionsOfScalar (regionConversionScanCalls trace).2
  | selected _ _ _ =>
      intro i event found
      cases i with
      | zero => cases found; intro j earlier impossible; omega
      | succ i => simp at found
  | failed trace =>
      apply regionConversionPositionsOfScalar
      intro event member
      obtain ⟨custom, same⟩ := (regionConversionFieldCalls trace).2 event member
      exact ⟨custom, _, same⟩
  | prepend _ _ front tail ih =>
      apply regionConversionPositionsCons front ih
      intro actual other found
      obtain ⟨_, _, _, ⟨prior, eq⟩, _⟩ := regionConversionMapSuffix tail _ _ _ found
      have len := congrArg List.length eq
      simp only [List.length_append] at len
      omega
  | @splat head tail before value other _ _ _ front reply =>
      apply regionConversionPositionsCons (localFields := head :: tail) front
      · intro i event found
        cases i with
        | zero => cases found; intro j earlier impossible; omega
        | succ i =>
            cases i with
            | zero =>
                cases found
                exact ⟨rfl, 0, tail, rfl, rfl, fun equal => by
                  have len := congrArg List.length equal
                  simp at len⟩
            | succ i => simp at found
      · intro actual other found
        have same := List.mem_singleton.mp found
        cases same
        exact Nat.le_refl _

private theorem regionConversionMapCalls {E C O T : Type}
    {target : RegionConversionKind} {fields : List (RegionConversionField C)}
    {events : List (RegionConversionEvent E C O T)} {reply : RegionConversionReply E C O T}
    (trace : RegionConversionMapTrace target fields events reply) :
    ∃ remaining, regionConversionCustomFields fields =
      (regionConversionCalls events).map (fun call => call.2.1) ++ remaining := by
  induction trace with
  | scan trace => exact (regionConversionScanCalls trace).1
  | selected _ _ _ => exact ⟨_, rfl⟩
  | failed trace => exact (regionConversionScanCalls (.failed trace)).1
  | prepend _ _ front _ ih =>
      obtain ⟨remaining, remainingEq⟩ := ih
      exact ⟨remaining, regionConversionPrependCalls _ _ _ _ _ front remaining remainingEq⟩
  | splat _ _ _ front _ =>
      exact ⟨_, regionConversionPrependCalls _ _ _ _ _ front _ rfl⟩

private theorem regionConversionMapOrder {E C O T : Type}
    {target : RegionConversionKind} {fields : List (RegionConversionField C)}
    {events : List (RegionConversionEvent E C O T)} {reply : RegionConversionReply E C O T}
    (trace : RegionConversionMapTrace target fields events reply) :
    RegionConversionCallOrder (.generated target) fields events := by
  obtain ⟨maps, forwards⟩ := regionConversionMapDispatches trace
  refine ⟨regionConversionMapCalls trace, maps, by simp [forwards], ?_⟩
  intro i event found
  have reached := regionConversionMapPositions trace i event found
  cases event with
  | convert _ _ _ => exact reached
  | map kind actual result =>
      obtain ⟨kindEq, nonempty, custom, shape, suffix⟩ := regionConversionMapSuffix trace kind actual result
        (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? found, rfl⟩)
      exact ⟨kindEq, nonempty, custom, shape, suffix, reached⟩
  | splat _ _ _ =>
      obtain ⟨terminal, previous, actual, before, selection, proper⟩ := reached
      exact ⟨terminal, target, actual, by simpa only [← before, Nat.add_sub_cancel] using selection, proper⟩
  | forward _ _ _ => exact False.elim reached

theorem regionConversionObservationsOfNative (native : RegionConversionNativeCorrect) :
    RegionConversionObservations :=
  RegionConversionObservations_ofGenerated (by
    intro E S C O T target ops fields initial _
    refine ⟨regionConversionObservationErases ops (.generated target) fields initial, ?_⟩
    have checked := regionConversionTraceGenerated ops target fields initial []
    cases ran : (regionConvertGenerated (observeRegionConversionOps ops) target fields).run (initial, []) with
    | none => trivial
    | some pair =>
        obtain ⟨reply, final, records⟩ := pair
        rw [ran] at checked
        obtain ⟨fresh, same, chain, trace⟩ := checked
        simp only [List.nil_append] at same
        subst records
        refine ⟨regionConversionChainThread chain, regionConversionMapOrder trace, ?_, ?_⟩
        · intro i event error found detected
          exact regionConversionMapErrors trace i event error found detected
        · cases reply with
          | error _ => trivial
          | ok output => exact regionConversionMapReturn native trace output rfl)

private abbrev RegionUnitRecords (E S C O T BC : Type) :=
  S × List (S × S × RegionUnitEvent E C O T BC)

private theorem regionUnitGeneratedErases {E S C O T BC : Type}
    (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (target : RegionConversionKind) (fields : List (RegionConversionField C)) :
    RegionConversionErases
      (regionConvertGenerated (observeRegionUnitOps ops).toRegionConversionOps target fields)
      (regionConvertGenerated ops.toRegionConversionOps target fields) := by
  unfold regionConvertGenerated
  apply regionConversionErasesTuple
  · intro field
    cases field with
    | inl native =>
        simp only [regionConvertField, regionConversionLift]
        cases regionConvertNative target native
        · exact fun _ _ => rfl
        · exact regionConversionErasesPure _
    | inr custom => exact regionConversionErasesObserve _ _
  · intro head tail
    exact regionConversionErasesObserve _ _
  · intro input
    dsimp only
    by_cases custom : regionConversionHasCustom input = true
    · simp only [if_pos custom, observeRegionUnitOps]
      cases ops.selectedMap target (regionConvertField ops.toRegionConversionOps target) input with
      | none => trivial
      | some _ => exact regionConversionErasesObserve _ _
    · simp only [if_neg custom]

private theorem regionUnitNestedErases {E S C O T BC : Type}
    (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (fields : List (RegionConversionField C)) :
    RegionConversionErases
      (regionConvertAbstractUnitCall (observeRegionUnitOps ops).toRegionConversionOps fields)
      (regionConvertAbstractUnitCall ops.toRegionConversionOps fields) := by
  unfold regionConvertAbstractUnitCall regionConvertAbstractUnit regionConvertFixedCall
  by_cases custom : regionConversionHasCustom fields = true
  · simp only [if_pos custom, observeRegionUnitOps]
    cases ops.selectedConvert (.fixedAbstractUnit (JInt.wrap .i64 (fields.length : Int))) fields with
    | some _ => exact regionConversionErasesObserve _ _
    | none =>
        cases ops.selectedConvert (.fixed (JInt.wrap .i64 (fields.length : Int)) .abstractUnit) fields with
        | some _ => exact regionConversionErasesObserve _ _
        | none => exact regionUnitGeneratedErases ops .abstractUnit fields
  · simpa only [if_neg custom] using regionUnitGeneratedErases ops .abstractUnit fields

private theorem regionUnitMaterializeErases {E S C O T BC : Type}
    (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC) (value : RegionUnitBroadcast BC) :
    RegionConversionErases (regionUnitMaterialize (observeRegionUnitOps ops) value)
      (regionUnitMaterialize ops value) := by
  cases value with
  | other _ => exact regionConversionErasesObserve _ _
  | native target fields =>
      simp only [regionUnitMaterialize]
      apply regionConversionErasesBind
      · apply regionConversionErasesMapM
        intro field
        simp only [regionConversionLift]
        cases target <;> dsimp only
        · cases Models1Group5.rangeAsUnitInt64 field <;> exact fun _ _ => rfl
        · cases Models1Group5.rangeAsUnit64 field <;> exact fun _ _ => rfl
      · exact fun values => regionConversionErasesPure (Sum.inl values : RegionConvertedTuple C O T)

theorem regionUnitObservationErases {E S C O T BC : Type}
    (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (entry : RegionUnitEntry) (fields : List (RegionConversionField C)) (initial : S) :
    (((runRegionUnitConversion entry (observeRegionUnitOps ops) fields).run (initial, [])).map
      fun (reply, (final, _)) => (reply, final)) = (runRegionUnitConversion entry ops fields).run initial := by
  have broadcast (target : RegionUnitTarget) :
      RegionConversionErases
        (do let value ← regionConvertAbstractUnitCall (observeRegionUnitOps ops).toRegionConversionOps fields
            let bc ← regionUnitBroadcasted (observeRegionUnitOps ops) target value
            regionUnitMaterialize (observeRegionUnitOps ops) bc)
        (do let value ← regionConvertAbstractUnitCall ops.toRegionConversionOps fields
            let bc ← regionUnitBroadcasted ops target value
            regionUnitMaterialize ops bc) := by
    apply regionConversionErasesBind (regionUnitNestedErases ops fields)
    intro converted
    apply regionConversionErasesBind _ (regionUnitMaterializeErases ops)
    unfold regionUnitBroadcasted
    cases regionConvertedNative converted with
    | none => exact regionConversionErasesObserve _ _
    | some fields => exact regionConversionErasesPure (RegionUnitBroadcast.native (Other := BC) target fields)
  have fixed :
      RegionConversionErases (regionConvertUnitIntCall (observeRegionUnitOps ops) fields)
        (regionConvertUnitIntCall ops fields) := by
    unfold regionConvertUnitIntCall
    by_cases custom : regionConversionHasCustom fields = true
    · simp only [if_pos custom, observeRegionUnitOps]
      cases ops.selectedConvert (.fixedUnitInt (JInt.wrap .i64 (fields.length : Int))) fields with
      | some _ => exact regionConversionErasesObserve _ _
      | none => exact broadcast .int
    · simpa only [if_neg custom, regionConvertUnitInt] using broadcast .int
  cases entry with
  | int => exact broadcast .int initial []
  | unparameterized => exact broadcast .unparameterized initial []
  | varargInt => exact fixed initial []
  | vararg =>
      have wrapped :
          RegionConversionErases (regionConvertVarargUnit (observeRegionUnitOps ops) fields)
            (regionConvertVarargUnit ops fields) := by
        unfold regionConvertVarargUnit
        by_cases custom : regionConversionHasCustom fields = true
        · simp only [if_pos custom, observeRegionUnitOps]
          cases ops.selectedConvert .varargUnitInt fields with
          | some _ => exact regionConversionErasesObserve _ _
          | none => exact fixed
        · simpa only [if_neg custom, regionConvertVarargUnitInt] using fixed
      exact wrapped initial []

private def regionUnitTagRecords {E S C O T BC : Type}
    (prior : List (S × S × RegionUnitEvent E C O T BC))
    (source : S × List (RegionConversionRecord E S C O T)) : RegionUnitRecords E S C O T BC :=
  (source.1, prior ++ source.2.map fun (initial, final, event) => (initial, final, .base event))

private def RegionUnitTags {E S C O T BC A : Type}
    (source : RegionConversionM E (S × List (RegionConversionRecord E S C O T)) A)
    (target : RegionConversionM E (RegionUnitRecords E S C O T BC) A) : Prop :=
  ∀ state prior, target.run (regionUnitTagRecords prior state) =
    (source.run state).map fun (reply, final) => (reply, regionUnitTagRecords prior final)

private theorem regionUnitTagsBind {E S C O T BC A B : Type}
    {source : RegionConversionM E (S × List (RegionConversionRecord E S C O T)) A}
    {target : RegionConversionM E (RegionUnitRecords E S C O T BC) A}
    {left : A → RegionConversionM E (S × List (RegionConversionRecord E S C O T)) B}
    {right : A → RegionConversionM E (RegionUnitRecords E S C O T BC) B}
    (first : RegionUnitTags source target) (next : ∀ value, RegionUnitTags (left value) (right value)) :
    RegionUnitTags (source >>= left) (target >>= right) := by
  intro state prior
  rw [regionConversionBindRun, regionConversionBindRun, first state prior]
  cases source.run state with
  | none => rfl
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      cases reply with
      | error _ => rfl
      | ok value => exact next value final prior

private theorem regionUnitTagsPure {E S C O T BC A : Type} (value : A) :
    RegionUnitTags (E := E) (S := S) (C := C) (O := O) (T := T) (BC := BC) (pure value) (pure value) :=
  fun _ _ => rfl

private theorem regionUnitTagsObserve {E S C O T BC A : Type} (action : RegionConversionM E S A)
    (emit : Except (Sum JuliaLean.base.range.Exc E) A → RegionConversionEvent E C O T) :
    RegionUnitTags (BC := BC) (observeRegionConversionAction action emit)
      (observeRegionConversionAction action (fun reply => .base (emit reply))) := by
  intro state prior
  obtain ⟨initial, records⟩ := state
  simp only [regionUnitTagRecords, observeRegionConversionAction, ExceptT.run_mk]
  cases action.run initial with
  | none => rfl
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      simp [List.append_assoc]

private theorem regionUnitTagsMapM {E S C O T BC A B : Type}
    (source : A → RegionConversionM E (S × List (RegionConversionRecord E S C O T)) B)
    (target : A → RegionConversionM E (RegionUnitRecords E S C O T BC) B)
    (tags : ∀ value, RegionUnitTags (source value) (target value)) (values : List A) :
    RegionUnitTags (values.mapM source) (values.mapM target) := by
  induction values with
  | nil => exact regionUnitTagsPure []
  | cons head tail ih =>
      simp only [List.mapM_cons]
      exact regionUnitTagsBind (tags head) (fun value =>
        regionUnitTagsBind ih (fun values => regionUnitTagsPure (value :: values)))

private theorem regionUnitTagsGenerated {E S C O T BC : Type}
    (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (target : RegionConversionKind) (fields : List (RegionConversionField C)) :
    RegionUnitTags (regionConvertGenerated (observeRegionConversionOps ops.toRegionConversionOps) target fields)
      (regionConvertGenerated (observeRegionUnitOps ops).toRegionConversionOps target fields) := by
  let src := observeRegionConversionOps ops.toRegionConversionOps
  let dst := (observeRegionUnitOps ops).toRegionConversionOps
  have element (field : RegionConversionField C) :
      RegionUnitTags (regionConvertField src target field) (regionConvertField dst target field) := by
    cases field with
    | inl native =>
        simp only [regionConvertField, regionConversionLift]
        cases regionConvertNative target native
        · exact fun _ _ => rfl
        · exact regionUnitTagsPure _
    | inr custom => exact regionUnitTagsObserve _ _
  have scan (fields : List (RegionConversionField C)) :=
    regionUnitTagsBind (regionUnitTagsMapM _ _ element fields)
      (fun values => regionUnitTagsPure (Sum.inl values : RegionConvertedTuple C O T))
  change RegionUnitTags (regionConvertGenerated src target fields) (regionConvertGenerated dst target fields)
  unfold regionConvertGenerated
  induction fields with
  | nil =>
      rw [tupleMapDispatch.eq_def, tupleMapDispatch.eq_def]
      exact regionUnitTagsPure (Sum.inl [] : RegionConvertedTuple C O T)
  | cons head tail ih =>
      rw [tupleMapDispatch.eq_def, tupleMapDispatch.eq_def]
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
      have selectors (fields : List (RegionConversionField C)) :
          src.selectedMap target (regionConvertField src target) fields =
            (ops.selectedMap target (regionConvertField ops.toRegionConversionOps target) fields).map
              (fun action => observeRegionConversionAction action (.map target fields)) := rfl
      have selectors' (fields : List (RegionConversionField C)) :
          dst.selectedMap target (regionConvertField dst target) fields =
            (ops.selectedMap target (regionConvertField ops.toRegionConversionOps target) fields).map
              (fun action => observeRegionConversionAction action (fun reply => .base (.map target fields reply))) := rfl
      rw [selectors, selectors']
      by_cases custom : regionConversionHasCustom (head :: tail) = true
      · simp only [if_pos custom]
        cases selected : ops.selectedMap target (regionConvertField ops.toRegionConversionOps target) (head :: tail) with
        | some action =>
            simp only [selected, Option.map_some]
            exact regionUnitTagsObserve action _
        | none =>
            simp only [selected, Option.map_none]
            by_cases long : 32 ≤ (head :: tail).length
            · simp only [if_pos long]; exact scan _
            · simp only [if_neg long]
              cases tail with
              | nil => simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head]
              | cons b rest =>
                  cases rest with
                  | nil => simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head, b]
                  | cons c rest =>
                      cases rest with
                      | nil => simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head, b, c]
                      | cons d rest =>
                          dsimp only
                          apply regionUnitTagsBind (element head)
                          intro value
                          apply regionUnitTagsBind ih
                          intro reply
                          cases reply with
                          | inl values => exact regionUnitTagsPure (Sum.inl (value :: values) : RegionConvertedTuple C O T)
                          | inr other =>
                              exact regionUnitTagsBind (regionUnitTagsObserve _ _)
                                (fun values => regionUnitTagsPure (Sum.inl values : RegionConvertedTuple C O T))
      · simp only [if_neg custom]
        by_cases long : 32 ≤ (head :: tail).length
        · simp only [if_pos long]; exact scan _
        · simp only [if_neg long]
          cases tail with
          | nil => simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head]
          | cons b rest =>
              cases rest with
              | nil => simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head, b]
              | cons c rest =>
                  cases rest with
                  | nil => simpa only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] using scan [head, b, c]
                  | cons d rest =>
                      dsimp only
                      apply regionUnitTagsBind (element head)
                      intro value
                      apply regionUnitTagsBind ih
                      intro reply
                      cases reply with
                      | inl values => exact regionUnitTagsPure (Sum.inl (value :: values) : RegionConvertedTuple C O T)
                      | inr other =>
                          exact regionUnitTagsBind (regionUnitTagsObserve _ _)
                            (fun values => regionUnitTagsPure (Sum.inl values : RegionConvertedTuple C O T))

private theorem regionUnitTagChain {E S C O T BC : Type}
    {initial final : S} {records : List (RegionConversionRecord E S C O T)}
    (chain : RegionConversionChain initial final records) :
    RegionConversionChain (Event := RegionUnitEvent E C O T BC) initial final
      (records.map fun (start, finish, event) => (start, finish, .base event)) := by
  induction chain with
  | nil state => exact .nil state
  | cons _ ih => exact .cons ih

private theorem regionUnitTaggedTrace {E S C O T BC A : Type}
    {source : RegionConversionM E (S × List (RegionConversionRecord E S C O T)) A}
    {target : RegionConversionM E (RegionUnitRecords E S C O T BC) A}
    {valid : List (RegionConversionEvent E C O T) → Except (Sum JuliaLean.base.range.Exc E) A → Prop}
    (tagged : RegionUnitTags source target) (traced : RegionConversionTrace source valid) :
    RegionConversionTrace target (fun events reply =>
      ∃ ordinary, events = ordinary.map RegionUnitEvent.base ∧ valid ordinary reply) := by
  intro initial prior
  have same := tagged (initial, []) prior
  simp only [regionUnitTagRecords, List.map_nil, List.append_nil] at same
  rw [same]
  have checked := traced initial []
  cases ran : source.run (initial, []) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [ran] at checked
      obtain ⟨fresh, equals, chain, actual⟩ := checked
      simp only [List.nil_append] at equals
      subst records
      refine ⟨fresh.map (fun (start, finish, event) => (start, finish, .base event)),
        rfl, regionUnitTagChain chain, _, ?_, actual⟩
      simp only [List.map_map]
      rfl

private inductive RegionUnitNested {E C O T BC : Type} (fields : List (RegionConversionField C)) :
    List (RegionUnitEvent E C O T BC) → RegionConversionReply E C O T → Prop where
  | generated {events reply} (trace : RegionConversionMapTrace .abstractUnit fields events reply) :
      RegionUnitNested fields (events.map RegionUnitEvent.base) reply
  | selected (target : RegionConversionTarget) (custom : regionConversionHasCustom fields = true)
      (legal : ∀ entry, RegionUnitForwardTarget entry fields.length target)
      (nested : regionUnitRootForward target = false) (reply : RegionConversionReply E C O T) :
      RegionUnitNested fields [.base (.forward target fields reply)] reply

private theorem regionUnitNestedTraced {E S C O T BC : Type}
    (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (fields : List (RegionConversionField C)) (arity : (fields.length : Int) ≤ IntTy.max .i64) :
    RegionConversionTrace
      (regionConvertAbstractUnitCall (observeRegionUnitOps ops).toRegionConversionOps fields)
      (RegionUnitNested fields) := by
  let n := JInt.wrap .i64 (fields.length : Int)
  have rank : n.val = (fields.length : Int) :=
    wrapInt_of_inRange .i64 _ ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), arity⟩
  have generated : RegionConversionTrace
      (regionConvertGenerated (observeRegionUnitOps ops).toRegionConversionOps .abstractUnit fields)
      (RegionUnitNested fields) := by
    apply regionConversionTraceWeaken
      (regionUnitTaggedTrace (regionUnitTagsGenerated ops .abstractUnit fields)
        (regionConversionTraceGenerated ops.toRegionConversionOps .abstractUnit fields))
    intro events reply shape
    obtain ⟨ordinary, rfl, trace⟩ := shape
    exact .generated trace
  have forward (target : RegionConversionTarget) (custom : regionConversionHasCustom fields = true)
      (legal : ∀ entry, RegionUnitForwardTarget entry fields.length target)
      (nested : regionUnitRootForward target = false)
      (action : RegionConversionM E S (RegionConvertedTuple C O T)) :
      RegionConversionTrace
        (observeRegionConversionAction action
          (fun reply => RegionUnitEvent.base (BC := BC) (.forward target fields reply)))
        (RegionUnitNested fields) := by
    apply regionConversionTraceWeaken (regionConversionTraceObserve _ _)
    intro events reply same
    subst events
    exact .selected target custom legal nested _
  unfold regionConvertAbstractUnitCall regionConvertAbstractUnit regionConvertFixedCall
  by_cases custom : regionConversionHasCustom fields = true
  · simp only [if_pos custom, observeRegionUnitOps]
    cases outer : ops.selectedConvert (.fixedAbstractUnit n) fields with
    | some action =>
        simp only [n] at outer
        simp only [outer, Option.map_some]
        exact forward (.fixedAbstractUnit n) custom (fun _ => rank) rfl action
    | none =>
        simp only [n] at outer
        simp only [outer, Option.map_none]
        cases inner : ops.selectedConvert (.fixed n .abstractUnit) fields with
        | some action =>
            simp only [n] at inner
            simp only [inner, Option.map_some]
            exact forward (.fixed n .abstractUnit) custom (fun _ => rank) rfl action
        | none =>
            simp only [n] at inner
            simp only [inner, Option.map_none]
            exact generated
  · simpa only [if_neg custom] using generated

private def regionUnitField (target : RegionUnitTarget) (field : RegionConversionNative) :
    JuliaLean.base.range.JlX RegionConversionNative :=
  match target with
  | .int => Models1Group5.rangeAsUnitInt64 field
  | .unparameterized => Models1Group5.rangeAsUnit64 field

private theorem regionUnitNativeField {C O : Type} (native : RegionUnitConversionNativeCorrect)
    (target : RegionUnitTarget) (field out : RegionConversionNative)
    (converted : regionUnitField target field = .ok out) :
    RegionNativeUnitConverted (C := C) (O := O) target field (.inl (.inl out)) := by
  have abstract : regionConvertNative .abstractUnit field = .ok field := by
    cases field with
    | oneTo _ | unit _ => rfl
    | stepped value => cases target <;> cases converted
  have arity : (1 : Int) ≤ IntTy.max .i64 := by decide
  let entry : RegionUnitEntry := match target with
    | .int => .int
    | .unparameterized => .unparameterized
  have checked := native entry [field] arity
  have convertedTuple : regionConvertAbstractUnitCall nativeRegionUnitOps.toRegionConversionOps
      ([Sum.inl field] : List (RegionConversionField Empty)) = .ok (.inl [.inl (.inl field)]) := by
    simp only [regionConvertAbstractUnitCall, regionConvertAbstractUnit, regionConvertFixedCall,
      nativeRegionUnitOps, nativeRegionConversionOps, ite_self, regionConvertGenerated]
    rw [tupleMapDispatch.eq_def]
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.length_cons, List.length_nil,
      regionConvertField, regionConversionLift, abstract]
    rfl
  have evaluated : runRegionUnitConversion entry nativeRegionUnitOps
      ([field].map Sum.inl : List (RegionConversionField Empty)) = .ok (.inl [.inl (.inl out)]) := by
    cases target <;>
      simp only [entry, runRegionUnitConversion, regionConvertUnitInt, regionConvertUnit, List.map_cons,
        List.map_nil, convertedTuple, pure_bind, Bind.bind, Except.bind, regionUnitBroadcasted,
        regionConvertedNative, List.mapM_cons, List.mapM_nil, regionUnitMaterialize, regionConversionLift]
    all_goals
      simp only [regionUnitField] at converted
      simp [Option.bind, Pure.pure, Except.pure, Except.bind, converted] <;> rfl
  rw [evaluated] at checked
  have result := checked.2 (field, (.inl (.inl out) : RegionConvertedValue Empty Empty)) (by simp)
  cases target <;> cases field <;>
    simpa [entry, RegionNativeUnitConverted, regionUnitEntryTarget] using result

private theorem regionUnitNativeMapTrace {E S C O T BC : Type}
    (native : RegionUnitConversionNativeCorrect) (target : RegionUnitTarget)
    (fields : List RegionConversionNative) :
    RegionConversionTrace
      (E := E) (S := S) (Event := RegionUnitEvent E C O T BC)
      (fields.mapM fun field => do
        let result ← regionConversionLift (regionUnitField target field)
        pure (.inl (.inl result) : RegionConvertedValue C O))
      (fun events reply => events = [] ∧ ∀ values, reply = .ok values →
        RegionForall2 (RegionNativeUnitConverted target) fields values) := by
  induction fields with
  | nil =>
      intro initial prior
      exact ⟨[], by simp, .nil initial, rfl, fun values equal => by cases equal; exact ⟨rfl, by simp⟩⟩
  | cons head rest ih =>
      rw [List.mapM_cons]
      cases evaluated : regionUnitField target head with
      | error error =>
          simp only [evaluated, regionConversionLift, bind_assoc]
          intro initial prior
          exact ⟨[], by simp, .nil initial, rfl, fun _ impossible => by cases impossible⟩
      | ok result =>
          simp only [evaluated, regionConversionLift, pure_bind]
          apply regionConversionTraceWeaken (regionConversionTraceMapResult (.inl (.inl result) :: ·) ih)
          intro events reply checked
          obtain ⟨tailReply, rfl, noEvents, tailCorrect⟩ := checked
          refine ⟨noEvents, ?_⟩
          intro values same
          cases tailReply with
          | error _ => cases same
          | ok tail =>
              cases same
              obtain ⟨size, pointwise⟩ := tailCorrect tail rfl
              refine ⟨by simp only [List.length_cons, size], ?_⟩
              intro pair member
              simp only [List.zip_cons_cons, List.mem_cons] at member
              rcases member with rfl | later
              · exact regionUnitNativeField native target head result evaluated
              · exact pointwise pair later

private inductive RegionUnitMaterializeTrace {E C O T BC : Type} :
    RegionUnitBroadcast BC → List (RegionUnitEvent E C O T BC) → RegionConversionReply E C O T → Prop where
  | other (value : BC) (reply : RegionConversionReply E C O T) :
      RegionUnitMaterializeTrace (.other value) [.materialize value reply] reply
  | native (target : RegionUnitTarget) (fields : List RegionConversionNative) (reply : RegionConversionReply E C O T)
      (meaning : ∀ output, reply = .ok output →
        ∃ values, output = .inl values ∧ RegionForall2 (RegionNativeUnitConverted target) fields values) :
      RegionUnitMaterializeTrace (.native target fields) [] reply

private theorem regionUnitMaterializeTraced {E S C O T BC : Type}
    (native : RegionUnitConversionNativeCorrect) (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (value : RegionUnitBroadcast BC) :
    RegionConversionTrace (regionUnitMaterialize (observeRegionUnitOps ops) value)
      (RegionUnitMaterializeTrace value) := by
  cases value with
  | other value =>
      apply regionConversionTraceWeaken
        (regionConversionTraceObserve (ops.materialize value) (RegionUnitEvent.materialize value))
      intro events reply same
      subst events
      exact .other value reply
  | native target fields =>
      cases target <;> simp only [regionUnitMaterialize]
      all_goals
        first
        | apply regionConversionTraceWeaken (regionConversionTraceMapResult (Sum.inl (β := T))
            (regionUnitNativeMapTrace (E := E) (S := S) (C := C) (O := O) (T := T) (BC := BC) native .int fields))
        | apply regionConversionTraceWeaken (regionConversionTraceMapResult (Sum.inl (β := T))
            (regionUnitNativeMapTrace (E := E) (S := S) (C := C) (O := O) (T := T) (BC := BC) native .unparameterized fields))
        intro events reply checked
        obtain ⟨original, rfl, rfl, meaning⟩ := checked
        apply RegionUnitMaterializeTrace.native
        intro output equal
        cases original with
        | error error => cases equal
        | ok values =>
            cases equal
            exact ⟨values, rfl, meaning values rfl⟩

private inductive RegionUnitFinishing {E C O T BC : Type}
    (target : RegionUnitTarget) (argument : RegionConvertedTuple C O T) :
    List (RegionUnitEvent E C O T BC) → RegionConversionReply E C O T → Prop where
  | native {fields reply}
      (found : regionConvertedNative argument = some fields)
      (traced : RegionUnitMaterializeTrace (BC := BC) (.native target fields) [] reply) :
      RegionUnitFinishing target argument [] reply
  | failed (openArg : regionConvertedNative argument = none) (error : Sum JuliaLean.base.range.Exc E) :
      RegionUnitFinishing target argument [.broadcasted target argument (.error error)] (.error error)
  | selected {value events reply} (openArg : regionConvertedNative argument = none)
      (tail : RegionUnitMaterializeTrace value events reply) :
      RegionUnitFinishing target argument (.broadcasted target argument (.ok value) :: events) reply

private theorem regionUnitFinishingTraced {E S C O T BC : Type}
    (native : RegionUnitConversionNativeCorrect) (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (target : RegionUnitTarget) (argument : RegionConvertedTuple C O T) :
    RegionConversionTrace (do
      let broadcasted ← regionUnitBroadcasted (observeRegionUnitOps ops) target argument
      regionUnitMaterialize (observeRegionUnitOps ops) broadcasted)
      (RegionUnitFinishing target argument) := by
  unfold regionUnitBroadcasted
  cases found : regionConvertedNative argument with
  | none =>
      apply regionConversionTraceBind
        (regionConversionTraceObserve (ops.broadcasted target argument) (RegionUnitEvent.broadcasted target argument))
        (regionUnitMaterializeTraced native ops)
      · intro events error same; subst events; exact .failed found error
      · intro before after value reply same tail; subst before; exact .selected found tail
  | some fields =>
      simp only [pure_bind]
      apply regionConversionTraceWeaken (regionUnitMaterializeTraced native ops (.native target fields))
      intro events reply traced
      cases traced
      exact .native found (.native _ _ _ ‹_›)

private inductive RegionUnitTrace {E C O T BC : Type}
    (entry : RegionUnitEntry) (fields : List (RegionConversionField C)) :
    List (RegionUnitEvent E C O T BC) → RegionConversionReply E C O T → Prop where
  | root (target : RegionConversionTarget) (custom : regionConversionHasCustom fields = true)
      (legal : RegionUnitForwardTarget entry fields.length target) (root : regionUnitRootForward target = true)
      (reply : RegionConversionReply E C O T) :
      RegionUnitTrace entry fields [.base (.forward target fields reply)] reply
  | failed {events error} (trace : RegionUnitNested fields events (.error error)) :
      RegionUnitTrace entry fields events (.error error)
  | completed {argument before after reply}
      (base : RegionUnitNested fields before (.ok argument))
      (finish : RegionUnitFinishing (regionUnitEntryTarget entry) argument after reply) :
      RegionUnitTrace entry fields (before ++ after) reply

private theorem regionUnitBodyTraced {E S C O T BC : Type}
    (native : RegionUnitConversionNativeCorrect) (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (entry : RegionUnitEntry) (fields : List (RegionConversionField C))
    (arity : (fields.length : Int) ≤ IntTy.max .i64) :
    RegionConversionTrace (do
      let argument ← regionConvertAbstractUnitCall (observeRegionUnitOps ops).toRegionConversionOps fields
      let broadcast ← regionUnitBroadcasted (observeRegionUnitOps ops) (regionUnitEntryTarget entry) argument
      regionUnitMaterialize (observeRegionUnitOps ops) broadcast)
      (RegionUnitTrace entry fields) :=
  regionConversionTraceBind (regionUnitNestedTraced ops fields arity)
    (regionUnitFinishingTraced native ops (regionUnitEntryTarget entry))
    (fun _ _ trace => .failed trace) (fun _ _ _ _ head tail => .completed head tail)

private theorem regionUnitRootTraced {E S C O T BC : Type}
    (entry : RegionUnitEntry) (fields : List (RegionConversionField C)) (target : RegionConversionTarget)
    (custom : regionConversionHasCustom fields = true)
    (legal : RegionUnitForwardTarget entry fields.length target) (root : regionUnitRootForward target = true)
    (action : RegionConversionM E S (RegionConvertedTuple C O T)) :
    RegionConversionTrace (observeRegionConversionAction action
      (fun reply => RegionUnitEvent.base (BC := BC) (.forward target fields reply)))
      (RegionUnitTrace entry fields) := by
  apply regionConversionTraceWeaken (regionConversionTraceObserve _ _)
  intro events reply same
  subst events
  exact .root target custom legal root reply

private theorem regionUnitTraced {E S C O T BC : Type}
    (native : RegionUnitConversionNativeCorrect) (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (entry : RegionUnitEntry) (fields : List (RegionConversionField C))
    (arity : (fields.length : Int) ≤ IntTy.max .i64) :
    RegionConversionTrace (runRegionUnitConversion entry (observeRegionUnitOps ops) fields)
      (RegionUnitTrace entry fields) := by
  let n := JInt.wrap .i64 (fields.length : Int)
  have rank : n.val = (fields.length : Int) :=
    wrapInt_of_inRange .i64 _ ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), arity⟩
  have fixed (entry : RegionUnitEntry) (targetEq : regionUnitEntryTarget entry = .int)
      (legal : RegionUnitForwardTarget entry fields.length (.fixedUnitInt n)) :
      RegionConversionTrace (regionConvertUnitIntCall (observeRegionUnitOps ops) fields)
        (RegionUnitTrace entry fields) := by
    have body : RegionConversionTrace (regionConvertUnitInt (observeRegionUnitOps ops) fields)
        (RegionUnitTrace entry fields) := by
      simpa only [regionConvertUnitInt, targetEq] using regionUnitBodyTraced native ops entry fields arity
    unfold regionConvertUnitIntCall
    by_cases custom : regionConversionHasCustom fields = true
    · simp only [if_pos custom, observeRegionUnitOps]
      cases selected : ops.selectedConvert (.fixedUnitInt (JInt.wrap .i64 (fields.length : Int))) fields with
      | none => exact body
      | some action => exact regionUnitRootTraced entry fields (.fixedUnitInt n) custom legal rfl action
    · simpa only [if_neg custom] using body
  cases entry with
  | int => exact regionUnitBodyTraced native ops .int fields arity
  | unparameterized => exact regionUnitBodyTraced native ops .unparameterized fields arity
  | varargInt => exact fixed .varargInt rfl ⟨Or.inl rfl, rank⟩
  | vararg =>
      have body := fixed .vararg rfl ⟨Or.inr rfl, rank⟩
      unfold runRegionUnitConversion regionConvertVarargUnit
      by_cases custom : regionConversionHasCustom fields = true
      · simp only [if_pos custom, observeRegionUnitOps]
        cases ops.selectedConvert .varargUnitInt fields with
        | none => exact body
        | some action => exact regionUnitRootTraced .vararg fields .varargUnitInt custom rfl rfl action
      · simpa only [if_neg custom, regionConvertVarargUnitInt] using body

private def regionUnitOrdinary {E C O T BC : Type} (event : RegionUnitEvent E C O T BC) :
    Option (RegionConversionEvent E C O T) :=
  match event with
  | .base (.forward _ _ _) => none
  | .base event => some event
  | _ => none

private theorem regionUnitEmptyOrder {E C O T : Type} (fields : List (RegionConversionField C)) :
    RegionConversionCallOrder (E := E) (O := O) (T := T) (.generated .abstractUnit) fields [] := by
  refine ⟨⟨regionConversionCustomFields fields, rfl⟩, Nat.zero_le _, Nat.zero_le _, ?_⟩
  intro i event impossible
  simp at impossible

private theorem regionUnitNestedOrder {E C O T BC : Type}
    {fields : List (RegionConversionField C)} {events : List (RegionUnitEvent E C O T BC)}
    {reply : RegionConversionReply E C O T} (trace : RegionUnitNested fields events reply) :
    RegionConversionCallOrder (.generated .abstractUnit) fields (events.filterMap regionUnitOrdinary) := by
  cases trace with
  | selected _ _ _ _ _ => exact regionUnitEmptyOrder fields
  | @generated events reply trace =>
      have noForward := (regionConversionMapDispatches trace).2
      have clean : ∀ event ∈ events, ∀ target fields result, event ≠ .forward target fields result := by
        intro event member target fields result impossible
        subst event
        have forwarded : (target, fields, result) ∈ regionConversionForwards events :=
          List.mem_filterMap.mpr ⟨_, member, rfl⟩
        rw [noForward] at forwarded
        cases forwarded
      have identities : (events.map (RegionUnitEvent.base (BC := BC))).filterMap regionUnitOrdinary = events := by
        rw [List.filterMap_map]
        clear trace noForward
        induction events with
        | nil => rfl
        | cons head tail ih =>
            have next := ih (fun event member => clean event (List.mem_cons_of_mem _ member))
            have base : regionUnitOrdinary (RegionUnitEvent.base (BC := BC) head) = some head := by
              cases head with
              | forward target fields reply =>
                  exact False.elim (clean _ List.mem_cons_self target fields reply rfl)
              | _ => rfl
            simp only [List.filterMap_cons, Function.comp_apply, base, next]
      rw [identities]
      exact regionConversionMapOrder trace

private theorem regionUnitNestedBase {E C O T BC : Type}
    {fields : List (RegionConversionField C)} {events : List (RegionUnitEvent E C O T BC)}
    {reply : RegionConversionReply E C O T} (trace : RegionUnitNested fields events reply) :
    ∀ event ∈ events, ∃ inner, event = .base inner := by
  cases trace with
  | selected target _ _ _ _ =>
      intro event member
      exact ⟨_, List.mem_singleton.mp member⟩
  | generated trace =>
      intro event member
      obtain ⟨inner, _, same⟩ := List.mem_map.mp member
      exact ⟨inner, same.symm⟩

private theorem regionUnitNestedForward {E C O T BC : Type}
    {fields : List (RegionConversionField C)} {events : List (RegionUnitEvent E C O T BC)}
    {reply : RegionConversionReply E C O T} (trace : RegionUnitNested fields events reply)
    (target : RegionConversionTarget) (actual : List (RegionConversionField C))
    (returned : RegionConversionReply E C O T)
    (member : .base (.forward target actual returned) ∈ events) :
    actual = fields ∧ regionConversionHasCustom fields = true ∧
    (∀ entry, RegionUnitForwardTarget entry fields.length target) ∧
    regionUnitRootForward target = false ∧ events = [.base (.forward target fields reply)] ∧ returned = reply := by
  cases trace with
  | generated trace =>
      obtain ⟨event, present, same⟩ := List.mem_map.mp member
      have matching := RegionUnitEvent.base.inj same
      subst event
      have forwarded : (target, actual, returned) ∈ regionConversionForwards _ :=
        List.mem_filterMap.mpr ⟨_, present, rfl⟩
      rw [(regionConversionMapDispatches trace).2] at forwarded
      cases forwarded
  | selected target' custom legal kind result =>
      have same := List.mem_singleton.mp member
      cases same
      exact ⟨rfl, custom, legal, kind, rfl, rfl⟩

private theorem regionUnitNestedErrors {E C O T BC : Type}
    {fields : List (RegionConversionField C)} {events : List (RegionUnitEvent E C O T BC)}
    {reply : RegionConversionReply E C O T} (trace : RegionUnitNested fields events reply) :
    ∀ i event error, events[i]? = some event → regionUnitEventError event = some error →
      i + 1 = events.length ∧ reply = .error error := by
  cases trace with
  | selected _ _ _ _ reply =>
      intro i event error found detected
      cases i with
      | zero => cases found; cases reply <;> simp_all [regionUnitEventError, regionConversionEventError]
      | succ i => simp at found
  | @generated events reply trace =>
      intro i event error found detected
      have read := found
      rw [List.getElem?_map] at read
      cases same : events[i]? with
      | none => simp [same] at read
      | some before =>
          simp only [same, Option.map_some, Option.some.injEq] at read
          subst event
          obtain ⟨endAt, sameReply⟩ := regionConversionMapErrors trace i before error same detected
          exact ⟨by simpa only [List.length_map] using endAt, sameReply⟩

private def RegionUnitPosition {E C O T BC : Type}
    (entry : RegionUnitEntry) (fields : List (RegionConversionField C))
    (result : RegionConversionReply E C O T) (events : List (RegionUnitEvent E C O T BC))
    (i : Nat) (event : RegionUnitEvent E C O T BC) : Prop :=
  match event with
  | .base (.forward target actual reply) =>
      actual = fields ∧ regionConversionHasCustom fields = true ∧
      RegionUnitForwardTarget entry fields.length target ∧
      (regionUnitRootForward target = true → events = [event] ∧ result = reply) ∧
      ∀ j earlier, j < i → events[j]? = some earlier → False
  | .base _ => ∀ j earlier, j < i → events[j]? = some earlier → ∃ base, earlier = .base base
  | .broadcasted target argument reply =>
      target = regionUnitEntryTarget entry ∧ regionConvertedNative argument = none ∧
      (∀ j earlier, j < i → events[j]? = some earlier → ∃ base, earlier = .base base) ∧
      (∀ convertedTarget convertedReply,
        .base (.forward convertedTarget fields convertedReply) ∈ events → convertedReply = .ok argument) ∧
      (∀ bc, reply = .ok (.other bc) →
        ∀ output, result = .ok output → .materialize bc (.ok output) ∈ events) ∧
      (∀ nativeTarget nativeFields output,
        reply = .ok (.native nativeTarget nativeFields) → result = .ok output →
        ∃ values, output = .inl values ∧
          RegionForall2 (RegionNativeUnitConverted nativeTarget) nativeFields values)
  | .materialize value reply =>
      i + 1 = events.length ∧ result = reply ∧
      ∃ target argument, events[i - 1]? = some (.broadcasted target argument (.ok (.other value)))

private theorem regionUnitFinishingNoBase {E C O T BC : Type}
    {target : RegionUnitTarget} {argument : RegionConvertedTuple C O T} {events : List (RegionUnitEvent E C O T BC)}
    {reply : RegionConversionReply E C O T} (trace : RegionUnitFinishing target argument events reply) :
    ∀ event, .base event ∉ events := by
  cases trace with
  | native _ _ | failed _ _ => simp
  | selected _ tail => cases tail <;> simp

private theorem regionUnitFinishingOrdinary {E C O T BC : Type}
    {target : RegionUnitTarget} {argument : RegionConvertedTuple C O T} {events : List (RegionUnitEvent E C O T BC)}
    {reply : RegionConversionReply E C O T} (trace : RegionUnitFinishing target argument events reply) :
    events.filterMap regionUnitOrdinary = [] := by
  cases trace with
  | native _ _ | failed _ _ => rfl
  | selected _ tail => cases tail <;> rfl

private theorem regionUnitFinishingErrors {E C O T BC : Type}
    {target : RegionUnitTarget} {argument : RegionConvertedTuple C O T} {events : List (RegionUnitEvent E C O T BC)}
    {reply : RegionConversionReply E C O T} (trace : RegionUnitFinishing target argument events reply) :
    ∀ i event error, events[i]? = some event → regionUnitEventError event = some error →
      i + 1 = events.length ∧ reply = .error error := by
  cases trace with
  | native _ _ => intro i event error found; simp at found
  | failed _ error =>
      intro i event actual found detected
      cases i with
      | zero => cases found; exact ⟨rfl, congrArg Except.error (Option.some.inj detected)⟩
      | succ i => simp at found
  | selected _ tail =>
      cases tail with
      | native _ _ _ _ =>
          intro i event error found detected
          cases i with
          | zero => cases found; cases detected
          | succ i => simp at found
      | other value reply =>
          intro i event error found detected
          cases i with
          | zero => cases found; cases detected
          | succ i =>
              cases i with
              | zero => cases found; cases reply <;> simp_all [regionUnitEventError]
              | succ i => simp at found

private theorem regionUnitFinishingPosition {E C O T BC : Type}
    {entry : RegionUnitEntry} {fields : List (RegionConversionField C)}
    {argument : RegionConvertedTuple C O T} {before after : List (RegionUnitEvent E C O T BC)}
    {reply : RegionConversionReply E C O T}
    (trace : RegionUnitFinishing (regionUnitEntryTarget entry) argument after reply)
    (started : RegionUnitNested fields before (.ok argument)) :
    ∀ i event, before.length ≤ i → (before ++ after)[i]? = some event →
      RegionUnitPosition entry fields reply (before ++ after) i event := by
  have convertReply (target : RegionConversionTarget) (returned : RegionConversionReply E C O T)
      (member : .base (.forward target fields returned) ∈ before ++ after) : returned = .ok argument := by
    rcases List.mem_append.mp member with member | member
    · exact (regionUnitNestedForward started target fields returned member).2.2.2.2.2
    · exact False.elim (regionUnitFinishingNoBase trace _ member)
  have baseEarlier (i : Nat) (root : i = before.length) :
      ∀ j earlier, j < i → (before ++ after)[j]? = some earlier → ∃ inner, earlier = .base inner := by
    intro j earlier bound found
    rw [List.getElem?_append_left (by omega)] at found
    exact regionUnitNestedBase started earlier (List.mem_of_getElem? found)
  intro i event bound found
  rw [List.getElem?_append_right bound] at found
  cases loc : i - before.length with
  | zero =>
      rw [loc] at found
      cases trace with
      | native _ _ => cases found
      | failed openArg error =>
          cases found
          refine ⟨rfl, openArg, baseEarlier i (by omega), convertReply, ?_, ?_⟩
          · intro bc impossible; cases impossible
          · intro target fields output impossible; cases impossible
      | selected openArg tail =>
          cases found
          refine ⟨rfl, openArg, baseEarlier i (by omega), convertReply, ?_, ?_⟩
          · intro bc exactBc output outcome
            cases exactBc
            cases tail
            cases outcome
            exact List.mem_append_right before (by simp)
          · intro nativeTarget nativeFields output exactBc outcome
            cases exactBc
            cases tail with
            | native _ _ _ meaning => exact meaning output outcome
  | succ j =>
      rw [loc] at found
      cases trace with
      | native _ _ | failed _ _ => simp at found
      | selected _ tail =>
          cases tail with
          | native _ _ _ _ => simp at found
          | other value reply =>
              cases j with
              | succ j => simp at found
              | zero =>
                  cases found
                  refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
                    rfl, regionUnitEntryTarget entry, argument, ?_⟩
                  rw [List.getElem?_append_right (by omega), show i - 1 - before.length = 0 by omega]
                  rfl

private theorem regionUnitNestedPosition {E C O T BC : Type}
    {entry : RegionUnitEntry} {fields : List (RegionConversionField C)}
    {before : List (RegionUnitEvent E C O T BC)} {baseReply : RegionConversionReply E C O T}
    (trace : RegionUnitNested fields before baseReply)
    (after : List (RegionUnitEvent E C O T BC)) (reply : RegionConversionReply E C O T) :
    ∀ i event, before[i]? = some event →
      RegionUnitPosition entry fields reply (before ++ after) i event := by
  intro i event found
  have earlierBase : ∀ j earlier, j < i → (before ++ after)[j]? = some earlier →
      ∃ base, earlier = .base base := by
    intro j earlier precedes reached
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_append_left (by omega)] at reached
    exact regionUnitNestedBase trace _ (List.mem_of_getElem? reached)
  obtain ⟨inner, rfl⟩ := regionUnitNestedBase trace event (List.mem_of_getElem? found)
  cases inner with
  | convert _ _ _ | map _ _ _ | splat _ _ _ => exact earlierBase
  | forward target actual returned =>
      obtain ⟨rfl, custom, legal, nested, one, same⟩ :=
        regionUnitNestedForward trace target actual returned (List.mem_of_getElem? found)
      refine ⟨rfl, custom, legal entry, by simp [nested], ?_⟩
      have inside := (List.getElem?_eq_some_iff.mp found).1
      rw [one, List.length_cons, List.length_nil] at inside
      intro j earlier precedes
      omega

private theorem regionUnitTraceAudit {E C O T BC : Type}
    {entry : RegionUnitEntry} {fields : List (RegionConversionField C)}
    {events : List (RegionUnitEvent E C O T BC)} {reply : RegionConversionReply E C O T}
    (trace : RegionUnitTrace entry fields events reply) :
    RegionConversionCallOrder (.generated .abstractUnit) fields (events.filterMap regionUnitOrdinary) ∧
    (∀ i event error, events[i]? = some event → regionUnitEventError event = some error →
      i + 1 = events.length ∧ reply = .error error) ∧
    (∀ i event, events[i]? = some event → RegionUnitPosition entry fields reply events i event) := by
  cases trace with
  | root target custom legal root reply =>
      refine ⟨regionUnitEmptyOrder fields, ?_, ?_⟩
      · intro i event error found detected
        cases i with
        | zero => cases found; cases reply <;> simp_all [regionUnitEventError, regionConversionEventError]
        | succ i => simp at found
      · intro i event found
        cases i with
        | zero =>
            cases found
            exact ⟨rfl, custom, legal, fun _ => ⟨rfl, rfl⟩, by intro j earlier before; omega⟩
        | succ i => simp at found
  | failed trace =>
      refine ⟨regionUnitNestedOrder trace, regionUnitNestedErrors trace, ?_⟩
      intro i event found
      simpa only [List.append_nil] using regionUnitNestedPosition (entry := entry) trace [] _ i event found
  | @completed argument before after reply starting finishing =>
      refine ⟨?_, ?_, ?_⟩
      · rw [List.filterMap_append, regionUnitFinishingOrdinary finishing, List.append_nil]
        exact regionUnitNestedOrder starting
      · intro i event error found detected
        by_cases earlier : i < before.length
        · rw [List.getElem?_append_left earlier] at found
          have impossible := (regionUnitNestedErrors starting i event error found detected).2
          cases impossible
        · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at found
          obtain ⟨final, same⟩ := regionUnitFinishingErrors finishing _ event error found detected
          exact ⟨by simp only [List.length_append]; omega, same⟩
      · intro i event found
        by_cases earlier : i < before.length
        · rw [List.getElem?_append_left earlier] at found
          exact regionUnitNestedPosition starting after reply i event found
        · exact regionUnitFinishingPosition finishing starting i event (Nat.le_of_not_gt earlier) found

theorem regionUnitConversionObservationsOfNative (native : RegionUnitConversionNativeCorrect) :
    RegionUnitConversionObservations := by
  intro E S C O T BC entry ops fields initial arity
  refine ⟨regionUnitObservationErases ops entry fields initial, ?_⟩
  have checked := regionUnitTraced native ops entry fields arity initial []
  cases ran : (runRegionUnitConversion entry (observeRegionUnitOps ops) fields).run (initial, []) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [ran] at checked
      obtain ⟨fresh, same, chain, trace⟩ := checked
      simp only [List.nil_append] at same
      subst records
      exact ⟨regionConversionChainThread chain, regionUnitTraceAudit trace⟩

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3RegionConversion : List Entry := [
  { id := "multidimensional-region-conversion-observations",
    juliaFile := "base/multidimensional.jl", juliaFns := ["convert"],
    statement := "Generated and AbstractUnitRange forwarding conversions preserve original range references, exact nested target types, ordered custom calls, arbitrary selected map returns and suffixes, exceptions, mutation and divergence; native prefixes satisfy an independent mathematical conversion specification.",
    source := "base/multidimensional.jl:359-364,369-372; base/tuple.jl:358-401",
    status := .todo, prop := ``Models2Group3.RegionConversionObservations, thm := none,
    notes := "All custom operations quantified without laws. Covers tupleMapDispatch, regionConversionLift/HasCustom, regionConvertNative/Field/FixedCall and all four new public conversion entries. Selected-map observation is atomic and receives the original captured function." },
  { id := "multidimensional-region-conversion-native",
    juliaFile := "base/multidimensional.jl", juliaFns := ["convert"],
    statement := "Every native stored range tuple retains its arity and positional values: OrdinalRange preserves fields, AbstractUnitRange rejects all StepRange tags, and StepRange preserves existing steps while normalizing unit emptiness mathematically, including machine extrema and unchecked OneTo stops.",
    source := "base/multidimensional.jl:359-364,369-372; base/range.jl:288,1354-1373",
    status := .todo, prop := ``Models2Group3.RegionConversionNativeCorrect, thm := none },
  { id := "multidimensional-region-conversion-empty",
    juliaFile := "base/multidimensional.jl", juliaFns := ["convert"],
    statement := "Every generated or AbstractUnitRange forwarding conversion of a rank-zero region returns the empty tuple without any selected operation or state change.",
    source := "base/multidimensional.jl:358-372; base/tuple.jl:358",
    status := .proven, prop := ``Models2Group3.RegionConversionEmptyCorrect, thm := some ``Models2Group3.RegionConversionEmptyCorrect_proven },
  { id := "multidimensional-region-conversion-selected-function",
    juliaFile := "base/multidimensional.jl", juliaFns := ["convert"],
    statement := "A selected tuple map receives the actual conversion function and captured target, can invoke it on an arbitrary custom reference absent from the original fields, and retains every return, error, mutation or divergence without invented shape or subtype checks.",
    source := "base/multidimensional.jl:359-372",
    status := .proven, prop := ``Models2Group3.RegionConversionSelectedFunctionCorrect, thm := some ``Models2Group3.regionConversionSelectedFunctionCorrect_proven },
  { id := "multidimensional-region-unit-conversion-observations",
    juliaFile := "base/multidimensional.jl", juliaFns := ["convert"],
    statement := "UnitRange conversions finish their AbstractUnitRange conversion before broadcasting, retain the exact Int or unparameterized constructor target, pass the actual broadcasted result to materialize, preserve arbitrary final values/errors/state, and skip broadcasting after selected variadic forwarding returns.",
    source := "base/multidimensional.jl:365-368,373-376; base/broadcast.jl:921-922,1167-1172",
    status := .todo, prop := ``Models2Group3.RegionUnitConversionObservations, thm := none,
    notes := "All open return types and dispatch leaves quantified without laws. Covers regionConvertedNative/UnitBroadcasted/UnitMaterialize/ConvertAbstractUnitCall/ConvertUnitIntCall and the four UnitRange public methods." },
  { id := "multidimensional-region-unit-conversion-native",
    juliaFile := "base/multidimensional.jl", juliaFns := ["convert"],
    statement := "All native UnitRange conversion entries preserve tuple arity and have independently specified stored endpoints; an Int UnitRange target preserves existing UnitRange fields, an unparameterized target normalizes them, OneTo starts at one, and every StepRange input fails during the earlier AbstractUnitRange conversion.",
    source := "base/multidimensional.jl:365-368,373-376; base/range.jl:1338,1351-1357",
    status := .todo, prop := ``Models2Group3.RegionUnitConversionNativeCorrect, thm := none },
  { id := "multidimensional-region-concrete-conversion-assertion",
    juliaFile := "base/multidimensional.jl", juliaFns := ["convert"],
    statement := "Concrete-region conversion calls tuple conversion with its actual target and original fields, constructs from its exact return, then preserves a matching region or raises TypeError for a wrong rank, invariant field-tuple type, or non-region, after all prior state changes; arbitrary callees/errors/divergence are retained.",
    source := "base/multidimensional.jl:378-379; doc/src/manual/types.md:703-721",
    status := .proven, prop := ``Models2Group3.RegionConcreteConversionObservations, thm := some `JuliaLean.Proofs.base.multidimensional.Models2Group3.regionConcreteConversionObservations_proven,
    notes := "Tuple conversion and construction preserve exact target and field arguments, result rank/type checks, errors, and state. The original machine-sized tuple condition is unchanged." }

]

end JuliaLean.Proofs.base.multidimensional
namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] regionConcreteObservationError

@[simp] private theorem concrete_throw_run {E S A : Type} (error : Error) (state : S) :
    (throw error : RegionConcreteM E S A) state = some (.error (.inl error), state) := rfl

private theorem concreteState_one {S Event : Type} (s0 s1 : S) (event : Event) :
    RegionConversionStateThread s0 s1 [(s0,s1,event)] := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro record h; injection h with h; subst h; rfl
  · intro i left right hl hr; cases i with | zero => cases hr | succ i => cases hl
  · intro record h; injection h with h; subst h; rfl
private theorem concreteState_two {S Event : Type} (s0 s1 s2 : S) (e1 e2 : Event) :
    RegionConversionStateThread s0 s2 [(s0,s1,e1),(s1,s2,e2)] := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro record h; injection h with h; subst h; rfl
  · intro i left right hl hr
    cases i with
    | zero => injection hl with hl; injection hr with hr; subst hl hr; rfl
    | succ i => cases i with | zero => cases hr | succ i => cases hl
  · intro record h; injection h with h; subst h; rfl

theorem regionConcreteConversionObservations_proven : RegionConcreteConversionObservations := by
  intro E S Tag C Converted Value Other inst
  letI := inst
  intro ops target fields initial hbound
  have hlen : (JInt.wrap .i64 (fields.length : Int)).val = (fields.length : Int) := by
    change wrapInt .i64 (fields.length : Int) = (fields.length : Int)
    apply wrapInt_of_inRange
    exact ⟨by simp [IntTy.min, IntTy.signed, IntTy.bits], hbound⟩
  unfold regionConvertConcrete observeRegionConcreteOps observeRegionConcreteAction
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
  cases h1 : ops.convertTuple target fields initial with
  | none => simp [h1]
  | some pair =>
    rcases pair with ⟨reply,middle⟩
    cases reply with
    | error error => simp [h1, RegionConversionStateThread, Pure.pure, StateT.pure, concreteState_one]
    | ok converted =>
      simp only [h1, List.nil_append, StateT.bind, ExceptT.bindCont, Option.bind]
      cases h2 : ops.construct converted middle with
      | none => simp [h2]
      | some pair =>
        rcases pair with ⟨reply,final⟩
        cases reply with
        | error error => simp [h2, concreteState_two, Pure.pure, StateT.pure]
        | ok constructed =>
          cases constructed with
          | other value =>
            simp [h2, concreteState_two, Pure.pure, StateT.pure]
          | region rank fieldType value =>
            have he : (rank == JInt.wrap .i64 (fields.length : Int)) = decide (rank.val = (fields.length : Int)) := by
              apply Bool.eq_iff_iff.mpr
              simp only [beq_iff_eq, decide_eq_true_eq, Subtype.ext_iff, hlen]
            by_cases hr : rank.val = (fields.length : Int) <;>
              by_cases ht : fieldType = target <;>
              simp [h2, he, hlen, hr, ht, concreteState_two, Pure.pure, StateT.pure]
end JuliaLean.Proofs.base.multidimensional.Models2Group3
