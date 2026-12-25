import JuliaLean.Proofs.base.multidimensional.region_conversion

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

abbrev AtomicObservationM (E S : Type) := ExceptT (Sum Error E) (StateT S Option)

local instance atomicObservationError {E S : Type} : MonadExceptOf Error (AtomicObservationM E S) where
  throw error := ExceptT.mk fun state => some (.error (.inl error), state)
  tryCatch action handler := ExceptT.mk fun state =>
    match action.run state with
    | none => none
    | some (.ok value, state') => some (.ok value, state')
    | some (.error (.inl error), state') => (handler error).run state'
    | some (.error error, state') => some (.error error, state')

inductive AtomicPrimitiveArguments (Memory Pointer Element Value Expected Operation : Type) where
  | get (reference : JuliaLean.base.genericmemory.GenericMemoryRef Memory Pointer)
      (order : JuliaLean.base.genericmemory.MemoryOrder) (bounds : Bool)
  | set (reference : JuliaLean.base.genericmemory.GenericMemoryRef Memory Pointer) (value : Element)
      (order : JuliaLean.base.genericmemory.MemoryOrder) (bounds : Bool)
  | once (reference : JuliaLean.base.genericmemory.GenericMemoryRef Memory Pointer) (value : Element)
      (success failure : JuliaLean.base.genericmemory.MemoryOrder) (bounds : Bool)
  | modify (reference : JuliaLean.base.genericmemory.GenericMemoryRef Memory Pointer)
      (operation : Operation) (value : Value) (order : JuliaLean.base.genericmemory.MemoryOrder) (bounds : Bool)
  | swap (reference : JuliaLean.base.genericmemory.GenericMemoryRef Memory Pointer) (value : Element)
      (order : JuliaLean.base.genericmemory.MemoryOrder) (bounds : Bool)
  | replace (reference : JuliaLean.base.genericmemory.GenericMemoryRef Memory Pointer)
      (expected : Expected) (desired : Element) (success failure : JuliaLean.base.genericmemory.MemoryOrder) (bounds : Bool)

inductive AtomicWrapperEvent (E Memory Pointer Element Value Expected Operation Output B P C O : Type) where
  | length (memory : Memory) (result : Except (Sum Error E) I64)
  | reference (memory : Memory) (index : I64)
      (result : Except (Sum Error E) (JuliaLean.base.genericmemory.GenericMemoryRef Memory Pointer))
  | convert (value : Value) (result : Except (Sum Error E) Element)
  | primitive (arguments : AtomicPrimitiveArguments Memory Pointer Element Value Expected Operation)
      (result : Except (Sum Error E) Output)
  | bigSize (reference : B) (result : Except (Sum Error E) (JInt .i32))
  | bigData (reference : B) (result : Except (Sum Error E) P)
  | bigLimb (pointer : P) (result : Except (Sum Error E) (JInt .u64))
  | mixed (memory : Memory) (indices : List (Models1Group6.MixedIndex B C))
      (result : Except (Sum Error E) (Sum CI O))
  | integers (memory : Memory) (indices : List (Models1Group6.MixedInteger B C))
      (result : Except (Sum Error E) (Sum CI O))
  | construct (argument : O) (result : Except (Sum Error E) (AtomicWrapperIndex O))
  | linearize (memory : Memory) (argument : O) (result : Except (Sum Error E) (AtomicWrapperIndex O))
  | other (bounds : Bool) (memory : Memory) (request : Models1Group6.AtomicRequest Value Expected Operation)
      (argument : O) (result : Except (Sum Error E) Output)

def observeAtomicAction {E S Event A : Type} (action : AtomicObservationM E S A)
    (event : Except (Sum Error E) A → Event) : AtomicObservationM E (S × List (S × S × Event)) A :=
  ExceptT.mk fun (state, events) =>
    match action.run state with
    | none => none
    | some (result, state') => some (result, (state', events ++ [(state, state', event result)]))

def observeAtomicOps {E S Memory Pointer Element Value Expected Operation Output B P C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) Memory Pointer Element Value Expected Operation Output B P C O) :
    AtomicWrapperOps
      (AtomicObservationM E (S × List (S × S × AtomicWrapperEvent E Memory Pointer Element Value Expected Operation Output B P C O)))
      Memory Pointer Element Value Expected Operation Output B P C O where
  scalar := {
    readLengthField := fun memory => observeAtomicAction (ops.scalar.readLengthField memory) (.length memory)
    memoryrefAt := fun memory index => observeAtomicAction (ops.scalar.memoryrefAt memory index) (.reference memory index)
    castElement := ops.scalar.castElement
    convertElement := fun value => observeAtomicAction (ops.scalar.convertElement value) (.convert value)
    memoryrefGet := fun reference order bounds =>
      observeAtomicAction (ops.scalar.memoryrefGet reference order bounds) (.primitive (.get reference order bounds))
    memoryrefSet := fun reference value order bounds =>
      observeAtomicAction (ops.scalar.memoryrefSet reference value order bounds) (.primitive (.set reference value order bounds))
    memoryrefSetOnce := fun reference value success failure bounds =>
      observeAtomicAction (ops.scalar.memoryrefSetOnce reference value success failure bounds)
        (.primitive (.once reference value success failure bounds))
    memoryrefModify := fun reference operation value order bounds =>
      observeAtomicAction (ops.scalar.memoryrefModify reference operation value order bounds)
        (.primitive (.modify reference operation value order bounds))
    memoryrefSwap := fun reference value order bounds =>
      observeAtomicAction (ops.scalar.memoryrefSwap reference value order bounds)
        (.primitive (.swap reference value order bounds))
    memoryrefReplace := fun reference expected desired success failure bounds =>
      observeAtomicAction (ops.scalar.memoryrefReplace reference expected desired success failure bounds)
        (.primitive (.replace reference expected desired success failure bounds)) }
  bigReads := {
    readSize := fun reference => observeAtomicAction (ops.bigReads.readSize reference) (.bigSize reference)
    readData := fun reference => observeAtomicAction (ops.bigReads.readData reference) (.bigData reference)
    loadLimb := fun pointer => observeAtomicAction (ops.bigReads.loadLimb pointer) (.bigLimb pointer) }
  mixedToIndices := fun memory indices => observeAtomicAction (ops.mixedToIndices memory indices) (.mixed memory indices)
  integerToIndices := fun memory indices => observeAtomicAction (ops.integerToIndices memory indices) (.integers memory indices)
  constructOther := fun argument => observeAtomicAction (ops.constructOther argument) (.construct argument)
  linearizeOther := fun memory argument => observeAtomicAction (ops.linearizeOther memory argument) (.linearize memory argument)
  callOther := fun bounds memory request argument =>
    observeAtomicAction (ops.callOther bounds memory request argument) (.other bounds memory request argument)

inductive AtomicWrapperEntry (B C : Type) where
  | mixed (indices : List (Models1Group6.MixedIndex B C))
  | integers (indices : List (Models1Group6.MixedInteger B C))
  | cartesian (coordinates : CI)

def AtomicWrapperConstructible {B C : Type} : AtomicWrapperEntry B C → Prop
  | .integers indices => (indices.length : Int) ≤ IntTy.max .i64
  | .cartesian coordinates => (coordinates.length : Int) ≤ IntTy.max .i64
  | .mixed indices => (indices.length : Int) ≤ IntTy.max .i64 ∧
      ∀ coordinates, Models1Group6.MixedIndex.cartesian coordinates ∈ indices →
        (coordinates.length : Int) ≤ IntTy.max .i64

def runAtomicWrapper {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {Memory Pointer Element Value Expected Operation Output B P C O : Type}
    (entry : AtomicWrapperEntry B C)
    (ops : AtomicWrapperOps m Memory Pointer Element Value Expected Operation Output B P C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : Memory)
    (request : Models1Group6.AtomicRequest Value Expected Operation) : m Output :=
  match entry with
  | .mixed indices => JuliaLean.base.multidimensional.Models2Group3.atomicMixed ops memoryType bounds memory request indices
  | .integers indices => atomicIntegers ops memoryType bounds memory request indices
  | .cartesian coordinates => atomicCartesian ops.scalar memoryType bounds memory request coordinates

def atomicWrapperEventError {E M P El V Ex Op Out B BP C O : Type} :
    AtomicWrapperEvent E M P El V Ex Op Out B BP C O → Option (Sum Error E)
  | .length _ (.error error) | .reference _ _ (.error error) | .convert _ (.error error)
  | .primitive _ (.error error) | .bigSize _ (.error error) | .bigData _ (.error error)
  | .bigLimb _ (.error error) | .mixed _ _ (.error error) | .integers _ _ (.error error)
  | .construct _ (.error error) | .linearize _ _ (.error error) | .other _ _ _ _ (.error error) => some error
  | _ => none

def atomicWrapperReturn {E M P El V Ex Op Out B BP C O : Type} :
    AtomicWrapperEvent E M P El V Ex Op Out B BP C O → Option (Except (Sum Error E) Out)
  | .primitive _ result | .other _ _ _ _ result => some result
  | _ => none

def atomicWrapperReferences {E M P El V Ex Op Out B BP C O : Type}
    (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)) :=
  events.filterMap fun event => match event with
    | .reference memory index result => some (memory, index, result)
    | _ => none

def atomicWrapperConversions {E M P El V Ex Op Out B BP C O : Type}
    (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)) :=
  events.filterMap fun event => match event with | .convert value result => some (value, result) | _ => none

/-- Each stored element comes from either the primitive isa cast or the
actual completed conversion of the requested value, after memoryref creation. -/
def AtomicElementOrigin {E M P El V Ex Op Out B BP C O : Type}
    (cast : V → Option El) (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (original : V) (stored : El) : Prop :=
  cast original = some stored ∨
    (cast original = none ∧ .convert original (.ok stored) ∈ events)

/-- Only these scalar requests perform element conversion. -/
def atomicRequestedConversion {V Ex Op : Type} : Models1Group6.AtomicRequest V Ex Op → Option V
  | .set _ value | .setOnce _ _ value | .swap _ value => some value
  | .replace _ _ _ desired => some desired
  | .get _ | .modify _ _ _ => none

/-- Exact request/operand preservation for all six scalar atomic callees.
Replace leaves expected unconverted; modify leaves its value unconverted. -/
def AtomicPrimitiveCoherent {E M P El V Ex Op Out B BP C O : Type}
    (cast : V → Option El) (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op)
    (actual : AtomicPrimitiveArguments M P El V Ex Op) : Prop :=
  ∃ index reference,
    .reference memory index (.ok reference) ∈ events ∧
    match request, actual with
    | .get order, .get ref ord check => ref = reference ∧ ord = order ∧ check = bounds ∧ atomicWrapperConversions events = []
    | .set order value, .set ref stored ord check =>
        ref = reference ∧ ord = order ∧ check = bounds ∧ AtomicElementOrigin cast events value stored
    | .setOnce success failure value, .once ref stored succ fail check =>
        ref = reference ∧ succ = success ∧ fail = failure ∧ check = bounds ∧ AtomicElementOrigin cast events value stored
    | .modify order operation value, .modify ref op raw ord check =>
        ref = reference ∧ op = operation ∧ raw = value ∧ ord = order ∧ check = bounds ∧ atomicWrapperConversions events = []
    | .swap order value, .swap ref stored ord check =>
        ref = reference ∧ ord = order ∧ check = bounds ∧ AtomicElementOrigin cast events value stored
    | .replace success failure expected desired, .replace ref exp stored succ fail check =>
        ref = reference ∧ exp = expected ∧ succ = success ∧ fail = failure ∧ check = bounds ∧ AtomicElementOrigin cast events desired stored
    | _, _ => False

/-- Full generated-family observation contract. Every request, memory kind,
address-space/type descriptor, order Symbol, value/operator, index variant,
custom callee, primitive failure, shared state and divergence is quantified.
Only actual tuple constructibility constrains inputs; aggregate output/call
arity is not artificially bounded beyond the inherited tuple abstraction.
Source: base/multidimensional.jl:722-753; base/genericmemory.jl:416-490. -/
def AtomicWrapperObservations : Prop :=
  ∀ (E S M P El V Ex Op Out B BP C O : Type)
    (entry : AtomicWrapperEntry B C)
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (initial : S),
    AtomicWrapperConstructible entry →
    let observed := (runAtomicWrapper entry (observeAtomicOps ops) memoryType bounds memory request).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) =
      (runAtomicWrapper entry ops memoryType bounds memory request).run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map fun record => record.2.2
        RegionConversionStateThread initial final records ∧
        (atomicWrapperReferences events).length ≤ 1 ∧
        (atomicWrapperConversions events).length ≤ 1 ∧
        (∀ value, result = .ok value → ∃ event ∈ events, atomicWrapperReturn event = some (.ok value)) ∧
        (∀ i event, events[i]? = some event →
          (∀ error, atomicWrapperEventError event = some error → i + 1 = events.length ∧ result = .error error) ∧
          (∀ reply, atomicWrapperReturn event = some reply → i + 1 = events.length ∧ result = reply) ∧
          match event with
          | .length actual _ | .reference actual _ _ => actual = memory
          | .convert value _ =>
              atomicRequestedConversion request = some value ∧ ops.scalar.castElement value = none ∧
              ∃ index reference j, j < i ∧ events[j]? = some (.reference memory index (.ok reference))
          | .primitive args _ => AtomicPrimitiveCoherent ops.scalar.castElement events bounds memory request args
          | .mixed actual indices _ => actual = memory ∧ entry = .mixed indices ∧ i = 0 ∧
              ∃ custom, Models1Group6.MixedIndex.integer (.custom custom) ∈ indices
          | .integers actual indices _ => actual = memory ∧ entry = .integers indices ∧ i = 0 ∧
              ∃ custom, Models1Group6.MixedInteger.custom custom ∈ indices
          | .construct argument _ =>
              ∃ indices, events[i - 1]? = some (.mixed memory indices (.ok (.inr argument)))
          | .linearize actual argument _ => actual = memory ∧
              ∃ indices, events[i - 1]? = some (.integers memory indices (.ok (.inr argument)))
          | .other check actual selected argument _ =>
              check = bounds ∧ actual = memory ∧ selected = request ∧
              (∃ prior, .construct prior (.ok (.other argument)) ∈ events) ∨
              (check = bounds ∧ actual = memory ∧ selected = request ∧
                ∃ prior, .linearize memory prior (.ok (.other argument)) ∈ events)
          | .bigSize _ _ | .bigData _ _ | .bigLimb _ _ => True)

/-- The concrete GenericMemory vector linearization is independent of all
trailing coordinates and their magnitudes: a nonempty CartesianIndex chooses
its first coordinate; rank zero reads the length field and then chooses one.
There are no BigInt/custom-index/constructor effects on this concrete path.
All six scalar operations still satisfy the full observation contract above.
Source: base/multidimensional.jl:739-751; base/abstractarray.jl:1398-1400. -/
def AtomicCartesianLinearizationCorrect : Prop :=
  ∀ (E S M P El V Ex Op Out B BP C O : Type)
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (coordinates : CI) (initial : S),
    (coordinates.length : Int) ≤ IntTy.max .i64 →
    match (atomicCartesian (observeAtomicOps ops).scalar memoryType bounds memory request coordinates).run (initial, []) with
    | none => True
    | some (_, (_, records)) =>
        let events := records.map fun record => record.2.2
        (∀ actual index reply, .reference actual index reply ∈ events →
          actual = memory ∧ index.val = (match coordinates with | [] => 1 | first :: _ => first.val)) ∧
        (∀ (i : Nat) (event : AtomicWrapperEvent E M P El V Ex Op Out B BP C O), events[i]? = some event → match event with
          | .length actual _ => coordinates = [] ∧ actual = memory ∧ i = 0
          | .reference _ _ _ =>
              (coordinates = [] → ∃ length, events[0]? = some (.length memory (.ok length)))
          | .convert _ _ | .primitive _ _ => True
          | _ => False)

private def AtomicErases {E S Event A : Type}
    (observed : AtomicObservationM E (S × List (S × S × Event)) A)
    (actual : AtomicObservationM E S A) : Prop :=
  ∀ state past, ((observed.run (state, past)).map fun (reply, (final, _)) => (reply, final)) =
    actual.run state

private theorem atomicBindRun {E S A B : Type}
    (action : AtomicObservationM E S A) (next : A → AtomicObservationM E S B) (state : S) :
    (action >>= next).run state = match action.run state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => (next value).run final := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind]
  cases action state with
  | none => rfl
  | some pair => obtain ⟨reply, final⟩ := pair; cases reply <;> rfl

private theorem atomicEraseBind {E S Event A B : Type}
    {observed : AtomicObservationM E (S × List (S × S × Event)) A}
    {actual : AtomicObservationM E S A}
    {observedNext : A → AtomicObservationM E (S × List (S × S × Event)) B}
    {actualNext : A → AtomicObservationM E S B}
    (first : AtomicErases observed actual)
    (next : ∀ value, AtomicErases (observedNext value) (actualNext value)) :
    AtomicErases (observed >>= observedNext) (actual >>= actualNext) := by
  intro state past
  rw [atomicBindRun, atomicBindRun, ← first state past]
  cases run : observed.run (state, past) with
  | none => rfl
  | some pair =>
      obtain ⟨reply, world, records⟩ := pair
      cases reply with
      | error _ => rfl
      | ok value => exact next value world records

private theorem atomicEraseObserve {E S Event A : Type}
    (action : AtomicObservationM E S A) (event : Except (Sum Error E) A → Event) :
    AtomicErases (observeAtomicAction action event) action := by
  intro state past
  unfold observeAtomicAction
  simp only [ExceptT.run_mk]
  cases action.run state with
  | none => rfl
  | some pair => rcases pair with ⟨reply, final⟩; rfl

private theorem atomicEraseScalar {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op) (index : I64) :
    AtomicErases
      (Models1Group6.atomicScalarClosed (observeAtomicOps ops).scalar bounds memory request index)
      (Models1Group6.atomicScalarClosed ops.scalar bounds memory request index) := by
  cases request <;>
    simp only [Models1Group6.atomicScalarClosed, JuliaLean.base.genericmemory.getindexAtomic,
      JuliaLean.base.genericmemory.setindexAtomic, JuliaLean.base.genericmemory.setindexonceAtomic,
      JuliaLean.base.genericmemory.modifyindexAtomic, JuliaLean.base.genericmemory.swapindexAtomic,
      JuliaLean.base.genericmemory.replaceindexAtomic, observeAtomicOps] <;>
    apply atomicEraseBind <;>
    first
    | exact atomicEraseObserve _ _
    | intro reference
      first
      | exact atomicEraseObserve _ _
      | split <;> simp_all only [pure_bind]
        · exact atomicEraseObserve _ _
        · apply atomicEraseBind
          · exact atomicEraseObserve _ _
          · intro stored
            exact atomicEraseObserve _ _

private theorem atomicEraseCartesian {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType)
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op)
    (coordinates : CI) :
    AtomicErases
      (atomicCartesian (observeAtomicOps ops).scalar memoryType bounds memory request coordinates)
      (atomicCartesian ops.scalar memoryType bounds memory request coordinates) := by
  cases coordinates with
  | nil =>
      simp only [Models2Group3.atomicCartesian, cartesianToTuple, Models1Group6.atomicNativeIntegersFields,
        JuliaLean.base.indices.to_indices_A_Tuple0, JuliaLean.base.genericmemory.indexStyle,
        Models1Group6.atomicEmptyLinearIndex, JuliaLean.base.indices.first_LinearIndices_1,
        JuliaLean.base.range.unchecked_oneto, JuliaLean.base.range.length_OneTo_bigints,
        JuliaLean.base.range.first_OneTo, bind_assoc, pure_bind]
      apply atomicEraseBind
      · exact atomicEraseObserve _ _
      · intro _
        exact atomicEraseScalar ops bounds memory request _
  | cons coordinate tail =>
      cases tail with
      | nil => exact atomicEraseScalar ops bounds memory request coordinate
      | cons next rest =>
          simpa only [Models2Group3.atomicCartesian, cartesianToTuple, Models1Group6.atomicNativeIntegersFields,
            JuliaLean.base.indices.to_indices_A_Ints, JuliaLean.base.genericmemory.indexStyle,
            JuliaLean.base.abstractarray.toLinearVector, pure_bind] using
            atomicEraseScalar ops bounds memory request coordinate

private theorem atomicEraseInvoke {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType)
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op)
    (index : AtomicWrapperIndex O) :
    AtomicErases (atomicInvokeIndex (observeAtomicOps ops) memoryType bounds memory request index)
      (atomicInvokeIndex ops memoryType bounds memory request index) := by
  cases index with
  | integer coordinate => exact atomicEraseScalar ops bounds memory request coordinate
  | cartesian coordinates => exact atomicEraseCartesian ops memoryType bounds memory request coordinates
  | other value => exact atomicEraseObserve (ops.callOther bounds memory request value) _

private theorem atomicConstructNative_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadExceptOf Error m] {B P : Type} (reads : Models1Group6.BigIntegerReads m B P)
    (coordinates : CI) : atomicConstructNative reads coordinates = pure coordinates := by
  let args := coordinates.map (fun x => (.bits .i64 x : Models1Group6.MixedInteger B Empty))
  let ops : ConstructorOps m B P Empty Empty := {
    bigReads := reads
    customConvert := fun impossible => nomatch impossible
  }
  have noCustom : hasCustomInteger args = false := by
    induction coordinates with
    | nil => rfl
    | cons coordinate rest ih =>
        simpa only [args, List.map_cons, hasCustomInteger, List.any_cons, Bool.false_or] using ih
  have converted : args.mapM (convertCoordinate ops) =
      pure (coordinates.map (Sum.inl : I64 → Sum I64 Empty)) := by
    clear noCustom
    induction coordinates with
    | nil => rfl
    | cons coordinate rest ih =>
        simp only [args, List.map_cons, List.mapM_cons, convertCoordinate, pure_bind]
        rw [show (rest.map (fun x => (.bits .i64 x : Models1Group6.MixedInteger B Empty))).mapM
          (convertCoordinate ops) = _ from ih, pure_bind]
  have projected : nativeFields (coordinates.map (Sum.inl : I64 → Sum I64 Empty)) =
      some coordinates := by
    clear noCustom converted
    induction coordinates with
    | nil => rfl
    | cons coordinate rest ih => simp only [List.map_cons, nativeFields, ih, Option.map_some]
  unfold atomicConstructNative
  change (do
    match ← constructorTuple ops args with
    | .inl value => pure value
    | .inr impossible => nomatch impossible) = pure coordinates
  simp only [constructorTuple, constructorInner, noCustom, Bool.false_eq_true, if_false,
    converted, pure_bind, args, List.length_map, bne_self_eq_false, projected]

private theorem atomicEraseMixedFrom {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (indices : List (Models1Group6.MixedIndex B C))
    (conversion : AtomicErases (atomicMixedIndices (observeAtomicOps ops) memory indices)
      (atomicMixedIndices ops memory indices)) :
    AtomicErases (Models2Group3.atomicMixed (observeAtomicOps ops) memoryType bounds memory request indices)
      (Models2Group3.atomicMixed ops memoryType bounds memory request indices) := by
  unfold Models2Group3.atomicMixed
  apply atomicEraseBind conversion
  intro converted
  cases converted with
  | inl coordinates =>
      simp only [atomicConstructNative_eq, pure_bind]
      exact atomicEraseInvoke ops memoryType bounds memory request (.cartesian coordinates)
  | inr other =>
      apply atomicEraseBind
      · exact atomicEraseObserve _ _
      · exact atomicEraseInvoke ops memoryType bounds memory request

private theorem atomicEraseIntegersFrom {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (indices : List (Models1Group6.MixedInteger B C))
    (conversion : AtomicErases (atomicIntegerIndices (observeAtomicOps ops) memory indices)
      (atomicIntegerIndices ops memory indices)) :
    AtomicErases (atomicIntegers (observeAtomicOps ops) memoryType bounds memory request indices)
      (atomicIntegers ops memoryType bounds memory request indices) := by
  simp only [Models2Group3.atomicIntegers, JuliaLean.base.genericmemory.indexStyle]
  apply atomicEraseBind conversion
  intro converted
  rcases converted with coordinates | other
  · cases coordinates with
    | nil =>
        simp only [Models1Group6.atomicEmptyLinearIndex, JuliaLean.base.indices.first_LinearIndices_1,
          JuliaLean.base.range.unchecked_oneto, JuliaLean.base.range.length_OneTo_bigints,
          JuliaLean.base.range.first_OneTo, bind_assoc, pure_bind]
        apply atomicEraseBind
        · exact atomicEraseObserve _ _
        · intro _
          exact atomicEraseInvoke ops memoryType bounds memory request _
    | cons first rest =>
        simp only [pure_bind]
        exact atomicEraseInvoke ops memoryType bounds memory request _
  · apply atomicEraseBind
    · exact atomicEraseObserve _ _
    · exact atomicEraseInvoke ops memoryType bounds memory request

private theorem atomicErasePure {E S Event A : Type} (value : A) :
    AtomicErases (E := E) (S := S) (Event := Event) (pure value) (pure value) :=
  fun _ _ => rfl

private theorem atomicEraseThrow {E S Event A : Type} (error : Error) :
    AtomicErases (E := E) (S := S) (Event := Event) (A := A)
      (throwThe Error error) (throwThe Error error) :=
  fun _ _ => rfl

private theorem atomicThrowBind {E S A B : Type} (error : Error)
    (next : A → AtomicObservationM E S B) :
    ((throwThe Error error : AtomicObservationM E S A) >>= next) = throwThe Error error := rfl

private theorem atomicEraseBigInteger {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (reference : B) :
    AtomicErases (Models1Group6.bigIntegerToInt64 (observeAtomicOps ops).bigReads reference)
      (Models1Group6.bigIntegerToInt64 ops.bigReads reference) := by
  have remainder : AtomicErases
      (Models1Group6.bigIntegerRemainder64 (observeAtomicOps ops).bigReads reference)
      (Models1Group6.bigIntegerRemainder64 ops.bigReads reference) := by
    simp only [Models1Group6.bigIntegerRemainder64, Models1Group6.bigIntegerIsZero,
      observeAtomicOps, bind_assoc, pure_bind]
    apply atomicEraseBind (atomicEraseObserve _ _)
    intro size
    split
    · exact atomicErasePure _
    · apply atomicEraseBind (atomicEraseObserve _ _)
      intro pointer
      apply atomicEraseBind (atomicEraseObserve _ _)
      intro limb
      apply atomicEraseBind (atomicEraseObserve _ _)
      intro sign
      exact atomicErasePure _
  simp only [Models1Group6.bigIntegerToInt64, Models1Group6.bigIntegerIsPositive, bind_assoc, pure_bind]
  apply atomicEraseBind (atomicEraseObserve _ _)
  intro size
  split
  · exact atomicEraseThrow _
  · apply atomicEraseBind remainder
    intro value
    apply atomicEraseBind (atomicEraseObserve _ _)
    intro sign
    split
    · exact atomicEraseThrow _
    · exact atomicErasePure _

private theorem atomicEraseNativeIndices {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memory : M) (indices : List (Models1Group6.MixedIndex B Empty)) :
    AtomicErases (atomicNativeToIndices (observeAtomicOps ops).bigReads memory indices)
      (atomicNativeToIndices ops.bigReads memory indices) := by
  let observer : Models1Group6.MixedIndexRuntime _ M B BP Empty I64 :=
    { encodeInt := id, bigInteger := (observeAtomicOps ops).bigReads
      customInteger := (fun impossible => nomatch impossible), extension := fun _ _ => none }
  let actual : Models1Group6.MixedIndexRuntime _ M B BP Empty I64 :=
    { encodeInt := id, bigInteger := ops.bigReads
      customInteger := (fun impossible => nomatch impossible), extension := fun _ _ => none }
  let array := Models1Group6.MixedArray.other memory
  have index (input : Models1Group6.MixedInteger B Empty) :
      AtomicErases (Models1Group6.toIndexMixedClosed observer array input)
        (Models1Group6.toIndexMixedClosed actual array input) := by
    cases input with
    | custom value => exact value.elim
    | bits ty value =>
        simp only [Models1Group6.toIndexMixedClosed, observer, actual, array, id_eq]
        unfold Models1Group6.liftMixedIndexResult
        cases JuliaLean.base.indices.to_index value <;> simp only [pure_bind]
        all_goals first | exact atomicErasePure _ | exact atomicEraseThrow _ |
          exact atomicEraseBind (atomicEraseThrow _) (fun _ => atomicErasePure _)
    | bool value =>
        simp only [Models1Group6.toIndexMixedClosed, observer, actual, id_eq]
        unfold Models1Group6.liftMixedIndexResult
        cases JuliaLean.base.indices.to_index_Bool value <;> simp only [pure_bind]
        all_goals first | exact atomicErasePure _ | exact atomicEraseThrow _ |
          exact atomicEraseBind (atomicEraseThrow _) (fun _ => atomicErasePure _)
    | big reference =>
        simp only [Models1Group6.toIndexMixedClosed, observer, actual, id_eq,
          JuliaLean.base.indices.to_index_Integer, bind_assoc, pure_bind]
        exact atomicEraseBind (atomicEraseBigInteger ops reference) (fun value => atomicErasePure value)
  have coordinates (values : CI) :
      AtomicErases (values.mapM fun value => Models1Group6.toIndexMixedClosed observer array (.bits .i64 value))
        (values.mapM fun value => Models1Group6.toIndexMixedClosed actual array (.bits .i64 value)) := by
    induction values with
    | nil => exact atomicErasePure []
    | cons value tail ih =>
        simp only [List.mapM_cons]
        exact atomicEraseBind (index (.bits .i64 value))
          (fun head => atomicEraseBind ih (fun rest => atomicErasePure (head :: rest)))
  have recurse (axes : List Unit) :
      AtomicErases (Models1Group6.toIndicesMixedAux observer array axes indices)
        (Models1Group6.toIndicesMixedAux actual array axes indices) := by
    induction indices generalizing axes with
    | nil =>
        rw [Models1Group6.toIndicesMixedAux.eq_def, Models1Group6.toIndicesMixedAux.eq_def]
        exact atomicErasePure _
    | cons selector tail ih =>
        cases selector with
        | integer input =>
            rw [Models1Group6.toIndicesMixedAux.eq_def, Models1Group6.toIndicesMixedAux.eq_def]
            exact atomicEraseBind (index input)
              (fun head => atomicEraseBind (ih axes.tail) (fun rest => atomicErasePure (head :: rest)))
        | cartesian fields =>
            rw [Models1Group6.toIndicesMixedAux.eq_def, Models1Group6.toIndicesMixedAux.eq_def]
            exact atomicEraseBind (coordinates fields)
              (fun head => atomicEraseBind (ih _) (fun rest => atomicErasePure (head ++ rest)))
  unfold atomicNativeToIndices
  change AtomicErases (Models1Group6.toIndicesMixedDispatch observer array indices)
    (Models1Group6.toIndicesMixedDispatch actual array indices)
  cases indices with
  | nil => exact atomicErasePure _
  | cons head tail =>
      simp only [Models1Group6.toIndicesMixedDispatch]
      split
      · exact atomicErasePure _
      · exact recurse []

theorem atomicWrapperOutcomePreserved {E S M P El V Ex Op Out B BP C O : Type}
    (entry : AtomicWrapperEntry B C)
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (initial : S) :
    ((runAtomicWrapper entry (observeAtomicOps ops) memoryType bounds memory request).run
      (initial, [])).map (fun (reply, (final, _)) => (reply, final)) =
      (runAtomicWrapper entry ops memoryType bounds memory request).run initial := by
  have preserves : AtomicErases
      (runAtomicWrapper entry (observeAtomicOps ops) memoryType bounds memory request)
      (runAtomicWrapper entry ops memoryType bounds memory request) := by
    cases entry with
    | cartesian coordinates => exact atomicEraseCartesian ops memoryType bounds memory request coordinates
    | mixed indices =>
        apply atomicEraseMixedFrom
        unfold atomicMixedIndices
        cases indices.mapM atomicNativeMixed with
        | none => exact atomicEraseObserve _ _
        | some native =>
            exact atomicEraseBind (atomicEraseNativeIndices ops memory native)
              (fun fields => atomicErasePure (Sum.inl fields : Sum CI O))
    | integers indices =>
        apply atomicEraseIntegersFrom
        unfold atomicIntegerIndices
        cases indices.mapM atomicNativeInteger with
        | none => exact atomicEraseObserve _ _
        | some native =>
            exact atomicEraseBind
              (atomicEraseNativeIndices ops memory (native.map Models1Group6.MixedIndex.integer))
              (fun fields => atomicErasePure (Sum.inl fields : Sum CI O))
  exact preserves initial []

private inductive AtomicStateChain {S Event : Type} :
    S → S → List (S × S × Event) → Prop where
  | nil (state : S) : AtomicStateChain state state []
  | cons (initial middle final : S) (event : Event) (tail : List (S × S × Event)) :
      AtomicStateChain middle final tail →
      AtomicStateChain initial final ((initial, middle, event) :: tail)

private theorem atomicStateChainAppend {S Event : Type} {initial middle final : S}
    {prior fresh : List (S × S × Event)}
    (before : AtomicStateChain initial middle prior)
    (after : AtomicStateChain middle final fresh) :
    AtomicStateChain initial final (prior ++ fresh) := by
  induction before with
  | nil _ => exact after
  | cons start next _ event tail _ ih => exact .cons start next final event _ (ih after)

private theorem atomicStateChainThread {S Event : Type} {initial final : S}
    {records : List (S × S × Event)} (chain : AtomicStateChain initial final records) :
    RegionConversionStateThread initial final records := by
  induction chain with
  | nil state => simp [RegionConversionStateThread]
  | cons start next final event tail chain ih =>
      refine ⟨(by intro impossible; cases impossible), ?_, ?_, ?_⟩
      · intro record found
        cases found
        rfl
      · intro i left right found later
        cases i with
        | zero =>
            cases found
            exact (ih.2.1 right later).symm
        | succ i => exact ih.2.2.1 i left right found later
      · intro record found
        cases tail with
        | nil =>
            cases found
            exact (ih.1 rfl).symm
        | cons head rest => exact ih.2.2.2 record found

private def AtomicRecords {E S Event A : Type}
    (action : AtomicObservationM E (S × List (S × S × Event)) A)
    (valid : List Event → Except (Sum Error E) A → Prop) : Prop :=
  ∀ initial past, match action.run (initial, past) with
    | none => True
    | some (reply, (final, records)) =>
        ∃ fresh, records = past ++ fresh ∧ AtomicStateChain initial final fresh ∧
          valid (fresh.map fun r => r.2.2) reply

private theorem atomicRecordsObserve {E S Event A : Type}
    (action : AtomicObservationM E S A) (event : Except (Sum Error E) A → Event) :
    AtomicRecords (observeAtomicAction action event) (fun events reply => events = [event reply]) := by
  intro initial past
  simp only [observeAtomicAction, ExceptT.run_mk]
  cases action.run initial with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final⟩ := pair
      exact ⟨[(initial, final, event reply)], rfl, .cons _ _ _ _ _ (.nil _), rfl⟩

private theorem atomicRecordsBind {E S Event A B : Type}
    {first : AtomicObservationM E (S × List (S × S × Event)) A}
    {next : A → AtomicObservationM E (S × List (S × S × Event)) B}
    {firstValid : List Event → Except (Sum Error E) A → Prop}
    {nextValid : A → List Event → Except (Sum Error E) B → Prop}
    {valid : List Event → Except (Sum Error E) B → Prop}
    (firstProof : AtomicRecords first firstValid)
    (nextProof : ∀ value, AtomicRecords (next value) (nextValid value))
    (errorCase : ∀ events error, firstValid events (.error error) → valid events (.error error))
    (successCase : ∀ firstEvents nextEvents v reply, firstValid firstEvents (.ok v) →
      nextValid v nextEvents reply → valid (firstEvents ++ nextEvents) reply) :
    AtomicRecords (first >>= next) valid := by
  intro initial past
  rw [atomicBindRun]
  have firstOutcome := firstProof initial past
  cases run : first.run (initial, past) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, middle, records⟩ := pair
      rw [run] at firstOutcome
      obtain ⟨prefixRecords, prefixEq, threaded, prefixValid⟩ := firstOutcome
      cases reply with
      | error error =>
          exact ⟨prefixRecords, prefixEq, threaded, errorCase _ _ prefixValid⟩
      | ok value =>
          dsimp only
          have nextOutcome := nextProof value middle records
          cases ran : (next value).run (middle, records) with
          | none => trivial
          | some nextPair =>
              obtain ⟨reply, final, allRecords⟩ := nextPair
              rw [ran] at nextOutcome
              obtain ⟨suffixRecords, suffixEq, nextThread, suffixValid⟩ := nextOutcome
              refine ⟨prefixRecords ++ suffixRecords, ?_, atomicStateChainAppend threaded nextThread, ?_⟩
              · rw [suffixEq, prefixEq, List.append_assoc]
              · rw [List.map_append]
                exact successCase _ _ _ _ prefixValid suffixValid

private theorem atomicRecordsWeaken {E S Event A : Type}
    {action : AtomicObservationM E (S × List (S × S × Event)) A}
    {premise conclusion : List Event → Except (Sum Error E) A → Prop}
    (recorded : AtomicRecords action premise)
    (implies : ∀ events reply, premise events reply → conclusion events reply) :
    AtomicRecords action conclusion := by
  intro initial past
  have proof := recorded initial past
  cases run : action.run (initial, past) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [run] at proof
      obtain ⟨fresh, assembly, state, valid⟩ := proof
      exact ⟨fresh, assembly, state, implies _ _ valid⟩

private def AtomicScalarTail {E M P El V Ex Op Out B BP C O : Type}
    (cast : V → Option El) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (index : I64)
    (reference : JuliaLean.base.genericmemory.GenericMemoryRef M P)
    (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (reply : Except (Sum Error E) Out) : Prop :=
  (∃ value error, atomicRequestedConversion request = some value ∧ cast value = none ∧
    events = [.convert value (.error error)] ∧ reply = .error error) ∨
  (∃ args,
    (events = [.primitive args reply] ∨
      ∃ value stored, atomicRequestedConversion request = some value ∧ cast value = none ∧
        events = [.convert value (.ok stored), .primitive args reply]) ∧
    AtomicPrimitiveCoherent cast (.reference memory index (.ok reference) :: events)
      bounds memory request args)

private def AtomicScalarTrace {E M P El V Ex Op Out B BP C O : Type}
    (cast : V → Option El) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (index : I64)
    (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (reply : Except (Sum Error E) Out) : Prop :=
  (∃ error, events = [.reference memory index (.error error)] ∧ reply = .error error) ∨
  (∃ reference tail, events = .reference memory index (.ok reference) :: tail ∧
    AtomicScalarTail cast bounds memory request index reference tail reply)

private theorem atomicRecordsReference {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    {bounds : Bool} {memory : M} {request : Models1Group6.AtomicRequest V Ex Op} {index : I64}
    (next : JuliaLean.base.genericmemory.GenericMemoryRef M P →
      AtomicObservationM E (S × List (S × S × AtomicWrapperEvent E M P El V Ex Op Out B BP C O)) Out)
    (proof : ∀ reference, AtomicRecords (next reference)
      (AtomicScalarTail ops.scalar.castElement bounds memory request index reference)) :
    AtomicRecords ((observeAtomicOps ops).scalar.memoryrefAt memory index >>= next)
      (AtomicScalarTrace ops.scalar.castElement bounds memory request index) := by
  apply atomicRecordsBind (atomicRecordsObserve _ (AtomicWrapperEvent.reference memory index)) proof
  · intro events error eq
    exact Or.inl ⟨error, eq, rfl⟩
  · intro firstEvents tail reference reply eq valid
    subst firstEvents
    exact Or.inr ⟨reference, tail, rfl, valid⟩

private theorem atomicRecordsScalar {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op) (index : I64) :
    AtomicRecords (Models1Group6.atomicScalarClosed (observeAtomicOps ops).scalar bounds memory request index)
      (AtomicScalarTrace ops.scalar.castElement bounds memory request index) := by
  cases request <;>
    simp only [Models1Group6.atomicScalarClosed, JuliaLean.base.genericmemory.getindexAtomic,
      JuliaLean.base.genericmemory.setindexAtomic, JuliaLean.base.genericmemory.setindexonceAtomic,
      JuliaLean.base.genericmemory.modifyindexAtomic, JuliaLean.base.genericmemory.swapindexAtomic,
      JuliaLean.base.genericmemory.replaceindexAtomic, observeAtomicOps] <;>
    apply atomicRecordsReference ops <;> intro reference
  all_goals
      first
      | apply atomicRecordsWeaken (atomicRecordsObserve _ _)
        intro events reply eq
        subst events
        refine Or.inr ⟨_, Or.inl rfl, index, reference, by simp, ?_⟩
        simp [atomicWrapperConversions]
      | split
        · rename_i stored cast
          simp only [pure_bind]
          apply atomicRecordsWeaken (atomicRecordsObserve _ _)
          intro events reply eq
          subst events
          refine Or.inr ⟨_, Or.inl rfl, index, reference, by simp, ?_⟩
          repeat first | exact Or.inl cast | rfl | apply And.intro
        · rename_i cast
          simp only [pure_bind]
          apply atomicRecordsBind (atomicRecordsObserve _ _) (fun _ => atomicRecordsObserve _ _)
          · intro events error eq
            subst events
            exact Or.inl ⟨_, error, rfl, cast, rfl, rfl⟩
          · intro earlier later stored reply converted primitive
            subst earlier
            subst later
            refine Or.inr ⟨_, Or.inr ⟨_, stored, rfl, cast, rfl⟩, index, reference, by simp, ?_⟩
            repeat first | exact Or.inr ⟨cast, by simp⟩ | rfl | apply And.intro

private def AtomicScalarEventsValid {E M P El V Ex Op Out B BP C O : Type}
    (cast : V → Option El) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op)
    (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (result : Except (Sum Error E) Out) : Prop :=
  (atomicWrapperReferences events).length ≤ 1 ∧
  (atomicWrapperConversions events).length ≤ 1 ∧
  (∀ value, result = .ok value → ∃ event ∈ events, atomicWrapperReturn event = some (.ok value)) ∧
  ∀ i event, events[i]? = some event →
    (∀ error, atomicWrapperEventError event = some error → i + 1 = events.length ∧ result = .error error) ∧
    (∀ reply, atomicWrapperReturn event = some reply → i + 1 = events.length ∧ result = reply) ∧
    match event with
    | .reference actual _ _ => actual = memory
    | .convert value _ =>
        atomicRequestedConversion request = some value ∧ cast value = none ∧
        ∃ index reference j, j < i ∧ events[j]? = some (.reference memory index (.ok reference))
    | .primitive args _ => AtomicPrimitiveCoherent cast events bounds memory request args
    | _ => False

private theorem atomicScalarEventsValid {E M P El V Ex Op Out B BP C O : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {index : I64}
    {events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)}
    {result : Except (Sum Error E) Out}
    (trace : AtomicScalarTrace cast bounds memory request index events result) :
    AtomicScalarEventsValid cast bounds memory request events result := by
  rcases trace with ⟨error, rfl, rfl⟩ | ⟨reference, tail, rfl, trace⟩
  · refine ⟨by simp [atomicWrapperReferences], by simp [atomicWrapperConversions], ?_, ?_⟩
    · intro _ impossible
      cases impossible
    · intro i event found
      cases i with
      | zero =>
          cases found
          simp [atomicWrapperEventError, atomicWrapperReturn]
      | succ i => simp at found
  · rcases trace with ⟨value, error, requested, absent, rfl, rfl⟩ |
      ⟨args, shape, coherent⟩
    · refine ⟨by simp [atomicWrapperReferences], by simp [atomicWrapperConversions], ?_, ?_⟩
      · intro _ impossible
        cases impossible
      · intro i event found
        cases i with
        | zero =>
            cases found
            simp [atomicWrapperEventError, atomicWrapperReturn]
        | succ i =>
            cases i with
            | zero =>
                cases found
                refine ⟨by simp [atomicWrapperEventError], by simp [atomicWrapperReturn], ?_⟩
                exact ⟨requested, absent, index, reference, 0, by decide, rfl⟩
            | succ i => simp at found
    · rcases shape with rfl | ⟨value, stored, requested, absent, rfl⟩
      all_goals
        refine ⟨by simp [atomicWrapperReferences], by simp [atomicWrapperConversions], ?_, ?_⟩
        · intro value returned
          refine ⟨.primitive args result, by simp, ?_⟩
          simp [atomicWrapperReturn, returned]
        · intro i event found
          cases i with
          | zero =>
              cases found
              simp [atomicWrapperEventError, atomicWrapperReturn]
          | succ i =>
              cases i with
              | zero =>
                  cases found
                  first
                  | refine ⟨?_, ?_, coherent⟩
                    · cases result <;> simp [atomicWrapperEventError]
                    · simp [atomicWrapperReturn]
                  | refine ⟨by simp [atomicWrapperEventError], by simp [atomicWrapperReturn], ?_⟩
                    exact ⟨requested, absent, index, reference, 0, by decide, rfl⟩
              | succ i =>
                  first
                  | solve | simp at found
                  | cases i with
                    | zero =>
                        cases found
                        refine ⟨?_, ?_, coherent⟩
                        · cases result <;> simp [atomicWrapperEventError]
                        · simp [atomicWrapperReturn]
                    | succ i => simp at found

private theorem atomicRecordsPure {E S Event A : Type} (value : A) :
    AtomicRecords (E := E) (S := S) (Event := Event) (pure value)
      (fun events reply => events = [] ∧ reply = .ok value) :=
  fun initial _ => ⟨[], by simp, .nil initial, rfl, rfl⟩

private theorem atomicRecordsThrow {E S Event A : Type} (error : Error) :
    AtomicRecords (E := E) (S := S) (Event := Event) (A := A) (throwThe Error error)
      (fun events reply => events = [] ∧ reply = .error (.inl error)) :=
  fun initial _ => ⟨[], by simp, .nil initial, rfl, rfl⟩

private def AtomicPrefix {E Event A : Type} (classify : Event → Prop)
    (eventError : Event → Option (Sum Error E))
    (events : List Event) (reply : Except (Sum Error E) A) : Prop :=
  (∀ event ∈ events, classify event) ∧
  (∀ i event, events[i]? = some event → ∀ error, eventError event = some error →
    i + 1 = events.length ∧ reply = .error error)

private theorem atomicPrefixBind {E S A B Event : Type}
    {classify : Event → Prop} {eventError : Event → Option (Sum Error E)}
    {action : AtomicObservationM E (S × List (S × S × Event)) A}
    {next : A → AtomicObservationM E (S × List (S × S × Event)) B}
    (first : AtomicRecords action (AtomicPrefix classify eventError))
    (continuation : ∀ value, AtomicRecords (next value) (AtomicPrefix classify eventError)) :
    AtomicRecords (action >>= next) (AtomicPrefix classify eventError) := by
  apply atomicRecordsBind first continuation
  · intro events error prior
    refine ⟨prior.1, ?_⟩
    intro i event found error' failed
    obtain ⟨last, same⟩ := prior.2 i event found error' failed
    cases Except.error.inj same
    exact ⟨last, rfl⟩
  · intro earlier later value reply prior after
    refine ⟨fun event member => (List.mem_append.mp member).elim
      (prior.1 event) (after.1 event), ?_⟩
    intro i event found error failed
    by_cases inside : i < earlier.length
    · rw [List.getElem?_append_left inside] at found
      cases (prior.2 i event found error failed).2
    · rw [List.getElem?_append_right (by omega)] at found
      obtain ⟨last, returned⟩ := after.2 (i - earlier.length) event found error failed
      exact ⟨by simp only [List.length_append]; omega, returned⟩

private theorem atomicPrefixObserve {E S Event A : Type}
    {classify : Event → Prop} {eventError : Event → Option (Sum Error E)}
    (action : AtomicObservationM E S A) (kind : Except (Sum Error E) A → Event)
    (tag : ∀ reply, classify (kind reply))
    (record : ∀ reply error, eventError (kind reply) = some error → reply = .error error) :
    AtomicRecords (observeAtomicAction action kind) (AtomicPrefix classify eventError) := by
  apply atomicRecordsWeaken (atomicRecordsObserve action kind)
  intro events reply eq
  subst events
  refine ⟨by simpa using tag reply, ?_⟩
  intro i event found error failed
  cases i with
  | zero => cases found; exact ⟨rfl, record reply error failed⟩
  | succ i => simp at found

private theorem atomicPrefixPure {E S Event A : Type} {classify : Event → Prop}
    {eventError : Event → Option (Sum Error E)} (value : A) :
    AtomicRecords (S := S) (pure value) (AtomicPrefix classify eventError) := by
  apply atomicRecordsWeaken (atomicRecordsPure value)
  rintro _ _ ⟨rfl, _⟩
  simp [AtomicPrefix]

private theorem atomicPrefixThrow {E S Event A : Type} {classify : Event → Prop}
    {eventError : Event → Option (Sum Error E)} (error : Error) :
    AtomicRecords (S := S) (A := A) (throwThe Error error) (AtomicPrefix classify eventError) := by
  apply atomicRecordsWeaken (atomicRecordsThrow error)
  rintro _ _ ⟨rfl, _⟩
  simp [AtomicPrefix]

private def atomicBigEvent {E M P El V Ex Op Out B BP C O : Type} :
    AtomicWrapperEvent E M P El V Ex Op Out B BP C O → Prop
  | .bigSize _ _ | .bigData _ _ | .bigLimb _ _ => True
  | _ => False

private theorem atomicRecordsBigInteger {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (reference : B) :
    AtomicRecords (Models1Group6.bigIntegerToInt64 (observeAtomicOps ops).bigReads reference)
      (AtomicPrefix atomicBigEvent atomicWrapperEventError) := by
  have readSize : AtomicRecords ((observeAtomicOps ops).bigReads.readSize reference)
      (AtomicPrefix atomicBigEvent atomicWrapperEventError) := by
    apply atomicPrefixObserve
    · intro; trivial
    · intro reply error detected
      cases reply <;> simpa [atomicWrapperEventError] using detected
  have readData : AtomicRecords ((observeAtomicOps ops).bigReads.readData reference)
      (AtomicPrefix atomicBigEvent atomicWrapperEventError) := by
    apply atomicPrefixObserve
    · intro; trivial
    · intro reply error detected
      cases reply <;> simpa [atomicWrapperEventError] using detected
  have readLimb pointer : AtomicRecords ((observeAtomicOps ops).bigReads.loadLimb pointer)
      (AtomicPrefix atomicBigEvent atomicWrapperEventError) := by
    apply atomicPrefixObserve
    · intro; trivial
    · intro reply error detected
      cases reply <;> simpa [atomicWrapperEventError] using detected
  have remainder : AtomicRecords (Models1Group6.bigIntegerRemainder64 (observeAtomicOps ops).bigReads reference)
      (AtomicPrefix atomicBigEvent atomicWrapperEventError) := by
    simp only [Models1Group6.bigIntegerRemainder64, Models1Group6.bigIntegerIsZero, bind_assoc, pure_bind]
    apply atomicPrefixBind readSize
    intro size
    split
    · exact atomicPrefixPure _
    · apply atomicPrefixBind readData
      intro pointer
      apply atomicPrefixBind (readLimb pointer)
      intro limb
      apply atomicPrefixBind readSize
      intro sign
      exact atomicPrefixPure _
  simp only [Models1Group6.bigIntegerToInt64, Models1Group6.bigIntegerIsPositive, bind_assoc, pure_bind]
  apply atomicPrefixBind readSize
  intro size
  split
  · exact atomicPrefixThrow _
  · apply atomicPrefixBind remainder
    intro value
    apply atomicPrefixBind readSize
    intro sign
    split
    · exact atomicPrefixThrow _
    · exact atomicPrefixPure _

private theorem atomicPrefixMapM {E S Event A B : Type}
    {classify : Event → Prop} {eventError : Event → Option (Sum Error E)}
    (action : A → AtomicObservationM E (S × List (S × S × Event)) B)
    (valid : ∀ value, AtomicRecords (action value) (AtomicPrefix classify eventError))
    (input : List A) :
    AtomicRecords (input.mapM action) (AtomicPrefix classify eventError) := by
  induction input with
  | nil => exact atomicPrefixPure []
  | cons head tail ih =>
      rw [List.mapM_cons]
      exact atomicPrefixBind (valid head)
        (fun value => atomicPrefixBind ih (fun rest => atomicPrefixPure (value :: rest)))

private theorem atomicRecordsNativeIndices {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memory : M) (indices : List (Models1Group6.MixedIndex B Empty)) :
    AtomicRecords (atomicNativeToIndices (observeAtomicOps ops).bigReads memory indices)
      (AtomicPrefix atomicBigEvent atomicWrapperEventError) := by
  let runtime : Models1Group6.MixedIndexRuntime _ M B BP Empty I64 :=
    { encodeInt := id, bigInteger := (observeAtomicOps ops).bigReads
      customInteger := (fun impossible => nomatch impossible), extension := fun _ _ => none }
  let array := Models1Group6.MixedArray.other memory
  have index (input : Models1Group6.MixedInteger B Empty) :
      AtomicRecords (Models1Group6.toIndexMixedClosed runtime array input)
        (AtomicPrefix atomicBigEvent atomicWrapperEventError) := by
    cases input with
    | custom value => exact value.elim
    | bits ty value =>
        simp only [Models1Group6.toIndexMixedClosed, runtime, array, id_eq]
        unfold Models1Group6.liftMixedIndexResult
        cases JuliaLean.base.indices.to_index value <;> simp only [pure_bind]
        all_goals first | exact atomicPrefixPure _ | exact atomicPrefixThrow _ |
          exact atomicPrefixBind (atomicPrefixThrow _) (fun _ => atomicPrefixPure _)
    | bool value =>
        simp only [Models1Group6.toIndexMixedClosed, runtime, id_eq]
        unfold Models1Group6.liftMixedIndexResult
        cases JuliaLean.base.indices.to_index_Bool value <;> simp only [pure_bind]
        all_goals first | exact atomicPrefixPure _ | exact atomicPrefixThrow _ |
          exact atomicPrefixBind (atomicPrefixThrow _) (fun _ => atomicPrefixPure _)
    | big reference =>
        simp only [Models1Group6.toIndexMixedClosed, runtime, id_eq,
          JuliaLean.base.indices.to_index_Integer, bind_assoc, pure_bind]
        exact atomicPrefixBind (atomicRecordsBigInteger ops reference) atomicPrefixPure
  have recurse (axes : List Unit) :
      AtomicRecords (Models1Group6.toIndicesMixedAux runtime array axes indices)
        (AtomicPrefix atomicBigEvent atomicWrapperEventError) := by
    induction indices generalizing axes with
    | nil =>
        rw [Models1Group6.toIndicesMixedAux.eq_def]
        exact atomicPrefixPure _
    | cons selector tail ih =>
        cases selector with
        | integer input =>
            rw [Models1Group6.toIndicesMixedAux.eq_def]
            exact atomicPrefixBind (index input)
              (fun head => atomicPrefixBind (ih axes.tail) (fun rest => atomicPrefixPure (head :: rest)))
        | cartesian fields =>
            rw [Models1Group6.toIndicesMixedAux.eq_def]
            exact atomicPrefixBind
              (atomicPrefixMapM _ (fun field => index (.bits .i64 field)) fields)
              (fun head => atomicPrefixBind (ih _) (fun rest => atomicPrefixPure (head ++ rest)))
  unfold atomicNativeToIndices
  change AtomicRecords (Models1Group6.toIndicesMixedDispatch runtime array indices) _
  cases indices with
  | nil => exact atomicPrefixPure _
  | cons head tail =>
      simp only [Models1Group6.toIndicesMixedDispatch]
      split
      · exact atomicPrefixPure _
      · exact recurse []

private def AtomicScalarSequence {E M P El V Ex Op Out B BP C O : Type}
    (cast : V → Option El) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op)
    (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (reply : Except (Sum Error E) Out) : Prop :=
  (∃ error, events = [.length memory (.error error)] ∧ reply = .error error) ∨
  (∃ prefixEvents scalar index,
    (prefixEvents = [] ∨ ∃ length, prefixEvents = [.length memory (.ok length)]) ∧
    events = prefixEvents ++ scalar ∧ AtomicScalarTrace cast bounds memory request index scalar reply)

private theorem atomicRecordsScalarSequence {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op) (index : I64) :
    AtomicRecords (Models1Group6.atomicScalarClosed (observeAtomicOps ops).scalar bounds memory request index)
      (AtomicScalarSequence ops.scalar.castElement bounds memory request) :=
  atomicRecordsWeaken (atomicRecordsScalar ops bounds memory request index)
    (fun events _ trace => Or.inr ⟨[], events, index, Or.inl rfl, rfl, trace⟩)

private theorem atomicRecordsWithLength {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op) (index : I64) :
    AtomicRecords ((observeAtomicOps ops).scalar.readLengthField memory >>= fun _ =>
      Models1Group6.atomicScalarClosed (observeAtomicOps ops).scalar bounds memory request index)
      (AtomicScalarSequence ops.scalar.castElement bounds memory request) := by
  apply atomicRecordsBind (atomicRecordsObserve _ (AtomicWrapperEvent.length memory))
    (fun _ => atomicRecordsScalar ops bounds memory request index)
  · intro events error eq
    exact Or.inl ⟨error, eq, rfl⟩
  · intro lengthEvents scalar length reply eq trace
    exact Or.inr ⟨lengthEvents, scalar, index, Or.inr ⟨length, eq⟩, rfl, trace⟩

private theorem atomicRecordsCartesian {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType)
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op)
    (coordinates : CI) :
    AtomicRecords
      (atomicCartesian (observeAtomicOps ops).scalar memoryType bounds memory request coordinates)
      (AtomicScalarSequence ops.scalar.castElement bounds memory request) := by
  cases coordinates with
  | nil =>
      simp only [Models2Group3.atomicCartesian, cartesianToTuple, Models1Group6.atomicNativeIntegersFields,
        JuliaLean.base.indices.to_indices_A_Tuple0, JuliaLean.base.genericmemory.indexStyle,
        Models1Group6.atomicEmptyLinearIndex, JuliaLean.base.indices.first_LinearIndices_1,
        JuliaLean.base.range.unchecked_oneto, JuliaLean.base.range.length_OneTo_bigints,
        JuliaLean.base.range.first_OneTo, bind_assoc, pure_bind]
      exact atomicRecordsWithLength ops bounds memory request _
  | cons coordinate tail =>
      cases tail with
      | nil => exact atomicRecordsScalarSequence ops bounds memory request coordinate
      | cons next rest =>
          simpa only [Models2Group3.atomicCartesian, cartesianToTuple, Models1Group6.atomicNativeIntegersFields,
            JuliaLean.base.indices.to_indices_A_Ints, JuliaLean.base.genericmemory.indexStyle,
            JuliaLean.base.abstractarray.toLinearVector, pure_bind] using
            atomicRecordsScalarSequence ops bounds memory request coordinate

private def AtomicInvocationTrace {E M P El V Ex Op Out B BP C O : Type}
    (cast : V → Option El) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (index : AtomicWrapperIndex O)
    (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (reply : Except (Sum Error E) Out) : Prop :=
  match index with
  | .integer _ | .cartesian _ => AtomicScalarSequence cast bounds memory request events reply
  | .other value => events = [.other bounds memory request value reply]

private theorem atomicRecordsInvoke {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType)
    (bounds : Bool) (memory : M) (request : Models1Group6.AtomicRequest V Ex Op)
    (index : AtomicWrapperIndex O) :
    AtomicRecords (atomicInvokeIndex (observeAtomicOps ops) memoryType bounds memory request index)
      (AtomicInvocationTrace ops.scalar.castElement bounds memory request index) := by
  cases index with
  | integer coordinate => exact atomicRecordsScalarSequence ops bounds memory request coordinate
  | cartesian coordinates => exact atomicRecordsCartesian ops memoryType bounds memory request coordinates
  | other value => exact atomicRecordsObserve _ _

private def AtomicRouteEvent {E M P El V Ex Op Out B BP C O : Type}
    (cast : V → Option El) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (entry : AtomicWrapperEntry B C)
    (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (i : Nat) (event : AtomicWrapperEvent E M P El V Ex Op Out B BP C O) : Prop :=
  match event with
  | .length actual _ | .reference actual _ _ => actual = memory
  | .convert value _ =>
      atomicRequestedConversion request = some value ∧ cast value = none ∧
      ∃ index reference j, j < i ∧ events[j]? = some (.reference memory index (.ok reference))
  | .primitive args _ => AtomicPrimitiveCoherent cast events bounds memory request args
  | .mixed actual indices _ => actual = memory ∧ entry = .mixed indices ∧ i = 0 ∧
      ∃ custom, Models1Group6.MixedIndex.integer (.custom custom) ∈ indices
  | .integers actual indices _ => actual = memory ∧ entry = .integers indices ∧ i = 0 ∧
      ∃ custom, Models1Group6.MixedInteger.custom custom ∈ indices
  | .construct argument _ =>
      ∃ indices, events[i - 1]? = some (.mixed memory indices (.ok (.inr argument)))
  | .linearize actual argument _ => actual = memory ∧
      ∃ indices, events[i - 1]? = some (.integers memory indices (.ok (.inr argument)))
  | .other check actual selected argument _ =>
      check = bounds ∧ actual = memory ∧ selected = request ∧
      (∃ prior, .construct prior (.ok (.other argument)) ∈ events) ∨
      (check = bounds ∧ actual = memory ∧ selected = request ∧
        ∃ prior, .linearize memory prior (.ok (.other argument)) ∈ events)
  | .bigSize _ _ | .bigData _ _ | .bigLimb _ _ => True

private def AtomicWrapperEventsValid {E M P El V Ex Op Out B BP C O : Type}
    (cast : V → Option El) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (entry : AtomicWrapperEntry B C)
    (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O))
    (result : Except (Sum Error E) Out) : Prop :=
  (atomicWrapperReferences events).length ≤ 1 ∧
  (atomicWrapperConversions events).length ≤ 1 ∧
  (∀ value, result = .ok value → ∃ event ∈ events, atomicWrapperReturn event = some (.ok value)) ∧
  ∀ i event, events[i]? = some event →
    (∀ error, atomicWrapperEventError event = some error → i + 1 = events.length ∧ result = .error error) ∧
    (∀ reply, atomicWrapperReturn event = some reply → i + 1 = events.length ∧ result = reply) ∧
    AtomicRouteEvent cast bounds memory request entry events i event

private def AtomicWrapperFront {E M P El V Ex Op Out B BP C O : Type}
    (cast : V → Option El) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (entry : AtomicWrapperEntry B C)
    (events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)) : Prop :=
  atomicWrapperReferences events = [] ∧ atomicWrapperConversions events = [] ∧
  ∀ i event, events[i]? = some event →
    atomicWrapperEventError event = none ∧ atomicWrapperReturn event = none ∧
    ∀ tail, AtomicRouteEvent cast bounds memory request entry (events ++ tail) i event

private theorem atomicWrapperFrontAppend {E M P El V Ex Op Out B BP C O : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {entry : AtomicWrapperEntry B C}
    {events suffixEvents : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)}
    (front : AtomicWrapperFront cast bounds memory request entry events)
    (refs : atomicWrapperReferences suffixEvents = [])
    (conversions : atomicWrapperConversions suffixEvents = [])
    (next : ∀ i event, suffixEvents[i]? = some event →
      atomicWrapperEventError event = none ∧ atomicWrapperReturn event = none ∧
      ∀ tail, AtomicRouteEvent cast bounds memory request entry
        (events ++ suffixEvents ++ tail) (events.length + i) event) :
    AtomicWrapperFront cast bounds memory request entry (events ++ suffixEvents) := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      atomicWrapperReferences (events ++ suffixEvents) =
        atomicWrapperReferences events ++ atomicWrapperReferences suffixEvents := List.filterMap_append
      _ = [] := by rw [front.1, refs]; rfl
  · calc
      atomicWrapperConversions (events ++ suffixEvents) =
        atomicWrapperConversions events ++ atomicWrapperConversions suffixEvents := List.filterMap_append
      _ = [] := by rw [front.2.1, conversions]; rfl
  · intro i event found
    by_cases inside : i < events.length
    · rw [List.getElem?_append_left inside] at found
      obtain ⟨clean, returning, route⟩ := front.2.2 i event found
      exact ⟨clean, returning, fun tail => by simpa only [List.append_assoc] using route (suffixEvents ++ tail)⟩
    · rw [List.getElem?_append_right (by omega)] at found
      obtain ⟨clean, returning, route⟩ := next (i - events.length) event found
      exact ⟨clean, returning, fun tail => by
        rw [show i = events.length + (i - events.length) by omega]
        exact route tail⟩

private theorem atomicWrapperFrontNil {E M P El V Ex Op Out B BP C O : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {entry : AtomicWrapperEntry B C} :
    AtomicWrapperFront (E := E) (P := P) (Out := Out) (BP := BP) (O := O)
      cast bounds memory request entry [] := by
  refine ⟨rfl, rfl, ?_⟩
  intro i event found
  simp at found

private theorem atomicWrapperFrontBig {E M P El V Ex Op Out B BP C O A : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {entry : AtomicWrapperEntry B C}
    {events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)} {value : A}
    (native : AtomicPrefix atomicBigEvent atomicWrapperEventError events (.ok value)) :
    AtomicWrapperFront cast bounds memory request entry events := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [atomicWrapperReferences, List.filterMap_eq_nil_iff]
    intro event present
    have legal := native.1 event present
    cases event <;> simp_all [atomicBigEvent]
  · simp only [atomicWrapperConversions, List.filterMap_eq_nil_iff]
    intro event present
    have legal := native.1 event present
    cases event <;> simp_all [atomicBigEvent]
  · intro i event found
    have present := List.mem_of_getElem? found
    have legal := native.1 event present
    have clean : atomicWrapperEventError event = none := by
      cases failed : atomicWrapperEventError event with
      | none => rfl
      | some error => cases (native.2 i event found error failed).2
    refine ⟨clean, ?_, ?_⟩
    · cases event <;> simp_all [atomicBigEvent, atomicWrapperReturn]
    · intro tail
      cases event <;> simp_all [atomicBigEvent, AtomicRouteEvent]

private theorem atomicCoherentAfter {E M P El V Ex Op Out B BP C O : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op}
    {earlier events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)}
    {args : AtomicPrimitiveArguments M P El V Ex Op}
    (noConvert : atomicWrapperConversions earlier = [])
    (valid : AtomicPrimitiveCoherent cast events bounds memory request args) :
    AtomicPrimitiveCoherent cast (earlier ++ events) bounds memory request args := by
  obtain ⟨index, reference, member, valid⟩ := valid
  refine ⟨index, reference, List.mem_append_right earlier member, ?_⟩
  have conversions : atomicWrapperConversions (earlier ++ events) =
      atomicWrapperConversions events := by
    rw [show atomicWrapperConversions (earlier ++ events) =
      atomicWrapperConversions earlier ++ atomicWrapperConversions events from List.filterMap_append,
      noConvert, List.nil_append]
  have origin (value : V) (stored : El) (h : AtomicElementOrigin cast events value stored) :
      AtomicElementOrigin cast (earlier ++ events) value stored := by
    exact h.elim Or.inl (fun ⟨cast, member⟩ => Or.inr ⟨cast, List.mem_append_right earlier member⟩)
  cases request <;> cases args <;> simp_all only [conversions] <;>
    grind [AtomicElementOrigin, List.mem_append]

private theorem atomicWrapperAfterScalar {E M P El V Ex Op Out B BP C O : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {entry : AtomicWrapperEntry B C}
    {earlier events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)}
    {reply : Except (Sum Error E) Out}
    (front : AtomicWrapperFront cast bounds memory request entry earlier)
    (scalar : AtomicScalarEventsValid cast bounds memory request events reply) :
    AtomicWrapperEventsValid cast bounds memory request entry (earlier ++ events) reply := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show atomicWrapperReferences (earlier ++ events) =
      atomicWrapperReferences earlier ++ atomicWrapperReferences events from List.filterMap_append,
      front.1, List.nil_append]
    exact scalar.1
  · rw [show atomicWrapperConversions (earlier ++ events) =
      atomicWrapperConversions earlier ++ atomicWrapperConversions events from List.filterMap_append,
      front.2.1, List.nil_append]
    exact scalar.2.1
  · intro value received
    obtain ⟨event, member, returned⟩ := scalar.2.2.1 value received
    exact ⟨event, List.mem_append_right earlier member, returned⟩
  · intro i event found
    by_cases inside : i < earlier.length
    · rw [List.getElem?_append_left inside] at found
      obtain ⟨clean, noReturn, route⟩ := front.2.2 i event found
      exact ⟨by simp [clean], by simp [noReturn], route events⟩
    · rw [List.getElem?_append_right (by omega)] at found
      obtain ⟨throws, returns, eventProof⟩ := scalar.2.2.2 (i - earlier.length) event found
      refine ⟨?_, ?_, ?_⟩
      · intro error failed
        obtain ⟨last, same⟩ := throws error failed
        exact ⟨by simp only [List.length_append]; omega, same⟩
      · intro result returned
        obtain ⟨last, same⟩ := returns result returned
        exact ⟨by simp only [List.length_append]; omega, same⟩
      · cases event with
        | reference => exact eventProof
        | primitive => exact atomicCoherentAfter front.2.1 eventProof
        | convert =>
            obtain ⟨requested, cast, index, reference, j, prior, selected⟩ := eventProof
            refine ⟨requested, cast, index, reference, earlier.length + j, by omega, ?_⟩
            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            exact selected
        | _ => exact False.elim eventProof

private theorem atomicLengthFront {E M P El V Ex Op Out B BP C O : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {entry : AtomicWrapperEntry B C}
    {earlier : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)}
    (front : AtomicWrapperFront cast bounds memory request entry earlier) (length : I64) :
    AtomicWrapperFront cast bounds memory request entry (earlier ++ [.length memory (.ok length)]) := by
  apply atomicWrapperFrontAppend front rfl rfl
  intro i event found
  cases i with
  | zero => cases found; exact ⟨rfl, rfl, fun _ => rfl⟩
  | succ i => simp at found

private theorem atomicWrapperAfterSingleton {E M P El V Ex Op Out B BP C O : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {entry : AtomicWrapperEntry B C}
    {earlier : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)}
    {reply : Except (Sum Error E) Out} {event : AtomicWrapperEvent E M P El V Ex Op Out B BP C O}
    (front : AtomicWrapperFront cast bounds memory request entry earlier)
    (refs : atomicWrapperReferences [event] = [])
    (conversions : atomicWrapperConversions [event] = [])
    (output : ∀ value, reply = .ok value → atomicWrapperReturn event = some (.ok value))
    (throws : ∀ error, atomicWrapperEventError event = some error → reply = .error error)
    (returns : ∀ result, atomicWrapperReturn event = some result → reply = result)
    (route : AtomicRouteEvent cast bounds memory request entry (earlier ++ [event]) earlier.length event) :
    AtomicWrapperEventsValid cast bounds memory request entry (earlier ++ [event]) reply := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show atomicWrapperReferences (earlier ++ [event]) =
      atomicWrapperReferences earlier ++ atomicWrapperReferences [event] from List.filterMap_append,
      front.1, refs]
    simp
  · rw [show atomicWrapperConversions (earlier ++ [event]) =
      atomicWrapperConversions earlier ++ atomicWrapperConversions [event] from List.filterMap_append,
      front.2.1, conversions]
    simp
  · intro value received
    exact ⟨event, List.mem_append_right earlier (by simp), output value received⟩
  · intro i reached found
    by_cases inside : i < earlier.length
    · rw [List.getElem?_append_left inside] at found
      obtain ⟨clean, noReturn, legal⟩ := front.2.2 i reached found
      exact ⟨by simp [clean], by simp [noReturn], legal [event]⟩
    · have bound := (List.getElem?_eq_some_iff.mp found).1
      have atEnd : i = earlier.length := by
        simp only [List.length_append, List.length_singleton] at bound
        omega
      subst i
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
      cases found
      refine ⟨fun error failed => ⟨by simp, throws error failed⟩,
        fun result returned => ⟨by simp, returns result returned⟩, route⟩

private theorem atomicWrapperAfterSequence {E M P El V Ex Op Out B BP C O : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {entry : AtomicWrapperEntry B C}
    {earlier events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)}
    {reply : Except (Sum Error E) Out}
    (front : AtomicWrapperFront cast bounds memory request entry earlier)
    (sequence : AtomicScalarSequence cast bounds memory request events reply) :
    AtomicWrapperEventsValid cast bounds memory request entry (earlier ++ events) reply := by
  rcases sequence with ⟨error, rfl, rfl⟩ | ⟨prefixEvents, scalar, index, reads, rfl, trace⟩
  · apply atomicWrapperAfterSingleton front rfl rfl
    · intro _ impossible
      cases impossible
    · intro error' failed
      exact congrArg Except.error (Option.some.inj failed)
    · intro _ impossible
      cases impossible
    · rfl
  · rcases reads with rfl | ⟨length, rfl⟩
    · exact atomicWrapperAfterScalar front (atomicScalarEventsValid trace)
    · rw [← List.append_assoc]
      exact atomicWrapperAfterScalar (atomicLengthFront front length) (atomicScalarEventsValid trace)

private theorem atomicWrapperBigFailed {E M P El V Ex Op Out B BP C O A : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {entry : AtomicWrapperEntry B C}
    {events : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)} {error : Sum Error E}
    (native : AtomicPrefix (A := A) atomicBigEvent atomicWrapperEventError events (.error error)) :
    AtomicWrapperEventsValid cast bounds memory request entry events (.error error) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have none : atomicWrapperReferences events = [] := by
      simp only [atomicWrapperReferences, List.filterMap_eq_nil_iff]
      intro event present
      have legal := native.1 event present
      cases event <;> simp_all [atomicBigEvent]
    simp [none]
  · have none : atomicWrapperConversions events = [] := by
      simp only [atomicWrapperConversions, List.filterMap_eq_nil_iff]
      intro event present
      have legal := native.1 event present
      cases event <;> simp_all [atomicBigEvent]
    simp [none]
  · intro _ impossible
    cases impossible
  · intro i event found
    have legal := native.1 event (List.mem_of_getElem? found)
    refine ⟨?_, ?_, ?_⟩
    · intro error' failed
      obtain ⟨last, same⟩ := native.2 i event found error' failed
      cases Except.error.inj same
      exact ⟨last, rfl⟩
    · cases event <;> simp_all [atomicBigEvent, atomicWrapperReturn]
    · cases event <;> simp_all [atomicBigEvent, AtomicRouteEvent]

private theorem atomicIntegerCustomOfNone {B C : Type}
    (indices : List (Models1Group6.MixedInteger B C))
    (failed : indices.mapM atomicNativeInteger = none) :
    ∃ value, Models1Group6.MixedInteger.custom value ∈ indices := by
  induction indices with
  | nil => cases failed
  | cons head tail ih =>
      rw [List.mapM_cons] at failed
      cases head <;> simp only [atomicNativeInteger, pure_bind] at failed
      case custom value => exact ⟨value, List.mem_cons_self⟩
      all_goals
        cases tailRun : tail.mapM atomicNativeInteger with
        | none =>
            obtain ⟨value, present⟩ := ih tailRun
            exact ⟨value, List.mem_cons_of_mem _ present⟩
        | some native =>
            rw [tailRun] at failed
            cases failed

private theorem atomicMixedCustomOfNone {B C : Type}
    (indices : List (Models1Group6.MixedIndex B C))
    (failed : indices.mapM atomicNativeMixed = none) :
    ∃ value, Models1Group6.MixedIndex.integer (.custom value) ∈ indices := by
  induction indices with
  | nil => cases failed
  | cons head tail ih =>
      rw [List.mapM_cons] at failed
      cases found : atomicNativeMixed head with
      | none =>
          cases head with
          | integer value =>
              cases value <;> try cases found
              exact ⟨_, List.mem_cons_self⟩
          | cartesian fields => cases found
      | some native =>
          rw [found] at failed
          cases tailRun : tail.mapM atomicNativeMixed with
          | none =>
              obtain ⟨value, present⟩ := ih tailRun
              exact ⟨value, List.mem_cons_of_mem _ present⟩
          | some natives =>
              rw [tailRun] at failed
              cases failed

private theorem atomicRecordsAfterObserved {E S M P El V Ex Op Out B BP C O A : Type}
    {cast : V → Option El} {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {entry : AtomicWrapperEntry B C}
    {earlier : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)}
    (front : AtomicWrapperFront cast bounds memory request entry earlier)
    (action : AtomicObservationM E S A)
    (emit : Except (Sum Error E) A → AtomicWrapperEvent E M P El V Ex Op Out B BP C O)
    (next : A → AtomicObservationM E (S × List (S × S × AtomicWrapperEvent E M P El V Ex Op Out B BP C O)) Out)
    (refs : ∀ reply, atomicWrapperReferences [emit reply] = [])
    (conversions : ∀ reply, atomicWrapperConversions [emit reply] = [])
    (noReturn : ∀ reply, atomicWrapperReturn (emit reply) = none)
    (failed : ∀ error, atomicWrapperEventError (emit (.error error)) = some error)
    (clean : ∀ value, atomicWrapperEventError (emit (.ok value)) = none)
    (route : ∀ reply tail, AtomicRouteEvent cast bounds memory request entry
      (earlier ++ [emit reply] ++ tail) earlier.length (emit reply))
    (continuation : ∀ value,
      AtomicWrapperFront cast bounds memory request entry (earlier ++ [emit (.ok value)]) →
      AtomicRecords (next value) (fun events reply =>
        AtomicWrapperEventsValid cast bounds memory request entry
          (earlier ++ [emit (.ok value)] ++ events) reply)) :
    AtomicRecords (observeAtomicAction action emit >>= next) (fun events reply =>
      AtomicWrapperEventsValid cast bounds memory request entry (earlier ++ events) reply) := by
  have nextFront value : AtomicWrapperFront cast bounds memory request entry (earlier ++ [emit (.ok value)]) := by
    apply atomicWrapperFrontAppend front (refs _) (conversions _)
    intro i event found
    cases i with
    | zero =>
        cases found
        exact ⟨clean value, noReturn _, fun tail => by simpa using route (.ok value) tail⟩
    | succ i => simp at found
  apply atomicRecordsBind (atomicRecordsObserve action emit) (fun value => continuation value (nextFront value))
  · intro events error shape
    subst events
    apply atomicWrapperAfterSingleton front (refs _) (conversions _)
    · intro _ impossible
      cases impossible
    · intro error' detected
      rw [failed] at detected
      cases detected
      rfl
    · intro _ returned
      rw [noReturn] at returned
      cases returned
    · simpa using route (.error error) []
  · intro frontEvents later value reply shape completed
    subst frontEvents
    simpa only [List.append_assoc] using completed

private theorem atomicRecordsAfterInvocation {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) {bounds : Bool} {memory : M}
    {request : Models1Group6.AtomicRequest V Ex Op} {entry : AtomicWrapperEntry B C}
    {earlier : List (AtomicWrapperEvent E M P El V Ex Op Out B BP C O)}
    (front : AtomicWrapperFront ops.scalar.castElement bounds memory request entry earlier)
    (index : AtomicWrapperIndex O)
    (origin : ∀ other, index = .other other →
      (∃ prior, .construct prior (.ok (.other other)) ∈ earlier) ∨
      ∃ prior, .linearize memory prior (.ok (.other other)) ∈ earlier) :
    AtomicRecords (atomicInvokeIndex (observeAtomicOps ops) memoryType bounds memory request index)
      (fun events reply =>
        AtomicWrapperEventsValid ops.scalar.castElement bounds memory request entry (earlier ++ events) reply) := by
  apply atomicRecordsWeaken (atomicRecordsInvoke ops memoryType bounds memory request index)
  intro events reply ran
  cases index with
  | integer coordinate => exact atomicWrapperAfterSequence front ran
  | cartesian coordinates => exact atomicWrapperAfterSequence front ran
  | other value =>
      change events = [.other bounds memory request value reply] at ran
      subst events
      apply atomicWrapperAfterSingleton front rfl rfl
      · intro _ received
        exact congrArg some received
      · intro error detected
        cases reply <;> simpa [atomicWrapperEventError] using detected
      · intro _ returned
        exact Option.some.inj returned
      · rcases origin value rfl with ⟨prior, member⟩ | ⟨prior, member⟩
        · exact Or.inl ⟨rfl, rfl, rfl, prior, List.mem_append_left _ member⟩
        · exact Or.inr ⟨rfl, rfl, rfl, prior, List.mem_append_left _ member⟩

private theorem atomicRecordsMixedWrapper {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (indices : List (Models1Group6.MixedIndex B C)) :
    AtomicRecords (Models2Group3.atomicMixed (observeAtomicOps ops) memoryType bounds memory request indices)
      (AtomicWrapperEventsValid ops.scalar.castElement bounds memory request (.mixed indices)) := by
  unfold Models2Group3.atomicMixed atomicMixedIndices
  cases selected : indices.mapM atomicNativeMixed with
  | none =>
      have custom := atomicMixedCustomOfNone indices selected
      refine atomicRecordsAfterObserved atomicWrapperFrontNil (ops.mixedToIndices memory indices)
        (.mixed memory indices) _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl, custom⟩) ?_
      intro converted front
      cases converted with
      | inl coordinates =>
          simp only [atomicConstructNative_eq, pure_bind]
          exact atomicRecordsAfterInvocation ops memoryType front (.cartesian coordinates)
            (by intro _ impossible; cases impossible)
      | inr argument =>
          refine atomicRecordsAfterObserved front (ops.constructOther argument) (.construct argument)
            _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun _ _ => ⟨indices, rfl⟩) ?_
          intro index front
          apply atomicRecordsAfterInvocation ops memoryType front index
          intro other eq
          subst index
          exact Or.inl ⟨argument, by simp⟩
  | some native =>
      simp only [bind_assoc, pure_bind, atomicConstructNative_eq]
      refine atomicRecordsBind (atomicRecordsNativeIndices ops memory native)
        (fun coordinates => atomicRecordsCartesian ops memoryType bounds memory request coordinates) ?_ ?_
      · intro events error native
        exact atomicWrapperBigFailed native
      · intro earlier events coordinates reply native ran
        exact atomicWrapperAfterSequence (atomicWrapperFrontBig native) ran

private theorem atomicRecordsLinearized {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (coordinates : CI) :
    AtomicRecords
      (match (Sum.inl coordinates : Sum CI O) with
       | .inl [] => do
           let idx ← Models1Group6.atomicEmptyLinearIndex (observeAtomicOps ops).scalar.readLengthField memory
           atomicInvokeIndex (observeAtomicOps ops) memoryType bounds memory request (.integer idx)
       | .inl (first :: rest) =>
           atomicInvokeIndex (observeAtomicOps ops) memoryType bounds memory request
             (.integer (JuliaLean.base.abstractarray.toLinearVector memory first rest))
       | .inr other => do
           let idx ← (observeAtomicOps ops).linearizeOther memory other
           atomicInvokeIndex (observeAtomicOps ops) memoryType bounds memory request idx)
      (AtomicScalarSequence ops.scalar.castElement bounds memory request) := by
  cases coordinates with
  | nil =>
      simp only [Models1Group6.atomicEmptyLinearIndex, JuliaLean.base.indices.first_LinearIndices_1,
        JuliaLean.base.range.unchecked_oneto, JuliaLean.base.range.length_OneTo_bigints,
        JuliaLean.base.range.first_OneTo, bind_assoc, pure_bind]
      exact atomicRecordsWithLength ops bounds memory request _
  | cons first rest =>
      exact atomicRecordsScalarSequence ops bounds memory request _

private theorem atomicRecordsIntegerWrapper {E S M P El V Ex Op Out B BP C O : Type}
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (indices : List (Models1Group6.MixedInteger B C)) :
    AtomicRecords (Models2Group3.atomicIntegers (observeAtomicOps ops) memoryType bounds memory request indices)
      (AtomicWrapperEventsValid ops.scalar.castElement bounds memory request (.integers indices)) := by
  unfold Models2Group3.atomicIntegers atomicIntegerIndices
  cases selected : indices.mapM atomicNativeInteger with
  | none =>
      have custom := atomicIntegerCustomOfNone indices selected
      refine atomicRecordsAfterObserved atomicWrapperFrontNil (ops.integerToIndices memory indices)
        (.integers memory indices) _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl, custom⟩) ?_
      intro converted front
      cases converted with
      | inl coordinates =>
          simp only [JuliaLean.base.genericmemory.indexStyle, bind_assoc, pure_bind]
          apply atomicRecordsWeaken (atomicRecordsLinearized ops memoryType bounds memory request coordinates)
          intro events reply ran
          exact atomicWrapperAfterSequence front ran
      | inr argument =>
          refine atomicRecordsAfterObserved front (ops.linearizeOther memory argument)
            (.linearize memory argument) _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => ⟨rfl, indices, rfl⟩) ?_
          intro index front
          apply atomicRecordsAfterInvocation ops memoryType front index
          intro other eq
          subst index
          exact Or.inr ⟨argument, by simp⟩
  | some native =>
      simp only [bind_assoc, pure_bind]
      refine atomicRecordsBind (atomicRecordsNativeIndices ops memory (native.map Models1Group6.MixedIndex.integer))
        (fun coordinates => atomicRecordsLinearized ops memoryType bounds memory request coordinates) ?_ ?_
      · intro events error native
        exact atomicWrapperBigFailed native
      · intro earlier events coordinates reply native ran
        exact atomicWrapperAfterSequence (atomicWrapperFrontBig native) ran

theorem AtomicWrapperObservations_proven : AtomicWrapperObservations := by
  intro E S M P El V Ex Op Out B BP C O entry ops memoryType bounds memory request initial _
  refine ⟨atomicWrapperOutcomePreserved entry ops memoryType bounds memory request initial, ?_⟩
  have checked : AtomicRecords (runAtomicWrapper entry (observeAtomicOps ops) memoryType bounds memory request)
      (AtomicWrapperEventsValid ops.scalar.castElement bounds memory request entry) := by
    cases entry with
    | mixed indices => exact atomicRecordsMixedWrapper ops memoryType bounds memory request indices
    | integers indices => exact atomicRecordsIntegerWrapper ops memoryType bounds memory request indices
    | cartesian coordinates =>
        apply atomicRecordsWeaken (atomicRecordsCartesian ops memoryType bounds memory request coordinates)
        intro events reply ran
        exact atomicWrapperAfterSequence atomicWrapperFrontNil ran
  have proof := checked initial []
  dsimp only
  cases run : (runAtomicWrapper entry (observeAtomicOps ops) memoryType bounds memory request).run (initial, []) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, final, records⟩ := pair
      rw [run] at proof
      obtain ⟨fresh, assembly, state, events⟩ := proof
      simp only [List.nil_append] at assembly
      subst fresh
      exact ⟨atomicStateChainThread state, events⟩

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3AtomicWrappers : List Entry := [
  { id := "multidimensional-atomic-wrapper-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex_atomic", "setindex_atomic!", "setindexonce_atomic!", "modifyindex_atomic!", "swapindex_atomic!", "replaceindex_atomic!"],
    statement := "All six generated mixed/Cartesian/Integer wrappers preserve original memory, request, orders and operands; perform native scalar-memory actions in source order; pass exact custom conversion/constructor/linearization returns onward; and retain every exception, state change and divergence without callee laws.",
    source := "base/multidimensional.jl:722-753; base/genericmemory.jl:416-490; doc/src/manual/multi-threading.md:471-506",
    status := .todo, prop := ``Models2Group3.AtomicWrapperObservations, thm := none,
    notes := "Covers atomicNativeInteger/Mixed/ToIndices, atomicMixedIndices/IntegerIndices/ConstructNative/InvokeIndex and all three generated bodies. Reuses installed AtomicRuntime/scalarAtomic bodies and BigInt memory conversion. Known-tuple aggregation retains the established allocation abstraction; no aggregate arity or successful-allocation premise." },
  { id := "multidimensional-atomic-cartesian-linearization", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex_atomic", "setindex_atomic!", "setindexonce_atomic!", "modifyindex_atomic!", "swapindex_atomic!", "replaceindex_atomic!"],
    statement := "For every native CartesianIndex and all six atomic requests, GenericMemory uses the first stored coordinate, ignores trailing coordinate magnitudes, and for rank zero reads the actual length before using index one; no custom-index or BigInt operation is introduced.",
    source := "base/multidimensional.jl:739-751; base/abstractarray.jl:1398-1400; base/essentials.jl:14",
    status := .todo, prop := ``Models2Group3.AtomicCartesianLinearizationCorrect, thm := none }
]

end JuliaLean.Proofs.base.multidimensional
