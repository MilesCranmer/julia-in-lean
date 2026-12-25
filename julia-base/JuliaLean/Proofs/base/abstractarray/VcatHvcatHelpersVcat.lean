import JuliaLean.Proofs.base.abstractarray.VcatHvcatHelpers
import JuliaLean.Proofs.base.int
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.Models2Group6

open JuliaLean JuliaLean.base.abstractarray

private theorem vcatNativeAdd (a b : Int) : int a + int b = int (a + b) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 a + wrapInt .i64 b) = wrapInt .i64 (a + b)
  rw [JuliaLean.Proofs.base.int.wrapInt_add_left, JuliaLean.Proofs.base.int.wrapInt_add_right]

private theorem native_val_int (z : Int) (lo : -9223372036854775808 ≤ z)
    (hi : z ≤ 9223372036854775807) : (int z).val = z := by
  change wrapInt .i64 z = z
  apply wrapInt_of_inRange
  exact ⟨lo, hi⟩

private def nativePositions (start : Int) (count : Nat) : List I64 :=
  (List.range count).map (fun k : Nat => int (start + k))

private theorem nativePositions_succ (start : Int) (count : Nat) :
    nativePositions start (count + 1) = int start :: nativePositions (start + 1) count := by
  unfold nativePositions
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro k _
    simp only [Function.comp]
    congr 1
    omega

end JuliaLean.Proofs.base.abstractarray.Models2Group6
namespace JuliaLean.Proofs.base.abstractarray.Models2Group6

open JuliaLean JuliaLean.Registry JuliaLean.base.abstractarray
open JuliaLean.base.abstractarray.Models1Group1 (Tuple TypeAssertion)
open JuliaLean.base.abstractarray.Models2Group6
  (RuntimeValue NativeIntUnitRange VcatFillInput VcatFillItem VcatFillOps)

/-- Known intrinsic errors and arbitrary selected user exception payloads. -/
abbrev VcatFillError (OtherError : Type) := Sum ArrayError OtherError

/-- Selected calls can mutate World before either returning or raising an
exception. The observation property imposes no correctness law on them. -/
abbrev VcatFillEffect (World OtherError : Type) :=
  ExceptT (VcatFillError OtherError) (StateM World)

structure VcatFillObservationStep (World Event : Type) where
  before : World
  after : World
  event : Event

abbrev VcatFillObserve (World OtherError Event : Type) :=
  ExceptT (VcatFillError OtherError)
    (StateM (World × List (VcatFillObservationStep World Event)))

instance {World OtherError Event : Type} :
    MonadExceptOf ArrayError (VcatFillObserve World OtherError Event) where
  throw error := fun state => (.error (.inl error), state)
  tryCatch action handler := fun state =>
    let (result, next) := action.run state
    match result with
    | .ok value => (.ok value, next)
    | .error (.inl error) => (handler error).run next
    | .error (.inr error) => (.error (.inr error), next)

/-- The selected action has access only to World. The wrapper separately
records its actual arguments/result and before/after states. -/
def recordVcatFillCall {World OtherError Event Value : Type}
    (event : Except (VcatFillError OtherError) Value → Event)
    (action : VcatFillEffect World OtherError Value) :
    VcatFillObserve World OtherError Event Value :=
  fun state =>
    let actual := action.run state.1
    (actual.1, (actual.2, state.2 ++ [⟨state.1, actual.2, event actual.1⟩]))

inductive VcatFillEvent
    (OtherError Container Element OtherItem OtherLength NotInt Target SetResult : Type) where
  | lengthVector (container : Container)
      (outcome : Except (VcatFillError OtherError) (RuntimeValue OtherLength))
  | getVector (container : Container) (index : I64)
      (outcome : Except (VcatFillError OtherError) (VcatFillItem Element OtherItem))
  | lengthItem (item : VcatFillItem Element OtherItem)
      (outcome : Except (VcatFillError OtherError) (RuntimeValue OtherLength))
  | toInt (value : OtherLength)
      (outcome : Except (VcatFillError OtherError) (TypeAssertion I64 NotInt))
  | setindex (array : Target) (item : VcatFillItem Element OtherItem)
      (range : NativeIntUnitRange) (outcome : Except (VcatFillError OtherError) SetResult)

section VcatFillObservation

variable {World OtherError Container Element OtherItem OtherLength NotInt Target SetResult : Type}

local notation "Event" =>
  VcatFillEvent OtherError Container Element OtherItem OtherLength NotInt Target SetResult
local notation "Observed" => VcatFillObserve World OtherError Event
local notation "Input" => VcatFillInput Container Element
local notation "Item" => VcatFillItem Element OtherItem

/-- Uniform instrumentation retains each selected leaf and does not supply
the loop, tuple operations, native identity conversion, or range construction. -/
def observedVcatFillOps
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult) :
    VcatFillOps Observed Container Element OtherItem OtherLength NotInt Target SetResult where
  lengthVector value := recordVcatFillCall (.lengthVector value) (ops.lengthVector value)
  getVector value index := recordVcatFillCall (.getVector value index) (ops.getVector value index)
  lengthItem item := recordVcatFillCall (.lengthItem item) (ops.lengthItem item)
  toInt value := recordVcatFillCall (.toInt value) (ops.toInt value)
  setindex array item range :=
    recordVcatFillCall (.setindex array item range) (ops.setindex array item range)

/-- Independent state-chain invariant, including terminal exceptional calls. -/
def VcatFillWorldContinuity (initial final : World) :
    List (VcatFillObservationStep World Event) → Prop
  | [] => final = initial
  | event :: rest => event.before = initial ∧
      VcatFillWorldContinuity event.after final rest

private theorem vcatWorldContinuity_append {start mid finish : World}
    {first rest : List (VcatFillObservationStep World Event)}
    (left : VcatFillWorldContinuity start mid first)
    (right : VcatFillWorldContinuity mid finish rest) :
    VcatFillWorldContinuity start finish (first ++ rest) := by
  induction first generalizing start with
  | nil =>
      have eq : mid = start := left
      simpa only [List.nil_append, eq] using right
  | cons step tail ih => exact ⟨left.1, ih left.2⟩

private def VcatFillContinuous {α : Type} (action : Observed α) : Prop :=
  ∀ before prior, let actual := action.run (before, prior)
    ∃ fresh, actual.2.2 = prior ++ fresh ∧ VcatFillWorldContinuity before actual.2.1 fresh

private theorem vcatContinuous_pure {α : Type} (value : α) :
    VcatFillContinuous (pure value : Observed α) :=
  fun _ prior => ⟨[], (List.append_nil prior).symm, rfl⟩

private theorem vcatContinuous_throw {α : Type} (error : ArrayError) :
    VcatFillContinuous (throw error : Observed α) :=
  fun _ prior => ⟨[], (List.append_nil prior).symm, rfl⟩

private theorem vcatContinuous_record {α : Type}
    (event : Except (VcatFillError OtherError) α → Event)
    (action : VcatFillEffect World OtherError α) :
    VcatFillContinuous (recordVcatFillCall event action) :=
  fun before _ => ⟨[⟨before, (action.run before).2, event (action.run before).1⟩], rfl, rfl, rfl⟩

private theorem vcatContinuous_bind {α β : Type} (action : Observed α) (next : α → Observed β)
    (ha : VcatFillContinuous action) (hn : ∀ value, VcatFillContinuous (next value)) :
    VcatFillContinuous (action >>= next) := by
  intro before prior
  obtain ⟨first, log, chain⟩ := ha before prior
  have run : (action >>= next).run (before, prior) =
      match action.run (before, prior) with
      | (.error error, after) => (.error error, after)
      | (.ok value, after) => (next value).run after := by
    change (ExceptT.bindCont next (action.run (before, prior)).1).run
      (action.run (before, prior)).2 = _
    cases action.run (before, prior) with
    | mk outcome after => cases outcome <;> rfl
  cases h : action.run (before, prior) with
  | mk outcome after =>
    simp only [h] at log chain
    rw [run, h]
    cases outcome with
    | error error => exact ⟨first, log, chain⟩
    | ok value =>
        obtain ⟨rest, suffix, chainRest⟩ := hn value after.1 after.2
        refine ⟨first ++ rest, ?_, vcatWorldContinuity_append chain chainRest⟩
        exact suffix.trans (by rw [log, List.append_assoc])

private theorem vcatContinuous_forIn {α σ : Type} (values : List α)
    (step : α → σ → Observed (ForInStep σ))
    (law : ∀ value acc, VcatFillContinuous (step value acc)) (acc : σ) :
    VcatFillContinuous (forIn values acc step) := by
  induction values generalizing acc with
  | nil =>
      rw [List.forIn_nil]
      exact vcatContinuous_pure acc
  | cons value rest ih =>
      rw [List.forIn_cons]
      apply vcatContinuous_bind _ _ (law value acc)
      intro outcome
      cases outcome with
      | done acc => exact vcatContinuous_pure acc
      | yield acc => exact ih acc

private theorem vcatContinuous_int
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult)
    (len : RuntimeValue OtherLength) :
    VcatFillContinuous
      (JuliaLean.base.abstractarray.Models2Group6.vcatFillInt (observedVcatFillOps ops).toInt len) := by
  cases len with
  | inl value => exact vcatContinuous_pure value
  | inr value =>
      apply vcatContinuous_bind _ _ (vcatContinuous_record _ _)
      intro asserted
      cases asserted with
      | accepted native => exact vcatContinuous_pure native
      | rejected _ => exact vcatContinuous_throw _

theorem typedVcatFill_worldContinuity
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult)
    (target : Target) (input : Input) (initial : World) :
    let actual := (JuliaLean.base.abstractarray.Models2Group6.typedVcatFillConverted
      (observedVcatFillOps ops) target input).run (initial, [])
    VcatFillWorldContinuity initial actual.2.1 actual.2.2 := by
  let observed := observedVcatFillOps ops
  have continuous : VcatFillContinuous
      (JuliaLean.base.abstractarray.Models2Group6.typedVcatFillConverted observed target input) := by
    simp only [JuliaLean.base.abstractarray.Models2Group6.typedVcatFillConverted,
      JuliaLean.base.abstractarray.typedVcatFill, bind_assoc, pure_bind]
    apply vcatContinuous_bind
    · cases input with
      | tuple fields => exact vcatContinuous_pure _
      | vector value =>
          apply vcatContinuous_bind _ _ (vcatContinuous_record _ _)
          exact vcatContinuous_int ops
    intro nativeCount
    apply vcatContinuous_bind
    · apply vcatContinuous_forIn
      intro index pos
      apply vcatContinuous_bind
      · cases input with
        | tuple fields =>
            change VcatFillContinuous (do
              let field ← JuliaLean.base.abstractarray.Models1Group3.numericFromResult
                (tupleGet fields.values index)
              pure (.inl field : Item))
            apply vcatContinuous_bind
            · unfold JuliaLean.base.abstractarray.Models1Group3.numericFromResult
              split
              · exact vcatContinuous_pure _
              · exact vcatContinuous_throw _
            · intro field; exact vcatContinuous_pure _
        | vector value => exact vcatContinuous_record _ _
      intro item
      apply vcatContinuous_bind _ _ (vcatContinuous_record _ _)
      intro length
      apply vcatContinuous_bind _ _ (vcatContinuous_int ops length)
      intro converted
      apply vcatContinuous_bind _ _ (vcatContinuous_record _ _)
      intro ignored
      exact vcatContinuous_pure _
    · intro pos; exact vcatContinuous_pure _
  obtain ⟨fresh, log, chain⟩ := continuous initial []
  rw [List.nil_append] at log
  change VcatFillWorldContinuity initial
    ((JuliaLean.base.abstractarray.Models2Group6.typedVcatFillConverted observed target input).run
      (initial, [])).2.1
    ((JuliaLean.base.abstractarray.Models2Group6.typedVcatFillConverted observed target input).run
      (initial, [])).2.2
  rw [log]
  exact chain

/-- A fully successful leaf also passes its following native assertion. -/
def VcatFillEventSuccess : Event → Prop
  | .lengthVector _ (.ok _) => True
  | .getVector _ _ (.ok _) => True
  | .lengthItem _ (.ok _) => True
  | .toInt _ (.ok (.accepted _)) => True
  | .setindex _ _ _ (.ok _) => True
  | _ => False

/-- An exception can be the actual last selected exception, or the source
TypeError after an actual conversion result rejected by the Int assertion. -/
def VcatFillEventFailure (error : VcatFillError OtherError) : Event → Prop
  | .lengthVector _ (.error actual) => error = actual
  | .getVector _ _ (.error actual) => error = actual
  | .lengthItem _ (.error actual) => error = actual
  | .toInt _ (.error actual) => error = actual
  | .setindex _ _ _ (.error actual) => error = actual
  | .toInt _ (.ok (.rejected _)) => error = .inl (.showError .typeError)
  | _ => False

def VcatFillErrorTrace (error : VcatFillError OtherError) (events : List Event) : Prop :=
  ∃ prior last, events = prior ++ [last] ∧
    (∀ event ∈ prior, VcatFillEventSuccess event) ∧ VcatFillEventFailure error last

/-- Counts concern the observation log, never Julia arithmetic or loop fuel. -/
def VcatFillStoreCount : List Event → Nat
  | [] => 0
  | .setindex _ _ _ _ :: rest => VcatFillStoreCount rest + 1
  | _ :: rest => VcatFillStoreCount rest

def VcatFillGetCount : List Event → Nat
  | [] => 0
  | .getVector _ _ _ :: rest => VcatFillGetCount rest + 1
  | _ :: rest => VcatFillGetCount rest

def VcatFillLengthCount : List Event → Nat
  | [] => 0
  | .lengthItem _ _ :: rest => VcatFillLengthCount rest + 1
  | _ :: rest => VcatFillLengthCount rest

/-- A count is justified by the actual native tuple arity or by the initial
selected length/conversion observations. The tuple case specifies the
mathematical field count independently of tupleFieldCount. -/
def VcatFillCountRecorded (input : Input) (events : List Event) (count : I64) : Prop :=
  match input with
  | .tuple values => count.val = (values.values.length : Int)
  | .vector value =>
      (∃ rest, events = .lengthVector value (.ok (.inl count)) :: rest) ∨
      (∃ other rest, events = .lengthVector value (.ok (.inr other)) ::
        .toInt other (.ok (.accepted count)) :: rest)

/-- A tuple read observes the actual indexed field, whereas a vector read
uses the immediately preceding selected getindex result. -/
def VcatFillItemRecorded (input : Input) (index : I64) (item : Item)
    (prior : List Event) : Prop :=
  match input with
  | .tuple values => ∃ element, item = .inl element ∧ 1 ≤ index.val ∧
      values.values[(index.val - 1).toNat]? = some element
  | .vector value => ∃ earlier,
      prior = earlier ++ [.getVector value index (.ok item)]

/-- Selected arguments and call counts are tied to previously observed
values. Native Int length results never invoke the nonnative constructor.
This predicate examines data provenance; it does not evaluate a callee or
run a second concatenation algorithm. -/
def VcatFillArgumentProvenance (input : Input) (target : Target)
    (events : List Event) : Prop :=
  ∀ prior event suffix, events = prior ++ event :: suffix →
    match event with
    | .lengthVector value _ => input = .vector value ∧ prior = []
    | .getVector value index _ =>
        input = .vector value ∧
        VcatFillGetCount prior = VcatFillStoreCount prior ∧
        ∃ count, VcatFillCountRecorded input prior count ∧
          index.val = (VcatFillStoreCount prior : Int) + 1 ∧
          1 ≤ index.val ∧ index.val ≤ count.val
    | .lengthItem item _ =>
        VcatFillLengthCount prior = VcatFillStoreCount prior ∧
        ∃ count index, VcatFillCountRecorded input prior count ∧
          index.val = (VcatFillStoreCount prior : Int) + 1 ∧
          1 ≤ index.val ∧ index.val ≤ count.val ∧
          VcatFillItemRecorded input index item prior
    | .toInt value _ =>
        (∃ earlier container,
          prior = earlier ++ [.lengthVector container (.ok (.inr value))]) ∨
        (∃ earlier item,
          prior = earlier ++ [.lengthItem item (.ok (.inr value))])
    | .setindex array _ _ _ => array = target

/-- The last source block records a successful length query and, exactly
when nonnative, its successful asserted conversion. Tuple item provenance is
checked against the original fields; vector item provenance is an actual read. -/
def VcatFillBlockLength (input : Input) (index : I64) (item : Item) (length : I64)
    (prior : List Event) : Prop :=
  ∃ earlier,
    VcatFillItemRecorded input index item earlier ∧
    ((prior = earlier ++ [.lengthItem item (.ok (.inl length))]) ∨
      (∃ other, prior = earlier ++ [.lengthItem item (.ok (.inr other)),
        .toInt other (.ok (.accepted length))]))

/-- Independent endpoint arithmetic: one mathematical sum followed by the
Julia Int wrap specifies the requested end; normalization is expressed on
the observed range fields without calling nativeIntUnitRange. -/
def VcatFillRangeAgreement (position length : I64) (range : NativeIntUnitRange) : Prop :=
  let rawEnd := int (position.val + length.val - 1)
  range.start = position ∧
    range.stop = (if position.val ≤ rawEnd.val then rawEnd else int (position.val - 1))

theorem vcatFillNativeRangeAgreement (position length : I64) :
    VcatFillRangeAgreement position length
      (JuliaLean.base.abstractarray.Models2Group6.nativeIntUnitRange
        position (position + length - int 1)) := by
  have hend : position + length - int 1 = int (position.val + length.val - 1) := by
    apply Subtype.ext
    exact JuliaLean.Proofs.base.int.wrapInt_sub_left .i64 (position.val + length.val) 1
  rw [hend]
  exact ⟨rfl, rfl⟩

theorem vcatFillNativeNextPosition (position length : I64) :
    position + length - int 1 + int 1 = int (position.val + length.val) := by
  rw [show position + length - int 1 = int (position.val + length.val - 1) from by
    apply Subtype.ext
    exact JuliaLean.Proofs.base.int.wrapInt_sub_left .i64 (position.val + length.val) 1]
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 (position.val + length.val - 1) + 1) = _
  rw [JuliaLean.Proofs.base.int.wrapInt_add_left, Int.sub_add_cancel] <;> rfl

/-- Writes form consecutive source blocks. The next position is the wrapped
sum of the preceding position and the actual converted length, including
negative lengths and overflow. A failed write is the final event. All other
events are merely scanned; this is not an executable model of the source. -/
def VcatFillWrittenPrefix (input : Input) (target : Target) (count : I64)
    (completed : Nat) (position : I64) (seen : List Event) : List Event → Prop
  | [] => True
  | event :: rest =>
      match event with
      | .setindex array item range outcome =>
          ∃ length, array = target ∧
            (completed : Int) + 1 ≤ count.val ∧
            VcatFillBlockLength input (int ((completed : Int) + 1)) item length seen ∧
            VcatFillRangeAgreement position length range ∧
            match outcome with
            | .ok _ => VcatFillWrittenPrefix input target count (completed + 1)
                (int (position.val + length.val)) (seen ++ [event]) rest
            | .error _ => rest = []
      | _ => VcatFillWrittenPrefix input target count completed position (seen ++ [event]) rest

/-- Full-domain independent source-block invariant for `_typed_vcat!`.
Every represented native tuple and every selected vector container is
included; native/custom lengths, negative and overflowing lengths, wrong
conversion return types, arbitrary getindex/setindex results, arbitrary
selected exception payloads, and state changes before failure remain free.

The property observes terminating selected-call outcomes. The source model
is effect-polymorphic and imposes no termination law on its callees. Its own
native range traversal is finite and has no observational cutoff.

The invariant requires original-target return, exactly the native count of
successful source blocks on success, correct ordered input provenance and
normalized slice fields, the first actual error/assertion failure, and the
last actual world. It assumes no contents or correctness law for a selected
setter, constructor, metadata query, or getindex implementation. The range,
native identity, tagged container, and conversion helpers are dependencies
of this registered property, not separately asserted public contracts.
Source: base/abstractarray.jl:1744-1753; tuple.jl:28,33; range.jl:5,425-441;
boot.jl:1195; doc/src/manual/interfaces.md:210-255. -/
def TypedVcatFillConvertedBlockPrefix : Prop :=
  ∀ (World OtherError Container Element OtherItem OtherLength NotInt Target SetResult : Type)
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult)
    (target : Target) (input : VcatFillInput Container Element) (initial : World),
    let actual := (JuliaLean.base.abstractarray.Models2Group6.typedVcatFillConverted
      (observedVcatFillOps ops) target input).run (initial, [])
    let events := actual.2.2.map VcatFillObservationStep.event
    VcatFillWorldContinuity initial actual.2.1 actual.2.2 ∧
    VcatFillArgumentProvenance input target events ∧
    (∀ count, VcatFillCountRecorded input events count →
      VcatFillWrittenPrefix input target count 0 (int 1) [] events) ∧
    ((¬ ∃ count, VcatFillCountRecorded input events count) → VcatFillStoreCount events = 0) ∧
    match actual.1 with
    | .ok returned => returned = target ∧
        (∀ event ∈ events, VcatFillEventSuccess event) ∧
        ∃ count, VcatFillCountRecorded input events count ∧
          VcatFillStoreCount events = count.val.toNat ∧
          VcatFillLengthCount events = count.val.toNat ∧
          VcatFillGetCount events = (match input with | .tuple _ => 0 | .vector _ => count.val.toNat)
    | .error error => VcatFillErrorTrace error events

/-- Tuple arity is a numeric input. Vector metadata comes from the selected calls. -/
def TypedVcatFillConvertedBlockPrefixReasonable : Prop :=
  ∀ (World OtherError Container Element OtherItem OtherLength NotInt Target SetResult : Type)
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult)
    (target : Target) (input : VcatFillInput Container Element) (initial : World),
    (match input with
     | .tuple values => values.values.length ≤ 2 ^ 31
     | .vector _ => True) →
    let actual := (JuliaLean.base.abstractarray.Models2Group6.typedVcatFillConverted
      (observedVcatFillOps ops) target input).run (initial, [])
    let events := actual.2.2.map VcatFillObservationStep.event
    VcatFillWorldContinuity initial actual.2.1 actual.2.2 ∧
    VcatFillArgumentProvenance input target events ∧
    (∀ count, VcatFillCountRecorded input events count →
      VcatFillWrittenPrefix input target count 0 (int 1) [] events) ∧
    ((¬ ∃ count, VcatFillCountRecorded input events count) → VcatFillStoreCount events = 0) ∧
    match actual.1 with
    | .ok returned => returned = target ∧
        (∀ event ∈ events, VcatFillEventSuccess event) ∧
        ∃ count, VcatFillCountRecorded input events count ∧
          VcatFillStoreCount events = count.val.toNat ∧
          VcatFillLengthCount events = count.val.toNat ∧
          VcatFillGetCount events = (match input with | .tuple _ => 0 | .vector _ => count.val.toNat)
    | .error error => VcatFillErrorTrace error events

theorem TypedVcatFillConvertedBlockPrefixReasonable_weaken :
    TypedVcatFillConvertedBlockPrefix → TypedVcatFillConvertedBlockPrefixReasonable :=
  fun h world err container element otherItem otherLength notInt targetType setResult
    ops target input initial _ =>
      h world err container element otherItem otherLength notInt targetType setResult
        ops target input initial

section VcatFillProof

open JuliaLean.Proofs.base.abstractarray.VcatHvcatHelpers

private def vcatArgAt (input : Input) (target : Target) (prior : List Event)
    (event : Event) : Prop :=
  match event with
  | .lengthVector value _ => input = .vector value ∧ prior = []
  | .getVector value index _ =>
      input = .vector value ∧ VcatFillGetCount prior = VcatFillStoreCount prior ∧
      ∃ count, VcatFillCountRecorded input prior count ∧
        index.val = (VcatFillStoreCount prior : Int) + 1 ∧
        1 ≤ index.val ∧ index.val ≤ count.val
  | .lengthItem item _ =>
      VcatFillLengthCount prior = VcatFillStoreCount prior ∧
      ∃ count index, VcatFillCountRecorded input prior count ∧
        index.val = (VcatFillStoreCount prior : Int) + 1 ∧
        1 ≤ index.val ∧ index.val ≤ count.val ∧ VcatFillItemRecorded input index item prior
  | .toInt value _ =>
      (∃ earlier container,
        prior = earlier ++ [.lengthVector container (.ok (.inr value))]) ∨
      (∃ earlier item, prior = earlier ++ [.lengthItem item (.ok (.inr value))])
  | .setindex array _ _ _ => array = target

private abbrev VcatClean (events : List Event) := ∀ e ∈ events, VcatFillEventSuccess e

private theorem vcatCount_append {input : Input} {before : List Event} {count : I64}
    (known : VcatFillCountRecorded input before count) (after : List Event) :
    VcatFillCountRecorded input (before ++ after) count := by
  cases input with
  | tuple _ => exact known
  | vector value =>
      rcases known with ⟨rest, rfl⟩ | ⟨other, rest, rfl⟩
      · exact .inl ⟨rest ++ after, rfl⟩
      · exact .inr ⟨other, rest ++ after, rfl⟩

private theorem vcatCount_unique {input : Input} {events : List Event} {a b : I64}
    (ha : VcatFillCountRecorded input events a) (hb : VcatFillCountRecorded input events b) :
    a = b := by
  cases input with
  | tuple _ => exact Subtype.ext (ha.trans hb.symm)
  | vector value =>
      rcases ha with ⟨rest, rfl⟩ | ⟨other, rest, rfl⟩ <;>
        rcases hb with ⟨rest', h⟩ | ⟨other', rest', h⟩ <;> cases h <;> rfl

private abbrev VcatWrites (input : Input) (target : Target) (count : I64)
    (completed : Nat) (position : I64) (events : List Event) : Prop :=
  ∀ suffix, VcatFillWrittenPrefix input target count completed position events suffix →
    VcatFillWrittenPrefix input target count 0 (int 1) [] (events ++ suffix)

private theorem vcatWrites_extend {input : Input} {target : Target} {count position next : I64}
    {done completed : Nat} {events : List Event} {event : Event}
    (prior : VcatWrites input target count done position events)
    (step : ∀ suffix,
      VcatFillWrittenPrefix input target count completed next (events ++ [event]) suffix →
      VcatFillWrittenPrefix input target count done position events (event :: suffix)) :
    VcatWrites input target count completed next (events ++ [event]) := by
  intro suffix rest
  simpa only [List.append_assoc, List.singleton_append] using prior (event :: suffix) (step suffix rest)

private theorem vcatCountSnocWith (f : List Event → Nat) (delta : Event → Nat)
    (empty : f [] = 0) (step : ∀ head tail, f (head :: tail) = f tail + delta head)
    (events : List Event) (event : Event) :
    f (events ++ [event]) = f events + delta event := by
  induction events with
  | nil => simp only [List.nil_append, step, empty]
  | cons head tail ih =>
      simp only [List.cons_append, step, ih]
      omega

private theorem vcatSnocCounts (events : List Event) (event : Event) :
    VcatFillStoreCount (events ++ [event]) = VcatFillStoreCount events +
      (match event with | .setindex .. => 1 | _ => 0) ∧
    VcatFillLengthCount (events ++ [event]) = VcatFillLengthCount events +
      (match event with | .lengthItem .. => 1 | _ => 0) ∧
    VcatFillGetCount (events ++ [event]) = VcatFillGetCount events +
      (match event with | .getVector .. => 1 | _ => 0) := by
  exact ⟨vcatCountSnocWith VcatFillStoreCount (fun e => match e with | .setindex .. => 1 | _ => 0)
      rfl (fun head tail => by cases head <;> rfl) events event,
    vcatCountSnocWith VcatFillLengthCount (fun e => match e with | .lengthItem .. => 1 | _ => 0)
      rfl (fun head tail => by cases head <;> rfl) events event,
    vcatCountSnocWith VcatFillGetCount (fun e => match e with | .getVector .. => 1 | _ => 0)
      rfl (fun head tail => by cases head <;> rfl) events event⟩

private theorem vcatRunBind {A B : Type} (action : Observed A)
    (next : A → Observed B) (state : World × List (VcatFillObservationStep World Event)) :
    (action >>= next).run state = match action.run state with
      | (.ok value, after) => (next value).run after
      | (.error error, after) => (.error error, after) := by
  change (ExceptT.bindCont next (action.run state).1).run (action.run state).2 = _
  cases action.run state with
  | mk result after => cases result <;> rfl

private theorem vcatRunRecord {A : Type} (action : VcatFillEffect World OtherError A)
    (event : Except (VcatFillError OtherError) A → Event) (world : World)
    (log : List (VcatFillObservationStep World Event)) :
    (recordVcatFillCall event action).run (world, log) =
      ((action.run world).1, ((action.run world).2,
        log ++ [⟨world, (action.run world).2, event (action.run world).1⟩])) := rfl

private theorem vcatLog_snoc (log : List (VcatFillObservationStep World Event))
    (world after : World) (event : Event) :
    (log ++ [VcatFillObservationStep.mk world after event]).map VcatFillObservationStep.event =
      log.map VcatFillObservationStep.event ++ [event] := by
  simp only [List.map_append, List.map_cons, List.map_nil]

private def VcatOutcome (input : Input) (target : Target) (result : Except (VcatFillError OtherError) Target)
    (events : List Event) : Prop :=
  VcatFillArgumentProvenance input target events ∧
  (∀ count, VcatFillCountRecorded input events count →
    VcatFillWrittenPrefix input target count 0 (int 1) [] events) ∧
  ((¬ ∃ count, VcatFillCountRecorded input events count) → VcatFillStoreCount events = 0) ∧
  match result with
  | .ok returned => returned = target ∧ VcatClean events ∧
      ∃ count, VcatFillCountRecorded input events count ∧
        VcatFillStoreCount events = count.val.toNat ∧
        VcatFillLengthCount events = count.val.toNat ∧
        VcatFillGetCount events = (match input with | .tuple _ => 0 | .vector _ => count.val.toNat)
  | .error error => VcatFillErrorTrace error events

private theorem vcatErrorKnown {input : Input} {target : Target} {count : I64}
    {done : Nat} {pos : I64} {prior : List Event} {last : Event}
    {error : VcatFillError OtherError}
    (args : VcatFillArgumentProvenance input target prior)
    (clean : VcatClean prior) (atLast : vcatArgAt input target prior last)
    (known : VcatFillCountRecorded input prior count)
    (writes : VcatWrites input target count done pos prior)
    (written : VcatFillWrittenPrefix input target count done pos prior [last])
    (failure : VcatFillEventFailure error last) :
    VcatOutcome input target (.error error) (prior ++ [last]) := by
  have recorded := vcatCount_append known [last]
  refine ⟨prefixEvents_snoc (valid := vcatArgAt input target) args atLast,
    ?_, fun missing => (missing ⟨count, recorded⟩).elim, prior, last, rfl, clean, failure⟩
  intro actual evidence
  rw [vcatCount_unique evidence recorded]
  exact writes [last] written

private structure VcatKnown (input : Input) (target : Target) (count : I64)
    (done : Nat) (pos : I64) (events : List Event) : Prop where
  args : VcatFillArgumentProvenance input target events
  clean : VcatClean events
  countRecorded : VcatFillCountRecorded input events count
  writes : VcatWrites input target count done pos events

private theorem VcatKnown.step {input : Input} {target : Target} {count pos next : I64}
    {done completed : Nat} {events : List Event} {event : Event}
    (ready : VcatKnown input target count done pos events)
    (atEvent : vcatArgAt input target events event) (clean : VcatFillEventSuccess event)
    (step : ∀ suffix,
      VcatFillWrittenPrefix input target count completed next (events ++ [event]) suffix →
      VcatFillWrittenPrefix input target count done pos events (event :: suffix)) :
    VcatKnown input target count completed next (events ++ [event]) :=
  ⟨prefixEvents_snoc (valid := vcatArgAt input target) ready.args atEvent,
    success_snoc ready.clean clean, vcatCount_append ready.countRecorded [event],
    vcatWrites_extend ready.writes step⟩

private theorem VcatKnown.fail {input : Input} {target : Target} {count pos : I64}
    {done : Nat} {events : List Event} {event : Event} {error : VcatFillError OtherError}
    (ready : VcatKnown input target count done pos events)
    (atEvent : vcatArgAt input target events event)
    (written : VcatFillWrittenPrefix input target count done pos events [event])
    (failure : VcatFillEventFailure error event) :
    VcatOutcome input target (.error error) (events ++ [event]) :=
  vcatErrorKnown ready.args ready.clean atEvent ready.countRecorded ready.writes written failure

private def vcatGetTotal (input : Input) (n : Nat) : Nat :=
  match input with | .tuple _ => 0 | .vector _ => n

open JuliaLean.base.abstractarray.Models1Group3 (numericFromResult numericOneTo)
open JuliaLean.base.abstractarray.Models2Group6 (tupleFieldCount nativeIntUnitRange vcatFillInt)
open JuliaLean.base.abstractarray.Models1Group1 (assertType)

private def vcatRead
    (ops : VcatFillOps Observed Container Element OtherItem OtherLength NotInt Target SetResult)
    (input : Input) (index : I64) : Observed Item :=
  match input with
  | .tuple fields => do return .inl (← numericFromResult (tupleGet fields.values index))
  | .vector value => ops.getVector value index

private noncomputable def vcatStore
    (ops : VcatFillOps Observed Container Element OtherItem OtherLength NotInt Target SetResult)
    (target : Target) (pos : I64) (item : Item) (length : I64) : Observed (ForInStep I64) := do
  let stop := pos + length - int 1
  let _ ← ops.setindex target item (nativeIntUnitRange pos stop)
  pure (.yield (stop + int 1))

private noncomputable def vcatAfterRead
    (ops : VcatFillOps Observed Container Element OtherItem OtherLength NotInt Target SetResult)
    (target : Target) (pos : I64) (item : Item) : Observed (ForInStep I64) := do
  let length ← vcatFillInt ops.toInt (← ops.lengthItem item)
  vcatStore ops target pos item length

private noncomputable def vcatTraverse
    (ops : VcatFillOps Observed Container Element OtherItem OtherLength NotInt Target SetResult)
    (target : Target) (input : Input) (keys : List I64) (pos : I64) : Observed Target := do
  let _ ← forIn keys pos fun index position => do
    vcatAfterRead ops target position (← vcatRead ops input index)
  pure target

private theorem vcatTraverse_cons
    (ops : VcatFillOps Observed Container Element OtherItem OtherLength NotInt Target SetResult)
    (target : Target) (input : Input) (index pos : I64) (rest : List I64) :
    vcatTraverse ops target input (index :: rest) pos = (do
      let item ← vcatRead ops input index
      let step ← vcatAfterRead ops target pos item
      match step with
      | .done _ => pure target
      | .yield next => vcatTraverse ops target input rest next) := by
  simp only [vcatTraverse, List.forIn_cons, bind_assoc]
  congr 1
  funext item
  congr 1
  funext step
  cases step <;> simp only [pure_bind]

private theorem vcatStore_checked
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult)
    (input : Input) (target : Target) (count pos length : I64) (done : Nat) (item : Item)
    (world : World) (log : List (VcatFillObservationStep World Event))
    (ready : VcatKnown input target count done pos (log.map VcatFillObservationStep.event))
    (within : (done : Int) + 1 ≤ count.val)
    (block : VcatFillBlockLength input (int ((done : Int) + 1)) item length
      (log.map VcatFillObservationStep.event))
    (next : ForInStep I64 → Observed Target)
    (rest : ∀ answer after,
      let position := int (pos.val + length.val)
      let step : VcatFillObservationStep World Event := ⟨world, after, VcatFillEvent.setindex target item
        (nativeIntUnitRange pos (pos + length - int 1)) (.ok answer)⟩
      let actual := (next (.yield position)).run (after, log ++ [step])
      VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event)) :
    let actual := (vcatStore (observedVcatFillOps ops) target pos item length >>= next).run (world, log)
    VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event) := by
  dsimp only
  simp only [vcatStore, observedVcatFillOps, bind_assoc, pure_bind, vcatRunBind, vcatRunRecord]
  cases h : (ops.setindex target item (nativeIntUnitRange pos (pos + length - int 1))).run world with
  | mk result after =>
      cases result with
      | error error =>
          simp only [vcatLog_snoc]
          exact ready.fail (event := .setindex target item (nativeIntUnitRange pos (pos + length - int 1))
            (.error error)) rfl ⟨length, rfl, within, block, vcatFillNativeRangeAgreement pos length, rfl⟩ rfl
      | ok answer =>
          rw [vcatFillNativeNextPosition]
          exact rest answer after

private theorem vcatAfterRead_checked
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult)
    (input : Input) (target : Target) (count pos index : I64) (done : Nat) (item : Item)
    (world : World) (log : List (VcatFillObservationStep World Event))
    (ready : VcatKnown input target count done pos (log.map VcatFillObservationStep.event))
    (storeCount : VcatFillStoreCount (log.map VcatFillObservationStep.event) = done)
    (lengthCount : VcatFillLengthCount (log.map VcatFillObservationStep.event) = done)
    (getCount : VcatFillGetCount (log.map VcatFillObservationStep.event) = vcatGetTotal input (done + 1))
    (key : index.val = (done : Int) + 1)
    (within : (done : Int) + 1 ≤ count.val)
    (read : VcatFillItemRecorded input index item (log.map VcatFillObservationStep.event))
    (next : ForInStep I64 → Observed Target)
    (rest : ∀ after log' position,
      let events := log'.map VcatFillObservationStep.event
      VcatKnown input target count (done + 1) position events →
      VcatFillStoreCount events = done + 1 → VcatFillLengthCount events = done + 1 →
      VcatFillGetCount events = vcatGetTotal input (done + 1) →
      let actual := (next (.yield position)).run (after, log')
      VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event)) :
    let actual := (vcatAfterRead (observedVcatFillOps ops) target pos item >>= next).run (world, log)
    VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event) := by
  have indexEq : index = int ((done : Int) + 1) := by
    rw [← key]
    exact (Subtype.ext (wrapInt_of_inRange .i64 _ index.property)).symm
  have atLength (result : Except (VcatFillError OtherError) (RuntimeValue OtherLength)) :
      vcatArgAt input target (log.map VcatFillObservationStep.event) (.lengthItem item result) :=
    ⟨lengthCount.trans storeCount.symm, count, index, ready.countRecorded,
      by rw [storeCount, key], by omega, by omega, read⟩
  have checkedStore (converted : I64) (before : World)
      (log' : List (VcatFillObservationStep World Event))
      (pre : VcatKnown input target count done pos (log'.map VcatFillObservationStep.event))
      (stores : VcatFillStoreCount (log'.map VcatFillObservationStep.event) = done)
      (lengths : VcatFillLengthCount (log'.map VcatFillObservationStep.event) = done + 1)
      (gets : VcatFillGetCount (log'.map VcatFillObservationStep.event) = vcatGetTotal input (done + 1))
      (block : VcatFillBlockLength input index item converted
        (log'.map VcatFillObservationStep.event)) :
      let actual := (vcatStore (observedVcatFillOps ops) target pos item converted >>= next).run (before, log')
      VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event) := by
    rw [indexEq] at block
    apply vcatStore_checked ops input target count pos converted done item before log' pre within block
    intro answer after
    dsimp only
    apply rest
    · rw [vcatLog_snoc]
      exact pre.step rfl trivial (fun _ tail =>
        ⟨converted, rfl, within, block, vcatFillNativeRangeAgreement pos converted, tail⟩)
    · rw [vcatLog_snoc, (vcatSnocCounts _ _).1, stores]
    · rw [vcatLog_snoc, (vcatSnocCounts _ _).2.1, lengths] <;> rfl
    · rw [vcatLog_snoc, (vcatSnocCounts _ _).2.2, gets] <;> rfl
  dsimp only
  simp only [vcatAfterRead, bind_assoc, observedVcatFillOps, vcatRunBind
    (recordVcatFillCall (.lengthItem item) (ops.lengthItem item)), vcatRunRecord]
  cases h : (ops.lengthItem item).run world with
  | mk result after =>
      cases result with
      | error error =>
          simp only [vcatLog_snoc]
          exact ready.fail (atLength (.error error)) trivial rfl
      | ok raw =>
          let lengthLog := log ++ [⟨world, after, VcatFillEvent.lengthItem item (.ok raw)⟩]
          let events := log.map VcatFillObservationStep.event
          have lengthReady : VcatKnown input target count done pos
              (lengthLog.map VcatFillObservationStep.event) := by
            rw [vcatLog_snoc]
            exact ready.step (atLength _) trivial (fun _ h => h)
          have lengths : VcatFillLengthCount (lengthLog.map VcatFillObservationStep.event) = done + 1 := by
            rw [vcatLog_snoc, (vcatSnocCounts _ _).2.1, lengthCount]
          have stores : VcatFillStoreCount (lengthLog.map VcatFillObservationStep.event) = done := by
            rw [vcatLog_snoc, (vcatSnocCounts _ _).1, storeCount] <;> rfl
          have gets : VcatFillGetCount (lengthLog.map VcatFillObservationStep.event) =
              vcatGetTotal input (done + 1) := by
            rw [vcatLog_snoc, (vcatSnocCounts _ _).2.2, getCount] <;> rfl
          cases raw with
          | inl length =>
              simp only [vcatFillInt, pure_bind]
              exact checkedStore length after lengthLog lengthReady stores lengths gets
                ⟨events, read, .inl (by rw [vcatLog_snoc])⟩
          | inr other =>
              have atConversion (result : Except (VcatFillError OtherError) (TypeAssertion I64 NotInt)) :
                  vcatArgAt input target (lengthLog.map VcatFillObservationStep.event) (.toInt other result) :=
                .inr ⟨events, item, by rw [vcatLog_snoc]⟩
              simp only [vcatFillInt, assertType, bind_assoc, vcatRunBind
                (recordVcatFillCall (.toInt other) (ops.toInt other)), vcatRunRecord]
              cases hc : (ops.toInt other).run after with
              | mk result lastWorld =>
                  cases result with
                  | error error =>
                      change VcatOutcome input target (.error error)
                        ((lengthLog ++ [VcatFillObservationStep.mk after lastWorld
                          (.toInt other (.error error) : Event)]).map VcatFillObservationStep.event)
                      rw [vcatLog_snoc]
                      exact lengthReady.fail (atConversion (.error error)) trivial rfl
                  | ok asserted =>
                      cases asserted with
                      | rejected value =>
                          change VcatOutcome input target (.error (.inl (.showError .typeError)))
                            ((lengthLog ++ [VcatFillObservationStep.mk after lastWorld
                              (.toInt other (.ok (.rejected value)) : Event)]).map VcatFillObservationStep.event)
                          rw [vcatLog_snoc]
                          exact lengthReady.fail (atConversion (.ok (.rejected value))) trivial rfl
                      | accepted converted =>
                          let convertedLog := lengthLog ++
                            [⟨after, lastWorld, VcatFillEvent.toInt other (.ok (.accepted converted))⟩]
                          change VcatOutcome input target
                            (((vcatStore (observedVcatFillOps ops) target pos item converted >>= next).run
                              (lastWorld, convertedLog)).1)
                            (((vcatStore (observedVcatFillOps ops) target pos item converted >>= next).run
                              (lastWorld, convertedLog)).2.2.map VcatFillObservationStep.event)
                          apply checkedStore
                          · rw [vcatLog_snoc]
                            exact lengthReady.step (atConversion _) trivial (fun _ h => h)
                          · rw [vcatLog_snoc, (vcatSnocCounts _ _).1, stores] <;> rfl
                          · rw [vcatLog_snoc, (vcatSnocCounts _ _).2.1, lengths] <;> rfl
                          · rw [vcatLog_snoc, (vcatSnocCounts _ _).2.2, gets] <;> rfl
                          · exact ⟨events, read, .inr ⟨other, by
                              rw [vcatLog_snoc, vcatLog_snoc, List.append_assoc]; rfl⟩⟩

set_option maxRecDepth 10000 in
private theorem vcatRead_checked
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult)
    (input : Input) (target : Target) (count pos key : I64) (done : Nat)
    (world : World) (log : List (VcatFillObservationStep World Event))
    (ready : VcatKnown input target count done pos (log.map VcatFillObservationStep.event))
    (stores : VcatFillStoreCount (log.map VcatFillObservationStep.event) = done)
    (lengths : VcatFillLengthCount (log.map VcatFillObservationStep.event) = done)
    (gets : VcatFillGetCount (log.map VcatFillObservationStep.event) = vcatGetTotal input done)
    (keyVal : key.val = (done : Int) + 1) (within : (done : Int) + 1 ≤ count.val)
    (next : Item → Observed Target)
    (rest : ∀ item before (log' : List (VcatFillObservationStep World Event)),
      VcatKnown input target count done pos (log'.map VcatFillObservationStep.event) →
      VcatFillStoreCount (log'.map VcatFillObservationStep.event) = done →
      VcatFillLengthCount (log'.map VcatFillObservationStep.event) = done →
      VcatFillGetCount (log'.map VcatFillObservationStep.event) = vcatGetTotal input (done + 1) →
      VcatFillItemRecorded input key item (log'.map VcatFillObservationStep.event) →
      let actual := (next item).run (before, log')
      VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event)) :
    let actual := (vcatRead (observedVcatFillOps ops) input key >>= next).run (world, log)
    VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event) := by
  dsimp only
  let events := log.map VcatFillObservationStep.event
  have keyPositive : 1 ≤ key.val := by rw [keyVal]; omega
  have keyNat : (key.val - 1).toNat = done := by rw [keyVal]; omega
  cases input with
  | tuple fields =>
      have arity : count.val = (fields.values.length : Int) := ready.countRecorded
      have bound : done < fields.values.length := by omega
      have tupleRead : tupleGet fields.values key = .ok fields.values[done] := by
        unfold tupleGet
        rw [if_neg (Int.not_lt.mpr keyPositive), keyNat, List.getElem?_eq_getElem bound]
      simp only [vcatRead, tupleRead, numericFromResult, pure_bind]
      exact rest (.inl fields.values[done]) world log ready stores lengths gets
        ⟨_, rfl, keyPositive, by rw [keyNat, List.getElem?_eq_getElem bound]⟩
  | vector value =>
      have atGet (answer : Except (VcatFillError OtherError) Item) :
          vcatArgAt (.vector value) target events (.getVector value key answer) :=
        ⟨rfl, gets.trans stores.symm, count, ready.countRecorded,
          by rw [stores, keyVal], keyPositive, by rwa [keyVal]⟩
      simp only [vcatRead, observedVcatFillOps, vcatRunBind
        (recordVcatFillCall (.getVector value key) (ops.getVector value key)), vcatRunRecord]
      cases h : (ops.getVector value key).run world with
      | mk result after =>
          cases result with
          | error error =>
              rw [vcatLog_snoc]
              exact ready.fail (atGet (.error error)) trivial rfl
          | ok item =>
              apply rest item after
              · rw [vcatLog_snoc]
                exact ready.step (atGet (.ok item)) trivial (fun _ hf => hf)
              · rw [vcatLog_snoc, (vcatSnocCounts _ _).1, stores] <;> rfl
              · rw [vcatLog_snoc, (vcatSnocCounts _ _).2.1, lengths] <;> rfl
              · rw [vcatLog_snoc, (vcatSnocCounts _ _).2.2, gets] <;> rfl
              · exact ⟨events, vcatLog_snoc log world after _⟩

private theorem vcatTraverse_checked
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult)
    (input : Input) (target : Target) (count : I64) (remaining done : Nat)
    (total : done + remaining = count.val.toNat) (pos : I64)
    (world : World) (log : List (VcatFillObservationStep World Event))
    (ready : VcatKnown input target count done pos (log.map VcatFillObservationStep.event))
    (stores : VcatFillStoreCount (log.map VcatFillObservationStep.event) = done)
    (lengths : VcatFillLengthCount (log.map VcatFillObservationStep.event) = done)
    (gets : VcatFillGetCount (log.map VcatFillObservationStep.event) = vcatGetTotal input done) :
    let actual := (vcatTraverse (observedVcatFillOps ops) target input
      (nativePositions (1 + (done : Int)) remaining) pos).run (world, log)
    VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event) := by
  induction remaining generalizing done pos world log with
  | zero =>
      dsimp only
      simp only [nativePositions, List.range_zero, List.map_nil, vcatTraverse, List.forIn_nil, pure_bind]
      change VcatOutcome input target (.ok target) (log.map VcatFillObservationStep.event)
      refine ⟨ready.args, ?_, fun missing => (missing ⟨count, ready.countRecorded⟩).elim,
        rfl, ready.clean, count, ready.countRecorded, ?_, ?_, ?_⟩
      · intro actual evidence
        rw [vcatCount_unique evidence ready.countRecorded]
        simpa only [List.append_nil] using ready.writes [] trivial
      · omega
      · omega
      · have doneEq : done = count.val.toNat := by omega
        rw [gets, doneEq]
        rfl
  | succ remaining ih =>
      dsimp only
      rw [nativePositions_succ, vcatTraverse_cons]
      let key := int (1 + (done : Int))
      let next : ForInStep I64 → Observed Target := fun step => match step with
        | .done _ => pure target
        | .yield position =>
            vcatTraverse (observedVcatFillOps ops) target input
              (nativePositions (1 + (done : Int) + 1) remaining) position
      have within : (done : Int) + 1 ≤ count.val := by omega
      have keyVal : key.val = (done : Int) + 1 := by
        have hi := count.property.2
        change count.val ≤ 9223372036854775807 at hi
        dsimp only [key]
        rw [Int.add_comm 1 (done : Int)]
        exact native_val_int _ (by omega) (by omega)
      have rest (item : Item) (before : World) (log' : List (VcatFillObservationStep World Event))
          (pre : VcatKnown input target count done pos (log'.map VcatFillObservationStep.event))
          (hstore : VcatFillStoreCount (log'.map VcatFillObservationStep.event) = done)
          (hlen : VcatFillLengthCount (log'.map VcatFillObservationStep.event) = done)
          (hget : VcatFillGetCount (log'.map VcatFillObservationStep.event) = vcatGetTotal input (done + 1))
          (hread : VcatFillItemRecorded input key item (log'.map VcatFillObservationStep.event)) :
          let actual := (vcatAfterRead (observedVcatFillOps ops) target pos item >>= next).run (before, log')
          VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event) := by
        apply vcatAfterRead_checked ops input target count pos key done item before log'
          pre hstore hlen hget keyVal within hread next
        intro after final position
        dsimp only
        intro continuation hs hl hg
        simp only [next]
        rw [show 1 + (done : Int) + 1 = 1 + ((done + 1 : Nat) : Int) by omega]
        exact ih (done + 1) (by omega) position after final continuation hs hl hg
      exact vcatRead_checked ops input target count pos key done world log ready stores lengths gets
        keyVal within (fun item => vcatAfterRead (observedVcatFillOps ops) target pos item >>= next) rest

private theorem vcatUnknown_error {value : Container} {target : Target}
    {prior : List Event} {last : Event} {error : VcatFillError OtherError}
    (args : VcatFillArgumentProvenance (.vector value) target prior)
    (clean : VcatClean prior) (atLast : vcatArgAt (.vector value) target prior last)
    (noCount : ∀ count, ¬ VcatFillCountRecorded (.vector value) (prior ++ [last]) count)
    (noStore : VcatFillStoreCount (prior ++ [last]) = 0)
    (failure : VcatFillEventFailure error last) :
    VcatOutcome (.vector value) target (.error error) (prior ++ [last]) :=
  ⟨prefixEvents_snoc (valid := vcatArgAt (.vector value) target) args atLast,
    fun count evidence => (noCount count evidence).elim, fun _ => noStore,
    prior, last, rfl, clean, failure⟩

private theorem vcatStart
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult)
    (target : Target) (input : Input) (count : I64) (world : World)
    (log : List (VcatFillObservationStep World Event))
    (ready : VcatKnown input target count 0 (int 1) (log.map VcatFillObservationStep.event))
    (stores : VcatFillStoreCount (log.map VcatFillObservationStep.event) = 0)
    (lengths : VcatFillLengthCount (log.map VcatFillObservationStep.event) = 0)
    (gets : VcatFillGetCount (log.map VcatFillObservationStep.event) = 0) :
    let actual := (vcatTraverse (observedVcatFillOps ops) target input
      (numericOneTo count) (int 1)).run (world, log)
    VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event) := by
  have indices : numericOneTo count = nativePositions (1 + (0 : Int)) count.val.toNat := by
    unfold numericOneTo nativePositions
    apply List.map_congr_left
    intro k _
    rw [vcatNativeAdd]
    congr 1
    omega
  dsimp only
  rw [indices]
  apply vcatTraverse_checked ops input target count count.val.toNat 0 (Nat.zero_add _) (int 1)
    world log ready stores lengths
  cases input <;> exact gets

private theorem vcatSource
    (ops : VcatFillOps Observed Container Element OtherItem OtherLength NotInt Target SetResult)
    (target : Target) (input : Input) :
    JuliaLean.base.abstractarray.Models2Group6.typedVcatFillConverted ops target input = (do
      let length ← match input with
        | .tuple fields => pure (.inl (tupleFieldCount fields))
        | .vector value => ops.lengthVector value
      let count ← vcatFillInt ops.toInt length
      vcatTraverse ops target input (numericOneTo count) (int 1)) := by
  cases input <;> simp only [JuliaLean.base.abstractarray.Models2Group6.typedVcatFillConverted,
    JuliaLean.base.abstractarray.typedVcatFill, vcatTraverse, vcatAfterRead, vcatRead, vcatStore,
    bind_assoc, pure_bind]

set_option maxHeartbeats 1000000 in
private theorem vcatFill_checked
    (ops : VcatFillOps (VcatFillEffect World OtherError)
      Container Element OtherItem OtherLength NotInt Target SetResult)
    (target : Target) (input : Input) (initial : World) :
    let actual := (JuliaLean.base.abstractarray.Models2Group6.typedVcatFillConverted
      (observedVcatFillOps ops) target input).run (initial, [])
    VcatOutcome input target actual.1 (actual.2.2.map VcatFillObservationStep.event) := by
  dsimp only
  rw [vcatSource]
  cases input with
  | tuple fields =>
      have hbound := fields.nativeArity
      have hcount : VcatFillCountRecorded (.tuple fields) ([] : List Event) (tupleFieldCount fields) :=
        native_val_int _ (by omega) (by omega)
      simp only [pure_bind, vcatFillInt]
      exact vcatStart ops target (.tuple fields) (tupleFieldCount fields) initial []
        ⟨prefixEvents_nil _, (fun _ h => nomatch h), hcount, fun _ h => h⟩ rfl rfl rfl
  | vector value =>
      have args0 : VcatFillArgumentProvenance (.vector value) target ([] : List Event) :=
        prefixEvents_nil _
      have clean0 : VcatClean ([] : List Event) := fun _ h => nomatch h
      have start (count : I64) (world : World) (log : List (VcatFillObservationStep World Event))
          (args : VcatFillArgumentProvenance (.vector value) target (log.map VcatFillObservationStep.event))
          (clean : VcatClean (log.map VcatFillObservationStep.event))
          (recorded : VcatFillCountRecorded (.vector value) (log.map VcatFillObservationStep.event) count)
          (writes : VcatWrites (.vector value) target count 0 (int 1) (log.map VcatFillObservationStep.event))
          (stores : VcatFillStoreCount (log.map VcatFillObservationStep.event) = 0)
          (lengths : VcatFillLengthCount (log.map VcatFillObservationStep.event) = 0)
          (gets : VcatFillGetCount (log.map VcatFillObservationStep.event) = 0) :=
        vcatStart ops target (.vector value) count world log ⟨args, clean, recorded, writes⟩ stores lengths gets
      simp only [observedVcatFillOps, vcatRunBind
        (recordVcatFillCall (.lengthVector value) (ops.lengthVector value)), vcatRunRecord, List.nil_append]
      cases h : (ops.lengthVector value).run initial with
      | mk result after =>
          cases result with
          | error error =>
              exact vcatUnknown_error (last := .lengthVector value (.error error)) args0 clean0 ⟨rfl, rfl⟩
                (by intro count hc; rcases hc with ⟨_, he⟩ | ⟨_, _, he⟩ <;> cases he) rfl rfl
          | ok raw =>
              have args1 : VcatFillArgumentProvenance (.vector value) target
                  [VcatFillEvent.lengthVector value (.ok raw)] :=
                prefixEvents_snoc (valid := vcatArgAt (.vector value) target) args0 ⟨rfl, rfl⟩
              have clean1 : VcatClean [VcatFillEvent.lengthVector value (.ok raw)] :=
                success_snoc clean0 trivial
              cases raw with
              | inl count =>
                  simp only [vcatFillInt, pure_bind]
                  exact start count after [⟨initial, after, .lengthVector value (.ok (.inl count))⟩]
                    args1 clean1 (.inl ⟨[], rfl⟩) (fun _ h => h) rfl rfl rfl
              | inr other =>
                  let first : Event := .lengthVector value (.ok (.inr other))
                  have atConversion (answer : Except (VcatFillError OtherError) (TypeAssertion I64 NotInt)) :
                      vcatArgAt (.vector value) target [first] (.toInt other answer) :=
                    .inl ⟨[], value, rfl⟩
                  simp only [vcatFillInt, assertType, bind_assoc, vcatRunBind
                    (recordVcatFillCall (.toInt other) (ops.toInt other)), vcatRunRecord]
                  cases hc : (ops.toInt other).run after with
                  | mk result final =>
                      cases result with
                      | error error =>
                          exact vcatUnknown_error args1 clean1 (atConversion (.error error))
                            (by intro count hh; rcases hh with ⟨_, he⟩ | ⟨_, _, he⟩ <;> cases he) rfl rfl
                      | ok asserted =>
                          cases asserted with
                          | rejected result =>
                              exact vcatUnknown_error args1 clean1 (atConversion (.ok (.rejected result)))
                                (by intro count hh; rcases hh with ⟨_, he⟩ | ⟨_, _, he⟩ <;> cases he) rfl rfl
                          | accepted count =>
                              exact start count final [⟨initial, after, first⟩,
                                ⟨after, final, .toInt other (.ok (.accepted count))⟩]
                                (prefixEvents_snoc (valid := vcatArgAt (.vector value) target)
                                  args1 (atConversion _))
                                (success_snoc clean1 trivial) (.inr ⟨other, [], rfl⟩)
                                (fun _ h => h) rfl rfl rfl

theorem typedVcatFillConvertedBlockPrefix_proven : TypedVcatFillConvertedBlockPrefix := by
  intro W Err C E O L N T S ops target input initial
  exact ⟨typedVcatFill_worldContinuity ops target input initial,
    vcatFill_checked ops target input initial⟩

theorem typedVcatFillConvertedBlockPrefixReasonable_proven : TypedVcatFillConvertedBlockPrefixReasonable :=
  TypedVcatFillConvertedBlockPrefixReasonable_weaken typedVcatFillConvertedBlockPrefix_proven

end VcatFillProof

end VcatFillObservation

end JuliaLean.Proofs.base.abstractarray.Models2Group6
