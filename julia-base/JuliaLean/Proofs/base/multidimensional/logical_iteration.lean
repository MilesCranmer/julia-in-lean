import JuliaLean.Proofs.base.multidimensional.except_decidability

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry
namespace Models1Group6
/-!
Independent Boolean-mask protocol properties. The trace contract
quantifies over every constructible tuple, raw axis/equality value, custom action,
error and represented mutable state. No equality, ismissing, purity or success
law is assumed. It constrains observable request order, truth-context behavior
and state/error accounting without copying the recursive implementation.
-/

namespace NativeLogical

abbrev Mask := JuliaLean.base.multidimensional.Models1Group6.NativeLogical.Mask
abbrev ElementType := JuliaLean.base.multidimensional.Models1Group6.NativeLogical.ElementType
abbrev Value := JuliaLean.base.multidimensional.Models1Group6.NativeLogical.Value

/-- Necessary representation invariants of the initialized native Array{Bool}
storage projection. A Julia type's dimension tuple has machine arity; native
Bool storage has nonnegative length strictly below typemax(Int), the runtime
GenericMemory address-width limit (ordinary allocation is stricter by one,
while unsafe_wrap uses this limit). Rank-zero arrays have exactly one element.

The input is already an initialized array snapshot. This condition is not an
allocator-success promise or a claim that arbitrary handle/storage pairs
construct a native array. It permits every initialized storage projection in
this declared native scope, including empty positive-rank arrays. The bound
ensures the supplied word/tail count loops' Nat indices agree with their Julia
Int counterparts without imposing a separate arithmetic no-overflow premise.
Source: base/boot.jl:82-85,812-833; base/essentials.jl:12-13,1296;
src/genericmemory.c:27,55-73 and the supplied unsafe_wrap size validation. -/
def MaskRepresentation {Handle : Type} {rank : Nat} (mask : Mask Handle rank) : Prop :=
  (rank : Int) ≤ IntTy.max .i64 ∧
  (mask.storage.elements.length : Int) < IntTy.max .i64 ∧
  (rank = 0 → mask.storage.elements.length = 1)

/-- Valid CartesianIndex rank in an explicit element-type token. `other`
already denotes an actual Julia type token at the representation boundary;
invalid/non-type type-instantiation inputs are not represented by this
partial native constructor domain. -/
def ElementTypeRepresentation {Other : Type} : ElementType Other → Prop
  | .cartesian rank => (rank : Int) ≤ IntTy.max .i64
  | _ => True

/-- Mathematical number of true storage cells, independent of the model's
byte packing, eight-byte masks, popcounts, native arithmetic and tail loop.
Source: the LogicalIndex documentation at base/multidimensional.jl:826-833. -/
def TrueCount (values : List Bool) : Nat := (values.filter id).length

/-- Independent constructor invariant: successful construction retains the
original mask identity and both selected type parameters, caches exactly the
number of true cells, and has the corresponding one-dimensional size. This
does not assume successful execution; an error is incompatible with the
required existential outcome in this initialized native domain.

The handle equality captures the constructor's alias-preservation obligation.
The cached sum is a construction-time value; this statement does not assert
that later mask mutation changes or recomputes that sum.
Source: base/multidimensional.jl:826-842. -/
def ConstructorResult {Handle Other : Type} {rank : Nat}
    (mask : Mask Handle rank) (elementType : ElementType Other)
    (actual : Result (Value Handle Other)) : Prop :=
  ∃ result : Value Handle Other,
    actual = .ok result ∧
    result.elementType = elementType ∧
    result.maskRank = rank ∧
    result.fields.mask = mask.handle ∧
    result.fields.sum.val = (TrueCount mask.storage.elements : Int) ∧
    logicalSize result.fields = [JInt.wrap .i64 (TrueCount mask.storage.elements)]

/-- Source837's complete declared initialized native storage projection obeys
the documented true-count/cache/identity/type/size invariant. Only actual
representation conditions are premises; count success or count correctness
is not assumed. The full AbstractArray signature remains blocked outside
this explicitly partial domain.
Source: base/multidimensional.jl:826-837,842. -/
def InnerCorrect : Prop :=
  ∀ (Handle Other : Type) (rank : Nat) (mask : Mask Handle rank)
    (elementType : ElementType Other),
    MaskRepresentation mask → ElementTypeRepresentation elementType →
    ConstructorResult mask elementType
      (JuliaLean.base.multidimensional.Models1Group6.NativeLogical.inner elementType mask)

/-- Source839's native Vector{Bool} projection selects Int, retains the input
mask identity and caches exactly the true count. The partial native scope
does not cover the full AbstractVector method.
Source: base/multidimensional.jl:826-839,842. -/
def VectorCorrect : Prop :=
  ∀ (Handle Other : Type) (mask : Mask Handle 1),
    MaskRepresentation mask →
    ConstructorResult mask (.machineInt : ElementType Other)
      (JuliaLean.base.multidimensional.Models1Group6.NativeLogical.vector mask)

/-- The explicitly selected source840 body uses CartesianIndex{rank}; rank
zero, empty positive-rank arrays and an explicit rank-one invocation are all
included. Public overload selection gives source839 priority at rank one.
Source: base/multidimensional.jl:826-840,842. -/
def ArrayCorrect : Prop :=
  ∀ (Handle Other : Type) (rank : Nat) (mask : Mask Handle rank),
    MaskRepresentation mask →
    ConstructorResult mask (.cartesian rank : ElementType Other)
      (JuliaLean.base.multidimensional.Models1Group6.NativeLogical.array mask)

/-- Source841's native Bool-array projection honors the explicit Int element
type and the documented true-count/cache/identity/size invariant at every
valid rank. Non-Bool and custom AbstractArray cases remain blocked.
Source: base/multidimensional.jl:826-841,842. -/
def ExplicitIntCorrect : Prop :=
  ∀ (Handle Other : Type) (rank : Nat) (mask : Mask Handle rank),
    MaskRepresentation mask →
    ConstructorResult mask (.machineInt : ElementType Other)
      (JuliaLean.base.multidimensional.Models1Group6.NativeLogical.explicitInt mask)

end NativeLogical


/-!
Independent native947-949 contracts.
-/

namespace NativeLogicalIndices

abbrev ArrayRef := JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIndices.ArrayRef

/-- Independent element-type choice of ordinary LogicalIndex(mask): native
vectors select Int, other ranks select CartesianIndex{rank}. This is metadata
dispatch only; it does not call any constructor or count implementation.
Source: base/multidimensional.jl:839-840. -/
def DefaultElement {Other : Type} (rank : Nat) : NativeLogical.ElementType Other :=
  if rank = 1 then .machineInt else .cartesian rank

/-- Source949 retains the original initialized native mask and caches its
mathematical true-cell count with Int element type, for every value of its
unused A argument. The reused independent constructor contract also fixes
mask rank and logical size. Only the established native mask representation
conditions are assumed; target shape, bounds, constructor success and count
correctness are not premises. Source: base/multidimensional.jl:949,826-842. -/
def LinearStyleCorrect : Prop :=
  ∀ (A Handle Other : Type) (rank : Nat) (array : A)
    (mask : NativeLogical.Mask Handle rank),
    NativeLogical.MaskRepresentation mask →
    NativeLogical.ConstructorResult mask (.machineInt :
      NativeLogical.ElementType Other)
      (JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIndices.linearStyle array mask)

/-- Source948's native default-to_index chain chooses Int only for an actual
vector mask, preserving CartesianIndex{rank} for rank zero and every other
rank. It retains original identity and mathematical true count. This tests
the ordinary constructor dispatch rather than comparing two implementations
of maybe-linear conversion. Source: base/multidimensional.jl:948,839-840;
base/indices.jl:243,260. -/
def DefaultStyleCorrect : Prop :=
  ∀ (Target Handle Other : Type) (rank : Nat) (array : ArrayRef Target)
    (mask : NativeLogical.Mask Handle rank),
    NativeLogical.MaskRepresentation mask →
    NativeLogical.ConstructorResult mask (DefaultElement (Other := Other) rank)
      (JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIndices.defaultStyle array mask)

/-- Source947 on a native Array target always returns exactly one logical
index with native Int element type, even when the mask is not a vector.
The value retains the actual mask handle, rank, mathematical true count and
logical size. This distinguishes the linear optimization from ordinary
to_index, which chooses CartesianIndex for a non-vector mask. No target/mask
shape relation or bound is assumed; this source method performs none.
The fixed singleton arity is stated explicitly and requires no growth bound.
Source: base/multidimensional.jl:947-949; base/indices.jl:94-98. -/
def SingletonLinearCorrect : Prop :=
  ∀ (Target Handle Other : Type) (rank : Nat) (array : ArrayRef Target)
    (mask : NativeLogical.Mask Handle rank),
    NativeLogical.MaskRepresentation mask →
    ∃ value : NativeLogical.Value Handle Other,
      JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIndices.singleton array mask =
        .ok [value] ∧
      NativeLogical.ConstructorResult mask .machineInt (.ok value)

end NativeLogicalIndices


/-!
Independent contracts for required native LogicalIndex collection
iteration transitions. Pending is an explicit continuation, never a Julia return;
these are partial dependencies for assigned844/845 through843.
-/

namespace NativeLogicalIteration

abbrev LinearRange :=
  JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIteration.LinearRange
abbrev EntryState :=
  JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIteration.EntryState
abbrev StoredState :=
  JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIteration.StoredState
abbrev Progress :=
  JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIteration.Progress
abbrev ScanResult :=
  JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIteration.ScanResult

/-- The supplied stable storage snapshot belongs to the same actual vector
mask retained by the LogicalIndex value. Its rank metadata agrees with that
receiver. No condition relates cached count to current mask contents: mutation
before the snapshot can make that cache stale. -/
def Coherent {Handle Other : Type} (mask : NativeLogical.Mask Handle 1)
    (logical : NativeLogical.Value Handle Other) : Prop :=
  logical.maskRank = 1 ∧ logical.fields.mask = mask.handle

/-- Independent native range candidate relation. Explicit iterator states
denote the last emitted coordinate; the mathematical successor is reduced
once modulo Int64. Initial iteration starts at one when the stored range is
nonempty. No model iterator, step, getter or arithmetic helper is called.
Source: base/indices.jl:522; range.jl:935-943. -/
def Candidate (range : LinearRange) (cursor : Option I64) (index : I64) : Prop :=
  match cursor with
  | none => 1 ≤ range.axis.stop.val ∧ index.val = 1
  | some previous => previous.val ≠ range.axis.stop.val ∧
      index = JInt.wrap .i64 (previous.val + 1)

/-- Independent stop condition for the represented native iterator.
Source: base/range.jl:935-943. -/
def Exhausted (range : LinearRange) (cursor : Option I64) : Prop :=
  match cursor with
  | none => range.axis.stop.val < 1
  | some previous => previous.val = range.axis.stop.val

/-- Mathematical observation of one initialized storage cell. Both interval
bounds and zero-based position are explicit; this does not call vectorGet.
Source: base/essentials.jl:1073-1077. -/
def Cell {Handle : Type} (mask : NativeLogical.Mask Handle 1) (index : I64)
    (value : Bool) : Prop :=
  1 ≤ index.val ∧ index.val ≤ (mask.storage.elements.length : Int) ∧
    mask.storage.elements[(index.val - 1).toNat]? = some value

/-- A rejected checked read is exactly an index outside the actual current
storage interval, independently of the saved iterator's stop or cached count.
Source: base/essentials.jl:1073-1077. -/
def OutsideStorage {Handle : Type} (mask : NativeLogical.Mask Handle 1) (index : I64) : Prop :=
  index.val < 1 ∨ (mask.storage.elements.length : Int) < index.val

/-- The yielded/pending tuple retains its exact iterator and last emitted
coordinate, while n+1 is one mathematical successor reduced modulo Int64.
Source: base/multidimensional.jl:865,869. -/
def StateMatches (originalOrdinal : I64) (range : LinearRange) (index : I64)
    (state : StoredState) : Prop :=
  state.ordinal = JInt.wrap .i64 (originalOrdinal.val + 1) ∧
    state.range = range ∧ state.cursor = index

/-- Full observational classification of a closed native scan transition.
True cells yield; false cells retain an explicit pending continuation; iterator
exhaustion raises TypeError; an out-of-storage candidate raises the original
BoundsError channel. No other result/error is admitted. Pending preserves the
lexical original n separately from the wrapped tuple counter.

This is a flat candidate/cell/state relation, not a recursive scan or copy of
the model's iterator/getindex algorithm. All native input extrema, negative
unchecked range stops and arbitrary stored counters are retained.
Source: base/multidimensional.jl:864-871. -/
def StepContract {Handle : Type} (mask : NativeLogical.Mask Handle 1)
    (originalOrdinal : I64) (range : LinearRange) (cursor : Option I64)
    (actual : ScanResult Progress) : Prop :=
  (∀ index state,
    actual = .ok (.yielded index state) ↔
      Candidate range cursor index ∧ Cell mask index true ∧
        StateMatches originalOrdinal range index state) ∧
  (∀ retained state,
    actual = .ok (.pending retained state) ↔
      retained = originalOrdinal ∧ Candidate range cursor state.cursor ∧
        Cell mask state.cursor false ∧
        StateMatches originalOrdinal range state.cursor state) ∧
  (actual = .error (.inr .typeError) ↔ Exhausted range cursor) ∧
  (actual = .error (.inr (.array .bounds)) ↔
    ∃ index, Candidate range cursor index ∧ OutsideStorage mask index) ∧
  (actual = .error (.inr .typeError) ∨
    actual = .error (.inr (.array .bounds)) ∨
    (∃ index state, actual = .ok (.yielded index state)) ∨
    (∃ retained state, actual = .ok (.pending retained state)))

/-- The documented cached-count entry gate followed by the independent
candidate/cell/state relation. The cache is an arbitrary stored Int; it is
not required to equal the number of current true cells or iterator length.
Source: base/multidimensional.jl:859-872. -/
def EntryContract {Handle : Type} (mask : NativeLogical.Mask Handle 1)
    (cachedCount : I64) (state : EntryState) (actual : ScanResult Progress) : Prop :=
  if cachedCount.val < state.ordinal.val then actual = .ok .done
  else StepContract mask state.ordinal state.range state.cursor actual

/-- Source859's native entry prefix meets the complete independent contract
over its declared stable initialized vector domain, with every native counter,
native rank-one LinearIndices object and absent/present native iterator state.
Only actual native storage and mask-identity/rank conditions are assumed.
There is no matching-cache, in-bounds, success or no-overflow premise.
Source: base/multidimensional.jl:859-872. -/
def EntryPrefixProtocol : Prop :=
  ∀ (Handle Other : Type) (mask : NativeLogical.Mask Handle 1)
    (logical : NativeLogical.Value Handle Other) (state : EntryState),
    NativeLogical.MaskRepresentation mask → Coherent mask logical →
    EntryContract mask logical.fields.sum state
      (JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIteration.entryPrefix
        mask logical state)

/-- Source851's native setup uses the current vector storage length for its
new index iterator and native one for n. The original cached count remains
arbitrary. The model is checked against the independent prefix contract,
not by comparing it with another wrapper or by assuming count correctness.
Source: base/multidimensional.jl:851-854. -/
def FirstPrefixProtocol : Prop :=
  ∀ (Handle Other : Type) (mask : NativeLogical.Mask Handle 1)
    (logical : NativeLogical.Value Handle Other),
    NativeLogical.MaskRepresentation mask → Coherent mask logical →
    logical.elementType = .machineInt →
    let range : LinearRange := ⟨⟨JInt.wrap .i64 (mask.storage.elements.length : Int)⟩⟩
    EntryContract mask logical.fields.sum ⟨int 1, range, none⟩
      (JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIteration.firstPrefix mask logical)

/-- A pending while iteration always uses the retained original n, regardless
of the n+1 currently stored in its tuple, and never re-enters the cached-count
guard. Exhausted native iterator state raises the tuple-assertion TypeError
before any mask read. This covers every represented continuation, including
counter wraparound and stale iterator stops, without an arbitrary fuel limit.
Source: base/multidimensional.jl:867-871. -/
def ContinuationProtocol : Prop :=
  ∀ (Handle : Type) (mask : NativeLogical.Mask Handle 1)
    (originalOrdinal : I64) (state : StoredState),
    NativeLogical.MaskRepresentation mask →
    StepContract mask originalOrdinal state.range (some state.cursor)
      (JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIteration.resume
        mask originalOrdinal state) ∧
    (state.cursor.val = state.range.axis.stop.val →
      JuliaLean.base.multidimensional.Models1Group6.NativeLogicalIteration.resume
        mask originalOrdinal state = .error (.inr .typeError))

end NativeLogicalIteration

end Models1Group6
section

namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6

namespace pr_Scan

open JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIteration

theorem lt_i64 (x y : I64) : JuliaLean.base.int.lt x y = decide (x.val < y.val) :=
  JuliaLean.Proofs.base.int.lt_eq x y

theorem eq_i64 (x y : I64) : JuliaLean.base.int.eq x y = decide (x.val = y.val) :=
  JuliaLean.Proofs.base.int.eq_eq x y

theorem add_i64 (x y : I64) :
    JuliaLean.base.int.add x y = JInt.wrap .i64 (x.val + y.val) := by
  apply Subtype.ext
  exact JuliaLean.Proofs.base.int.add_int_val x y

theorem one_val : (int 1).val = 1 := by decide

theorem add_one (x : I64) :
    JuliaLean.base.int.add x (int 1) = JInt.wrap .i64 (x.val + 1) := by
  rw [add_i64, one_val]

theorem convert_i64 (x : I64) : JuliaLean.base.int.convert .i64 x = .ok x := by
  unfold JuliaLean.base.int.convert JInt.convert
  simp only [x.property, and_self, dite_true]

theorem range_convert_i64 (x : I64) :
    JuliaLean.base.range.JConvert.convert (T := I64) x = .ok x := by
  change JuliaLean.base.range.liftJl (JuliaLean.base.int.convert .i64 x) = .ok x
  rw [convert_i64]
  rfl

def nextIndex : Option I64 → I64
  | none => int 1
  | some previous => JInt.wrap .i64 (previous.val + 1)

theorem candidate_iff (range : LinearRange) (cursor : Option I64) (index : I64) :
    Candidate range cursor index ↔ ¬ Exhausted range cursor ∧ index = nextIndex cursor := by
  cases cursor with
  | none =>
    simp only [Candidate, Exhausted, nextIndex]
    constructor
    · intro h
      exact ⟨by omega, Subtype.ext (h.2.trans one_val.symm)⟩
    · intro h
      exact ⟨by omega, (congrArg Subtype.val h.2).trans one_val⟩
  | some previous => rfl

theorem stateMatches_iff (originalOrdinal : I64) (range : LinearRange) (index : I64)
    (state : StoredState) :
    StateMatches originalOrdinal range index state ↔
      state = ⟨JInt.wrap .i64 (originalOrdinal.val + 1), range, index⟩ := by
  cases state
  simp only [StateMatches, NativeLogicalIteration.StoredState.mk.injEq]


theorem iterate_none (range : LinearRange) :
    NativeLogicalIteration.iterateLinear range none =
      if range.axis.stop.val < 1 then .ok none else .ok (some (int 1, int 1)) := by
  simp only [NativeLogicalIteration.iterateLinear, NativeLogicalIteration.linearFields,
    List.headD_cons, JuliaLean.base.range.length_OneTo_bigints,
    JuliaLean.base.range.unchecked_oneto, JuliaLean.base.range.iterate_OrdinalRange,
    JuliaLean.base.range.isempty_AbstractUnitRange, JuliaLean.base.range.first_OneTo,
    NativeSimd.axisLast, JuliaLean.base.range.last_OrdinalRange,
    range_convert_i64, lt_i64, one_val, Pure.pure, Except.pure, Bind.bind,
    Except.bind, decide_eq_true_eq]

theorem step_one : JuliaLean.base.int.sub (int 1) (int 0) = int 1 := by decide

theorem iterate_some (range : LinearRange) (previous : I64) :
    NativeLogicalIteration.iterateLinear range (some previous) =
      if previous.val = range.axis.stop.val then .ok none
      else .ok (some (nextIndex (some previous), nextIndex (some previous))) := by
  simp only [NativeLogicalIteration.iterateLinear, NativeLogicalIteration.linearFields,
    List.headD_cons, JuliaLean.base.range.length_OneTo_bigints,
    JuliaLean.base.range.unchecked_oneto, JuliaLean.base.range.iterate_OrdinalRange_state,
    NativeSimd.axisLast, JuliaLean.base.range.last_OrdinalRange,
    JuliaLean.base.range.step_AbstractUnitRange, step_one,
    range_convert_i64, eq_i64, add_one, nextIndex, Pure.pure, Except.pure, Bind.bind,
    Except.bind, decide_eq_true_eq]

theorem exhausted_iterate (range : LinearRange) (cursor : Option I64)
    (h : Exhausted range cursor) :
    NativeLogicalIteration.iterateLinear range cursor = .ok none := by
  cases cursor with
  | none =>
    change range.axis.stop.val < 1 at h
    rw [iterate_none, if_pos h]
  | some previous =>
    change previous.val = range.axis.stop.val at h
    rw [iterate_some, if_pos h]

theorem candidate_iterate (range : LinearRange) (cursor : Option I64)
    (h : ¬ Exhausted range cursor) :
    NativeLogicalIteration.iterateLinear range cursor =
      .ok (some (nextIndex cursor, nextIndex cursor)) := by
  cases cursor with
  | none =>
    change ¬ range.axis.stop.val < 1 at h
    rw [iterate_none, if_neg h]
    rfl
  | some previous =>
    change previous.val ≠ range.axis.stop.val at h
    rw [iterate_some, if_neg h]

theorem read_cell {Handle : Type} (mask : NativeLogical.Mask Handle 1) (index : I64)
    (value : Bool) (h : Cell mask index value) :
    NativeLogicalIteration.readMask mask index = .ok value := by
  unfold NativeLogicalIteration.readMask vectorRead JuliaLean.base.array.vectorGet
  rw [if_pos ⟨h.1, h.2.1⟩, h.2.2]
  rfl

theorem read_outside {Handle : Type} (mask : NativeLogical.Mask Handle 1) (index : I64)
    (h : OutsideStorage mask index) :
    NativeLogicalIteration.readMask mask index = .error (.inr (.array .bounds)) := by
  unfold NativeLogicalIteration.readMask vectorRead JuliaLean.base.array.vectorGet
  rw [if_neg (show ¬ (1 ≤ index.val ∧ index.val ≤ (mask.storage.elements.length : Int)) by
    unfold OutsideStorage at h
    omega)]
  rfl

theorem get_exists {Value : Type} (values : List Value) (index : Nat)
    (h : index < values.length) : ∃ value, values[index]? = some value := by
  induction values generalizing index with
  | nil => simp only [List.length_nil] at h; omega
  | cons first rest ih =>
    cases index with
    | zero => exact ⟨first, rfl⟩
    | succ index =>
      obtain ⟨value, hv⟩ := ih index (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using h)
      exact ⟨value, hv⟩

theorem read_cases {Handle : Type} (mask : NativeLogical.Mask Handle 1) (index : I64) :
    OutsideStorage mask index ∨ Cell mask index true ∨ Cell mask index false := by
  by_cases h : 1 ≤ index.val ∧ index.val ≤ (mask.storage.elements.length : Int)
  · obtain ⟨value, hv⟩ := get_exists mask.storage.elements (index.val - 1).toNat (by omega)
    cases value with
    | false => exact .inr (.inr ⟨h.1, h.2, hv⟩)
    | true => exact .inr (.inl ⟨h.1, h.2, hv⟩)
  · exact .inl (by unfold OutsideStorage; omega)

theorem cell_not_outside {Handle : Type} {mask : NativeLogical.Mask Handle 1}
    {index : I64} {value : Bool} (h : Cell mask index value) : ¬ OutsideStorage mask index := by
  unfold Cell OutsideStorage at *
  omega

theorem cell_unique {Handle : Type} {mask : NativeLogical.Mask Handle 1}
    {index : I64} {left right : Bool} (hl : Cell mask index left) (hr : Cell mask index right) :
    left = right := by
  exact Option.some.inj (hl.2.2.symm.trans hr.2.2)

theorem scan_exhausted {Handle : Type} (mask : NativeLogical.Mask Handle 1)
    (ordinal : I64) (range : LinearRange) (cursor : Option I64)
    (h : Exhausted range cursor) :
    NativeLogicalIteration.scanStep mask ordinal range cursor = .error (.inr .typeError) := by
  rw [NativeLogicalIteration.scanStep, exhausted_iterate range cursor h]
  rfl

theorem scan_cell {Handle : Type} (mask : NativeLogical.Mask Handle 1)
    (ordinal : I64) (range : LinearRange) (cursor : Option I64) (value : Bool)
    (hc : ¬ Exhausted range cursor) (hv : Cell mask (nextIndex cursor) value) :
    NativeLogicalIteration.scanStep mask ordinal range cursor =
      .ok (if value then .yielded (nextIndex cursor)
        ⟨JInt.wrap .i64 (ordinal.val + 1), range, nextIndex cursor⟩
      else .pending ordinal ⟨JInt.wrap .i64 (ordinal.val + 1), range, nextIndex cursor⟩) := by
  rw [NativeLogicalIteration.scanStep, candidate_iterate range cursor hc]
  simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [read_cell mask _ value hv, add_one]
  cases value <;> rfl

theorem scan_outside {Handle : Type} (mask : NativeLogical.Mask Handle 1)
    (ordinal : I64) (range : LinearRange) (cursor : Option I64)
    (hc : ¬ Exhausted range cursor) (hv : OutsideStorage mask (nextIndex cursor)) :
    NativeLogicalIteration.scanStep mask ordinal range cursor = .error (.inr (.array .bounds)) := by
  rw [NativeLogicalIteration.scanStep, candidate_iterate range cursor hc]
  simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [read_outside mask _ hv]


theorem step_contract {Handle : Type} (mask : NativeLogical.Mask Handle 1)
    (ordinal : I64) (range : LinearRange) (cursor : Option I64) :
    StepContract mask ordinal range cursor
      (NativeLogicalIteration.scanStep mask ordinal range cursor) := by
  by_cases exhausted : Exhausted range cursor
  · rw [scan_exhausted mask ordinal range cursor exhausted]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro index state
      constructor
      · intro h; cases h
      · intro h
        exact False.elim (((candidate_iff range cursor index).mp h.1).1 exhausted)
    · intro retained state
      constructor
      · intro h; cases h
      · intro h
        exact False.elim (((candidate_iff range cursor state.cursor).mp h.2.1).1 exhausted)
    · exact ⟨fun _ => exhausted, fun _ => rfl⟩
    · constructor
      · intro h; cases h
      · rintro ⟨index, hc, _⟩
        exact False.elim (((candidate_iff range cursor index).mp hc).1 exhausted)
    · exact .inl rfl
  · have candidate : ∀ index, Candidate range cursor index ↔ index = nextIndex cursor := by
      intro index
      rw [candidate_iff]
      exact ⟨fun h => h.2, fun h => ⟨exhausted, h⟩⟩
    rcases read_cases mask (nextIndex cursor) with outside | positive | negative
    · rw [scan_outside mask ordinal range cursor exhausted outside]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro index state
        constructor
        · intro h; cases h
        · intro h
          have hi := (candidate index).mp h.1
          subst index
          exact False.elim (cell_not_outside h.2.1 outside)
      · intro retained state
        constructor
        · intro h; cases h
        · intro h
          have hi := (candidate state.cursor).mp h.2.1
          have hc := h.2.2.1
          rw [hi] at hc
          exact False.elim (cell_not_outside hc outside)
      · constructor
        · intro h; cases h
        · intro h; exact False.elim (exhausted h)
      · exact ⟨fun _ => ⟨nextIndex cursor, (candidate _).mpr rfl, outside⟩, fun _ => rfl⟩
      · exact .inr (.inl rfl)
    · rw [scan_cell mask ordinal range cursor true exhausted positive]
      change StepContract mask ordinal range cursor (.ok (.yielded (nextIndex cursor)
        ⟨JInt.wrap .i64 (ordinal.val + 1), range, nextIndex cursor⟩))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro index state
        constructor
        · intro h
          have hp := NativeLogicalIteration.Progress.yielded.inj (Except.ok.inj h)
          rcases hp with ⟨rfl, rfl⟩
          exact ⟨(candidate _).mpr rfl, positive, (stateMatches_iff _ _ _ _).mpr rfl⟩
        · intro h
          have hi := (candidate index).mp h.1
          subst index
          have hs := (stateMatches_iff _ _ _ _).mp h.2.2
          subst state
          rfl
      · intro retained state
        constructor
        · intro h; cases h
        · intro h
          have hi := (candidate state.cursor).mp h.2.1
          have hc := h.2.2.1
          rw [hi] at hc
          have he := cell_unique positive hc
          cases he
      · constructor
        · intro h; cases h
        · intro h; exact False.elim (exhausted h)
      · constructor
        · intro h; cases h
        · rintro ⟨index, hc, ho⟩
          have hi := (candidate index).mp hc
          subst index
          exact False.elim (cell_not_outside positive ho)
      · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    · rw [scan_cell mask ordinal range cursor false exhausted negative]
      change StepContract mask ordinal range cursor (.ok (.pending ordinal
        ⟨JInt.wrap .i64 (ordinal.val + 1), range, nextIndex cursor⟩))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro index state
        constructor
        · intro h; cases h
        · intro h
          have hi := (candidate index).mp h.1
          subst index
          have he := cell_unique h.2.1 negative
          cases he
      · intro retained state
        constructor
        · intro h
          have hp := NativeLogicalIteration.Progress.pending.inj (Except.ok.inj h)
          rcases hp with ⟨rfl, rfl⟩
          exact ⟨rfl, (candidate _).mpr rfl, negative, (stateMatches_iff _ _ _ _).mpr rfl⟩
        · intro h
          have hr := h.1
          subst retained
          have hi := (candidate state.cursor).mp h.2.1
          have hs := (stateMatches_iff _ _ _ _).mp h.2.2.2
          rw [hi] at hs
          subst state
          rfl
      · constructor
        · intro h; cases h
        · intro h; exact False.elim (exhausted h)
      · constructor
        · intro h; cases h
        · rintro ⟨index, hc, ho⟩
          have hi := (candidate index).mp hc
          subst index
          exact False.elim (cell_not_outside negative ho)
      · exact .inr (.inr (.inr ⟨_, _, rfl⟩))

theorem logicalLength_eq {Handle Other : Type} (logical : NativeLogical.Value Handle Other) :
    NativeLogicalIteration.logicalLength logical = logical.fields.sum := by
  rfl

theorem entry_contract {Handle Other : Type} (mask : NativeLogical.Mask Handle 1)
    (logical : NativeLogical.Value Handle Other) (state : EntryState) :
    EntryContract mask logical.fields.sum state
      (NativeLogicalIteration.entryPrefix mask logical state) := by
  unfold NativeLogicalIteration.entryPrefix EntryContract
  rw [logicalLength_eq, lt_i64]
  by_cases h : logical.fields.sum.val < state.ordinal.val
  · simp only [h, decide_true, if_true]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    exact step_contract mask state.ordinal state.range state.cursor

end pr_Scan

theorem Models1G6NativeLogicalEntryPrefix_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIteration.EntryPrefixProtocol := by
  intro Handle Other mask logical state _ _
  exact pr_Scan.entry_contract mask logical state

theorem Models1G6NativeLogicalFirstPrefix_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIteration.FirstPrefixProtocol := by
  intro Handle Other mask logical _ _ _
  exact pr_Scan.entry_contract mask logical
    ⟨int 1, NativeLogicalIteration.linearIndices mask, none⟩

theorem Models1G6NativeLogicalContinuation_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIteration.ContinuationProtocol := by
  intro Handle mask originalOrdinal state _
  constructor
  · exact pr_Scan.step_contract mask originalOrdinal state.range (some state.cursor)
  · intro h
    exact pr_Scan.scan_exhausted mask originalOrdinal state.range (some state.cursor) h

end Models1Group6.Topic9

end
end JuliaLean.Proofs.base.multidimensional
