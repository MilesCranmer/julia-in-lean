import JuliaLean.base.operators
import JuliaLean.base.number
import JuliaLean.base.tuple
import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.base.array
import JuliaLean.base.int
import JuliaLean.base.bitarray
import JuliaLean.base.checked
import JuliaLean.base.abstractarray
import JuliaLean.base.range
import JuliaLean.Proofs.base.range
import JuliaLean.base.indices
import JuliaLean.Proofs.base.array
import JuliaLean.Proofs.base.bitarray.common.count
import JuliaLean.Proofs.base.bitarray.common.reshape
import JuliaLean.Proofs.base.bitarray.ReasonableInput

section

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace JuliaLean.Derived.Topic5.Group1

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1

/-- The range check used by the split-rest proposition. -/
def b5SplitCheck (len count : I64) : BitMutationM Unit :=
  if int 0 ≤ count ∧ count ≤ len then pure ()
  else throw (.argument "requested count out of range")

/-- The list suffix callback used by the split-rest proposition. -/
def b5SplitSuffix {α : Type} (xs : List α) (count : I64) : BitMutationM (List α) :=
  pure (xs.drop (xs.length - count.val.toNat))

/-- The list resize callback used by the split-rest proposition. -/
def b5SplitResize {α : Type} (xs : List α) (len : I64) : BitMutationM (List α) :=
  pure (xs.take len.val.toNat)

/-- Exposing execution with an arbitrary state avoids reducing its storage representation. -/
theorem b5SplitRun {α : Type} (xs : List α) (n : I64) (s : State) :
    (bitArraySplitRest b5SplitCheck b5SplitSuffix b5SplitResize
      (fun values => int values.length) xs n).run s =
      if int 0 ≤ n ∧ n ≤ int xs.length then
        (.ok (xs.take (int xs.length - n).val.toNat,
          xs.drop (xs.length - n.val.toNat)), s)
      else (.error (.argument "requested count out of range"), s) := by
  unfold bitArraySplitRest b5SplitCheck b5SplitSuffix b5SplitResize
  by_cases h : int 0 ≤ n ∧ n ≤ int xs.length
  · simp only [h, and_self, ite_true]
    rfl
  · simp only [h, ite_false]
    rfl

/-- Subtracting an admissible count from a representable list length does not wrap. -/
theorem b5SplitSubtraction (length : Nat) (n : I64)
    (hnative : length ≤ 9223372036854775807)
    (hcheck : int 0 ≤ n ∧ n ≤ int length) :
    (int length - n).val.toNat = length - n.val.toNat := by
  have hlen := packedInt_val length hnative
  have hzero : 0 ≤ n.val := hcheck.1
  have hcount : n.val ≤ (length : Int) := by
    have hc := hcheck.2
    change n.val ≤ (int length).val at hc
    rw [hlen] at hc
    exact hc
  have hvalue : (int length - n).val = (length : Int) - n.val := by
    change wrapInt .i64 ((int length).val - n.val) = _
    rw [hlen]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ (length : Int) - n.val ∧
      (length : Int) - n.val ≤ 9223372036854775807
    omega
  rw [hvalue]
  omega

/-- The complete bounded split-rest run, including all rejected counts and state preservation. -/
theorem b5SplitRunNative {α : Type} (xs : List α) (n : I64) (s : State)
    (hnative : xs.length ≤ 9223372036854775807) :
    (bitArraySplitRest b5SplitCheck b5SplitSuffix b5SplitResize
      (fun values => int values.length) xs n).run s =
      if int 0 ≤ n ∧ n ≤ int xs.length then
        (.ok (xs.take (xs.length - n.val.toNat),
          xs.drop (xs.length - n.val.toNat)), s)
      else (.error (.argument "requested count out of range"), s) := by
  rw [b5SplitRun]
  split
  · rename_i hcheck
    rw [b5SplitSubtraction xs.length n hnative hcheck]
  · rfl

/-- Every successful bounded split returns lists whose concatenation is the input. -/
theorem b5SplitPartitionNative {α : Type} (xs : List α) (n : I64) (s : State)
    (hnative : xs.length ≤ 9223372036854775807) (left right : List α) (s' : State)
    (hrun : (bitArraySplitRest b5SplitCheck b5SplitSuffix b5SplitResize
      (fun values => int values.length) xs n).run s = (.ok (left, right), s')) :
    left ++ right = xs ∧ s' = s := by
  rw [b5SplitRunNative xs n s hnative] at hrun
  split at hrun
  · cases hrun
    exact ⟨List.take_append_drop _ _, rfl⟩
  · cases hrun

/-- The split-rest contract holds for every constructible native-sized list. -/
theorem SplitRestPartition_proven : SplitRestPartition := by
  unfold SplitRestPartition
  intro xs n hbound
  simp only
  change if int 0 ≤ n ∧ n ≤ int (Int.ofNat xs.length) then
      ((bitArraySplitRest b5SplitCheck b5SplitSuffix b5SplitResize
        (fun values => int values.length) xs n).run (MutableMemory.initial [])).1 =
        .ok (xs.take (xs.length - n.val.toNat), xs.drop (xs.length - n.val.toNat))
    else
      match ((bitArraySplitRest b5SplitCheck b5SplitSuffix b5SplitResize
        (fun values => int values.length) xs n).run (MutableMemory.initial [])).1 with
      | .error _ => True
      | .ok _ => False
  simp only [Int.ofNat_eq_natCast]
  rw [b5SplitRunNative xs n (MutableMemory.initial []) hbound]
  split <;> simp_all
end JuliaLean.Derived.Topic5.Group1
end



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray
namespace Models1Group16

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray


/-- Representation invariant for the supplied Vector{UInt64} heap. Unknown raw
isbits cells are allowed: slice/copy never performs an initialized-value read.
The byte-size bound is the native eight-byte allocation limit. There is no
nonnegative-n restriction and no disjointness assumption on old aliases. -/
def UInt64VectorDomain (s : Heap) (a : Nat) : Prop :=
  s.validVector a ∧ ∀ slots ∈ s.memories, slots.length < 2 ^ 60

/-- Every old header other than the resized vector retains its exact reference
and length, so aliases through another header remain the same views. -/
def SplitRestHeaderFrame (s after : Heap) (a : Nat) : Prop :=
  ∀ index header, s.arrays[index]? = some header → index ≠ a →
    after.arrays[index]? = some header

/-- A successful grow may copy the old prefix to the resulting vector's new
physical window. This is precisely the region where old backing bytes may change
when the storage implementation reuses and shifts within the original memory. -/
def SplitRestCopiedWindow (s after : Heap) (a memory cell : Nat) : Prop :=
  ∃ header, after.arrays[a]? = some header ∧ header.reference.1 = memory ∧
    header.reference.2.val - 1 ≤ (cell : Int) ∧
    (cell : Int) < header.reference.2.val - 1 + ((s.contents a).length : Int)

/-- UInt64 deletion does not clear raw cells. Growth preserves every old memory
length and every old cell outside the copied prefix window. Combined with prefix
preservation below, this fixes the observable effect on every shared-memory alias. -/
def SplitRestMemoryFrame (s after : Heap) (a : Nat) : Prop :=
  ∀ memory before, s.memories[memory]? = some before →
    ∃ current, after.memories[memory]? = some current ∧ current.length = before.length ∧
      ∀ cell, cell < before.length → ¬ SplitRestCopiedWindow s after a memory cell →
        current[cell]? = before[cell]?

/-- Fresh suffix allocation and exact object identity/mutation frame for a
successful call. The caller keeps the same prefix handle; existing other headers
are retained, including arbitrary aliases of its backing memory. -/
def SplitRestUInt64SuccessFrame (s after : Heap) (a prefixHandle suffix : Nat) : Prop :=
  prefixHandle = a ∧ suffix = s.arrays.length ∧
  after.arrays.length = s.arrays.length + 1 ∧
  s.memories.length + 1 ≤ after.memories.length ∧
  after.memories.length ≤ s.memories.length + 2 ∧
  after.validVector prefixHandle ∧ after.validVector suffix ∧
  SplitRestHeaderFrame s after a ∧ SplitRestMemoryFrame s after a

/-- Full native-n source-effects contract for the Vector{UInt64} specialization.
For 0 ≤ n ≤ length, the source is shortened to the prefix and a fresh suffix is
returned; all old bytes are unchanged. Requests larger than length throw the
source ArgumentError before mutation. Negative n retains the actual source
behavior: wrapping endpoint overflow can give BoundsError before allocation;
otherwise resize can grow, preserving the old prefix while new cells remain
unspecified, or fail with the actual allocation/checked-arithmetic error classes.
No successful result, error branch, or alias class is excluded by a precondition.
Sources: base/bitarray.jl:1941-1946; base/tuple.jl:255-259;
base/array.jl:1523-1530,1559-1574. -/
def SplitRestUInt64Effects : Prop :=
  ∀ (s : Heap) (a : Nat) (n : I64), UInt64VectorDomain s a →
    let before := s.contents a
    let len : Int := before.length
    let result := (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s
    if len < n.val then
      result.1 = .error (.argument
        s!"The iterator only contains {before.length} elements, but at least {n.val} were requested.") ∧
      result.2 = s
    else if 0 ≤ n.val then
      ∃ prefixHandle suffix oldHeader newHeader,
        result.1 = .ok (prefixHandle, suffix) ∧
        SplitRestUInt64SuccessFrame s result.2 a prefixHandle suffix ∧
        result.2.contents prefixHandle = before.take (len - n.val).toNat ∧
        result.2.contents suffix = before.drop (len - n.val).toNat ∧
        s.arrays[a]? = some oldHeader ∧ result.2.arrays[a]? = some newHeader ∧
        newHeader.reference = oldHeader.reference ∧
        newHeader.size.val = len - n.val ∧
        result.2.memories.take s.memories.length = s.memories
    else if (2 : Int)^63 - 1 ≤ len - n.val then
      result.1 = .error .bounds ∧ result.2 = s
    else
      match result.1 with
      | .ok (prefixHandle, suffix) =>
          SplitRestUInt64SuccessFrame s result.2 a prefixHandle suffix ∧
          (result.2.contents prefixHandle).length = (len - n.val).toNat ∧
          (result.2.contents prefixHandle).take before.length = before ∧
          result.2.contents suffix = []
      | .error error =>
          PreservesExisting s result.2 ∧
          result.2.arrays.length = s.arrays.length + 1 ∧
          result.2.memories.length = s.memories.length + 1 ∧
          result.2.contents s.arrays.length = [] ∧
          match error with
          | .argument _ => True
          | .overflow => True
          | _ => False

open JuliaLean.Proofs.base.array

theorem splitRestNativeLengthBound (s : Heap) (a : Nat) (hs : UInt64VectorDomain s a) :
    (s.contents a).length < 2 ^ 60 := by
  obtain ⟨mem, off, size, slots, h⟩ := validVector_vecAt hs.1
  rw [h.contents, vwWindow_length h]
  have hslots := hs.2 slots (List.mem_of_getElem? h.2.1)
  have hoff := h.2.2.1
  have hend := h.2.2.2.2.1
  omega

theorem splitRestExcessiveCount (s : Heap) (a : Nat) (n : I64)
    (hs : UInt64VectorDomain s a) (ht : ((s.contents a).length : Int) < n.val) :
    (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s =
      (.error (.argument
        s!"The iterator only contains {(s.contents a).length} elements, but at least {n.val} were requested."), s) := by
  obtain ⟨mem, off, size, slots, h⟩ := validVector_vecAt hs.1
  rw [h.contents, vwWindow_length h] at ht ⊢
  rw [JuliaLean.base.bitarray.Models1Group16.splitRestUInt64,
    stateExcept_bind, mutableLength_run s a _ h.1]
  change ((show BitMutationM Unit from
    match JuliaLean.base.tuple.checkLengthSplitRest size.val.toNat n.val with
    | .ok _ => pure ()
    | .error _ => throw (.argument
        s!"The iterator only contains {size.val.toNat} elements, but at least {n.val} were requested.")) >>= _).run s = _
  simp only [JuliaLean.base.tuple.checkLengthSplitRest, ht, if_true]
  rfl

open JuliaLean.base.range (UnitRange)
open JuliaLean.base.bitarray.Models1Group16 (splitRestSliceUInt64)
open JuliaLean.Derived.Topic9.Group5 (sp_checkindexOneTo)

private def nativeSplitName (defn : Lean.Name) : Lean.Name :=
  let base : Lean.Name := .str (.str (.str (.num `_private.JuliaLean.base.bitarray 0)
    "JuliaLean") "base") "bitarray"
  .str (.str base "Models1Group16") defn.toString

macro "nativeSplit%" defn:ident : term =>
  pure (Lean.mkIdent (nativeSplitName defn.getId))

macro "unfoldNativeSplit" defn:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (nativeSplitName defn.getId)))

theorem splitRestSliceBounds (s : Heap) (a : Nat) (r : UnitRange I64)
    (header : MutableVector) (hh : s.arrays[a]? = some header)
    (hn : 0 ≤ header.size.val) (hstart : r.start.val ≤ 0) (hstop : 0 ≤ r.stop.val) :
    (splitRestSliceUInt64 a r).run s = (.error .bounds, s) := by
  have hb := ival_bounds r.start
  have hl := ival_bounds header.size
  have hbad : JuliaLean.base.abstractarray.checkindexOneTo header.size r.start = false := by
    rw [sp_checkindexOneTo]
    apply decide_eq_false
    rw [Int.emod_eq_of_lt hn (by omega), show (r.start.val - 1) % (2 : Int)^64 =
      r.start.val - 1 + (2 : Int)^64 by omega]
    omega
  have hempty : ¬ r.start > r.stop := by change ¬ r.stop.val < r.start.val; omega
  unfold splitRestSliceUInt64 JuliaLean.base.array.getindexUnitRange
  rw [stateExcept_bind]
  unfoldNativeSplit splitRestRangeBounds
  simp only [stateExcept_bind, mutableLength_run s a header hh,
    JuliaLean.base.abstractarray.checkindexRange, hempty, hbad, decide_false,
    pure_bind, Bool.false_and, Bool.false_or]
  rfl

open JuliaLean.base.range (colon_T_T_Real JColon2)
open JuliaLean.Proofs.base.range (colon_unit unitStop)

private theorem splitRestAfterCheck (s : Heap) (a : Nat) (n : I64)
    (header : MutableVector) (hh : s.arrays[a]? = some header)
    (hcheck : ¬ (header.size.val.toNat : Int) < n.val)
    (r : UnitRange I64) (hrange : colon_T_T_Real (header.size - n + int 1) header.size = .ok r) :
    (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s =
      (do
        let suffix ← splitRestSliceUInt64 a r
        let _ ← JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64 a ((← mutableLength a) - n)
        pure (a, suffix) : BitMutationM (Nat × Nat)).run s := by
  have hlength := mutableLength_run s a header hh
  have hlast : ((nativeSplit% splitRestLastindex) a).run s = (.ok header.size, s) := by
    unfoldNativeSplit splitRestLastindex
    rw [stateExcept_bind, hlength]
    rfl
  have hcolon : ((nativeSplit% splitRestNativeRange) (header.size - n + int 1) header.size).run s =
      (.ok r, s) := by
    unfoldNativeSplit splitRestNativeRange
    unfoldNativeSplit binaryLiftRange
    rw [hrange]
    rfl
  unfold JuliaLean.base.bitarray.Models1Group16.splitRestUInt64
  unfoldNativeSplit splitRestCheckLength
  simp only [stateExcept_bind, hlength, JuliaLean.base.tuple.checkLengthSplitRest, hcheck,
    ite_false, stateExcept_pure, hlast, hcolon]

theorem splitRestWrappedCount (s : Heap) (a : Nat) (n : I64)
    (h : UInt64VectorDomain s a) (hn : n.val < 0)
    (hlarge : (2 : Int)^63 - 1 ≤ ((s.contents a).length : Int) - n.val) :
    (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s = (.error .bounds, s) := by
  obtain ⟨mem, off, size, slots, hw⟩ := validVector_vecAt h.1
  have hs := hw.2.2.2.1
  rw [hw.contents, vwWindow_length hw, Int.toNat_of_nonneg hs] at hlarge
  let first := size - n + int 1
  have hfirst : first.val ≤ 0 := by
    have hb := ival_bounds size
    have hnb := ival_bounds n
    have he : first = JInt.wrap .i64 (size.val - n.val + 1) := by
      apply Subtype.ext
      change wrapInt .i64 (wrapInt .i64 (size.val - n.val) + 1) = _
      rw [JuliaLean.Proofs.base.int.wrapInt_add_left]
      rfl
    rw [he]
    change wrapInt .i64 (size.val - n.val + 1) ≤ 0
    rw [wrap64_eq]
    omega
  let r : UnitRange I64 := ⟨first, size⟩
  have hrange : colon_T_T_Real first size = .ok r := by
    have hp : first.val ≤ size.val := Int.le_trans hfirst hs
    simpa only [JColon2.colon, unitStop, hp, dite_true] using colon_unit first size
  have hcheck : ¬ (size.val.toNat : Int) < n.val := by omega
  rw [splitRestAfterCheck s a n ⟨(mem, off), size⟩ hw.1 hcheck r hrange]
  simp only [stateExcept_bind, splitRestSliceBounds s a r ⟨(mem, off), size⟩ hw.1 hs hfirst hs]

private theorem splitRestRawSlotsUnchanged (α : Type) (slots : List (Option α))
    (off : I64) (indices : List I64) :
    vwUnset (unsetRuntime := uint64Layout) slots off indices = slots := by
  induction indices generalizing slots with
  | nil => rfl
  | cons i rest ih =>
    let j := (off.val - 1 + i.val - 1).toNat
    have hraw : unsetClears uint64Layout = false := rfl
    change vwUnset (unsetRuntime := uint64Layout)
      (slots.set j (expectedUnset uint64Layout (slots[j]?).join)) off rest = slots
    rw [ih]
    simp only [expectedUnset, hraw, Bool.false_eq_true, ite_false]
    by_cases hj : j < slots.length
    · rw [List.getElem?_eq_getElem hj, Option.join_some, List.set_getElem_self hj]
    · apply List.ext_getElem
      · exact List.length_set
      · intro i hi hi'
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hi']
        exact List.getElem?_set_ne (by omega)

private theorem splitRestRawShrink (s : Heap) (a mem : Nat) (off size n : I64)
    (slots : List (Option U64)) (h : VecAt s a mem off size slots)
    (hn : 0 ≤ n.val) (hlt : n.val < size.val) :
    let out := { s with arrays := s.arrays.set a ⟨(mem, off), n⟩ }
    (deleteChunkEnd a (size - n)).run s = (.ok (), out) ∧
    VecAt out a mem off n slots ∧ out.contents a = (s.contents a).take n.val.toNat := by
  intro out
  have hsize := ival_bounds size
  have hdelta : (size - n).val = size.val - n.val := ival_sub _ _ (by omega)
  have hnew : size - (size - n) = n := Subtype.ext (by
    rw [ival_sub _ _ (by omega), hdelta]
    omega)
  have hoff : (n + one).val = n.val + 1 := ival_add_one _ (by omega)
  have hbound (i : I64) (hi : i ∈ intRange (n + one) size) :
      1 ≤ i.val ∧ i.val ≤ size.val := by
    have hb := intRange_mem _ _ i hi
    omega
  have hloop := vwUnsetLoop_run
    (unsetRuntime := (MemoryLayoutMetadata.ofRuntime uint64Layout).runtime) a mem off size
    (intRange (n + one) size) s slots h hbound
  have hsame : s.memories.set mem slots = s.memories := by
    obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.mp h.2.1
    rw [← he]
    exact List.set_getElem_self hm
  have hunset : vwUnset (unsetRuntime := (MemoryLayoutMetadata.ofRuntime uint64Layout).runtime)
      slots off (intRange (n + one) size) = slots :=
    splitRestRawSlotsUnchanged U64 slots off _
  rw [hunset, hsame] at hloop
  have het : { s with memories := s.memories } = s := by cases s; rfl
  rw [het] at hloop
  have hsize0 := h.2.2.2.1
  have hsmall : ¬ JInt.rem .u64 (size - n) > JInt.rem .u64 size := by
    change ¬ (JInt.rem .u64 size).val < (JInt.rem .u64 (size - n)).val
    rw [urem_val _ hsize0, urem_val _ (by omega), hdelta]
    omega
  have hv : VecAt out a mem off n slots := by
    refine ⟨?_, h.2.1, h.2.2.1, hn, ?_, h.2.2.2.2.2⟩
    · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp h.1).choose
    · have := h.2.2.2.2.1
      omega
  refine ⟨?_, hv, ?_⟩
  · unfold deleteChunkEnd deleteend
    simp only [ms_length, ms_unsetArray, stateExcept_bind, stateExcept_pure,
      mutableLength_run s a _ h.1, hsmall, ite_false, hnew, hloop,
      vwSetSize_run (layout := MemoryLayoutMetadata.ofRuntime uint64Layout) s a mem off size slots h n]
    rfl
  · rw [hv.contents, h.contents]
    simp only [vwWindow, List.take_take, Nat.min_eq_left (show n.val.toNat ≤ size.val.toNat by omega)]

private theorem splitRestResizeShrink (s : Heap) (a mem : Nat) (off size n : I64)
    (slots : List (Option U64)) (h : VecAt s a mem off size slots)
    (hn : 0 ≤ n.val) (hle : n.val ≤ size.val) :
    let out := { s with arrays := s.arrays.set a ⟨(mem, off), n⟩ }
    (JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64 a n).run s = (.ok a, out) ∧
    VecAt out a mem off n slots ∧ out.contents a = (s.contents a).take n.val.toNat := by
  intro out
  have hsmall : ¬ size.val < n.val := by omega
  unfold JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64
  change (resize pure mutableLength JuliaLean.base.int.band _ _ _ _ a n false).run s = _ ∧ _ ∧ _
  rw [solArray.resize_native_run s a _ h.1]
  by_cases he : n = size
  · subst n
    have hs : out = s := by
      obtain ⟨i, hi⟩ := List.getElem?_eq_some_iff.mp h.1
      have hs : s.arrays.set a ⟨(mem, off), size⟩ = s.arrays := by
        rw [← hi]
        exact List.set_getElem_self i
      dsimp only [out]
      rw [hs]
    rw [hs]
    simp only [hsmall, ite_false, ne_eq, eq_self, not_true_eq_false]
    exact ⟨True.intro, h,
      (List.take_of_length_le (show (s.contents a).length ≤ size.val.toNat by
        rw [h.contents, vwWindow_length h]; exact Nat.le_refl _)).symm⟩
  · have hlt : n.val < size.val := by
      have hne : n.val ≠ size.val := fun hn => he (Subtype.ext hn)
      omega
    obtain ⟨hr, hv, hc⟩ := splitRestRawShrink s a mem off size n slots h hn hlt
    simp only [hsmall, ite_false, if_pos he, show ¬ n.val < 0 from Int.not_lt.mpr hn,
      Bool.false_eq_true, hr]
    exact ⟨rfl, hv, hc⟩

open JuliaLean.base.range (length_AbstractUnitRange JFirst JLast first_OrdinalRange
  last_OrdinalRange JFieldStart JFieldStop JType JInteger JOneunit)
open JuliaLean.Proofs.base.range (convert_self liftIntegerConvertI64 oneunit_iv)

private theorem splitRestRangeLengthExact (r : UnitRange I64) (first last count : Int)
    (hf : r.start.val = first) (hl : r.stop.val = last)
    (hcount : count = 1 + last - first)
    (hsub : -9223372036854775808 ≤ last - first ∧ last - first ≤ 9223372036854775807) :
    length_AbstractUnitRange (R := UnitRange I64) (T := I64) (D := I64) (I := I64) r =
      .ok (int count) := by
  simp only [length_AbstractUnitRange, JFirst.first, JLast.last, first_OrdinalRange,
    last_OrdinalRange, JFieldStart.start, JFieldStop.stop, convert_self, bind, Except.bind,
    pure, Except.pure, JType.isSigned, show IntTy.i64.signed = true from rfl,
    Bool.true_or, ite_true, JInteger.integer, liftIntegerConvertI64, Except.ok.injEq]
  have hd : (r.stop - r.start).val = last - first := by
    rw [ival_sub _ _ (by rw [hf, hl]; exact hsub), hf, hl]
  apply Subtype.ext
  change wrapInt .i64 ((JOneunit.oneunit : I64).val + (r.stop - r.start).val) = wrapInt .i64 count
  rw [oneunit_iv, hd, hcount, Int.add_sub_assoc]

private theorem splitRestSliceEmpty (s : Heap) (a : Nat) (r : UnitRange I64)
    (header : MutableVector) (hh : s.arrays[a]? = some header)
    (hempty : r.stop.val < r.start.val)
    (hn : r.start.val = r.stop.val + 1) :
    (splitRestSliceUInt64 a r).run s =
      (.ok s.arrays.length, ⟨s.memories ++ [[]],
        s.arrays ++ [⟨(s.memories.length, one), int 0⟩]⟩) := by
  have hd : r.stop - r.start = int (-1) := by
    apply Subtype.ext
    rw [ival_sub _ _ (by omega)]
    change r.stop.val - r.start.val = -1
    omega
  have hb : r.start > r.stop := hempty
  have ha := solArrayGrow.mutableAllocate_good_run uint64Layout s a (int 0) (by decide) (by decide)
  change (mutableAllocate (MemoryLayoutMetadata.ofRuntime uint64Layout).allocation a (int 0)).run s =
    (.ok s.arrays.length, ⟨s.memories ++ [[]],
      s.arrays ++ [⟨(s.memories.length, one), int 0⟩]⟩) at ha
  have hbound : ((nativeSplit% splitRestRangeBounds) a r).run s = (.ok (), s) := by
    unfoldNativeSplit splitRestRangeBounds
    rw [stateExcept_bind, mutableLength_run s a header hh]
    simp only [JuliaLean.base.abstractarray.checkindexRange, hb, decide_true,
      pure_bind, Bool.true_or]
    rfl
  have hlen : ((nativeSplit% splitRestRangeLength) r).run s = (.ok (int 0), s) := by
    unfoldNativeSplit splitRestRangeLength
    unfoldNativeSplit binaryLiftRange
    simp only [length_AbstractUnitRange, JFirst.first, JLast.last, first_OrdinalRange,
      last_OrdinalRange, JFieldStart.start, JFieldStop.stop, convert_self, bind, Except.bind,
      pure, Except.pure, JType.isSigned, show IntTy.i64.signed = true from rfl,
      Bool.true_or, ite_true, JInteger.integer, hd, Except.mapError]
    rfl
  have haxes : ((nativeSplit% splitRestRangeAxes) r).run s =
      (.ok ⟨⟨int 0⟩⟩, s) := by
    unfoldNativeSplit splitRestRangeAxes
    unfoldNativeSplit binaryLiftRange
    simp only [JuliaLean.base.range.size_AbstractRange, JuliaLean.base.range.JLength.length,
      length_AbstractUnitRange, JFirst.first, JLast.last, first_OrdinalRange,
      last_OrdinalRange, JFieldStart.start, JFieldStop.stop, convert_self, bind, Except.bind,
      pure, Except.pure, JType.isSigned, show IntTy.i64.signed = true from rfl,
      Bool.true_or, ite_true, JInteger.integer, hd, Except.mapError]
    rfl
  have halloc : ((nativeSplit% splitRestSimilarUInt64) a ⟨⟨int 0⟩⟩).run s =
      (.ok s.arrays.length, ⟨s.memories ++ [[]],
        s.arrays ++ [⟨(s.memories.length, one), int 0⟩]⟩) := by
    unfoldNativeSplit splitRestSimilarUInt64
    simp only [JuliaLean.base.abstractarray.similarDims, JuliaLean.base.abstractarray.similarLegacyOneTo,
      JuliaLean.base.abstractarray.toShapeOneTo, JuliaLean.base.abstractarray.toShapeIntegerHelper,
      JuliaLean.base.abstractarray.toShapeInt, JuliaLean.base.array.similar419, pure_bind]
    exact ha
  unfold splitRestSliceUInt64 JuliaLean.base.array.getindexUnitRange
  simp only [stateExcept_bind, hbound, hlen, haxes, halloc, stateExcept_pure,
    show ¬ int 0 > int 0 from Int.lt_irrefl _, decide_false, Bool.false_eq_true, ite_false]

theorem splitRestZeroCount (s : Heap) (a : Nat) (h : UInt64VectorDomain s a) :
    ∃ oldHeader,
      s.arrays[a]? = some oldHeader ∧
      (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a (int 0)).run s =
        (.ok (a, s.arrays.length), ⟨s.memories ++ [[]],
          s.arrays ++ [⟨(s.memories.length, one), int 0⟩]⟩) := by
  obtain ⟨mem, off, size, slots, hw⟩ := validVector_vecAt h.1
  let header : MutableVector := ⟨(mem, off), size⟩
  let first := size - int 0 + int 1
  let r : UnitRange I64 := ⟨first, size⟩
  let fresh : MutableVector := ⟨(s.memories.length, one), int 0⟩
  let mid : Heap := ⟨s.memories ++ [[]], s.arrays ++ [fresh]⟩
  have hlen := splitRestNativeLengthBound s a h
  rw [hw.contents, vwWindow_length hw] at hlen
  have hnonneg := hw.2.2.2.1
  have hsub : size - int 0 = size := by
    apply Subtype.ext
    rw [ival_sub _ _ (by have := ival_bounds size; change -9223372036854775808 ≤ size.val - 0 ∧
      size.val - 0 ≤ 9223372036854775807; omega)]
    exact Int.sub_zero _
  have hfirst : first.val = size.val + 1 := by
    dsimp only [first]
    rw [hsub]
    exact ival_add_one size (by omega)
  have hrange : colon_T_T_Real first size = .ok r := by
    have hc := colon_unit first size
    change colon_T_T_Real first size = .ok ⟨first, unitStop first size⟩ at hc
    rw [hc]
    have hstop : unitStop first size = size := by
      unfold unitStop
      split
      · omega
      · apply Subtype.ext
        change first.val - 1 = size.val
        omega
    rw [hstop]
  have hslice : (splitRestSliceUInt64 a r).run s = (.ok s.arrays.length, mid) :=
    splitRestSliceEmpty s a r header hw.1 (by change size.val < first.val; omega) hfirst
  have hm : VecAt mid a mem off size slots :=
    solArrayGrow.vecAt_append s a mem off size slots hw [[]] [fresh]
  have hresize : (JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64 a size).run mid =
      (.ok a, mid) := by
    unfold JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64
    change (resize pure mutableLength JuliaLean.base.int.band _ _ _ _ a size false).run mid = _
    rw [solArray.resize_native_run mid a _ hm.1]
    simp only [Int.lt_irrefl, ite_false, ne_eq, eq_self, not_true_eq_false]
  refine ⟨header, hw.1, ?_⟩
  rw [splitRestAfterCheck s a (int 0) header hw.1 (by change ¬ (size.val.toNat : Int) < 0; omega)
    r hrange]
  simp only [stateExcept_bind, hslice, mutableLength_run mid a _ hm.1, hsub, hresize, stateExcept_pure]
  rfl

private theorem splitRestPositiveSlice (s : Heap) (a mem : Nat) (off size n first : I64)
    (slots : List (Option U64)) (hw : VecAt s a mem off size slots)
    (hn : 0 < n.val) (hfirst : 1 ≤ first.val) (hfinish : first.val - 1 + n.val = size.val)
    (hlimit : n.val.toNat < 2 ^ 60) :
    let suffix := (s.contents a).drop (first.val - 1).toNat
    let fresh : MutableVector := ⟨(s.memories.length, one), n⟩
    (splitRestSliceUInt64 a ⟨first, size⟩).run s =
      (.ok s.arrays.length, ⟨s.memories ++ [suffix], s.arrays ++ [fresh]⟩) := by
  intro suffix fresh
  let r : UnitRange I64 := ⟨first, size⟩
  let allocated := List.replicate n.val.toNat (none : Option U64)
  let mid : Heap := ⟨s.memories ++ [allocated], s.arrays ++ [fresh]⟩
  have hsize0 := hw.2.2.2.1
  have hsizeBound := ival_bounds size
  have hfirstBound := ival_bounds first
  have hnonempty : ¬ first > size := by change ¬ size.val < first.val; omega
  have htest (i : I64) (hi : 1 ≤ i.val) (hle : i.val ≤ size.val) :
      JuliaLean.base.abstractarray.checkindexOneTo size i = true := by
    rw [sp_checkindexOneTo]
    apply decide_eq_true
    rw [Int.emod_eq_of_lt hsize0 (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ i.val - 1) (by omega)]
    omega
  have hbound : ((nativeSplit% splitRestRangeBounds) a r).run s = (.ok (), s) := by
    unfoldNativeSplit splitRestRangeBounds
    rw [stateExcept_bind, mutableLength_run s a _ hw.1]
    simp only [JuliaLean.base.abstractarray.checkindexRange, r, hnonempty,
      htest first hfirst (by omega), htest size (by omega) (Int.le_refl _),
      decide_false, Bool.true_and, Bool.false_or, pure_bind]
    rfl
  have hcount : (JOneunit.oneunit : I64) + (size - first) = n := by
    have hsub : (size - first).val = size.val - first.val := by
      exact ival_sub _ _ (by omega)
    have he : (JOneunit.oneunit : I64) = one := rfl
    apply Subtype.ext
    rw [he, ival_add _ _ (by rw [ival_one, hsub]; omega), ival_one, hsub]
    omega
  have hlen : ((nativeSplit% splitRestRangeLength) r).run s = (.ok n, s) := by
    unfoldNativeSplit splitRestRangeLength
    unfoldNativeSplit binaryLiftRange
    simp only [length_AbstractUnitRange, JFirst.first, JLast.last, first_OrdinalRange,
      last_OrdinalRange, JFieldStart.start, JFieldStop.stop, convert_self, bind, Except.bind,
      pure, Except.pure, JType.isSigned, show IntTy.i64.signed = true from rfl,
      Bool.true_or, ite_true, JInteger.integer, r, hcount, Except.mapError]
    rfl
  have haxes : ((nativeSplit% splitRestRangeAxes) r).run s = (.ok ⟨⟨n⟩⟩, s) := by
    unfoldNativeSplit splitRestRangeAxes
    unfoldNativeSplit binaryLiftRange
    simp only [JuliaLean.base.range.size_AbstractRange, JuliaLean.base.range.JLength.length,
      length_AbstractUnitRange, JFirst.first, JLast.last, first_OrdinalRange,
      last_OrdinalRange, JFieldStart.start, JFieldStop.stop, convert_self, bind, Except.bind,
      pure, Except.pure, JType.isSigned, show IntTy.i64.signed = true from rfl,
      Bool.true_or, ite_true, JInteger.integer, r, hcount, Except.mapError]
    rfl
  have hfit : memoryFits (allocationSummary uint64Layout) n.val.toNat := by
    change n.val.toNat < 9223372036854775806 ∧ n.val.toNat * 8 + 0 < 9223372036854775806
    omega
  have halloc : ((nativeSplit% splitRestSimilarUInt64) a ⟨⟨n⟩⟩).run s =
      (.ok s.arrays.length, mid) := by
    unfoldNativeSplit splitRestSimilarUInt64
    simp only [JuliaLean.base.abstractarray.similarDims, JuliaLean.base.abstractarray.similarLegacyOneTo,
      JuliaLean.base.abstractarray.toShapeOneTo, JuliaLean.base.abstractarray.toShapeIntegerHelper,
      JuliaLean.base.abstractarray.toShapeInt, JuliaLean.base.array.similar419, pure_bind]
    exact solArrayGrow.mutableAllocate_good_run uint64Layout s a n (by omega) hfit
  have hs : VecAt mid a mem off size slots :=
    solArrayGrow.vecAt_append s a mem off size slots hw [allocated] [fresh]
  have hd : VecAt mid s.arrays.length s.memories.length one n allocated := by
    refine ⟨?_, ?_, by rw [ival_one]; exact Int.le_refl _, by omega, ?_, ?_⟩
    · simp only [mid, fresh, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero]
    · simp only [mid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · simp only [ival_one, allocated, List.length_replicate]; omega
    · simp only [allocated, List.length_replicate]; omega
  have hindex : ((nativeSplit% splitRestFirstindex) s.arrays.length).run mid =
      (.ok one, mid) := by
    unfoldNativeSplit splitRestFirstindex
    rw [stateExcept_bind, mutableLength_run mid _ _ hd.1]
    rfl
  have hcopy := opusGrowth.vwCopyto_run mid hd hs one first n
    (by omega) (by rw [ival_one]; exact Int.le_refl _) (by rw [ival_one]; omega) hfirst (by omega)
  have hsuffix : (slots.drop ((off.val - 1).toNat + (first.val - 1).toNat)).take n.val.toNat =
      suffix := by
    dsimp only [suffix]
    rw [hw.contents]
    simp only [vwWindow, List.drop_take, List.drop_drop]
    congr 2 <;> omega
  simp only [ival_one, Int.sub_self, Int.toNat_zero, Nat.zero_add, List.take_zero,
    List.nil_append, allocated, List.drop_replicate, Nat.sub_self, List.replicate_zero,
    List.append_nil, hsuffix, mid, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
    List.set_cons_zero] at hcopy
  change (mutableCopyto s.arrays.length one a first n).run mid =
    (.ok (), ⟨s.memories ++ [suffix], s.arrays ++ [fresh]⟩) at hcopy
  change (splitRestSliceUInt64 a r).run s = _
  unfold splitRestSliceUInt64 JuliaLean.base.array.getindexUnitRange
  have hpos : n > int 0 := hn
  have hcopy' : (mutableCopyto s.arrays.length one a r.start n).run mid =
      (.ok (), ⟨s.memories ++ [suffix], s.arrays ++ [fresh]⟩) := hcopy
  simp only [stateExcept_bind, hbound, hlen, haxes, halloc, stateExcept_pure, hpos,
    decide_true, ite_true, hindex, hcopy']

theorem splitRestPositiveCount (s : Heap) (a : Nat) (n : I64) (h : UInt64VectorDomain s a)
    (hp : 0 < n.val) (hle : n.val ≤ (s.contents a).length) :
    let before := s.contents a
    let len : Int := before.length
    let result := (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s
    ∃ prefixHandle suffix oldHeader newHeader,
      result.1 = .ok (prefixHandle, suffix) ∧
      SplitRestUInt64SuccessFrame s result.2 a prefixHandle suffix ∧
      result.2.contents prefixHandle = before.take (len - n.val).toNat ∧
      result.2.contents suffix = before.drop (len - n.val).toNat ∧
      s.arrays[a]? = some oldHeader ∧ result.2.arrays[a]? = some newHeader ∧
      newHeader.reference = oldHeader.reference ∧
      newHeader.size.val = len - n.val ∧ result.2.memories.take s.memories.length = s.memories := by
  dsimp only
  obtain ⟨mem, off, size, slots, hw⟩ := validVector_vecAt h.1
  have hsize0 := hw.2.2.2.1
  have hsb := ival_bounds size
  have hsize : ((s.contents a).length : Int) = size.val := by
    rw [hw.contents, vwWindow_length hw, Int.toNat_of_nonneg hsize0]
  rw [hsize] at hle
  let retained := size - n
  let first := retained + int 1
  let suffix := (s.contents a).drop retained.val.toNat
  let fresh : MutableVector := ⟨(s.memories.length, one), n⟩
  let mid : Heap := ⟨s.memories ++ [suffix], s.arrays ++ [fresh]⟩
  let out : Heap := { mid with arrays := mid.arrays.set a ⟨(mem, off), retained⟩ }
  have hpv : retained.val = size.val - n.val := ival_sub _ _ (by omega)
  have hfirst : first.val = retained.val + 1 := ival_add_one _ (by omega)
  have hlimit : n.val.toNat < 2 ^ 60 := by
    have hcap := splitRestNativeLengthBound s a h
    omega
  have hslice := splitRestPositiveSlice s a mem off size n first slots hw hp
    (by omega) (by omega) hlimit
  dsimp only at hslice
  rw [show (first.val - 1).toNat = retained.val.toNat by omega] at hslice
  let r : UnitRange I64 := ⟨first, size⟩
  have hrange : colon_T_T_Real first size = .ok r := by
    have hh : first.val ≤ size.val := by omega
    simpa only [JColon2.colon, unitStop, hh, dite_true] using colon_unit first size
  have hm : VecAt mid a mem off size slots :=
    solArrayGrow.vecAt_append s a mem off size slots hw [suffix] [fresh]
  obtain ⟨hr, hv, hc⟩ := splitRestResizeShrink mid a mem off size retained slots hm (by omega) (by omega)
  have hmid : mid.contents a = s.contents a := hm.contents.trans hw.contents.symm
  have hlen : suffix.length = n.val.toNat := by
    simp only [suffix, List.length_drop]
    omega
  have ha : a < s.arrays.length := (List.getElem?_eq_some_iff.mp hw.1).choose
  have hs : VecAt out s.arrays.length s.memories.length one n suffix := by
    refine ⟨?_, ?_, by rw [ival_one]; exact Int.le_refl _, by omega, ?_, ?_⟩
    · simp only [out, List.getElem?_set_ne (show a ≠ s.arrays.length by omega), mid, fresh,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · simp only [out, mid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · rw [ival_one, hlen]; omega
    · rw [hlen]; omega
  have hsc : out.contents s.arrays.length = suffix := by
    rw [hs.contents]
    simp only [vwWindow, ival_one, Int.sub_self, Int.toNat_zero, List.drop_zero, ← hlen, List.take_length]
  have hf : SplitRestUInt64SuccessFrame s out a a s.arrays.length := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, hv.valid, hs.valid, ?_, ?_⟩
    · simp only [out, mid, List.length_set, List.length_append, List.length_cons, List.length_nil]
    · simp only [out, mid, List.length_append, List.length_cons, List.length_nil, Nat.le_refl]
    · simp only [out, mid, List.length_append, List.length_cons, List.length_nil]
      omega
    · intro index header hheader hne
      have hi := (List.getElem?_eq_some_iff.mp hheader).choose
      exact (List.getElem?_set_ne (Ne.symm hne)).trans ((List.getElem?_append_left hi).trans hheader)
    · intro memory before hmem
      have hi := (List.getElem?_eq_some_iff.mp hmem).choose
      exact ⟨before, (List.getElem?_append_left hi).trans hmem, rfl, fun _ _ _ => rfl⟩
  have hout : (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s =
      (.ok (a, s.arrays.length), out) := by
    have hcheck : ¬ (size.val.toNat : Int) < n.val := by omega
    rw [splitRestAfterCheck s a n ⟨(mem, off), size⟩ hw.1 hcheck r hrange]
    have hi : (splitRestSliceUInt64 a r).run s = (.ok s.arrays.length, mid) := hslice
    have hresize : (JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64 a (size - n)).run mid =
        (.ok a, out) := hr
    simp only [stateExcept_bind, stateExcept_pure, hi, mutableLength_run mid a _ hm.1, hresize]
  rw [hout]
  refine ⟨a, s.arrays.length, ⟨(mem, off), size⟩, ⟨(mem, off), retained⟩, rfl, hf,
    ?_, ?_, hw.1, hv.1, rfl, ?_, ?_⟩
  · rw [hsize, ← hpv, hc, hmid]
  · rw [hsize, ← hpv, hsc]
  · exact hpv.trans (by rw [hsize])
  · simp only [out, mid, List.take_left]

private theorem splitRestNegativeRun (s : Heap) (a mem : Nat) (off size n : I64)
    (slots : List (Option U64)) (hw : VecAt s a mem off size slots)
    (hn : n.val < 0) (hbound : size.val - n.val < 9223372036854775807) :
    let mid : Heap := ⟨s.memories ++ [[]], s.arrays ++ [⟨(s.memories.length, one), int 0⟩]⟩
    (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s =
      match (JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64 a (size - n)).run mid with
      | (.error e, after) => (.error e, after)
      | (.ok _, after) => (.ok (a, s.arrays.length), after) := by
  intro mid
  let first := size - n + int 1
  let r : UnitRange I64 := ⟨first, size - n⟩
  have hs := hw.2.2.2.1
  have hdiff : (size - n).val = size.val - n.val := ival_sub _ _ (by omega)
  have hfirst : first.val = (size - n).val + 1 := ival_add_one _ (by omega)
  have hstop : unitStop first size = size - n := by
    unfold unitStop
    split
    · omega
    · apply Subtype.ext
      change first.val - 1 = (size - n).val
      omega
  have hrange : colon_T_T_Real first size = .ok r := by
    have hc := colon_unit first size
    change colon_T_T_Real first size = .ok ⟨first, unitStop first size⟩ at hc
    rw [hc, hstop]
  have hr := splitRestSliceEmpty s a r ⟨(mem, off), size⟩ hw.1
    (by change (size - n).val < first.val; omega) hfirst
  have hlen := solArrayGrow.vecAt_append s a mem off size slots hw [[]]
    [⟨(s.memories.length, one), int 0⟩]
  have hcheck : ¬ (size.val.toNat : Int) < n.val := by omega
  rw [splitRestAfterCheck s a n ⟨(mem, off), size⟩ hw.1 hcheck r hrange]
  have hslice : (splitRestSliceUInt64 a r).run s = (.ok s.arrays.length, mid) := hr
  simp only [stateExcept_bind, stateExcept_pure, hslice, mutableLength_run mid a _ hlen.1]
  rcases (JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64 a (size - n)).run mid with
    ⟨result, after⟩
  cases result <;> rfl

open JuliaLean.Proofs.base.array.opusGrowth

private theorem splitRestClearRaw (slots : List (Option U64)) (indices : List I64) :
    vwClear (unsetRuntime := (MemoryLayoutMetadata.ofRuntime uint64Layout).runtime) slots indices = slots := by
  induction indices generalizing slots with
  | nil => rfl
  | cons i rest ih =>
    let j := (i.val - 1).toNat
    have hraw : unsetClears (MemoryLayoutMetadata.ofRuntime uint64Layout).runtime = false := rfl
    change vwClear (unsetRuntime := (MemoryLayoutMetadata.ofRuntime uint64Layout).runtime)
      (slots.set j (expectedUnset (MemoryLayoutMetadata.ofRuntime uint64Layout).runtime (slots[j]?).join))
      rest = slots
    rw [ih]
    simp only [expectedUnset, hraw, Bool.false_eq_true, ite_false]
    by_cases hj : j < slots.length
    · rw [List.getElem?_eq_getElem hj, Option.join_some, List.set_getElem_self hj]
    · apply List.ext_getElem
      · exact List.length_set
      · intro i hi hi'
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hi']
        exact List.getElem?_set_ne (by omega)

private theorem splitRestSlideExact {s : Heap} {a mem : Nat} {off size : I64}
    {slots : List (Option U64)} (hw : VecAt s a mem off size slots)
    (d : I64) (hd : 0 ≤ d.val) (hfit : off.val - 1 + size.val + d.val ≤ 9223372036854775807)
    (hslide : size.val + d.val < off.val - 1 ∧ (size.val + d.val) / 4 < off.val - 1 - (size.val + d.val)) :
    ∃ newoff, newoff.val = (size.val + d.val) / 8 + 1 ∧
      (growendInternal (mutableStorage (MemoryLayoutMetadata.ofRuntime uint64Layout)) a d size).run s =
        (.ok (), { s with
          memories := s.memories.set mem (slots.take (newoff.val - 1).toNat ++
            vwWindow slots off size ++ slots.drop (newoff.val - 1 + size.val).toNat)
          arrays := s.arrays.set a ⟨(mem, newoff), size⟩ }) := by
  obtain ⟨ha, hm, ho, hn, he, hc⟩ := hw
  have hb := ival_bounds off
  have hsz : (size + d).val = size.val + d.val := ival_add _ _ (by omega)
  have hoff : (off - one).val = off.val - 1 := ival_sub_one off (by omega)
  have hadd := ms_checkedAdd_run (layout := MemoryLayoutMetadata.ofRuntime uint64Layout)
    s size d (by omega)
  have hadd' := ms_checkedAdd_run (layout := MemoryLayoutMetadata.ofRuntime uint64Layout)
    s (off - one) (size + d) (by rw [hoff, hsz]; omega)
  obtain ⟨hc1, hc2, hc3⟩ :=
    growendInternal_checks (show VecAt s a mem off size slots from ⟨ha, hm, ho, hn, he, hc⟩)
  have hdiv4 := ms_divide_run (layout := MemoryLayoutMetadata.ofRuntime uint64Layout)
    s (size + d) (JInt.wrap .i64 4) (by decide)
  have hdiv8 := ms_divide_run (layout := MemoryLayoutMetadata.ofRuntime uint64Layout)
    s (size + d) (JInt.wrap .i64 8) (by decide)
  let q4 := JInt.wrap .i64 ((size + d).val.tdiv (JInt.wrap .i64 4).val)
  let q8 := JInt.wrap .i64 ((size + d).val.tdiv (JInt.wrap .i64 8).val)
  have hq4 : q4.val = (size.val + d.val) / 4 := by
    dsimp only [q4]
    rw [wval4, tdiv_nonneg_val (size + d) 4 (by omega) (by decide) (by decide), hsz]
  have hq8 : q8.val = (size.val + d.val) / 8 := by
    dsimp only [q8]
    rw [wval8, tdiv_nonneg_val (size + d) 8 (by omega) (by decide) (by decide), hsz]
  have hcond1 : size + d < off - one := by rw [jlt_iff, hsz, hoff]; exact hslide.1
  have hdiff : (off - one - (size + d)).val = off.val - 1 - (size.val + d.val) := by
    rw [ival_sub _ _ (by rw [hoff, hsz]; omega), hoff, hsz]
  have hcond2 : q4 < off - one - (size + d) := by
    rw [jlt_iff, hq4, hdiff]
    exact hslide.2
  dsimp only [q4] at hcond2
  let newoff := q8 + one
  have ho' : newoff.val = (size.val + d.val) / 8 + 1 := by
    dsimp only [newoff]
    rw [ival_add_one _ (by omega), hq8]
  refine ⟨newoff, ho', ?_⟩
  simp only [growendInternal, ms_ref, ms_memory, ms_offset, ms_memoryref, ms_copyRef, ms_sameMem,
    ms_sameRef, ms_unsetMemory, stateExcept_bind, stateExcept_pure,
    mutableRef_run s a _ ha, mutableMemLength_run s mem slots hm, hadd, hadd',
    gt_iff_lt, hc1, hc2, hc3, decide_false, Bool.or_false, Bool.false_eq_true, ite_false,
    hdiv4, hcond1, hcond2, decide_true, Bool.and_self, ite_true, hdiv8, beq_self_eq_true]
  let cells := slots.take (newoff.val - 1).toNat ++ vwWindow slots off size ++
    slots.drop (newoff.val - 1 + size.val).toNat
  have hmove : (memoryMove mem newoff mem off size).run s =
      (.ok (), { s with memories := s.memories.set mem cells }) :=
    vwMemoryMove_run s mem mem newoff off size slots slots hm hm hn (by omega) (by omega) ho he hc
  have hmove' : (memoryMove mem (q8 + one) mem off size).run s =
      (.ok (), { s with memories := s.memories.set mem cells }) := hmove
  dsimp only [q8] at hmove'
  rw [hmove']
  have hlt := (List.getElem?_eq_some_iff.mp hm).choose
  have hlen : cells.length = slots.length := by
    simp only [cells, vwWindow, List.length_append, List.length_take, List.length_drop]
    omega
  let indices := intRange (max off (newoff + size)) (off + size - one)
  have hidx : ∀ j ∈ indices, 1 ≤ j.val ∧ j.val ≤ (cells.length : Int) := by
    intro j hj
    have hi := intRange_mem _ _ _ hj
    rw [imax_val, ival_add_sub_one _ _ (by omega)] at hi
    omega
  let moved : Heap := { s with memories := s.memories.set mem cells }
  have hclear := vwClearLoop_run (unsetRuntime := (MemoryLayoutMetadata.ofRuntime uint64Layout).runtime)
    mem indices moved cells (List.getElem?_set_self hlt) hidx
  simp only [splitRestClearRaw, moved, List.set_set] at hclear
  change (forIn indices PUnit.unit (fun j _ => do
    mutableMemoryUnset (MemoryLayoutMetadata.ofRuntime uint64Layout).runtime mem j
    pure (ForInStep.yield PUnit.unit))).run moved = (.ok PUnit.unit, moved) at hclear
  have href := mutableRef_run moved a _ ha
  have hset := ms_setRef_run (layout := MemoryLayoutMetadata.ofRuntime uint64Layout)
    moved a ⟨(mem, off), size⟩ ha (mem, newoff)
  dsimp only [indices, newoff, q8, moved] at hclear
  dsimp only [moved] at href
  dsimp only [newoff, q8, moved] at hset
  simp only [hclear, href, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, hset]
  rfl

private theorem splitRestSpliceOutside {α : Type} (slots values : List α) (start cell : Nat)
    (hbound : start + values.length ≤ slots.length)
    (hout : cell < start ∨ start + values.length ≤ cell) :
    (slots.take start ++ values ++ slots.drop (start + values.length))[cell]? = slots[cell]? := by
  have hpre : (slots.take start).length = start := List.length_take_of_le (by omega)
  rcases hout with hleft | hright
  · rw [List.getElem?_append_left (by rw [List.length_append, hpre]; omega),
      List.getElem?_append_left (by rw [hpre]; omega), List.getElem?_take, if_pos hleft]
  · rw [List.getElem?_append_right (by rw [List.length_append, hpre]; omega),
      List.length_append, hpre, List.getElem?_drop,
      Nat.add_sub_of_le hright]

private theorem splitRestResizeGrowRun (s : Heap) (a mem : Nat) (off size newSize : I64)
    (slots : List (Option U64)) (hw : VecAt s a mem off size slots)
    (hgt : size.val < newSize.val) :
    (JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64 a newSize).run s =
      match (growChunkVector a (newSize - size)).run s with
      | (.error e, after) => (.error e, after)
      | (.ok _, after) => (.ok a, after) := by
  have hdelta := solArray.resize_delta_val hw newSize hgt
  have hsub : (newSize - size).val = newSize.val - size.val := by
    have hn := ival_bounds newSize
    have hs := hw.2.2.2.1
    exact ival_sub _ _ (by omega)
  have hmask := Subtype.ext (hdelta.trans hsub.symm)
  unfold JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64
  change (resize pure mutableLength JuliaLean.base.int.band _ _ _ _ a newSize false).run s = _
  rw [solArray.resize_native_run s a _ hw.1]
  change (if size.val < newSize.val then _ else _) = _
  simp only [hgt, ite_true, Bool.false_eq_true, ite_false, hmask]
  rcases (growChunkVector a (newSize - size)).run s with ⟨result, after⟩
  cases result <;> rfl

private theorem splitRestGrowthCases (s : Heap) (a mem : Nat) (off size d : I64)
    (slots : List (Option U64)) (hw : VecAt s a mem off size slots)
    (hd : 0 ≤ d.val) (hn : (size + d).val = size.val + d.val) :
    let result := (growChunkVector a d).run s
    match result.1 with
    | .error e => result.2 = s ∧ (e = .overflow ∨ e = .argument genericMemorySizeMessage)
    | .ok _ =>
      ∃ mem' off' cells,
        result.2.arrays = s.arrays.set a ⟨(mem', off'), size + d⟩ ∧
        VecAt result.2 a mem' off' (size + d) cells ∧
        (result.2.contents a).take size.val.toNat = s.contents a ∧
        s.memories.length ≤ result.2.memories.length ∧
        result.2.memories.length ≤ s.memories.length + 1 ∧
        SplitRestMemoryFrame s result.2 a ∧
        (∀ m, m ≠ mem → m < s.memories.length → result.2.memories[m]? = s.memories[m]?) := by
  dsimp only
  let layout := MemoryLayoutMetadata.ofRuntime uint64Layout
  have hlen := vwWindow_length hw
  have ho := hw.2.2.1
  have hs := hw.2.2.2.1
  have he := hw.2.2.2.2.1
  have hc := hw.2.2.2.2.2
  have hb := ival_bounds (size + d)
  have hm := (List.getElem?_eq_some_iff.mp hw.2.1).choose
  have ha := (List.getElem?_eq_some_iff.mp hw.1).choose
  have hsize : (s.contents a).length = size.val.toNat := by rw [hw.contents, hlen]
  have unchanged (after : Heap) (h : ∀ m, m < s.memories.length → after.memories[m]? = s.memories[m]?) :
      SplitRestMemoryFrame s after a := by
    intro m before hbefore
    exact ⟨before, (h m (List.getElem?_eq_some_iff.mp hbefore).choose).trans hbefore, rfl,
      fun _ _ _ => rfl⟩
  have prefixEq {after : Heap} {m : Nat} {o : I64} {c : List (Option U64)}
      (h : VecAt after a m o (size + d) c)
      (hwindow : (c.drop (o.val - 1).toNat).take size.val.toNat = vwWindow slots off size) :
      (after.contents a).take size.val.toNat = s.contents a := by
    rw [h.contents, hw.contents]
    simpa only [vwWindow, List.take_take, Nat.min_eq_left (show size.val.toNat ≤ (size + d).val.toNat by omega)]
      using hwindow
  by_cases hfast : d.val ≤ (slots.length : Int) - (off.val - 1) - size.val
  · have hr := growend_fast (layout := layout) hw d hd hfast
    change (growChunkVector a d).run s = _ at hr
    rw [hr]
    let after : Heap := {s with arrays := s.arrays.set a ⟨(mem, off), size + d⟩}
    have hv : VecAt after a mem off (size + d) slots :=
      ⟨List.getElem?_set_self ha, hw.2.1, ho, by omega, by omega, hc⟩
    exact ⟨mem, off, slots, rfl, hv, prefixEq hv rfl, Nat.le_refl _, Nat.le_succ _,
      unchanged after (fun _ _ => rfl), fun _ _ _ => rfl⟩
  have hslow : (slots.length : Int) - (off.val - 1) - size.val < d.val := by omega
  have slow (r : Except Error Unit) (st : Heap)
      (hr : (growendInternal (mutableStorage layout) a d size).run s = (r, st)) :
      (growChunkVector a d).run s =
        match r with
        | .error e => (.error e, st)
        | .ok _ => ((mutableStorage layout).setSize a (size + d)).run st :=
    by cases r <;> exact growend_slow_run (layout := layout) hw d hd hslow _ st hr
  by_cases hover : 9223372036854775807 < off.val - 1 + size.val + d.val
  · have hr := growendInternal_overflow2 (layout := layout) hw d hd (by omega) hover
    rw [slow _ _ hr]
    exact ⟨rfl, Or.inl rfl⟩
  have hfit : off.val - 1 + size.val + d.val ≤ 9223372036854775807 := by omega
  by_cases hslide : size.val + d.val < off.val - 1 ∧
      (size.val + d.val) / 4 < off.val - 1 - (size.val + d.val)
  · obtain ⟨newoff, hoff', hr⟩ := splitRestSlideExact hw d hd hfit hslide
    let start := (newoff.val - 1).toNat
    let cells := slots.take start ++ vwWindow slots off size ++ slots.drop (newoff.val - 1 + size.val).toNat
    let backing := s.memories.set mem cells
    let after : Heap := ⟨backing, s.arrays.set a ⟨(mem, newoff), size + d⟩⟩
    have hrun : (growChunkVector a d).run s = (.ok (), after) := by
      rw [slow _ _ hr]
      exact setSize_after (layout := layout) s backing a ⟨(mem, newoff), size⟩ ha (size + d)
    have hlen' : cells.length = slots.length := by
      simp only [cells, start, List.length_append, List.length_take, List.length_drop, hlen]
      omega
    have hv : VecAt after a mem newoff (size + d) cells :=
      ⟨List.getElem?_set_self ha, List.getElem?_set_self hm, by omega, by omega,
        by rw [hlen']; omega, hlen' ▸ hc⟩
    have hwindow : (cells.drop (newoff.val - 1).toNat).take size.val.toNat = vwWindow slots off size := by
      have hpre : (slots.take start).length = start := List.length_take_of_le (by dsimp only [start]; omega)
      change (cells.drop start).take size.val.toNat = _
      rw [← hlen]
      have hdrop : cells.drop start = vwWindow slots off size ++ slots.drop (newoff.val - 1 + size.val).toNat := by
        have h : List.drop (slots.take start).length
            (slots.take start ++ (vwWindow slots off size ++ slots.drop (newoff.val - 1 + size.val).toNat)) =
            vwWindow slots off size ++ slots.drop (newoff.val - 1 + size.val).toNat := List.drop_left
        simpa only [hpre, cells, List.append_assoc] using h
      rw [hdrop, List.take_left]
    have hother (m : Nat) (hne : m ≠ mem) : after.memories[m]? = s.memories[m]? :=
      List.getElem?_set_ne (Ne.symm hne)
    rw [hrun]
    refine ⟨mem, newoff, cells, rfl, hv, prefixEq hv hwindow, ?_, ?_, ?_, fun m hn _ => hother m hn⟩
    · simp only [after, backing, List.length_set, Nat.le_refl]
    · simp only [after, backing, List.length_set, Nat.le_succ]
    · intro m before hbefore
      by_cases hsame : m = mem
      · subst m
        have hbefore' : before = slots := Option.some.inj (hbefore.symm.trans hw.2.1)
        subst before
        refine ⟨cells, hv.2.1, hlen', ?_⟩
        intro cell hcell hout
        have hnot : cell < start ∨ start + (vwWindow slots off size).length ≤ cell := by
          rw [hlen]
          by_cases hl : cell < start
          · exact Or.inl hl
          by_cases hr : start + size.val.toNat ≤ cell
          · exact Or.inr hr
          exact False.elim (hout ⟨_, hv.1, rfl,
            by change newoff.val - 1 ≤ (cell : Int); dsimp only [start] at hl; omega,
            by change (cell : Int) < newoff.val - 1 + (s.contents a).length
               rw [hsize]; dsimp only [start] at hr; omega⟩)
        have hdrop : (newoff.val - 1 + size.val).toNat = start + (vwWindow slots off size).length := by
          rw [hlen]
          dsimp only [start]
          omega
        simp only [cells, hdrop]
        exact splitRestSpliceOutside slots _ start cell (by rw [hlen]; dsimp only [start]; omega) hnot
      · exact ⟨before, (hother m hsame).trans hbefore, rfl, fun _ _ _ => rfl⟩
  let k := max (overallocationNat slots.length) (off.val - 1 + size.val + d.val).toNat
  obtain ⟨herr, hok⟩ := growendInternal_alloc uint64Layout hw d hd hfit hslide
  by_cases hmemfit : memoryFits (allocationSummary uint64Layout) k
  · obtain ⟨cells, hr, hlen', hwindow⟩ := hok hmemfit
    let backing := (s.memories ++ [List.replicate k none]).set s.memories.length cells
    let after : Heap := ⟨backing, s.arrays.set a ⟨(s.memories.length, off), size + d⟩⟩
    have hrun : (growChunkVector a d).run s = (.ok (), after) := by
      rw [slow _ _ hr]
      exact setSize_after (layout := layout) s backing a ⟨(s.memories.length, off), size⟩ ha (size + d)
    have hk : (off.val - 1 + size.val + d.val).toNat ≤ k := Nat.le_max_right _ _
    have hk63 : k < 2 ^ 63 := by
      have hc := hmemfit.1
      unfold maxIntVal at hc
      omega
    have hv : VecAt after a s.memories.length off (size + d) cells := by
      refine ⟨List.getElem?_set_self ha, List.getElem?_set_self (by simp), ho, by omega,
        ?_, ?_⟩
      · rw [hlen']; omega
      · rw [hlen']; exact hk63
    have hother (m : Nat) (hm : m < s.memories.length) : after.memories[m]? = s.memories[m]? := by
      simp only [after, backing, List.getElem?_set_ne (by omega : s.memories.length ≠ m),
        List.getElem?_append_left hm]
    rw [hrun]
    refine ⟨s.memories.length, off, cells, rfl, hv, prefixEq hv hwindow, ?_, ?_,
      unchanged after hother, fun m _ hm => hother m hm⟩
    · simp only [after, backing, List.length_set, List.length_append, List.length_cons,
        List.length_nil]; omega
    · simp only [after, backing, List.length_set, List.length_append, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.le_refl]
  · rw [slow _ _ (herr hmemfit)]
    exact ⟨rfl, Or.inr rfl⟩

private theorem splitRestNegativeCount (s : Heap) (a : Nat) (n : I64) (h : UInt64VectorDomain s a)
    (hn : n.val < 0) (hsmall : ((s.contents a).length : Int) - n.val < 9223372036854775807) :
    let before := s.contents a
    let len : Int := before.length
    let result := (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s
    match result.1 with
    | .ok (prefixHandle, suffix) =>
        SplitRestUInt64SuccessFrame s result.2 a prefixHandle suffix ∧
        (result.2.contents prefixHandle).length = (len - n.val).toNat ∧
        (result.2.contents prefixHandle).take before.length = before ∧
        result.2.contents suffix = []
    | .error error =>
        PreservesExisting s result.2 ∧
        result.2.arrays.length = s.arrays.length + 1 ∧
        result.2.memories.length = s.memories.length + 1 ∧
        result.2.contents s.arrays.length = [] ∧
        match error with
        | .argument _ => True
        | .overflow => True
        | _ => False := by
  dsimp only
  obtain ⟨mem, off, size, slots, hw⟩ := validVector_vecAt h.1
  have hs := hw.2.2.2.1
  have hsize : (s.contents a).length = size.val.toNat := by rw [hw.contents, vwWindow_length hw]
  have hsizeI : ((s.contents a).length : Int) = size.val := by
    rw [hsize, Int.toNat_of_nonneg hs]
  rw [hsizeI] at hsmall ⊢
  let newSize := size - n
  let d := newSize - size
  let suffix : MutableVector := ⟨(s.memories.length, one), int 0⟩
  let mid : Heap := ⟨s.memories ++ [[]], s.arrays ++ [suffix]⟩
  have hnsize : newSize.val = size.val - n.val := ival_sub _ _ (by omega)
  have hdelta : d.val = newSize.val - size.val := ival_sub _ _ (by omega)
  have hnew : size + d = newSize := by
    apply Subtype.ext
    rw [ival_add _ _ (by omega)]
    omega
  have hnew' : (size + d).val = size.val + d.val := ival_add _ _ (by omega)
  have hm : VecAt mid a mem off size slots :=
    solArrayGrow.vecAt_append s a mem off size slots hw [[]] [suffix]
  have hmid : mid.contents a = s.contents a := hm.contents.trans hw.contents.symm
  have hmidSuffix : VecAt mid s.arrays.length s.memories.length one (int 0) ([] : List (Option U64)) := by
    refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
    · simp only [mid, suffix, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · simp only [mid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have hrun := splitRestNegativeRun s a mem off size n slots hw hn hsmall
  dsimp only at hrun
  have hr : (JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64 a (size - n)).run mid =
      match (growChunkVector a d).run mid with
      | (.error e, after) => (.error e, after)
      | (.ok _, after) => (.ok a, after) :=
    splitRestResizeGrowRun mid a mem off size newSize slots hm (by omega)
  change (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s =
      (match (JuliaLean.base.bitarray.Models1Group16.splitRestResizeUInt64 a (size - n)).run mid with
      | (.error e, after) => (Except.error e, after)
      | (.ok _, after) => (Except.ok (a, s.arrays.length), after)) at hrun
  rw [hrun, hr]
  have hg := splitRestGrowthCases mid a mem off size d slots hm (by omega) hnew'
  dsimp only at hg
  rcases hgrowth : (growChunkVector a d).run mid with ⟨result, after⟩
  rw [hgrowth] at hg
  cases result with
  | error e =>
    change after = mid ∧ (e = .overflow ∨ e = .argument genericMemorySizeMessage) at hg
    have hp : PreservesExisting s mid :=
      ⟨by simp only [mid, List.take_left], by simp only [mid, List.take_left]⟩
    have harr : mid.arrays.length = s.arrays.length + 1 := by simp [mid]
    have hmem : mid.memories.length = s.memories.length + 1 := by simp [mid]
    have hempty : mid.contents s.arrays.length = [] := by rw [hmidSuffix.contents]; rfl
    obtain ⟨rfl, rfl | rfl⟩ := hg <;> exact ⟨hp, harr, hmem, hempty, True.intro⟩
  | ok result =>
    obtain ⟨mem', off', cells, harr, hv, hpre, hmemLow, hmemHigh, hmem, hother⟩ := hg
    have ha : a < s.arrays.length := (List.getElem?_eq_some_iff.mp hw.1).choose
    have hmem' : mem < s.memories.length := (List.getElem?_eq_some_iff.mp hw.2.1).choose
    have hsufA : after.arrays[s.arrays.length]? = some suffix := by
      rw [harr, List.getElem?_set_ne (by omega : a ≠ s.arrays.length)]
      exact hmidSuffix.1
    have hsufM : after.memories[s.memories.length]? = some [] := by
      rw [hother _ (by omega) (by simp only [mid, List.length_append, List.length_cons, List.length_nil]; omega)]
      exact hmidSuffix.2.1
    have hvs : VecAt after s.arrays.length s.memories.length one (int 0) ([] : List (Option U64)) :=
      ⟨hsufA, hsufM, hmidSuffix.2.2⟩
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_, hv.valid, hvs.valid, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [harr, List.length_set]
      simp only [mid, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    · simpa only [mid, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using hmemLow
    · simpa only [mid, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc] using hmemHigh
    · intro i header hi hne
      rw [harr, List.getElem?_set_ne (Ne.symm hne)]
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose).trans hi
    · intro m before hbefore
      have hm' : mid.memories[m]? = some before :=
        (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hbefore).choose).trans hbefore
      obtain ⟨current, hcurrent, hlen, hcells⟩ := hmem m before hm'
      refine ⟨current, hcurrent, hlen, fun cell hi hout => hcells cell hi ?_⟩
      simpa only [SplitRestCopiedWindow, hmid] using hout
    · rw [hv.contents, vwWindow_length hv, hnew, hnsize]
    · rw [hsize, hpre, hmid]
    · rw [hvs.contents]
      rfl

private theorem splitRestZeroEffects (s : Heap) (a : Nat) (h : UInt64VectorDomain s a) :
    let result := (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a (int 0)).run s
    ∃ prefixHandle suffix oldHeader newHeader,
      result.1 = .ok (prefixHandle, suffix) ∧
      SplitRestUInt64SuccessFrame s result.2 a prefixHandle suffix ∧
      result.2.contents prefixHandle = (s.contents a).take (s.contents a).length ∧
      result.2.contents suffix = (s.contents a).drop (s.contents a).length ∧
      s.arrays[a]? = some oldHeader ∧ result.2.arrays[a]? = some newHeader ∧
      newHeader.reference = oldHeader.reference ∧
      newHeader.size.val = ((s.contents a).length : Int) ∧
      result.2.memories.take s.memories.length = s.memories := by
  dsimp only
  obtain ⟨mem, off, size, slots, hw⟩ := validVector_vecAt h.1
  obtain ⟨_, _, hr⟩ := splitRestZeroCount s a h
  let fresh : MutableVector := ⟨(s.memories.length, one), int 0⟩
  let out : Heap := ⟨s.memories ++ [[]], s.arrays ++ [fresh]⟩
  have hrun : (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a (int 0)).run s =
      (.ok (a, s.arrays.length), out) := hr
  have hv := solArrayGrow.vecAt_append s a mem off size slots hw [[]] [fresh]
  have hs : VecAt out s.arrays.length s.memories.length one (int 0) ([] : List (Option U64)) := by
    refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
    · simp only [out, fresh, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero]
    · simp only [out, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero]
  rw [hrun]
  refine ⟨a, s.arrays.length, ⟨(mem,off),size⟩, ⟨(mem,off),size⟩, rfl,
    ⟨rfl, rfl, ?_, ?_, ?_, hv.valid, hs.valid, ?_, ?_⟩, ?_, ?_, hw.1, hv.1, rfl, ?_, ?_⟩
  · simp [out]
  · simp [out]
  · simp [out]
  · intro j header hj _
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).choose).trans hj
  · intro m before hm
    exact ⟨before, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).choose).trans hm,
      rfl, fun _ _ _ => rfl⟩
  · rw [List.take_length]
    exact hv.contents.trans hw.contents.symm
  · rw [List.drop_length, hs.contents]
    rfl
  · change size.val = ((s.contents a).length : Int)
    rw [hw.contents, vwWindow_length hw, Int.toNat_of_nonneg hw.2.2.2.1]
  · simp only [out, List.take_left]

theorem SplitRestUInt64Effects_proven : SplitRestUInt64Effects := by
  intro s a n h
  dsimp only
  by_cases hlarge : ((s.contents a).length : Int) < n.val
  · simp only [hlarge, ite_true, splitRestExcessiveCount s a n h hlarge, and_self]
  rw [if_neg hlarge]
  by_cases hnonneg : 0 ≤ n.val
  · rw [if_pos hnonneg]
    by_cases hn : n = int 0
    · subst n
      simpa only [show (int 0).val = 0 from rfl, Int.sub_zero, Int.toNat_natCast] using
        splitRestZeroEffects s a h
    · have hp : 0 < n.val := by
        have hne : n.val ≠ 0 := fun he => hn (Subtype.ext he)
        omega
      exact splitRestPositiveCount s a n h hp (Int.le_of_not_gt hlarge)
  rw [if_neg hnonneg]
  by_cases hwrap : (2 : Int)^63 - 1 ≤ ((s.contents a).length : Int) - n.val
  · rw [if_pos hwrap, splitRestWrappedCount s a n h (by omega) hwrap]
    exact ⟨rfl, rfl⟩
  rw [if_neg hwrap]
  exact splitRestNegativeCount s a n h (by omega) (by omega)

open JuliaLean.Reasonable JuliaLean.Proofs.base.bitarray.Part1Reasonable

def SplitRestUInt64EffectsReasonable : Prop :=
  ∀ (s : Heap) (a : Nat) (n : I64), HeapInput s → ReasonableInt (a : Int) →
    ReasonableJInt n → UInt64VectorDomain s a →
    let before := s.contents a
    let len : Int := before.length
    let result := (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s
    if len < n.val then
      result.1 = .error (.argument
        s!"The iterator only contains {before.length} elements, but at least {n.val} were requested.") ∧
      result.2 = s
    else if 0 ≤ n.val then
      ∃ prefixHandle suffix oldHeader newHeader,
        result.1 = .ok (prefixHandle, suffix) ∧
        SplitRestUInt64SuccessFrame s result.2 a prefixHandle suffix ∧
        result.2.contents prefixHandle = before.take (len - n.val).toNat ∧
        result.2.contents suffix = before.drop (len - n.val).toNat ∧
        s.arrays[a]? = some oldHeader ∧ result.2.arrays[a]? = some newHeader ∧
        newHeader.reference = oldHeader.reference ∧
        newHeader.size.val = len - n.val ∧
        result.2.memories.take s.memories.length = s.memories
    else if (2 : Int)^63 - 1 ≤ len - n.val then
      result.1 = .error .bounds ∧ result.2 = s
    else
      match result.1 with
      | .ok (prefixHandle, suffix) =>
          SplitRestUInt64SuccessFrame s result.2 a prefixHandle suffix ∧
          (result.2.contents prefixHandle).length = (len - n.val).toNat ∧
          (result.2.contents prefixHandle).take before.length = before ∧
          result.2.contents suffix = []
      | .error error =>
          PreservesExisting s result.2 ∧
          result.2.arrays.length = s.arrays.length + 1 ∧
          result.2.memories.length = s.memories.length + 1 ∧
          result.2.contents s.arrays.length = [] ∧
          match error with
          | .argument _ => True
          | .overflow => True
          | _ => False

theorem SplitRestUInt64EffectsReasonable_weaken :
    SplitRestUInt64Effects → SplitRestUInt64EffectsReasonable := by
  intro h s a n _ _ _ hs
  exact h s a n hs

theorem SplitRestUInt64EffectsReasonable_proven : SplitRestUInt64EffectsReasonable :=
  SplitRestUInt64EffectsReasonable_weaken SplitRestUInt64Effects_proven

/-- The independent split_rest partition promise, on the complete represented
UInt64 Vector/native-Int domain. Errors are permitted, but every success must
partition the old sequence in order. This deliberately includes negative n and
can therefore be refuted by the known negative-count behavior; it is not weakened
to a nonnegative precondition. The separate Effects property constrains which
errors are possible and records all source mutation/alias effects.
Documentation: base/tuple.jl:215-226. Implementation: base/bitarray.jl:1941-1946. -/
def SplitRestUInt64Partition : Prop :=
  ∀ (s : Heap) (a : Nat) (n : I64), UInt64VectorDomain s a →
    let result := (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s
    match result.1 with
    | .ok (prefixHandle, suffix) =>
        s.contents a = result.2.contents prefixHandle ++ result.2.contents suffix
    | .error _ => True

def SplitRestUInt64PartitionReasonable : Prop :=
  ∀ (s : Heap) (a : Nat) (n : I64), HeapInput s → ReasonableInt (a : Int) →
    ReasonableJInt n → UInt64VectorDomain s a →
    let result := (JuliaLean.base.bitarray.Models1Group16.splitRestUInt64 a n).run s
    match result.1 with
    | .ok (prefixHandle, suffix) =>
        s.contents a = result.2.contents prefixHandle ++ result.2.contents suffix
    | .error _ => True

theorem SplitRestUInt64PartitionReasonable_weaken :
    SplitRestUInt64Partition → SplitRestUInt64PartitionReasonable :=
  fun h s a n _ _ _ hs => h s a n hs
end Models1Group16
end JuliaLean.Proofs.base.bitarray



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Derived.Topic9.Group10

open JuliaLean JuliaLean.base.array JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Models1Group16


def splitEmptyHeap : Heap := ⟨[[]], [⟨(0, int 1), int 0⟩]⟩

theorem splitEmptyDomain : UInt64VectorDomain splitEmptyHeap 0 := by
  unfold UInt64VectorDomain splitEmptyHeap
  decide

theorem Models1G16SplitRestU64Partition_refuted :
    ¬ JuliaLean.Proofs.base.bitarray.Models1Group16.SplitRestUInt64Partition := by
  intro h
  have hv := h splitEmptyHeap 0 (int (-1)) splitEmptyDomain
  change ([] : List (Option U64)) = [none] at hv
  cases hv

theorem splitEmptyHeapInput :
    JuliaLean.Proofs.base.bitarray.Part1Reasonable.HeapInput splitEmptyHeap := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro slots hslots
    simp only [splitEmptyHeap, List.mem_singleton] at hslots
    subst hslots
    exact ⟨by decide, fun w hw => by simp at hw⟩
  · intro header hheader
    simp only [splitEmptyHeap, List.mem_singleton] at hheader
    subst hheader
    exact ⟨by decide, by decide, by decide⟩

theorem Models1G16SplitRestU64PartitionReasonable_refuted :
    ¬ JuliaLean.Proofs.base.bitarray.Models1Group16.SplitRestUInt64PartitionReasonable := by
  intro h
  have hv := h splitEmptyHeap 0 (int (-1)) splitEmptyHeapInput (by decide) (by decide) splitEmptyDomain
  change ([] : List (Option U64)) = [none] at hv
  cases hv
end JuliaLean.Derived.Topic9.Group10



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray

open JuliaLean.Registry
def entriesSplitRest1 : List JuliaLean.Registry.Entry := [
  { id := "tuples-split-rest-negative", juliaFile := "base/bitarray.jl", juliaFns := ["split_rest(v::Vector, n)", "_split_rest(a::Union{Vector,BitVector}, n)"],
    statement := "Base.split_rest(v, n) for every native-sized Vector either throws or returns (rest_but_n, last_n) whose concatenation is v.", source := "base/tuple.jl:215-226 (split_rest docstring: the first collection contains all elements but the n last ones, which make up the second)",
    status := .proven, prop := ``SplitRestPartition,
    thm := some ``JuliaLean.Derived.Topic5.Group1.SplitRestPartition_proven }
]
def entriesSplitRest2 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-split-rest-u64-effects", juliaFile := "base/bitarray.jl",
    juliaFns := ["_split_rest(::Vector{UInt64}, ::Int)"],
    statement := "Splitting a UInt64 vector checks excessive counts first, returns an exact prefix/suffix for nonnegative counts, and retains native negative-count wrap, growth, allocation errors and shared-memory mutation frames.",
    source := "base/bitarray.jl:1941-1946; base/tuple.jl:215-226,255-259; base/array.jl:981-990,1559-1574", status := .proven,
    prop := ``Models1Group16.SplitRestUInt64Effects, thm := some ``Models1Group16.SplitRestUInt64Effects_proven,
    rprop := some ``Models1Group16.SplitRestUInt64EffectsReasonable,
    rweaken := some ``Models1Group16.SplitRestUInt64EffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group16.SplitRestUInt64EffectsReasonable_proven },
  { id := "bitarray-split-rest-u64-partition", juliaFile := "base/bitarray.jl",
    juliaFns := ["_split_rest(::Vector{UInt64}, ::Int)"],
    statement := "Every successful UInt64-vector split preserves the original sequence as returned prefix followed by suffix, over the full represented native count domain, including negative counts.",
    source := "base/bitarray.jl:1941-1946; base/tuple.jl:215-226,255-259; base/array.jl:981-990,1559-1574", issue := "Searched JuliaLang/julia issues and PRs; no duplicate found; see bugs/tuples-split-rest-negative.yaml", status := .refuted,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group16.SplitRestUInt64Partition, thm := some ``JuliaLean.Derived.Topic9.Group10.Models1G16SplitRestU64Partition_refuted,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.SplitRestUInt64PartitionReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group16.SplitRestUInt64PartitionReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Derived.Topic9.Group10.Models1G16SplitRestU64PartitionReasonable_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. Shared root cause and runtime evidence: bugs/tuples-split-rest-negative.yaml." }
]
end JuliaLean.Proofs.base.bitarray

