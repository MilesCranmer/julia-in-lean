import JuliaLean.base.operators
import JuliaLean.Proofs.base.bitarray.ReasonableInput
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
import JuliaLean.Proofs.base.bitarray.common.shift
import JuliaLean.Proofs.base.bitarray.common.reshape
import JuliaLean.Proofs.base.bitarray.RangeProof

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

set_option maxRecDepth 4096

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

/-- Nonnegative signed left shifts dispatch to the unsigned left shift. -/
theorem shiftLeftNonnegativeDispatch (B : BitVector) (i : I64)
    (hi : int 0 ≤ i) :
    bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel B i =
      Layer5.Layer2.shiftLeftUnsignedModel B (JuliaLean.base.int.unsigned i) := by
  simp only [bitVectorShiftLeftSigned, id_eq, hi, ite_true]

/-- Negative signed left shifts use the magnitude interpreted as unsigned. -/
theorem shiftLeftNegativeDispatch (B : BitVector) (i : I64)
    (hi : ¬ int 0 ≤ i) :
    bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel B i =
      Layer5.Layer2.shiftRightUnsignedModel B (JuliaLean.base.int.unsigned (-i)) := by
  simp only [bitVectorShiftLeftSigned, id_eq, hi, ite_false,
    Layer5.Layer2.shiftRightSignedArgModel]

/-- Nonnegative signed right shifts dispatch to the unsigned right shift. -/
theorem shiftRightNonnegativeDispatch (B : BitVector) (i : I64)
    (hi : int 0 ≤ i) :
    bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel B i =
      Layer5.Layer2.shiftRightUnsignedModel B (JuliaLean.base.int.unsigned i) := by
  simp only [bitVectorShiftRightSigned, id_eq, hi, ite_true]

/-- Negative signed right shifts use the magnitude interpreted as unsigned. -/
theorem shiftRightNegativeDispatch (B : BitVector) (i : I64)
    (hi : ¬ int 0 ≤ i) :
    bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel B i =
      Layer5.Layer2.shiftLeftUnsignedModel B (JuliaLean.base.int.unsigned (-i)) := by
  simp only [bitVectorShiftRightSigned, id_eq, hi, ite_false,
    Layer5.Layer2.shiftLeftSignedArgModel]

/-- Zero unsigned left shifts follow the public copying path. -/
theorem shiftLeftZeroDispatch (B : BitVector) :
    Layer5.Layer2.shiftLeftUnsignedModel B (u64 0) =
      Layer5.Layer2.copyBitVectorPublic B := by
  simp only [Layer5.Layer2.shiftLeftUnsignedModel, bitVectorShiftLeftUnsigned,
    beq_self_eq_true, ite_true]

/-- Zero unsigned right shifts follow the public copying path. -/
theorem shiftRightZeroDispatch (B : BitVector) :
    Layer5.Layer2.shiftRightUnsignedModel B (u64 0) =
      Layer5.Layer2.copyBitVectorPublic B := by
  simp only [Layer5.Layer2.shiftRightUnsignedModel, bitVectorShiftRightUnsigned,
    beq_self_eq_true, ite_true]
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The exact single-word copy formula with independent source and destination words. -/
def shiftSingleCopyWord (destination sourceWord : U64) (dest source count : Nat) : U64 :=
  let keep := rangeSingleKeep dest count
  let selected := and_int (shl_int u64Max (int source))
    (not_int (shl_int u64Max (int ((source + count : Nat) : Int))))
  or_int (and_int destination keep)
    (and_int (shl_int (lshr_int (and_int sourceWord selected) (int source)) (int dest)) (not_int keep))

/-- One-chunk copying has exact source-offset semantics and preserves other positions. -/
theorem shiftSingleCopyBit (destination sourceWord : U64) (dest source count bit : Nat)
    (hd : dest + count ≤ 64) (hs : source + count ≤ 64) (hb : bit < 64) :
    packedBit (shiftSingleCopyWord destination sourceWord dest source count) bit =
      if dest ≤ bit ∧ bit < dest + count then packedBit sourceWord (bit - dest + source)
      else packedBit destination bit := by
  simp only [shiftSingleCopyWord, packedBit_or, dequePackedAnd,
    rangeSingleKeepBit dest count bit hd hb, scalar_packedBit_not _ bit hb]
  by_cases hi : dest ≤ bit ∧ bit < dest + count
  · have hout : ¬ (bit < dest ∨ dest + count ≤ bit) := by omega
    simp only [hi, hout, decide_false, Bool.not_false, Bool.and_false,
      Bool.and_true, Bool.false_or, ite_true]
    rw [reversePackedLeft _ dest bit (by omega) hb, if_pos hi.1,
      dequePackedShiftRight _ source (bit - dest) (by omega)]
    simp only [show bit - dest < 64 by omega, decide_true, Bool.true_and]
    rw [dequePackedAnd, dequePackedAnd, scalar_packedBit_not _ _ (by omega),
      rangeSingleHighMaskBit _ _ (by omega) (by omega),
      rangeSingleHighMaskBit _ _ hs (by omega)]
    simp only [show source ≤ bit - dest + source by omega,
      show ¬ source + count ≤ bit - dest + source by omega,
      decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true, and_self, ite_true]
  · have hout : bit < dest ∨ dest + count ≤ bit := by omega
    simp only [hi, hout, decide_true, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.or_false, ite_false]

/-- The forward copier executes its exact one-word formula for an overlapping leftward copy. -/
theorem shiftSingleCopyRun (destinationHandle sourceHandle dest source count : Nat) (s out : State)
    (destination sourceWord : U64) (hsep : destinationHandle ≠ sourceHandle)
    (hp : 0 < count) (hd : dest + count ≤ 64) (hs : source + count ≤ 64)
    (hg : (mutableGet sourceHandle (int 1)).run s = (.ok sourceWord, s))
    (hgd : (mutableGet destinationHandle (int 1)).run s = (.ok destination, s))
    (hw : (mutableSet destinationHandle (shiftSingleCopyWord destination sourceWord dest source count) (int 1)).run s =
      (.ok (), out)) :
    (copyChunks destinationHandle (int ((dest + 1 : Nat) : Int)) sourceHandle
      (int ((source + 1 : Nat) : Int)) (int count)).run s = (.ok (), out) := by
  have hz : (int count == int 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro he
    have hv := congrArg Subtype.val he
    rw [packedInt_val count (by omega)] at hv
    change (count : Int) = 0 at hv
    omega
  have hforward : ¬ (destinationHandle = sourceHandle ∧ int ((dest + 1 : Nat) : Int) > int ((source + 1 : Nat) : Int)) :=
    fun he => hsep he.1
  have hstartD := rangeSingleAddress dest (by omega)
  have hstartS := rangeSingleAddress source (by omega)
  have hendD : int ((dest + 1 : Nat) : Int) + int count - int 1 = int ((dest + count : Nat) : Int) := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    omega
  have hendS : int ((source + 1 : Nat) : Int) + int count - int 1 = int ((source + count : Nat) : Int) := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    omega
  have hlastD : getChunksId (int ((dest + count : Nat) : Int)) =
      (int 1, int ((dest + count - 1 : Nat) : Int)) := by
    have h := rangeSingleAddress (dest + count - 1) (by omega)
    rw [show dest + count - 1 + 1 = dest + count by omega] at h
    exact h
  have hlastS : getChunksId (int ((source + count : Nat) : Int)) =
      (int 1, int ((source + count - 1 : Nat) : Int)) := by
    have h := rangeSingleAddress (source + count - 1) (by omega)
    rw [show source + count - 1 + 1 = source + count by omega] at h
    exact h
  have hincD : int ((dest + count - 1 : Nat) : Int) + int 1 = int ((dest + count : Nat) : Int) := by
    rw [packedInt_add]
    apply congrArg int
    omega
  have hincS : int ((source + count - 1 : Nat) : Int) + int 1 = int ((source + count : Nat) : Int) := by
    rw [packedInt_add]
    apply congrArg int
    omega
  simp only [copyChunks, hz, Bool.false_eq_true, ite_false, hforward, dite_false,
    hendD, hendS, hstartD, hstartS, hlastD, hlastS,
    show (int 1 - int 1 == int 0) = true from rfl, ite_true, hincD, hincS,
    glueSrcBitChunks, shape_run_bind, hg, hgd,
    show ¬ (int 1 > int 1 ∧ int source > int 0) from by intro h; exact (by decide : ¬ int 1 > int 1) h.1,
    shape_run_pure]
  simp only [shiftSingleCopyWord, rangeSingleKeep] at hw
  rw [hw]
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- A known initialized first slot can be read through any valid one-based header. -/
theorem shiftSingle_read_first (s : State) (handle mem : Nat) (n : I64) (word : U64)
    (tail : List (Option U64))
    (ha : s.arrays[handle]? = some ⟨(mem, one), n⟩)
    (hm : s.memories[mem]? = some (some word :: tail)) (hn : 1 ≤ n.val) :
    (mutableGet handle (int 1)).run s = (.ok word, s) := by
  have hb : 1 ≤ (int 1).val ∧ int 1 ≤ n := ⟨by decide, hn⟩
  simp only [mutableGet, mutableVector, memoryRead, shape_run_bind, shape_run_get,
    ha, hm, shape_run_pure, hb, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-- A known writable first slot is replaced without modifying its vector header. -/
theorem shiftSingle_store_first (s : State) (handle mem : Nat) (n : I64)
    (old : Option U64) (tail : List (Option U64)) (word : U64)
    (ha : s.arrays[handle]? = some ⟨(mem, one), n⟩)
    (hm : s.memories[mem]? = some (old :: tail)) (hn : 1 ≤ n.val) :
    (mutableSet handle word (int 1)).run s =
      (.ok (), {s with memories := s.memories.set mem (some word :: tail)}) := by
  have hb : one ≤ int 1 ∧ int 1 ≤ n := ⟨by decide, hn⟩
  have hmBound : 1 ≤ (int 1).val ∧ (int 1).val ≤ ((old :: tail).length : Int) := by
    change 1 ≤ 1 ∧ 1 ≤ ((old :: tail).length : Int)
    simp only [List.length_cons]
    omega
  simp only [mutableSet, setindexTyped, mutableBounds, mutableInBounds,
    mutableLength, mutableMemoryref, mutableRef, shape_run_bind, shape_vector_run,
    ha, shape_run_pure, hb, and_self, decide_true, Bool.not_true, Bool.false_eq_true,
    ite_false, shape_one_add_sub_one, memoryWrite, memoryRead, shape_run_get, hm,
    hmBound, shape_run_modify]
  rfl

/-- Extend an existing heap with one initialized destination word. -/
def shiftSingle_extend (s : State) (word : U64) : State :=
  ⟨s.memories ++ [[some word]], s.arrays ++ [⟨(s.memories.length, one), int 1⟩]⟩

/-- The new destination header points to the newly appended one-word memory. -/
theorem shiftSingle_extend_header (s : State) (word : U64) :
    (shiftSingle_extend s word).arrays[s.arrays.length]? =
      some ⟨(s.memories.length, one), int 1⟩ := by
  simp only [shiftSingle_extend, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]

/-- The new destination memory has exactly its one initialized word. -/
theorem shiftSingle_extend_memory (s : State) (word : U64) :
    (shiftSingle_extend s word).memories[s.memories.length]? = some [some word] := by
  simp only [shiftSingle_extend, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]

/-- Reading the appended destination returns its current packed word. -/
theorem shiftSingle_extend_read (s : State) (word : U64) :
    (mutableGet s.arrays.length (int 1)).run (shiftSingle_extend s word) =
      (.ok word, shiftSingle_extend s word) :=
  shiftSingle_read_first _ _ _ _ _ [] (shiftSingle_extend_header s word) (shiftSingle_extend_memory s word) (by decide)

/-- Replacing the destination word retains the entire preexisting heap. -/
theorem shiftSingle_extend_store (s : State) (old word : U64) :
    (mutableSet s.arrays.length word (int 1)).run (shiftSingle_extend s old) =
      (.ok (), shiftSingle_extend s word) := by
  rw [shiftSingle_store_first _ _ _ _ _ [] word (shiftSingle_extend_header s old)
    (shiftSingle_extend_memory s old) (by decide)]
  simp only [shiftSingle_extend, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]

/-- Appending a destination preserves every initialized source first word. -/
theorem shiftSingle_extend_source (s : State) (destination source : U64) (handle mem : Nat)
    (n : I64) (tail : List (Option U64)) (hh : handle < s.arrays.length) (hm : mem < s.memories.length)
    (hheader : s.arrays[handle]? = some ⟨(mem, one), n⟩)
    (hmemory : s.memories[mem]? = some (some source :: tail)) (hn : 1 ≤ n.val) :
    (mutableGet handle (int 1)).run (shiftSingle_extend s destination) =
      (.ok source, shiftSingle_extend s destination) := by
  apply shiftSingle_read_first _ handle mem n source tail _ _ hn
  · simpa only [shiftSingle_extend, List.getElem?_append_left hh] using hheader
  · simpa only [shiftSingle_extend, List.getElem?_append_left hm] using hmemory

/-- Allocating one fresh chunk appends one unassigned slot and its one-based header. -/
theorem shiftSingle_allocate_chunk (s : State) :
    (allocateChunkVectorModel 1).run s =
      (.ok s.arrays.length,
        ⟨s.memories ++ [[none]], s.arrays ++ [⟨(s.memories.length, one), int 1⟩]⟩) := by
  rfl

/-- Checked multiplication by one preserves every one-word logical length. -/
theorem shiftSingle_checked_one (count : Nat) (hcount : count ≤ 64) :
    JuliaLean.base.checked.checkedMulBits (int 1) (int count) = .ok (int count) := by
  have h : ∀ count : Fin 65,
      JuliaLean.base.checked.checkedMulBits (int 1) (int count.val) = .ok (int count.val) := by decide
  exact h ⟨count, by omega⟩

/-- Checked singleton dimensions compute the single requested length unchanged. -/
theorem shiftSingle_checked_dims (count : Nat) (hcount : count ≤ 64) (s : State) :
    (checkedDimensionsModel [int count]).run s = (.ok (int count), s) := by
  simp only [checkedDimensionsModel, List.forIn_cons, List.forIn_nil, checkedMultiplyMutation,
    shiftSingle_checked_one count hcount, shape_run_bind, shape_run_pure]

/-- Every positive length at most 64 uses exactly one storage chunk. -/
theorem shiftSingle_num_chunks (count : Nat) (hpos : 0 < count) (hcount : count ≤ 64) :
    numBitChunks (int count) = int 1 := by
  have h : ∀ count : Fin 64,
      numBitChunks (int ((count.val + 1 : Nat) : Int)) = int 1 := by decide
  have h' := h ⟨count - 1, by omega⟩
  simpa only [show count - 1 + 1 = count by omega] using h'

/-- Single-word constructor execution separates validation, allocation, and initialization. -/
theorem shiftSingle_construct_single {N : Nat}
    (checked : List I64 → BitMutationM I64) (allocate : Nat → BitMutationM Nat)
    (n : I64) (s allocated initialized : State) (handle : Nat)
    (hneg : ¬ n.val < 0) (hchecked : (checked [n]).run s = (.ok n, s))
    (hcount : numBitChunks n = int 1)
    (hallocate : (allocate 1).run s = (.ok handle, allocated))
    (hwrite : (mutableSet handle (u64 0) (int 1)).run allocated = (.ok (), initialized)) :
    (BitArrayUndef (N := N) checked allocate [n]).run s =
      (.ok ⟨handle, n, [n]⟩, initialized) := by
  simp only [BitArrayUndef, List.forIn_cons, List.forIn_nil, hneg, ite_false,
    shape_run_bind, shape_run_pure, hchecked, hcount,
    show (int 1).val.toNat = 1 from rfl, hallocate,
    show (int 1).val > 0 from by decide, ite_true, hwrite]

/-- Public BitVector allocation for a positive one-word length initializes its sole destination word to zero. -/
theorem shiftSingle_allocate_single (count : Nat) (hpos : 0 < count) (hcount : count ≤ 64) (s : State) :
    (Layer5.Layer2.allocateBitArrayModel (N := 1) [int count]).run s =
      (.ok (⟨s.arrays.length, int count, [int count]⟩ : BitVector), shiftSingle_extend s (u64 0)) := by
  have hneg : ¬ (int count).val < 0 := by rw [packedInt_val count (by omega)]; omega
  have ha : (s.arrays ++ [⟨(s.memories.length, one), int 1⟩])[s.arrays.length]? =
      some (⟨(s.memories.length, one), int 1⟩ : MutableVector) := by
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have hm : (s.memories ++ [[none]])[s.memories.length]? = some [none] := by
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have hwrite := shiftSingle_store_first
    (⟨s.memories ++ [[none]], s.arrays ++ [⟨(s.memories.length, one), int 1⟩]⟩ : State)
    s.arrays.length s.memories.length (int 1) none [] (u64 0) ha hm (by decide)
  simp only [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero] at hwrite
  exact shiftSingle_construct_single checkedDimensionsModel allocateChunkVectorModel (int count) s _ _
    s.arrays.length hneg (shiftSingle_checked_dims count hcount s) (shiftSingle_num_chunks count hpos hcount)
    (shiftSingle_allocate_chunk s) hwrite



/-- The appended destination exposes its sole initialized chunk. -/
theorem shiftSingle_extend_contents (s : State) (word : U64) :
    (shiftSingle_extend s word).contents s.arrays.length = [some word] := by
  simp only [MutableMemory.contents, shiftSingle_extend_header, shiftSingle_extend_memory]
  rfl

/-- The appended one-word header has native length one. -/
theorem shiftSingle_extend_length (s : State) (word : U64) :
    (mutableLength s.arrays.length).run (shiftSingle_extend s word) =
      (.ok (int 1), shiftSingle_extend s word) := by
  simp only [mutableLength, mutableMemoryref, mutableRef, shape_run_bind,
    shape_vector_run, shiftSingle_extend_header, shape_run_pure]

/-- Filling the sole destination chunk with zero performs exactly one store. -/
theorem shiftSingle_fill_chunks_zero (s : State) (word : U64) :
    (Layer5.Layer2.fillChunkVectorModel s.arrays.length (u64 0)).run (shiftSingle_extend s word) =
      (.ok (), shiftSingle_extend s (u64 0)) := by
  apply fillChunkVectorFrom s.arrays.length (u64 0) (int 1) _ _ (shiftSingle_extend_length s word)
  rw [endPop_range_singleton]
  simp only [List.forIn_cons, List.forIn_nil, shape_run_bind,
    shiftSingle_extend_store, shape_run_pure]

/-- The public false constructor composes allocation and filling without inspecting either action. -/
theorem shiftSingleFalseConstruct {N : Nat}
    (allocate : List I64 → BitMutationM (BitArray N))
    (fill : BitArray N → Bool → BitMutationM (BitArray N))
    (n : I64) (B result : BitArray N) (s allocated out : State)
    (ha : (allocate [n]).run s = (.ok B, allocated))
    (hf : (fill B false).run allocated = (.ok result, out)) :
    (falsesIntegerDims allocate fill [n]).run s = (.ok result, out) := by
  simp only [falsesIntegerDims, shape_run_bind, ha, hf]

/-- The public all-false constructor allocates one zero-filled destination chunk. -/
theorem shiftSingle_zero_vector (n : Nat) (hp : 0 < n) (hn : n ≤ 64) (s : State) :
    (Layer5.Layer2.zeroBitVectorModel (int n)).run s =
      (.ok (⟨s.arrays.length, int n, [int n]⟩ : BitVector), shiftSingle_extend s (u64 0)) := by
  have ha := shiftSingle_allocate_single n hp hn s
  have hc := dequeConvertOk false false (shiftSingle_extend s (u64 0)) rfl
  have hf := fillFalseFrom Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel
    (⟨s.arrays.length, int n, [int n]⟩ : BitArray 1) false
    (shiftSingle_extend s (u64 0)) (shiftSingle_extend s (u64 0)) hc
    (fillPositiveLength n hp (by omega)) (shiftSingle_fill_chunks_zero s (u64 0))
  exact shiftSingleFalseConstruct Layer5.Layer2.allocateBitArrayModel
    (fun B value => fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B value)
    (int n) _ _ s _ _ ha hf
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Logical left shifts preserve vector length for all shift counts. -/
theorem shiftSingleLeftLength (xs : List Bool) (count : Nat) :
    (shiftLeftBits xs count).length = xs.length := by
  unfold shiftLeftBits
  split
  · simp only [List.length_replicate]
  · simp only [List.length_append, List.length_drop, List.length_replicate]
    omega

/-- Logical right shifts preserve vector length for all shift counts. -/
theorem shiftSingleRightLength (xs : List Bool) (count : Nat) :
    (shiftRightBits xs count).length = xs.length := by
  unfold shiftRightBits
  split
  · simp only [List.length_replicate]
  · simp only [List.length_append, List.length_take, List.length_replicate,
      Nat.min_eq_left (show xs.length - count ≤ xs.length by omega)]
    omega

/-- A partial left shift reads the remaining suffix and false-fills every vacated position. -/
theorem shiftSingleLeftGet (xs : List Bool) (count bit : Nat) (hc : count < xs.length) :
    (shiftLeftBits xs count).getD bit false =
      if bit < xs.length - count then xs.getD (count + bit) false else false := by
  rw [shiftLeftBits, if_neg (by omega)]
  by_cases hb : bit < xs.length - count
  · rw [if_pos hb, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp only [List.length_drop]; exact hb), List.getElem?_drop]
    rfl
  · rw [if_neg hb, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp only [List.length_drop]; omega)]
    exact shiftSingleFalseGet _ _

/-- A partial right shift false-fills its prefix and reads the retained source prefix. -/
theorem shiftSingleRightGet (xs : List Bool) (count bit : Nat) (hc : count < xs.length) :
    (shiftRightBits xs count).getD bit false =
      if count ≤ bit ∧ bit < xs.length then xs.getD (bit - count) false else false := by
  rw [shiftRightBits, if_neg (by omega)]
  by_cases hb : bit < count
  · rw [if_neg (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp only [List.length_replicate]; exact hb)]
    exact shiftSingleFalseGet count bit
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp only [List.length_replicate]; omega), List.length_replicate]
    by_cases hi : bit < xs.length
    · rw [if_pos (by omega), List.getElem?_take_of_lt (by omega)]
      rfl
    · rw [if_neg (by omega), List.getElem?_take_eq_none (by omega)]
      rfl

/-- Copying a suffix to bit zero in a zero-filled word implements logical left shift. -/
theorem shiftSingleCopyLeft (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hn : xs.length ≤ 64) :
    shiftSingleCopyWord (u64 0) (packedPrefix xs 0 64) 0 count (xs.length - count) =
      packedPrefix (shiftLeftBits xs count) 0 64 := by
  apply packedBit_ext
  intro bit hb
  rw [shiftSingleCopyBit _ _ _ _ _ bit (by omega) (by omega) hb,
    packedWord_bit (shiftLeftBits xs count) 0 bit hb]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_and]
  rw [shiftSingleLeftGet xs count bit hc]
  by_cases hi : bit < xs.length - count
  · rw [if_pos hi, if_pos hi, packedWord_bit xs 0 (bit + count) (by omega)]
    simp only [Nat.zero_mul, Nat.zero_add]
    congr 1
    omega
  · rw [if_neg hi, if_neg hi, packedBit_zero]

/-- Copying a prefix upward in a zero-filled word implements logical right shift. -/
theorem shiftSingleCopyRight (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hn : xs.length ≤ 64) :
    shiftSingleCopyWord (u64 0) (packedPrefix xs 0 64) count 0 (xs.length - count) =
      packedPrefix (shiftRightBits xs count) 0 64 := by
  apply packedBit_ext
  intro bit hb
  rw [shiftSingleCopyBit _ _ _ _ _ bit (by omega) (by omega) hb,
    packedWord_bit (shiftRightBits xs count) 0 bit hb]
  simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul]
  have hsum : count + (xs.length - count) = xs.length := by omega
  rw [hsum, shiftSingleRightGet xs count bit hc]
  by_cases hi : count ≤ bit ∧ bit < xs.length
  · rw [if_pos hi, if_pos hi, packedWord_bit xs 0 (bit - count) (by omega)]
    simp only [Nat.zero_mul, Nat.zero_add]
  · rw [if_neg hi, if_neg hi, packedBit_zero]

/-- The zero-count left shift is the original list. -/
theorem shiftSingleLeftZero (xs : List Bool) : shiftLeftBits xs 0 = xs := by
  unfold shiftLeftBits
  by_cases hz : xs = []
  · subst xs
    rfl
  · have hp : 0 < xs.length := List.length_pos_iff.mpr hz
    rw [if_neg (by omega)]
    simp only [List.drop_zero, List.replicate_zero, List.append_nil]

/-- The zero-count right shift is the original list. -/
theorem shiftSingleRightZero (xs : List Bool) : shiftRightBits xs 0 = xs := by
  unfold shiftRightBits
  by_cases hz : xs = []
  · subst xs
    rfl
  · have hp : 0 < xs.length := List.length_pos_iff.mpr hz
    rw [if_neg (by omega)]
    simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, List.take_length]
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- An allocated destination preserves the original one-chunk source word. -/
theorem shiftSingleSourceRead (xs : List Bool) (destination : U64)
    (hp : 0 < xs.length) (hn : xs.length ≤ 64) :
    (mutableGet 0 (int 1)).run (shiftSingle_extend (initWords (encodeBits xs)) destination) =
      (.ok (packedPrefix xs 0 64), shiftSingle_extend (initWords (encodeBits xs)) destination) := by
  rw [rangeSingleEncoding xs hp hn]
  exact shiftSingle_extend_source (initWords [packedPrefix xs 0 64]) destination
    (packedPrefix xs 0 64) 0 0 (int 1) (List.replicate 32 none)
    (by change 0 < 1; decide) (by change 0 < 1; decide) rfl rfl (by decide)

/-- An allocated destination preserves the original source's one-word length. -/
theorem shiftSingleSourceLength (xs : List Bool) (destination : U64)
    (hp : 0 < xs.length) (hn : xs.length ≤ 64) :
    (mutableLength 0).run (shiftSingle_extend (initWords (encodeBits xs)) destination) =
      (.ok (int 1), shiftSingle_extend (initWords (encodeBits xs)) destination) := by
  rw [rangeSingleEncoding xs hp hn]
  exact shiftSingleLengthFrom _ 0 0 (int 1) rfl

/-- A positive unsigned left shift composes zero allocation with its suffix copy. -/
theorem shiftSingleLeftFrom (asUInt : I64 → U64) (asInt : U64 → I64)
    (copy : BitVector → BitMutationM BitVector) (falses : I64 → BitMutationM BitVector)
    (B A : BitVector) (i : U64) (s allocated out : State)
    (hz : (i == u64 0) = false) (hi : asUInt B.len > i)
    (ha : (falses B.len).run s = (.ok A, allocated))
    (hc : (copyChunks A.chunks (int 1) B.chunks (asInt i + int 1) (B.len - asInt i)).run allocated =
      (.ok (), out)) :
    (bitVectorShiftLeftUnsigned asUInt asInt copy falses B i).run s = (.ok A, out) := by
  simp only [bitVectorShiftLeftUnsigned, hz, Bool.false_eq_true, ite_false, shape_run_bind,
    ha, hi, ite_true, hc, shape_run_pure]

/-- A positive unsigned right shift composes zero allocation with its prefix copy. -/
theorem shiftSingleRightFrom (asUInt : I64 → U64) (asInt : U64 → I64)
    (copy : BitVector → BitMutationM BitVector) (falses : I64 → BitMutationM BitVector)
    (B A : BitVector) (i : U64) (s allocated out : State)
    (hz : (i == u64 0) = false) (hi : asUInt B.len > i)
    (ha : (falses B.len).run s = (.ok A, allocated))
    (hc : (copyChunks A.chunks (asInt i + int 1) B.chunks (int 1) (B.len - asInt i)).run allocated =
      (.ok (), out)) :
    (bitVectorShiftRightUnsigned asUInt asInt copy falses B i).run s = (.ok A, out) := by
  simp only [bitVectorShiftRightUnsigned, hz, Bool.false_eq_true, ite_false, shape_run_bind,
    ha, hi, ite_true, hc, shape_run_pure]

/-- A left shift at least as long as the input returns the allocated all-false vector. -/
theorem shiftSingleLeftLargeFrom (asUInt : I64 → U64) (asInt : U64 → I64)
    (copy : BitVector → BitMutationM BitVector) (falses : I64 → BitMutationM BitVector)
    (B A : BitVector) (i : U64) (s out : State)
    (hz : (i == u64 0) = false) (hi : ¬ asUInt B.len > i)
    (ha : (falses B.len).run s = (.ok A, out)) :
    (bitVectorShiftLeftUnsigned asUInt asInt copy falses B i).run s = (.ok A, out) := by
  simp only [bitVectorShiftLeftUnsigned, hz, Bool.false_eq_true, ite_false, shape_run_bind,
    ha, hi, shape_run_pure]

/-- A right shift at least as long as the input returns the allocated all-false vector. -/
theorem shiftSingleRightLargeFrom (asUInt : I64 → U64) (asInt : U64 → I64)
    (copy : BitVector → BitMutationM BitVector) (falses : I64 → BitMutationM BitVector)
    (B A : BitVector) (i : U64) (s out : State)
    (hz : (i == u64 0) = false) (hi : ¬ asUInt B.len > i)
    (ha : (falses B.len).run s = (.ok A, out)) :
    (bitVectorShiftRightUnsigned asUInt asInt copy falses B i).run s = (.ok A, out) := by
  simp only [bitVectorShiftRightUnsigned, hz, Bool.false_eq_true, ite_false, shape_run_bind,
    ha, hi, shape_run_pure]

/-- Equal-size one-word copying transfers the sole source chunk directly. -/
theorem shiftSingleCopytoFrom (B A : BitArray 1) (word : U64) (s out : State)
    (hlen : B.len = A.len)
    (hld : (mutableLength A.chunks).run s = (.ok (int 1), s))
    (hls : (mutableLength B.chunks).run s = (.ok (int 1), s))
    (hg : (mutableGet B.chunks (int 1)).run s = (.ok word, s))
    (hw : (mutableSet A.chunks word (int 1)).run s = (.ok (), out)) :
    (bitArrayCopyto A B).run s = (.ok A, out) := by
  have hn : ¬ B.len > A.len := by rw [hlen]; exact Int.lt_irrefl _
  have he : (B.len == A.len) = true := by rw [hlen]; exact beq_self_eq_true _
  simp only [bitArrayCopyto, hn, ite_false, shape_run_bind, hld, hls,
    show ¬ int 1 < int 1 from by decide,
    show (int 1 == int 0) = false from rfl, Bool.false_eq_true,
    show intRange (int 1) (int 1 - int 1) = [] from rfl,
    List.forIn_nil, shape_run_pure, he, ite_true, hg, hw]

/-- Public copying composes allocation and the installed copy-to operation. -/
theorem shiftSinglePublicCopyFrom (B A : BitArray 1) (s allocated out : State)
    (ha : (Layer5.Layer2.allocateBitArrayModel B.dims).run s = (.ok A, allocated))
    (hc : (bitArrayCopyto A B).run allocated = (.ok A, out)) :
    (Layer5.Layer2.copyBitVectorPublic B).run s = (.ok A, out) := by
  simp only [Layer5.Layer2.copyBitVectorPublic, JuliaLean.base.abstractarray.copyMutableArray,
    JuliaLean.base.bitarray.similarBitArray, shape_run_bind, ha, hc]

/-- A zero shift's public copy creates one independent word with exactly the source contents. -/
theorem shiftSingleCopyCanonical (xs : List Bool) (hp : 0 < xs.length) (hn : xs.length ≤ 64) :
    (Layer5.Layer2.copyBitVectorPublic (vectorBits xs)).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftSingle_extend (initWords (encodeBits xs)) (packedPrefix xs 0 64)) := by
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  have ha : (Layer5.Layer2.allocateBitArrayModel (vectorBits xs).dims).run s =
      (.ok A, shiftSingle_extend s (u64 0)) := shiftSingle_allocate_single xs.length hp hn s
  apply shiftSinglePublicCopyFrom (vectorBits xs) A s (shiftSingle_extend s (u64 0)) _ ha
  apply shiftSingleCopytoFrom (vectorBits xs) A (packedPrefix xs 0 64) _ _ rfl
  · exact shiftSingle_extend_length s (u64 0)
  · exact shiftSingleSourceLength xs (u64 0) hp hn
  · exact shiftSingleSourceRead xs (u64 0) hp hn
  · exact shiftSingle_extend_store s (u64 0) (packedPrefix xs 0 64)

/-- Unsigned reinterpretation preserves a nonnegative single-word logical length. -/
theorem shiftSingleUnsignedLength (n : Nat) (hn : n ≤ 64) :
    (JuliaLean.base.int.unsigned (int n)).val = n := by
  rw [JuliaLean.Proofs.base.int.unsigned_val, packedInt_val n (by omega)]
  apply wrapInt_of_inRange
  change 0 ≤ (n : Int) ∧ (n : Int) ≤ 18446744073709551615
  omega

/-- An unsigned value is exactly the natural number obtained from its nonnegative value. -/
theorem shiftSingleUnsignedNat (i : U64) : ((i.val.toNat : Nat) : Int) = i.val := by
  have h := i.property
  change 0 ≤ i.val ∧ i.val ≤ 18446744073709551615 at h
  exact Int.toNat_of_nonneg h.1

/-- The zero natural unsigned count is the native zero word. -/
theorem shiftSingleUnsignedZero (i : U64) (hz : i.val.toNat = 0) : i = u64 0 := by
  apply Subtype.ext
  have h := shiftSingleUnsignedNat i
  rw [hz] at h
  exact h.symm

/-- A positive natural unsigned count is distinct from native zero. -/
theorem shiftSingleUnsignedNonzero (i : U64) (hp : 0 < i.val.toNat) : (i == u64 0) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro he
  subst i
  exact (Nat.lt_irrefl 0) hp

/-- A partial one-word unsigned left shift installs the exact encoded shifted list. -/
theorem shiftSingleLeftPartial (xs : List Bool) (i : U64)
    (hp : 0 < i.val.toNat) (hi : i.val.toNat < xs.length) (hn : xs.length ≤ 64) :
    (Layer5.Layer2.shiftLeftUnsignedModel (vectorBits xs) i).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftSingle_extend (initWords (encodeBits xs))
          (packedPrefix (shiftLeftBits xs i.val.toNat) 0 64)) := by
  let s := initWords (encodeBits xs)
  let n := i.val.toNat
  have hncast : (n : Int) = i.val := shiftSingleUnsignedNat i
  have hcast : int i.val = int n := congrArg int hncast.symm
  have hsum : int n + int 1 = int ((n + 1 : Nat) : Int) := by rw [packedInt_add]; rfl
  have hdiff : int xs.length - int n = int ((xs.length - n : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    omega
  have hcmp : JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
    change i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
    rw [shiftSingleUnsignedLength xs.length hn, ← hncast]
    omega
  have ha := shiftSingle_zero_vector xs.length (by omega) hn s
  have hr := shiftSingleCopyRun 1 0 0 n (xs.length - n)
    (shiftSingle_extend s (u64 0))
    (shiftSingle_extend s (shiftSingleCopyWord (u64 0) (packedPrefix xs 0 64) 0 n (xs.length - n)))
    (u64 0) (packedPrefix xs 0 64) (by decide) (by omega) (by omega) (by omega)
    (shiftSingleSourceRead xs (u64 0) (by omega) hn)
    (shiftSingle_extend_read s (u64 0))
    (shiftSingle_extend_store s (u64 0) _)
  rw [shiftSingleCopyLeft xs n hi hn] at hr
  apply shiftSingleLeftFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
    Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
    (vectorBits xs) (⟨1, int xs.length, [int xs.length]⟩ : BitVector) i s _ _
    (shiftSingleUnsignedNonzero i hp) hcmp ha
  change (copyChunks 1 (int 1) 0 (int i.val + int 1) (int xs.length - int i.val)).run _ = _
  rw [hcast, hsum, hdiff]
  simpa only [Nat.zero_add, Int.ofNat_one] using hr

/-- A partial one-word unsigned right shift installs the exact encoded shifted list. -/
theorem shiftSingleRightPartial (xs : List Bool) (i : U64)
    (hp : 0 < i.val.toNat) (hi : i.val.toNat < xs.length) (hn : xs.length ≤ 64) :
    (Layer5.Layer2.shiftRightUnsignedModel (vectorBits xs) i).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftSingle_extend (initWords (encodeBits xs))
          (packedPrefix (shiftRightBits xs i.val.toNat) 0 64)) := by
  let s := initWords (encodeBits xs)
  let n := i.val.toNat
  have hncast : (n : Int) = i.val := shiftSingleUnsignedNat i
  have hcast : int i.val = int n := congrArg int hncast.symm
  have hsum : int n + int 1 = int ((n + 1 : Nat) : Int) := by rw [packedInt_add]; rfl
  have hdiff : int xs.length - int n = int ((xs.length - n : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    omega
  have hcmp : JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
    change i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
    rw [shiftSingleUnsignedLength xs.length hn, ← hncast]
    omega
  have ha := shiftSingle_zero_vector xs.length (by omega) hn s
  have hr := shiftSingleCopyRun 1 0 n 0 (xs.length - n)
    (shiftSingle_extend s (u64 0))
    (shiftSingle_extend s (shiftSingleCopyWord (u64 0) (packedPrefix xs 0 64) n 0 (xs.length - n)))
    (u64 0) (packedPrefix xs 0 64) (by decide) (by omega) (by omega) (by omega)
    (shiftSingleSourceRead xs (u64 0) (by omega) hn)
    (shiftSingle_extend_read s (u64 0))
    (shiftSingle_extend_store s (u64 0) _)
  rw [shiftSingleCopyRight xs n hi hn] at hr
  apply shiftSingleRightFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
    Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
    (vectorBits xs) (⟨1, int xs.length, [int xs.length]⟩ : BitVector) i s _ _
    (shiftSingleUnsignedNonzero i hp) hcmp ha
  change (copyChunks 1 (int i.val + int 1) 0 (int 1) (int xs.length - int i.val)).run _ = _
  rw [hcast, hsum, hdiff]
  simpa only [Nat.zero_add, Int.ofNat_one] using hr

/-- Every unsigned left-shift count, including zero and oversized counts, is correct on a nonempty single chunk. -/
theorem shiftSingleLeftCanonical (xs : List Bool) (i : U64)
    (hp : 0 < xs.length) (hn : xs.length ≤ 64) :
    (Layer5.Layer2.shiftLeftUnsignedModel (vectorBits xs) i).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftSingle_extend (initWords (encodeBits xs))
          (packedPrefix (shiftLeftBits xs i.val.toNat) 0 64)) := by
  by_cases hz : i.val.toNat = 0
  · have he := shiftSingleUnsignedZero i hz
    subst i
    rw [show (u64 0).val.toNat = 0 from rfl, shiftSingleLeftZero]
    simp only [Layer5.Layer2.shiftLeftUnsignedModel, bitVectorShiftLeftUnsigned,
      beq_self_eq_true, ite_true]
    exact shiftSingleCopyCanonical xs hp hn
  · have hi : 0 < i.val.toNat := by omega
    by_cases hsmall : i.val.toNat < xs.length
    · exact shiftSingleLeftPartial xs i hi hsmall hn
    · have hcmp : ¬ JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
        change ¬ i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
        rw [shiftSingleUnsignedLength xs.length hn, ← shiftSingleUnsignedNat i]
        omega
      rw [shiftLeftBits, if_pos (by omega), shiftSingleFalseWord]
      exact shiftSingleLeftLargeFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
        Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
        (vectorBits xs) _ i _ _ (shiftSingleUnsignedNonzero i hi) hcmp
        (shiftSingle_zero_vector xs.length hp hn _)

/-- Every unsigned right-shift count, including zero and oversized counts, is correct on a nonempty single chunk. -/
theorem shiftSingleRightCanonical (xs : List Bool) (i : U64)
    (hp : 0 < xs.length) (hn : xs.length ≤ 64) :
    (Layer5.Layer2.shiftRightUnsignedModel (vectorBits xs) i).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftSingle_extend (initWords (encodeBits xs))
          (packedPrefix (shiftRightBits xs i.val.toNat) 0 64)) := by
  by_cases hz : i.val.toNat = 0
  · have he := shiftSingleUnsignedZero i hz
    subst i
    rw [show (u64 0).val.toNat = 0 from rfl, shiftSingleRightZero]
    simp only [Layer5.Layer2.shiftRightUnsignedModel, bitVectorShiftRightUnsigned,
      beq_self_eq_true, ite_true]
    exact shiftSingleCopyCanonical xs hp hn
  · have hi : 0 < i.val.toNat := by omega
    by_cases hsmall : i.val.toNat < xs.length
    · exact shiftSingleRightPartial xs i hi hsmall hn
    · have hcmp : ¬ JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
        change ¬ i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
        rw [shiftSingleUnsignedLength xs.length hn, ← shiftSingleUnsignedNat i]
        omega
      rw [shiftRightBits, if_pos (by omega), shiftSingleFalseWord]
      exact shiftSingleRightLargeFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
        Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
        (vectorBits xs) _ i _ _ (shiftSingleUnsignedNonzero i hi) hcmp
        (shiftSingle_zero_vector xs.length hp hn _)

/-- Nonnegative signed shift counts reinterpret to their mathematical magnitude. -/
theorem shiftSingleNonnegativeMagnitude (i : I64) (hi : 0 ≤ i.val) :
    (JuliaLean.base.int.unsigned i).val.toNat = i.val.natAbs := by
  have he := JuliaLean.Proofs.base.int.pattern_unsigned_count i hi
  rw [JuliaLean.Proofs.base.int.pattern_of_unsigned (by rfl)] at he
  have ha := Int.natAbs_of_nonneg hi
  omega

/-- Negating then reinterpreting a negative count gives its magnitude even at the minimum native Int. -/
theorem shiftSingleNegativeMagnitude (i : I64) (hi : ¬ 0 ≤ i.val) :
    (JuliaLean.base.int.unsigned (-i)).val.toNat = i.val.natAbs := by
  have he := JuliaLean.Proofs.base.int.pattern_unsigned_neg_count i hi
  rw [JuliaLean.Proofs.base.int.pattern_of_unsigned (by rfl)] at he
  have ha := Int.ofNat_natAbs_of_nonpos (show i.val ≤ 0 by omega)
  have hneg : JuliaLean.base.int.neg i = -i := by
    apply Subtype.ext
    exact JuliaLean.Proofs.base.int.neg_int_val i
  rw [hneg] at he
  omega

/-- Both signed shifts dispatch to the correct unsigned direction for every native count. -/
theorem shiftSingleSignedRuns (xs : List Bool) (i : I64)
    (hp : 0 < xs.length) (hn : xs.length ≤ 64) :
    let B := vectorBits xs
    let s := initWords (encodeBits xs)
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel B i).run s =
        (.ok A, shiftSingle_extend s (packedPrefix
          (if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs) 0 64)) ∧
    (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel B i).run s =
        (.ok A, shiftSingle_extend s (packedPrefix
          (if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs) 0 64)) := by
  dsimp only
  by_cases hi : 0 ≤ i.val
  · have hc := shiftSingleNonnegativeMagnitude i hi
    have hl := shiftSingleLeftCanonical xs (JuliaLean.base.int.unsigned i) hp hn
    have hr := shiftSingleRightCanonical xs (JuliaLean.base.int.unsigned i) hp hn
    rw [hc] at hl hr
    have hcond : i ≥ int 0 := hi
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq,
      hcond, hi, ite_true]
    exact ⟨hl, hr⟩
  · have hc := shiftSingleNegativeMagnitude i hi
    have hl := shiftSingleLeftCanonical xs (JuliaLean.base.int.unsigned (-i)) hp hn
    have hr := shiftSingleRightCanonical xs (JuliaLean.base.int.unsigned (-i)) hp hn
    rw [hc] at hl hr
    have hcond : ¬ i ≥ int 0 := hi
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq,
      hcond, hi, ite_false, Layer5.Layer2.shiftLeftSignedArgModel, Layer5.Layer2.shiftRightSignedArgModel]
    exact ⟨hr, hl⟩

/-- Every encoded one-word destination has the requested logical values and invariant. -/
theorem shiftSingleObservations (s : State) (xs : List Bool) (B : BitArray 1)
    (hp : 0 < xs.length) (hn : xs.length ≤ 64)
    (hc : B.chunks = s.arrays.length) (hl : B.len = int xs.length) :
    bitValues (shiftSingle_extend s (packedPrefix xs 0 64)) B = xs ∧
      Layer5.Layer2.PackedInvariant (shiftSingle_extend s (packedPrefix xs 0 64)) B := by
  have hcontents : (shiftSingle_extend s (packedPrefix xs 0 64)).contents B.chunks =
      (encodeBits xs).map some := by
    rw [hc, shiftSingle_extend_contents, rangeSingleEncoding xs hp hn]
    rfl
  exact ⟨scalar_bitValues_contents _ B xs (by omega) hl hcontents,
    scalar_invariant_of_contents _ B xs (by omega) hl hcontents⟩

/-- Both signed-shift results are logically correct and zero-padded for every nonempty single-chunk input. -/
theorem shiftSingleSignedCorrect (xs : List Bool) (i : I64)
    (hp : 0 < xs.length) (hn : xs.length ≤ 64) :
    ∃ A leftState rightState,
      (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, leftState) ∧
      (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, rightState) ∧
      bitValues leftState A = (if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs) ∧
      bitValues rightState A = (if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs) ∧
      Layer5.Layer2.PackedInvariant leftState A ∧ Layer5.Layer2.PackedInvariant rightState A := by
  let left := if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs
  let right := if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  have hl : left.length = xs.length := by
    unfold left
    split <;> simp only [shiftSingleLeftLength, shiftSingleRightLength]
  have hr : right.length = xs.length := by
    unfold right
    split <;> simp only [shiftSingleLeftLength, shiftSingleRightLength]
  have hol := shiftSingleObservations s left A (by rw [hl]; exact hp) (by rw [hl]; exact hn) rfl
    (by change int xs.length = int left.length; rw [hl])
  have hor := shiftSingleObservations s right A (by rw [hr]; exact hp) (by rw [hr]; exact hn) rfl
    (by change int xs.length = int right.length; rw [hr])
  have hrun := shiftSingleSignedRuns xs i hp hn
  exact ⟨A, shiftSingle_extend s (packedPrefix left 0 64), shiftSingle_extend s (packedPrefix right 0 64),
    hrun.1, hrun.2, hol.1, hor.1, hol.2, hor.2⟩

/-- The signed-shift contract holds for every native count on a nonempty one-chunk vector. -/
theorem BitarraysShift_nonemptySingleChunk (xs : List Bool) (i : I64)
    (hp : 0 < xs.length) (hn : xs.length ≤ 64) : Layer5.Layer2.ShiftAgrees xs i := by
  obtain ⟨A, leftState, rightState, hl, hr, hvl, hvr, _, _⟩ := shiftSingleSignedCorrect xs i hp hn
  unfold Layer5.Layer2.ShiftAgrees
  dsimp only
  rw [hl, hr]
  exact ⟨hvl, hvr⟩

/-- The zero-dimensional constructor composes checked dimensions with empty allocation. -/
theorem shiftEmptyConstructorFrom
    (checked : List I64 → BitMutationM I64) (allocate : Nat → BitMutationM Nat)
    (s out : State) (handle : Nat)
    (hc : (checked [int 0]).run s = (.ok (int 0), s))
    (ha : (allocate 0).run s = (.ok handle, out)) :
    (BitArrayUndef (N := 1) checked allocate [int 0]).run s =
      (.ok ⟨handle, int 0, [int 0]⟩, out) := by
  simp only [BitArrayUndef, List.forIn_cons, List.forIn_nil,
    show ¬ (int 0).val < 0 from by decide, ite_false, shape_run_bind, shape_run_pure, hc,
    show numBitChunks (int 0) = int 0 from rfl, show (int 0).val.toNat = 0 from rfl,
    ha, show ¬ (int 0).val > 0 from by decide]

/-- Public empty-vector allocation creates exactly the fresh empty store. -/
theorem shiftEmptyAllocate (s : State) :
    (Layer5.Layer2.allocateBitArrayModel (N := 1) [int 0]).run s =
      (.ok ⟨s.arrays.length, int 0, [int 0]⟩, shiftEmptyExtend s) := by
  have ha : (allocateChunkVectorModel 0).run s = (.ok s.arrays.length, shiftEmptyExtend s) := rfl
  exact shiftEmptyConstructorFrom checkedDimensionsModel allocateChunkVectorModel s _ s.arrays.length
    (shiftSingle_checked_dims 0 (by decide) s) ha

/-- Public false construction of length zero allocates no visible words. -/
theorem shiftEmptyZeroVector (s : State) :
    (Layer5.Layer2.zeroBitVectorModel (int 0)).run s =
      (.ok (⟨s.arrays.length, int 0, [int 0]⟩ : BitVector), shiftEmptyExtend s) := by
  have ha := shiftEmptyAllocate s
  have hc := dequeConvertOk false false (shiftEmptyExtend s) rfl
  have hf := fillEmptyFrom Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel
    (⟨s.arrays.length, int 0, [int 0]⟩ : BitArray 1) false false (shiftEmptyExtend s) hc rfl
  exact shiftSingleFalseConstruct Layer5.Layer2.allocateBitArrayModel
    (fun B value => fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B value)
    (int 0) _ _ s _ _ ha hf

/-- Copying equal-size empty chunk vectors returns before reading any word. -/
theorem shiftEmptyCopytoFrom (A B : BitArray 1) (s : State)
    (he : B.len = A.len)
    (hd : (mutableLength A.chunks).run s = (.ok (int 0), s))
    (hs : (mutableLength B.chunks).run s = (.ok (int 0), s)) :
    (bitArrayCopyto A B).run s = (.ok A, s) := by
  have hlen : ¬ B.len > A.len := by rw [he]; exact Int.lt_irrefl _
  simp only [bitArrayCopyto, hlen, ite_false, shape_run_bind, hd, hs,
    show ¬ int 0 < int 0 from by decide, beq_self_eq_true, ite_true, shape_run_pure]

/-- Public copying of the empty input creates an independent empty result. -/
theorem shiftEmptyCopy :
    (Layer5.Layer2.copyBitVectorPublic (vectorBits [])).run (initWords (encodeBits [])) =
      (.ok (⟨1, int 0, [int 0]⟩ : BitVector), shiftEmptyExtend (initWords (encodeBits []))) := by
  let s := initWords (encodeBits [])
  let A : BitArray 1 := ⟨1, int 0, [int 0]⟩
  apply shiftSinglePublicCopyFrom (vectorBits []) A s (shiftEmptyExtend s) _ (shiftEmptyAllocate s)
  apply shiftEmptyCopytoFrom A (vectorBits []) (shiftEmptyExtend s) rfl
  · exact shiftSingleLengthFrom (shiftEmptyExtend s) 1 1 (int 0) (shiftEmptyHeader s)
  · exact shiftSingleLengthFrom (shiftEmptyExtend s) 0 0 (int 0) rfl

/-- Every unsigned left count gives the same empty public result on the empty input. -/
theorem shiftEmptyLeft (i : U64) :
    (Layer5.Layer2.shiftLeftUnsignedModel (vectorBits []) i).run (initWords (encodeBits [])) =
      (.ok (⟨1, int 0, [int 0]⟩ : BitVector), shiftEmptyExtend (initWords (encodeBits []))) := by
  by_cases hz : i = u64 0
  · subst i
    simp only [Layer5.Layer2.shiftLeftUnsignedModel, bitVectorShiftLeftUnsigned,
      beq_self_eq_true, ite_true]
    exact shiftEmptyCopy
  · have hbeq : (i == u64 0) = false := beq_eq_false_iff_ne.mpr hz
    have hcmp : ¬ JuliaLean.base.int.unsigned (vectorBits []).len > i := by
      change ¬ i.val < 0
      have hi := i.property
      change 0 ≤ i.val ∧ i.val ≤ 18446744073709551615 at hi
      omega
    exact shiftSingleLeftLargeFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
      Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
      (vectorBits []) _ i _ _ hbeq hcmp (shiftEmptyZeroVector _)

/-- Every unsigned right count gives the same empty public result on the empty input. -/
theorem shiftEmptyRight (i : U64) :
    (Layer5.Layer2.shiftRightUnsignedModel (vectorBits []) i).run (initWords (encodeBits [])) =
      (.ok (⟨1, int 0, [int 0]⟩ : BitVector), shiftEmptyExtend (initWords (encodeBits []))) := by
  by_cases hz : i = u64 0
  · subst i
    simp only [Layer5.Layer2.shiftRightUnsignedModel, bitVectorShiftRightUnsigned,
      beq_self_eq_true, ite_true]
    exact shiftEmptyCopy
  · have hbeq : (i == u64 0) = false := beq_eq_false_iff_ne.mpr hz
    have hcmp : ¬ JuliaLean.base.int.unsigned (vectorBits []).len > i := by
      change ¬ i.val < 0
      have hi := i.property
      change 0 ≤ i.val ∧ i.val ≤ 18446744073709551615 at hi
      omega
    exact shiftSingleRightLargeFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
      Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
      (vectorBits []) _ i _ _ hbeq hcmp (shiftEmptyZeroVector _)

/-- Signed dispatch retains the empty result for all Int values, including both endpoints. -/
theorem shiftEmptySignedRuns (i : I64) :
    (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel
      (vectorBits []) i).run (initWords (encodeBits [])) =
        (.ok (⟨1, int 0, [int 0]⟩ : BitVector), shiftEmptyExtend (initWords (encodeBits []))) ∧
    (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel
      (vectorBits []) i).run (initWords (encodeBits [])) =
        (.ok (⟨1, int 0, [int 0]⟩ : BitVector), shiftEmptyExtend (initWords (encodeBits []))) := by
  by_cases h : i ≥ int 0
  · simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq, h, ite_true]
    exact ⟨shiftEmptyLeft _, shiftEmptyRight _⟩
  · simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq, h, ite_false,
      Layer5.Layer2.shiftLeftSignedArgModel, Layer5.Layer2.shiftRightSignedArgModel]
    exact ⟨shiftEmptyRight _, shiftEmptyLeft _⟩

/-- The signed-shift assertion holds for the empty input at every native shift count. -/
theorem BitarraysShift_empty (i : I64) : Layer5.Layer2.ShiftAgrees [] i := by
  have hr := shiftEmptySignedRuns i
  unfold Layer5.Layer2.ShiftAgrees
  dsimp only
  rw [hr.1, hr.2]
  have hz : bitValues (shiftEmptyExtend (initWords (encodeBits [])))
      (⟨1, int 0, [int 0]⟩ : BitVector) = [] := rfl
  simp only [hz, shiftLeftBits, shiftRightBits, List.length_nil, Nat.zero_le, ite_true,
    List.replicate_zero, ite_self]
  exact ⟨True.intro, True.intro⟩

/-- Empty shifted outputs also satisfy the exact packed-count and zero-padding invariant. -/
theorem shiftEmptyInvariant (s : State) :
    Layer5.Layer2.PackedInvariant (shiftEmptyExtend s)
      (⟨s.arrays.length, int 0, [int 0]⟩ : BitArray 1) := by
  apply scalar_invariant_of_contents _ _ [] (by decide) rfl
  exact shiftEmptyContents s

/-- The signed-shift contract holds for every single-chunk input, including empty vectors and all native counts. -/
theorem BitarraysShift_singleChunk (xs : List Bool) (i : I64) (hn : xs.length ≤ 64) :
    Layer5.Layer2.ShiftAgrees xs i := by
  by_cases hz : xs = []
  · subst xs
    exact BitarraysShift_empty i
  · exact BitarraysShift_nonemptySingleChunk xs i (List.length_pos_iff.mpr hz) hn

/-- A known initialized second slot can be read through an arbitrary valid header. -/
theorem shiftPairReadSecond (s : State) (handle mem : Nat) (n : I64)
    (first : Option U64) (word : U64) (tail : List (Option U64))
    (ha : s.arrays[handle]? = some ⟨(mem, one), n⟩)
    (hm : s.memories[mem]? = some (first :: some word :: tail)) (hn : 2 ≤ n.val) :
    (mutableGet handle (int 2)).run s = (.ok word, s) := by
  have hb : 1 ≤ (int 2).val ∧ int 2 ≤ n := ⟨by decide, hn⟩
  simp only [mutableGet, mutableVector, memoryRead, shape_run_bind, shape_run_get,
    ha, hm, shape_run_pure, hb, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-- Replacing a second slot preserves the first slot and every vector header. -/
theorem shiftPairStoreSecond (s : State) (handle mem : Nat) (n : I64)
    (first old : Option U64) (tail : List (Option U64)) (word : U64)
    (ha : s.arrays[handle]? = some ⟨(mem, one), n⟩)
    (hm : s.memories[mem]? = some (first :: old :: tail)) (hn : 2 ≤ n.val) :
    (mutableSet handle word (int 2)).run s =
      (.ok (), {s with memories := s.memories.set mem (first :: some word :: tail)}) := by
  have hb : one ≤ int 2 ∧ int 2 ≤ n := ⟨by decide, hn⟩
  have hmBound : 1 ≤ (int 2).val ∧ (int 2).val ≤ ((first :: old :: tail).length : Int) := by
    change 1 ≤ 2 ∧ 2 ≤ ((first :: old :: tail).length : Int)
    simp only [List.length_cons]
    omega
  simp only [mutableSet, setindexTyped, mutableBounds, mutableInBounds,
    mutableLength, mutableMemoryref, mutableRef, shape_run_bind, shape_vector_run,
    ha, shape_run_pure, hb, and_self, decide_true, Bool.not_true, Bool.false_eq_true,
    ite_false, shape_one_add_sub_one, memoryWrite, memoryRead, shape_run_get, hm,
    hmBound, shape_run_modify]
  rfl

/-- An appended two-word destination, allowing either slot to remain unspecified during allocation. -/
def shiftPairHeap (s : State) (low high : Option U64) : State :=
  ⟨s.memories ++ [[low, high]], s.arrays ++ [⟨(s.memories.length, one), int 2⟩]⟩

/-- A fully initialized appended two-word destination. -/
def shiftPairExtend (s : State) (low high : U64) : State := shiftPairHeap s (some low) (some high)

theorem shiftPairHeader (s : State) (low high : Option U64) :
    (shiftPairHeap s low high).arrays[s.arrays.length]? =
      some ⟨(s.memories.length, one), int 2⟩ := by
  simp only [shiftPairHeap, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

theorem shiftPairMemory (s : State) (low high : Option U64) :
    (shiftPairHeap s low high).memories[s.memories.length]? = some [low, high] := by
  simp only [shiftPairHeap, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

theorem shiftPairDestLow (s : State) (low : U64) (high : Option U64) :
    (mutableGet s.arrays.length (int 1)).run (shiftPairHeap s (some low) high) =
      (.ok low, shiftPairHeap s (some low) high) :=
  shiftSingle_read_first _ _ _ _ low [high] (shiftPairHeader s (some low) high)
    (shiftPairMemory s (some low) high) (by decide)

theorem shiftPairDestHigh (s : State) (low : Option U64) (high : U64) :
    (mutableGet s.arrays.length (int 2)).run (shiftPairHeap s low (some high)) =
      (.ok high, shiftPairHeap s low (some high)) :=
  shiftPairReadSecond _ _ _ _ low high [] (shiftPairHeader s low (some high))
    (shiftPairMemory s low (some high)) (by decide)

theorem shiftPairWriteLow (s : State) (low high : Option U64) (word : U64) :
    (mutableSet s.arrays.length word (int 1)).run (shiftPairHeap s low high) =
      (.ok (), shiftPairHeap s (some word) high) := by
  rw [shiftSingle_store_first _ _ _ _ low [high] word (shiftPairHeader s low high)
    (shiftPairMemory s low high) (by decide)]
  simp only [shiftPairHeap, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]

theorem shiftPairWriteHigh (s : State) (low high : Option U64) (word : U64) :
    (mutableSet s.arrays.length word (int 2)).run (shiftPairHeap s low high) =
      (.ok (), shiftPairHeap s low (some word)) := by
  rw [shiftPairStoreSecond _ _ _ _ low high [] word (shiftPairHeader s low high)
    (shiftPairMemory s low high) (by decide)]
  simp only [shiftPairHeap, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]

/-- Allocation leaves the earlier source's low chunk untouched. -/
theorem shiftPairSourceLow (xs : List Bool) (low high : Option U64)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128) :
    (mutableGet 0 (int 1)).run (shiftPairHeap (initWords (encodeBits xs)) low high) =
      (.ok (packedPrefix xs 0 64), shiftPairHeap (initWords (encodeBits xs)) low high) := by
  rw [copyPairEncoding xs hp hn]
  exact shiftSingle_read_first _ 0 0 (int 2) (packedPrefix xs 0 64)
    (some (packedPrefix xs 1 64) :: List.replicate 32 none) rfl rfl (by decide)

/-- Allocation leaves the earlier source's high chunk untouched. -/
theorem shiftPairSourceHigh (xs : List Bool) (low high : Option U64)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128) :
    (mutableGet 0 (int 2)).run (shiftPairHeap (initWords (encodeBits xs)) low high) =
      (.ok (packedPrefix xs 1 64), shiftPairHeap (initWords (encodeBits xs)) low high) := by
  rw [copyPairEncoding xs hp hn]
  exact shiftPairReadSecond _ 0 0 (int 2) (some (packedPrefix xs 0 64)) (packedPrefix xs 1 64)
    (List.replicate 32 none) rfl rfl (by decide)

theorem shiftPairDestLength (s : State) (low high : Option U64) :
    (mutableLength s.arrays.length).run (shiftPairHeap s low high) =
      (.ok (int 2), shiftPairHeap s low high) :=
  shiftSingleLengthFrom _ _ _ _ (shiftPairHeader s low high)

theorem shiftPairSourceLength (xs : List Bool) (low high : Option U64)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128) :
    (mutableLength 0).run (shiftPairHeap (initWords (encodeBits xs)) low high) =
      (.ok (int 2), shiftPairHeap (initWords (encodeBits xs)) low high) := by
  rw [copyPairEncoding xs hp hn]
  exact shiftSingleLengthFrom _ 0 0 (int 2) rfl

/-- The appended two-word header exposes exactly the two initialized output chunks. -/
theorem shiftPairContents (s : State) (low high : U64) :
    (shiftPairExtend s low high).contents s.arrays.length = [some low, some high] := by
  simp only [shiftPairExtend, MutableMemory.contents, shiftPairHeader, shiftPairMemory]
  rfl

/-- Checked multiplication by one returns every representable native integer unchanged. -/
theorem shiftPairCheckedOne (n : I64) :
    JuliaLean.base.checked.checkedMulBits (int 1) n = .ok n := by
  have h := JuliaLean.Proofs.base.checked.mulExact .i64 (int 1) n
  have hproduct : (int 1).val * n.val = n.val := by change 1 * n.val = n.val; omega
  have hin : IntTy.i64.min ≤ (int 1).val * n.val ∧ (int 1).val * n.val ≤ IntTy.i64.max := by
    rw [hproduct]
    exact n.property
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  rw [if_pos hin] at h
  obtain ⟨value, hrun, hvalue⟩ := h
  have he : value = n := Subtype.ext (hvalue.trans hproduct)
  exact hrun.trans (congrArg Except.ok he)

/-- Checked singleton dimensions preserve every native length. -/
theorem shiftPairCheckedDims (n : Nat) (s : State) :
    (checkedDimensionsModel [int n]).run s = (.ok (int n), s) := by
  simp only [checkedDimensionsModel, List.forIn_cons, List.forIn_nil, checkedMultiplyMutation,
    shiftPairCheckedOne (int n), shape_run_bind, shape_run_pure]

/-- A two-word constructor separates checked dimensions, allocation, and its final-word initialization. -/
theorem shiftPairConstruct {N : Nat}
    (checked : List I64 → BitMutationM I64) (allocate : Nat → BitMutationM Nat)
    (n : I64) (s allocated initialized : State) (handle : Nat)
    (hneg : ¬ n.val < 0) (hchecked : (checked [n]).run s = (.ok n, s))
    (hcount : numBitChunks n = int 2)
    (hallocate : (allocate 2).run s = (.ok handle, allocated))
    (hwrite : (mutableSet handle (u64 0) (int 2)).run allocated = (.ok (), initialized)) :
    (BitArrayUndef (N := N) checked allocate [n]).run s =
      (.ok ⟨handle, n, [n]⟩, initialized) := by
  simp only [BitArrayUndef, List.forIn_cons, List.forIn_nil, hneg, ite_false,
    shape_run_bind, shape_run_pure, hchecked, hcount,
    show (int 2).val.toNat = 2 from rfl, hallocate,
    show (int 2).val > 0 from by decide, ite_true, hwrite]

/-- Two-chunk allocation initializes its final chunk and reserves its still-unspecified first chunk. -/
theorem shiftPairAllocate (n : Nat) (hp : 64 < n) (hn : n ≤ 128) (s : State) :
    (Layer5.Layer2.allocateBitArrayModel (N := 1) [int n]).run s =
      (.ok (⟨s.arrays.length, int n, [int n]⟩ : BitVector), shiftPairHeap s none (some (u64 0))) := by
  have ha : (allocateChunkVectorModel 2).run s =
      (.ok s.arrays.length, shiftPairHeap s none none) := by rfl
  exact shiftPairConstruct checkedDimensionsModel allocateChunkVectorModel (int n) s _ _ s.arrays.length
    (by rw [packedInt_val n (by omega)]; omega) (shiftPairCheckedDims n s)
    (rangePairChunkCount n hp hn) ha (shiftPairWriteHigh s none none (u64 0))

/-- Filling two appended chunks with false initializes both words and preserves the earlier heap. -/
theorem shiftPairFillZero (s : State) (low high : Option U64) :
    (Layer5.Layer2.fillChunkVectorModel s.arrays.length (u64 0)).run (shiftPairHeap s low high) =
      (.ok (), shiftPairExtend s (u64 0) (u64 0)) := by
  apply fillChunkVectorFrom s.arrays.length (u64 0) (int 2) _ _ (shiftPairDestLength s low high)
  rw [show intRange (int 1) (int 2) = [int 1, int 2] from rfl]
  simp only [List.forIn_cons, List.forIn_nil, shape_run_bind, shiftPairWriteLow, shiftPairWriteHigh, shape_run_pure]
  rfl

/-- The public false constructor returns an independent fully initialized two-word vector. -/
theorem shiftPairZeroVector (n : Nat) (hp : 64 < n) (hn : n ≤ 128) (s : State) :
    (Layer5.Layer2.zeroBitVectorModel (int n)).run s =
      (.ok (⟨s.arrays.length, int n, [int n]⟩ : BitVector), shiftPairExtend s (u64 0) (u64 0)) := by
  have ha := shiftPairAllocate n hp hn s
  have hc := dequeConvertOk false false (shiftPairHeap s none (some (u64 0))) rfl
  have hf := fillFalseFrom Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel
    (⟨s.arrays.length, int n, [int n]⟩ : BitArray 1) false
    (shiftPairHeap s none (some (u64 0))) (shiftPairExtend s (u64 0) (u64 0)) hc
    (fillPositiveLength n (by omega) (by omega)) (shiftPairFillZero s none (some (u64 0)))
  exact shiftSingleFalseConstruct Layer5.Layer2.allocateBitArrayModel
    (fun B value => fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B value)
    (int n) _ _ s _ _ ha hf
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Pasting zero positions leaves the destination word unchanged. -/
theorem copyPairPasteEmpty (destination aligned : U64) (offset : Nat) (ho : offset ≤ 64) :
    copyPairPaste destination aligned offset 0 = destination := by
  apply packedBit_ext
  intro bit hb
  rw [copyPairPasteBit _ _ offset 0 bit (by omega) hb, if_neg (by omega)]

/-- The low boundary write implements exactly the low word of a partial logical left shift. -/
theorem shiftPairLeftLow (xs : List Bool) (count : Nat)
    (hc : count < xs.length) :
    copyPairPaste (u64 0) (copyPairSlice xs count) 0 (min (xs.length - count) 64) =
      packedPrefix (shiftLeftBits xs count) 0 64 := by
  apply packedBit_ext
  intro bit hb
  rw [copyPairPasteBit _ _ 0 _ bit (by omega) hb, packedWord_bit (shiftLeftBits xs count) 0 bit hb]
  simp only [Nat.zero_le, Nat.zero_add, Nat.zero_mul, Nat.sub_zero, true_and]
  rw [shiftSingleLeftGet xs count bit hc]
  by_cases hi : bit < xs.length - count
  · rw [if_pos hi, if_pos (by omega), copyPairSliceBit xs count bit hb]
  · rw [if_neg hi, if_neg (by omega), packedBit_zero]

/-- The high boundary write implements exactly the high word of a partial logical left shift. -/
theorem shiftPairLeftHigh (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hn : xs.length ≤ 128) :
    copyPairPaste (u64 0) (copyPairSlice xs (count + 64)) 0 (xs.length - count - 64) =
      packedPrefix (shiftLeftBits xs count) 1 64 := by
  apply packedBit_ext
  intro bit hb
  rw [copyPairPasteBit _ _ 0 _ bit (by omega) hb, packedWord_bit (shiftLeftBits xs count) 1 bit hb]
  simp only [Nat.zero_le, Nat.zero_add, Nat.one_mul, Nat.sub_zero, true_and]
  rw [shiftSingleLeftGet xs count (64 + bit) hc]
  by_cases hi : 64 + bit < xs.length - count
  · rw [if_pos hi, if_pos (by omega), copyPairSliceBit xs (count + 64) bit hb]
    congr 1
    omega
  · rw [if_neg hi, if_neg (by omega), packedBit_zero]

/-- Every packed word of an all-false logical list is zero. -/
theorem shiftPairFalseWord (n chunk : Nat) : packedPrefix (List.replicate n false) chunk 64 = u64 0 := by
  apply packedBit_ext
  intro bit hb
  rw [packedWord_bit _ chunk bit hb, shiftSingleFalseGet, packedBit_zero]

/-- The first source word gathered for a prefix copy, respecting the possible early endpoint. -/
def shiftPairRightFirst (xs : List Bool) (kept : Nat) : U64 :=
  if kept ≤ 64 then packedPrefix (xs.take kept) 0 64 else packedPrefix xs 0 64

/-- The second gathered prefix word is present exactly when the copied prefix crosses the chunk boundary. -/
def shiftPairRightNext (xs : List Bool) (kept : Nat) : U64 :=
  if kept ≤ 64 then u64 0 else packedPrefix xs 1 64

/-- Every requested bit of the first gathered prefix word is the corresponding original logical bit. -/
theorem shiftPairRightFirstBit (xs : List Bool) (kept bit : Nat) (hk : bit < kept) (hb : bit < 64) :
    packedBit (shiftPairRightFirst xs kept) bit = xs.getD bit false := by
  unfold shiftPairRightFirst
  split
  · rw [packedWord_bit _ 0 bit hb]
    simp only [Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  · rw [packedWord_bit xs 0 bit hb]
    simp only [Nat.zero_mul, Nat.zero_add]

/-- The two gathered prefix words produce the exact high-destination carry bits. -/
theorem shiftPairRightCarryBit (xs : List Bool) (kept offset bit : Nat)
    (ho : offset ≤ 64) (hb : bit < 64) (hi : 64 + bit - offset < kept) :
    packedBit (copyPairCarry (shiftPairRightFirst xs kept) (shiftPairRightNext xs kept) offset) bit =
      xs.getD (64 + bit - offset) false := by
  rw [copyPairCarry, packedBit_or, copyPairRightBit _ (64 - offset) bit (by omega) hb,
    reversePackedLeft _ offset bit ho hb]
  by_cases hl : bit < offset
  · rw [if_pos (by omega), if_neg (by omega), shiftPairRightFirstBit xs kept (bit + (64 - offset)) (by omega) (by omega), Bool.or_false]
    congr 1
    omega
  · rw [if_neg (by omega), if_pos (by omega)]
    have hk : ¬ kept ≤ 64 := by omega
    rw [shiftPairRightNext, if_neg hk, packedWord_bit xs 1 (bit - offset) (by omega), Bool.false_or]
    simp only [Nat.one_mul]
    congr 1
    omega

/-- A low-word prefix paste is the exact low word of a right shift by less than one word. -/
theorem shiftPairRightLow (xs : List Bool) (count : Nat)
    (hc : count < 64) (hp : 64 < xs.length) (hn : xs.length ≤ 128) :
    copyPairPaste (u64 0) (shiftPairRightFirst xs (xs.length - count)) count (64 - count) =
      packedPrefix (shiftRightBits xs count) 0 64 := by
  apply packedBit_ext
  intro bit hb
  rw [copyPairPasteBit _ _ count _ bit (by omega) hb, packedWord_bit (shiftRightBits xs count) 0 bit hb]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [shiftSingleRightGet xs count bit (by omega)]
  by_cases hi : count ≤ bit
  · rw [if_pos (by omega), if_pos (by omega), shiftPairRightFirstBit xs (xs.length - count) (bit - count) (by omega) (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), packedBit_zero]

/-- The high carry paste is the exact high word of a right shift by less than one word. -/
theorem shiftPairRightHigh (xs : List Bool) (count : Nat)
    (hc : count < 64) (hp : 64 < xs.length) (hn : xs.length ≤ 128) :
    copyPairPaste (u64 0)
      (copyPairCarry (shiftPairRightFirst xs (xs.length - count)) (shiftPairRightNext xs (xs.length - count)) count)
      0 (xs.length - 64) = packedPrefix (shiftRightBits xs count) 1 64 := by
  apply packedBit_ext
  intro bit hb
  rw [copyPairPasteBit _ _ 0 _ bit (by omega) hb, packedWord_bit (shiftRightBits xs count) 1 bit hb]
  simp only [Nat.one_mul, Nat.zero_le, Nat.zero_add, Nat.sub_zero, true_and]
  rw [shiftSingleRightGet xs count (64 + bit) (by omega)]
  by_cases hi : 64 + bit < xs.length
  · rw [if_pos (by omega), if_pos (by omega), shiftPairRightCarryBit xs (xs.length - count) count bit (by omega) hb (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), packedBit_zero]

/-- Shifting right by at least one word clears every low destination bit. -/
theorem shiftPairRightLargeLow (xs : List Bool) (count : Nat) (hc : 64 ≤ count) (hl : count < xs.length) :
    packedPrefix (shiftRightBits xs count) 0 64 = u64 0 := by
  apply packedBit_ext
  intro bit hb
  rw [packedWord_bit _ 0 bit hb, packedBit_zero]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [shiftSingleRightGet xs count bit hl, if_neg (by omega)]

/-- The one remaining high-destination paste implements a right shift of at least one word. -/
theorem shiftPairRightLargeHigh (xs : List Bool) (count : Nat)
    (hc : 64 ≤ count) (hl : count < xs.length) (hn : xs.length ≤ 128) :
    copyPairPaste (u64 0) (shiftPairRightFirst xs (xs.length - count)) (count - 64) (xs.length - count) =
      packedPrefix (shiftRightBits xs count) 1 64 := by
  apply packedBit_ext
  intro bit hb
  rw [copyPairPasteBit _ _ (count - 64) _ bit (by omega) hb, packedWord_bit (shiftRightBits xs count) 1 bit hb]
  simp only [Nat.one_mul]
  rw [shiftSingleRightGet xs count (64 + bit) hl]
  by_cases hi : count ≤ 64 + bit ∧ 64 + bit < xs.length
  · rw [if_pos hi, if_pos (by omega), shiftPairRightFirstBit xs (xs.length - count) (bit - (count - 64)) (by omega) (by omega)]
    congr 1
    omega
  · rw [if_neg hi, if_neg (by omega), packedBit_zero]
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Equal-size two-word copying writes both source chunks to the independent destination. -/
theorem shiftPairCopytoFrom (B A : BitArray 1) (low high : U64) (s mid out : State)
    (hlen : B.len = A.len)
    (hld : (mutableLength A.chunks).run s = (.ok (int 2), s))
    (hls : (mutableLength B.chunks).run s = (.ok (int 2), s))
    (hr0 : (mutableGet B.chunks (int 1)).run s = (.ok low, s))
    (hw0 : (mutableSet A.chunks low (int 1)).run s = (.ok (), mid))
    (hr1 : (mutableGet B.chunks (int 2)).run mid = (.ok high, mid))
    (hw1 : (mutableSet A.chunks high (int 2)).run mid = (.ok (), out)) :
    (bitArrayCopyto A B).run s = (.ok A, out) := by
  have hn : ¬ B.len > A.len := by rw [hlen]; exact Int.lt_irrefl _
  have he : (B.len == A.len) = true := by rw [hlen]; exact beq_self_eq_true _
  simp only [bitArrayCopyto, hn, ite_false, shape_run_bind, hld, hls,
    show ¬ int 2 < int 2 from by decide,
    show (int 2 == int 0) = false from rfl, Bool.false_eq_true,
    show intRange (int 1) (int 2 - int 1) = [int 1] from rfl,
    List.forIn_cons, List.forIn_nil, shape_run_pure, he, ite_true, hr0, hw0, hr1, hw1]

/-- A zero shift copies both packed source words into independent storage. -/
theorem shiftPairCopyCanonical (xs : List Bool) (hp : 64 < xs.length) (hn : xs.length ≤ 128) :
    (Layer5.Layer2.copyBitVectorPublic (vectorBits xs)).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftPairExtend (initWords (encodeBits xs)) (packedPrefix xs 0 64) (packedPrefix xs 1 64)) := by
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  have ha : (Layer5.Layer2.allocateBitArrayModel (vectorBits xs).dims).run s =
      (.ok A, shiftPairHeap s none (some (u64 0))) := shiftPairAllocate xs.length hp hn s
  apply shiftSinglePublicCopyFrom (vectorBits xs) A s (shiftPairHeap s none (some (u64 0))) _ ha
  exact shiftPairCopytoFrom (vectorBits xs) A (packedPrefix xs 0 64) (packedPrefix xs 1 64)
    (shiftPairHeap s none (some (u64 0))) (shiftPairHeap s (some (packedPrefix xs 0 64)) (some (u64 0))) _ rfl
    (shiftPairDestLength s none (some (u64 0))) (shiftPairSourceLength xs none (some (u64 0)) hp hn)
    (shiftPairSourceLow xs none (some (u64 0)) hp hn) (shiftPairWriteLow s none (some (u64 0)) _)
    (shiftPairSourceHigh xs (some (packedPrefix xs 0 64)) (some (u64 0)) hp hn)
    (shiftPairWriteHigh s (some (packedPrefix xs 0 64)) (some (u64 0)) _)

/-- The installed suffix copier realizes every partial left shift through two original chunks. -/
theorem shiftPairLeftCopy (xs : List Bool) (count : Nat)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128) (hc : count < xs.length) :
    (copyChunks 1 (int 1) 0 (int ((count + 1 : Nat) : Int)) (int ((xs.length - count : Nat) : Int))).run
      (shiftPairExtend (initWords (encodeBits xs)) (u64 0) (u64 0)) =
      (.ok (), shiftPairExtend (initWords (encodeBits xs))
        (packedPrefix (shiftLeftBits xs count) 0 64) (packedPrefix (shiftLeftBits xs count) 1 64)) := by
  let s := initWords (encodeBits xs)
  let allocated := shiftPairExtend s (u64 0) (u64 0)
  let kept := xs.length - count
  have hkept : 0 < kept := by dsimp only [kept]; omega
  have hendS : int ((count + 1 : Nat) : Int) + int kept - int 1 = int xs.length := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    dsimp only [kept]
    omega
  have hendD : int 1 + int kept - int 1 = int kept := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    omega
  have hs0 := copyPairAddress count (by omega)
  have hs1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
      (int 2, int ((xs.length - 65 : Nat) : Int)) := by
    rw [hendS]
    exact copyPairFinalAddress xs.length hp hn
  have hg := copyPairFirstPackedRun xs count 0 allocated hp hn hc
    (shiftPairSourceLow xs (some (u64 0)) (some (u64 0)) hp hn)
    (shiftPairSourceHigh xs (some (u64 0)) (some (u64 0)) hp hn)
  have hlow := shiftPairLeftLow xs count hc
  have hhigh := shiftPairLeftHigh xs count hc hn
  by_cases hk : kept ≤ 64
  · have hmin : min (xs.length - count) 64 = kept := Nat.min_eq_left hk
    rw [hmin] at hlow
    have hzero : xs.length - count - 64 = 0 := by omega
    rw [hzero, copyPairPasteEmpty _ _ 0 (by decide)] at hhigh
    rw [← hlow, ← hhigh]
    have hd1 : getChunksId (int 1 + int kept - int 1) = (int 1, int ((0 + kept - 1 : Nat) : Int)) := by
      rw [hendD]
      have h := rangeSingleAddress (kept - 1) (by omega)
      simpa only [Nat.zero_add, show kept - 1 + 1 = kept by omega] using h
    exact copyPairOneRun 1 0 _ _ kept 0 (int 1) (copyPairStartChunk count)
      (int ((count % 64 : Nat) : Int)) (int 2) (int ((xs.length - 65 : Nat) : Int)) allocated _ (u64 0) _
      hkept (by omega) (by intro h; exact (by decide : (1 : Nat) ≠ 0) h.1) rfl hd1 hs0 hs1 hg
      (shiftPairDestLow s (u64 0) (some (u64 0))) (shiftPairWriteLow s (some (u64 0)) (some (u64 0)) _)
  · have hk' : 64 < kept := by omega
    have hmin : min (xs.length - count) 64 = 64 := Nat.min_eq_right (by omega)
    rw [hmin] at hlow
    rw [← hlow, ← hhigh]
    let low := copyPairPaste (u64 0) (copyPairSlice xs count) 0 64
    let mid := shiftPairExtend s low (u64 0)
    have hd1 : getChunksId (int 1 + int kept - int 1) = (int 2, int ((kept - 64 - 1 : Nat) : Int)) := by
      rw [hendD]
      simpa only [Nat.sub_sub] using copyPairFinalAddress kept hk' (by dsimp only [kept]; omega)
    have hnext := copyPairNextPackedRun xs count 0 mid hp hn hc
      (shiftPairSourceHigh xs (some low) (some (u64 0)) hp hn)
    apply copyPairTwoRun 1 0 _ _ (int kept) 0 (kept - 64) (copyPairStartChunk count)
      (int ((count % 64 : Nat) : Int)) (int 2) (int ((xs.length - 65 : Nat) : Int))
      allocated mid _ (u64 0) (u64 0) (copyPairSlice xs count) (copyPairSlice xs (count + 64))
      (by decide) (by omega) (by dsimp only [kept]; omega)
      (fillPositiveLength kept hkept (by dsimp only [kept]; omega))
      (by intro h; exact (by decide : (1 : Nat) ≠ 0) h.1) rfl hd1 hs0 hs1 hg
      (shiftPairDestLow s (u64 0) (some (u64 0))) (shiftPairWriteLow s (some (u64 0)) (some (u64 0)) low)
      hnext (shiftPairDestHigh s (some low) (u64 0))
    rw [copyPairCarryZero]
    exact shiftPairWriteHigh s (some low) (some (u64 0))
        (copyPairPaste (u64 0) (copyPairSlice xs (count + 64)) 0 (kept - 64))

/-- The final source chunk of a nonempty prefix of at most two words. -/
def shiftPairPrefixChunk (kept : Nat) : I64 := if kept ≤ 64 then int 1 else int 2

/-- Its final bit offset within that source chunk. -/
def shiftPairPrefixBit (kept : Nat) : Nat := if kept ≤ 64 then kept - 1 else kept - 65

/-- A prefix endpoint has the expected one- or two-word address. -/
theorem shiftPairPrefixAddress (kept : Nat) (hp : 0 < kept) (hn : kept ≤ 128) :
    getChunksId (int kept) = (shiftPairPrefixChunk kept, int (shiftPairPrefixBit kept)) := by
  by_cases hk : kept ≤ 64
  · simp only [shiftPairPrefixChunk, shiftPairPrefixBit, hk, ite_true]
    have h := rangeSingleAddress (kept - 1) (by omega)
    simpa only [show kept - 1 + 1 = kept by omega] using h
  · simp only [shiftPairPrefixChunk, shiftPairPrefixBit, hk, ite_false]
    exact copyPairFinalAddress kept (by omega) hn

/-- The initial source mask gives precisely the first gathered prefix word. -/
theorem shiftPairPrefixFirstWord (xs : List Bool) (kept : Nat) (hp : 0 < kept) :
    lshr_int (and_int (packedPrefix xs 0 64)
      (copyPairSourceMask (int 1) (shiftPairPrefixChunk kept)
        (int (0 : Nat)) (int (shiftPairPrefixBit kept)))) (int (0 : Nat)) =
      shiftPairRightFirst xs kept := by
  by_cases hk : kept ≤ 64
  · have hinc : int ((kept - 1 : Nat) : Int) + int 1 = int kept := by
      rw [packedInt_add]
      apply congrArg int
      omega
    simp only [shiftPairPrefixChunk, shiftPairPrefixBit, shiftPairRightFirst, hk, ite_true,
      copyPairSourceMask, show (int 1 - int 1 == int 0) = true from rfl, hinc]
    apply packedBit_ext
    intro bit hb
    rw [copyPairRightBit _ 0 bit (by decide) hb, if_pos (by omega),
      dequePackedAnd, dequePackedAnd, scalar_packedBit_not _ _ (by omega),
      rangeSingleHighMaskBit 0 (bit + 0) (by decide) (by omega),
      rangeSingleHighMaskBit kept (bit + 0) hk (by omega),
      packedWord_bit xs 0 (bit + 0) (by omega), packedWord_bit (xs.take kept) 0 bit hb]
    simp only [Nat.zero_le, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
      List.getD_eq_getElem?_getD, List.getElem?_take]
    by_cases hi : bit < kept
    · simp only [hi, decide_true, Option.guard_true, show ¬ kept ≤ bit by omega,
        decide_false, Bool.not_false, Bool.and_true, ite_true]
    · simp only [hi, decide_false, Option.guard_false, Option.getD_none, show kept ≤ bit by omega,
        decide_true, Bool.not_true, Bool.and_false, ite_false, Option.getD_none]
  · simp only [shiftPairPrefixChunk, shiftPairPrefixBit, shiftPairRightFirst, hk, ite_false,
      copyPairSourceMask, show (int 2 - int 1 == int 0) = false from rfl,
      Bool.false_eq_true, ite_false, shiftPairNoShiftMask]

/-- Gathering the first copied prefix word reads only the original low source word. -/
theorem shiftPairPrefixFirstRun (xs : List Bool) (kept chunks : Nat) (s : State)
    (hp : 0 < kept)
    (hr : (mutableGet chunks (int 1)).run s = (.ok (packedPrefix xs 0 64), s)) :
    (glueSrcBitChunks chunks (int 1) (shiftPairPrefixChunk kept)
      (copyPairSourceMask (int 1) (shiftPairPrefixChunk kept)
        (int (0 : Nat)) (int (shiftPairPrefixBit kept))) (int (0 : Nat))).run s =
      (.ok (shiftPairRightFirst xs kept), s) := by
  simp only [glueSrcBitChunks, shape_run_bind, hr,
    show ¬ int (0 : Nat) > int 0 from by decide, and_false, ite_false, shape_run_pure,
    shiftPairPrefixFirstWord xs kept hp]

/-- The optional next prefix word reads the original high chunk exactly when the prefix includes it. -/
theorem shiftPairPrefixNextRun (xs : List Bool) (kept chunks : Nat) (s : State)
    (hr : (mutableGet chunks (int 2)).run s = (.ok (packedPrefix xs 1 64), s)) :
    ((if shiftPairPrefixChunk kept ≥ int 1 + int 1 then
      glueSrcBitChunks chunks (int 1 + int 1) (shiftPairPrefixChunk kept)
        (copyPairSourceMask (int 1) (shiftPairPrefixChunk kept)
          (int (0 : Nat)) (int (shiftPairPrefixBit kept))) (int (0 : Nat))
      else pure (u64 0)) : BitMutationM U64).run s =
      (.ok (shiftPairRightNext xs kept), s) := by
  by_cases hk : kept ≤ 64
  · simp only [shiftPairPrefixChunk, shiftPairRightNext, hk, ite_true,
      show ¬ int 1 ≥ int 1 + int 1 from by decide, ite_false, shape_run_pure]
  · simp only [shiftPairPrefixChunk, shiftPairRightNext, hk, ite_false,
      show int 1 + int 1 = int 2 from rfl, show int 2 ≥ int 2 from by decide, ite_true,
      copyPairSourceMask, show (int 2 - int 1 == int 0) = false from rfl,
      Bool.false_eq_true, ite_false]
    have h := copyPairLastRun chunks (int (0 : Nat)) (shl_int u64Max (int (0 : Nat)))
      (packedPrefix xs 1 64) s hr
    rw [shiftPairNoShiftMask] at h
    exact h

/-- The installed prefix copier realizes every partial right shift through two original chunks. -/
theorem shiftPairRightCopy (xs : List Bool) (count : Nat)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128) (hc : count < xs.length) :
    (copyChunks 1 (int ((count + 1 : Nat) : Int)) 0 (int 1) (int ((xs.length - count : Nat) : Int))).run
      (shiftPairExtend (initWords (encodeBits xs)) (u64 0) (u64 0)) =
      (.ok (), shiftPairExtend (initWords (encodeBits xs))
        (packedPrefix (shiftRightBits xs count) 0 64) (packedPrefix (shiftRightBits xs count) 1 64)) := by
  let s := initWords (encodeBits xs)
  let allocated := shiftPairExtend s (u64 0) (u64 0)
  let kept := xs.length - count
  have hkept : 0 < kept := by dsimp only [kept]; omega
  have hendS : int 1 + int kept - int 1 = int kept := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    omega
  have hendD : int ((count + 1 : Nat) : Int) + int kept - int 1 = int xs.length := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    dsimp only [kept]
    omega
  have hs1 : getChunksId (int 1 + int kept - int 1) =
      (shiftPairPrefixChunk kept, int (shiftPairPrefixBit kept)) := by
    rw [hendS]
    exact shiftPairPrefixAddress kept hkept (by dsimp only [kept]; omega)
  have hg := shiftPairPrefixFirstRun xs kept 0 allocated hkept
    (shiftPairSourceLow xs (some (u64 0)) (some (u64 0)) hp hn)
  by_cases hsmall : count < 64
  · have hd0 : getChunksId (int ((count + 1 : Nat) : Int)) = (int 1, int count) := rangeSingleAddress count hsmall
    have hd1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
        (int 2, int ((xs.length - 64 - 1 : Nat) : Int)) := by
      rw [hendD]
      simpa only [Nat.sub_sub] using copyPairFinalAddress xs.length hp hn
    rw [← shiftPairRightLow xs count hsmall hp hn, ← shiftPairRightHigh xs count hsmall hp hn]
    let low := copyPairPaste (u64 0) (shiftPairRightFirst xs kept) count (64 - count)
    let mid := shiftPairExtend s low (u64 0)
    have hnext := shiftPairPrefixNextRun xs kept 0 mid
      (shiftPairSourceHigh xs (some low) (some (u64 0)) hp hn)
    exact copyPairTwoRun 1 0 _ _ (int kept) count (xs.length - 64) (int 1) (int (0 : Nat))
      (shiftPairPrefixChunk kept) (int (shiftPairPrefixBit kept)) allocated mid _ (u64 0) (u64 0)
      (shiftPairRightFirst xs kept) (shiftPairRightNext xs kept) (by omega) (by omega) (by omega)
      (fillPositiveLength kept hkept (by dsimp only [kept]; omega))
      (by intro h; exact (by decide : (1 : Nat) ≠ 0) h.1) hd0 hd1 rfl hs1 hg
      (shiftPairDestLow s (u64 0) (some (u64 0))) (shiftPairWriteLow s (some (u64 0)) (some (u64 0)) low)
      hnext (shiftPairDestHigh s (some low) (u64 0)) (shiftPairWriteHigh s (some low) (some (u64 0)) _)
  · have hlarge : 64 ≤ count := by omega
    have hd0 : getChunksId (int ((count + 1 : Nat) : Int)) = (int 2, int ((count - 64 : Nat) : Int)) := by
      simpa only [copyPairStartChunk, hsmall, ite_false, show count % 64 = count - 64 by omega] using
        copyPairAddress count (by omega)
    have hd1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
        (int 2, int ((count - 64 + kept - 1 : Nat) : Int)) := by
      rw [hendD, copyPairFinalAddress xs.length hp hn]
      rw [show xs.length - 65 = count - 64 + kept - 1 by dsimp only [kept]; omega]
    rw [shiftPairRightLargeLow xs count hlarge hc, ← shiftPairRightLargeHigh xs count hlarge hc hn]
    exact copyPairOneRun 1 0 _ _ kept (count - 64) (int 2) (int 1) (int (0 : Nat))
      (shiftPairPrefixChunk kept) (int (shiftPairPrefixBit kept)) allocated _ (u64 0) _
      hkept (by dsimp only [kept]; omega) (by intro h; exact (by decide : (1 : Nat) ≠ 0) h.1)
      hd0 hd1 rfl hs1 hg (shiftPairDestHigh s (some (u64 0)) (u64 0))
      (shiftPairWriteHigh s (some (u64 0)) (some (u64 0)) _)

/-- Unsigned reinterpretation preserves every supported two-word logical length. -/
theorem shiftPairUnsignedLength (n : Nat) (hn : n ≤ 128) :
    (JuliaLean.base.int.unsigned (int n)).val = n := by
  rw [JuliaLean.Proofs.base.int.unsigned_val, packedInt_val n (by omega)]
  apply wrapInt_of_inRange
  change 0 ≤ (n : Int) ∧ (n : Int) ≤ 18446744073709551615
  omega

/-- A partial unsigned left shift installs both exact encoded output chunks. -/
theorem shiftPairLeftPartial (xs : List Bool) (i : U64)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128)
    (hi : 0 < i.val.toNat) (hl : i.val.toNat < xs.length) :
    (Layer5.Layer2.shiftLeftUnsignedModel (vectorBits xs) i).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftPairExtend (initWords (encodeBits xs))
          (packedPrefix (shiftLeftBits xs i.val.toNat) 0 64)
          (packedPrefix (shiftLeftBits xs i.val.toNat) 1 64)) := by
  let s := initWords (encodeBits xs)
  let n := i.val.toNat
  have hncast : (n : Int) = i.val := shiftSingleUnsignedNat i
  have hcast : int i.val = int n := congrArg int hncast.symm
  have hsum : int n + int 1 = int ((n + 1 : Nat) : Int) := by rw [packedInt_add]; rfl
  have hdiff : int xs.length - int n = int ((xs.length - n : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    omega
  have hcmp : JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
    change i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
    rw [shiftPairUnsignedLength xs.length hn, ← hncast]
    omega
  apply shiftSingleLeftFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
    Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
    (vectorBits xs) (⟨1, int xs.length, [int xs.length]⟩ : BitVector) i s _ _
    (shiftSingleUnsignedNonzero i hi) hcmp (shiftPairZeroVector xs.length hp hn s)
  change (copyChunks 1 (int 1) 0 (int i.val + int 1) (int xs.length - int i.val)).run _ = _
  rw [hcast, hsum, hdiff]
  exact shiftPairLeftCopy xs n hp hn hl

/-- A partial unsigned right shift installs both exact encoded output chunks. -/
theorem shiftPairRightPartial (xs : List Bool) (i : U64)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128)
    (hi : 0 < i.val.toNat) (hl : i.val.toNat < xs.length) :
    (Layer5.Layer2.shiftRightUnsignedModel (vectorBits xs) i).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftPairExtend (initWords (encodeBits xs))
          (packedPrefix (shiftRightBits xs i.val.toNat) 0 64)
          (packedPrefix (shiftRightBits xs i.val.toNat) 1 64)) := by
  let s := initWords (encodeBits xs)
  let n := i.val.toNat
  have hncast : (n : Int) = i.val := shiftSingleUnsignedNat i
  have hcast : int i.val = int n := congrArg int hncast.symm
  have hsum : int n + int 1 = int ((n + 1 : Nat) : Int) := by rw [packedInt_add]; rfl
  have hdiff : int xs.length - int n = int ((xs.length - n : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    omega
  have hcmp : JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
    change i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
    rw [shiftPairUnsignedLength xs.length hn, ← hncast]
    omega
  apply shiftSingleRightFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
    Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
    (vectorBits xs) (⟨1, int xs.length, [int xs.length]⟩ : BitVector) i s _ _
    (shiftSingleUnsignedNonzero i hi) hcmp (shiftPairZeroVector xs.length hp hn s)
  change (copyChunks 1 (int i.val + int 1) 0 (int 1) (int xs.length - int i.val)).run _ = _
  rw [hcast, hsum, hdiff]
  exact shiftPairRightCopy xs n hp hn hl

/-- Every unsigned left-shift count is correct for a two-chunk input, including zero and oversized counts. -/
theorem shiftPairLeftCanonical (xs : List Bool) (i : U64)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128) :
    (Layer5.Layer2.shiftLeftUnsignedModel (vectorBits xs) i).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftPairExtend (initWords (encodeBits xs))
          (packedPrefix (shiftLeftBits xs i.val.toNat) 0 64)
          (packedPrefix (shiftLeftBits xs i.val.toNat) 1 64)) := by
  by_cases hz : i.val.toNat = 0
  · have he := shiftSingleUnsignedZero i hz
    subst i
    rw [show (u64 0).val.toNat = 0 from rfl, shiftSingleLeftZero]
    simp only [Layer5.Layer2.shiftLeftUnsignedModel, bitVectorShiftLeftUnsigned,
      beq_self_eq_true, ite_true]
    exact shiftPairCopyCanonical xs hp hn
  · have hi : 0 < i.val.toNat := by omega
    by_cases hsmall : i.val.toNat < xs.length
    · exact shiftPairLeftPartial xs i hp hn hi hsmall
    · have hcmp : ¬ JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
        change ¬ i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
        rw [shiftPairUnsignedLength xs.length hn, ← shiftSingleUnsignedNat i]
        omega
      rw [shiftLeftBits, if_pos (by omega), shiftPairFalseWord, shiftPairFalseWord]
      exact shiftSingleLeftLargeFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
        Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
        (vectorBits xs) _ i _ _ (shiftSingleUnsignedNonzero i hi) hcmp
        (shiftPairZeroVector xs.length hp hn _)

/-- Every unsigned right-shift count is correct for a two-chunk input, including zero and oversized counts. -/
theorem shiftPairRightCanonical (xs : List Bool) (i : U64)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128) :
    (Layer5.Layer2.shiftRightUnsignedModel (vectorBits xs) i).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftPairExtend (initWords (encodeBits xs))
          (packedPrefix (shiftRightBits xs i.val.toNat) 0 64)
          (packedPrefix (shiftRightBits xs i.val.toNat) 1 64)) := by
  by_cases hz : i.val.toNat = 0
  · have he := shiftSingleUnsignedZero i hz
    subst i
    rw [show (u64 0).val.toNat = 0 from rfl, shiftSingleRightZero]
    simp only [Layer5.Layer2.shiftRightUnsignedModel, bitVectorShiftRightUnsigned,
      beq_self_eq_true, ite_true]
    exact shiftPairCopyCanonical xs hp hn
  · have hi : 0 < i.val.toNat := by omega
    by_cases hsmall : i.val.toNat < xs.length
    · exact shiftPairRightPartial xs i hp hn hi hsmall
    · have hcmp : ¬ JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
        change ¬ i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
        rw [shiftPairUnsignedLength xs.length hn, ← shiftSingleUnsignedNat i]
        omega
      rw [shiftRightBits, if_pos (by omega), shiftPairFalseWord, shiftPairFalseWord]
      exact shiftSingleRightLargeFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
        Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
        (vectorBits xs) _ i _ _ (shiftSingleUnsignedNonzero i hi) hcmp
        (shiftPairZeroVector xs.length hp hn _)

/-- Both signed shifts dispatch to the correct complete unsigned two-chunk computation for every native count. -/
theorem shiftPairSignedRuns (xs : List Bool) (i : I64)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128) :
    let B := vectorBits xs
    let s := initWords (encodeBits xs)
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    let left := if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs
    let right := if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs
    (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel B i).run s =
        (.ok A, shiftPairExtend s (packedPrefix left 0 64) (packedPrefix left 1 64)) ∧
    (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel B i).run s =
        (.ok A, shiftPairExtend s (packedPrefix right 0 64) (packedPrefix right 1 64)) := by
  dsimp only
  by_cases hi : 0 ≤ i.val
  · have hc := shiftSingleNonnegativeMagnitude i hi
    have hl := shiftPairLeftCanonical xs (JuliaLean.base.int.unsigned i) hp hn
    have hr := shiftPairRightCanonical xs (JuliaLean.base.int.unsigned i) hp hn
    rw [hc] at hl hr
    have hcond : i ≥ int 0 := hi
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq,
      hcond, hi, ite_true]
    exact ⟨hl, hr⟩
  · have hc := shiftSingleNegativeMagnitude i hi
    have hl := shiftPairLeftCanonical xs (JuliaLean.base.int.unsigned (-i)) hp hn
    have hr := shiftPairRightCanonical xs (JuliaLean.base.int.unsigned (-i)) hp hn
    rw [hc] at hl hr
    have hcond : ¬ i ≥ int 0 := hi
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq,
      hcond, hi, ite_false, Layer5.Layer2.shiftLeftSignedArgModel, Layer5.Layer2.shiftRightSignedArgModel]
    exact ⟨hr, hl⟩

/-- Every encoded two-word destination has the requested logical values and zero padding. -/
theorem shiftPairObservations (s : State) (xs : List Bool) (B : BitArray 1)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128)
    (hc : B.chunks = s.arrays.length) (hl : B.len = int xs.length) :
    bitValues (shiftPairExtend s (packedPrefix xs 0 64) (packedPrefix xs 1 64)) B = xs ∧
      Layer5.Layer2.PackedInvariant (shiftPairExtend s (packedPrefix xs 0 64) (packedPrefix xs 1 64)) B := by
  have hcontents : (shiftPairExtend s (packedPrefix xs 0 64) (packedPrefix xs 1 64)).contents B.chunks =
      (encodeBits xs).map some := by
    rw [hc, shiftPairContents, copyPairEncoding xs hp hn]
    rfl
  exact ⟨scalar_bitValues_contents _ B xs (by omega) hl hcontents,
    scalar_invariant_of_contents _ B xs (by omega) hl hcontents⟩

/-- Both signed-shift results are exact and packed for every native count on a two-chunk input. -/
theorem shiftPairSignedCorrect (xs : List Bool) (i : I64)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128) :
    ∃ A leftState rightState,
      (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, leftState) ∧
      (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, rightState) ∧
      bitValues leftState A = (if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs) ∧
      bitValues rightState A = (if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs) ∧
      Layer5.Layer2.PackedInvariant leftState A ∧ Layer5.Layer2.PackedInvariant rightState A := by
  let left := if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs
  let right := if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  have hl : left.length = xs.length := by
    unfold left
    split <;> simp only [shiftSingleLeftLength, shiftSingleRightLength]
  have hr : right.length = xs.length := by
    unfold right
    split <;> simp only [shiftSingleLeftLength, shiftSingleRightLength]
  have hol := shiftPairObservations s left A (by rw [hl]; exact hp) (by rw [hl]; exact hn) rfl
    (by change int xs.length = int left.length; rw [hl])
  have hor := shiftPairObservations s right A (by rw [hr]; exact hp) (by rw [hr]; exact hn) rfl
    (by change int xs.length = int right.length; rw [hr])
  have hrun := shiftPairSignedRuns xs i hp hn
  exact ⟨A, shiftPairExtend s (packedPrefix left 0 64) (packedPrefix left 1 64),
    shiftPairExtend s (packedPrefix right 0 64) (packedPrefix right 1 64),
    hrun.1, hrun.2, hol.1, hor.1, hol.2, hor.2⟩

/-- The installed signed-shift assertion holds for every native count on a two-chunk vector. -/
theorem BitarraysShift_exactlyTwoChunks (xs : List Bool) (i : I64)
    (hp : 64 < xs.length) (hn : xs.length ≤ 128) : Layer5.Layer2.ShiftAgrees xs i := by
  obtain ⟨A, leftState, rightState, hl, hr, hvl, hvr, _, _⟩ := shiftPairSignedCorrect xs i hp hn
  unfold Layer5.Layer2.ShiftAgrees
  dsimp only
  rw [hl, hr]
  exact ⟨hvl, hvr⟩

/-- The signed-shift contract holds through two chunks, including empty input and both extreme native counts. -/
theorem BitarraysShift_twoChunks (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 128) : Layer5.Layer2.ShiftAgrees xs i := by
  by_cases hs : xs.length ≤ 64
  · exact BitarraysShift_singleChunk xs i hs
  · exact BitarraysShift_exactlyTwoChunks xs i (by omega) hn

/-- The installed chunk fill callback initializes every slot of a fresh allocation. -/
theorem shiftFreshFill (s : State) (slots : List (Option U64)) (value : U64)
    (hn : slots.length ≤ 9223372036854775807) :
    (Layer5.Layer2.fillChunkVectorModel s.arrays.length value).run (shiftFreshHeap s slots) =
      (.ok (), shiftFreshHeap s (List.replicate slots.length (some value))) := by
  apply fillChunkVectorFrom s.arrays.length value (int slots.length) _ _ (shiftFreshLength s slots)
  rw [packedObserve_intRange slots.length hn, List.forIn_map]
  have h := shiftFreshWriteLoop s (List.range slots.length) slots (fun _ => value) hn
    (by intro i hi; exact List.mem_range.mp hi)
  rw [shiftFreshFoldConstant] at h
  exact h

/-- Positive vector construction factors through arbitrary successful allocation and final-chunk initialization. -/
theorem shiftFreshConstructPositive {N : Nat}
    (checked : List I64 → BitMutationM I64) (allocate : Nat → BitMutationM Nat)
    (n : I64) (count : Nat) (s allocated initialized : State) (handle : Nat)
    (hneg : ¬ n.val < 0) (hp : 0 < count) (hn : count ≤ 9223372036854775807)
    (hchecked : (checked [n]).run s = (.ok n, s))
    (hcount : numBitChunks n = int count)
    (hallocate : (allocate count).run s = (.ok handle, allocated))
    (hwrite : (mutableSet handle (u64 0) (int count)).run allocated = (.ok (), initialized)) :
    (BitArrayUndef (N := N) checked allocate [n]).run s =
      (.ok ⟨handle, n, [n]⟩, initialized) := by
  have hpos : (count : Int) > 0 := by omega
  simp only [BitArrayUndef, List.forIn_cons, List.forIn_nil, hneg, ite_false,
    shape_run_bind, shape_run_pure, hchecked, hcount,
    packedInt_val count hn, Int.toNat_natCast, hallocate, hpos, ite_true, hwrite]

/-- Every supported positive logical length has a successful fresh packed allocation. -/
theorem shiftFreshAllocateVector (n : Nat) (hp : 0 < n) (hn : n ≤ 9223372036854775807) (s : State) :
    (Layer5.Layer2.allocateBitArrayModel (N := 1) [int n]).run s =
      (.ok (⟨s.arrays.length, int n, [int n]⟩ : BitVector), shiftFreshHeap s (shiftFreshInitial n)) := by
  let count := wordCount n
  have hcount : 0 < count := by dsimp only [count]; unfold wordCount; omega
  have hcapacity : count ≤ 576460752303423488 := by dsimp only [count]; unfold wordCount; omega
  have hwrite := shiftFreshSet s (List.replicate count none) (count - 1) (u64 0)
    (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
  rw [show count - 1 + 1 = count by omega] at hwrite
  exact shiftFreshConstructPositive checkedDimensionsModel allocateChunkVectorModel (int n) count s _ _ s.arrays.length
    (by rw [packedInt_val n hn]; omega) hcount (by omega) (shiftPairCheckedDims n s)
    (shiftFreshNumChunks n hn) (shiftFreshAllocate s count hcapacity) hwrite

/-- The public false constructor succeeds at every supported positive length and initializes every output chunk. -/
theorem shiftFreshZeroVector (n : Nat) (hp : 0 < n) (hn : n ≤ 9223372036854775807) (s : State) :
    (Layer5.Layer2.zeroBitVectorModel (int n)).run s =
      (.ok (⟨s.arrays.length, int n, [int n]⟩ : BitVector),
        shiftFreshHeap s ((encodeBits (List.replicate n false)).map some)) := by
  have ha := shiftFreshAllocateVector n hp hn s
  have hc := dequeConvertOk false false (shiftFreshHeap s (shiftFreshInitial n)) rfl
  have hbound : (shiftFreshInitial n).length ≤ 9223372036854775807 := by
    rw [shiftFreshInitialLength]
    unfold wordCount
    omega
  have hfill := shiftFreshFill s (shiftFreshInitial n) (u64 0) hbound
  rw [shiftFreshInitialLength, shiftFreshZeroSlots] at hfill
  have hf := fillFalseFrom Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel
    (⟨s.arrays.length, int n, [int n]⟩ : BitArray 1) false
    (shiftFreshHeap s (shiftFreshInitial n)) (shiftFreshHeap s ((encodeBits (List.replicate n false)).map some)) hc
    (fillPositiveLength n hp hn) hfill
  exact shiftSingleFalseConstruct Layer5.Layer2.allocateBitArrayModel
    (fun B value => fillBitArray Layer5.Layer2.convertBoolMutation Layer5.Layer2.fillChunkVectorModel B value)
    (int n) _ _ s _ _ ha hf

/-- An arbitrary fresh encoded vector has exact logical values and the full packed invariant. -/
theorem shiftFreshObservations (s : State) (xs : List Bool) (B : BitArray 1)
    (hn : xs.length ≤ 9223372036854775807)
    (hc : B.chunks = s.arrays.length) (hl : B.len = int xs.length) :
    bitValues (shiftFreshHeap s ((encodeBits xs).map some)) B = xs ∧
      Layer5.Layer2.PackedInvariant (shiftFreshHeap s ((encodeBits xs).map some)) B := by
  have hcontents : (shiftFreshHeap s ((encodeBits xs).map some)).contents B.chunks = (encodeBits xs).map some := by
    rw [hc]
    exact shiftFreshContents s _ (by rw [List.length_map]; exact packedEncoded_lengthBound xs hn)
  exact ⟨scalar_bitValues_contents _ B xs hn hl hcontents,
    scalar_invariant_of_contents _ B xs hn hl hcontents⟩

/-- Unsigned reinterpretation preserves every supported nonnegative vector length. -/
theorem shiftFreshUnsignedLength (n : Nat) (hn : n ≤ 9223372036854775807) :
    (JuliaLean.base.int.unsigned (int n)).val = n := by
  rw [JuliaLean.Proofs.base.int.unsigned_val, packedInt_val n hn]
  apply wrapInt_of_inRange
  change 0 ≤ (n : Int) ∧ (n : Int) ≤ 18446744073709551615
  omega

/-- Every oversized unsigned shift of a nonempty supported vector returns the exact all-false encoding. -/
theorem shiftLargeUnsignedRuns (xs : List Bool) (i : U64)
    (hp : 0 < xs.length) (hn : xs.length ≤ 9223372036854775807) (hi : xs.length ≤ i.val.toNat) :
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    let s := initWords (encodeBits xs)
    let out := shiftFreshHeap s ((encodeBits (List.replicate xs.length false)).map some)
    (Layer5.Layer2.shiftLeftUnsignedModel (vectorBits xs) i).run s = (.ok A, out) ∧
    (Layer5.Layer2.shiftRightUnsignedModel (vectorBits xs) i).run s = (.ok A, out) := by
  have hpos : 0 < i.val.toNat := by omega
  have hcmp : ¬ JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
    change ¬ i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
    rw [shiftFreshUnsignedLength xs.length hn, ← shiftSingleUnsignedNat i]
    omega
  have ha := shiftFreshZeroVector xs.length hp hn (initWords (encodeBits xs))
  exact ⟨shiftSingleLeftLargeFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
      Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
      (vectorBits xs) _ i _ _ (shiftSingleUnsignedNonzero i hpos) hcmp ha,
    shiftSingleRightLargeFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
      Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
      (vectorBits xs) _ i _ _ (shiftSingleUnsignedNonzero i hpos) hcmp ha⟩

/-- Signed counts whose magnitude reaches the vector length yield all-false results in either direction. -/
theorem shiftLargeSignedRuns (xs : List Bool) (i : I64)
    (hp : 0 < xs.length) (hn : xs.length ≤ 9223372036854775807) (hi : xs.length ≤ i.val.natAbs) :
    let B := vectorBits xs
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    let s := initWords (encodeBits xs)
    let out := shiftFreshHeap s ((encodeBits (List.replicate xs.length false)).map some)
    (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel B i).run s = (.ok A, out) ∧
    (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel B i).run s = (.ok A, out) := by
  dsimp only
  by_cases hsign : 0 ≤ i.val
  · have hmag := shiftSingleNonnegativeMagnitude i hsign
    have h := shiftLargeUnsignedRuns xs (JuliaLean.base.int.unsigned i) hp hn (by rw [hmag]; exact hi)
    have hcond : i ≥ int 0 := hsign
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq, hcond, ite_true]
    exact h
  · have hmag := shiftSingleNegativeMagnitude i hsign
    have h := shiftLargeUnsignedRuns xs (JuliaLean.base.int.unsigned (-i)) hp hn (by rw [hmag]; exact hi)
    have hcond : ¬ i ≥ int 0 := hsign
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq, hcond, ite_false,
      Layer5.Layer2.shiftLeftSignedArgModel, Layer5.Layer2.shiftRightSignedArgModel]
    exact ⟨h.2, h.1⟩

/-- Every oversized native signed shift obeys the contract at every supported vector length. -/
theorem BitarraysShift_oversized (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807) (hi : xs.length ≤ i.val.natAbs) :
    Layer5.Layer2.ShiftAgrees xs i := by
  by_cases hp : 0 < xs.length
  · let s := initWords (encodeBits xs)
    let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
    have hobs := shiftFreshObservations s (List.replicate xs.length false) A
      (by simpa only [List.length_replicate] using hn) rfl
      (by change int xs.length = int (List.replicate xs.length false).length; rw [List.length_replicate])
    have hrun := shiftLargeSignedRuns xs i hp hn hi
    unfold Layer5.Layer2.ShiftAgrees
    dsimp only
    rw [hrun.1, hrun.2]
    simp only [shiftLeftBits, shiftRightBits, hi, ite_true, ite_self]
    exact ⟨hobs.1, hobs.1⟩
  · have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact BitarraysShift_empty i

/-- The natural-index source-to-fresh-destination chunk copy action. -/
def shiftFreshCopyAction (j : Nat) : BitMutationM Unit := do
  let word ← mutableGet 0 (int ((j + 1 : Nat) : Int))
  mutableSet 1 word (int ((j + 1 : Nat) : Int))

/-- A source read and destination write compose into one abstract chunk copy. -/
theorem shiftFreshCopyActionFrom (j : Nat) (s out : State) (word : U64)
    (hr : (mutableGet 0 (int ((j + 1 : Nat) : Int))).run s = (.ok word, s))
    (hw : (mutableSet 1 word (int ((j + 1 : Nat) : Int))).run s = (.ok (), out)) :
    (shiftFreshCopyAction j).run s = (.ok (), out) := by
  simp only [shiftFreshCopyAction, shape_run_bind, hr, hw]

/-- One copy action installs the source word without altering earlier source storage. -/
theorem shiftFreshCopyActionRun (words : List U64) (slots : List (Option U64)) (j : Nat)
    (hl : slots.length = words.length) (hn : words.length ≤ 9223372036854775807) (hj : j < words.length) :
    (shiftFreshCopyAction j).run (shiftFreshHeap (initWords words) slots) =
      (.ok (), shiftFreshHeap (initWords words) (slots.set j (some (words.getD j (u64 0))))) := by
  have hr := shiftFreshSource words slots j hn hj
  have hw := shiftFreshSet (initWords words) slots j (words.getD j (u64 0))
    (by rw [hl]; exact hn) (by rw [hl]; exact hj)
  change (mutableSet 1 (words.getD j (u64 0)) (int ((j + 1 : Nat) : Int))).run _ = _ at hw
  exact shiftFreshCopyActionFrom j _ _ _ hr hw

/-- The installed native index loop copies exactly the requested source slots into a fresh allocation. -/
theorem shiftFreshCopyLoop (indices : List Nat) (words : List U64) (slots : List (Option U64))
    (hl : slots.length = words.length) (hn : words.length ≤ 9223372036854775807)
    (hi : ∀ i ∈ indices, i < words.length) :
    (forIn (indices.map (fun i => int ((i + 1 : Nat) : Int))) PUnit.unit (fun i _ => do
      let word ← mutableGet 0 i
      mutableSet 1 word i
      pure (ForInStep.yield PUnit.unit))).run (shiftFreshHeap (initWords words) slots) =
      (.ok PUnit.unit, shiftFreshHeap (initWords words)
        (indices.foldl (fun ws i => ws.set i (some (words.getD i (u64 0)))) slots)) := by
  have h := dequeForInFold shiftFreshCopyAction
    (fun (ws : List (Option U64)) i => ws.set i (some (words.getD i (u64 0))))
    (shiftFreshHeap (initWords words)) (fun ws => ws.length = words.length) indices
    (by intro ws hw i hi'; exact shiftFreshCopyActionRun words ws i hw hn (hi i hi'))
    (by intro ws hw i _; rw [List.length_set]; exact hw) slots hl
  rw [List.forIn_map]
  simpa only [shiftFreshCopyAction, bind_assoc] using h

/-- Copying every nonfinal word and then the final word gives the exact source encoding. -/
theorem shiftFreshCopyLast (words : List U64) (slots : List (Option U64))
    (hp : 0 < words.length) (hl : slots.length = words.length) :
    ((List.range (words.length - 1)).foldl
      (fun ws i => ws.set i (some (words.getD i (u64 0)))) slots).set
      (words.length - 1) (some (words.getD (words.length - 1) (u64 0))) = words.map some := by
  have h := shiftFreshFoldCopy words slots hl
  have he : words.length - 1 + 1 = words.length := by omega
  have hr : List.range words.length = List.range (words.length - 1) ++ [words.length - 1] := by
    simpa only [Nat.succ_eq_add_one, he] using (List.range_succ (n := words.length - 1))
  rw [hr, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  exact h

/-- Equal-size packed copying factors through its nonfinal-word loop and final direct copy. -/
theorem shiftFreshCopytoFrom (B A : BitArray 1) (nc : I64) (word : U64) (s mid out : State)
    (hlen : B.len = A.len) (hnc : (nc == int 0) = false)
    (hld : (mutableLength A.chunks).run s = (.ok nc, s))
    (hls : (mutableLength B.chunks).run s = (.ok nc, s))
    (hloop : (forIn (intRange (int 1) (nc - int 1)) PUnit.unit (fun i _ => do
      let word ← mutableGet B.chunks i
      mutableSet A.chunks word i
      pure (ForInStep.yield PUnit.unit))).run s = (.ok PUnit.unit, mid))
    (hr : (mutableGet B.chunks nc).run mid = (.ok word, mid))
    (hw : (mutableSet A.chunks word nc).run mid = (.ok (), out)) :
    (bitArrayCopyto A B).run s = (.ok A, out) := by
  have hn : ¬ B.len > A.len := by rw [hlen]; exact Int.lt_irrefl _
  have he : (B.len == A.len) = true := by rw [hlen]; exact beq_self_eq_true _
  have hnc' : ¬ nc < nc := Int.lt_irrefl _
  simp only [bitArrayCopyto, hn, ite_false, shape_run_bind, hld, hls,
    hnc', hnc, Bool.false_eq_true, hloop, shape_run_pure, he, ite_true, hr, hw]

/-- Equal-size copying succeeds for every positive packed length and arbitrary fresh destination slots. -/
theorem shiftFreshCopytoCanonical (B A : BitArray 1) (words : List U64) (slots : List (Option U64))
    (hb : B.chunks = 0) (ha : A.chunks = 1) (hlen : B.len = A.len)
    (hl : slots.length = words.length) (hp : 0 < words.length) (hn : words.length ≤ 9223372036854775807) :
    (bitArrayCopyto A B).run (shiftFreshHeap (initWords words) slots) =
      (.ok A, shiftFreshHeap (initWords words) (words.map some)) := by
  let middle := (List.range (words.length - 1)).foldl
    (fun ws i => ws.set i (some (words.getD i (u64 0)))) slots
  have hml : middle.length = words.length := (shiftFreshFoldLength _ _ _).trans hl
  have hlast : int ((words.length - 1 + 1 : Nat) : Int) = int words.length := congrArg int (by omega)
  have hsub : int words.length - int 1 = int ((words.length - 1 : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    omega
  have hloop := shiftFreshCopyLoop (List.range (words.length - 1)) words slots hl hn
    (by intro i hi; have := List.mem_range.mp hi; omega)
  have hloop' : (forIn (intRange (int 1) (int words.length - int 1)) PUnit.unit (fun i _ => do
      let word ← mutableGet B.chunks i
      mutableSet A.chunks word i
      pure (ForInStep.yield PUnit.unit))).run (shiftFreshHeap (initWords words) slots) =
      (.ok PUnit.unit, shiftFreshHeap (initWords words) middle) := by
    rw [hb, ha, hsub, packedObserve_intRange (words.length - 1) (by omega)]
    exact hloop
  have hr := shiftFreshSource words middle (words.length - 1) hn (by omega)
  have hw := shiftFreshSet (initWords words) middle (words.length - 1)
    (words.getD (words.length - 1) (u64 0)) (by rw [hml]; exact hn) (by rw [hml]; omega)
  rw [hlast] at hr hw
  have hld : (mutableLength A.chunks).run (shiftFreshHeap (initWords words) slots) =
      (.ok (int words.length), shiftFreshHeap (initWords words) slots) := by
    rw [ha]
    have h := shiftFreshLength (initWords words) slots
    rw [hl] at h
    exact h
  have hls : (mutableLength B.chunks).run (shiftFreshHeap (initWords words) slots) =
      (.ok (int words.length), shiftFreshHeap (initWords words) slots) := by
    rw [hb]
    exact shiftFreshSourceLength words slots
  have hrun := shiftFreshCopytoFrom B A (int words.length) (words.getD (words.length - 1) (u64 0))
    _ _ _ hlen (fillPositiveLength words.length hp hn) hld hls hloop'
    (by rw [hb]; exact hr) (by rw [ha]; exact hw)
  have hout : middle.set (words.length - 1) (some (words.getD (words.length - 1) (u64 0))) = words.map some :=
    shiftFreshCopyLast words slots hp hl
  rw [hout] at hrun
  exact hrun

/-- A public zero-shift copy creates independent exact packed storage at every supported positive length. -/
theorem shiftFreshCopyCanonical (xs : List Bool) (hp : 0 < xs.length) (hn : xs.length ≤ 9223372036854775807) :
    (Layer5.Layer2.copyBitVectorPublic (vectorBits xs)).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits xs).map some)) := by
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  have ha : (Layer5.Layer2.allocateBitArrayModel (vectorBits xs).dims).run s =
      (.ok A, shiftFreshHeap s (shiftFreshInitial xs.length)) := shiftFreshAllocateVector xs.length hp hn s
  apply shiftSinglePublicCopyFrom (vectorBits xs) A s (shiftFreshHeap s (shiftFreshInitial xs.length)) _ ha
  exact shiftFreshCopytoCanonical (vectorBits xs) A (encodeBits xs) (shiftFreshInitial xs.length) rfl rfl rfl
    (by rw [shiftFreshInitialLength, packedEncoded_length])
    (by rw [packedEncoded_length]; unfold wordCount; omega)
    (packedEncoded_lengthBound xs hn)

/-- Public copying creates an independent exact encoded destination at every supported length, including zero. -/
theorem shiftFreshCopyAll (xs : List Bool) (hn : xs.length ≤ 9223372036854775807) :
    (Layer5.Layer2.copyBitVectorPublic (vectorBits xs)).run (initWords (encodeBits xs)) =
      (.ok (⟨1, int xs.length, [int xs.length]⟩ : BitVector),
        shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits xs).map some)) := by
  by_cases hp : 0 < xs.length
  · exact shiftFreshCopyCanonical xs hp hn
  · have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact shiftEmptyCopy

/-- Both native signed zero shifts perform precisely the supplied public copy. -/
theorem shiftZeroSignedFrom (B A : BitArray 1) (s out : State)
    (hcopy : (Layer5.Layer2.copyBitVectorPublic B).run s = (.ok A, out)) :
    (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel B (int 0)).run s = (.ok A, out) ∧
    (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel B (int 0)).run s = (.ok A, out) := by
  simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq,
    show int 0 ≥ int 0 from by decide, ite_true,
    show JuliaLean.base.int.unsigned (int 0) = u64 0 from rfl,
    Layer5.Layer2.shiftLeftUnsignedModel, Layer5.Layer2.shiftRightUnsignedModel,
    bitVectorShiftLeftUnsigned, bitVectorShiftRightUnsigned, beq_self_eq_true, hcopy]
  exact ⟨True.intro, True.intro⟩

/-- Zero-count result equalities can be transported before instantiating the signed operation. -/
theorem shiftZeroSignedFromAt (B A : BitArray 1) (i : I64) (s out : State)
    (hi : i = int 0) (hcopy : (Layer5.Layer2.copyBitVectorPublic B).run s = (.ok A, out)) :
    (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel B i).run s = (.ok A, out) ∧
    (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel B i).run s = (.ok A, out) := by
  subst i
  exact shiftZeroSignedFrom B A s out hcopy

/-- Both zero-shift results have the original logical contents and packed invariant at arbitrary length. -/
theorem shiftZeroSignedCorrectAt (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807) (hi : i = int 0) :
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    let s := initWords (encodeBits xs)
    let out := shiftFreshHeap s ((encodeBits xs).map some)
    (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel
      (vectorBits xs) i).run s = (.ok A, out) ∧
    (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel
      (vectorBits xs) i).run s = (.ok A, out) ∧
    bitValues out A = xs ∧ Layer5.Layer2.PackedInvariant out A := by
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  have hr := shiftZeroSignedFromAt (vectorBits xs) A i _ _ hi (shiftFreshCopyAll xs hn)
  have ho := shiftFreshObservations (initWords (encodeBits xs)) xs A hn rfl rfl
  exact ⟨hr.1, hr.2, ho.1, ho.2⟩

/-- The zero-shift assertion follows from its abstract signed results. -/
theorem BitarraysShift_zeroAt (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807) (hi : i = int 0) :
    Layer5.Layer2.ShiftAgrees xs i := by
  have h := shiftZeroSignedCorrectAt xs i hn hi
  unfold Layer5.Layer2.ShiftAgrees
  dsimp only
  rw [h.1, h.2.1]
  rw [hi]
  simp only [show (int 0).val ≥ 0 from by decide, ite_true,
    show (int 0).val.natAbs = 0 from rfl, shiftSingleLeftZero, shiftSingleRightZero]
  exact ⟨h.2.2.1, h.2.2.1⟩

/-- Every supported vector obeys the exact assertion for the native zero shift. -/
theorem BitarraysShift_zero (xs : List Bool) (hn : xs.length ≤ 9223372036854775807) :
    Layer5.Layer2.ShiftAgrees xs (int 0) := by
  with_reducible exact BitarraysShift_zeroAt xs (int 0) hn rfl

/-- The contract holds for two-chunk inputs and, at arbitrary size, for every zero or oversized count. -/
theorem BitarraysShift_supportedCases (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hc : xs.length ≤ 128 ∨ i = int 0 ∨ xs.length ≤ i.val.natAbs) :
    Layer5.Layer2.ShiftAgrees xs i := by
  rcases hc with hsmall | hzero | hlarge
  · exact BitarraysShift_twoChunks xs i hsmall
  · exact BitarraysShift_zeroAt xs i hn hzero
  · exact BitarraysShift_oversized xs i hn hlarge
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The two boundary-copy results needed when a partial shift retains at most one word of source bits. -/
def shiftNearCopyContract (xs : List Bool) : Prop :=
  ∀ count : Nat, count < xs.length → xs.length - count ≤ 64 →
    let s := initWords (encodeBits xs)
    let allocated := shiftFreshHeap s ((encodeBits (List.replicate xs.length false)).map some)
    (copyChunks 1 (int 1) 0 (int ((count + 1 : Nat) : Int))
      (int ((xs.length - count : Nat) : Int))).run allocated =
      (.ok (), shiftFreshHeap s ((encodeBits (shiftLeftBits xs count)).map some)) ∧
    (copyChunks 1 (int ((count + 1 : Nat) : Int)) 0 (int 1)
      (int ((xs.length - count : Nat) : Int))).run allocated =
      (.ok (), shiftFreshHeap s ((encodeBits (shiftRightBits xs count)).map some))

/-- Exact boundary copies lift through the public unsigned allocation and conversion wrappers. -/
theorem shiftNearUnsignedRunsFromCopies (xs : List Bool) (i : U64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.toNat) (hi : i.val.toNat < xs.length)
    (hk : xs.length - i.val.toNat ≤ 64) (hcopy : shiftNearCopyContract xs) :
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    let s := initWords (encodeBits xs)
    (Layer5.Layer2.shiftLeftUnsignedModel (vectorBits xs) i).run s =
      (.ok A, shiftFreshHeap s ((encodeBits (shiftLeftBits xs i.val.toNat)).map some)) ∧
    (Layer5.Layer2.shiftRightUnsignedModel (vectorBits xs) i).run s =
      (.ok A, shiftFreshHeap s ((encodeBits (shiftRightBits xs i.val.toNat)).map some)) := by
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  let count := i.val.toNat
  have hcast : int i.val = int count := congrArg int (shiftSingleUnsignedNat i).symm
  have hsum : int count + int 1 = int ((count + 1 : Nat) : Int) := by
    rw [packedInt_add]
    rfl
  have hdiff : int xs.length - int count = int ((xs.length - count : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    dsimp only [count]
    omega
  have hcmp : JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
    change i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
    rw [shiftFreshUnsignedLength xs.length hn, ← shiftSingleUnsignedNat i]
    omega
  have ha := shiftFreshZeroVector xs.length (by omega) hn s
  have hc := hcopy count hi hk
  constructor
  · apply shiftSingleLeftFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
      Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
      (vectorBits xs) A i s _ _ (shiftSingleUnsignedNonzero i hp) hcmp ha
    change (copyChunks 1 (int 1) 0 (int i.val + int 1) (int xs.length - int i.val)).run _ = _
    rw [hcast, hsum, hdiff]
    exact hc.1
  · apply shiftSingleRightFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
      Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
      (vectorBits xs) A i s _ _ (shiftSingleUnsignedNonzero i hp) hcmp ha
    change (copyChunks 1 (int i.val + int 1) 0 (int 1) (int xs.length - int i.val)).run _ = _
    rw [hcast, hsum, hdiff]
    exact hc.2

/-- Native signed dispatch retains the appropriate exact left/right encoding, including negative counts. -/
theorem shiftNearSignedRunsFromCopies (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.natAbs) (hi : i.val.natAbs < xs.length)
    (hk : xs.length - i.val.natAbs ≤ 64) (hcopy : shiftNearCopyContract xs) :
    let B := vectorBits xs
    let s := initWords (encodeBits xs)
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    let left := if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs
    let right := if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs
    (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel B i).run s =
        (.ok A, shiftFreshHeap s ((encodeBits left).map some)) ∧
    (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel B i).run s =
        (.ok A, shiftFreshHeap s ((encodeBits right).map some)) := by
  dsimp only
  by_cases hs : 0 ≤ i.val
  · have hmag := shiftSingleNonnegativeMagnitude i hs
    have h := shiftNearUnsignedRunsFromCopies xs (JuliaLean.base.int.unsigned i) hn
      (by rw [hmag]; exact hp) (by rw [hmag]; exact hi) (by rw [hmag]; exact hk) hcopy
    rw [hmag] at h
    have hcond : i ≥ int 0 := hs
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq, hcond, hs, ite_true]
    exact h
  · have hmag := shiftSingleNegativeMagnitude i hs
    have h := shiftNearUnsignedRunsFromCopies xs (JuliaLean.base.int.unsigned (-i)) hn
      (by rw [hmag]; exact hp) (by rw [hmag]; exact hi) (by rw [hmag]; exact hk) hcopy
    rw [hmag] at h
    have hcond : ¬ i ≥ int 0 := hs
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq, hcond, hs, ite_false,
      Layer5.Layer2.shiftLeftSignedArgModel, Layer5.Layer2.shiftRightSignedArgModel]
    exact ⟨h.2, h.1⟩

/-- Boundary-copy correctness gives exact logical shifts and packed invariants at arbitrary original size. -/
theorem shiftNearSignedCorrectFromCopies (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.natAbs) (hi : i.val.natAbs < xs.length)
    (hk : xs.length - i.val.natAbs ≤ 64) (hcopy : shiftNearCopyContract xs) :
    ∃ A leftState rightState,
      (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, leftState) ∧
      (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, rightState) ∧
      bitValues leftState A = (if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs) ∧
      bitValues rightState A = (if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs) ∧
      Layer5.Layer2.PackedInvariant leftState A ∧ Layer5.Layer2.PackedInvariant rightState A := by
  let left := if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs
  let right := if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  have hl : left.length = xs.length := by
    unfold left
    split <;> simp only [shiftSingleLeftLength, shiftSingleRightLength]
  have hr : right.length = xs.length := by
    unfold right
    split <;> simp only [shiftSingleLeftLength, shiftSingleRightLength]
  have hol := shiftFreshObservations s left A (by rw [hl]; exact hn) rfl
    (by change int xs.length = int left.length; rw [hl])
  have hor := shiftFreshObservations s right A (by rw [hr]; exact hn) rfl
    (by change int xs.length = int right.length; rw [hr])
  have hrun := shiftNearSignedRunsFromCopies xs i hn hp hi hk hcopy
  exact ⟨A, shiftFreshHeap s ((encodeBits left).map some), shiftFreshHeap s ((encodeBits right).map some),
    hrun.1, hrun.2, hol.1, hor.1, hol.2, hor.2⟩

/-- The near-end shift assertion follows from boundary copies, with zero and oversized counts included. -/
theorem BitarraysShift_nearFromCopies (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807) (hnear : xs.length ≤ i.val.natAbs + 64)
    (hcopy : shiftNearCopyContract xs) : Layer5.Layer2.ShiftAgrees xs i := by
  by_cases hs : xs.length ≤ 128
  · exact BitarraysShift_twoChunks xs i hs
  · by_cases hl : xs.length ≤ i.val.natAbs
    · exact BitarraysShift_oversized xs i hn hl
    · obtain ⟨A, leftState, rightState, hrL, hrR, hvL, hvR, _, _⟩ :=
        shiftNearSignedCorrectFromCopies xs i hn (by omega) (by omega) (by omega) hcopy
      unfold Layer5.Layer2.ShiftAgrees
      dsimp only
      rw [hrL, hrR]
      exact ⟨hvL, hvR⟩
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- A left shift retaining at most one word has no nonzero high output chunks. -/
theorem shiftNearLeftHighZero (xs : List Bool) (count chunk : Nat)
    (hc : count < xs.length) (hk : xs.length - count ≤ 64) (hp : 0 < chunk) :
    packedPrefix (shiftLeftBits xs count) chunk 64 = u64 0 := by
  apply packedBit_ext
  intro bit hb
  rw [packedWord_bit _ chunk bit hb, packedBit_zero, shiftSingleLeftGet xs count _ hc, if_neg (by omega)]

/-- A left shift retaining at most one word is obtained by replacing the low zero word with its preserved suffix. -/
theorem shiftNearLeftEncoding (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hk : xs.length - count ≤ 64) :
    (List.replicate (wordCount xs.length) (u64 0)).set 0
      (copyPairPaste (u64 0) (copyPairSlice xs count) 0 (xs.length - count)) =
      encodeBits (shiftLeftBits xs count) := by
  have hp : 0 < wordCount xs.length := by unfold wordCount; omega
  have hlow := shiftPairLeftLow xs count hc
  rw [Nat.min_eq_left hk] at hlow
  apply List.ext_getElem
  · simp only [List.length_set, List.length_replicate, packedEncoded_length, shiftSingleLeftLength]
  · intro chunk hj hj'
    have hb : chunk < wordCount xs.length := by simpa only [List.length_set, List.length_replicate] using hj
    rw [List.getElem_eq_getD (fallback := u64 0), List.getElem_eq_getD (fallback := u64 0),
      dequeWordGetSet _ 0 chunk _ (by rw [List.length_replicate]; exact hp),
      shiftNearLeftEncodedGet _ chunk (by rw [shiftSingleLeftLength]; exact hb)]
    by_cases hz : chunk = 0
    · subst chunk
      rw [if_pos rfl]
      exact hlow
    · rw [if_neg (by omega), shiftNearLeftHighZero xs count chunk hc hk (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hb, ite_true, Option.getD_some]

/-- The same low-word replacement expressed in the allocator's optional-slot representation. -/
theorem shiftNearLeftSlots (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hk : xs.length - count ≤ 64) :
    ((encodeBits (List.replicate xs.length false)).map some).set 0
      (some (copyPairPaste (u64 0) (copyPairSlice xs count) 0 (xs.length - count))) =
      (encodeBits (shiftLeftBits xs count)).map some := by
  rw [fillFalseEncoding, ← List.map_set, shiftNearLeftEncoding xs count hc hk]

/-- Every partial left shift retaining at most 64 source bits is exact at arbitrary supported vector length. -/
theorem shiftNearLeftCopy (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length) (hk : xs.length - count ≤ 64) :
    (copyChunks 1 (int 1) 0 (int ((count + 1 : Nat) : Int)) (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (shiftLeftBits xs count)).map some)) := by
  let s := initWords (encodeBits xs)
  let slots := (encodeBits (List.replicate xs.length false)).map some
  let allocated := shiftFreshHeap s slots
  let kept := xs.length - count
  have hp : 0 < kept := by dsimp only [kept]; omega
  have hwords : 0 < wordCount xs.length := by unfold wordCount; omega
  have hlen : slots.length = wordCount xs.length := by
    simp only [slots, List.length_map, packedEncoded_length, List.length_replicate]
  have hbound : slots.length ≤ 9223372036854775807 := by
    rw [hlen]
    unfold wordCount
    omega
  have hrs : ∀ chunk, chunk < wordCount xs.length →
      (mutableGet 0 (int ((chunk + 1 : Nat) : Int))).run allocated = (.ok (packedPrefix xs chunk 64), allocated) := by
    intro chunk hchunk
    have h := shiftFreshSource (encodeBits xs) slots chunk (packedEncoded_lengthBound xs hn)
      (by rw [packedEncoded_length]; exact hchunk)
    rw [shiftNearLeftEncodedGet xs chunk hchunk] at h
    exact h
  have hg := shiftNearGatherRun xs count 0 allocated hn hc hk hrs
  have hzero : slots[0]? = some (some (u64 0)) := by
    simp only [slots, fillFalseEncoding, List.map_replicate, List.getElem?_replicate,
      hwords, ite_true]
  have hread := shiftFreshRead s slots 0 (u64 0) hbound (by rw [hlen]; exact hwords) hzero
  have hwrite := shiftFreshSet s slots 0 (copyPairPaste (u64 0) (copyPairSlice xs count) 0 kept)
    hbound (by rw [hlen]; exact hwords)
  have hout : slots.set 0 (some (copyPairPaste (u64 0) (copyPairSlice xs count) 0 kept)) =
      (encodeBits (shiftLeftBits xs count)).map some := shiftNearLeftSlots xs count hc hk
  rw [hout] at hwrite
  have hendS : int ((count + 1 : Nat) : Int) + int kept - int 1 = int xs.length := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    dsimp only [kept]
    omega
  have hendD : int 1 + int kept - int 1 = int kept := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    omega
  have hs0 := scalar_chunks_nat count (by omega)
  have hs1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
      (int (((xs.length - 1) / 64 + 1 : Nat) : Int), int (((xs.length - 1) % 64 : Nat) : Int)) := by
    rw [hendS]
    have h := scalar_chunks_nat (xs.length - 1) (by omega)
    simpa only [show xs.length - 1 + 1 = xs.length by omega] using h
  have hd1 : getChunksId (int 1 + int kept - int 1) = (int 1, int ((0 + kept - 1 : Nat) : Int)) := by
    rw [hendD]
    have h := rangeSingleAddress (kept - 1) (by omega)
    simpa only [Nat.zero_add, show kept - 1 + 1 = kept by omega] using h
  apply copyPairOneRun 1 0 _ _ kept 0 (int 1)
    (int ((count / 64 + 1 : Nat) : Int)) (int ((count % 64 : Nat) : Int))
    (int (((xs.length - 1) / 64 + 1 : Nat) : Int)) (int (((xs.length - 1) % 64 : Nat) : Int))
    allocated _ (u64 0) (copyPairSlice xs count) hp (by omega)
    (by intro h; exact (by decide : (1 : Nat) ≠ 0) h.1) rfl hd1 hs0 hs1 hg
  · exact hread
  · exact hwrite
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4

/-- The first destination boundary word of a right shift retaining at most one source word. -/
def shiftNearRightLow (xs : List Bool) (count : Nat) : U64 :=
  copyPairPaste (u64 0) (shiftPairRightFirst xs (xs.length - count)) (count % 64)
    (min (xs.length - count) (64 - count % 64))

/-- The second destination boundary word, if the retained prefix crosses a word boundary. -/
def shiftNearRightHigh (xs : List Bool) (count : Nat) : U64 :=
  copyPairPaste (u64 0)
    (copyPairCarry (shiftPairRightFirst xs (xs.length - count)) (u64 0) (count % 64))
    0 (count % 64 + (xs.length - count) - 64)

/-- Only the final one or two words of the zero-filled destination are changed. -/
def shiftNearRightWords (xs : List Bool) (count : Nat) : List U64 :=
  let zeros := encodeBits (List.replicate xs.length false)
  let first := zeros.set (count / 64) (shiftNearRightLow xs count)
  if count % 64 + (xs.length - count) ≤ 64 then first
  else first.set (count / 64 + 1) (shiftNearRightHigh xs count)
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The first boundary paste is the exact corresponding word of the logical right shift. -/
theorem shiftNearRightLowEncode (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hk : xs.length - count ≤ 64) :
    shiftNearRightLow xs count = packedPrefix (shiftRightBits xs count) (count / 64) 64 := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  apply packedBit_ext
  intro bit hb
  rw [shiftNearRightLow, copyPairPasteBit _ _ (count % 64) _ bit (by omega) hb,
    packedWord_bit _ _ bit hb, shiftSingleRightGet xs count _ hc]
  by_cases hi : count % 64 ≤ bit ∧ bit < count % 64 + min (xs.length - count) (64 - count % 64)
  · rw [if_pos hi, if_pos (by omega), shiftPairRightFirstBit xs (xs.length - count)
      (bit - count % 64) (by omega) (by omega)]
    congr 1
    omega
  · rw [if_neg hi, if_neg (by omega), packedBit_zero]

/-- The carried boundary paste is the exact next word of the logical right shift. -/
theorem shiftNearRightHighEncode (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hk : xs.length - count ≤ 64)
    (hcross : 64 < count % 64 + (xs.length - count)) :
    shiftNearRightHigh xs count = packedPrefix (shiftRightBits xs count) (count / 64 + 1) 64 := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  have hnext : shiftPairRightNext xs (xs.length - count) = u64 0 := by
    simp only [shiftPairRightNext, hk, ite_true]
  apply packedBit_ext
  intro bit hb
  rw [shiftNearRightHigh, ← hnext, copyPairPasteBit _ _ 0 _ bit (by omega) hb,
    packedWord_bit _ _ bit hb, shiftSingleRightGet xs count _ hc]
  simp only [Nat.zero_le, Nat.zero_add, Nat.sub_zero, true_and]
  by_cases hi : bit < count % 64 + (xs.length - count) - 64
  · rw [if_pos hi, if_pos (by omega), shiftPairRightCarryBit xs (xs.length - count)
      (count % 64) bit (by omega) hb (by omega)]
    congr 1
    omega
  · rw [if_neg hi, if_neg (by omega), hnext, packedBit_zero]

/-- Every word outside the one or two written boundaries consists entirely of false bits. -/
theorem shiftNearRightOtherZero (xs : List Bool) (count chunk : Nat)
    (hc : count < xs.length) (hk : xs.length - count ≤ 64)
    (hfirst : count / 64 ≠ chunk)
    (hsecond : count % 64 + (xs.length - count) ≤ 64 ∨ count / 64 + 1 ≠ chunk) :
    packedPrefix (shiftRightBits xs count) chunk 64 = u64 0 := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  apply packedBit_ext
  intro bit hb
  rw [packedWord_bit _ _ bit hb, shiftSingleRightGet xs count _ hc,
    if_neg (by omega), packedBit_zero]

/-- Every observation of a false-filled packed list, including the fallback, is zero. -/
theorem shiftNearZerosGet (n chunk : Nat) :
    (encodeBits (List.replicate n false)).getD chunk (u64 0) = u64 0 := by
  rw [fillFalseEncoding]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The boundary update list is exactly the packed encoding of the near-end right shift. -/
theorem shiftNearRightWordsEncode (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hk : xs.length - count ≤ 64) :
    shiftNearRightWords xs count = encodeBits (shiftRightBits xs count) := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  let zeros := encodeBits (List.replicate xs.length false)
  have hlength : zeros.length = wordCount xs.length := by
    simp only [zeros, packedEncoded_length, List.length_replicate]
  have hfirst : count / 64 < zeros.length := by rw [hlength]; unfold wordCount; omega
  unfold shiftNearRightWords
  by_cases hs : count % 64 + (xs.length - count) ≤ 64
  · rw [if_pos hs]
    apply List.ext_getElem
    · simp only [List.length_set, packedEncoded_length, List.length_replicate, shiftSingleRightLength]
    · intro chunk hj hj'
      rw [List.getElem_eq_getD (fallback := u64 0), dequeWordGetSet _ _ chunk _ hfirst]
      have he : (encodeBits (shiftRightBits xs count))[chunk] =
          packedPrefix (shiftRightBits xs count) chunk 64 := by
        simp only [packedPrefix_eq_encode, List.getElem_map, List.getElem_range]
      rw [he]
      by_cases hi : count / 64 = chunk
      · subst chunk
        rw [if_pos rfl]
        exact shiftNearRightLowEncode xs count hc hk
      · rw [if_neg hi, shiftNearZerosGet]
        exact (shiftNearRightOtherZero xs count chunk hc hk hi (Or.inl hs)).symm
  · rw [if_neg hs]
    have hsecond : count / 64 + 1 < zeros.length := by rw [hlength]; unfold wordCount; omega
    apply List.ext_getElem
    · simp only [List.length_set, packedEncoded_length, List.length_replicate, shiftSingleRightLength]
    · intro chunk hj hj'
      rw [List.getElem_eq_getD (fallback := u64 0), dequeWordGetSet _ _ chunk _
        (by rw [List.length_set]; exact hsecond)]
      have he : (encodeBits (shiftRightBits xs count))[chunk] =
          packedPrefix (shiftRightBits xs count) chunk 64 := by
        simp only [packedPrefix_eq_encode, List.getElem_map, List.getElem_range]
      rw [he]
      by_cases hi : count / 64 + 1 = chunk
      · subst chunk
        rw [if_pos rfl]
        exact shiftNearRightHighEncode xs count hc hk (by omega)
      · rw [if_neg hi, dequeWordGetSet _ _ chunk _ hfirst]
        by_cases hi0 : count / 64 = chunk
        · subst chunk
          rw [if_pos rfl]
          exact shiftNearRightLowEncode xs count hc hk
        · rw [if_neg hi0, shiftNearZerosGet]
          exact (shiftNearRightOtherZero xs count chunk hc hk hi0 (Or.inr hi)).symm
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Reading an initialized fresh packed word returns its list observation. -/
theorem shiftNearFreshRead (s : State) (words : List U64) (j : Nat)
    (hn : words.length ≤ 9223372036854775807) (hj : j < words.length) :
    (mutableGet s.arrays.length (int ((j + 1 : Nat) : Int))).run
      (shiftFreshHeap s (words.map some)) =
        (.ok (words.getD j (u64 0)), shiftFreshHeap s (words.map some)) := by
  apply shiftFreshRead s (words.map some) j (words.getD j (u64 0))
    (by rw [List.length_map]; exact hn) (by rw [List.length_map]; exact hj)
  rw [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem_eq_getD]
  rfl

/-- Fresh packed-word replacement commutes with optional-slot initialization. -/
theorem shiftNearFreshWrite (s : State) (words : List U64) (j : Nat) (word : U64)
    (hn : words.length ≤ 9223372036854775807) (hj : j < words.length) :
    (mutableSet s.arrays.length word (int ((j + 1 : Nat) : Int))).run
      (shiftFreshHeap s (words.map some)) =
        (.ok (), shiftFreshHeap s ((words.set j word).map some)) := by
  have h := shiftFreshSet s (words.map some) j word
    (by rw [List.length_map]; exact hn) (by rw [List.length_map]; exact hj)
  rw [← List.map_set] at h
  exact h

/-- Encoded words have their direct packed-prefix value at every valid chunk index. -/
theorem shiftNearEncodedGet (xs : List Bool) (j : Nat) (hj : j < wordCount xs.length) :
    (encodeBits xs).getD j (u64 0) = packedPrefix xs j 64 := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [packedEncoded_length]; exact hj), Option.getD_some]
  simp only [packedPrefix_eq_encode, List.getElem_map, List.getElem_range]

/-- A partial right shift retaining at most one source word has an exact boundary-write execution. -/
theorem shiftNearRightCopyWords (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length)
    (hk : xs.length - count ≤ 64) :
    (copyChunks 1 (int ((count + 1 : Nat) : Int)) 0 (int 1)
      (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs)) ((shiftNearRightWords xs count).map some)) := by
  let s := initWords (encodeBits xs)
  let zeros := encodeBits (List.replicate xs.length false)
  let kept := xs.length - count
  let chunk := count / 64
  let offset := count % 64
  let first := shiftPairRightFirst xs kept
  let low := shiftNearRightLow xs count
  let high := shiftNearRightHigh xs count
  let lowWords := zeros.set chunk low
  let allocated := shiftFreshHeap s (zeros.map some)
  let middle := shiftFreshHeap s (lowWords.map some)
  have hmod : offset < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  have hkept : 0 < kept := by dsimp only [kept]; omega
  have hzlen : zeros.length = wordCount xs.length := by
    simp only [zeros, packedEncoded_length, List.length_replicate]
  have hzbound : zeros.length ≤ 9223372036854775807 := by
    rw [hzlen]
    unfold wordCount
    omega
  have hchunk : chunk < zeros.length := by
    rw [hzlen]
    dsimp only [chunk]
    unfold wordCount
    omega
  have hsource : (mutableGet 0 (int 1)).run allocated = (.ok (packedPrefix xs 0 64), allocated) := by
    have h := shiftFreshSource (encodeBits xs) (zeros.map some) 0
      (packedEncoded_lengthBound xs hn) (by rw [packedEncoded_length]; unfold wordCount; omega)
    have he : (encodeBits xs).getD 0 (u64 0) = packedPrefix xs 0 64 :=
      shiftNearEncodedGet xs 0 (by unfold wordCount; omega)
    simpa only [Nat.zero_add, Int.ofNat_one, he] using h
  have hg := shiftPairPrefixFirstRun xs kept 0 allocated hkept hsource
  have hs0 : getChunksId (int 1) = (int 1, int (0 : Nat)) := rfl
  have hs1 : getChunksId (int 1 + int kept - int 1) =
      (shiftPairPrefixChunk kept, int (shiftPairPrefixBit kept)) := by
    have he : int 1 + int kept - int 1 = int kept := by
      rw [packedInt_add, dequeIntSub]
      exact congrArg int (by omega)
    rw [he]
    exact shiftPairPrefixAddress kept hkept (by dsimp only [kept]; omega)
  have hd0 : getChunksId (int ((count + 1 : Nat) : Int)) =
      (int ((chunk + 1 : Nat) : Int), int offset) := scalar_chunks_nat count (by omega)
  have hdestEnd : int ((count + 1 : Nat) : Int) + int kept - int 1 = int xs.length := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    dsimp only [kept]
    omega
  have hlast := scalar_chunks_nat (xs.length - 1) (by omega)
  rw [show xs.length - 1 + 1 = xs.length by omega] at hlast
  have hr0 : (mutableGet 1 (int ((chunk + 1 : Nat) : Int))).run allocated =
      (.ok (u64 0), allocated) := by
    have h := shiftNearFreshRead s zeros chunk hzbound hchunk
    rw [shiftNearZerosGet] at h
    exact h
  have hw0 : (mutableSet 1 low (int ((chunk + 1 : Nat) : Int))).run allocated = (.ok (), middle) :=
    shiftNearFreshWrite s zeros chunk low hzbound hchunk
  have hf : ¬ (1 = (0 : Nat) ∧ int ((count + 1 : Nat) : Int) > int 1) := by
    intro h
    exact (by decide : (1 : Nat) ≠ 0) h.1
  by_cases hs : offset + kept ≤ 64
  · have hmin : min kept (64 - offset) = kept := Nat.min_eq_left (by omega)
    have heLow : low = copyPairPaste (u64 0) first offset kept := by
      change copyPairPaste (u64 0) first offset (min kept (64 - offset)) = _
      rw [hmin]
    have hd1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
        (int ((chunk + 1 : Nat) : Int), int ((offset + kept - 1 : Nat) : Int)) := by
      rw [hdestEnd, hlast]
      have hq : (xs.length - 1) / 64 = chunk := by dsimp only [chunk, offset, kept] at *; omega
      have hm : (xs.length - 1) % 64 = offset + kept - 1 := by dsimp only [chunk, offset, kept] at *; omega
      rw [hq, hm]
    have hr := copyPairOneRun 1 0 _ _ kept offset (int ((chunk + 1 : Nat) : Int))
      (int 1) (int (0 : Nat)) (shiftPairPrefixChunk kept) (int (shiftPairPrefixBit kept))
      allocated middle (u64 0) first hkept hs hf hd0 hd1 hs0 hs1 hg hr0 (by rw [← heLow]; exact hw0)
    exact hr.trans (by
      rw [shiftNearRightWords, if_pos (show count % 64 + (xs.length - count) ≤ 64 from hs)])
  · have hcross : 64 < offset + kept := by omega
    have hmin : min kept (64 - offset) = 64 - offset := Nat.min_eq_right (by omega)
    have heLow : low = copyPairPaste (u64 0) first offset (64 - offset) := by
      change copyPairPaste (u64 0) first offset (min kept (64 - offset)) = _
      rw [hmin]
    have hchunk1 : chunk + 1 < zeros.length := by
      rw [hzlen]
      dsimp only [chunk, offset, kept] at *
      unfold wordCount
      omega
    have hdiff : int ((chunk + 1 + 1 : Nat) : Int) - int ((chunk + 1 : Nat) : Int) = int 1 := by
      rw [dequeIntSub]
      exact congrArg int (by omega)
    have hd1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
        (int ((chunk + 1 + 1 : Nat) : Int), int ((offset + kept - 64 - 1 : Nat) : Int)) := by
      rw [hdestEnd, hlast]
      have hq : (xs.length - 1) / 64 = chunk + 1 := by dsimp only [chunk, offset, kept] at *; omega
      have hm : (xs.length - 1) % 64 = offset + kept - 64 - 1 := by dsimp only [chunk, offset, kept] at *; omega
      rw [hq, hm]
    have hnext : ((if shiftPairPrefixChunk kept ≥ int 1 + int 1 then
        glueSrcBitChunks 0 (int 1 + int 1) (shiftPairPrefixChunk kept)
          (copyPairSourceMask (int 1) (shiftPairPrefixChunk kept) (int (0 : Nat))
            (int (shiftPairPrefixBit kept))) (int (0 : Nat)) else pure (u64 0)) : BitMutationM U64).run middle =
        (.ok (u64 0), middle) := by
      simp only [shiftPairPrefixChunk, show kept ≤ 64 from hk, ite_true,
        show ¬ int 1 ≥ int 1 + int 1 from by decide, ite_false, shape_run_pure]
    have hr1 : (mutableGet 1 (int ((chunk + 1 + 1 : Nat) : Int))).run middle =
        (.ok (u64 0), middle) := by
      have h := shiftNearFreshRead s lowWords (chunk + 1)
        (by dsimp only [lowWords]; rw [List.length_set]; exact hzbound)
        (by dsimp only [lowWords]; rw [List.length_set]; exact hchunk1)
      have he : lowWords.getD (chunk + 1) (u64 0) = u64 0 := by
        rw [dequeWordGetSet zeros chunk (chunk + 1) low hchunk, if_neg (by omega), shiftNearZerosGet]
      rw [he] at h
      exact h
    have hw1 : (mutableSet 1 high (int ((chunk + 1 + 1 : Nat) : Int))).run middle =
        (.ok (), shiftFreshHeap s ((lowWords.set (chunk + 1) high).map some)) :=
      shiftNearFreshWrite s lowWords (chunk + 1) high
        (by dsimp only [lowWords]; rw [List.length_set]; exact hzbound)
        (by dsimp only [lowWords]; rw [List.length_set]; exact hchunk1)
    have hr := shiftNearTwoRun 1 0 _ _ (int kept) offset (offset + kept - 64)
      (int ((chunk + 1 : Nat) : Int)) (int ((chunk + 1 + 1 : Nat) : Int))
      (int 1) (int (0 : Nat)) (shiftPairPrefixChunk kept) (int (shiftPairPrefixBit kept))
      allocated middle _ (u64 0) (u64 0) first (u64 0)
      (by omega) (by omega) (by dsimp only [kept] at *; omega)
      (fillPositiveLength kept hkept (by dsimp only [kept]; omega)) hf hdiff hd0 hd1 hs0 hs1 hg
      hr0 (by rw [← heLow]; exact hw0) hnext hr1 hw1
    exact hr.trans (by
      rw [shiftNearRightWords, if_neg (show ¬ count % 64 + (xs.length - count) ≤ 64 from hs)])

/-- Right shifts retaining at most sixty-four bits execute correctly at every supported original length. -/
theorem shiftNearRightCopy (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length)
    (hk : xs.length - count ≤ 64) :
    (copyChunks 1 (int ((count + 1 : Nat) : Int)) 0 (int 1)
      (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (shiftRightBits xs count)).map some)) := by
  exact (shiftNearRightCopyWords xs count hn hc hk).trans (by rw [shiftNearRightWordsEncode xs count hc hk])
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Both concrete public boundary copies satisfy the near-end contract at every native original length. -/
theorem shiftNearCopiesCorrect (xs : List Bool) (hn : xs.length ≤ 9223372036854775807) :
    shiftNearCopyContract xs := by
  intro count hc hk
  exact ⟨shiftNearLeftCopy xs count hn hc hk, shiftNearRightCopy xs count hn hc hk⟩

/-- A signed partial shift retaining at most 64 source bits has exact logical results and packed padding. -/
theorem shiftNearSignedCorrect (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.natAbs) (hi : i.val.natAbs < xs.length)
    (hk : xs.length - i.val.natAbs ≤ 64) :
    ∃ A leftState rightState,
      (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, leftState) ∧
      (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, rightState) ∧
      bitValues leftState A = (if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs) ∧
      bitValues rightState A = (if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs) ∧
      Layer5.Layer2.PackedInvariant leftState A ∧ Layer5.Layer2.PackedInvariant rightState A :=
  shiftNearSignedCorrectFromCopies xs i hn hp hi hk (shiftNearCopiesCorrect xs hn)

/-- The exact assertion holds whenever at most 64 original bits can survive the signed shift. -/
theorem BitarraysShift_nearEnd (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807) (hnear : xs.length ≤ i.val.natAbs + 64) :
    Layer5.Layer2.ShiftAgrees xs i :=
  BitarraysShift_nearFromCopies xs i hn hnear (shiftNearCopiesCorrect xs hn)

/-- A single assertion combines two-word inputs, arbitrary-length zero shifts, and near-end counts. -/
theorem BitarraysShift_extendedCases (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hc : xs.length ≤ 128 ∨ i = int 0 ∨ xs.length ≤ i.val.natAbs + 64) :
    Layer5.Layer2.ShiftAgrees xs i := by
  rcases hc with hsmall | hzero | hnear
  · exact BitarraysShift_twoChunks xs i hsmall
  · exact BitarraysShift_zeroAt xs i hn hzero
  · exact BitarraysShift_nearEnd xs i hn hnear
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4

/-- The second boundary word uses the actual second retained source word when it is present. -/
def shiftWindowRightHigh (xs : List Bool) (count : Nat) : U64 :=
  copyPairPaste (u64 0)
    (copyPairCarry (shiftPairRightFirst xs (xs.length - count))
      (shiftPairRightNext xs (xs.length - count)) (count % 64))
    0 (count % 64 + (xs.length - count) - 64)

/-- A rightward retained prefix spanning at most two destination chunks changes only those boundary chunks. -/
def shiftWindowRightWords (xs : List Bool) (count : Nat) : List U64 :=
  let zeros := encodeBits (List.replicate xs.length false)
  let first := zeros.set (count / 64) (shiftNearRightLow xs count)
  if count % 64 + (xs.length - count) ≤ 64 then first
  else first.set (count / 64 + 1) (shiftWindowRightHigh xs count)
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The first boundary paste is the exact corresponding word of the logical right shift. -/
theorem shiftWindowRightLowEncode (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hk : count % 64 + (xs.length - count) ≤ 128) :
    shiftNearRightLow xs count = packedPrefix (shiftRightBits xs count) (count / 64) 64 := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  apply packedBit_ext
  intro bit hb
  rw [shiftNearRightLow, copyPairPasteBit _ _ (count % 64) _ bit (by omega) hb,
    packedWord_bit _ _ bit hb, shiftSingleRightGet xs count _ hc]
  by_cases hi : count % 64 ≤ bit ∧ bit < count % 64 + min (xs.length - count) (64 - count % 64)
  · rw [if_pos hi, if_pos (by omega), shiftPairRightFirstBit xs (xs.length - count)
      (bit - count % 64) (by omega) (by omega)]
    congr 1
    omega
  · rw [if_neg hi, if_neg (by omega), packedBit_zero]

/-- The carried boundary paste is the exact next word of the logical right shift. -/
theorem shiftWindowRightHighEncode (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hk : count % 64 + (xs.length - count) ≤ 128)
    (hcross : 64 < count % 64 + (xs.length - count)) :
    shiftWindowRightHigh xs count = packedPrefix (shiftRightBits xs count) (count / 64 + 1) 64 := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  apply packedBit_ext
  intro bit hb
  rw [shiftWindowRightHigh, copyPairPasteBit _ _ 0 _ bit (by omega) hb,
    packedWord_bit _ _ bit hb, shiftSingleRightGet xs count _ hc]
  simp only [Nat.zero_le, Nat.zero_add, Nat.sub_zero, true_and]
  by_cases hi : bit < count % 64 + (xs.length - count) - 64
  · rw [if_pos hi, if_pos (by omega), shiftPairRightCarryBit xs (xs.length - count)
      (count % 64) bit (by omega) hb (by omega)]
    congr 1
    omega
  · rw [if_neg hi, if_neg (by omega), packedBit_zero]

/-- Every word outside the one or two written boundaries consists entirely of false bits. -/
theorem shiftWindowRightOtherZero (xs : List Bool) (count chunk : Nat)
    (hc : count < xs.length) (hk : count % 64 + (xs.length - count) ≤ 128)
    (hfirst : count / 64 ≠ chunk)
    (hsecond : count % 64 + (xs.length - count) ≤ 64 ∨ count / 64 + 1 ≠ chunk) :
    packedPrefix (shiftRightBits xs count) chunk 64 = u64 0 := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  apply packedBit_ext
  intro bit hb
  rw [packedWord_bit _ _ bit hb, shiftSingleRightGet xs count _ hc,
    if_neg (by omega), packedBit_zero]

/-- The boundary update list is exactly the packed encoding of the near-end right shift. -/
theorem shiftWindowRightWordsEncode (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hk : count % 64 + (xs.length - count) ≤ 128) :
    shiftWindowRightWords xs count = encodeBits (shiftRightBits xs count) := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  let zeros := encodeBits (List.replicate xs.length false)
  have hlength : zeros.length = wordCount xs.length := by
    simp only [zeros, packedEncoded_length, List.length_replicate]
  have hfirst : count / 64 < zeros.length := by rw [hlength]; unfold wordCount; omega
  unfold shiftWindowRightWords
  by_cases hs : count % 64 + (xs.length - count) ≤ 64
  · rw [if_pos hs]
    apply List.ext_getElem
    · simp only [List.length_set, packedEncoded_length, List.length_replicate, shiftSingleRightLength]
    · intro chunk hj hj'
      rw [List.getElem_eq_getD (fallback := u64 0), dequeWordGetSet _ _ chunk _ hfirst]
      have he : (encodeBits (shiftRightBits xs count))[chunk] =
          packedPrefix (shiftRightBits xs count) chunk 64 := by
        simp only [packedPrefix_eq_encode, List.getElem_map, List.getElem_range]
      rw [he]
      by_cases hi : count / 64 = chunk
      · subst chunk
        rw [if_pos rfl]
        exact shiftWindowRightLowEncode xs count hc hk
      · rw [if_neg hi, shiftNearZerosGet]
        exact (shiftWindowRightOtherZero xs count chunk hc hk hi (Or.inl hs)).symm
  · rw [if_neg hs]
    have hsecond : count / 64 + 1 < zeros.length := by rw [hlength]; unfold wordCount; omega
    apply List.ext_getElem
    · simp only [List.length_set, packedEncoded_length, List.length_replicate, shiftSingleRightLength]
    · intro chunk hj hj'
      rw [List.getElem_eq_getD (fallback := u64 0), dequeWordGetSet _ _ chunk _
        (by rw [List.length_set]; exact hsecond)]
      have he : (encodeBits (shiftRightBits xs count))[chunk] =
          packedPrefix (shiftRightBits xs count) chunk 64 := by
        simp only [packedPrefix_eq_encode, List.getElem_map, List.getElem_range]
      rw [he]
      by_cases hi : count / 64 + 1 = chunk
      · subst chunk
        rw [if_pos rfl]
        exact shiftWindowRightHighEncode xs count hc hk (by omega)
      · rw [if_neg hi, dequeWordGetSet _ _ chunk _ hfirst]
        by_cases hi0 : count / 64 = chunk
        · subst chunk
          rw [if_pos rfl]
          exact shiftWindowRightLowEncode xs count hc hk
        · rw [if_neg hi0, shiftNearZerosGet]
          exact (shiftWindowRightOtherZero xs count chunk hc hk hi0 (Or.inr hi)).symm
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- A partial right shift whose retained destination spans at most two packed words has an exact boundary-write execution. -/
theorem shiftWindowRightCopyWords (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length)
    (hk : count % 64 + (xs.length - count) ≤ 128) :
    (copyChunks 1 (int ((count + 1 : Nat) : Int)) 0 (int 1)
      (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs)) ((shiftWindowRightWords xs count).map some)) := by
  let s := initWords (encodeBits xs)
  let zeros := encodeBits (List.replicate xs.length false)
  let kept := xs.length - count
  let chunk := count / 64
  let offset := count % 64
  let first := shiftPairRightFirst xs kept
  let low := shiftNearRightLow xs count
  let high := shiftWindowRightHigh xs count
  let lowWords := zeros.set chunk low
  let allocated := shiftFreshHeap s (zeros.map some)
  let middle := shiftFreshHeap s (lowWords.map some)
  have hmod : offset < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  have hkept : 0 < kept := by dsimp only [kept]; omega
  have hzlen : zeros.length = wordCount xs.length := by
    simp only [zeros, packedEncoded_length, List.length_replicate]
  have hzbound : zeros.length ≤ 9223372036854775807 := by
    rw [hzlen]
    unfold wordCount
    omega
  have hchunk : chunk < zeros.length := by
    rw [hzlen]
    dsimp only [chunk]
    unfold wordCount
    omega
  have hsource : (mutableGet 0 (int 1)).run allocated = (.ok (packedPrefix xs 0 64), allocated) := by
    have h := shiftFreshSource (encodeBits xs) (zeros.map some) 0
      (packedEncoded_lengthBound xs hn) (by rw [packedEncoded_length]; unfold wordCount; omega)
    have he : (encodeBits xs).getD 0 (u64 0) = packedPrefix xs 0 64 :=
      shiftNearEncodedGet xs 0 (by unfold wordCount; omega)
    simpa only [Nat.zero_add, Int.ofNat_one, he] using h
  have hg := shiftPairPrefixFirstRun xs kept 0 allocated hkept hsource
  have hs0 : getChunksId (int 1) = (int 1, int (0 : Nat)) := rfl
  have hs1 : getChunksId (int 1 + int kept - int 1) =
      (shiftPairPrefixChunk kept, int (shiftPairPrefixBit kept)) := by
    have he : int 1 + int kept - int 1 = int kept := by
      rw [packedInt_add, dequeIntSub]
      exact congrArg int (by omega)
    rw [he]
    exact shiftPairPrefixAddress kept hkept (by dsimp only [kept]; omega)
  have hd0 : getChunksId (int ((count + 1 : Nat) : Int)) =
      (int ((chunk + 1 : Nat) : Int), int offset) := scalar_chunks_nat count (by omega)
  have hdestEnd : int ((count + 1 : Nat) : Int) + int kept - int 1 = int xs.length := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    dsimp only [kept]
    omega
  have hlast := scalar_chunks_nat (xs.length - 1) (by omega)
  rw [show xs.length - 1 + 1 = xs.length by omega] at hlast
  have hr0 : (mutableGet 1 (int ((chunk + 1 : Nat) : Int))).run allocated =
      (.ok (u64 0), allocated) := by
    have h := shiftNearFreshRead s zeros chunk hzbound hchunk
    rw [shiftNearZerosGet] at h
    exact h
  have hw0 : (mutableSet 1 low (int ((chunk + 1 : Nat) : Int))).run allocated = (.ok (), middle) :=
    shiftNearFreshWrite s zeros chunk low hzbound hchunk
  have hf : ¬ (1 = (0 : Nat) ∧ int ((count + 1 : Nat) : Int) > int 1) := by
    intro h
    exact (by decide : (1 : Nat) ≠ 0) h.1
  by_cases hs : offset + kept ≤ 64
  · have hmin : min kept (64 - offset) = kept := Nat.min_eq_left (by omega)
    have heLow : low = copyPairPaste (u64 0) first offset kept := by
      change copyPairPaste (u64 0) first offset (min kept (64 - offset)) = _
      rw [hmin]
    have hd1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
        (int ((chunk + 1 : Nat) : Int), int ((offset + kept - 1 : Nat) : Int)) := by
      rw [hdestEnd, hlast]
      have hq : (xs.length - 1) / 64 = chunk := by dsimp only [chunk, offset, kept] at *; omega
      have hm : (xs.length - 1) % 64 = offset + kept - 1 := by dsimp only [chunk, offset, kept] at *; omega
      rw [hq, hm]
    have hr := copyPairOneRun 1 0 _ _ kept offset (int ((chunk + 1 : Nat) : Int))
      (int 1) (int (0 : Nat)) (shiftPairPrefixChunk kept) (int (shiftPairPrefixBit kept))
      allocated middle (u64 0) first hkept hs hf hd0 hd1 hs0 hs1 hg hr0 (by rw [← heLow]; exact hw0)
    exact hr.trans (by
      rw [shiftWindowRightWords, if_pos (show count % 64 + (xs.length - count) ≤ 64 from hs)])
  · have hcross : 64 < offset + kept := by omega
    have hmin : min kept (64 - offset) = 64 - offset := Nat.min_eq_right (by omega)
    have heLow : low = copyPairPaste (u64 0) first offset (64 - offset) := by
      change copyPairPaste (u64 0) first offset (min kept (64 - offset)) = _
      rw [hmin]
    have hchunk1 : chunk + 1 < zeros.length := by
      rw [hzlen]
      dsimp only [chunk, offset, kept] at *
      unfold wordCount
      omega
    have hdiff : int ((chunk + 1 + 1 : Nat) : Int) - int ((chunk + 1 : Nat) : Int) = int 1 := by
      rw [dequeIntSub]
      exact congrArg int (by omega)
    have hd1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
        (int ((chunk + 1 + 1 : Nat) : Int), int ((offset + kept - 64 - 1 : Nat) : Int)) := by
      rw [hdestEnd, hlast]
      have hq : (xs.length - 1) / 64 = chunk + 1 := by dsimp only [chunk, offset, kept] at *; omega
      have hm : (xs.length - 1) % 64 = offset + kept - 64 - 1 := by dsimp only [chunk, offset, kept] at *; omega
      rw [hq, hm]
    have hnext : ((if shiftPairPrefixChunk kept ≥ int 1 + int 1 then
        glueSrcBitChunks 0 (int 1 + int 1) (shiftPairPrefixChunk kept)
          (copyPairSourceMask (int 1) (shiftPairPrefixChunk kept) (int (0 : Nat))
            (int (shiftPairPrefixBit kept))) (int (0 : Nat)) else pure (u64 0)) : BitMutationM U64).run middle =
        (.ok (shiftPairRightNext xs kept), middle) := by
      by_cases hsmall : kept ≤ 64
      · simp only [shiftPairPrefixChunk, shiftPairRightNext, hsmall, ite_true,
          show ¬ int 1 ≥ int 1 + int 1 from by decide, ite_false, shape_run_pure]
      · have hread : (mutableGet 0 (int 2)).run middle =
            (.ok (packedPrefix xs 1 64), middle) := by
          have h := shiftFreshSource (encodeBits xs) (lowWords.map some) 1
            (packedEncoded_lengthBound xs hn) (by rw [packedEncoded_length]; unfold wordCount; dsimp only [kept] at hsmall; omega)
          have he := shiftNearEncodedGet xs 1
            (by unfold wordCount; dsimp only [kept] at hsmall; omega)
          simpa only [show int ((1 + 1 : Nat) : Int) = int 2 from rfl, he] using h
        exact shiftPairPrefixNextRun xs kept 0 middle hread
    have hr1 : (mutableGet 1 (int ((chunk + 1 + 1 : Nat) : Int))).run middle =
        (.ok (u64 0), middle) := by
      have h := shiftNearFreshRead s lowWords (chunk + 1)
        (by dsimp only [lowWords]; rw [List.length_set]; exact hzbound)
        (by dsimp only [lowWords]; rw [List.length_set]; exact hchunk1)
      have he : lowWords.getD (chunk + 1) (u64 0) = u64 0 := by
        rw [dequeWordGetSet zeros chunk (chunk + 1) low hchunk, if_neg (by omega), shiftNearZerosGet]
      rw [he] at h
      exact h
    have hw1 : (mutableSet 1 high (int ((chunk + 1 + 1 : Nat) : Int))).run middle =
        (.ok (), shiftFreshHeap s ((lowWords.set (chunk + 1) high).map some)) :=
      shiftNearFreshWrite s lowWords (chunk + 1) high
        (by dsimp only [lowWords]; rw [List.length_set]; exact hzbound)
        (by dsimp only [lowWords]; rw [List.length_set]; exact hchunk1)
    have hr := shiftNearTwoRun 1 0 _ _ (int kept) offset (offset + kept - 64)
      (int ((chunk + 1 : Nat) : Int)) (int ((chunk + 1 + 1 : Nat) : Int))
      (int 1) (int (0 : Nat)) (shiftPairPrefixChunk kept) (int (shiftPairPrefixBit kept))
      allocated middle _ (u64 0) (u64 0) first (shiftPairRightNext xs kept)
      (by omega) (by omega) (by dsimp only [kept] at *; omega)
      (fillPositiveLength kept hkept (by dsimp only [kept]; omega)) hf hdiff hd0 hd1 hs0 hs1 hg
      hr0 (by rw [← heLow]; exact hw0) hnext hr1 hw1
    exact hr.trans (by
      rw [shiftWindowRightWords, if_neg (show ¬ count % 64 + (xs.length - count) ≤ 64 from hs)])

/-- Right shifts with at most two destination boundary words execute correctly at every supported original length. -/
theorem shiftWindowRightCopy (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length)
    (hk : count % 64 + (xs.length - count) ≤ 128) :
    (copyChunks 1 (int ((count + 1 : Nat) : Int)) 0 (int 1)
      (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (shiftRightBits xs count)).map some)) := by
  exact (shiftWindowRightCopyWords xs count hn hc hk).trans (by rw [shiftWindowRightWordsEncode xs count hc hk])
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The two boundary-copy results needed when every partial destination copy occupies at most two words. -/
def shiftWindowCopyContract (xs : List Bool) : Prop :=
  ∀ count : Nat, count < xs.length → count % 64 + (xs.length - count) ≤ 128 →
    let s := initWords (encodeBits xs)
    let allocated := shiftFreshHeap s ((encodeBits (List.replicate xs.length false)).map some)
    (copyChunks 1 (int 1) 0 (int ((count + 1 : Nat) : Int))
      (int ((xs.length - count : Nat) : Int))).run allocated =
      (.ok (), shiftFreshHeap s ((encodeBits (shiftLeftBits xs count)).map some)) ∧
    (copyChunks 1 (int ((count + 1 : Nat) : Int)) 0 (int 1)
      (int ((xs.length - count : Nat) : Int))).run allocated =
      (.ok (), shiftFreshHeap s ((encodeBits (shiftRightBits xs count)).map some))

/-- Exact boundary copies lift through the public unsigned allocation and conversion wrappers. -/
theorem shiftWindowUnsignedRunsFromCopies (xs : List Bool) (i : U64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.toNat) (hi : i.val.toNat < xs.length)
    (hk : i.val.toNat % 64 + (xs.length - i.val.toNat) ≤ 128) (hcopy : shiftWindowCopyContract xs) :
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    let s := initWords (encodeBits xs)
    (Layer5.Layer2.shiftLeftUnsignedModel (vectorBits xs) i).run s =
      (.ok A, shiftFreshHeap s ((encodeBits (shiftLeftBits xs i.val.toNat)).map some)) ∧
    (Layer5.Layer2.shiftRightUnsignedModel (vectorBits xs) i).run s =
      (.ok A, shiftFreshHeap s ((encodeBits (shiftRightBits xs i.val.toNat)).map some)) := by
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  let count := i.val.toNat
  have hcast : int i.val = int count := congrArg int (shiftSingleUnsignedNat i).symm
  have hsum : int count + int 1 = int ((count + 1 : Nat) : Int) := by
    rw [packedInt_add]
    rfl
  have hdiff : int xs.length - int count = int ((xs.length - count : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    dsimp only [count]
    omega
  have hcmp : JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
    change i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
    rw [shiftFreshUnsignedLength xs.length hn, ← shiftSingleUnsignedNat i]
    omega
  have ha := shiftFreshZeroVector xs.length (by omega) hn s
  have hc := hcopy count hi hk
  constructor
  · apply shiftSingleLeftFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
      Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
      (vectorBits xs) A i s _ _ (shiftSingleUnsignedNonzero i hp) hcmp ha
    change (copyChunks 1 (int 1) 0 (int i.val + int 1) (int xs.length - int i.val)).run _ = _
    rw [hcast, hsum, hdiff]
    exact hc.1
  · apply shiftSingleRightFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
      Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
      (vectorBits xs) A i s _ _ (shiftSingleUnsignedNonzero i hp) hcmp ha
    change (copyChunks 1 (int i.val + int 1) 0 (int 1) (int xs.length - int i.val)).run _ = _
    rw [hcast, hsum, hdiff]
    exact hc.2

/-- Native signed dispatch retains the appropriate exact left/right encoding, including negative counts. -/
theorem shiftWindowSignedRunsFromCopies (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.natAbs) (hi : i.val.natAbs < xs.length)
    (hk : i.val.natAbs % 64 + (xs.length - i.val.natAbs) ≤ 128) (hcopy : shiftWindowCopyContract xs) :
    let B := vectorBits xs
    let s := initWords (encodeBits xs)
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    let left := if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs
    let right := if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs
    (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel B i).run s =
        (.ok A, shiftFreshHeap s ((encodeBits left).map some)) ∧
    (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel B i).run s =
        (.ok A, shiftFreshHeap s ((encodeBits right).map some)) := by
  dsimp only
  by_cases hs : 0 ≤ i.val
  · have hmag := shiftSingleNonnegativeMagnitude i hs
    have h := shiftWindowUnsignedRunsFromCopies xs (JuliaLean.base.int.unsigned i) hn
      (by rw [hmag]; exact hp) (by rw [hmag]; exact hi) (by rw [hmag]; exact hk) hcopy
    rw [hmag] at h
    have hcond : i ≥ int 0 := hs
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq, hcond, hs, ite_true]
    exact h
  · have hmag := shiftSingleNegativeMagnitude i hs
    have h := shiftWindowUnsignedRunsFromCopies xs (JuliaLean.base.int.unsigned (-i)) hn
      (by rw [hmag]; exact hp) (by rw [hmag]; exact hi) (by rw [hmag]; exact hk) hcopy
    rw [hmag] at h
    have hcond : ¬ i ≥ int 0 := hs
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq, hcond, hs, ite_false,
      Layer5.Layer2.shiftLeftSignedArgModel, Layer5.Layer2.shiftRightSignedArgModel]
    exact ⟨h.2, h.1⟩

/-- Boundary-copy correctness gives exact logical shifts and packed invariants at arbitrary original size. -/
theorem shiftWindowSignedCorrectFromCopies (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.natAbs) (hi : i.val.natAbs < xs.length)
    (hk : i.val.natAbs % 64 + (xs.length - i.val.natAbs) ≤ 128) (hcopy : shiftWindowCopyContract xs) :
    ∃ A leftState rightState,
      (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, leftState) ∧
      (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, rightState) ∧
      bitValues leftState A = (if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs) ∧
      bitValues rightState A = (if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs) ∧
      Layer5.Layer2.PackedInvariant leftState A ∧ Layer5.Layer2.PackedInvariant rightState A := by
  let left := if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs
  let right := if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  have hl : left.length = xs.length := by
    unfold left
    split <;> simp only [shiftSingleLeftLength, shiftSingleRightLength]
  have hr : right.length = xs.length := by
    unfold right
    split <;> simp only [shiftSingleLeftLength, shiftSingleRightLength]
  have hol := shiftFreshObservations s left A (by rw [hl]; exact hn) rfl
    (by change int xs.length = int left.length; rw [hl])
  have hor := shiftFreshObservations s right A (by rw [hr]; exact hn) rfl
    (by change int xs.length = int right.length; rw [hr])
  have hrun := shiftWindowSignedRunsFromCopies xs i hn hp hi hk hcopy
  exact ⟨A, shiftFreshHeap s ((encodeBits left).map some), shiftFreshHeap s ((encodeBits right).map some),
    hrun.1, hrun.2, hol.1, hor.1, hol.2, hor.2⟩

/-- The boundary-only shift assertion follows from boundary copies, with zero and oversized counts included. -/
theorem BitarraysShift_windowFromCopies (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807) (hwindow : i.val.natAbs % 64 + (xs.length - i.val.natAbs) ≤ 128)
    (hcopy : shiftWindowCopyContract xs) : Layer5.Layer2.ShiftAgrees xs i := by
  by_cases hs : xs.length ≤ 128
  · exact BitarraysShift_twoChunks xs i hs
  · by_cases hl : xs.length ≤ i.val.natAbs
    · exact BitarraysShift_oversized xs i hn hl
    · obtain ⟨A, leftState, rightState, hrL, hrR, hvL, hvR, _, _⟩ :=
        shiftWindowSignedCorrectFromCopies xs i hn (by omega) (by omega) (by omega) hcopy
      unfold Layer5.Layer2.ShiftAgrees
      dsimp only
      rw [hrL, hrR]
      exact ⟨hvL, hvR⟩
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The second boundary write is the high output word whenever at most two words survive. -/
theorem shiftWindowLeftHigh (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hk : xs.length - count ≤ 128) :
    copyPairPaste (u64 0) (copyPairSlice xs (count + 64)) 0 (xs.length - count - 64) =
      packedPrefix (shiftLeftBits xs count) 1 64 := by
  apply packedBit_ext
  intro bit hb
  rw [copyPairPasteBit _ _ 0 _ bit (by omega) hb, packedWord_bit (shiftLeftBits xs count) 1 bit hb]
  simp only [Nat.zero_le, Nat.zero_add, Nat.one_mul, Nat.sub_zero, true_and]
  rw [shiftSingleLeftGet xs count (64 + bit) hc]
  by_cases hi : 64 + bit < xs.length - count
  · rw [if_pos hi, if_pos (by omega), copyPairSliceBit xs (count + 64) bit hb]
    congr 1
    omega
  · rw [if_neg hi, if_neg (by omega), packedBit_zero]

/-- All output words after the two retained boundary words are zero. -/
theorem shiftWindowLeftHighZero (xs : List Bool) (count chunk : Nat)
    (hc : count < xs.length) (hk : xs.length - count ≤ 128) (hp : 2 ≤ chunk) :
    packedPrefix (shiftLeftBits xs count) chunk 64 = u64 0 := by
  apply packedBit_ext
  intro bit hb
  rw [packedWord_bit _ chunk bit hb, packedBit_zero, shiftSingleLeftGet xs count _ hc,
    if_neg (by omega)]

/-- Two boundary writes give the exact logical left-shift encoding at arbitrary original length. -/
theorem shiftWindowLeftEncoding (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hp : 64 < xs.length - count) (hk : xs.length - count ≤ 128) :
    ((List.replicate (wordCount xs.length) (u64 0)).set 0
      (copyPairPaste (u64 0) (copyPairSlice xs count) 0 64)).set 1
      (copyPairPaste (u64 0) (copyPairSlice xs (count + 64)) 0 (xs.length - count - 64)) =
      encodeBits (shiftLeftBits xs count) := by
  have hw : 1 < wordCount xs.length := by unfold wordCount; omega
  have hlow := shiftPairLeftLow xs count hc
  rw [Nat.min_eq_right (by omega)] at hlow
  have hhigh := shiftWindowLeftHigh xs count hc hk
  apply List.ext_getElem
  · simp only [List.length_set, List.length_replicate, packedEncoded_length, shiftSingleLeftLength]
  · intro chunk hj hj'
    have hb : chunk < wordCount xs.length := by
      simpa only [List.length_set, List.length_replicate] using hj
    rw [List.getElem_eq_getD (fallback := u64 0), List.getElem_eq_getD (fallback := u64 0),
      dequeWordGetSet _ 1 chunk _ (by simp only [List.length_set, List.length_replicate]; exact hw),
      shiftNearLeftEncodedGet _ chunk (by rw [shiftSingleLeftLength]; exact hb)]
    by_cases h1 : chunk = 1
    · subst chunk
      rw [if_pos rfl]
      exact hhigh
    · rw [if_neg (by omega), dequeWordGetSet _ 0 chunk _
        (by rw [List.length_replicate]; omega)]
      by_cases hz : chunk = 0
      · subst chunk
        rw [if_pos rfl]
        exact hlow
      · rw [if_neg (by omega), shiftWindowLeftHighZero xs count chunk hc hk (by omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hb, ite_true, Option.getD_some]

/-- The same two boundary writes in the allocator's optional-slot representation. -/
theorem shiftWindowLeftSlots (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hp : 64 < xs.length - count) (hk : xs.length - count ≤ 128) :
    (((encodeBits (List.replicate xs.length false)).map some).set 0
      (some (copyPairPaste (u64 0) (copyPairSlice xs count) 0 64))).set 1
      (some (copyPairPaste (u64 0) (copyPairSlice xs (count + 64)) 0 (xs.length - count - 64))) =
      (encodeBits (shiftLeftBits xs count)).map some := by
  rw [fillFalseEncoding, ← List.map_set, ← List.map_set, shiftWindowLeftEncoding xs count hc hp hk]
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The next gather in a two-boundary suffix copy returns the following logical window. -/
theorem shiftWindowNextGatherRun (xs : List Bool) (source chunks : Nat) (s : State)
    (hn : xs.length ≤ 9223372036854775807) (hs : source < xs.length)
    (hp : 64 < xs.length - source)
    (hr : ∀ chunk, chunk < wordCount xs.length →
      (mutableGet chunks (int ((chunk + 1 : Nat) : Int))).run s = (.ok (packedPrefix xs chunk 64), s)) :
    ((if int (((xs.length - 1) / 64 + 1 : Nat) : Int) ≥ int ((source / 64 + 1 : Nat) : Int) + int 1 then
      glueSrcBitChunks chunks (int ((source / 64 + 1 : Nat) : Int) + int 1)
        (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
        (copyPairSourceMask (int ((source / 64 + 1 : Nat) : Int))
          (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
          (int ((source % 64 : Nat) : Int)) (int (((xs.length - 1) % 64 : Nat) : Int)))
        (int ((source % 64 : Nat) : Int)) else pure (u64 0)) : BitMutationM U64).run s =
      (.ok (copyPairSlice xs (source + 64)), s) := by
  have hplus : int ((source / 64 + 1 : Nat) : Int) + int 1 = int ((source / 64 + 2 : Nat) : Int) := by
    rw [packedInt_add]
    apply congrArg int
    omega
  have hge : int (((xs.length - 1) / 64 + 1 : Nat) : Int) ≥ int ((source / 64 + 2 : Nat) : Int) := by
    change (int ((source / 64 + 2 : Nat) : Int)).val ≤ (int (((xs.length - 1) / 64 + 1 : Nat) : Int)).val
    rw [packedInt_val (source / 64 + 2) (by omega), packedInt_val ((xs.length - 1) / 64 + 1) (by omega)]
    omega
  rw [hplus, if_pos hge, shiftWindowSourceMask xs source hn hs hp]
  have h := shiftWindowHighGatherRun xs (source + 64) chunks s hn (by omega) hr
  simpa only [show (source + 64) / 64 + 1 = source / 64 + 2 by omega,
    show (source + 64) % 64 = source % 64 by omega] using h

/-- A left shift retaining between 65 and 128 bits executes exactly two initialized boundary writes. -/
theorem shiftWindowLeftCopyLong (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length)
    (hp : 64 < xs.length - count) (hk : xs.length - count ≤ 128) :
    (copyChunks 1 (int 1) 0 (int ((count + 1 : Nat) : Int))
      (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs))
        ((((encodeBits (List.replicate xs.length false)).set 0
          (copyPairPaste (u64 0) (copyPairSlice xs count) 0 64)).set 1
          (copyPairPaste (u64 0) (copyPairSlice xs (count + 64)) 0 (xs.length - count - 64))).map some)) := by
  let s := initWords (encodeBits xs)
  let zeros := encodeBits (List.replicate xs.length false)
  let kept := xs.length - count
  let low := copyPairPaste (u64 0) (copyPairSlice xs count) 0 64
  let high := copyPairPaste (u64 0) (copyPairSlice xs (count + 64)) 0 (kept - 64)
  let lowWords := zeros.set 0 low
  let allocated := shiftFreshHeap s (zeros.map some)
  let middle := shiftFreshHeap s (lowWords.map some)
  have hzlen : zeros.length = wordCount xs.length := by
    simp only [zeros, packedEncoded_length, List.length_replicate]
  have hzbound : zeros.length ≤ 9223372036854775807 := by
    rw [hzlen]
    unfold wordCount
    omega
  have htwo : 1 < zeros.length := by rw [hzlen]; unfold wordCount; omega
  have hrs : ∀ slots : List (Option U64), ∀ chunk, chunk < wordCount xs.length →
      (mutableGet 0 (int ((chunk + 1 : Nat) : Int))).run (shiftFreshHeap s slots) =
        (.ok (packedPrefix xs chunk 64), shiftFreshHeap s slots) := by
    intro slots chunk hchunk
    have h := shiftFreshSource (encodeBits xs) slots chunk (packedEncoded_lengthBound xs hn)
      (by rw [packedEncoded_length]; exact hchunk)
    rw [shiftNearLeftEncodedGet xs chunk hchunk] at h
    exact h
  have hg : (glueSrcBitChunks 0 (int ((count / 64 + 1 : Nat) : Int))
      (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
      (copyPairSourceMask (int ((count / 64 + 1 : Nat) : Int))
        (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
        (int ((count % 64 : Nat) : Int)) (int (((xs.length - 1) % 64 : Nat) : Int)))
      (int ((count % 64 : Nat) : Int))).run allocated = (.ok (copyPairSlice xs count), allocated) := by
    rw [shiftWindowSourceMask xs count hn hc hp]
    exact shiftWindowHighGatherRun xs count 0 allocated hn hc (hrs (zeros.map some))
  have hnext := shiftWindowNextGatherRun xs count 0 middle hn hc hp (hrs (lowWords.map some))
  have hr0 : (mutableGet 1 (int 1)).run allocated = (.ok (u64 0), allocated) := by
    have h := shiftNearFreshRead s zeros 0 hzbound (by omega)
    rw [shiftNearZerosGet] at h
    exact h
  have hw0 : (mutableSet 1 low (int 1)).run allocated = (.ok (), middle) :=
    shiftNearFreshWrite s zeros 0 low hzbound (by omega)
  have hr1 : (mutableGet 1 (int 2)).run middle = (.ok (u64 0), middle) := by
    have h := shiftNearFreshRead s lowWords 1 (by rw [List.length_set]; exact hzbound)
      (by rw [List.length_set]; exact htwo)
    have he : lowWords.getD 1 (u64 0) = u64 0 := by
      change (zeros.set 0 low).getD 1 (u64 0) = _
      rw [dequeWordGetSet zeros 0 1 low (by omega), if_neg (by decide)]
      exact shiftNearZerosGet xs.length 1
    rw [he] at h
    exact h
  have hw1 := shiftNearFreshWrite s lowWords 1 high
    (by rw [List.length_set]; exact hzbound) (by rw [List.length_set]; exact htwo)
  have hendS : int ((count + 1 : Nat) : Int) + int kept - int 1 = int xs.length := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    dsimp only [kept]
    omega
  have hendD : int 1 + int kept - int 1 = int kept := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    omega
  have hs0 := scalar_chunks_nat count (by omega)
  have hs1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
      (int (((xs.length - 1) / 64 + 1 : Nat) : Int), int (((xs.length - 1) % 64 : Nat) : Int)) := by
    rw [hendS]
    have h := scalar_chunks_nat (xs.length - 1) (by omega)
    simpa only [show xs.length - 1 + 1 = xs.length by omega] using h
  have hd1 : getChunksId (int 1 + int kept - int 1) =
      (int 2, int ((kept - 64 - 1 : Nat) : Int)) := by
    rw [hendD]
    simpa only [Nat.sub_sub] using copyPairFinalAddress kept hp hk
  apply copyPairTwoRun 1 0 _ _ (int kept) 0 (kept - 64)
    (int ((count / 64 + 1 : Nat) : Int)) (int ((count % 64 : Nat) : Int))
    (int (((xs.length - 1) / 64 + 1 : Nat) : Int)) (int (((xs.length - 1) % 64 : Nat) : Int))
    allocated middle _ (u64 0) (u64 0) (copyPairSlice xs count) (copyPairSlice xs (count + 64))
    (by decide) (by dsimp only [kept]; omega) (by dsimp only [kept]; omega)
    (fillPositiveLength kept (by omega) (by omega))
    (by intro h; exact (by decide : (1 : Nat) ≠ 0) h.1) rfl hd1 hs0 hs1 hg hr0 hw0 hnext hr1
  rw [copyPairCarryZero]
  exact hw1

/-- Every partial left shift retaining at most 128 source bits has an exact packed boundary-copy result. -/
theorem shiftWindowLeftCopy (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length)
    (hk : xs.length - count ≤ 128) :
    (copyChunks 1 (int 1) 0 (int ((count + 1 : Nat) : Int))
      (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits (shiftLeftBits xs count)).map some)) := by
  by_cases hp : xs.length - count ≤ 64
  · exact shiftNearLeftCopy xs count hn hc hp
  · have h := shiftWindowLeftCopyLong xs count hn hc (by omega) hk
    have he : ((encodeBits (List.replicate xs.length false)).set 0
          (copyPairPaste (u64 0) (copyPairSlice xs count) 0 64)).set 1
          (copyPairPaste (u64 0) (copyPairSlice xs (count + 64)) 0 (xs.length - count - 64)) =
        encodeBits (shiftLeftBits xs count) := by
      rw [fillFalseEncoding]
      exact shiftWindowLeftEncoding xs count hc (by omega) hk
    rw [he] at h
    exact h
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1

open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Both concrete public boundary copies satisfy the two-boundary contract at every native original length. -/
theorem shiftWindowCopiesCorrect (xs : List Bool) (hn : xs.length ≤ 9223372036854775807) :
    shiftWindowCopyContract xs := by
  intro count hc hk
  exact ⟨shiftWindowLeftCopy xs count hn hc (by omega), shiftWindowRightCopy xs count hn hc hk⟩

/-- A signed partial shift using only two boundary writes has exact logical results and packed padding. -/
theorem shiftWindowSignedCorrect (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.natAbs) (hi : i.val.natAbs < xs.length)
    (hk : i.val.natAbs % 64 + (xs.length - i.val.natAbs) ≤ 128) :
    ∃ A leftState rightState,
      (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, leftState) ∧
      (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, rightState) ∧
      bitValues leftState A = (if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs) ∧
      bitValues rightState A = (if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs) ∧
      Layer5.Layer2.PackedInvariant leftState A ∧ Layer5.Layer2.PackedInvariant rightState A :=
  shiftWindowSignedCorrectFromCopies xs i hn hp hi hk (shiftWindowCopiesCorrect xs hn)

/-- The exact assertion holds whenever each destination copy uses at most two boundary words. -/
theorem BitarraysShift_boundaryWindow (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807) (hwindow : i.val.natAbs % 64 + (xs.length - i.val.natAbs) ≤ 128) :
    Layer5.Layer2.ShiftAgrees xs i :=
  BitarraysShift_windowFromCopies xs i hn hwindow (shiftWindowCopiesCorrect xs hn)

/-- A single assertion combines two-word inputs, arbitrary-length zero shifts, and boundary-only copies. -/
theorem BitarraysShift_boundaryCases (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hc : xs.length ≤ 128 ∨ i = int 0 ∨ i.val.natAbs % 64 + (xs.length - i.val.natAbs) ≤ 128) :
    Layer5.Layer2.ShiftAgrees xs i := by
  rcases hc with hsmall | hzero | hwindow
  · exact BitarraysShift_twoChunks xs i hsmall
  · exact BitarraysShift_zeroAt xs i hn hzero
  · exact BitarraysShift_boundaryWindow xs i hn hwindow
end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group1
open JuliaLean JuliaLean.C JuliaLean.base.array JuliaLean.base.bitarray JuliaLean.base.int
open JuliaLean.Proofs.base.bitarray JuliaLean.Derived.Topic2.Group4
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- This three-destination-word shift reads both source words. -/
theorem shift129CopyFromZeros (s : State)
    (hs : (mutableGet 0 (int 1)).run s = (.ok (u64 0), s))
    (hs2 : (mutableGet 0 (int 2)).run s = (.ok (u64 0), s))
    (hd0 : (mutableGet 1 (int 1)).run s = (.ok (u64 0), s))
    (hd2 : (mutableGet 1 (int 3)).run s = (.ok (u64 0), s))
    (hw0 : (mutableSet 1 (u64 0) (int 1)).run s = (.ok (), s))
    (hw1 : (mutableSet 1 (u64 0) (int 2)).run s = (.ok (), s))
    (hw2 : (mutableSet 1 (u64 0) (int 3)).run s = (.ok (), s)) :
    (copyChunks 1 (int 2) 0 (int 1) (int 128)).run s = (.ok (), s) := by
  have hg : (glueSrcBitChunks 0 (int 1) (int 2) u64Max (int 0)).run s = (.ok (u64 0), s) := by
    simp only [glueSrcBitChunks, shape_run_bind, hs,
      show ¬ int 0 > int 0 from by decide, and_false, ite_false, shape_run_pure]
    rfl
  have hg2 : (glueSrcBitChunks 0 (int 2) (int 2) u64Max (int 0)).run s = (.ok (u64 0), s) := by
    simp only [glueSrcBitChunks, shape_run_bind, hs2,
      show ¬ int 0 > int 0 from by decide, and_false, ite_false, shape_run_pure]
    rfl
  simp only [copyChunks,
    show (int 128 == int 0) = false from rfl, Bool.false_eq_true, ite_false,
    show ¬ (1 = (0 : Nat) ∧ int 2 > int 1) from by omega, dite_false,
    show getChunksId (int 2) = (int 1, int 1) from rfl,
    show int 2 + int 128 - int 1 = int 129 from rfl,
    show getChunksId (int 129) = (int 3, int 0) from rfl,
    show getChunksId (int 1) = (int 1, int 0) from rfl,
    show int 1 + int 128 - int 1 = int 128 from rfl,
    show getChunksId (int 128) = (int 2, int 63) from rfl,
    show int 3 - int 1 = int 2 from rfl,
    show int 2 - int 1 = int 1 from rfl,
    show (int 2 == int 0) = false from rfl,
    show (int 1 == int 0) = false from rfl,
    show shl_int u64Max (int 0) = u64Max from rfl,
    show intRange (int 1) (int 1) = [int 1] from rfl,
    shape_run_bind, hg, hd0,
    show or_int (and_int (u64 0) (not_int (shl_int u64Max (int 1))))
      (and_int (shl_int (u64 0) (int 1)) (not_int (not_int (shl_int u64Max (int 1))))) = u64 0 from rfl,
    hw0, List.forIn_cons, List.forIn_nil,
    show int 1 + int 1 = int 2 from rfl,
    show int 64 - int 1 = int 63 from rfl,
    show or_int (lshr_int (u64 0) (int 63)) (shl_int (u64 0) (int 1)) = u64 0 from rfl,
    hg2, hw1, shape_run_pure,
    show ¬ int 2 ≥ int 1 + int 2 from by decide,
    hd2,
    show or_int (and_int (u64 0) (shl_int u64Max (int 0 + int 1)))
      (and_int (u64 0) (not_int (shl_int u64Max (int 0 + int 1)))) = u64 0 from rfl,
    hw2]

/-- The diagnostic input has exactly 129 logical bits. -/
theorem shift129WitnessLength : rangeEmptyDiagnosticBits.length = 129 := by decide

/-- Signed right shift carries the true bit from index 65 to index 66. -/
theorem shift129RightMiddleBit :
    (match (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel
      (vectorBits rangeEmptyDiagnosticBits) (int 1)).run (initWords (encodeBits rangeEmptyDiagnosticBits)) with
    | (.ok B, s) => bitAt s B 65
    | (.error _, _) => false) = true := by
  rw [rangeEmptyDiagnosticEncoding]
  unfold bitVectorShiftRightSigned Layer5.Layer2.shiftRightUnsignedModel bitVectorShiftRightUnsigned
  simp only [copyChunks]
  decide

/-- The logical right shift of the same input preserves that bit at index 66. -/
theorem shift129ExpectedRightMiddleBit :
    (shiftRightBits rangeEmptyDiagnosticBits 1).getD 65 false = true := by decide

/-- Any failure of the signed-shift assertion requires at least 129 logical bits. -/
theorem shiftFailureRequires129 (xs : List Bool) (i : I64)
    (hfailure : ¬ Layer5.Layer2.ShiftAgrees xs i) : 129 ≤ xs.length := by
  by_cases hsmall : xs.length ≤ 128
  · exact False.elim (hfailure (BitarraysShift_twoChunks xs i hsmall))
  · omega

end JuliaLean.Derived.Topic3.Group1
end JuliaLean.Proofs.base.bitarray

namespace JuliaLean.Proofs.base.bitarray

open JuliaLean JuliaLean.Registry JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
namespace JuliaLean.Derived.Topic3.Group2

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Derived.Topic2.Group4

set_option maxRecDepth 4096

/-- Ordinary empty BitVectors and shift zero give the public DivideError. -/
theorem BitarraysCircshiftEmpty_refuted :
    ¬ JuliaLean.Proofs.base.bitarray.Layer2.CircshiftEmptyAgrees := by
  intro h
  have hx := h (int 0)
  change (Except.error .divide : Except Error BitVector) = .ok (vectorBits []) ∧ _ at hx
  cases hx.1
end JuliaLean.Derived.Topic3.Group2
end JuliaLean.Proofs.base.bitarray



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray

open JuliaLean.Registry
namespace NativeShiftContract

open JuliaLean JuliaLean.base.bitarray JuliaLean.base.bitarray.Models1Group15
namespace Model
export JuliaLean.base.bitarray.Models1Group16.NativeShift
  (leftUnsigned rightUnsigned leftSigned rightSigned arithmeticRight)
end Model

def HasBits (state : ObjectState) (target : Ref 1) (bits : List Bool) : Prop :=
  ∃ array : BitVector, state.objects[target.identity]? = some ⟨1, array⟩ ∧
    array.len.val = (bits.length : Int) ∧
    ∀ (index : Nat) (hi : index < bits.length),
      ((getIndex array (int ((index : Int) + 1))).run state.memory).1 =
        .ok (bits[index]'hi)

def leftBits (bits : List Bool) (count : Nat) : List Bool :=
  (List.range bits.length).map (fun index => bits.getD (index + count) false)

def rightBits (bits : List Bool) (count : Nat) : List Bool :=
  (List.range bits.length).map (fun index =>
    if count ≤ index then bits.getD (index - count) false else false)

def SuccessfulValues (action : ObjectM (Ref 1)) (before : ObjectState)
    (source : Ref 1) (old expected : List Bool) : Prop :=
  ∀ result, (action.run before).1 = .ok result →
    HasBits (action.run before).2 result expected ∧
    HasBits (action.run before).2 source old ∧ result ≠ source

def UnsignedValues : Prop :=
  ∀ (runtime : AllocationData) (before : ObjectState) (source : Ref 1)
    (bits : List Bool) (count : U64),
    HasBits before source bits →
    SuccessfulValues (Model.leftUnsigned runtime source count) before source bits
      (leftBits bits count.val.toNat) ∧
    SuccessfulValues (Model.rightUnsigned runtime source count) before source bits
      (rightBits bits count.val.toNat) ∧
    SuccessfulValues (Model.arithmeticRight runtime source (.inr count)) before source bits
      (rightBits bits count.val.toNat)

def SignedValues : Prop :=
  ∀ (runtime : AllocationData) (before : ObjectState) (source : Ref 1)
    (bits : List Bool) (count : I64),
    HasBits before source bits →
    SuccessfulValues (Model.leftSigned runtime source count) before source bits
      (if 0 ≤ count.val then leftBits bits count.val.toNat
        else rightBits bits (-count.val).toNat) ∧
    SuccessfulValues (Model.rightSigned runtime source count) before source bits
      (if 0 ≤ count.val then rightBits bits count.val.toNat
        else leftBits bits (-count.val).toNat) ∧
    SuccessfulValues (Model.arithmeticRight runtime source (.inl count)) before source bits
      (if 0 ≤ count.val then rightBits bits count.val.toNat
        else leftBits bits (-count.val).toNat)

def Values : Prop := UnsignedValues ∧ SignedValues

end NativeShiftContract

namespace NativeShiftContract

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.Models1Group15 (ObjectContains)
open JuliaLean.Derived.Topic2.Group4 (packedBit packedBit_zero)

def UnsignedValuesReasonable : Prop :=
  ∀ (runtime : AllocationData) (before : ObjectState) (source : Ref 1)
    (bits : List Bool) (count : U64),
    RuntimeInput runtime → ObjectInput before → ReferenceInput source →
    ReasonableInt (bits.length : Int) → ReasonableJInt count →
    HasBits before source bits →
    SuccessfulValues (Model.leftUnsigned runtime source count) before source bits
      (leftBits bits count.val.toNat) ∧
    SuccessfulValues (Model.rightUnsigned runtime source count) before source bits
      (rightBits bits count.val.toNat) ∧
    SuccessfulValues (Model.arithmeticRight runtime source (.inr count)) before source bits
      (rightBits bits count.val.toNat)

def SignedValuesReasonable : Prop :=
  ∀ (runtime : AllocationData) (before : ObjectState) (source : Ref 1)
    (bits : List Bool) (count : I64),
    RuntimeInput runtime → ObjectInput before → ReferenceInput source →
    ReasonableInt (bits.length : Int) → ReasonableJInt count →
    HasBits before source bits →
    SuccessfulValues (Model.leftSigned runtime source count) before source bits
      (if 0 ≤ count.val then leftBits bits count.val.toNat
        else rightBits bits (-count.val).toNat) ∧
    SuccessfulValues (Model.rightSigned runtime source count) before source bits
      (if 0 ≤ count.val then rightBits bits count.val.toNat
        else leftBits bits (-count.val).toNat) ∧
    SuccessfulValues (Model.arithmeticRight runtime source (.inl count)) before source bits
      (if 0 ≤ count.val then rightBits bits count.val.toNat
        else leftBits bits (-count.val).toNat)

def ValuesReasonable : Prop := UnsignedValuesReasonable ∧ SignedValuesReasonable

theorem ValuesReasonable_weaken : Values → ValuesReasonable := by
  intro h
  apply And.intro
  · intro runtime before source bits count _ _ _ _ _ hbits
    apply h.1 runtime before source bits count hbits
  · intro runtime before source bits count _ _ _ _ _ hbits
    apply h.2 runtime before source bits count hbits

open JuliaLean.Derived.Topic3.Group1

theorem signedValuesOfUnsigned (h : UnsignedValues) : SignedValues := by
  intro runtime before source bits count hbits
  by_cases hp : 0 ≤ count.val
  · have hu := h runtime before source bits (JuliaLean.base.int.unsigned count) hbits
    have hm : count.val.natAbs = count.val.toNat := by
      have hi := Int.natAbs_of_nonneg hp
      omega
    rw [shiftSingleNonnegativeMagnitude count hp, hm] at hu
    have hcmp : count ≥ int 0 := hp
    simpa only [Model.leftSigned, Model.rightSigned, Model.arithmeticRight,
      hp, hcmp, ite_true] using hu
  · have hu := h runtime before source bits (JuliaLean.base.int.unsigned (-count)) hbits
    rw [shiftSingleNegativeMagnitude count hp] at hu
    have hm : count.val.natAbs = (-count.val).toNat := by
      have hi := Int.ofNat_natAbs_of_nonpos (show count.val ≤ 0 by omega)
      omega
    rw [hm] at hu
    have hcmp : ¬ count ≥ int 0 := hp
    simpa only [Model.leftSigned, Model.rightSigned, Model.arithmeticRight,
      hp, hcmp, ite_false] using And.intro hu.2.1 (And.intro hu.1 hu.1)

open JuliaLean.base.array JuliaLean.Proofs.base.array in
open JuliaLean.Proofs.base.bitarray.Models1Group15 _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem shiftGetterFrame (before after : MutableMemory U64) (B : BitVector) (i : I64)
    (ha : after.arrays[B.chunks]? = before.arrays[B.chunks]?)
    (hm : ∀ h, before.arrays[B.chunks]? = some h →
      after.memories[h.reference.1]? = before.memories[h.reference.1]?) :
    ((getIndex B i).run after).1 = ((getIndex B i).run before).1 := by
  unfold getIndex bitArrayGetIndex
  simp only [stateExcept_bind]
  rw [sp_nativeBounds_run B i after, sp_nativeBounds_run B i before]
  by_cases hb : ScalarIndexAccepted B i
  · simp only [hb, ite_true]
    rcases haddr : getChunksId i with ⟨chunk, bit⟩
    have hg : (mutableGet B.chunks chunk).run after =
        (((mutableGet B.chunks chunk).run before).1, after) := by
      simp only [sp_mutableGet_run, ha, Prod.fst]
      cases hh : before.arrays[B.chunks]? with
      | none => rfl
      | some header => dsimp only; rw [hm header hh]
    simp only [unsafeBitGetIndex, haddr, stateExcept_bind, hg]
    rcases (mutableGet B.chunks chunk).run before with ⟨result, out⟩
    cases result <;> rfl
  · simp only [hb, Bool.false_eq_true, ite_false]

open JuliaLean.base.array in
private theorem nativeShiftSourceFrame (before after : ObjectState) (source : Ref 1)
    (bits : List Bool) (hbits : HasBits before source bits)
    (hsource : after.objects[source.identity]? = before.objects[source.identity]?)
    (hheap : ∀ B : BitVector, before.objects[source.identity]? = some ⟨1, B⟩ →
      after.memory.arrays[B.chunks]? = before.memory.arrays[B.chunks]? ∧
      ∀ h, before.memory.arrays[B.chunks]? = some h →
        after.memory.memories[h.reference.1]? = before.memory.memories[h.reference.1]?) :
    HasBits after source bits := by
  obtain ⟨B, hB, hlen, hread⟩ := hbits
  obtain ⟨ha, hm⟩ := hheap B hB
  refine ⟨B, hsource.trans hB, hlen, ?_⟩
  intro i hi
  rw [shiftGetterFrame before.memory after.memory B _ ha hm]
  exact hread i hi

open JuliaLean.base.array JuliaLean.Proofs.base.array in
open JuliaLean.Proofs.base.bitarray.Models1Group15 _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem nativeShiftReadBacking (s : MutableMemory U64) (B : BitVector)
    (i : I64) (b : Bool) (h : ((getIndex B i).run s).1 = .ok b) :
    ∃ header slots, s.arrays[B.chunks]? = some header ∧
      s.memories[header.reference.1]? = some slots := by
  unfold getIndex bitArrayGetIndex at h
  simp only [stateExcept_bind] at h
  rw [sp_nativeBounds_run B i s] at h
  by_cases hbounds : ScalarIndexAccepted B i = true
  · simp only [hbounds, ite_true] at h
    rcases hindex : getChunksId i with ⟨chunk, bit⟩
    simp only [unsafeBitGetIndex, hindex, stateExcept_bind, sp_mutableGet_run] at h
    cases ha : s.arrays[B.chunks]? with
    | none => simp [ha] at h
    | some header =>
      cases hm : s.memories[header.reference.1]? with
      | none => simp [ha, hm] at h
      | some slots => exact ⟨header, slots, rfl, hm⟩
  · simp [hbounds] at h

open JuliaLean.base.array JuliaLean.Derived.Topic3.Group1 in
private theorem nativeShiftFreshSource (before : ObjectState) (source : Ref 1)
    (fresh : BitVector) (slots : List (Option U64)) (bits : List Bool)
    (hbits : HasBits before source bits) :
    HasBits ⟨shiftFreshHeap before.memory slots, before.objects ++ [⟨1, fresh⟩]⟩
      source bits := by
  obtain ⟨B, hB, hlen, hread⟩ := hbits
  have hsource := (List.getElem?_eq_some_iff.mp hB).choose
  refine ⟨B, ?_, hlen, ?_⟩
  · rw [List.getElem?_append_left hsource, hB]
  · intro i hi
    let index := int ((i : Int) + 1)
    obtain ⟨header, cells, ha, hm⟩ :=
      nativeShiftReadBacking before.memory B index _ (hread i hi)
    have harray := (List.getElem?_eq_some_iff.mp ha).choose
    have hmemory := (List.getElem?_eq_some_iff.mp hm).choose
    rw [shiftGetterFrame before.memory (shiftFreshHeap before.memory slots) B index
      (List.getElem?_append_left harray) (by
        intro other hother
        have he := Option.some.inj (hother.symm.trans ha)
        subst other
        exact List.getElem?_append_left hmemory)]
    exact hread i hi

open JuliaLean.base.array _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem nativeShiftFreshRead (before : State) (slots : List (Option U64))
    (chunks : Nat) (index : I64) (word : U64)
    (hread : (mutableGet chunks index).run before = (.ok word, before)) :
    (mutableGet chunks index).run (shiftFreshHeap before slots) =
      (.ok word, shiftFreshHeap before slots) := by
  rw [sp_mutableGet_run] at hread ⊢
  cases ha : before.arrays[chunks]? with
  | none =>
    simp only [ha] at hread
    cases congrArg Prod.fst hread
  | some header =>
    have harr := (List.getElem?_eq_some_iff.mp ha).choose
    have ha' : (shiftFreshHeap before slots).arrays[chunks]? = some header :=
      (List.getElem?_append_left harr).trans ha
    simp only [ha']
    by_cases hi : 1 ≤ index.val ∧ index.val ≤ header.size.val
    · simp only [ha, if_pos hi] at hread
      rw [if_pos hi]
      cases hm : before.memories[header.reference.1]? with
      | none =>
        simp only [hm] at hread
        cases congrArg Prod.fst hread
      | some cells =>
        have hmem := (List.getElem?_eq_some_iff.mp hm).choose
        have hm' : (shiftFreshHeap before slots).memories[header.reference.1]? = some cells :=
          (List.getElem?_append_left hmem).trans hm
        rw [hm']
        simp only [hm] at hread
        have hword := congrArg Prod.fst hread
        exact Prod.ext hword rfl
    · simp only [ha, if_neg hi] at hread
      cases congrArg Prod.fst hread

open JuliaLean.base.array JuliaLean.Proofs.base.array _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem nativeShiftFreshSourceLength (before : State) (chunks : Nat) (index : I64)
    (word : U64) (hread : (mutableGet chunks index).run before = (.ok word, before)) :
    ∃ size, index.val ≤ size.val ∧ ∀ slots : List (Option U64),
      (mutableLength chunks).run (shiftFreshHeap before slots) = (.ok size, shiftFreshHeap before slots) := by
  rw [sp_mutableGet_run] at hread
  cases ha : before.arrays[chunks]? with
  | none =>
    simp only [ha] at hread
    cases congrArg Prod.fst hread
  | some header =>
    have harr := (List.getElem?_eq_some_iff.mp ha).choose
    have hi : 1 ≤ index.val ∧ index.val ≤ header.size.val := by
      by_cases hi : 1 ≤ index.val ∧ index.val ≤ header.size.val
      · exact hi
      · simp only [ha, if_neg hi] at hread
        cases congrArg Prod.fst hread
    refine ⟨header.size, hi.2, fun slots => mutableLength_run _ _ header ?_⟩
    exact (List.getElem?_append_left harr).trans ha

open JuliaLean.base.array JuliaLean.Proofs.base.array in
open JuliaLean.Proofs.base.bitarray.Models1Group15 _root_.JuliaLean.Derived.Topic9.Group5 in
open JuliaLean.Derived.Topic2.Group4 in
private theorem nativeShiftRead (s : MutableMemory U64) (B : BitVector) (i : Nat)
    (hi : (i : Int) < B.len.val) (hv : s.validVector B.chunks) (word : U64)
    (hw : (s.contents B.chunks)[i / 64]? = some (some word)) :
    (getIndex B (int ((i : Int) + 1))).run s = (.ok (packedBit word (i % 64)), s) := by
  have hbound := ival_bounds B.len
  have hfit : i + 1 ≤ 9223372036854775807 := by omega
  let index := int ((i + 1 : Nat) : Int)
  have he : int ((i : Int) + 1) = index := by
    simp only [index, Int.natCast_add, Int.natCast_one]
  have hval : index.val = (i : Int) + 1 := by
    simpa only [index, Int.natCast_add, Int.natCast_one] using packedInt_val (i + 1) hfit
  have hacc : ScalarIndexAccepted B index = true := by
    simp only [ScalarIndexAccepted, if_pos rfl, decide_eq_true_eq, hval, Int.add_sub_cancel]
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ (i : Int)) (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ B.len.val) (by omega)]
    exact hi
  have ha := JuliaLean.Derived.Topic3.Group1.scalar_chunks_nat i hfit
  change getChunksId index = _ at ha
  let chunk := int ((i / 64 + 1 : Nat) : Int)
  have hcv : chunk.val = (i / 64 : Nat) + (1 : Int) := by
    simpa only [chunk, Int.natCast_add, Int.natCast_one] using
      packedInt_val (i / 64 + 1) (by omega)
  have hg := sp_mutableGet_valid s B.chunks chunk hv
  rw [if_neg (by omega), hcv, Int.add_sub_cancel, Int.toNat_natCast, hw] at hg
  change (mutableGet B.chunks (int ((i / 64 + 1 : Nat) : Int))).run s = (.ok word, s) at hg
  rw [he]
  simp only [getIndex, bitArrayGetIndex, stateExcept_bind]
  rw [sp_nativeBounds_run B index s]
  simp only [hacc, ite_true, unsafeBitGetIndex, ha, stateExcept_bind]
  rw [hg]
  simp only [stateExcept_pure, JuliaLean.Derived.Topic3.Group1.scalar_mask_test
    word _ (Nat.mod_lt _ (by decide))]

open JuliaLean.base.array JuliaLean.Proofs.base.array in
open JuliaLean.Proofs.base.bitarray.Models1Group15 _root_.JuliaLean.Derived.Topic9.Group5 in
open JuliaLean.Derived.Topic2.Group4 in
private theorem nativeShiftSourceWord (s : MutableMemory U64) (B : BitVector)
    (i : Nat) (hfit : i + 1 ≤ 9223372036854775807) (bit : Bool)
    (hread : ((getIndex B (int ((i : Int) + 1))).run s).1 = .ok bit) :
    ∃ word, (mutableGet B.chunks (int ((i / 64 + 1 : Nat) : Int))).run s = (.ok word, s) ∧
      packedBit word (i % 64) = bit := by
  let index := int ((i + 1 : Nat) : Int)
  let chunk := int ((i / 64 + 1 : Nat) : Int)
  have hi : int ((i : Int) + 1) = index := by
    simp only [index, Int.natCast_add, Int.natCast_one]
  have ha := JuliaLean.Derived.Topic3.Group1.scalar_chunks_nat i hfit
  change getChunksId index = (chunk, int (i % 64)) at ha
  rw [hi] at hread
  simp only [getIndex, bitArrayGetIndex, stateExcept_bind] at hread
  rw [sp_nativeBounds_run B index s] at hread
  by_cases hbounds : ScalarIndexAccepted B index = true
  · simp only [hbounds, ite_true, unsafeBitGetIndex, ha, stateExcept_bind] at hread
    have hs := sp_mutableGet_readonly s B.chunks chunk
    rcases hg : (mutableGet B.chunks chunk).run s with ⟨r, t⟩
    rw [hg] at hs
    change t = s at hs
    subst t
    rw [hg] at hread
    cases r with
    | error e => cases hread
    | ok w =>
      refine ⟨w, rfl, ?_⟩
      simp only [stateExcept_pure, Except.ok.injEq] at hread
      have hiMod : (i : Int) % 64 = ((i % 64 : Nat) : Int) := by
        rw [Int.natCast_emod]
        rfl
      rw [hiMod, JuliaLean.Derived.Topic3.Group1.scalar_mask_test w (i % 64)
        (Nat.mod_lt _ (by decide))] at hread
      exact hread
  · simp only [hbounds, Bool.false_eq_true, ite_false] at hread
    cases hread

open JuliaLean.Derived.Topic2.Group4 in
private theorem nativeShiftReadableWord (before : ObjectState) (source : Ref 1)
    (B : BitVector) (bits : List Bool)
    (hobject : before.objects[source.identity]? = some ⟨1, B⟩)
    (hbits : HasBits before source bits) (chunk : Nat) (hc : 64 * chunk < bits.length) :
    ∃ word, (mutableGet B.chunks (int ((chunk + 1 : Nat) : Int))).run before.memory =
        (.ok word, before.memory) ∧
      ∀ bit (hb : bit < 64) (hi : 64 * chunk + bit < bits.length),
        packedBit word bit = bits[64 * chunk + bit]'hi := by
  obtain ⟨header, hheader, hlen, hread⟩ := hbits
  have he : (⟨1, header⟩ : Sigma BitArray) = ⟨1, B⟩ := Option.some.inj (hheader.symm.trans hobject)
  have hsame : header = B := by cases he; rfl
  subst header
  have hbound : B.len.val ≤ 9223372036854775807 := B.len.property.2
  obtain ⟨word, hrun, _⟩ :=
    nativeShiftSourceWord before.memory B (64 * chunk) (by omega) _ (hread (64 * chunk) hc)
  rw [show 64 * chunk / 64 = chunk by omega] at hrun
  refine ⟨word, hrun, ?_⟩
  intro bit hb hi
  obtain ⟨other, hget, hbit⟩ :=
    nativeShiftSourceWord before.memory B (64 * chunk + bit) (by omega) _ (hread (64 * chunk + bit) hi)
  rw [show (64 * chunk + bit) / 64 = chunk by omega, hrun] at hget
  have hw : word = other := Except.ok.inj (congrArg Prod.fst hget)
  rw [show (64 * chunk + bit) % 64 = bit by omega, ← hw] at hbit
  exact hbit

private def CopyReadable (heap : List (Option U64) → State) (src : Nat) (bits : List Bool) : Prop :=
  ∀ chunk, 64 * chunk < bits.length → ∃ word,
    (∀ slots, (mutableGet src (int ((chunk + 1 : Nat) : Int))).run (heap slots) =
      (.ok word, heap slots)) ∧
    ∀ bit, bit < 64 → ∀ hi : 64 * chunk + bit < bits.length,
      packedBit word bit = bits[64 * chunk + bit]'hi

open JuliaLean.Derived.Topic3.Group1 in
private theorem nativeShiftCopyReadable (before : ObjectState) (source : Ref 1)
    (B : BitVector) (bits : List Bool)
    (hobject : before.objects[source.identity]? = some ⟨1, B⟩)
    (hbits : HasBits before source bits) :
    CopyReadable (shiftFreshHeap before.memory) B.chunks bits := by
  intro chunk hc
  obtain ⟨word, hread, hbit⟩ := nativeShiftReadableWord before source B bits hobject hbits chunk hc
  exact ⟨word, fun slots => nativeShiftFreshRead before.memory slots _ _ _ hread, hbit⟩

open JuliaLean.Derived.Topic3.Group1 in
private theorem nativeShiftGatherPair (heap : List (Option U64) → State) (src : Nat)
    (bits : List Bool) (hread : CopyReadable heap src bits) (chunk last offset : Nat)
    (hfit : last + 1 ≤ 9223372036854775807) (hlast : chunk < last)
    (hnext : 64 * (chunk + 1) < bits.length) (hoffset : offset < 64) :
    ∃ word,
      (∀ slots, (JuliaLean.base.bitarray.glueSrcBitChunks src (int ((chunk + 1 : Nat) : Int))
        (int ((last + 1 : Nat) : Int)) (shl_int u64Max (int offset)) (int offset)).run
          (heap slots) = (.ok word, heap slots)) ∧
      ∀ bit (hb : bit < 64) (hi : 64 * chunk + offset + bit < bits.length),
        packedBit word bit = bits[64 * chunk + offset + bit]'hi := by
  obtain ⟨lo, hlo, hlobits⟩ := hread chunk (by omega)
  obtain ⟨hi, hhi, hhibits⟩ := hread (chunk + 1) hnext
  refine ⟨copyPairGlue lo hi offset, fun slots =>
    shiftWindowGluePairRun src chunk last offset lo hi (heap slots)
      hfit hlast hoffset (hlo slots) (by simpa only [Nat.add_assoc] using hhi slots), ?_⟩
  intro bit hb hiBit
  rw [copyPairGlueBit lo hi offset bit hoffset hb]
  by_cases hlow : bit + offset < 64
  · rw [if_pos hlow, hlobits _ hlow (by omega)]
    congr 1
    omega
  · rw [if_neg hlow, hhibits _ (by omega) (by omega)]
    congr 1
    omega

open JuliaLean.Derived.Topic3.Group1 in
private theorem nativeShiftGather (heap : List (Option U64) → State) (src : Nat)
    (bits : List Bool) (hr : CopyReadable heap src bits) (chunk last offset : Nat)
    (hfit : last + 1 ≤ 9223372036854775807) (hchunk : chunk ≤ last)
    (hlast : 64 * last < bits.length) (hoffset : offset < 64) :
    ∃ word,
      (∀ slots, (JuliaLean.base.bitarray.glueSrcBitChunks src (int ((chunk + 1 : Nat) : Int))
        (int ((last + 1 : Nat) : Int)) (shl_int u64Max (int offset)) (int offset)).run
          (heap slots) = (.ok word, heap slots)) ∧
      ∀ bit (hb : bit < 64) (hi : 64 * chunk + offset + bit < bits.length),
        64 * chunk + offset + bit < 64 * (last + 1) →
        packedBit word bit = bits[64 * chunk + offset + bit]'hi := by
  by_cases he : chunk = last
  · subst last
    obtain ⟨word, hread, hword⟩ := hr chunk hlast
    let mask := shl_int u64Max (int offset)
    refine ⟨lshr_int (and_int word mask) (int offset), fun slots =>
      shiftNearGlueLastRun src _ _ mask word (heap slots) (hread slots), ?_⟩
    intro bit hb hi hend
    have hbit : bit + offset < 64 := by omega
    rw [copyPairRightBit _ offset bit (by omega) hb, if_pos hbit]
    rw [dequePackedAnd, rangeSingleHighMaskBit offset _ (by omega) hbit, hword _ hbit (by omega)]
    simp only [show offset ≤ bit + offset by omega, decide_true, Bool.and_true]
    congr 1
    omega
  · obtain ⟨word, hrun, hword⟩ :=
      nativeShiftGatherPair heap src bits hr chunk last offset hfit (by omega) (by omega) hoffset
    exact ⟨word, hrun, fun bit hb hi _ => hword bit hb hi⟩

open JuliaLean.Derived.Topic3.Group1 in
private theorem nativeShiftGatherClipped (heap : List (Option U64) → State) (src : Nat)
    (bits : List Bool) (hr : CopyReadable heap src bits)
    (chunk offset stop : Nat) (hchunk : 64 * chunk < bits.length)
    (hoffset : offset < 64) (hstop : stop ≤ 64) :
    ∃ word,
      (∀ slots, (JuliaLean.base.bitarray.glueSrcBitChunks src (int ((chunk + 1 : Nat) : Int))
        (int ((chunk + 1 : Nat) : Int))
        (and_int (shl_int u64Max (int offset)) (not_int (shl_int u64Max (int stop))))
        (int offset)).run (heap slots) = (.ok word, heap slots)) ∧
      ∀ bit (hb : bit < 64) (_ : bit + offset < stop)
        (hi : 64 * chunk + offset + bit < bits.length),
        packedBit word bit = bits[64 * chunk + offset + bit]'hi := by
  obtain ⟨word, hread, hword⟩ := hr chunk hchunk
  let mask := and_int (shl_int u64Max (int offset)) (not_int (shl_int u64Max (int stop)))
  refine ⟨lshr_int (and_int word mask) (int offset), fun slots =>
    shiftNearGlueLastRun src _ _ mask word (heap slots) (hread slots), ?_⟩
  intro bit hb he hi
  have hbit : bit + offset < 64 := by omega
  rw [copyPairRightBit _ offset bit (by omega) hb, if_pos hbit]
  dsimp only [mask]
  rw [dequePackedAnd, dequePackedAnd, scalar_packedBit_not _ _ hbit,
    rangeSingleHighMaskBit offset _ (by omega) hbit, rangeSingleHighMaskBit stop _ hstop hbit,
    hword _ hbit (by omega)]
  simp only [show offset ≤ bit + offset by omega, show ¬ stop ≤ bit + offset by omega,
    decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
  congr 1
  omega

open JuliaLean.base.array JuliaLean.Derived.Topic3.Group1 JuliaLean.Derived.Topic2.Group4 in
private theorem nativeShiftFreshValues (before : ObjectState) (n : Nat)
    (hn : n ≤ 9223372036854775807) (slots : List (Option U64)) (bits : List Bool)
    (hlen : bits.length = n) (hslots : slots.length = wordCount n)
    (hvalue : ∀ i (hi : i < bits.length), ∃ word, slots[i / 64]? = some (some word) ∧
      packedBit word (i % 64) = bits[i]'hi) :
    let B : BitVector := ⟨before.memory.arrays.length, int n, []⟩
    HasBits ⟨shiftFreshHeap before.memory slots, before.objects ++ [⟨1, B⟩]⟩
      ⟨before.objects.length⟩ bits := by
  let B : BitVector := ⟨before.memory.arrays.length, int n, []⟩
  let s := shiftFreshHeap before.memory slots
  have hnative : B.len.val = (n : Int) := packedInt_val n hn
  have hc : slots.length = (n + 63) / 64 := hslots
  have hb : slots.length ≤ 9223372036854775807 := by omega
  have hv : s.validVector B.chunks := by
    change (shiftFreshHeap before.memory slots).validVector before.memory.arrays.length
    simp only [MutableMemory.validVector, shiftFreshHeader, shiftFreshMemory,
      show one.val = 1 from rfl, packedInt_val slots.length hb]
    omega
  refine ⟨B, ?_, by rw [hnative, hlen], ?_⟩
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    rfl
  · intro i hi
    obtain ⟨word, hword, hbit⟩ := hvalue i hi
    have hs : s.contents B.chunks = slots := shiftFreshContents before.memory slots hb
    have hr := nativeShiftRead s B i (by rw [hnative]; omega) hv word (by rw [hs]; exact hword)
    rw [hr, hbit]

open JuliaLean.Derived.Topic3.Group1 in
private theorem nativeShiftFreshZeros (before : ObjectState) (n : Nat)
    (hn : n ≤ 9223372036854775807) :
    let B : BitVector := ⟨before.memory.arrays.length, int n, []⟩
    let slots := List.replicate (wordCount n) (some (u64 0))
    HasBits ⟨shiftFreshHeap before.memory slots, before.objects ++ [⟨1, B⟩]⟩
      ⟨before.objects.length⟩ (List.replicate n false) := by
  apply nativeShiftFreshValues before n hn _ _ List.length_replicate List.length_replicate
  intro i hi
  have ih : i / 64 < wordCount n := by
    simp only [List.length_replicate] at hi
    unfold wordCount
    omega
  exact ⟨u64 0, by simp only [List.getElem?_replicate, if_pos ih],
    by rw [packedBit_zero, List.getElem_replicate]⟩

open _root_.JuliaLean.Derived.Topic9.Group5 in
open JuliaLean.Derived.Topic2.Group4 (shape_run_bind shape_run_pure) in
private theorem nativeShiftUndefPositiveFromRuns (runtime : AllocationData) (dims : Dims 1)
    (s allocated after : State) (last n k : I64) (chunks : Nat)
    (hvalid : (rc_nativeValidation dims.val (int 1)).run s = (.ok last, s))
    (hchecked : (checkedDims dims.val : BitMutationM I64).run s = (.ok n, s))
    (hnum : numBitChunks n = k) (hpos : int 0 < k)
    (halloc : (allocateChunks runtime k).run s = (.ok chunks, allocated))
    (hlen : (mutableLength chunks).run allocated = (.ok k, allocated))
    (hwrite : (mutableSet chunks (u64 0) k).run allocated = (.ok (), after)) :
    (undef runtime dims).run s = (.ok ⟨chunks, n, []⟩, after) := by
  rw [rc_undef_factor runtime dims s]
  simp only [shape_run_bind, hvalid, rc_undefBody, hchecked, hnum, halloc, hpos,
    ite_true, hlen, hwrite, shape_run_pure]

open _root_.JuliaLean.Derived.Topic9.Group5 in
open JuliaLean.Derived.Topic3.Group1 JuliaLean.Derived.Topic2.Group4 in
set_option maxRecDepth 32768 in
private theorem nativeShiftFalseHeap (runtime : AllocationData) (s : State) (n : Nat)
    (hp : 0 < n) (hn : n ≤ 9223372036854775807) :
    let B : BitVector := ⟨s.arrays.length, int n, []⟩
    let k := wordCount n
    let slots := (rt_rawSlots runtime s k).set (k - 1) (some (u64 0))
    (undef runtime (⟨[int n], rfl⟩ : Dims 1)).run s = (.ok B, shiftFreshHeap s slots) ∧
    (fillBool B false).run (shiftFreshHeap s slots) =
      (.ok B, shiftFreshHeap s (List.replicate k (some (u64 0)))) := by
  let dims : Dims 1 := ⟨[int n], rfl⟩
  let k := wordCount n
  have hk : k = (n + 63) / 64 := rfl
  have hkn : k ≤ 576460752303423488 := by omega
  have hkp : 0 < k := by omega
  have hnv := packedInt_val n hn
  have hnzero : (int n == int 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro he
    have hv := congrArg Subtype.val he
    rw [hnv] at hv
    change (n : Int) = 0 at hv
    omega
  obtain ⟨last, hl⟩ := rc_nativeValidation_good dims.val (int 1) s (by
    intro d hd
    change d ∈ [int n] at hd
    simp only [List.mem_singleton] at hd
    rw [hd, hnv]
    omega)
  have hnum : numBitChunks (int n) = int k := shiftFreshNumChunks n hn
  have hchecked : (checkedDims dims.val : BitMutationM I64).run s = (.ok (int n), s) := rfl
  have hpos : int 0 < int k := by
    change (0 : Int) < (int k).val
    rw [packedInt_val k (by omega)]
    omega
  let raw := rt_rawSlots runtime s k
  let slots := raw.set (k - 1) (some (u64 0))
  have hraw : raw.length = k := rt_rawSlots_length runtime s k
  have hw := shiftFreshSet s raw (k - 1) (u64 0) (by omega) (by omega)
  rw [show k - 1 + 1 = k by omega] at hw
  have hlen := shiftFreshLength s raw
  rw [hraw] at hlen
  have hslots : slots.length = k := List.length_set.trans hraw
  have hf := shiftFreshFill s slots (u64 0) (by omega)
  change (fillChunkZero s.arrays.length).run (shiftFreshHeap s slots) = _ at hf
  rw [hslots] at hf
  dsimp only [slots, raw, k] at hf
  have halloc := rt_allocateChunks_positive runtime s k hkp hkn
  change (mutableLength s.arrays.length).run (shiftFreshHeap s (rt_rawSlots runtime s k)) =
    (.ok (int k), shiftFreshHeap s (rt_rawSlots runtime s k)) at hlen
  change (mutableSet s.arrays.length (u64 0) (int k)).run
    (shiftFreshHeap s (rt_rawSlots runtime s k)) = (.ok (), shiftFreshHeap s slots) at hw
  refine ⟨nativeShiftUndefPositiveFromRuns runtime dims s _ _ last (int n) (int k)
    s.arrays.length hl hchecked hnum hpos halloc hlen hw, ?_⟩
  · simp only [fillBool, fillConvert, shape_run_bind, JuliaLean.base.number.convertSame,
      shape_run_pure, hnzero, Bool.false_eq_true, ite_false, Bool.not_false,
      ite_true, hf]

open _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem nativeShiftFalsesFromRuns (runtime : AllocationData) (n : I64)
    (s allocated : ObjectState) (target : Ref 1) (B : BitVector) (memory : State)
    (halloc : (undefObject runtime (⟨[n], rfl⟩ : Dims 1)).run s = (.ok target, allocated))
    (hread : ObjectContains allocated target B)
    (hfill : (fillBool B false).run allocated.memory = (.ok B, memory)) :
    (JuliaLean.base.bitarray.Models1Group16.NativeShift.falsesVector runtime n).run s =
      (.ok target, {allocated with memory := memory}) := by
  simp only [JuliaLean.base.bitarray.Models1Group16.NativeShift.falsesVector,
    rc_run_bind, rc_liftBit, halloc, rc_readObject allocated target B hread, hfill, rc_run_pure]

open _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem nativeShiftUndefObjectFromRun (runtime : AllocationData) (dims : Dims 1)
    (s : ObjectState) (B : BitVector) (allocated : State)
    (h : (undef runtime dims).run s.memory = (.ok B, allocated)) :
    (undefObject runtime dims).run s = (.ok ⟨s.objects.length⟩, rc_addedState s allocated B) := by
  simp only [undefObject, rc_run_bind, rc_liftBit, h, rc_registerObject, rc_addedState]
  rfl

open _root_.JuliaLean.Derived.Topic9.Group5 in
open JuliaLean.Derived.Topic3.Group1 in
open JuliaLean.Proofs.base.bitarray.Models1Group15 in
set_option maxRecDepth 16384 in
private theorem nativeShiftFalsesPositive (runtime : AllocationData) (s : ObjectState) (n : Nat)
    (hp : 0 < n) (hn : n ≤ 9223372036854775807) :
    let B : BitVector := ⟨s.memory.arrays.length, int n, []⟩
    (JuliaLean.base.bitarray.Models1Group16.NativeShift.falsesVector runtime (int n)).run s =
      (.ok ⟨s.objects.length⟩,
        ⟨shiftFreshHeap s.memory (List.replicate (wordCount n) (some (u64 0))),
          s.objects ++ [⟨1, B⟩]⟩) := by
  obtain ⟨hu, hf⟩ := nativeShiftFalseHeap runtime s.memory n hp hn
  let B : BitVector := ⟨s.memory.arrays.length, int n, []⟩
  let k := wordCount n
  let slots := (rt_rawSlots runtime s.memory k).set (k - 1) (some (u64 0))
  let mid := rc_addedState s (shiftFreshHeap s.memory slots) B
  have halloc := nativeShiftUndefObjectFromRun runtime (⟨[int n], rfl⟩ : Dims 1) s B _ hu
  exact nativeShiftFalsesFromRuns runtime (int n) s mid ⟨s.objects.length⟩ B _
    halloc (rc_addedContains s _ B) hf

open _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem nativeShiftFalsesZero (runtime : AllocationData) (s : ObjectState) :
    let B : BitVector := ⟨s.memory.arrays.length, int 0, []⟩
    (JuliaLean.base.bitarray.Models1Group16.NativeShift.falsesVector runtime (int 0)).run s =
      (.ok ⟨s.objects.length⟩, rc_addedState s (rt_emptyHeap runtime s.memory) B) := by
  let B : BitVector := ⟨s.memory.arrays.length, int 0, []⟩
  let after := rc_addedState s (rt_emptyHeap runtime s.memory) B
  let target : Ref 1 := ⟨s.objects.length⟩
  have halloc : (undefObject runtime (⟨[int 0], rfl⟩ : Dims 1)).run s =
      (.ok target, after) := rc_undefObject_zeros runtime 1 s
  have hfill : (fillBool B false).run after.memory = (.ok B, after.memory) := rfl
  exact nativeShiftFalsesFromRuns runtime (int 0) s after target B _
    halloc (rc_addedContains s _ B) hfill

open _root_.JuliaLean.Derived.Topic9.Group5 in
open JuliaLean.Proofs.base.bitarray.Models1Group15 in
private theorem nativeShiftEmptyNonzero (runtime : AllocationData) (before : ObjectState)
    (source : Ref 1) (count : U64) (hbits : HasBits before source []) (hc : count ≠ u64 0) :
    SuccessfulValues (Model.leftUnsigned runtime source count) before source [] [] ∧
    SuccessfulValues (Model.rightUnsigned runtime source count) before source [] [] := by
  obtain ⟨B, hobj, hlen, _⟩ := hbits
  have hz : B.len = int 0 := Subtype.ext hlen
  have hg := rc_readObject before source B hobj
  have hcmp : JuliaLean.base.int.lt count B.len = false := by
    change lt_BitUnsigned_BitSigned count B.len = false
    rw [JuliaLean.Proofs.base.int.ltUnsignedSigned_eq rfl rfl, decide_eq_false_iff_not, hlen]
    exact Int.not_lt.mpr count.property.1
  let fresh : BitVector := ⟨before.memory.arrays.length, int 0, []⟩
  let after := rc_addedState before (rt_emptyHeap runtime before.memory) fresh
  let output : Ref 1 := ⟨before.objects.length⟩
  have hf : (JuliaLean.base.bitarray.Models1Group16.NativeShift.falsesVector runtime
    (int 0)).run before = (.ok output, after) := nativeShiftFalsesZero runtime before
  rw [← hz] at hf
  have hleft : (Model.leftUnsigned runtime source count).run before = (.ok output, after) := by
    simp only [Model.leftUnsigned, rc_run_bind, hg, beq_eq_false_iff_ne.mpr hc,
      Bool.false_eq_true, ite_false, hf, hcmp, rc_run_pure]
  have hright : (Model.rightUnsigned runtime source count).run before = (.ok output, after) := by
    simp only [Model.rightUnsigned, rc_run_bind, hg, beq_eq_false_iff_ne.mpr hc,
      Bool.false_eq_true, ite_false, hf, hcmp, rc_run_pure]
  have hi := (List.getElem?_eq_some_iff.mp hobj).choose
  have hsuccess : HasBits after output [] ∧ HasBits after source [] ∧ output ≠ source := by
    refine ⟨⟨fresh, rc_addedContains before _ fresh, rfl, ?_⟩, ⟨B, ?_, hlen, ?_⟩, ?_⟩
    · intro j hj; exact (Nat.not_lt_zero _ hj).elim
    · change (before.objects ++ [⟨1, fresh⟩])[source.identity]? = some ⟨1, B⟩
      rw [List.getElem?_append_left hi, hobj]
    · intro j hj; exact (Nat.not_lt_zero _ hj).elim
    · intro he
      have h := congrArg Ref.identity he
      change before.objects.length = source.identity at h
      omega
  constructor
  · intro result hresult
    rw [hleft] at hresult ⊢
    cases hresult
    exact hsuccess
  · intro result hresult
    rw [hright] at hresult ⊢
    cases hresult
    exact hsuccess

open _root_.JuliaLean.Derived.Topic9.Group5 in
open JuliaLean.Proofs.base.bitarray.Models1Group15 in
open JuliaLean.Derived.Topic3.Group1 JuliaLean.Derived.Topic2.Group4 in
set_option maxRecDepth 16384 in
private theorem nativeShiftOversize (runtime : AllocationData) (before : ObjectState)
    (source : Ref 1) (bits : List Bool) (count : U64) (hbits : HasBits before source bits)
    (hp : 0 < bits.length) (hc : bits.length ≤ count.val.toNat) :
    SuccessfulValues (Model.leftUnsigned runtime source count) before source bits
      (leftBits bits count.val.toNat) ∧
    SuccessfulValues (Model.rightUnsigned runtime source count) before source bits
      (rightBits bits count.val.toNat) := by
  obtain ⟨B, hobj, hlen, hread⟩ := hbits
  have hn : bits.length ≤ 9223372036854775807 := by
    have hmax := B.len.property.2
    change B.len.val ≤ 9223372036854775807 at hmax
    omega
  have hB : B.len = int bits.length := by
    apply Subtype.ext
    rw [hlen, packedInt_val _ hn]
  have hzero : (count == u64 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro he
    rw [he] at hc
    change bits.length ≤ 0 at hc
    omega
  have hcmp : JuliaLean.base.int.lt count B.len = false := by
    change lt_BitUnsigned_BitSigned count B.len = false
    rw [JuliaLean.Proofs.base.int.ltUnsignedSigned_eq rfl rfl, decide_eq_false_iff_not, hlen]
    omega
  let fresh : BitVector := ⟨before.memory.arrays.length, int bits.length, []⟩
  let slots := List.replicate (wordCount bits.length) (some (u64 0))
  let after : ObjectState := ⟨shiftFreshHeap before.memory slots, before.objects ++ [⟨1, fresh⟩]⟩
  let output : Ref 1 := ⟨before.objects.length⟩
  have hf := nativeShiftFalsesPositive runtime before bits.length hp hn
  change (JuliaLean.base.bitarray.Models1Group16.NativeShift.falsesVector runtime
    (int bits.length)).run before = (.ok output, after) at hf
  rw [← hB] at hf
  have hbefore := rc_readObject before source B hobj
  have hl : (Model.leftUnsigned runtime source count).run before = (.ok output, after) := by
    simp only [Model.leftUnsigned, rc_run_bind, rc_run_pure, hbefore, hzero, hcmp,
      Bool.false_eq_true, ite_false, hf]
  have hr : (Model.rightUnsigned runtime source count).run before = (.ok output, after) := by
    simp only [Model.rightUnsigned, rc_run_bind, rc_run_pure, hbefore, hzero, hcmp,
      Bool.false_eq_true, ite_false, hf]
  have hfresh := nativeShiftFreshZeros before bits.length hn
  have hsource := nativeShiftFreshSource before source fresh slots bits ⟨B, hobj, hlen, hread⟩
  have hne : output ≠ source := by
    intro he
    have hi := (List.getElem?_eq_some_iff.mp hobj).choose
    have h := congrArg Ref.identity he
    change before.objects.length = source.identity at h
    omega
  have hleft : leftBits bits count.val.toNat = List.replicate bits.length false := by
    apply List.ext_getElem
    · simp [leftBits]
    · intro j hj hj'
      simp only [leftBits, List.getElem_map, List.getElem_range, List.getElem_replicate,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (show bits.length ≤ j + count.val.toNat by omega)]
      rfl
  have hright : rightBits bits count.val.toNat = List.replicate bits.length false := by
    apply List.ext_getElem
    · simp [rightBits]
    · intro j hj hj'
      have hi : j < bits.length := by simpa only [List.length_replicate] using hj'
      simp only [rightBits, List.getElem_map, List.getElem_range, List.getElem_replicate,
        if_neg (by omega : ¬ count.val.toNat ≤ j)]
  constructor
  · intro result hresult
    rw [hl] at hresult ⊢
    cases hresult
    rw [hleft]
    exact ⟨hfresh, hsource, hne⟩
  · intro result hresult
    rw [hr] at hresult ⊢
    cases hresult
    rw [hright]
    exact ⟨hfresh, hsource, hne⟩

open JuliaLean.Proofs.base.int in
private theorem nativeShiftConvertUnsigned (value : U64) (h : value.val ≤ 9223372036854775807)
    (s : State) : (JuliaLean.base.bitarray.Models1Group16.nativeInteger value).run s =
      (.ok (int value.val), s) := by
  have hb : IntTy.min .i64 ≤ value.val ∧ value.val ≤ IntTy.max .i64 := by
    have hpos : 0 ≤ value.val := value.property.1
    exact ⟨by change -9223372036854775808 ≤ value.val; omega, h⟩
  have he : (⟨value.val, hb⟩ : I64) = int value.val :=
    Subtype.ext (wrapInt_of_inRange .i64 _ hb).symm
  simp only [JuliaLean.base.bitarray.Models1Group16.nativeInteger, JuliaLean.base.int.convert,
    JInt.convert, dif_pos hb, he]
  rfl

open JuliaLean.Proofs.base.int in
private theorem nativeShiftDifferenceVal (length : I64) (count : U64)
    (h : count.val ≤ length.val) :
    (JuliaLean.base.bitarray.Models1Group16.NativeShift.difference length count).val =
      length.val - count.val := by
  have hl : length.val ≤ 9223372036854775807 := length.property.2
  have hc : 0 ≤ count.val := count.property.1
  have hlw : wrapInt .u64 length.val = length.val :=
    wrapInt_of_inRange .u64 _ (by
      change 0 ≤ length.val ∧ length.val ≤ 18446744073709551615
      omega)
  change (sub_int (remT .u64 length) (remT .u64 count)).val = _
  rw [sub_int_val, remT_val, hlw, remT_val, wrapInt_val]
  exact wrapInt_of_inRange .u64 _ (by
    change 0 ≤ length.val - count.val ∧ length.val - count.val ≤ 18446744073709551615
    omega)

open JuliaLean.Proofs.base.int in
private theorem nativeShiftOffsetVal (length : I64) (count : U64) (hc : count.val < length.val) :
    (count + u64 1).val = count.val + 1 := by
  have hl : length.val ≤ 9223372036854775807 := length.property.2
  have hp : 0 ≤ count.val := count.property.1
  change wrapInt .u64 (count.val + 1) = _
  exact wrapInt_of_inRange .u64 _ (by
    change 0 ≤ count.val + 1 ∧ count.val + 1 ≤ 18446744073709551615
    omega)

open _root_.JuliaLean.Derived.Topic9.Group5 in
open JuliaLean.base.bitarray.Models1Group16.NativeShift (difference) in
private theorem nativeShiftFromCopies (runtime : AllocationData) (before mid : ObjectState)
    (source result : Ref 1) (B A : BitVector) (count : U64) (left right : State)
    (hsource : ObjectContains before source B) (hmidSource : ObjectContains mid source B)
    (hmidResult : ObjectContains mid result A)
    (halloc : (JuliaLean.base.bitarray.Models1Group16.NativeShift.falsesVector runtime B.len).run
      before = (.ok result, mid))
    (hnonzero : count ≠ u64 0) (hcount : count.val < B.len.val)
    (hleft : (JuliaLean.base.bitarray.Models1Group15.copyChunks A.chunks (int 1) B.chunks (int (count.val + 1))
      (int (B.len.val - count.val))).run mid.memory = (.ok (), left))
    (hright : (JuliaLean.base.bitarray.Models1Group15.copyChunks A.chunks (int (count.val + 1)) B.chunks (int 1)
      (int (B.len.val - count.val))).run mid.memory = (.ok (), right)) :
    (Model.leftUnsigned runtime source count).run before = (.ok result, { mid with memory := left }) ∧
    (Model.rightUnsigned runtime source count).run before = (.ok result, { mid with memory := right }) := by
  have hmax : B.len.val ≤ 9223372036854775807 := B.len.property.2
  have hpos : 0 ≤ count.val := count.property.1
  have hoffset := nativeShiftOffsetVal B.len count hcount
  have hdiff := nativeShiftDifferenceVal B.len count (by omega)
  have hoffsetRun := nativeShiftConvertUnsigned (count + u64 1) (by omega) mid.memory
  have hdiffRun := nativeShiftConvertUnsigned (difference B.len count) (by omega) mid.memory
  rw [hoffset] at hoffsetRun
  rw [hdiff] at hdiffRun
  have hlt : JuliaLean.base.int.lt count B.len = true := by
    change lt_BitUnsigned_BitSigned count B.len = true
    rw [JuliaLean.Proofs.base.int.ltUnsignedSigned_eq rfl rfl]
    exact decide_eq_true hcount
  constructor
  · simp only [Model.leftUnsigned, rc_run_bind, rc_run_pure, rc_readObject before source B hsource,
      halloc, beq_eq_false_iff_ne.mpr hnonzero, Bool.false_eq_true, ite_false, hlt, ite_true,
      rc_readObject mid result A hmidResult, rc_readObject mid source B hmidSource,
      rc_liftBit, hoffsetRun, hdiffRun, hleft]
  · simp only [Model.rightUnsigned, rc_run_bind, rc_run_pure, rc_readObject before source B hsource,
      halloc, beq_eq_false_iff_ne.mpr hnonzero, Bool.false_eq_true, ite_false, hlt, ite_true,
      rc_readObject mid result A hmidResult, rc_readObject mid source B hmidSource,
      rc_liftBit, hoffsetRun, hdiffRun, hright]

open _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem nativeShiftCopyObjectRun (runtime : AllocationData)
    (before : ObjectState) (source : Ref 1) (B A : BitVector) (allocated : State)
    (hsource : ObjectContains before source B)
    (halloc : (nativeTupleUndef runtime (⟨[B.len], rfl⟩ : Dims 1)).run before.memory =
      (.ok A, allocated)) :
    (copyObject runtime source).run before =
      match (JuliaLean.base.bitarray.Models1Group15.copyto A B).run allocated with
      | (.ok _, after) => (.ok ⟨before.objects.length⟩, rc_addedState before after A)
      | (.error e, after) => (.error e, rc_addedState before after A) := by
  let target : Ref 1 := ⟨before.objects.length⟩
  let mid := rc_addedState before allocated A
  have hindex := (List.getElem?_eq_some_iff.mp hsource).choose
  have hmidSource : ObjectContains mid source B := by
    change (before.objects ++ [⟨1, A⟩])[source.identity]? = some ⟨1, B⟩
    rw [List.getElem?_append_left hindex]
    exact hsource
  have hmidTarget : ObjectContains mid target A := rc_addedContains before allocated A
  have hsim : (similarObject runtime source).run before = (.ok target, mid) := by
    have hrank : (bitArraySizeRanked B).length = 1 := rfl
    have ha : (JuliaLean.base.bitarray.Models1Group15.similar runtime B hrank).run before.memory =
        (.ok A, allocated) := halloc
    simp only [similarObject, rc_run_bind, rc_readObject before source B hsource, hrank,
      dite_true, rc_liftBit, ha, rc_registerObject, target, mid, rc_addedState]
    exact rc_registerObject {before with memory := allocated} A
  simp only [copyObject, JuliaLean.base.abstractarray.copyArray,
    JuliaLean.base.abstractarray.copyMutableArray, rc_run_bind, hsim, copytoObject,
    rc_readObject mid target A hmidTarget, rc_readObject mid source B hmidSource,
    rc_liftBit, show mid.memory = allocated from rfl]
  cases hcopy : (JuliaLean.base.bitarray.Models1Group15.copyto A B).run allocated with
  | mk result after =>
    cases result <;> simp only [hcopy, rc_run_pure, mid, rc_addedState, target]

open JuliaLean.Derived.Topic2.Group4 in
private theorem nativeShiftCopyFromRuns (dest source : BitVector)
    (before middle after : State) (destN sourceN count : I64) (word : U64)
    (horder : ¬ source.len > dest.len) (hequal : (source.len == dest.len) = true)
    (hdest : (mutableLength dest.chunks).run before = (.ok destN, before))
    (hsource : (mutableLength source.chunks).run before = (.ok sourceN, before))
    (hmin : (if destN < sourceN then destN else sourceN) = count)
    (hcount : (count == int 0) = false)
    (hloop : (forIn (intRange (int 1) (count - int 1)) PUnit.unit (fun i _ => do
      let v ← mutableGet source.chunks i
      mutableSet dest.chunks v i
      pure (ForInStep.yield PUnit.unit))).run before = (.ok PUnit.unit, middle))
    (hget : (mutableGet source.chunks count).run middle = (.ok word, middle))
    (hset : (mutableSet dest.chunks word count).run middle = (.ok (), after)) :
    (JuliaLean.base.bitarray.Models1Group15.copyto dest source).run before = (.ok dest, after) := by
  simp only [JuliaLean.base.bitarray.Models1Group15.copyto, bitArrayCopyto, horder, ite_false,
    shape_run_bind, hdest, hsource, hmin, hcount, Bool.false_eq_true, hequal, ite_true,
    hloop, hget, hset, shape_run_pure]
  rfl

open JuliaLean.Derived.Topic3.Group1 JuliaLean.Derived.Topic2.Group4 in
private theorem nativeShiftCopyFreshWords (before : State) (source dest : BitVector)
    (slots : List (Option U64)) (value : Nat → U64) (sourceSize : I64)
    (hchunks : dest.chunks = before.arrays.length) (hlen : dest.len = source.len)
    (hpos : 0 < slots.length) (hfit : slots.length ≤ 9223372036854775807)
    (hsize : (slots.length : Int) ≤ sourceSize.val)
    (hsource : (mutableLength source.chunks).run (shiftFreshHeap before slots) =
      (.ok sourceSize, shiftFreshHeap before slots))
    (hread : ∀ j, j < slots.length →
      (mutableGet source.chunks (int ((j + 1 : Nat) : Int))).run before = (.ok (value j), before)) :
    (JuliaLean.base.bitarray.Models1Group15.copyto dest source).run (shiftFreshHeap before slots) =
      (.ok dest, shiftFreshHeap before ((List.range slots.length).map fun j => some (value j))) := by
  let n := slots.length
  let indices := List.range (n - 1)
  let middle := indices.foldl (fun ws j => ws.set j (some (value j))) slots
  have hlenMid : middle.length = n := shiftFreshFoldLength indices slots _
  have hloop := dequeForInFold
    (fun j : Nat => do
      let w ← mutableGet source.chunks (int ((j + 1 : Nat) : Int))
      mutableSet before.arrays.length w (int ((j + 1 : Nat) : Int)))
    (fun ws j => ws.set j (some (value j))) (shiftFreshHeap before)
    (fun ws => ws.length = n) indices
    (by
      intro ws hs j hj
      have hi := List.mem_range.mp hj
      have hg := nativeShiftFreshRead before ws source.chunks _ _ (hread j (by omega))
      rw [shape_run_bind, hg]
      exact shiftFreshSet before ws j (value j) (by rw [hs]; exact hfit) (by omega))
    (by intro ws hs j _; rw [List.length_set, hs]) slots rfl
  have hn1 : int n - int 1 = int ((n - 1 : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    omega
  have hrange := packedObserve_intRange (n - 1) (by omega)
  have hloop' : (forIn (intRange (int 1) (int n - int 1)) PUnit.unit (fun i _ => do
      let w ← mutableGet source.chunks i
      mutableSet before.arrays.length w i
      pure (ForInStep.yield PUnit.unit))).run (shiftFreshHeap before slots) =
        (.ok PUnit.unit, shiftFreshHeap before middle) := by
    rw [hn1, hrange, List.forIn_map]
    simpa only [bind_assoc] using hloop
  have hindex : n - 1 + 1 = n := by omega
  have hlast := nativeShiftFreshRead before middle source.chunks _ _ (hread (n - 1) (by omega))
  have hwrite := shiftFreshSet before middle (n - 1) (value (n - 1))
    (by rw [hlenMid]; exact hfit) (by rw [hlenMid]; omega)
  rw [hindex] at hlast hwrite
  have hfinish : middle.set (n - 1) (some (value (n - 1))) =
      (List.range n).map (fun j => some (value j)) := by
    have hall : List.range n = indices ++ [n - 1] :=
      (congrArg List.range hindex.symm).trans List.range_succ
    have hfold := shiftFreshFoldAll slots (fun j => some (value j))
    change (List.range n).foldl _ slots = _ at hfold
    rw [hall, List.foldl_append] at hfold
    simpa only [List.foldl_cons, List.foldl_nil, ← hall] using hfold
  rw [hfinish] at hwrite
  have hmin : (if int n < sourceSize then int n else sourceSize) = int n := by
    split
    · rfl
    · rename_i hnlt
      change ¬ (int n).val < sourceSize.val at hnlt
      apply Subtype.ext
      rw [packedInt_val n hfit] at hnlt ⊢
      omega
  have hnotlong : ¬ source.len > dest.len := by rw [hlen]; exact Int.lt_irrefl _
  have hequal : (source.len == dest.len) = true := by rw [hlen, beq_self_eq_true]
  have hdest := shiftFreshLength before slots
  rw [← hchunks] at hdest hloop' hwrite
  exact nativeShiftCopyFromRuns dest source (shiftFreshHeap before slots)
    (shiftFreshHeap before middle) _ (int n) sourceSize (int n) (value (n - 1))
    hnotlong hequal hdest hsource hmin (fillPositiveLength n hpos hfit) hloop' hlast hwrite

open _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem nativeShiftZeroDispatch (runtime : AllocationData) (before : ObjectState)
    (source : Ref 1) (B : BitVector) (hsource : ObjectContains before source B) :
    (Model.leftUnsigned runtime source (u64 0)).run before =
      (copyObject runtime source).run before ∧
    (Model.rightUnsigned runtime source (u64 0)).run before =
      (copyObject runtime source).run before := by
  have hread := rc_readObject before source B hsource
  constructor <;> simp only [Model.leftUnsigned, Model.rightUnsigned,
    rc_run_bind, hread, beq_self_eq_true, ite_true, bind_pure]

private theorem nativeShiftValuesFromFreshRun (before : ObjectState) (source : Ref 1)
    (bits expected : List Bool) (slots : List (Option U64)) (action : ObjectM (Ref 1))
    (hbits : HasBits before source bits)
    (hlen : expected.length = bits.length) (hn : bits.length ≤ 9223372036854775807)
    (hslots : slots.length = wordCount bits.length)
    (hvalue : ∀ i (hi : i < expected.length), ∃ word, slots[i / 64]? = some (some word) ∧
      packedBit word (i % 64) = expected[i]'hi)
    (hrun : let B : BitVector := ⟨before.memory.arrays.length, int bits.length, []⟩
      action.run before = (.ok ⟨before.objects.length⟩,
        ⟨shiftFreshHeap before.memory slots, before.objects ++ [⟨1, B⟩]⟩)) :
    SuccessfulValues action before source bits expected := by
  intro result hresult
  dsimp only at hrun
  rw [hrun] at hresult ⊢
  cases hresult
  refine ⟨nativeShiftFreshValues before bits.length hn slots expected hlen hslots hvalue,
    nativeShiftFreshSource before source _ slots bits hbits, ?_⟩
  intro he
  obtain ⟨B, hobject, _, _⟩ := hbits
  have hindex := (List.getElem?_eq_some_iff.mp hobject).choose
  have h := congrArg Ref.identity he
  change before.objects.length = source.identity at h
  omega

open JuliaLean.Derived.Topic3.Group1 JuliaLean.Derived.Topic2.Group4 in
open _root_.JuliaLean.Derived.Topic9.Group5 (rt_rawSlots rt_rawSlots_length) in
private theorem nativeShiftZeroPositive (runtime : AllocationData) (before : ObjectState)
    (source : Ref 1) (bits : List Bool) (hbits : HasBits before source bits)
    (hp : 0 < bits.length) :
    SuccessfulValues (copyObject runtime source) before source bits bits := by
  obtain ⟨B, hobj, hlen, hbitsRead⟩ := hbits
  have hbits : HasBits before source bits := ⟨B, hobj, hlen, hbitsRead⟩
  let n := bits.length
  let k := wordCount n
  have hmax : B.len.val ≤ 9223372036854775807 := B.len.property.2
  have hn : n ≤ 9223372036854775807 := by omega
  have hk : 0 < k := by dsimp only [k, wordCount]; omega
  have hkmax : k ≤ 9223372036854775807 := by dsimp only [k, wordCount]; omega
  let dest : BitVector := ⟨before.memory.arrays.length, int n, []⟩
  let slots := (rt_rawSlots runtime before.memory k).set (k - 1) (some (u64 0))
  have hslots : slots.length = k :=
    (List.length_set).trans (rt_rawSlots_length runtime before.memory k)
  have hsame : dest.len = B.len := Subtype.ext ((packedInt_val n hn).trans hlen.symm)
  let value (j : Nat) := ((mutableGet B.chunks (int ((j + 1 : Nat) : Int))).run before.memory).1.toOption.getD (u64 0)
  have hword (j : Nat) (hj : j < k) :
      (mutableGet B.chunks (int ((j + 1 : Nat) : Int))).run before.memory = (.ok (value j), before.memory) ∧
      ∀ bit (hb : bit < 64) (hi : 64 * j + bit < n), packedBit (value j) bit = bits[64 * j + bit]'hi := by
    have hi : 64 * j < n := by dsimp only [k, wordCount] at hj; omega
    obtain ⟨word, hrun, hword⟩ := nativeShiftReadableWord before source B bits hobj hbits j hi
    have hv : value j = word := by simp only [value, hrun]; rfl
    rw [hv]
    exact ⟨hrun, hword⟩
  have hlast := (hword (k - 1) (by omega)).1
  rw [show k - 1 + 1 = k by omega] at hlast
  obtain ⟨size, hsize, hsourceLen⟩ := nativeShiftFreshSourceLength before.memory B.chunks _ _ hlast
  rw [packedInt_val k hkmax] at hsize
  let output := (List.range k).map (fun j => some (value j))
  have hcopy := nativeShiftCopyFreshWords before.memory B dest slots value size rfl hsame
    (by rw [hslots]; exact hk) (by rw [hslots]; exact hkmax) (by rw [hslots]; exact hsize)
    (hsourceLen slots) (fun j hj => (hword j (by rwa [hslots] at hj)).1)
  rw [hslots] at hcopy
  have hallocation : (nativeTupleUndef runtime (⟨[B.len], rfl⟩ : Dims 1)).run before.memory =
      (.ok dest, shiftFreshHeap before.memory slots) := by
    have he : B.len = int n := hsame.symm
    rw [he]
    exact (nativeShiftFalseHeap runtime before.memory n hp hn).1
  have hrun := nativeShiftCopyObjectRun runtime before source B dest _ hobj hallocation
  rw [hcopy] at hrun
  apply nativeShiftValuesFromFreshRun before source bits bits output _ hbits rfl hn
    (by simp only [output, List.length_map, List.length_range, k, n]) _ hrun
  intro i hi
  have hj : i / 64 < k := by dsimp only [k, wordCount]; omega
  have hj' : i / 64 < (List.range k).length := by simpa only [List.length_range]
  refine ⟨value (i / 64), by
    simp only [output, List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem_range,
      Option.map_some], ?_⟩
  have he : 64 * (i / 64) + i % 64 = i := by omega
  have h := (hword (i / 64) hj).2 (i % 64) (by omega) (by rw [he]; exact hi)
  simpa only [List.getElem_eq_getD (fallback := false), he] using h

open _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem nativeShiftZeroEmpty (runtime : AllocationData) (before : ObjectState)
    (source : Ref 1) (hbits : HasBits before source []) :
    SuccessfulValues (copyObject runtime source) before source [] [] := by
  obtain ⟨B, hobj, hlen, _⟩ := hbits
  have hz : B.len = int 0 := Subtype.ext hlen
  let A : BitVector := ⟨before.memory.arrays.length, int 0, []⟩
  let allocated := rt_emptyHeap runtime before.memory
  have ha : (nativeTupleUndef runtime (⟨[B.len], rfl⟩ : Dims 1)).run before.memory =
      (.ok A, allocated) := by
    rw [hz]
    exact rc_undef_zeros runtime 1 before.memory
  have hrun := nativeShiftCopyObjectRun runtime before source B A allocated hobj ha
  intro result hres
  rw [hrun] at hres ⊢
  rcases hc : (JuliaLean.base.bitarray.Models1Group15.copyto A B).run allocated with ⟨value, after⟩
  cases value with
  | error e =>
    simp only [hc] at hres
    cases hres
  | ok value =>
    simp only [hc] at hres ⊢
    cases hres
    have hi := (List.getElem?_eq_some_iff.mp hobj).choose
    refine ⟨⟨A, rc_addedContains before after A, rfl, fun i h => False.elim (Nat.not_lt_zero i h)⟩,
      ⟨B, ?_, hlen, fun i h => False.elim (Nat.not_lt_zero i h)⟩, ?_⟩
    · change (before.objects ++ [⟨1, A⟩])[source.identity]? = some ⟨1, B⟩
      rwa [List.getElem?_append_left hi]
    · intro h
      have he := congrArg Ref.identity h
      change before.objects.length = source.identity at he
      omega

private theorem nativeShiftZero (runtime : AllocationData) (before : ObjectState)
    (source : Ref 1) (bits : List Bool) (hbits : HasBits before source bits) :
    SuccessfulValues (Model.leftUnsigned runtime source (u64 0)) before source bits (leftBits bits 0) ∧
    SuccessfulValues (Model.rightUnsigned runtime source (u64 0)) before source bits (rightBits bits 0) := by
  have hcopy : SuccessfulValues (copyObject runtime source) before source bits bits := by
    cases bits with
    | nil => exact nativeShiftZeroEmpty runtime before source hbits
    | cons x xs => exact nativeShiftZeroPositive runtime before source (x :: xs) hbits (by simp)
  obtain ⟨B, hobj, _, _⟩ := hbits
  obtain ⟨hl, hr⟩ := nativeShiftZeroDispatch runtime before source B hobj
  have hleft : leftBits bits 0 = bits := by
    apply List.ext_getElem
    · simp only [leftBits, List.length_map, List.length_range]
    · intro i _ hi
      simp only [leftBits, List.getElem_map, List.getElem_range, Nat.add_zero,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hright : rightBits bits 0 = bits := by
    apply List.ext_getElem
    · simp only [rightBits, List.length_map, List.length_range]
    · intro i _ hi
      simp only [rightBits, List.getElem_map, List.getElem_range, Nat.zero_le, ite_true, Nat.sub_zero,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hleft, hright]
  constructor
  · intro r h
    rw [hl] at h ⊢
    exact hcopy r h
  · intro r h
    rw [hr] at h ⊢
    exact hcopy r h

open _root_.JuliaLean.Derived.Topic9.Group5 in
open JuliaLean.Derived.Topic2.Group4 in
private theorem nativeShiftInBoundsFromSlots (runtime : AllocationData) (before : ObjectState)
    (source : Ref 1) (B : BitVector) (bits : List Bool) (count : U64)
    (hsource : ObjectContains before source B) (hbits : HasBits before source bits)
    (hlen : B.len.val = (bits.length : Int)) (hn : bits.length ≤ 9223372036854775807)
    (hpositive : 0 < bits.length) (hnonzero : count ≠ u64 0) (hcount : count.val < B.len.val)
    (leftSlots rightSlots : List (Option U64))
    (hleftLen : leftSlots.length = wordCount bits.length)
    (hrightLen : rightSlots.length = wordCount bits.length)
    (hleft : ∀ i (hi : i < (leftBits bits count.val.toNat).length), ∃ w,
      leftSlots[i / 64]? = some (some w) ∧ packedBit w (i % 64) = (leftBits bits count.val.toNat)[i]'hi)
    (hright : ∀ i (hi : i < (rightBits bits count.val.toNat).length), ∃ w,
      rightSlots[i / 64]? = some (some w) ∧ packedBit w (i % 64) = (rightBits bits count.val.toNat)[i]'hi)
    (hcopyL : (JuliaLean.base.bitarray.Models1Group15.copyChunks before.memory.arrays.length (int 1) B.chunks (int (count.val + 1))
      (int (B.len.val - count.val))).run
        (shiftFreshHeap before.memory (List.replicate (wordCount bits.length) (some (u64 0)))) =
          (.ok (), shiftFreshHeap before.memory leftSlots))
    (hcopyR : (JuliaLean.base.bitarray.Models1Group15.copyChunks before.memory.arrays.length (int (count.val + 1)) B.chunks (int 1)
      (int (B.len.val - count.val))).run
        (shiftFreshHeap before.memory (List.replicate (wordCount bits.length) (some (u64 0)))) =
          (.ok (), shiftFreshHeap before.memory rightSlots)) :
    SuccessfulValues (Model.leftUnsigned runtime source count) before source bits (leftBits bits count.val.toNat) ∧
    SuccessfulValues (Model.rightUnsigned runtime source count) before source bits (rightBits bits count.val.toNat) := by
  let fresh : BitVector := ⟨before.memory.arrays.length, int bits.length, []⟩
  let target : Ref 1 := ⟨before.objects.length⟩
  let slots := List.replicate (wordCount bits.length) (some (u64 0))
  let mid := rc_addedState before (shiftFreshHeap before.memory slots) fresh
  have hobj : ObjectContains mid source B := by
    change (before.objects ++ [⟨1, fresh⟩])[source.identity]? = some ⟨1, B⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hsource).choose]
    exact hsource
  have htarget : ObjectContains mid target fresh := rc_addedContains before _ fresh
  have he : B.len = int bits.length := Subtype.ext (hlen.trans (packedInt_val _ hn).symm)
  have hf := nativeShiftFalsesPositive runtime before bits.length hpositive hn
  change (JuliaLean.base.bitarray.Models1Group16.NativeShift.falsesVector runtime
    (int bits.length)).run before = (.ok target, mid) at hf
  rw [← he] at hf
  obtain ⟨hrunL, hrunR⟩ := nativeShiftFromCopies runtime before mid source target B fresh count
    _ _ hsource hobj htarget hf hnonzero hcount hcopyL hcopyR
  exact ⟨nativeShiftValuesFromFreshRun before source bits _ leftSlots _ hbits
      (by simp only [leftBits, List.length_map, List.length_range]) hn hleftLen hleft hrunL,
    nativeShiftValuesFromFreshRun before source bits _ rightSlots _ hbits
      (by simp only [rightBits, List.length_map, List.length_range]) hn hrightLen hright hrunR⟩

end NativeShiftContract

namespace Layer5

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable


def ShiftAgreesReasonable : Prop :=
  ∀ (xs : List Bool) (i : I64),
    ReasonableInt (xs.length : Int) → ReasonableJInt i →
    xs.length < maxVectorLength →
    _root_.JuliaLean.Proofs.base.bitarray.Layer5.Layer2.ShiftAgrees xs i

theorem ShiftAgreesReasonable_weaken : ShiftAgrees → ShiftAgreesReasonable := by
  intro h xs i _ _ hn
  apply h xs i hn

end Layer5

namespace Layer2

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable


def CircshiftEmptyAgreesReasonable : Prop :=
  ∀ {X : Type} [JuliaLean.base.range.JConvert I64 X] (i : X), OriginalNumericInput i →
    match JuliaLean.base.range.JConvert.convert (T := I64) i with
    | .error _ => True
    | .ok shift =>
      let dest := vectorBits []
      let src : BitVector := ⟨1, int 0, [int 0]⟩
      let state := initWords []
      let out := (bitVectorCircshiftPublic dest src i).run state
      let alias := vectorBits []
      let inplace := (bitVectorCircshiftInPlace
        (fun d s n => bitVectorCircshiftPublic d s n) alias shift).run state
      out.1 = .ok dest ∧ inplace.1 = .ok alias

theorem CircshiftEmptyAgreesReasonable_weaken :
    CircshiftEmptyAgrees → CircshiftEmptyAgreesReasonable := by
  intro h X inst i _
  apply h i

end Layer2

section

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable


def CircshiftNonemptyAgreesReasonable : Prop :=
  ∀ (xs : List Bool) (i : I64),
    ReasonableInt (xs.length : Int) → ReasonableJInt i → xs ≠ [] →
    CircshiftNonemptyAgreesAt xs i

theorem CircshiftNonemptyAgreesReasonable_weaken :
    CircshiftNonemptyAgrees → CircshiftNonemptyAgreesReasonable := by
  intro h
  unfold CircshiftNonemptyAgrees at h
  unfold CircshiftNonemptyAgreesReasonable
  intro xs i _ _ hn
  with_reducible exact h xs i hn

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- A zero native length fails before the model reads either vector. -/
theorem circshiftZeroLengthRun (B : BitVector) (s : State) (hn : B.len = int 0) :
    (bitVectorCircshiftInt copyChunks cloneChunkVector B B (int 0)).run s =
      (.error .divide, s) := by
  simp only [bitVectorCircshiftInt, bne_self_eq_false, Bool.false_eq_true, ite_false, hn]
  rfl

/-- A nonempty mathematical list can encode the native length zero. -/
theorem circshiftWrappedLengthInput :
    ∃ xs : List Bool, xs ≠ [] ∧ (vectorBits xs).len = int 0 := by
  let xs := List.replicate (2 ^ 64) false
  have hlen : xs.length = 2 ^ 64 := List.length_replicate
  refine ⟨xs, ?_, ?_⟩
  · intro hnil
    rw [hnil] at hlen
    contradiction
  · change int xs.length = int 0
    rw [hlen]
    decide

theorem circshiftWrappedLengthRun :
    ∃ xs : List Bool, xs ≠ [] ∧
      (bitVectorCircshiftInt copyChunks cloneChunkVector (vectorBits xs) (vectorBits xs)
        (int 0)).run (initWords (encodeBits xs)) =
        (.error .divide, initWords (encodeBits xs)) := by
  exact circshiftWrappedLengthInput.imp (fun xs h =>
    ⟨h.1, circshiftZeroLengthRun (vectorBits xs) (initWords (encodeBits xs)) h.2⟩)


open JuliaLean.Derived.Topic2.Group4 (shape_run_bind shape_run_pure) in
private theorem circshiftSameRemainderZeroRun (B : BitVector) (s : State) (i : I64)
    (hrem : JInt.remInt i B.len = .ok (int 0)) :
    (bitVectorCircshiftInt copyChunks cloneChunkVector B B i).run s = (.ok B, s) := by
  simp only [bitVectorCircshiftInt, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true,
    ite_false, hrem, shape_run_bind, shape_run_pure, ite_true]

/-- The in-place zero-shift path does not allocate or alter the store. -/
theorem circshiftSameZeroRun (B : BitVector) (s : State) (hn : B.len.val ≠ 0) :
    (bitVectorCircshiftInt copyChunks cloneChunkVector B B (int 0)).run s = (.ok B, s) := by
  have hm : JInt.remInt (int 0) B.len = .ok (int 0) := by
    simp only [JInt.remInt, hn, ite_false, show (int 0).val = 0 from rfl, Int.zero_tmod]
    rfl
  exact circshiftSameRemainderZeroRun B s (int 0) hm

open JuliaLean.Derived.Topic2.Group4 (packedInt_val) in
private theorem circshiftCanonicalRemainder (xs : List Bool) (i : I64)
    (hp : 0 < xs.length) (hn : xs.length ≤ 9223372036854775807) :
    ∃ r : I64, JInt.remInt i (vectorBits xs).len = .ok r ∧
      -(xs.length : Int) < r.val ∧ r.val < xs.length ∧
      normalizedShift i.val xs.length = (if 0 ≤ r.val then r.val else r.val + xs.length).toNat := by
  obtain ⟨hlo, hhi, he⟩ := JuliaLean.BitArrays.RangeSpec.tmod_emod i.val xs.length hp
  let r := int (i.val.tmod xs.length)
  have hr : r.val = i.val.tmod xs.length := by
    change wrapInt .i64 (i.val.tmod (xs.length : Int)) = _
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ i.val.tmod (xs.length : Int) ∧
      i.val.tmod (xs.length : Int) ≤ 9223372036854775807
    omega
  refine ⟨r, ?_, by omega, by omega, ?_⟩
  · have hv : (vectorBits xs).len.val = (xs.length : Int) := packedInt_val _ hn
    simp only [JInt.remInt, hv, show (xs.length : Int) ≠ 0 from by omega, ite_false]
    rfl
  · have hcast : (xs.length : Int) ≠ 0 := by omega
    unfold normalizedShift
    rw [if_neg (fun h => Nat.ne_of_gt hp (beq_iff_eq.mp h))]
    change ((i.val % (xs.length : Int) + xs.length) % (xs.length : Int)).toNat = _
    rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod, he, hr]
    split <;> rw [Int.emod_eq_of_lt] <;> omega

private theorem circshiftRotateSplit (xs : List Bool) (i r : I64)
    (hne : xs ≠ []) (hlo : -(xs.length : Int) < r.val) (hhi : r.val < xs.length)
    (hcount : normalizedShift i.val xs.length =
      (if 0 ≤ r.val then r.val else r.val + xs.length).toNat) :
    rotateRightBits xs i.val =
      if r.val = 0 then xs
      else if 0 < r.val then
        xs.drop (xs.length - r.val.toNat) ++ xs.take (xs.length - r.val.toNat)
      else xs.drop (-r.val).toNat ++ xs.take (-r.val).toNat := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [rotateRightBits, List.isEmpty_cons, Bool.false_eq_true, ite_false, hcount]
    by_cases hz : r.val = 0
    · simp only [hz, Int.le_refl, ite_true, Int.toNat_zero, Nat.sub_zero,
        List.drop_length, List.take_length, List.nil_append]
    · by_cases hp : 0 < r.val
      · simp only [hz, hp, show 0 ≤ r.val by omega, ite_true, ite_false]
      · have hn : ¬ 0 ≤ r.val := by omega
        have hs : (x :: xs).length - (r.val + (x :: xs).length).toNat = (-r.val).toNat := by omega
        simp only [hz, hp, hn, ite_false, hs]


open JuliaLean.Derived.Topic2.Group4 (shape_run_bind shape_run_pure) in
private theorem circshiftCloneRun (s allocated after : State) (size : I64)
    (hsize : (mutableLength 0).run s = (.ok size, s))
    (halloc : (mutableAllocate (some ⟨8, false, false⟩) 0 size).run s = (.ok 1, allocated))
    (hcopy : (forIn (intRange (int 1) size) PUnit.unit (fun j _ => do
      let w ← mutableGet 0 j
      mutableSet 1 w j
      pure (ForInStep.yield PUnit.unit))).run allocated = (.ok PUnit.unit, after)) :
    (cloneChunkVector 0).run s = (.ok 1, after) := by
  simp only [cloneChunkVector, shape_run_bind, hsize, halloc, hcopy, shape_run_pure]

open JuliaLean.Derived.Topic3.Group1 in
open JuliaLean.Derived.Topic2.Group4 in
set_option maxRecDepth 32768 in
theorem circshiftCloneCanonical (words : List U64) (hcap : words.length ≤ 576460752303423488) :
    (cloneChunkVector 0).run (initWords words) =
      (.ok 1, shiftFreshHeap (initWords words) (words.map some)) := by
  let s := initWords words
  let slots : List (Option U64) := List.replicate words.length none
  have hheader : s.arrays[0]? = some ⟨(0, one), int words.length⟩ := by
    change some (⟨(0, one), int (words.map some).length⟩ : MutableVector) = _
    rw [List.length_map]
  have hlen := shiftSingleLengthFrom s 0 0 (int words.length) hheader
  have halloc := shiftFreshAllocate s words.length hcap
  change (mutableAllocate (some ⟨8, false, false⟩) 0 (int words.length)).run s =
    (.ok 1, shiftFreshHeap s slots) at halloc
  have hsize : slots.length = words.length := List.length_replicate
  have hloop := shiftFreshCopyLoop (List.range words.length) words slots hsize (by omega)
    (fun i hi => List.mem_range.mp hi)
  rw [shiftFreshFoldCopy words slots hsize] at hloop
  have hidx := packedObserve_intRange words.length (by omega)
  rw [← hidx] at hloop
  exact circshiftCloneRun s (shiftFreshHeap s slots) (shiftFreshHeap s (words.map some))
    (int words.length) hlen halloc hloop

open JuliaLean.Derived.Topic2.Group4 (shape_run_bind shape_run_pure) in
private theorem circshiftNonzeroFromCopies (B : BitVector) (i r : I64)
    (s cloned middle after : State) (src : Nat)
    (hrem : JInt.remInt i B.len = .ok r) (hne : r ≠ int 0)
    (hclone : (cloneChunkVector B.chunks).run s = (.ok src, cloned))
    (hfirst : (if r > int 0 then copyChunks B.chunks (r + int 1) src (int 1) (B.len - r)
      else copyChunks B.chunks (int 1) src (-r + int 1) (B.len - -r)).run cloned =
        (.ok (), middle))
    (hsecond : (if r > int 0 then copyChunks B.chunks (int 1) src (B.len - r + int 1) r
      else copyChunks B.chunks (B.len - -r + int 1) src (int 1) (-r)).run middle =
        (.ok (), after)) :
    (bitVectorCircshiftInt copyChunks cloneChunkVector B B i).run s = (.ok B, after) := by
  by_cases hp : r > int 0
  · simp only [if_pos hp] at hfirst hsecond
    simp only [bitVectorCircshiftInt, bne_self_eq_false, Bool.false_eq_true, ite_false,
      shape_run_bind, hrem, shape_run_pure, beq_eq_false_iff_ne.mpr hne,
      beq_self_eq_true, ite_true, hclone, hp, hfirst, hsecond]
  · simp only [if_neg hp] at hfirst hsecond
    simp only [bitVectorCircshiftInt, bne_self_eq_false, Bool.false_eq_true, ite_false,
      shape_run_bind, hrem, shape_run_pure, beq_eq_false_iff_ne.mpr hne,
      beq_self_eq_true, ite_true, hp, hclone, hfirst, hsecond]

private def circshiftWitness (xs : List Bool) (i : I64) : Prop :=
  ∃ after : State,
    (bitVectorCircshiftInt copyChunks cloneChunkVector (vectorBits xs) (vectorBits xs) i).run
      (initWords (encodeBits xs)) = (.ok (vectorBits xs), after) ∧
    bitValues after (vectorBits xs) = rotateRightBits xs i.val

open JuliaLean.Derived.Topic2.Group4 (packedInt_val) in
open JuliaLean.Derived.Topic3.Group1 (shiftFreshHeap) in
set_option maxRecDepth 32768 in
private theorem circshiftObserveFromCopies (xs : List Bool) (i r : I64)
    (hne : xs ≠ []) (hn : xs.length ≤ 9223372036854775807)
    (hrem : JInt.remInt i (vectorBits xs).len = .ok r) (hr : r ≠ int 0)
    (hlo : -(xs.length : Int) < r.val) (hhi : r.val < xs.length)
    (hcount : normalizedShift i.val xs.length =
      (if 0 ≤ r.val then r.val else r.val + xs.length).toNat)
    (middle after : State)
    (hfirst : (if r > int 0 then
        copyChunks 0 (r + int 1) 1 (int 1) ((vectorBits xs).len - r)
      else copyChunks 0 (int 1) 1 (-r + int 1) ((vectorBits xs).len - -r)).run
        (shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits xs).map some)) = (.ok (), middle))
    (hsecond : (if r > int 0 then
        copyChunks 0 (int 1) 1 ((vectorBits xs).len - r + int 1) r
      else copyChunks 0 ((vectorBits xs).len - -r + int 1) 1 (int 1) (-r)).run middle =
        (.ok (), after))
    (hbits : bitValues after (vectorBits xs) =
      if r.val > 0 then xs.drop (xs.length - r.val.toNat) ++ xs.take (xs.length - r.val.toNat)
      else xs.drop (-r.val).toNat ++ xs.take (-r.val).toNat) :
    circshiftWitness xs i := by
  have hcap : (encodeBits xs).length ≤ 576460752303423488 := by
    simp only [encodeBits, List.length_map, List.length_range, wordCount]
    omega
  have hc := circshiftCloneCanonical (encodeBits xs) hcap
  have hrun := circshiftNonzeroFromCopies (vectorBits xs) i r (initWords (encodeBits xs))
    (shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits xs).map some)) middle after
    1 hrem hr hc hfirst hsecond
  have hval : r.val ≠ 0 := fun h => hr (Subtype.ext h)
  have href := circshiftRotateSplit xs i r hne hlo hhi hcount
  rw [if_neg hval] at href
  exact ⟨after, hrun, hbits.trans href.symm⟩

end
namespace Layer2

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable


theorem CircshiftEmptyAgreesReasonable_refuted : ¬ CircshiftEmptyAgreesReasonable := by
  intro h
  have bad := h (int 0) (by
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨.i64, int 0, HEq.rfl, by decide⟩))))
  change (Except.error .divide : Except Error BitVector) = .ok (vectorBits []) ∧ _ at bad
  cases bad.1

end Layer2
end JuliaLean.Proofs.base.bitarray


namespace JuliaLean.Proofs.base.bitarray

section

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Derived.Topic2.Group4 JuliaLean.Derived.Topic3.Group1


private def nov21mutation_wordPrefix (target old : List U64) (start : Nat) : Nat → List U64
  | 0 => old
  | count + 1 =>
      (nov21mutation_wordPrefix target old start count).set (start + count)
        (target.getD (start + count) (u64 0))

private theorem nov21mutation_wordPrefix_length (target old : List U64) (start count : Nat) :
    (nov21mutation_wordPrefix target old start count).length = old.length := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [nov21mutation_wordPrefix, List.length_set, ih]

private theorem nov21mutation_wordPrefix_get (target old : List U64) (start count j : Nat)
    (hc : start + count ≤ old.length) :
    (nov21mutation_wordPrefix target old start count).getD j (u64 0) =
      if start ≤ j ∧ j < start + count then target.getD j (u64 0)
      else old.getD j (u64 0) := by
  revert hc
  induction count with
  | zero =>
      intro hc
      simp only [nov21mutation_wordPrefix, Nat.add_zero, if_neg (by omega : ¬ (start ≤ j ∧ j < start))]
  | succ count ih =>
      intro hc
      rw [nov21mutation_wordPrefix,
        dequeWordGetSet _ (start + count) j _
          (by rw [nov21mutation_wordPrefix_length]; omega)]
      by_cases he : start + count = j
      · rw [if_pos he, if_pos (by omega)]
        rw [he]
      · rw [if_neg he, ih (by omega)]
        by_cases hi : start ≤ j ∧ j < start + count
        · rw [if_pos hi, if_pos (by omega)]
        · rw [if_neg hi, if_neg (by omega)]

private theorem nov21mutation_wordPrefix_complete (target old : List U64) (start count : Nat)
    (hlen : target.length = old.length) (hc : start + count ≤ old.length)
    (houtside : ∀ j, j < old.length → ¬ (start ≤ j ∧ j < start + count) →
      old.getD j (u64 0) = target.getD j (u64 0)) :
    nov21mutation_wordPrefix target old start count = target := by
  apply List.ext_getElem
  · rw [nov21mutation_wordPrefix_length, hlen]
  · intro j hj hj'
    have hjold : j < old.length := by
      rw [nov21mutation_wordPrefix_length] at hj
      exact hj
    rw [List.getElem_eq_getD (fallback := u64 0),
      List.getElem_eq_getD (fallback := u64 0),
      nov21mutation_wordPrefix_get target old start count j hc]
    by_cases hi : start ≤ j ∧ j < start + count
    · rw [if_pos hi]
    · rw [if_neg hi]
      exact houtside j hjold hi

private theorem nov21mutation_forIn_append {ι α : Type}
    (action : ι → α → BitMutationM α) (left right : List ι) (initial : α) :
    forIn (left ++ right) initial (fun i previous => do
      let next ← action i previous
      pure (ForInStep.yield next)) = (do
        let middle ← forIn left initial (fun i previous => do
          let next ← action i previous
          pure (ForInStep.yield next))
        forIn right middle (fun i previous => do
          let next ← action i previous
          pure (ForInStep.yield next))) := by
  induction left generalizing initial with
  | nil => simp only [List.nil_append, List.forIn_nil, pure_bind]
  | cons i left ih =>
      simp only [List.cons_append, List.forIn_cons, bind_assoc, pure_bind, ih]

private theorem nov21mutation_forIn_range {α : Type}
    (action : Nat → α → BitMutationM α) (values : Nat → α) (states : Nat → State)
    (count : Nat) :
    (∀ j, j < count →
      (action (j + 1) (values j)).run (states j) =
        (.ok (values (j + 1)), states (j + 1))) →
    (forIn (List.range count) (values 0) (fun j previous => do
      let next ← action (j + 1) previous
      pure (ForInStep.yield next))).run (states 0) =
        (.ok (values count), states count) := by
  induction count with
  | zero => intro _; rfl
  | succ count ih =>
      intro hstep
      have hprefix := ih (fun j hj => hstep j (by omega))
      rw [List.range_succ, nov21mutation_forIn_append]
      simp only [shape_run_bind, hprefix, List.forIn_cons, List.forIn_nil,
        shape_run_bind, hstep count (by omega), shape_run_pure]

private theorem nov21mutation_maskBit (offset bit : Nat) (ho : offset ≤ 64) (hb : bit < 64) :
    packedBit (shl_int u64Max (int offset)) bit = decide (offset ≤ bit) := by
  rw [reversePackedLeft _ offset bit ho hb]
  by_cases hi : offset ≤ bit
  · simp only [hi, ite_true, packedBit_max, show bit - offset < 64 by omega, decide_true]
  · simp only [hi, ite_false, decide_false]

private def nov21mutation_firstWord (source : U64) (offset : Nat) : U64 :=
  or_int (and_int (u64 0) (not_int (shl_int u64Max (int offset))))
    (and_int (shl_int source (int offset))
      (not_int (not_int (shl_int u64Max (int offset)))))

private theorem nov21mutation_firstWord_bit (source : U64) (offset bit : Nat)
    (ho : offset ≤ 64) (hb : bit < 64) :
    packedBit (nov21mutation_firstWord source offset) bit =
      if offset ≤ bit then packedBit source (bit - offset) else false := by
  simp only [nov21mutation_firstWord, packedBit_or, scalar_packedBit_and,
    packedBit_zero, scalar_packedBit_not _ bit hb,
    nov21mutation_maskBit offset bit ho hb, reversePackedLeft source offset bit ho hb]
  by_cases hi : offset ≤ bit <;>
    simp only [hi, ite_true, ite_false, decide_true, decide_false,
      Bool.false_and, Bool.false_or, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false]

private def nov21mutation_lastWord (source : U64) (extent : Nat) : U64 :=
  or_int (and_int (u64 0) (shl_int u64Max (int extent)))
    (and_int source (not_int (shl_int u64Max (int extent))))

private theorem nov21mutation_lastWord_bit (source : U64) (extent bit : Nat)
    (he : extent ≤ 64) (hb : bit < 64) :
    packedBit (nov21mutation_lastWord source extent) bit =
      if bit < extent then packedBit source bit else false := by
  simp only [nov21mutation_lastWord, packedBit_or, scalar_packedBit_and,
    packedBit_zero, scalar_packedBit_not _ bit hb,
    nov21mutation_maskBit extent bit he hb]
  by_cases hi : bit < extent
  · simp only [hi, show ¬ extent ≤ bit by omega, ite_true, decide_false,
      Bool.false_and, Bool.false_or, Bool.not_false, Bool.and_true]
  · simp only [hi, show extent ≤ bit by omega, ite_false, decide_true,
      Bool.false_and, Bool.false_or, Bool.not_true, Bool.and_false]

private theorem nov21mutation_carryBit (low high : U64) (offset bit : Nat)
    (ho : offset ≤ 64) (hb : bit < 64) :
    packedBit (copyPairCarry low high offset) bit =
      if offset ≤ bit then packedBit high (bit - offset)
      else packedBit low (bit + (64 - offset)) := by
  rw [copyPairCarry, packedBit_or,
    copyPairRightBit low (64 - offset) bit (by omega) hb,
    reversePackedLeft high offset bit ho hb]
  by_cases hi : offset ≤ bit
  · simp only [hi, show ¬ bit + (64 - offset) < 64 by omega,
      ite_true, ite_false, Bool.false_or]
  · simp only [hi, show bit + (64 - offset) < 64 by omega,
      ite_true, ite_false, Bool.or_false]

private theorem nov21mutation_copyCarryValue (source : Nat → U64) (value : Nat → Bool)
    (offset count j bit : Nat) (hoff : offset < 64) (hj : 0 < j) (hb : bit < 64)
    (hfit : offset ≤ 64 * j + bit ∧ 64 * j + bit < offset + count)
    (hwords : ∀ w b, b < 64 → 64 * w + b < count →
      packedBit (source w) b = value (64 * w + b)) :
    packedBit (copyPairCarry (source (j - 1)) (source j) offset) bit =
      value (64 * j + bit - offset) := by
  rw [nov21mutation_carryBit _ _ offset bit (by omega) hb]
  by_cases hp : offset ≤ bit
  · rw [if_pos hp, hwords j (bit - offset) (by omega) (by omega)]
    congr 1
    omega
  · rw [if_neg hp, hwords (j - 1) (bit + (64 - offset)) (by omega) (by omega)]
    congr 1
    omega

private theorem nov21mutation_forwardRun
    (dest src : Nat) (posD posS count kd0 kd1 ks0 ks1 ld0 ld1 ls0 ls1 : I64)
    (mask first middle last oldFirst oldLast : U64) (before afterFirst afterLoop out : State)
    (hcount : (count == int 0) = false)
    (halias : ¬ (dest = src ∧ posD > posS))
    (hD0 : getChunksId posD = (kd0, ld0))
    (hD1 : getChunksId (posD + count - int 1) = (kd1, ld1))
    (hS0 : getChunksId posS = (ks0, ls0))
    (hS1 : getChunksId (posS + count - int 1) = (ks1, ls1))
    (hD : (kd1 - kd0 == int 0) = false)
    (hmask : copyPairSourceMask ks0 ks1 ls0 ls1 = mask)
    (hg : (glueSrcBitChunks src ks0 ks1 mask ls0).run before =
      (.ok first, before))
    (hr0 : (mutableGet dest kd0).run before = (.ok oldFirst, before))
    (hw0 : (mutableSet dest
      (or_int (and_int oldFirst (not_int (shl_int u64Max ld0)))
        (and_int (shl_int first ld0) (not_int (not_int (shl_int u64Max ld0)))))
      kd0).run before = (.ok (), afterFirst))
    (hloop : (forIn (intRange (int 1) (kd1 - kd0 - int 1)) first (fun i previous => do
      let next ← glueSrcBitChunks src (ks0 + i) ks1 mask ls0
      mutableSet dest
        (or_int (lshr_int previous (int 64 - ld0)) (shl_int next ld0)) (kd0 + i)
      pure (ForInStep.yield next))).run afterFirst = (.ok middle, afterLoop))
    (hlast : ((if ks1 ≥ ks0 + (kd1 - kd0) then
        glueSrcBitChunks src (ks0 + (kd1 - kd0)) ks1 mask ls0
      else pure (u64 0)) : BitMutationM U64).run afterLoop = (.ok last, afterLoop))
    (hr1 : (mutableGet dest kd1).run afterLoop = (.ok oldLast, afterLoop))
    (hw1 : (mutableSet dest
      (or_int (and_int oldLast (shl_int u64Max (ld1 + int 1)))
        (and_int (or_int (lshr_int middle (int 64 - ld0)) (shl_int last ld0))
          (not_int (shl_int u64Max (ld1 + int 1))))) kd1).run afterLoop = (.ok (), out)) :
    (copyChunks dest posD src posS count).run before = (.ok (), out) := by
  rw [← hmask] at hg hloop hlast
  cases hS : ks1 - ks0 == int 0
  all_goals
    simp only [copyPairSourceMask, hS, Bool.false_eq_true, ite_true, ite_false] at hg hloop hlast
    by_cases hfinal : ks1 ≥ ks0 + (kd1 - kd0)
    all_goals
      simp only [hfinal, ite_true, ite_false] at hlast
      simp only [copyChunks, hcount, Bool.false_eq_true, ite_false, halias, dite_false,
        hD0, hD1, hS0, hS1, hD, hS, hfinal, ite_true, shape_run_bind, hg, hr0, hw0,
        hloop, hlast, hr1, hw1, shape_run_pure]

private theorem nov21mutation_nativeCopyEnd (start count : Nat) (hc : 0 < count)
    (hfit : start + count ≤ 9223372036854775807) :
    int ((start + 1 : Nat) : Int) + int (count : Int) - int 1 =
      int ((start + count : Nat) : Int) := by
  rw [packedInt_add, dequeIntSub]
  exact congrArg int (by omega)

private theorem nov21mutation_nativeCopyChunks (start count : Nat) (hc : 0 < count)
    (hfit : start + count ≤ 9223372036854775807) :
    getChunksId (int ((start + 1 : Nat) : Int)) =
      (int ((start / 64 + 1 : Nat) : Int), int ((start % 64 : Nat) : Int)) ∧
    getChunksId (int ((start + 1 : Nat) : Int) + int (count : Int) - int 1) =
      (int (((start + count - 1) / 64 + 1 : Nat) : Int), int (((start + count - 1) % 64 : Nat) : Int)) := by
  refine ⟨scalar_chunks_nat start (by omega), ?_⟩
  rw [nov21mutation_nativeCopyEnd start count hc hfit]
  have hi := scalar_chunks_nat (start + count - 1) (by omega)
  rwa [show start + count - 1 + 1 = start + count by omega] at hi

open JuliaLean.Proofs.base.int in
private theorem nov21mutation_nonnegativeShifts (amount : I64) (h : 0 ≤ amount.val) :
    (∀ word : U64, shl_Int word amount = shl_int word amount) ∧
    (∀ word : U64, lshr_Int word amount = lshr_int word amount) := by
  have hh : le_BitSigned (JuliaLean.base.int.lit .i64 0) amount = true := by
    rw [le_zero_eq]
    exact decide_eq_true h
  constructor
  · intro word
    simp only [shl_Int, hh, ifelse, ite_true, shl_BitInteger_BitUnsigned]
    apply Subtype.ext
    rw [shl_int_val, shl_int_val, pattern_unsigned]
  · intro word
    simp only [lshr_Int, hh, ifelse, ite_true, lshr_BitInteger_BitUnsigned]
    apply Subtype.ext
    rw [lshr_int_val, lshr_int_val, pattern_unsigned]

private theorem nov21mutation_shiftCountBounds (n : Nat) (hn : n < 64) :
    0 ≤ (int (n : Int)).val ∧ 0 ≤ (int (n : Int) + int 1).val ∧
      0 ≤ (int 64 - int (n : Int)).val := by
  have hinc : int (n : Int) + int 1 = int ((n + 1 : Nat) : Int) := by
    rw [packedInt_add, Int.natCast_add, Int.natCast_one]
  have hsub : int 64 - int (n : Int) = int ((64 - n : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    omega
  rw [hinc, hsub, packedInt_val n (by omega), packedInt_val (n + 1) (by omega),
    packedInt_val (64 - n) (by omega)]
  omega

private theorem nov21mutation_signedGlue (src : Nat) (k last : I64) (mask : U64) (n : Nat)
    (hn : n < 64) :
    JuliaLean.base.bitarray.Models1Group15.glueSrcBitChunks src k last mask (int (n : Int)) =
      glueSrcBitChunks src k last mask (int (n : Int)) := by
  have h := nov21mutation_shiftCountBounds n hn
  simp only [JuliaLean.base.bitarray.Models1Group15.glueSrcBitChunks, glueSrcBitChunks,
    (nov21mutation_nonnegativeShifts _ h.1).2, (nov21mutation_nonnegativeShifts _ h.2.2).1]

private theorem nov21mutation_signedCopy (dest src posD posS count : Nat) (hc : 0 < count)
    (hd : posD + count ≤ 9223372036854775807)
    (hs : posS + count ≤ 9223372036854775807) (hne : dest ≠ src) :
    JuliaLean.base.bitarray.Models1Group15.copyChunks dest (int ((posD + 1 : Nat) : Int)) src
      (int ((posS + 1 : Nat) : Int)) (int count) =
    copyChunks dest (int ((posD + 1 : Nat) : Int)) src
      (int ((posS + 1 : Nat) : Int)) (int count) := by
  have hD := nov21mutation_nativeCopyChunks posD count hc hd
  have hS := nov21mutation_nativeCopyChunks posS count hc hs
  have hn := fillPositiveLength count hc (by omega)
  have ha : ¬ (dest = src ∧ int ((posD + 1 : Nat) : Int) > int ((posS + 1 : Nat) : Int)) :=
    fun h => hne h.1
  have d₀ := nov21mutation_shiftCountBounds (posD % 64) (Nat.mod_lt _ (by decide))
  have d₁ := nov21mutation_shiftCountBounds ((posD + count - 1) % 64) (Nat.mod_lt _ (by decide))
  have s₀ := nov21mutation_shiftCountBounds (posS % 64) (Nat.mod_lt _ (by decide))
  have s₁ := nov21mutation_shiftCountBounds ((posS + count - 1) % 64) (Nat.mod_lt _ (by decide))
  have hG (k last : I64) (mask : U64) :=
    nov21mutation_signedGlue src k last mask (posS % 64) (Nat.mod_lt _ (by decide))
  simp only [JuliaLean.base.bitarray.Models1Group15.copyChunks, copyChunks, hn, ha,
    Bool.false_eq_true, ite_false, dite_false, hD.1, hD.2, hS.1, hS.2,
    (nov21mutation_nonnegativeShifts _ d₀.1).1, (nov21mutation_nonnegativeShifts _ d₀.2.2).2,
    (nov21mutation_nonnegativeShifts _ d₁.2.1).1,
    (nov21mutation_nonnegativeShifts _ s₀.1).1, (nov21mutation_nonnegativeShifts _ s₁.2.1).1, hG]

private theorem nov21mutation_copyOne
    (before after : State) (dest source destPos srcPos count : Nat)
    (old aligned : U64) (hc : 0 < count)
    (hd : destPos % 64 + count ≤ 64)
    (hfitD : destPos + count ≤ 9223372036854775807)
    (hfitS : srcPos + count ≤ 9223372036854775807)
    (hne : dest ≠ source)
    (hread : (mutableGet dest (int ((destPos / 64 + 1 : Nat) : Int))).run before =
      (.ok old, before))
    (hwrite : (mutableSet dest (copyPairPaste old aligned (destPos % 64) count)
      (int ((destPos / 64 + 1 : Nat) : Int))).run before = (.ok (), after))
    (hg : let ks := int ((srcPos / 64 + 1 : Nat) : Int)
      let ke := int (((srcPos + count - 1) / 64 + 1 : Nat) : Int)
      let start := int ((srcPos % 64 : Nat) : Int)
      let stop := int (((srcPos + count - 1) % 64 : Nat) : Int)
      (glueSrcBitChunks source ks ke (copyPairSourceMask ks ke start stop) start).run
        before = (.ok aligned, before)) :
    (copyChunks dest (int ((destPos + 1 : Nat) : Int)) source
      (int ((srcPos + 1 : Nat) : Int)) (int count)).run before = (.ok (), after) := by
  have hdst := nov21mutation_nativeCopyChunks destPos count hc hfitD
  have hsrc := nov21mutation_nativeCopyChunks srcPos count hc hfitS
  have he : (destPos + count - 1) / 64 = destPos / 64 := by omega
  have hb : (destPos + count - 1) % 64 = destPos % 64 + count - 1 := by omega
  rw [he, hb] at hdst
  exact copyPairOneRun _ _ _ _ count (destPos % 64) _ _ _ _ _ _ _ old aligned
    hc hd (fun h => hne h.1) hdst.1 hdst.2 hsrc.1 hsrc.2 hg hread hwrite

set_option maxRecDepth 32768 in
private theorem nov21mutation_gather (heap : List (Option U64) → State) (src : Nat)
    (bits : List Bool) (hread : NativeShiftContract.CopyReadable heap src bits)
    (start count j : Nat) (hc : 0 < count) (hend : start + count ≤ bits.length)
    (hj : start / 64 + j ≤ (start + count - 1) / 64)
    (hn : bits.length ≤ 9223372036854775807) :
    let first := int ((start / 64 + 1 : Nat) : Int)
    let last := int (((start + count - 1) / 64 + 1 : Nat) : Int)
    let offset := int ((start % 64 : Nat) : Int)
    let final := int (((start + count - 1) % 64 : Nat) : Int)
    ∃ word,
      (∀ slots, (glueSrcBitChunks src (first + int j) last
        (copyPairSourceMask first last offset final) offset).run
        (heap slots) = (.ok word, heap slots)) ∧
      ∀ bit (hb : bit < 64) (_ : j * 64 + bit < count) (hi : start + j * 64 + bit < bits.length),
        packedBit word bit = bits[start + j * 64 + bit]'hi := by
  let first := start / 64
  let last := (start + count - 1) / 64
  let offset := start % 64
  let final := (start + count - 1) % 64
  have hoff : offset < 64 := Nat.mod_lt _ (by decide)
  have he : 64 * first + offset = start := by dsimp only [first, offset]; omega
  have hl : 64 * last + final + 1 = start + count := by dsimp only [last, final]; omega
  have hf : last + 1 ≤ 9223372036854775807 := by dsimp only [last]; omega
  dsimp only
  have hi : int ((start / 64 + 1 : Nat) : Int) + int (j : Int) =
      int ((first + j + 1 : Nat) : Int) := by
    rw [packedInt_add]
    apply congrArg int
    dsimp only [first]
    omega
  rw [hi]
  change ∃ word : U64, (∀ slots, (glueSrcBitChunks src
    (int ((first + j + 1 : Nat) : Int)) (int ((last + 1 : Nat) : Int))
    (copyPairSourceMask (int ((first + 1 : Nat) : Int)) (int ((last + 1 : Nat) : Int))
      (int offset) (int final)) (int offset)).run (heap slots) = (.ok word, heap slots)) ∧ _
  by_cases hsame : last = first
  · have hz : j = 0 := by change first + j ≤ last at hj; omega
    have hinc : int final + int 1 = int ((final + 1 : Nat) : Int) := by
      rw [packedInt_add, Int.natCast_add, Int.natCast_one]
    have hmask : copyPairSourceMask (int ((first + 1 : Nat) : Int))
        (int ((first + 1 : Nat) : Int)) (int offset) (int final) =
        and_int (shl_int u64Max (int offset)) (not_int (shl_int u64Max (int ((final + 1 : Nat) : Int)))) := by
      simp only [copyPairSourceMask, shape_int_sub_self, beq_self_eq_true, ite_true, hinc]
    subst j
    rw [hsame, Nat.add_zero, hmask]
    obtain ⟨word, hrun, hword⟩ := NativeShiftContract.nativeShiftGatherClipped heap src bits
      hread first offset (final + 1) (by omega) hoff
      (by dsimp only [final]; omega)
    refine ⟨word, hrun, ?_⟩
    intro bit hb hcount hi
    have hx := hword bit hb (by omega) (by omega)
    simpa only [List.getElem_eq_getD (fallback := false), Nat.zero_mul, Nat.add_zero, he] using hx
  · have hlt : first < last := by dsimp only [first, last] at *; omega
    have hne : (int ((last + 1 : Nat) : Int) - int ((first + 1 : Nat) : Int) == int 0) = false := by
      have heq : int ((last + 1 : Nat) : Int) - int ((first + 1 : Nat) : Int) =
          int ((last - first : Nat) : Int) := by
        rw [dequeIntSub]
        apply congrArg int
        omega
      rw [heq]
      exact fillPositiveLength _ (by omega) (by omega)
    have hmask : copyPairSourceMask (int ((first + 1 : Nat) : Int)) (int ((last + 1 : Nat) : Int))
        (int offset) (int final) = shl_int u64Max (int offset) := by
      simp only [copyPairSourceMask, hne, Bool.false_eq_true, ite_false]
    rw [hmask]
    obtain ⟨word, hrun, hword⟩ := NativeShiftContract.nativeShiftGather heap src bits
      hread (first + j) last offset hf hj (by omega) hoff
    refine ⟨word, hrun, ?_⟩
    intro bit hb hcount hbit
    have hfinal : final < 64 := Nat.mod_lt _ (by decide)
    have hx := hword bit hb (by omega) (by omega)
    have hindex : 64 * (first + j) + offset + bit = start + j * 64 + bit := by omega
    simpa only [List.getElem_eq_getD (fallback := false), hindex] using hx

private theorem nov21mutation_gatherTable (heap : List (Option U64) → State) (src : Nat)
    (bits : List Bool) (hread : NativeShiftContract.CopyReadable heap src bits)
    (start count : Nat) (hc : 0 < count) (hend : start + count ≤ bits.length)
    (hn : bits.length ≤ 9223372036854775807) :
    let first := int ((start / 64 + 1 : Nat) : Int)
    let last := int (((start + count - 1) / 64 + 1 : Nat) : Int)
    let offset := int ((start % 64 : Nat) : Int)
    let final := int (((start + count - 1) % 64 : Nat) : Int)
    ∃ words : Nat → U64,
      (∀ j slots, start / 64 + j ≤ (start + count - 1) / 64 →
        (glueSrcBitChunks src (first + int j) last
          (copyPairSourceMask first last offset final) offset).run
          (heap slots) = (.ok (words j), heap slots)) ∧
      (∀ j, (start + count - 1) / 64 < start / 64 + j → words j = u64 0) ∧
      (∀ j bit, bit < 64 → j * 64 + bit < count →
        packedBit (words j) bit = bits.getD (start + j * 64 + bit) false) := by
  classical
  let gather := fun j hj => nov21mutation_gather heap src bits hread start count j hc hend hj hn
  let words (j : Nat) := if hj : start / 64 + j ≤ (start + count - 1) / 64
    then Classical.choose (gather j hj) else u64 0
  refine ⟨words, ?_, ?_, ?_⟩
  · intro j slots hj
    rw [show words j = Classical.choose (gather j hj) by simp only [words, dif_pos hj]]
    exact (Classical.choose_spec (gather j hj)).1 slots
  · intro j hj
    simp only [words, dif_neg (Nat.not_le_of_lt hj)]
  · intro j bit hb hcount
    have hj : start / 64 + j ≤ (start + count - 1) / 64 := by omega
    have hi : start + j * 64 + bit < bits.length := by omega
    rw [show words j = Classical.choose (gather j hj) by simp only [words, dif_pos hj],
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact (Classical.choose_spec (gather j hj)).2 bit hb hcount hi

private theorem nov21mutation_copyOneBits
    (heap : List (Option U64) → State) (dest src : Nat) (bits : List Bool)
    (hsource : NativeShiftContract.CopyReadable heap src bits)
    (slots : List (Option U64)) (destPos srcPos count : Nat) (old : U64)
    (hc : 0 < count) (hd : destPos % 64 + count ≤ 64)
    (hfit : destPos + count ≤ 9223372036854775807) (hsrc : srcPos + count ≤ bits.length)
    (hbitsFit : bits.length ≤ 9223372036854775807) (hne : dest ≠ src)
    (hread : (mutableGet dest (int ((destPos / 64 + 1 : Nat) : Int))).run (heap slots) =
      (.ok old, heap slots))
    (hwrite : ∀ word, (mutableSet dest word (int ((destPos / 64 + 1 : Nat) : Int))).run
      (heap slots) = (.ok (), heap (slots.set (destPos / 64) (some word)))) :
    ∃ word, (copyChunks dest (int ((destPos + 1 : Nat) : Int)) src
      (int ((srcPos + 1 : Nat) : Int)) (int count)).run (heap slots) =
        (.ok (), heap (slots.set (destPos / 64) (some word))) ∧
      ∀ bit, bit < 64 → packedBit word bit =
        if destPos % 64 ≤ bit ∧ bit < destPos % 64 + count then
          bits.getD (srcPos + (bit - destPos % 64)) false
        else packedBit old bit := by
  obtain ⟨aligned, hrun, haligned⟩ :=
    nov21mutation_gather heap src bits hsource srcPos count 0 hc hsrc (by omega) hbitsFit
  have hrun := hrun slots
  change (glueSrcBitChunks src _ _ _ _).run _ = _ at hrun
  simp only [Int.natCast_zero, shape_int_add_zero] at hrun
  simp only [Nat.zero_mul, Nat.add_zero] at haligned
  refine ⟨copyPairPaste old aligned (destPos % 64) count,
    nov21mutation_copyOne _ _ dest src destPos srcPos count old aligned
      hc hd hfit (by omega) hne hread (hwrite _) hrun, ?_⟩
  intro bit hb
  rw [copyPairPasteBit _ _ _ _ bit hd hb]
  by_cases hcopy : destPos % 64 ≤ bit ∧ bit < destPos % 64 + count
  · simp only [if_pos hcopy]
    rw [haligned _ (by omega) (by omega) (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · simp only [if_neg hcopy]


private theorem nov21mutation_glueFromReads (src k last offset : Nat) (mask low : U64)
    (before : State) (hfit : last + 1 ≤ 9223372036854775807)
    (hk : k ≤ last) (hoffset : offset < 64)
    (hread : (mutableGet src (int ((k + 1 : Nat) : Int))).run before = (.ok low, before))
    (hhigh : k < last ∧ 0 < offset →
      ∃ high, (mutableGet src (int ((k + 2 : Nat) : Int))).run before = (.ok high, before)) :
    ∃ word,
      (glueSrcBitChunks src (int ((k + 1 : Nat) : Int)) (int ((last + 1 : Nat) : Int))
        mask (int (offset : Int))).run before = (.ok word, before) ∧
      if h : k < last ∧ 0 < offset then
        ∃ high, (mutableGet src (int ((k + 2 : Nat) : Int))).run before = (.ok high, before) ∧
          word = or_int (lshr_int (and_int low mask) (int (offset : Int)))
            (shl_int (and_int high (not_int mask)) (int ((64 - offset : Nat) : Int)))
      else word = lshr_int (and_int low mask) (int (offset : Int)) := by
  have hcond :
      (int ((last + 1 : Nat) : Int) > int ((k + 1 : Nat) : Int) ∧ int (offset : Int) > int 0) ↔
        (k < last ∧ 0 < offset) := by
    change ((int ((k + 1 : Nat) : Int)).val < (int ((last + 1 : Nat) : Int)).val ∧
      0 < (int (offset : Int)).val) ↔ _
    rw [packedInt_val (k + 1) (by omega), packedInt_val (last + 1) hfit,
      packedInt_val offset (by omega)]
    omega
  by_cases h : k < last ∧ 0 < offset
  · obtain ⟨high, hhigh⟩ := hhigh h
    have hnext : int ((k + 1 : Nat) : Int) + int 1 = int ((k + 2 : Nat) : Int) := by
      rw [packedInt_add]
      congr 1
    have hshift : int 64 - int (offset : Int) = int ((64 - offset : Nat) : Int) := by
      rw [dequeIntSub]
      congr 1
      omega
    refine ⟨or_int (lshr_int (and_int low mask) (int offset))
      (shl_int (and_int high (not_int mask)) (int ((64 - offset : Nat) : Int))), ?_, ?_⟩
    · have hpos := hcond.mpr h
      simp only [glueSrcBitChunks, shape_run_bind, hread, hpos, true_and, ite_true,
        hnext, hhigh, hshift, shape_run_pure]
    · simp only [dif_pos h]
      exact ⟨high, hhigh, rfl⟩
  · refine ⟨lshr_int (and_int low mask) (int offset), ?_, ?_⟩
    · have hneg : ¬ (int ((last + 1 : Nat) : Int) > int ((k + 1 : Nat) : Int) ∧
          int (offset : Int) > int 0) := fun hn => h (hcond.mp hn)
      simp only [glueSrcBitChunks, shape_run_bind, hread, hneg, ite_false, shape_run_pure]
    · simp only [dif_neg h]

private theorem nov21mutation_leftWindow (xs : List Bool) (count chunk : Nat)
    (hc : count < xs.length) :
    copyPairSlice xs (count + chunk * 64) =
      packedPrefix (shiftLeftBits xs count) chunk 64 := by
  apply packedBit_ext
  intro bit hb
  rw [copyPairSliceBit xs (count + chunk * 64) bit hb,
    packedWord_bit _ chunk bit hb, shiftSingleLeftGet xs count _ hc]
  by_cases hi : chunk * 64 + bit < xs.length - count
  · rw [if_pos hi]
    congr 1
    omega
  · rw [if_neg hi]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

private theorem nov21mutation_firstWord_zero (source : U64) :
    nov21mutation_firstWord source 0 = source := by
  apply packedBit_ext
  intro bit hb
  rw [nov21mutation_firstWord_bit source 0 bit (by decide) hb,
    if_pos (by omega), Nat.sub_zero]

private theorem nov21mutation_leftLast (xs : List Bool) (count chunk extent : Nat)
    (hc : count < xs.length) (he : extent ≤ 64)
    (hlen : xs.length - count = chunk * 64 + extent) :
    nov21mutation_lastWord (copyPairSlice xs (count + chunk * 64)) extent =
      packedPrefix (shiftLeftBits xs count) chunk 64 := by
  apply packedBit_ext
  intro bit hb
  rw [nov21mutation_lastWord_bit _ extent bit he hb,
    packedWord_bit _ chunk bit hb, shiftSingleLeftGet xs count _ hc]
  by_cases hi : bit < extent
  · rw [if_pos hi, if_pos (by omega), copyPairSliceBit xs (count + chunk * 64) bit hb]
    congr 1
    omega
  · rw [if_neg hi, if_neg (by omega)]

private theorem nov21mutation_leftOutside (xs : List Bool) (count chunk : Nat)
    (hc : count < xs.length) (hj : xs.length - count ≤ chunk * 64) :
    packedPrefix (shiftLeftBits xs count) chunk 64 = u64 0 := by
  apply packedBit_ext
  intro bit hb
  rw [packedWord_bit _ chunk bit hb, shiftSingleLeftGet xs count _ hc,
    if_neg (by omega), packedBit_zero]

private theorem nov21mutation_leftPrefixEncoding (xs : List Bool) (count : Nat)
    (hc : count < xs.length) :
    nov21mutation_wordPrefix (encodeBits (shiftLeftBits xs count))
      (encodeBits (List.replicate xs.length false)) 0 (wordCount (xs.length - count)) =
      encodeBits (shiftLeftBits xs count) := by
  apply nov21mutation_wordPrefix_complete
  · simp only [packedEncoded_length, shiftSingleLeftLength, List.length_replicate]
  · simp only [Nat.zero_add, packedEncoded_length, List.length_replicate]
    unfold wordCount
    omega
  · intro j hj houtside
    have hj' : j < wordCount xs.length := by
      simpa only [packedEncoded_length, List.length_replicate] using hj
    have hafter : wordCount (xs.length - count) ≤ j := by
      simp only [Nat.zero_le, Nat.zero_add, true_and] at houtside
      omega
    rw [shiftNearZerosGet,
      shiftNearEncodedGet (shiftLeftBits xs count) j
        (by rw [shiftSingleLeftLength]; exact hj'),
      nov21mutation_leftOutside xs count j hc (by unfold wordCount at hafter; omega)]

private theorem nov21mutation_freshReadSource (xs : List Bool) (words : List U64)
    (hn : xs.length ≤ 9223372036854775807) :
    ∀ chunk, chunk < wordCount xs.length →
      (mutableGet 0 (int ((chunk + 1 : Nat) : Int))).run
        (shiftFreshHeap (initWords (encodeBits xs)) (words.map some)) =
      (.ok (packedPrefix xs chunk 64),
        shiftFreshHeap (initWords (encodeBits xs)) (words.map some)) := by
  intro chunk hchunk
  have h := shiftFreshSource (encodeBits xs) (words.map some) chunk
    (packedEncoded_lengthBound xs hn) (by rw [packedEncoded_length]; exact hchunk)
  rw [shiftNearEncodedGet xs chunk hchunk] at h
  exact h

private theorem nov21mutation_leftGather (xs : List Bool) (count j : Nat)
    (words : List U64) (hn : xs.length ≤ 9223372036854775807)
    (hc : count + j * 64 < xs.length) :
    (glueSrcBitChunks 0
      (int ((count / 64 + 1 : Nat) : Int) + int j)
      (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
      (shl_int u64Max (int ((count % 64 : Nat) : Int)))
      (int ((count % 64 : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs)) (words.map some)) =
      (.ok (copyPairSlice xs (count + j * 64)),
        shiftFreshHeap (initWords (encodeBits xs)) (words.map some)) := by
  have h := shiftWindowHighGatherRun xs (count + j * 64) 0
    (shiftFreshHeap (initWords (encodeBits xs)) (words.map some)) hn hc
    (nov21mutation_freshReadSource xs words hn)
  have hdiv : (count + j * 64) / 64 + 1 = count / 64 + 1 + j := by omega
  have hmod : (count + j * 64) % 64 = count % 64 := by omega
  rw [hdiv, hmod] at h
  rw [packedInt_add]
  exact h

private def nov21mutation_copyStep (read : BitMutationM U64)
    (write : U64 → BitMutationM Unit) : BitMutationM U64 := do
  let w ← read
  write w
  pure w

private theorem nov21mutation_copyStepFromRuns (read : BitMutationM U64)
    (write : U64 → BitMutationM Unit) (s out : State) (next : U64)
    (hr : read.run s = (.ok next, s)) (hw : (write next).run s = (.ok (), out)) :
    (nov21mutation_copyStep read write).run s = (.ok next, out) := by
  simp only [nov21mutation_copyStep, shape_run_bind, hr, hw, shape_run_pure]

private theorem nov21mutation_spanningLoop (dest src : Nat) (kd ks last offset srcOffset maskCount : I64)
    (mask : U64) (delta dOffset : Nat) (hdelta : 0 < delta) (hbit : dOffset ≤ 64)
    (hcount : maskCount = int delta) (hoffset : offset = int dOffset)
    (hfit : delta ≤ 9223372036854775807)
    (words : Nat → U64) (heap : Nat → State)
    (hread : ∀ j, j < delta →
      (glueSrcBitChunks src (ks + int j) last mask srcOffset).run (heap j) =
        (.ok (words j), heap j))
    (hwrite : ∀ j, 0 < j → j < delta →
      (mutableSet dest (copyPairCarry (words (j - 1)) (words j) dOffset)
        (kd + int j)).run (heap j) = (.ok (), heap (j + 1))) :
    (forIn (intRange (int 1) (maskCount - int 1)) (words 0) (fun i prev => do
      let next ← glueSrcBitChunks src (ks + i) last mask srcOffset
      mutableSet dest (or_int (lshr_int prev (int 64 - offset)) (shl_int next offset)) (kd + i)
      pure (ForInStep.yield next))).run (heap 1) = (.ok (words (delta - 1)), heap delta) := by
  subst maskCount offset
  let action (j : Nat) (prev : U64) := nov21mutation_copyStep
    (glueSrcBitChunks src (ks + int j) last mask srcOffset)
    (fun next => mutableSet dest (copyPairCarry prev next dOffset) (kd + int j))
  have hstep (j : Nat) (hj : j < delta - 1) :
      (action (j + 1) (words j)).run (heap (j + 1)) =
        (.ok (words (j + 1)), heap (j + 2)) := by
    apply nov21mutation_copyStepFromRuns
    · exact hread (j + 1) (by omega)
    · simpa only [show j + 1 - 1 = j by omega] using hwrite (j + 1) (by omega) (by omega)
  have h := nov21mutation_forIn_range action words (fun j => heap (j + 1)) (delta - 1) hstep
  have he : int delta - int 1 = int ((delta - 1 : Nat) : Int) := by
    rw [dequeIntSub]
    exact congrArg int (by omega)
  rw [he, packedObserve_intRange (delta - 1) (by omega), List.forIn_map]
  rw [show delta - 1 + 1 = delta by omega] at h
  have hshift : int 64 - int (dOffset : Int) = int ((64 - dOffset : Nat) : Int) := by
    rw [dequeIntSub]
    exact congrArg int (by omega)
  rw [hshift]
  simpa only [action, nov21mutation_copyStep, copyPairCarry, bind_assoc, pure_bind] using h

set_option maxRecDepth 32768 in
private theorem nov21mutation_spanningRun (dest src : Nat) (posD posS count : I64)
    (kd0 kd1 ks0 ks1 : I64) (offset extent : Nat) (ls0 ls1 : I64) (mask : U64)
    (delta : Nat) (hdelta : 0 < delta) (hfit : delta ≤ 9223372036854775807)
    (ho : offset ≤ 64) (he : 0 < extent ∧ extent ≤ 64)
    (hcount : (count == int 0) = false) (hne : dest ≠ src)
    (hD0 : getChunksId posD = (kd0, int offset))
    (hD1 : getChunksId (posD + count - int 1) = (kd1, int ((extent - 1 : Nat) : Int)))
    (hS0 : getChunksId posS = (ks0, ls0))
    (hS1 : getChunksId (posS + count - int 1) = (ks1, ls1))
    (hspan : kd1 - kd0 = int delta)
    (hmask : copyPairSourceMask ks0 ks1 ls0 ls1 = mask)
    (words : Nat → U64) (heap : Nat → State) (oldFirst oldLast : U64)
    (hread0 : (mutableGet dest kd0).run (heap 0) = (.ok oldFirst, heap 0))
    (hread1 : (mutableGet dest kd1).run (heap delta) = (.ok oldLast, heap delta))
    (hgather : ∀ j stage, j ≤ delta → ks1 ≥ ks0 + int j →
      (glueSrcBitChunks src (ks0 + int j) ks1 mask ls0).run (heap stage) =
        (.ok (words j), heap stage))
    (hmain : ∀ j, j < delta → ks1 ≥ ks0 + int j)
    (hzero : ¬ ks1 ≥ ks0 + int delta → words delta = u64 0)
    (hwrite0 : (mutableSet dest (copyPairPaste oldFirst (words 0) offset (64 - offset)) kd0).run
      (heap 0) = (.ok (), heap 1))
    (hwrite : ∀ j, 0 < j → j < delta →
      (mutableSet dest (copyPairCarry (words (j - 1)) (words j) offset)
        (kd0 + int j)).run (heap j) = (.ok (), heap (j + 1)))
    (hwrite1 : (mutableSet dest
      (copyPairPaste oldLast (copyPairCarry (words (delta - 1)) (words delta) offset) 0 extent) kd1).run
      (heap delta) = (.ok (), heap (delta + 1))) :
    (copyChunks dest posD src posS count).run (heap 0) = (.ok (), heap (delta + 1)) := by
  have hg := hgather 0 0 (Nat.zero_le _) (hmain 0 hdelta)
  simp only [Int.natCast_zero, shape_int_add_zero] at hg
  have hloop := nov21mutation_spanningLoop dest src kd0 ks0 ks1 (int offset) ls0
    (kd1 - kd0) mask delta offset hdelta ho hspan rfl hfit words heap
    (fun j hj => hgather j j (by omega) (hmain j hj)) hwrite
  have hlast : ((if ks1 ≥ ks0 + (kd1 - kd0) then
      glueSrcBitChunks src (ks0 + (kd1 - kd0)) ks1 mask ls0
      else pure (u64 0)) : BitMutationM U64).run (heap delta) = (.ok (words delta), heap delta) := by
    rw [hspan]
    by_cases h : ks1 ≥ ks0 + int delta
    · rw [if_pos h]
      exact hgather delta delta (Nat.le_refl _) h
    · simp only [if_neg h, hzero h, shape_run_pure]
  have hD : (kd1 - kd0 == int 0) = false := by
    rw [hspan]
    exact fillPositiveLength delta hdelta hfit
  have hinc : int ((extent - 1 : Nat) : Int) + int 1 = int (extent : Int) := by
    rw [packedInt_add]
    exact congrArg int (by omega)
  have hsub : int 64 - int (offset : Int) = int ((64 - offset : Nat) : Int) := by
    rw [dequeIntSub]
    exact congrArg int (by omega)
  simp only [copyPairPaste, copyPairKeepHigh offset ho] at hwrite0
  have hshl (word : U64) : shl_int word (int ((0 : Nat) : Int)) = word :=
    JuliaLean.Derived.Topic3.Group2.concat_shl_zero word
  simp only [copyPairPaste, copyPairKeepLow extent he.2, hshl, copyPairCarry] at hwrite1
  refine nov21mutation_forwardRun dest src posD posS count kd0 kd1 ks0 ks1
    (int offset) (int ((extent - 1 : Nat) : Int)) ls0 ls1 mask (words 0) (words (delta - 1))
    (words delta) oldFirst oldLast (heap 0) (heap 1) (heap delta) (heap (delta + 1))
    hcount (fun h => hne h.1) hD0 hD1 hS0 hS1 hD hmask hg hread0 hwrite0 hloop hlast hread1 ?_
  rw [hinc, hsub]
  exact hwrite1

private def nov21mutation_spanWord (words : Nat → U64) (old : U64)
    (offset extent delta j : Nat) : U64 :=
  if j = 0 then copyPairPaste old (words 0) offset (64 - offset)
  else
    let carry := copyPairCarry (words (j - 1)) (words j) offset
    if j = delta then copyPairPaste old carry 0 extent else carry

private theorem nov21mutation_spanWordBit (words : Nat → U64) (old : U64)
    (value : Nat → Bool) (offset extent delta count j bit : Nat)
    (hoff : offset < 64) (hext : 0 < extent ∧ extent ≤ 64)
    (hd : 0 < delta) (hend : offset + count = 64 * delta + extent)
    (hj : j ≤ delta) (hb : bit < 64)
    (hwords : ∀ w b, b < 64 → 64 * w + b < count →
      packedBit (words w) b = value (64 * w + b)) :
    packedBit (nov21mutation_spanWord words old offset extent delta j) bit =
      if offset ≤ 64 * j + bit ∧ 64 * j + bit < offset + count then
        value (64 * j + bit - offset) else packedBit old bit := by
  by_cases hz : j = 0
  · subst j
    simp only [nov21mutation_spanWord, if_pos (show (0 : Nat) = 0 from rfl), ite_true,
      Nat.mul_zero, Nat.zero_add]
    rw [copyPairPasteBit old (words 0) offset (64 - offset) bit (by omega) hb]
    by_cases h : offset ≤ bit
    · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩,
        hwords 0 (bit - offset) (by omega) (by omega)]
      rw [Nat.mul_zero, Nat.zero_add]
    · rw [if_neg (fun hh => h hh.1), if_neg (fun hh => h hh.1)]
  · have hjp : 0 < j := by omega
    by_cases hl : j = delta
    · rw [nov21mutation_spanWord, if_neg hz, if_pos hl,
        copyPairPasteBit old (copyPairCarry (words (j - 1)) (words j) offset) 0 extent bit (by omega) hb]
      simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
      by_cases h : bit < extent
      · rw [if_pos h, if_pos (by omega)]
        exact nov21mutation_copyCarryValue words value offset count j bit hoff hjp hb (by omega) hwords
      · rw [if_neg h, if_neg (by omega)]
    · have hi : offset ≤ 64 * j + bit ∧ 64 * j + bit < offset + count := by omega
      rw [nov21mutation_spanWord, if_neg hz, if_neg hl, if_pos hi]
      exact nov21mutation_copyCarryValue words value offset count j bit hoff hjp hb hi hwords

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
private theorem nov21mutation_spanningPrefix (dest src posD posS count : Nat)
    (hc : 0 < count) (hd : posD + count ≤ 9223372036854775807)
    (hs : posS + count ≤ 9223372036854775807) (hne : dest ≠ src)
    (old : List U64) (heap : List U64 → State)
    (hspan : posD / 64 < (posD + count - 1) / 64)
    (hsize : (posD + count - 1) / 64 < old.length)
    (hread : ∀ j ws, ws.length = old.length → j < old.length →
      (mutableGet dest (int ((j + 1 : Nat) : Int))).run (heap ws) =
        (.ok (ws.getD j (u64 0)), heap ws))
    (hwrite : ∀ j ws word, ws.length = old.length → j < old.length →
      (mutableSet dest word (int ((j + 1 : Nat) : Int))).run (heap ws) =
        (.ok (), heap (ws.set j word)))
    (words : Nat → U64)
    (hgather : ∀ j ws, posS / 64 + j ≤ (posS + count - 1) / 64 →
      let first := int ((posS / 64 + 1 : Nat) : Int)
      let last := int (((posS + count - 1) / 64 + 1 : Nat) : Int)
      let offset := int ((posS % 64 : Nat) : Int)
      let final := int (((posS + count - 1) % 64 : Nat) : Int)
      (glueSrcBitChunks src (first + int j) last (copyPairSourceMask first last offset final)
        offset).run (heap ws) = (.ok (words j), heap ws))
    (hzero : ∀ j, (posS + count - 1) / 64 < posS / 64 + j → words j = u64 0) :
    let first := posD / 64
    let last := (posD + count - 1) / 64
    let delta := last - first
    let offset := posD % 64
    let extent := (posD + count - 1) % 64 + 1
    let target := (List.range old.length).map (fun j =>
      nov21mutation_spanWord words (old.getD j (u64 0)) offset extent delta (j - first))
    (copyChunks dest (int ((posD + 1 : Nat) : Int)) src (int ((posS + 1 : Nat) : Int))
      (int count)).run (heap old) =
        (.ok (), heap (nov21mutation_wordPrefix target old first (delta + 1))) := by
  dsimp only
  let d := posD / 64
  let e := (posD + count - 1) / 64
  let delta := e - d
  let offset := posD % 64
  let lastBit := (posD + count - 1) % 64
  let extent := lastBit + 1
  let firstS := posS / 64
  let lastS := (posS + count - 1) / 64
  let ks0 := int ((firstS + 1 : Nat) : Int)
  let ks1 := int ((lastS + 1 : Nat) : Int)
  let ls0 := int ((posS % 64 : Nat) : Int)
  let ls1 := int (((posS + count - 1) % 64 : Nat) : Int)
  let mask := copyPairSourceMask ks0 ks1 ls0 ls1
  let target := (List.range old.length).map (fun j =>
    nov21mutation_spanWord words (old.getD j (u64 0)) offset extent delta (j - d))
  let stage := nov21mutation_wordPrefix target old d
  have hp : 0 < delta := by omega
  have hlast : d + delta = e := by omega
  have hlen j : (stage j).length = old.length := nov21mutation_wordPrefix_length _ _ _ _
  have hstage (j : Nat) :
      stage (j + 1) = (stage j).set (d + j) (target.getD (d + j) (u64 0)) := rfl
  have ht (j : Nat) (hj : j ≤ delta) :
      target.getD (d + j) (u64 0) =
        nov21mutation_spanWord words (old.getD (d + j) (u64 0)) offset extent delta j := by
    have hmem : d + j < old.length := by omega
    have hmem' : d + j < (List.range old.length).length := by simpa only [List.length_range]
    simp only [target, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hmem', List.getElem_range, Option.map_some, Option.getD_some,
      show d + j - d = j by omega]
  have hidx (j : Nat) :
      int ((d + 1 : Nat) : Int) + int j = int ((d + j + 1 : Nat) : Int) := by
    rw [packedInt_add]
    exact congrArg int (by omega)
  have hcompare (j : Nat) (hj : j ≤ delta) : ks1 ≥ ks0 + int j ↔ firstS + j ≤ lastS := by
    have hindex : ks0 + int j = int ((firstS + j + 1 : Nat) : Int) := by
      dsimp only [ks0]
      rw [packedInt_add]
      exact congrArg int (by omega)
    have hval := (congrArg Subtype.val hindex).trans (packedInt_val _ (by omega))
    change (ks0 + int j).val ≤ ks1.val ↔ firstS + j ≤ lastS
    rw [hval, show ks1.val = ((lastS + 1 : Nat) : Int) from packedInt_val _ (by omega)]
    exact Int.ofNat_le.trans Nat.succ_le_succ_iff
  have hD := nov21mutation_nativeCopyChunks posD count hc hd
  have hS := nov21mutation_nativeCopyChunks posS count hc hs
  have hdiff : int ((e + 1 : Nat) : Int) - int ((d + 1 : Nat) : Int) = int delta := by
    rw [dequeIntSub]
    exact congrArg int (by omega)
  have hreadLast : (stage delta).getD e (u64 0) = old.getD e (u64 0) := by
    rw [nov21mutation_wordPrefix_get _ _ _ _ _ (by omega), if_neg (by omega)]
  change (copyChunks dest _ src _ _).run (heap (stage 0)) = (.ok (), heap (stage (delta + 1)))
  apply nov21mutation_spanningRun dest src _ _ _
    (int ((d + 1 : Nat) : Int)) (int ((e + 1 : Nat) : Int)) ks0 ks1 offset extent ls0 ls1 mask
    delta hp (by omega) (by dsimp only [offset]; omega) (by dsimp only [extent, lastBit]; omega)
    (fillPositiveLength _ hc (by omega)) hne hD.1
    (by simpa only [extent, show lastBit + 1 - 1 = lastBit by omega] using hD.2)
    hS.1 hS.2 hdiff rfl words (fun j => heap (stage j))
    (old.getD d (u64 0)) (old.getD e (u64 0))
  · exact hread d old rfl (by omega)
  · rw [← hreadLast]
    exact hread e (stage delta) (hlen _) hsize
  · intro j stage' hjd hj
    exact hgather j (stage stage') ((hcompare j hjd).mp hj)
  · intro j hj
    apply (hcompare j (by omega)).mpr
    dsimp only [firstS, lastS, delta, e, d] at *
    omega
  · intro hj
    apply hzero
    exact Nat.lt_of_not_ge (fun h => hj ((hcompare delta (Nat.le_refl _)).mpr h))
  · have ht0 : target.getD d (u64 0) = copyPairPaste (old.getD d (u64 0)) (words 0)
        offset (64 - offset) := by
      simpa only [Nat.add_zero, nov21mutation_spanWord, if_pos (Eq.refl (0 : Nat)), ite_true]
        using ht 0 (Nat.zero_le _)
    simpa only [stage, nov21mutation_wordPrefix, Nat.add_zero, ht0] using
      hwrite d old (target.getD d (u64 0)) rfl (by omega)
  · intro j hj hj'
    have h := hwrite (d + j) (stage j) (target.getD (d + j) (u64 0)) (hlen _) (by omega)
    rw [hidx]
    have htj := ht j (by omega)
    simp only [nov21mutation_spanWord, if_neg (show j ≠ 0 by omega),
      if_neg (show j ≠ delta by omega)] at htj
    simpa only [stage, nov21mutation_wordPrefix, htj] using h
  · have h := hwrite (d + delta) (stage delta) (target.getD (d + delta) (u64 0))
      (hlen _) (by omega)
    have htLast := ht delta (Nat.le_refl _)
    simp only [nov21mutation_spanWord, if_neg (show delta ≠ 0 by omega),
      if_pos (Eq.refl delta), ite_true] at htLast
    rw [hlast] at htLast h
    rw [hstage, hlast, ← htLast]
    exact h

private theorem nov21mutation_copyBits (heap : List (Option U64) → State) (dest src : Nat)
    (bits : List Bool) (hsource : NativeShiftContract.CopyReadable heap src bits) (old : List U64)
    (posD posS count : Nat) (hc : 0 < count)
    (hd : posD + count ≤ 9223372036854775807) (hs : posS + count ≤ bits.length)
    (hn : bits.length ≤ 9223372036854775807)
    (hne : dest ≠ src) (hsize : posD + count ≤ 64 * old.length)
    (hread : ∀ (j : Nat) (ws : List U64), ws.length = old.length → j < old.length →
      (mutableGet dest (int ((j + 1 : Nat) : Int))).run (heap (ws.map some)) =
        (.ok (ws.getD j (u64 0)), heap (ws.map some)))
    (hwrite : ∀ (j : Nat) (ws : List U64) (word : U64), ws.length = old.length → j < old.length →
      (mutableSet dest word (int ((j + 1 : Nat) : Int))).run (heap (ws.map some)) =
        (.ok (), heap ((ws.set j word).map some))) :
    ∃ out : List U64, out.length = old.length ∧
      (copyChunks dest (int ((posD + 1 : Nat) : Int)) src
        (int ((posS + 1 : Nat) : Int)) (int count)).run (heap (old.map some)) =
        (.ok (), heap (out.map some)) ∧
      ∀ i, i / 64 < old.length →
        packedBit (out.getD (i / 64) (u64 0)) (i % 64) =
          if posD ≤ i ∧ i < posD + count then bits.getD (posS + (i - posD)) false
          else packedBit (old.getD (i / 64) (u64 0)) (i % 64) := by
  let first := posD / 64
  let last := (posD + count - 1) / 64
  let delta := last - first
  let offset := posD % 64
  have hfirst : first < old.length := by omega
  have hlast : last < old.length := by omega
  have he : posD = 64 * first + offset := by omega
  have ho : offset < 64 := Nat.mod_lt _ (by decide)
  by_cases hsame : first = last
  · have hfit : offset + count ≤ 64 := by omega
    let word := old.getD first (u64 0)
    obtain ⟨w, hr, hw⟩ := nov21mutation_copyOneBits heap dest src bits hsource
      (old.map some) posD posS count word hc hfit hd hs hn hne
      (hread first old rfl hfirst)
      (fun w => by simpa only [List.map_set] using hwrite first old w rfl hfirst)
    refine ⟨old.set first w, List.length_set, ?_, ?_⟩
    · simpa only [List.map_set] using hr
    · intro i hi
      rw [dequeWordGetSet _ first (i / 64) w hfirst]
      by_cases hj : first = i / 64
      · rw [if_pos hj, hw _ (Nat.mod_lt _ (by decide))]
        rw [← hj]
        by_cases h : posD ≤ i ∧ i < posD + count
        · rw [if_pos h, if_pos (show offset ≤ i % 64 ∧ i % 64 < offset + count by omega),
            show i % 64 - offset = i - posD by omega]
        · rw [if_neg h, if_neg (show ¬ (offset ≤ i % 64 ∧ i % 64 < offset + count) by omega)]
      · rw [if_neg hj, if_neg (by omega)]
  · have hspan : first < last := by omega
    have hdelta : 0 < delta := by omega
    let extent := (posD + count - 1) % 64 + 1
    have hext : 0 < extent ∧ extent ≤ 64 := by dsimp only [extent]; omega
    have hend : offset + count = 64 * delta + extent := by omega
    obtain ⟨words, hg, hz, hval⟩ :=
      nov21mutation_gatherTable heap src bits hsource posS count hc hs hn
    let target := (List.range old.length).map (fun j =>
      nov21mutation_spanWord words (old.getD j (u64 0)) offset extent delta (j - first))
    let out := nov21mutation_wordPrefix target old first (delta + 1)
    have hr := nov21mutation_spanningPrefix dest src posD posS count
      hc hd (by omega) hne old (fun ws => heap (ws.map some)) hspan hlast hread hwrite
      words (fun j ws hj => hg j (ws.map some) hj) hz
    refine ⟨out, nov21mutation_wordPrefix_length _ _ _ _, hr, ?_⟩
    intro i hi
    let j := i / 64
    let bit := i % 64
    change j < old.length at hi
    change packedBit (out.getD j (u64 0)) bit = _
    unfold out
    rw [nov21mutation_wordPrefix_get _ _ _ _ _ (by omega)]
    by_cases hj : first ≤ j ∧ j < first + (delta + 1)
    · rw [if_pos hj]
      have ht : target.getD j (u64 0) =
          nov21mutation_spanWord words (old.getD j (u64 0)) offset extent delta (j - first) := by
        have hi' : j < (List.range old.length).length := by simpa only [List.length_range]
        simp only [target, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi', List.getElem_range, Option.map_some, Option.getD_some]
      have hwords (w b : Nat) (hb : b < 64) (hk : 64 * w + b < count) :
          packedBit (words w) b = bits.getD (posS + (64 * w + b)) false := by
        simpa only [Nat.mul_comm 64 w, Nat.add_assoc] using hval w b hb (by omega)
      rw [ht, nov21mutation_spanWordBit words _ (fun k => bits.getD (posS + k) false)
        offset extent delta count (j - first) bit ho hext hdelta hend (by omega)
        (Nat.mod_lt _ (by decide)) hwords]
      let p := offset ≤ 64 * (j - first) + bit ∧ 64 * (j - first) + bit < offset + count
      by_cases h : posD ≤ i ∧ i < posD + count
      · rw [if_pos h, if_pos (show p by dsimp only [p]; omega),
          show 64 * (j - first) + bit - offset = i - posD by omega]
      · rw [if_neg h, if_neg (show ¬ p by dsimp only [p]; omega)]
    · rw [if_neg hj, if_neg (by omega)]

open NativeShiftContract in
open JuliaLean.base.bitarray.Models1Group15 (AllocationData ObjectState Ref) in
private theorem nov21mutation_nativeShiftInBounds (runtime : AllocationData) (before : ObjectState)
    (source : Ref 1) (bits : List Bool) (count : U64) (hbits : HasBits before source bits)
    (hnonzero : count ≠ u64 0) (hcount : count.val.toNat < bits.length) :
    SuccessfulValues (Model.leftUnsigned runtime source count) before source bits
      (leftBits bits count.val.toNat) ∧
    SuccessfulValues (Model.rightUnsigned runtime source count) before source bits
      (rightBits bits count.val.toNat) := by
  obtain ⟨B, hobj, hlen, hread⟩ := hbits
  have hbits : HasBits before source bits := ⟨B, hobj, hlen, hread⟩
  let k := count.val.toNat
  let n := bits.length
  have hmax : B.len.val ≤ 9223372036854775807 := B.len.property.2
  have hn : n ≤ 9223372036854775807 := by omega
  have hk : (k : Int) = count.val := Int.toNat_of_nonneg count.property.1
  have hpos : 0 < n := by omega
  have hlenArg : int ((n - k : Nat) : Int) = int (B.len.val - count.val) :=
    congrArg int (by omega)
  have hoffArg : int ((k + 1 : Nat) : Int) = int (count.val + 1) :=
    congrArg int (by omega)
  obtain ⟨header, _, hh, _⟩ := nativeShiftReadBacking before.memory B (int ((0 : Int) + 1)) _
    (hread 0 hpos)
  have hne : B.chunks ≠ before.memory.arrays.length :=
    Nat.ne_of_lt (List.getElem?_eq_some_iff.mp hh).choose
  let old := List.replicate (wordCount n) (u64 0)
  have hlenOld : old.length = wordCount n := List.length_replicate
  have hold : old.length ≤ 9223372036854775807 := by rw [hlenOld]; unfold wordCount; omega
  have hsize : n ≤ 64 * old.length := by rw [hlenOld]; unfold wordCount; omega
  let heap := shiftFreshHeap before.memory
  have hsource := nativeShiftCopyReadable before source B bits hobj hbits
  have hget (j : Nat) (ws : List U64) (hl : ws.length = old.length) (hj : j < old.length) :=
    shiftNearFreshRead before.memory ws j (by rwa [hl]) (by rwa [hl])
  have hset (j : Nat) (ws : List U64) (w : U64) (hl : ws.length = old.length) (hj : j < old.length) :=
    shiftNearFreshWrite before.memory ws j w (by rwa [hl]) (by rwa [hl])
  obtain ⟨left, hleftLen, hleft, hl⟩ := nov21mutation_copyBits heap before.memory.arrays.length B.chunks
    bits hsource old 0 k (n - k) (by omega) (by omega) (by omega) hn (Ne.symm hne) (by omega)
    hget hset
  obtain ⟨right, hrightLen, hright, hr⟩ := nov21mutation_copyBits heap before.memory.arrays.length B.chunks
    bits hsource old k 0 (n - k) (by omega) (by omega) (by omega) hn (Ne.symm hne) (by omega)
    hget hset
  rw [← nov21mutation_signedCopy _ _ 0 k (n - k) (by omega) (by omega) (by omega)
    (Ne.symm hne), hoffArg, hlenArg] at hleft
  rw [← nov21mutation_signedCopy _ _ k 0 (n - k) (by omega) (by omega) (by omega)
    (Ne.symm hne), hoffArg, hlenArg] at hright
  have hz : old.map some = List.replicate (wordCount n) (some (u64 0)) :=
    List.map_replicate
  have hzero (i : Nat) (hj : i / 64 < old.length) :
      packedBit (old.getD (i / 64) (u64 0)) (i % 64) = false := by
    have hb : i / 64 < wordCount n := by rwa [hlenOld] at hj
    simp only [old, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hb,
      Option.getD_some, packedBit_zero]
  rw [hz] at hleft hright
  apply nativeShiftInBoundsFromSlots runtime before source B bits count hobj hbits hlen hn hpos
    hnonzero (by omega) (left.map some) (right.map some)
    (by rw [List.length_map, hleftLen, hlenOld]) (by rw [List.length_map, hrightLen, hlenOld])
  · intro i hi
    have hi' : i < n := by simpa only [leftBits, List.length_map, List.length_range] using hi
    have hj : i / 64 < old.length := by omega
    refine ⟨left.getD (i / 64) (u64 0), ?_, ?_⟩
    · have hj' : i / 64 < left.length := by rwa [hleftLen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
        Option.map_some, Option.getD_some]
    · rw [hl i hj]
      simp only [leftBits, List.getElem_map, List.getElem_range, Nat.zero_le, true_and,
        Nat.sub_zero, Nat.zero_add]
      by_cases h : i < n - k
      · rw [if_pos h]
        exact congrArg (fun j => bits.getD j false) (by omega)
      · have hnone : bits.getD (i + count.val.toNat) false = false := by
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show bits.length ≤ i + count.val.toNat by omega),
            Option.getD_none]
        rw [if_neg h, hzero i hj, hnone]
  · intro i hi
    have hi' : i < n := by simpa only [rightBits, List.length_map, List.length_range] using hi
    have hj : i / 64 < old.length := by omega
    refine ⟨right.getD (i / 64) (u64 0), ?_, ?_⟩
    · have hj' : i / 64 < right.length := by rwa [hrightLen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
        Option.map_some, Option.getD_some]
    · rw [hr i hj]
      simp only [rightBits, List.getElem_map, List.getElem_range, Nat.zero_add,
        show k + (n - k) = n by omega, hi', and_true]
      by_cases h : k ≤ i
      · simp only [if_pos h, if_pos (show count.val.toNat ≤ i from h), k]
      · simp only [if_neg h, if_neg (show ¬ count.val.toNat ≤ i from h), hzero i hj]
  · exact hleft
  · exact hright

open NativeShiftContract in
theorem nativeShiftValues_proven : NativeShiftContract.Values := by
  have hu : UnsignedValues := by
    intro runtime before source bits count hbits
    have hpair :
        SuccessfulValues (Model.leftUnsigned runtime source count) before source bits
          (leftBits bits count.val.toNat) ∧
        SuccessfulValues (Model.rightUnsigned runtime source count) before source bits
          (rightBits bits count.val.toNat) := by
      by_cases hz : count = u64 0
      · subst count
        exact nativeShiftZero runtime before source bits hbits
      · cases bits with
        | nil => exact nativeShiftEmptyNonzero runtime before source count hbits hz
        | cons x xs =>
          by_cases hc : (x :: xs).length ≤ count.val.toNat
          · exact nativeShiftOversize runtime before source (x :: xs) count hbits (by simp) hc
          · exact nov21mutation_nativeShiftInBounds runtime before source (x :: xs) count hbits hz
              (Nat.lt_of_not_ge hc)
    exact ⟨hpair.1, hpair.2, hpair.2⟩
  exact ⟨hu, signedValuesOfUnsigned hu⟩

theorem nativeShiftValuesReasonable_proven : NativeShiftContract.ValuesReasonable :=
  NativeShiftContract.ValuesReasonable_weaken nativeShiftValues_proven

private def circshiftHeap (xs : List Bool) (slots : List (Option U64)) : State :=
  shiftFreshHeap (MutableMemory.initial slots) ((encodeBits xs).map some)

private theorem circshiftHeapRead (xs : List Bool) (hn : xs.length ≤ 9223372036854775807) :
    NativeShiftContract.CopyReadable (circshiftHeap xs) 1 xs := by
  intro j hj
  have hlen : (encodeBits xs).length ≤ 9223372036854775807 := packedEncoded_lengthBound xs hn
  have hj' : j < (encodeBits xs).length := by rw [packedEncoded_length]; unfold wordCount; omega
  let word := (encodeBits xs).getD j (u64 0)
  refine ⟨word, ?_, ?_⟩
  · intro slots
    let s : State := MutableMemory.initial slots
    exact shiftNearFreshRead s (encodeBits xs) j hlen hj'
  · intro bit hb hi
    rw [show word = packedPrefix xs j 64 from shiftNearEncodedGet xs j
      (by rwa [← packedEncoded_length])]
    rw [packedWord_bit xs j bit hb, show j * 64 + bit = 64 * j + bit by omega,
      List.getElem_eq_getD]

private theorem circshiftHeapDest (xs : List Bool) (ws : List U64) (j : Nat)
    (hn : ws.length ≤ 9223372036854775807) (hj : j < ws.length) :
    (mutableGet 0 (int ((j + 1 : Nat) : Int))).run (circshiftHeap xs (ws.map some)) =
      (.ok (ws.getD j (u64 0)), circshiftHeap xs (ws.map some)) ∧
    ∀ w, (mutableSet 0 w (int ((j + 1 : Nat) : Int))).run (circshiftHeap xs (ws.map some)) =
      (.ok (), circshiftHeap xs ((ws.set j w).map some)) := by
  let s := circshiftHeap xs (ws.map some)
  let size := int ws.length
  let idx := int ((j + 1 : Nat) : Int)
  have ha : s.arrays[0]? = some ⟨(0, one), size⟩ := by
    change some (⟨(0, one), int (ws.map some).length⟩ : MutableVector) = _
    rw [List.length_map]
  let cells := ws.map some ++ List.replicate 32 none
  have hm : s.memories[0]? = some cells := rfl
  have hv : idx.val = (j : Int) + 1 := packedInt_val _ (by omega)
  have hz : size.val = (ws.length : Int) := packedInt_val _ hn
  have hi : 1 ≤ idx.val ∧ idx.val ≤ size.val := by omega
  have hindex : (idx.val - 1).toNat = j := by rw [hv]; omega
  have hj' : j < (ws.map some).length := by simpa only [List.length_map]
  refine ⟨shiftFreshReadFrom s 0 0 cells size idx _ ha hm hi ?_, ?_⟩
  · simp only [cells, hindex, List.getElem?_append_left hj', List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  · intro w
    have h := shiftFreshSetFrom s 0 0 cells size idx w ha hm
      (by rw [hz]; simp only [cells, List.length_append, List.length_map]; omega) hi
    rw [hindex, show cells.set j (some w) = (ws.set j w).map some ++ List.replicate 32 none by
      rw [List.set_append_left _ _ hj', ← List.map_set]] at h
    simpa only [s, circshiftHeap, shiftFreshHeap, MutableMemory.initial, List.cons_append,
      List.nil_append, List.set_cons_zero, List.length_cons, List.length_nil, List.length_map,
      List.length_set] using h

private theorem circshiftCopyBits (xs : List Bool) (ws : List U64) (posD posS count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hl : ws.length = wordCount xs.length)
    (hc : 0 < count) (hd : posD + count ≤ xs.length) (hs : posS + count ≤ xs.length) :
    ∃ out : List U64, out.length = ws.length ∧
      (copyChunks 0 (int ((posD + 1 : Nat) : Int)) 1 (int ((posS + 1 : Nat) : Int))
        (int count)).run (circshiftHeap xs (ws.map some)) = (.ok (), circshiftHeap xs (out.map some)) ∧
      ∀ i, i < xs.length → packedBit (out.getD (i / 64) (u64 0)) (i % 64) =
        if posD ≤ i ∧ i < posD + count then xs.getD (posS + (i - posD)) false
        else packedBit (ws.getD (i / 64) (u64 0)) (i % 64) := by
  have hsize : xs.length ≤ 64 * ws.length := by rw [hl]; unfold wordCount; omega
  have hw : ws.length ≤ 9223372036854775807 := by rw [hl]; unfold wordCount; omega
  obtain ⟨out, hout, hrun, hobs⟩ := nov21mutation_copyBits (circshiftHeap xs) 0 1 xs
    (circshiftHeapRead xs hn) ws posD posS count hc (by omega) hs hn (by decide) (by omega)
    (fun j w he hj => (circshiftHeapDest xs w j (by rwa [he]) (by rwa [he])).1)
    (fun j w word he hj => (circshiftHeapDest xs w j (by rwa [he]) (by rwa [he])).2 word)
  exact ⟨out, hout, hrun, fun i hi => hobs i (by omega)⟩

private theorem circshiftHeapDecode (xs : List Bool) (out : List U64) (cut : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : cut ≤ xs.length)
    (hl : out.length = wordCount xs.length)
    (hobs : ∀ i, i < xs.length → packedBit (out.getD (i / 64) (u64 0)) (i % 64) =
      if i < xs.length - cut then xs.getD (cut + i) false
      else xs.getD (i - (xs.length - cut)) false) :
    bitValues (circshiftHeap xs (out.map some)) (vectorBits xs) = xs.drop cut ++ xs.take cut := by
  have hw : out.length ≤ 9223372036854775807 := by rw [hl]; unfold wordCount; omega
  have hlen := packedInt_val out.length hw
  have hcontents : (circshiftHeap xs (out.map some)).contents 0 = out.map some := by
    change ((out.map some ++ List.replicate 32 none).drop 0).take
      (int (out.map some).length).val.toNat = _
    rw [List.drop_zero, List.length_map, hlen, Int.toNat_natCast]
    exact List.take_left' (List.length_map ..)
  have htotal : (xs.drop cut ++ xs.take cut).length = xs.length := by
    simp only [List.length_append, List.length_drop, List.length_take, Nat.min_eq_left hc]
    omega
  unfold bitValues
  rw [show (vectorBits xs).len.val = (xs.length : Int) from packedInt_val _ hn, Int.toNat_natCast]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, htotal]
  · intro i hi hi'
    have hib : i < xs.length := by rwa [htotal] at hi'
    have hj : i / 64 < out.length := by rw [hl]; unfold wordCount; omega
    simp only [List.getElem_map, List.getElem_range]
    have hbit := scalar_bitAt_contents (circshiftHeap xs (out.map some)) (vectorBits xs)
      out i hcontents hj
    rw [List.getElem_eq_getD (fallback := u64 0), hobs i hib] at hbit
    rw [hbit, List.getElem_eq_getD (fallback := false)]
    simp only [List.getD_eq_getElem?_getD]
    by_cases h : i < xs.length - cut
    · rw [if_pos h, List.getElem?_append_left (by rwa [List.length_drop]), List.getElem?_drop]
    · rw [if_neg h, List.getElem?_append_right (by rw [List.length_drop]; omega), List.length_drop,
        List.getElem?_take_of_lt (by omega)]

set_option maxRecDepth 32768 in
private theorem circshiftNonemptyFromRemainder (xs : List Bool) (i r : I64)
    (hne : xs ≠ []) (hn : xs.length ≤ 9223372036854775807)
    (hrem : JInt.remInt i (vectorBits xs).len = .ok r)
    (hlo : -(xs.length : Int) < r.val) (hhi : r.val < xs.length)
    (hcount : normalizedShift i.val xs.length =
      (if 0 ≤ r.val then r.val else r.val + xs.length).toNat) :
    circshiftWitness xs i := by
  by_cases hz : r.val = 0
  · have href := circshiftRotateSplit xs i r hne hlo hhi hcount
    have hr0 : r = int 0 := Subtype.ext hz
    rw [if_pos hz] at href
    rw [hr0] at hrem
    exact ⟨initWords (encodeBits xs),
      circshiftSameRemainderZeroRun (vectorBits xs) (initWords (encodeBits xs)) i hrem,
      (scalar_bits_initial xs [int xs.length] hn).trans href.symm⟩
  have hr0 : r ≠ int 0 := fun h => hz (congrArg Subtype.val h)
  let n := xs.length
  let initial := encodeBits xs
  have hinit : initial.length = wordCount n := packedEncoded_length xs
  have hone : int ((0 + 1 : Nat) : Int) = int 1 := rfl
  have hheap : circshiftHeap xs (initial.map some) =
      shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits xs).map some) := rfl
  have hstep (k : Nat) : int k + int 1 = int ((k + 1 : Nat) : Int) := by
    rw [packedInt_add]
    exact congrArg int (by omega)
  have hminus (k : Nat) (hk : k ≤ n) :
      (vectorBits xs).len - int k = int ((n - k : Nat) : Int) := by
    change int n - int k = _
    rw [dequeIntSub]
    exact congrArg int (by omega)
  by_cases hpos : 0 < r.val
  · let k := r.val.toNat
    have hk : 0 < k ∧ k < n := by omega
    have hr : r = int k := by
      apply Subtype.ext
      rw [packedInt_val _ (by omega)]
      omega
    have hc : r > int 0 := hpos
    obtain ⟨mid, hl, hfirst, hfirstBits⟩ :=
      circshiftCopyBits xs initial k 0 (n - k) hn hinit (by omega) (by omega) (by omega)
    obtain ⟨out, hlen, hsecond, hsecondBits⟩ :=
      circshiftCopyBits xs mid 0 (n - k) k hn (hl.trans hinit) (by omega) (by omega) (by omega)
    apply circshiftObserveFromCopies xs i r hne hn hrem hr0 hlo hhi hcount
      (circshiftHeap xs (mid.map some)) (circshiftHeap xs (out.map some))
    · rw [if_pos hc, hr, hstep, hminus k (Nat.le_of_lt hk.2)]
      rw [hone, hheap] at hfirst
      exact hfirst
    · rw [if_pos hc, hr, hminus k (Nat.le_of_lt hk.2), hstep]
      rw [hone] at hsecond
      exact hsecond
    · rw [if_pos hpos]
      apply circshiftHeapDecode xs out (n - k) hn (by omega) (hlen.trans (hl.trans hinit))
      intro j hj
      simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero] at hsecondBits
      rw [hsecondBits j hj, show xs.length - (n - k) = k by omega]
      by_cases hjk : j < k
      · simp only [if_pos hjk]
      · simp only [if_neg hjk]
        rw [hfirstBits j hj, if_pos (show k ≤ j ∧ j < k + (n - k) by omega), Nat.zero_add]
  · let k := (-r.val).toNat
    have hk : 0 < k ∧ k < n := by omega
    have hr : -r = int k := by
      apply congrArg int (show -r.val = (k : Int) by omega)
    have hc : ¬ r > int 0 := hpos
    obtain ⟨mid, hl, hfirst, hfirstBits⟩ :=
      circshiftCopyBits xs initial 0 k (n - k) hn hinit (by omega) (by omega) (by omega)
    obtain ⟨out, hlen, hsecond, hsecondBits⟩ :=
      circshiftCopyBits xs mid (n - k) 0 k hn (hl.trans hinit) (by omega) (by omega) (by omega)
    apply circshiftObserveFromCopies xs i r hne hn hrem hr0 hlo hhi hcount
      (circshiftHeap xs (mid.map some)) (circshiftHeap xs (out.map some))
    · simp only [if_neg hc, hr, hstep, hminus k (Nat.le_of_lt hk.2)]
      simpa only [hone, hheap] using hfirst
    · simp only [if_neg hc, hr, hstep, hminus k (Nat.le_of_lt hk.2)]
      simpa only [hone] using hsecond
    · rw [if_neg hpos]
      apply circshiftHeapDecode xs out k hn (by omega) (hlen.trans (hl.trans hinit))
      intro j hj
      rw [hsecondBits j hj]
      by_cases hjk : j < n - k
      · rw [if_neg (show ¬ (n - k ≤ j ∧ j < n - k + k) by omega), hfirstBits j hj]
        simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, if_pos hjk,
          if_pos (show j < xs.length - k from hjk)]
      · rw [if_pos (show n - k ≤ j ∧ j < n - k + k by omega), if_neg hjk, Nat.zero_add]

private theorem circshiftReasonableWitness (xs : List Bool) (i : I64)
    (hsize : ReasonableInt (xs.length : Int)) (hne : xs ≠ []) : circshiftWitness xs i := by
  have hp := List.length_pos_iff.mpr hne
  change xs.length ≤ 2 ^ 31 at hsize
  have hn : xs.length ≤ 9223372036854775807 := by omega
  have hex := circshiftCanonicalRemainder xs i hp hn
  have h := Classical.choose_spec hex
  exact circshiftNonemptyFromRemainder xs i (Classical.choose hex) hne hn h.1 h.2.1 h.2.2.1 h.2.2.2

set_option maxRecDepth 32768 in
theorem CircshiftNonemptyAgreesReasonable_proven : CircshiftNonemptyAgreesReasonable := by
  intro xs i hs _ hne
  have h := circshiftReasonableWitness xs i hs hne
  unfold circshiftWitness at h
  have hrun := Classical.choose_spec h
  with_reducible exact circshiftNonemptyAgreesAt_of_success xs i (Classical.choose h) hrun.1 hrun.2

private theorem nov21mutation_leftCopyLong (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length)
    (hlong : 128 < xs.length - count) :
    (copyChunks 1 (int 1) 0 (int ((count + 1 : Nat) : Int))
      (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs))
        ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs))
        ((encodeBits (shiftLeftBits xs count)).map some)) := by
  let kept := xs.length - count
  let amount := wordCount kept
  let target := encodeBits (shiftLeftBits xs count)
  let zeros := encodeBits (List.replicate xs.length false)
  let s := initWords (encodeBits xs)
  let words := fun j => nov21mutation_wordPrefix target zeros 0 j
  let heap := fun j => shiftFreshHeap s ((words j).map some)
  let source := fun j => copyPairSlice xs (count + j * 64)
  have hkept : 128 < kept := hlong
  have hamount : amount = (kept - 1) / 64 + 1 := by
    dsimp only [amount, wordCount]
    omega
  have hamount3 : 3 ≤ amount := by rw [hamount]; omega
  have hzlen : zeros.length = wordCount xs.length := by
    simp only [zeros, packedEncoded_length, List.length_replicate]
  have htlen : target.length = wordCount xs.length := by
    simp only [target, packedEncoded_length, shiftSingleLeftLength]
  have hsize : amount ≤ zeros.length := by
    rw [hzlen]
    dsimp only [amount, wordCount, kept]
    omega
  have hzbound : zeros.length ≤ 9223372036854775807 := by
    rw [hzlen]
    unfold wordCount
    omega
  have hwlen : ∀ j, (words j).length = zeros.length := by
    intro j
    exact nov21mutation_wordPrefix_length target zeros 0 j
  have hsource : ∀ j, j < amount → count + j * 64 < xs.length := by
    intro j hj
    dsimp only [kept] at hamount
    omega
  have hword : ∀ j, j < amount → source j = target.getD j (u64 0) := by
    intro j hj
    rw [show target.getD j (u64 0) = packedPrefix (shiftLeftBits xs count) j 64 from
      shiftNearEncodedGet _ j (by rw [shiftSingleLeftLength]; rw [← hzlen]; omega)]
    exact nov21mutation_leftWindow xs count j hc
  have hg : ∀ j, j < amount → ∀ w,
      (glueSrcBitChunks 0
        (int ((count / 64 + 1 : Nat) : Int) + int j)
        (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
        (shl_int u64Max (int ((count % 64 : Nat) : Int)))
        (int ((count % 64 : Nat) : Int))).run (heap w) =
        (.ok (source j), heap w) := by
    intro j hj w
    exact nov21mutation_leftGather xs count j (words w) hn (hsource j hj)
  have hread0 : (mutableGet 1 (int 1)).run (heap 0) = (.ok (u64 0), heap 0) := by
    have h := shiftNearFreshRead s zeros 0 hzbound (by omega)
    rw [shiftNearZerosGet] at h
    exact h
  have hwrite0 : (mutableSet 1 (nov21mutation_firstWord (source 0) 0) (int 1)).run
      (heap 0) = (.ok (), heap 1) := by
    rw [nov21mutation_firstWord_zero, hword 0 (by omega)]
    exact shiftNearFreshWrite s zeros 0 (target.getD 0 (u64 0)) hzbound (by omega)
  let readWord : Nat → BitMutationM U64 := fun j =>
    glueSrcBitChunks 0
      (int ((count / 64 + 1 : Nat) : Int) + int j)
      (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
      (shl_int u64Max (int ((count % 64 : Nat) : Int)))
      (int ((count % 64 : Nat) : Int))
  let writeWord : Nat → U64 → U64 → BitMutationM Unit := fun j previous next =>
    mutableSet 1 (or_int (lshr_int previous (int 64 - int 0)) (shl_int next (int 0)))
      (int 1 + int j)
  let action : Nat → U64 → BitMutationM U64 := fun j previous =>
    nov21mutation_copyStep (readWord j) (writeWord j previous)
  have hstep : ∀ j, j < amount - 2 →
      (action (j + 1) (source j)).run (heap (j + 1)) =
        (.ok (source (j + 1)), heap (j + 2)) := by
    intro j hj
    have hindex : int 1 + int ((j + 1 : Nat) : Int) = int ((j + 2 : Nat) : Int) := by
      rw [packedInt_add]
      apply congrArg int
      omega
    have hcarry : or_int (lshr_int (source j) (int 64 - int 0))
        (shl_int (source (j + 1)) (int 0)) = source (j + 1) := by
      change copyPairCarry (source j) (source (j + 1)) 0 = _
      rw [copyPairCarryZero]
    have hw := shiftNearFreshWrite s (words (j + 1)) (j + 1)
      (target.getD (j + 1) (u64 0))
      (by rw [hwlen]; exact hzbound) (by rw [hwlen]; omega)
    have hw' : (mutableSet 1 (source (j + 1)) (int ((j + 2 : Nat) : Int))).run
        (heap (j + 1)) = (.ok (), heap (j + 2)) := by
      rw [hword (j + 1) (by omega)]
      simpa only [heap, words, nov21mutation_wordPrefix, Nat.zero_add,
        show s.arrays.length = 1 from rfl] using hw
    let word := or_int (lshr_int (source j) (int 64 - int 0))
      (shl_int (source (j + 1)) (int 0))
    have he := (congrArg (fun i => (mutableSet 1 word i).run (heap (j + 1))) hindex).trans
      (congrArg (fun w => (mutableSet 1 w (int ((j + 2 : Nat) : Int))).run (heap (j + 1))) hcarry)
    have hread := hg (j + 1) (by omega) (j + 1)
    have hwrite := he.trans hw'
    with_reducible
      exact nov21mutation_copyStepFromRuns (readWord (j + 1))
        (writeWord (j + 1) (source j)) _ _ _ hread hwrite
  have hrange := nov21mutation_forIn_range action source (fun j => heap (j + 1))
    (amount - 2) (by intro j hj; exact hstep j hj)
  have hd : int amount - int 1 = int ((amount - 1 : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    omega
  have hloopend : int amount - int 1 - int 1 = int ((amount - 2 : Nat) : Int) := by
    rw [dequeIntSub, dequeIntSub]
    apply congrArg int
    omega
  have hloop : (forIn (intRange (int 1) (int amount - int 1 - int 1)) (source 0)
      (fun i previous => do
        let next ← glueSrcBitChunks 0
          (int ((count / 64 + 1 : Nat) : Int) + i)
          (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
          (shl_int u64Max (int ((count % 64 : Nat) : Int)))
          (int ((count % 64 : Nat) : Int))
        mutableSet 1 (or_int (lshr_int previous (int 64 - int 0)) (shl_int next (int 0)))
          (int 1 + i)
        pure (ForInStep.yield next))).run (heap 1) =
      (.ok (source (amount - 2)), heap (amount - 1)) := by
    rw [hloopend, packedObserve_intRange (amount - 2) (by omega), List.forIn_map]
    simpa only [action, readWord, writeWord, nov21mutation_copyStep, bind_assoc, pure_bind,
      show amount - 2 + 1 = amount - 1 by omega] using hrange
  have hfinalCondition : int (((xs.length - 1) / 64 + 1 : Nat) : Int) ≥
      int ((count / 64 + 1 : Nat) : Int) + (int amount - int 1) := by
    have hs := hsource (amount - 1) (by omega)
    rw [hd, packedInt_add]
    change (int ((count / 64 + 1 : Nat) + (amount - 1 : Nat))).val ≤
      (int (((xs.length - 1) / 64 + 1 : Nat) : Int)).val
    rw [← Int.natCast_add, packedInt_val (count / 64 + 1 + (amount - 1)) (by omega),
      packedInt_val ((xs.length - 1) / 64 + 1) (by omega)]
    omega
  have hlast : ((if int (((xs.length - 1) / 64 + 1 : Nat) : Int) ≥
        int ((count / 64 + 1 : Nat) : Int) + (int amount - int 1) then
      glueSrcBitChunks 0
        (int ((count / 64 + 1 : Nat) : Int) + (int amount - int 1))
        (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
        (shl_int u64Max (int ((count % 64 : Nat) : Int)))
        (int ((count % 64 : Nat) : Int))
      else pure (u64 0)) : BitMutationM U64).run (heap (amount - 1)) =
        (.ok (source (amount - 1)), heap (amount - 1)) := by
    rw [if_pos hfinalCondition, hd]
    exact hg (amount - 1) (by omega) (amount - 1)
  have hlastIndex : int ((amount - 1 + 1 : Nat) : Int) = int amount := by
    apply congrArg int
    omega
  have hreadLast : (mutableGet 1 (int amount)).run (heap (amount - 1)) =
      (.ok (u64 0), heap (amount - 1)) := by
    have h := shiftNearFreshRead s (words (amount - 1)) (amount - 1)
      (by rw [hwlen]; exact hzbound) (by rw [hwlen]; omega)
    have he : (words (amount - 1)).getD (amount - 1) (u64 0) = u64 0 := by
      rw [nov21mutation_wordPrefix_get target zeros 0 (amount - 1) (amount - 1) (by omega),
        if_neg (by omega)]
      exact shiftNearZerosGet xs.length (amount - 1)
    rw [he, hlastIndex] at h
    exact h
  let extent := (kept - 1) % 64 + 1
  have hextent : extent ≤ 64 := by dsimp only [extent]; omega
  have hdecomp : kept = (amount - 1) * 64 + extent := by
    dsimp only [extent]
    omega
  have hlastWord : nov21mutation_lastWord
      (copyPairCarry (source (amount - 2)) (source (amount - 1)) 0) extent =
        target.getD (amount - 1) (u64 0) := by
    rw [copyPairCarryZero]
    rw [show target.getD (amount - 1) (u64 0) =
        packedPrefix (shiftLeftBits xs count) (amount - 1) 64 from
      shiftNearEncodedGet _ _ (by rw [shiftSingleLeftLength]; rw [← hzlen]; omega)]
    exact nov21mutation_leftLast xs count (amount - 1) extent hc hextent hdecomp
  have hwriteLast : (mutableSet 1
      (nov21mutation_lastWord
        (copyPairCarry (source (amount - 2)) (source (amount - 1)) 0) extent)
      (int amount)).run (heap (amount - 1)) = (.ok (), heap amount) := by
    rw [hlastWord]
    have h := shiftNearFreshWrite s (words (amount - 1)) (amount - 1)
      (target.getD (amount - 1) (u64 0))
      (by rw [hwlen]; exact hzbound) (by rw [hwlen]; omega)
    rw [hlastIndex] at h
    have h' : (mutableSet 1 (target.getD (amount - 1) (u64 0)) (int amount)).run
        (heap (amount - 1)) = (.ok (), heap (amount - 1 + 1)) := by
      simpa only [heap, words, nov21mutation_wordPrefix, Nat.zero_add,
        show s.arrays.length = 1 from rfl] using h
    simpa only [show amount - 1 + 1 = amount by omega] using h'
  have hendS : int ((count + 1 : Nat) : Int) + int kept - int 1 = int xs.length := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    dsimp only [kept]
    omega
  have hendD : int 1 + int kept - int 1 = int kept := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    omega
  have hd1 : getChunksId (int 1 + int kept - int 1) =
      (int amount, int (((kept - 1) % 64 : Nat) : Int)) := by
    rw [hendD]
    have h := scalar_chunks_nat (kept - 1) (by dsimp only [kept]; omega)
    simpa only [show kept - 1 + 1 = kept by omega, hamount] using h
  have hs1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
      (int (((xs.length - 1) / 64 + 1 : Nat) : Int),
        int (((xs.length - 1) % 64 : Nat) : Int)) := by
    rw [hendS]
    have h := scalar_chunks_nat (xs.length - 1) (by omega)
    simpa only [show xs.length - 1 + 1 = xs.length by omega] using h
  have hdeltaS :
      (int (((xs.length - 1) / 64 + 1 : Nat) : Int) -
        int ((count / 64 + 1 : Nat) : Int) == int 0) = false := by
    have he : int (((xs.length - 1) / 64 + 1 : Nat) : Int) -
        int ((count / 64 + 1 : Nat) : Int) =
        int ((((xs.length - 1) / 64 - count / 64 : Nat) : Int)) := by
      rw [dequeIntSub]
      apply congrArg int
      dsimp only [kept] at hkept
      omega
    rw [he]
    apply fillPositiveLength
    · dsimp only [kept] at hkept
      omega
    · omega
  have hg0 : (glueSrcBitChunks 0
      (int ((count / 64 + 1 : Nat) : Int))
      (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
      (shl_int u64Max (int ((count % 64 : Nat) : Int)))
      (int ((count % 64 : Nat) : Int))).run (heap 0) =
      (.ok (source 0), heap 0) := by
    have h := hg 0 (by omega) 0
    rw [show int ((0 : Nat) : Int) = int 0 from rfl, shape_int_add_zero] at h
    exact h
  have hrun := nov21mutation_forwardRun 1 0 (int 1) (int ((count + 1 : Nat) : Int))
    (int kept) (int 1) (int amount)
    (int ((count / 64 + 1 : Nat) : Int))
    (int (((xs.length - 1) / 64 + 1 : Nat) : Int))
    (int 0) (int (((kept - 1) % 64 : Nat) : Int))
    (int ((count % 64 : Nat) : Int)) (int (((xs.length - 1) % 64 : Nat) : Int))
    (shl_int u64Max (int ((count % 64 : Nat) : Int)))
    (source 0) (source (amount - 2)) (source (amount - 1)) (u64 0) (u64 0)
    (heap 0) (heap 1) (heap (amount - 1)) (heap amount)
    (fillPositiveLength kept (by omega) (by dsimp only [kept]; omega))
    (by intro h; exact (by decide : (1 : Nat) ≠ 0) h.1)
    rfl hd1 (scalar_chunks_nat count (by omega)) hs1
    (by rw [hd]; exact fillPositiveLength (amount - 1) (by omega) (by omega))
    (by simp only [copyPairSourceMask, hdeltaS, Bool.false_eq_true, ite_false])
    hg0 hread0 hwrite0 hloop hlast hreadLast
    (by
      have he : int (((kept - 1) % 64 : Nat) : Int) + int 1 = int extent := by
        rw [packedInt_add]
        rfl
      rw [he]
      exact hwriteLast)
  have hout : words amount = target := nov21mutation_leftPrefixEncoding xs count hc
  have hstate : heap amount = shiftFreshHeap s (target.map some) :=
    congrArg (fun w => shiftFreshHeap s (w.map some)) hout
  change (copyChunks 1 (int 1) 0 (int ((count + 1 : Nat) : Int)) (int kept)).run (heap 0) =
    (.ok (), shiftFreshHeap s (target.map some))
  exact hrun.trans (congrArg (fun state => ((.ok () : Except Error Unit), state)) hstate)

private theorem nov21mutation_leftCopy (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length) :
    (copyChunks 1 (int 1) 0 (int ((count + 1 : Nat) : Int))
      (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs))
        ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs))
        ((encodeBits (shiftLeftBits xs count)).map some)) := by
  by_cases hshort : xs.length - count ≤ 128
  · exact shiftWindowLeftCopy xs count hn hc hshort
  · exact nov21mutation_leftCopyLong xs count hn hc (by omega)

private def nov21mutation_rightSource (xs : List Bool) (kept j : Nat) : U64 :=
  if j * 64 < kept then packedPrefix xs j 64 else u64 0

private theorem nov21mutation_rightFirst (xs : List Bool) (count : Nat)
    (hc : count < xs.length) (hfull : (count / 64 + 1) * 64 ≤ xs.length) :
    nov21mutation_firstWord (nov21mutation_rightSource xs (xs.length - count) 0)
      (count % 64) = packedPrefix (shiftRightBits xs count) (count / 64) 64 := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  apply packedBit_ext
  intro bit hb
  rw [nov21mutation_firstWord_bit _ _ bit (by omega) hb,
    packedWord_bit _ _ bit hb, shiftSingleRightGet xs count _ hc]
  by_cases hi : count % 64 ≤ bit
  · rw [if_pos hi, if_pos (by omega), nov21mutation_rightSource,
      if_pos (by omega), packedWord_bit xs 0 (bit - count % 64) (by omega)]
    congr 1
    omega
  · rw [if_neg hi, if_neg (by omega)]

private theorem nov21mutation_rightCarryBit (xs : List Bool) (count j bit : Nat)
    (hj : 0 < j) (hb : bit < 64)
    (hvalid : (count / 64 + j) * 64 + bit < xs.length) :
    packedBit (copyPairCarry
      (nov21mutation_rightSource xs (xs.length - count) (j - 1))
      (nov21mutation_rightSource xs (xs.length - count) j) (count % 64)) bit =
      xs.getD ((count / 64 + j) * 64 + bit - count) false := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  rw [nov21mutation_carryBit _ _ _ bit (by omega) hb]
  by_cases hi : count % 64 ≤ bit
  · rw [if_pos hi, nov21mutation_rightSource, if_pos (by omega),
      packedWord_bit xs j (bit - count % 64) (by omega)]
    congr 1
    omega
  · rw [if_neg hi, nov21mutation_rightSource, if_pos (by omega),
      packedWord_bit xs (j - 1) (bit + (64 - count % 64)) (by omega)]
    congr 1
    omega

private theorem nov21mutation_rightMiddle (xs : List Bool) (count j : Nat)
    (hc : count < xs.length) (hj : 0 < j)
    (hfull : (count / 64 + j + 1) * 64 ≤ xs.length) :
    copyPairCarry
      (nov21mutation_rightSource xs (xs.length - count) (j - 1))
      (nov21mutation_rightSource xs (xs.length - count) j) (count % 64) =
      packedPrefix (shiftRightBits xs count) (count / 64 + j) 64 := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  apply packedBit_ext
  intro bit hb
  rw [nov21mutation_rightCarryBit xs count j bit hj hb (by omega),
    packedWord_bit _ _ bit hb, shiftSingleRightGet xs count _ hc, if_pos (by omega)]

private theorem nov21mutation_rightLast (xs : List Bool) (count j extent : Nat)
    (hc : count < xs.length) (hj : 0 < j) (he : extent ≤ 64)
    (hlen : xs.length = (count / 64 + j) * 64 + extent) :
    nov21mutation_lastWord
      (copyPairCarry
        (nov21mutation_rightSource xs (xs.length - count) (j - 1))
        (nov21mutation_rightSource xs (xs.length - count) j) (count % 64)) extent =
      packedPrefix (shiftRightBits xs count) (count / 64 + j) 64 := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  apply packedBit_ext
  intro bit hb
  rw [nov21mutation_lastWord_bit _ extent bit he hb,
    packedWord_bit _ _ bit hb, shiftSingleRightGet xs count _ hc]
  by_cases hi : bit < extent
  · rw [if_pos hi, if_pos (by omega),
      nov21mutation_rightCarryBit xs count j bit hj hb (by omega)]
  · rw [if_neg hi, if_neg (by omega)]

private theorem nov21mutation_rightOutside (xs : List Bool) (count chunk : Nat)
    (hc : count < xs.length) (hj : chunk < count / 64) :
    packedPrefix (shiftRightBits xs count) chunk 64 = u64 0 := by
  have hmod : count % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv := Nat.mod_add_div count 64
  apply packedBit_ext
  intro bit hb
  rw [packedWord_bit _ chunk bit hb, shiftSingleRightGet xs count _ hc,
    if_neg (by omega), packedBit_zero]

private theorem nov21mutation_rightPrefixEncoding (xs : List Bool) (count : Nat)
    (hc : count < xs.length) :
    nov21mutation_wordPrefix (encodeBits (shiftRightBits xs count))
      (encodeBits (List.replicate xs.length false)) (count / 64)
      (wordCount xs.length - count / 64) = encodeBits (shiftRightBits xs count) := by
  have hq : count / 64 ≤ wordCount xs.length := by unfold wordCount; omega
  apply nov21mutation_wordPrefix_complete
  · simp only [packedEncoded_length, shiftSingleRightLength, List.length_replicate]
  · simp only [packedEncoded_length, List.length_replicate]
    omega
  · intro j hj houtside
    have hj' : j < wordCount xs.length := by
      simpa only [packedEncoded_length, List.length_replicate] using hj
    have hbefore : j < count / 64 := by omega
    rw [shiftNearZerosGet,
      shiftNearEncodedGet (shiftRightBits xs count) j
        (by rw [shiftSingleRightLength]; exact hj'),
      nov21mutation_rightOutside xs count j hc hbefore]

private theorem nov21mutation_alignedGatherFromRead (src : Nat) (index last : I64)
    (s : State) (word : U64) (hr : (mutableGet src index).run s = (.ok word, s)) :
    (glueSrcBitChunks src index last u64Max (int 0)).run s = (.ok word, s) := by
  have hid : lshr_int (and_int word u64Max) (int 0) = word := by
    apply packedBit_ext
    intro bit hb
    rw [JuliaLean.Derived.Topic3.Group2.concat_lshr_zero, scalar_packedBit_and, packedBit_max]
    simp only [hb, decide_true, Bool.and_true]
  simp only [glueSrcBitChunks, shape_run_bind, hr,
    show ¬ int 0 > int 0 from by decide, and_false, ite_false, hid, shape_run_pure]

private theorem nov21mutation_alignedGather (xs : List Bool) (words : List U64)
    (j : Nat) (last : I64) (hn : xs.length ≤ 9223372036854775807)
    (hj : j < wordCount xs.length) :
    (glueSrcBitChunks 0 (int ((j + 1 : Nat) : Int)) last u64Max (int 0)).run
      (shiftFreshHeap (initWords (encodeBits xs)) (words.map some)) =
      (.ok (packedPrefix xs j 64),
        shiftFreshHeap (initWords (encodeBits xs)) (words.map some)) :=
  nov21mutation_alignedGatherFromRead _ _ _ _ _
    (nov21mutation_freshReadSource xs words hn j hj)

private theorem nov21mutation_rightCopyLong (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length)
    (hlong : 128 < count % 64 + (xs.length - count)) :
    (copyChunks 1 (int ((count + 1 : Nat) : Int)) 0 (int 1)
      (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs))
        ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs))
        ((encodeBits (shiftRightBits xs count)).map some)) := by
  let kept := xs.length - count
  let start := count / 64
  let offset := count % 64
  let total := wordCount xs.length
  let amount := total - start
  let target := encodeBits (shiftRightBits xs count)
  let zeros := encodeBits (List.replicate xs.length false)
  let s := initWords (encodeBits xs)
  let words := fun j => nov21mutation_wordPrefix target zeros start j
  let heap := fun j => shiftFreshHeap s ((words j).map some)
  let source := nov21mutation_rightSource xs kept
  have hoffset : offset < 64 := Nat.mod_lt _ (by decide)
  have hcountSplit : count = start * 64 + offset := by
    have h := Nat.mod_add_div count 64
    dsimp only [start, offset]
    omega
  have hlengthSplit : xs.length = start * 64 + offset + kept := by
    dsimp only [kept]
    omega
  have hkept : 64 < kept := by dsimp only [offset, kept] at *; omega
  have htotal : total = (xs.length - 1) / 64 + 1 := by
    dsimp only [total, wordCount]
    omega
  have hamount3 : 3 ≤ amount := by dsimp only [amount]; omega
  have hstartEnd : start + amount = total := by dsimp only [amount]; omega
  have hzlen : zeros.length = total := by
    simp only [zeros, packedEncoded_length, List.length_replicate]
    rfl
  have htlen : target.length = total := by
    simp only [target, packedEncoded_length, shiftSingleRightLength]
    rfl
  have hzbound : zeros.length ≤ 9223372036854775807 := by
    rw [hzlen, htotal]
    omega
  have hwlen : ∀ j, (words j).length = zeros.length := by
    intro j
    exact nov21mutation_wordPrefix_length target zeros start j
  have hsourceInterior : ∀ j, j < amount - 1 → j * 64 < kept := by
    intro j hj
    omega
  have hdestfull : ∀ j, j < amount - 1 → (start + j + 1) * 64 ≤ xs.length := by
    intro j hj
    omega
  have hshift : int 64 - int offset = int ((64 - offset : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    omega
  have hg : ∀ j, j < amount - 1 → ∀ w,
      (glueSrcBitChunks 0 (int 1 + int j)
        (int (((kept - 1) / 64 + 1 : Nat) : Int))
        (shl_int u64Max (int 0)) (int 0)).run (heap w) =
        (.ok (source j), heap w) := by
    intro j hj w
    have hs := hsourceInterior j hj
    have hi : j < wordCount xs.length := by unfold wordCount; omega
    have h := nov21mutation_alignedGather xs (words w) j
      (int (((kept - 1) / 64 + 1 : Nat) : Int)) hn hi
    have hindex : int 1 + int j = int ((j + 1 : Nat) : Int) := by
      rw [packedInt_add]
      apply congrArg int
      omega
    rw [hindex, show shl_int u64Max (int 0) = u64Max from rfl]
    have he : source j = packedPrefix xs j 64 := by
      dsimp only [source, nov21mutation_rightSource]
      rw [if_pos hs]
    rw [he]
    exact h
  have hfirstWord : nov21mutation_firstWord (source 0) offset =
      target.getD start (u64 0) := by
    rw [show target.getD start (u64 0) =
        packedPrefix (shiftRightBits xs count) start 64 from
      shiftNearEncodedGet _ start (by rw [shiftSingleRightLength]; change start < total; omega)]
    exact nov21mutation_rightFirst xs count hc (by have h := hdestfull 0 (by omega); omega)
  have hread0 : (mutableGet 1 (int ((start + 1 : Nat) : Int))).run (heap 0) =
      (.ok (u64 0), heap 0) := by
    have h := shiftNearFreshRead s zeros start hzbound (by rw [hzlen]; omega)
    rw [shiftNearZerosGet] at h
    exact h
  have hwrite0 : (mutableSet 1 (nov21mutation_firstWord (source 0) offset)
      (int ((start + 1 : Nat) : Int))).run (heap 0) = (.ok (), heap 1) := by
    rw [hfirstWord]
    exact shiftNearFreshWrite s zeros start (target.getD start (u64 0)) hzbound
      (by rw [hzlen]; omega)
  let readWord : Nat → BitMutationM U64 := fun j =>
    glueSrcBitChunks 0 (int 1 + int j)
      (int (((kept - 1) / 64 + 1 : Nat) : Int))
      (shl_int u64Max (int 0)) (int 0)
  let writeWord : Nat → U64 → U64 → BitMutationM Unit := fun j previous next =>
    mutableSet 1 (or_int (lshr_int previous (int 64 - int offset)) (shl_int next (int offset)))
      (int ((start + 1 : Nat) : Int) + int j)
  let action : Nat → U64 → BitMutationM U64 := fun j previous =>
    nov21mutation_copyStep (readWord j) (writeWord j previous)
  have hstep : ∀ j, j < amount - 2 →
      (action (j + 1) (source j)).run (heap (j + 1)) =
        (.ok (source (j + 1)), heap (j + 2)) := by
    intro j hj
    have hindex : int ((start + 1 : Nat) : Int) + int ((j + 1 : Nat) : Int) =
        int ((start + (j + 1) + 1 : Nat) : Int) := by
      rw [packedInt_add]
      apply congrArg int
      omega
    have hcarry : or_int (lshr_int (source j) (int 64 - int offset))
        (shl_int (source (j + 1)) (int offset)) =
        target.getD (start + (j + 1)) (u64 0) := by
      rw [hshift]
      change copyPairCarry (source j) (source (j + 1)) offset = _
      rw [show target.getD (start + (j + 1)) (u64 0) =
          packedPrefix (shiftRightBits xs count) (start + (j + 1)) 64 from
        shiftNearEncodedGet _ _ (by rw [shiftSingleRightLength]; change start + (j + 1) < total; omega)]
      have h := nov21mutation_rightMiddle xs count (j + 1) hc (by omega)
        (hdestfull (j + 1) (by omega))
      simpa only [show j + 1 - 1 = j by omega] using h
    have hw := shiftNearFreshWrite s (words (j + 1)) (start + (j + 1))
      (target.getD (start + (j + 1)) (u64 0))
      (by rw [hwlen]; exact hzbound) (by rw [hwlen, hzlen]; omega)
    have hw' : (mutableSet 1 (target.getD (start + (j + 1)) (u64 0))
        (int ((start + (j + 1) + 1 : Nat) : Int))).run (heap (j + 1)) =
        (.ok (), heap (j + 2)) := hw
    let word := or_int (lshr_int (source j) (int 64 - int offset))
      (shl_int (source (j + 1)) (int offset))
    have he := (congrArg (fun i => (mutableSet 1 word i).run (heap (j + 1))) hindex).trans
      (congrArg (fun w => (mutableSet 1 w (int ((start + (j + 1) + 1 : Nat) : Int))).run (heap (j + 1))) hcarry)
    have hread := hg (j + 1) (by omega) (j + 1)
    have hwrite := he.trans hw'
    with_reducible
      exact nov21mutation_copyStepFromRuns (readWord (j + 1))
        (writeWord (j + 1) (source j)) _ _ _ hread hwrite
  have hrange := nov21mutation_forIn_range action source (fun j => heap (j + 1))
    (amount - 2) (by intro j hj; exact hstep j hj)
  have hd : int total - int ((start + 1 : Nat) : Int) =
      int ((amount - 1 : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    omega
  have hloopend : int total - int ((start + 1 : Nat) : Int) - int 1 =
      int ((amount - 2 : Nat) : Int) := by
    rw [dequeIntSub, dequeIntSub]
    apply congrArg int
    omega
  have hloop : (forIn (intRange (int 1) (int total - int ((start + 1 : Nat) : Int) - int 1))
      (source 0) (fun i previous => do
        let next ← glueSrcBitChunks 0 (int 1 + i)
          (int (((kept - 1) / 64 + 1 : Nat) : Int))
          (shl_int u64Max (int 0)) (int 0)
        mutableSet 1 (or_int (lshr_int previous (int 64 - int offset)) (shl_int next (int offset)))
          (int ((start + 1 : Nat) : Int) + i)
        pure (ForInStep.yield next))).run (heap 1) =
      (.ok (source (amount - 2)), heap (amount - 1)) := by
    rw [hloopend, packedObserve_intRange (amount - 2) (by omega), List.forIn_map]
    simpa only [action, readWord, writeWord, nov21mutation_copyStep, bind_assoc, pure_bind,
      show amount - 2 + 1 = amount - 1 by omega] using hrange
  have hlastIndexSource : int 1 + (int total - int ((start + 1 : Nat) : Int)) =
      int amount := by
    rw [hd, packedInt_add]
    apply congrArg int
    omega
  have hlast : ((if int (((kept - 1) / 64 + 1 : Nat) : Int) ≥
        int 1 + (int total - int ((start + 1 : Nat) : Int)) then
      glueSrcBitChunks 0 (int 1 + (int total - int ((start + 1 : Nat) : Int)))
        (int (((kept - 1) / 64 + 1 : Nat) : Int))
        (shl_int u64Max (int 0)) (int 0)
      else pure (u64 0)) : BitMutationM U64).run (heap (amount - 1)) =
        (.ok (source (amount - 1)), heap (amount - 1)) := by
    rw [hlastIndexSource]
    by_cases hs : (amount - 1) * 64 < kept
    · have hge : int (((kept - 1) / 64 + 1 : Nat) : Int) ≥ int amount := by
        change (int amount).val ≤ (int (((kept - 1) / 64 + 1 : Nat) : Int)).val
        rw [packedInt_val amount (by omega), packedInt_val ((kept - 1) / 64 + 1) (by omega)]
        omega
      rw [if_pos hge, show shl_int u64Max (int 0) = u64Max from rfl]
      have he : source (amount - 1) = packedPrefix xs (amount - 1) 64 := by
        dsimp only [source, nov21mutation_rightSource]
        rw [if_pos hs]
      rw [he]
      have h := nov21mutation_alignedGather xs (words (amount - 1)) (amount - 1)
        (int (((kept - 1) / 64 + 1 : Nat) : Int)) hn
        (by unfold wordCount; omega)
      simpa only [show amount - 1 + 1 = amount by omega] using h
    · have hge : ¬ int (((kept - 1) / 64 + 1 : Nat) : Int) ≥ int amount := by
        change ¬ (int amount).val ≤ (int (((kept - 1) / 64 + 1 : Nat) : Int)).val
        rw [packedInt_val amount (by omega), packedInt_val ((kept - 1) / 64 + 1) (by omega)]
        omega
      rw [if_neg hge]
      have he : source (amount - 1) = u64 0 := by
        dsimp only [source, nov21mutation_rightSource]
        rw [if_neg hs]
      rw [he]
      rfl
  have hlastIndex : int ((start + (amount - 1) + 1 : Nat) : Int) = int total := by
    apply congrArg int
    omega
  have hreadLast : (mutableGet 1 (int total)).run (heap (amount - 1)) =
      (.ok (u64 0), heap (amount - 1)) := by
    have h := shiftNearFreshRead s (words (amount - 1)) (start + (amount - 1))
      (by rw [hwlen]; exact hzbound) (by rw [hwlen, hzlen]; omega)
    have he : (words (amount - 1)).getD (start + (amount - 1)) (u64 0) = u64 0 := by
      rw [nov21mutation_wordPrefix_get target zeros start (amount - 1) _
        (by rw [hzlen]; omega), if_neg (by omega)]
      exact shiftNearZerosGet xs.length (start + (amount - 1))
    rw [he, hlastIndex] at h
    exact h
  let extent := (xs.length - 1) % 64 + 1
  have hextent : extent ≤ 64 := by dsimp only [extent]; omega
  have hdecomp : xs.length = (start + (amount - 1)) * 64 + extent := by
    dsimp only [extent]
    omega
  have hlastWord : nov21mutation_lastWord
      (copyPairCarry (source (amount - 2)) (source (amount - 1)) offset) extent =
        target.getD (start + (amount - 1)) (u64 0) := by
    rw [show target.getD (start + (amount - 1)) (u64 0) =
        packedPrefix (shiftRightBits xs count) (start + (amount - 1)) 64 from
      shiftNearEncodedGet _ _ (by rw [shiftSingleRightLength]; change start + (amount - 1) < total; omega)]
    have h := nov21mutation_rightLast xs count (amount - 1) extent hc (by omega) hextent hdecomp
    simpa only [show amount - 1 - 1 = amount - 2 by omega] using h
  have hwriteLast : (mutableSet 1
      (nov21mutation_lastWord
        (copyPairCarry (source (amount - 2)) (source (amount - 1)) offset) extent)
      (int total)).run (heap (amount - 1)) = (.ok (), heap amount) := by
    rw [hlastWord]
    have h := shiftNearFreshWrite s (words (amount - 1)) (start + (amount - 1))
      (target.getD (start + (amount - 1)) (u64 0))
      (by rw [hwlen]; exact hzbound) (by rw [hwlen, hzlen]; omega)
    rw [hlastIndex] at h
    have h' : (mutableSet 1 (target.getD (start + (amount - 1)) (u64 0)) (int total)).run
        (heap (amount - 1)) = (.ok (), heap (amount - 1 + 1)) := h
    simpa only [show amount - 1 + 1 = amount by omega] using h'
  have hendD : int ((count + 1 : Nat) : Int) + int kept - int 1 = int xs.length := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    dsimp only [kept]
    omega
  have hendS : int 1 + int kept - int 1 = int kept := by
    rw [packedInt_add, dequeIntSub]
    apply congrArg int
    omega
  have hd1 : getChunksId (int ((count + 1 : Nat) : Int) + int kept - int 1) =
      (int total, int (((xs.length - 1) % 64 : Nat) : Int)) := by
    rw [hendD]
    have h := scalar_chunks_nat (xs.length - 1) (by omega)
    simpa only [show xs.length - 1 + 1 = xs.length by omega, htotal] using h
  have hs1 : getChunksId (int 1 + int kept - int 1) =
      (int (((kept - 1) / 64 + 1 : Nat) : Int), int (((kept - 1) % 64 : Nat) : Int)) := by
    rw [hendS]
    have h := scalar_chunks_nat (kept - 1) (by omega)
    simpa only [show kept - 1 + 1 = kept by omega] using h
  have hdeltaS : (int (((kept - 1) / 64 + 1 : Nat) : Int) - int 1 == int 0) = false := by
    have he : int (((kept - 1) / 64 + 1 : Nat) : Int) - int 1 =
        int (((kept - 1) / 64 : Nat) : Int) := by
      rw [dequeIntSub]
      apply congrArg int
      omega
    rw [he]
    exact fillPositiveLength ((kept - 1) / 64) (by omega) (by omega)
  have hg0 : (glueSrcBitChunks 0 (int 1)
      (int (((kept - 1) / 64 + 1 : Nat) : Int))
      (shl_int u64Max (int 0)) (int 0)).run (heap 0) = (.ok (source 0), heap 0) := by
    have h := hg 0 (by omega) 0
    rw [show int ((0 : Nat) : Int) = int 0 from rfl, shape_int_add_zero] at h
    exact h
  have hrun := nov21mutation_forwardRun 1 0 (int ((count + 1 : Nat) : Int)) (int 1)
    (int kept) (int ((start + 1 : Nat) : Int)) (int total)
    (int 1) (int (((kept - 1) / 64 + 1 : Nat) : Int))
    (int offset) (int (((xs.length - 1) % 64 : Nat) : Int))
    (int 0) (int (((kept - 1) % 64 : Nat) : Int))
    (shl_int u64Max (int 0))
    (source 0) (source (amount - 2)) (source (amount - 1)) (u64 0) (u64 0)
    (heap 0) (heap 1) (heap (amount - 1)) (heap amount)
    (fillPositiveLength kept (by omega) (by omega))
    (by intro h; exact (by decide : (1 : Nat) ≠ 0) h.1)
    (scalar_chunks_nat count (by omega)) hd1 rfl hs1
    (by rw [hd]; exact fillPositiveLength (amount - 1) (by omega) (by omega))
    (by simp only [copyPairSourceMask, hdeltaS, Bool.false_eq_true, ite_false])
    hg0 hread0 hwrite0 hloop hlast hreadLast
    (by
      have he : int (((xs.length - 1) % 64 : Nat) : Int) + int 1 = int extent := by
        rw [packedInt_add]
        rfl
      rw [he, hshift]
      exact hwriteLast)
  have hout : words amount = target := nov21mutation_rightPrefixEncoding xs count hc
  have hstate : heap amount = shiftFreshHeap s (target.map some) :=
    congrArg (fun w => shiftFreshHeap s (w.map some)) hout
  change (copyChunks 1 (int ((count + 1 : Nat) : Int)) 0 (int 1) (int kept)).run (heap 0) =
    (.ok (), shiftFreshHeap s (target.map some))
  exact hrun.trans (congrArg (fun state => ((.ok () : Except Error Unit), state)) hstate)

private theorem nov21mutation_rightCopy (xs : List Bool) (count : Nat)
    (hn : xs.length ≤ 9223372036854775807) (hc : count < xs.length) :
    (copyChunks 1 (int ((count + 1 : Nat) : Int)) 0 (int 1)
      (int ((xs.length - count : Nat) : Int))).run
      (shiftFreshHeap (initWords (encodeBits xs))
        ((encodeBits (List.replicate xs.length false)).map some)) =
      (.ok (), shiftFreshHeap (initWords (encodeBits xs))
        ((encodeBits (shiftRightBits xs count)).map some)) := by
  by_cases hshort : count % 64 + (xs.length - count) ≤ 128
  · exact shiftWindowRightCopy xs count hn hc hshort
  · exact nov21mutation_rightCopyLong xs count hn hc (by omega)

private theorem nov21mutation_unsignedRuns (xs : List Bool) (i : U64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.toNat) (hi : i.val.toNat < xs.length)
    :
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    let s := initWords (encodeBits xs)
    (Layer5.Layer2.shiftLeftUnsignedModel (vectorBits xs) i).run s =
      (.ok A, shiftFreshHeap s ((encodeBits (shiftLeftBits xs i.val.toNat)).map some)) ∧
    (Layer5.Layer2.shiftRightUnsignedModel (vectorBits xs) i).run s =
      (.ok A, shiftFreshHeap s ((encodeBits (shiftRightBits xs i.val.toNat)).map some)) := by
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  let count := i.val.toNat
  have hcast : int i.val = int count := congrArg int (shiftSingleUnsignedNat i).symm
  have hsum : int count + int 1 = int ((count + 1 : Nat) : Int) := by
    rw [packedInt_add]
    rfl
  have hdiff : int xs.length - int count = int ((xs.length - count : Nat) : Int) := by
    rw [dequeIntSub]
    apply congrArg int
    dsimp only [count]
    omega
  have hcmp : JuliaLean.base.int.unsigned (vectorBits xs).len > i := by
    change i.val < (JuliaLean.base.int.unsigned (int xs.length)).val
    rw [shiftFreshUnsignedLength xs.length hn, ← shiftSingleUnsignedNat i]
    omega
  have ha := shiftFreshZeroVector xs.length (by omega) hn s
  have hcL := nov21mutation_leftCopy xs count hn hi
  have hcR := nov21mutation_rightCopy xs count hn hi
  constructor
  · apply shiftSingleLeftFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
      Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
      (vectorBits xs) A i s _ _ (shiftSingleUnsignedNonzero i hp) hcmp ha
    change (copyChunks 1 (int 1) 0 (int i.val + int 1) (int xs.length - int i.val)).run _ = _
    rw [hcast, hsum, hdiff]
    exact hcL
  · apply shiftSingleRightFrom JuliaLean.base.int.unsigned (fun x : U64 => int x.val)
      Layer5.Layer2.copyBitVectorPublic Layer5.Layer2.zeroBitVectorModel
      (vectorBits xs) A i s _ _ (shiftSingleUnsignedNonzero i hp) hcmp ha
    change (copyChunks 1 (int i.val + int 1) 0 (int 1) (int xs.length - int i.val)).run _ = _
    rw [hcast, hsum, hdiff]
    exact hcR

private theorem nov21mutation_signedRuns (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.natAbs) (hi : i.val.natAbs < xs.length)
    :
    let B := vectorBits xs
    let s := initWords (encodeBits xs)
    let A : BitVector := ⟨1, int xs.length, [int xs.length]⟩
    let left := if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs
    let right := if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs
    (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel B i).run s =
        (.ok A, shiftFreshHeap s ((encodeBits left).map some)) ∧
    (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
      Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel B i).run s =
        (.ok A, shiftFreshHeap s ((encodeBits right).map some)) := by
  dsimp only
  by_cases hs : 0 ≤ i.val
  · have hmag := shiftSingleNonnegativeMagnitude i hs
    have h := nov21mutation_unsignedRuns xs (JuliaLean.base.int.unsigned i) hn
      (by rw [hmag]; exact hp) (by rw [hmag]; exact hi)
    rw [hmag] at h
    have hcond : i ≥ int 0 := hs
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq, hcond, hs, ite_true]
    exact h
  · have hmag := shiftSingleNegativeMagnitude i hs
    have h := nov21mutation_unsignedRuns xs (JuliaLean.base.int.unsigned (-i)) hn
      (by rw [hmag]; exact hp) (by rw [hmag]; exact hi)
    rw [hmag] at h
    have hcond : ¬ i ≥ int 0 := hs
    simp only [bitVectorShiftLeftSigned, bitVectorShiftRightSigned, id_eq, hcond, hs, ite_false,
      Layer5.Layer2.shiftLeftSignedArgModel, Layer5.Layer2.shiftRightSignedArgModel]
    exact ⟨h.2, h.1⟩

private theorem nov21mutation_signedCorrect (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807)
    (hp : 0 < i.val.natAbs) (hi : i.val.natAbs < xs.length)
    :
    ∃ A leftState rightState,
      (bitVectorShiftLeftSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftUnsignedModel Layer5.Layer2.shiftRightSignedArgModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, leftState) ∧
      (bitVectorShiftRightSigned id JuliaLean.base.int.unsigned
        Layer5.Layer2.shiftLeftSignedArgModel Layer5.Layer2.shiftRightUnsignedModel
        (vectorBits xs) i).run (initWords (encodeBits xs)) = (.ok A, rightState) ∧
      bitValues leftState A = (if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs) ∧
      bitValues rightState A = (if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs) ∧
      Layer5.Layer2.PackedInvariant leftState A ∧ Layer5.Layer2.PackedInvariant rightState A := by
  let left := if i.val ≥ 0 then shiftLeftBits xs i.val.natAbs else shiftRightBits xs i.val.natAbs
  let right := if i.val ≥ 0 then shiftRightBits xs i.val.natAbs else shiftLeftBits xs i.val.natAbs
  let s := initWords (encodeBits xs)
  let A : BitArray 1 := ⟨1, int xs.length, [int xs.length]⟩
  have hl : left.length = xs.length := by
    unfold left
    split <;> simp only [shiftSingleLeftLength, shiftSingleRightLength]
  have hr : right.length = xs.length := by
    unfold right
    split <;> simp only [shiftSingleLeftLength, shiftSingleRightLength]
  have hol := shiftFreshObservations s left A (by rw [hl]; exact hn) rfl
    (by change int xs.length = int left.length; rw [hl])
  have hor := shiftFreshObservations s right A (by rw [hr]; exact hn) rfl
    (by change int xs.length = int right.length; rw [hr])
  have hrun := nov21mutation_signedRuns xs i hn hp hi
  exact ⟨A, shiftFreshHeap s ((encodeBits left).map some), shiftFreshHeap s ((encodeBits right).map some),
    hrun.1, hrun.2, hol.1, hor.1, hol.2, hor.2⟩

private theorem nov21mutation_shiftAgrees (xs : List Bool) (i : I64)
    (hn : xs.length ≤ 9223372036854775807) : Layer5.Layer2.ShiftAgrees xs i := by
  by_cases hzero : i = int 0
  · exact BitarraysShift_zeroAt xs i hn hzero
  · by_cases hover : xs.length ≤ i.val.natAbs
    · exact BitarraysShift_oversized xs i hn hover
    · have hp : 0 < i.val.natAbs := by
        have hne : i.val ≠ 0 := by
          intro hz
          apply hzero
          apply Subtype.ext
          exact hz
        cases hv : i.val with
        | ofNat n =>
          change 0 < n
          have hn : n ≠ 0 := by
            intro hz
            apply hne
            rw [hv, hz]
            rfl
          omega
        | negSucc n =>
          change 0 < n + 1
          omega
      obtain ⟨A, leftState, rightState, hrL, hrR, hvL, hvR, _, _⟩ :=
        nov21mutation_signedCorrect xs i hn hp (by omega)
      unfold Layer5.Layer2.ShiftAgrees
      dsimp only
      rw [hrL, hrR]
      exact ⟨hvL, hvR⟩

end

namespace Layer5

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable



theorem ShiftAgreesReasonable_proven : ShiftAgreesReasonable := by
  intro xs i _ _ hn
  apply nov21mutation_shiftAgrees xs i
  change xs.length < 4611686018427387903 at hn
  omega

theorem ShiftAgrees_proven : ShiftAgrees := by
  intro xs i hn
  apply nov21mutation_shiftAgrees xs i
  change xs.length < 4611686018427387903 at hn
  omega
end Layer5

def entriesShift1 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-native-shift-values", juliaFile := "base/bitarray.jl",
    juliaFns := ["<<(B::BitVector, i::UInt)", ">>>(B::BitVector, i::UInt)",
      ">>(B::BitVector, i::Union{Int,UInt})", "<<(B::BitVector, i::Int)",
      ">>>(B::BitVector, i::Int)"],
    statement := "Every successful native signed or unsigned shift returns an independent vector of the same logical length, moves bits in the requested direction, fills vacated positions with false, and leaves the source's logical bits unchanged, including typemin(Int) and arbitrarily large UInt counts.",
    source := "base/bitarray.jl:1326-1340,1377,1415,1423", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.NativeShiftContract.ValuesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.NativeShiftContract.ValuesReasonable_weaken,
    rstatus := .proven, rthm := some ``nativeShiftValuesReasonable_proven,
    prop := ``NativeShiftContract.Values, thm := some ``nativeShiftValues_proven,
    notes := "All readable source heaps and alias-resized chunk arrays are included. Allocation and source-storage failures remain explicit outcomes; this contract covers every successful result." },
  { id := "bitarrays-shift", juliaFile := "base/bitarray.jl", juliaFns := ["<<(::BitVector, ::Int)", ">>(::BitVector, ::Int)", ">>>(::BitVector, ::Int)", "<<(::BitVector, ::UInt)", ">>>(::BitVector, ::UInt)"],
    statement := "For every Int shift count, signed left and right shifts move logical bits in the documented direction, fill vacated positions with false, and handle typemin and typemax.", source := "base/bitarray.jl:1333-1423",
    rprop := some ``JuliaLean.Proofs.base.bitarray.Layer5.ShiftAgreesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Layer5.ShiftAgreesReasonable_weaken,
    rstatus := .proven, rthm := some ``Layer5.ShiftAgreesReasonable_proven,
    status := .proven, prop := ``Layer5.ShiftAgrees, thm := some ``Layer5.ShiftAgrees_proven,
    notes := "The contract covers canonical vectors with length below maxVectorLength and all native signed shift counts." },
  { id := "bitarrays-circshift-empty", juliaFile := "base/bitarray.jl", juliaFns := ["circshift!(::BitVector, ::Integer)", "circshift!(::BitVector, ::BitVector, ::Integer)"],
    statement := "For empty BitVectors, both circular-shift methods return the original vector for every successfully converted Integer shift.", source := "base/bitarray.jl:1425-1444; base/multidimensional.jl:1257-1266",
    rprop := some ``JuliaLean.Proofs.base.bitarray.Layer2.CircshiftEmptyAgreesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Layer2.CircshiftEmptyAgreesReasonable_weaken,
    rstatus := .refuted, rthm := some ``_root_.JuliaLean.Proofs.base.bitarray.Layer2.CircshiftEmptyAgreesReasonable_refuted,
    status := .refuted, prop := ``Layer2.CircshiftEmptyAgrees, thm := some ``JuliaLean.Derived.Topic3.Group2.BitarraysCircshiftEmpty_refuted,
    issue := "#41402, #54294 (closed, related); no exact duplicate found" },
  { id := "bitarrays-circshift-nonempty", juliaFile := "base/bitarray.jl", juliaFns := ["circshift!(::BitVector, ::Integer)", "circshift!(::BitVector, ::BitVector, ::Integer)"],
    statement := "For nonempty vectors, circshift!(B, k) rotates like circshift! on Vector{Bool}. With independent storage, circshift!(dest, B, k) rotates the same logical values into dest. Both preserve packed padding.",
    source := "base/bitarray.jl:1425-1444; base/abstractarray.jl:3730-3757; base/multidimensional.jl:1248-1256; base/Base_compiler.jl:222-225",
    rprop := some ``JuliaLean.Proofs.base.bitarray.CircshiftNonemptyAgreesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.CircshiftNonemptyAgreesReasonable_weaken,
    rstatus := .proven, rthm := some ``CircshiftNonemptyAgreesReasonable_proven,
    status := .todo, prop := ``CircshiftNonemptyAgrees, thm := none,
    notes := "The pure list theorem assumes length < 2^62; the full contract also requires both in-place and independent-storage behavior." }
]

end JuliaLean.Proofs.base.bitarray
