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
import JuliaLean.Proofs.base.bitarray.arith
import JuliaLean.Proofs.base.bitarray.cmp
import JuliaLean.Proofs.base.bitarray.copyto_vcat
import JuliaLean.Proofs.base.bitarray.bitarray
import JuliaLean.Proofs.base.bitarray.copyto_append
import JuliaLean.Proofs.base.bitarray.MemoryBounds
import JuliaLean.Proofs.base.bitarray.CopyPushHelpers
import JuliaLean.Proofs.base.bitarray.CopyPushHelpersBounds
import JuliaLean.Proofs.base.bitarray.CopyPushHelpersGrowth
import JuliaLean.Proofs.base.essentials



set_option Elab.async false



set_option Elab.async false
namespace JuliaLean.Proofs.base.bitarray

open JuliaLean.Registry

open _root_.JuliaLean.Reasonable

theorem AbstractArrayCopyAgreesReasonable_proven : AbstractArrayCopyAgreesReasonable := by
  intro xs dest _ hd hc
  apply _root_.JuliaLean.Derived.Topic5.Group2.abs_abstractArrayCopy_bounded xs dest hc
  simp [ReasonableInt] at hd
  omega

theorem BitArrayCopytoAgreesReasonable_proven : BitArrayCopytoAgreesReasonable := by
  intro dest src hd hs
  apply _root_.JuliaLean.Derived.Topic5.Group2.copyto_native_bounded dest src
  all_goals
    simp [ReasonableInt] at hd hs
    omega

section
open _root_.JuliaLean _root_.JuliaLean.base.array _root_.JuliaLean.base.bitarray
open _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4

private theorem compareBoolLists_self (xs : List Bool) :
    Layer5.Layer2.compareBoolLists xs xs = int 0 := by
  induction xs with
  | nil => rfl
  | cons bit xs ih => cases bit <;> exact ih

/-- A same-length copy returns the destination, which then equals the source and compares as zero.
Sources: `base/bitarray.jl:429-447,1206-1218` at `f755f49a`. -/
theorem copyto_equal_and_cmp_zero (dest src : List Bool) (hlen : src.length = dest.length)
    (hsrc : ReasonableInt (Int.ofNat src.length))
    (hdest : ReasonableInt (Int.ofNat dest.length)) :
    let d : BitVector := ⟨0, int dest.length, [int dest.length]⟩
    let s : BitVector := ⟨1, int src.length, [int src.length]⟩
    let copied := (bitArrayCopyto d s).run
      (MutableMemory.initialMany [(encodeBits dest).map some, (encodeBits src).map some])
    copied.1 = .ok d ∧
      ((bitArrayEqual (Layer5.Layer2.bitArrayChunkEqualPublic copied.2) d s).run copied.2).1 =
        .ok true ∧
      ((bitVectorCmp (A := Unit) _root_.JuliaLean.base.int.trailing_zeros
        _root_.JuliaLean.base.int.top_set_bit
        (fun m n => int (_root_.JuliaLean.base.operators.cmpInteger
          _root_.JuliaLean.base.int.lt _root_.JuliaLean.base.int.lt m n)) d s).run copied.2).1 =
        .ok (int 0) := by
  have hd : dest.length ≤ 9223372036854775807 := by
    simp [ReasonableInt] at hdest
    omega
  have hs : src.length < 4611686018427387903 := by
    simp [ReasonableInt] at hsrc
    omega
  have hsrcNative : src.length ≤ 9223372036854775807 := by omega
  have hwords := packedEncoded_lengthBound src hsrcNative
  have hdrop : dest.drop src.length = [] := by
    rw [hlen, List.drop_length]
  have hrun := _root_.JuliaLean.Derived.Topic5.Group2.copy_native_run dest src (by omega) hd
  simp only [hdrop, List.append_nil] at hrun
  dsimp only
  rw [hrun, ← hlen]
  refine ⟨rfl, ?_, ?_⟩
  · let state := MutableMemory.initialMany [(encodeBits src).map some, (encodeBits src).map some]
    change ((bitArrayEqual (Layer5.Layer2.bitArrayChunkEqualPublic state)
      (⟨0, int src.length, [int src.length]⟩ : BitVector)
      (⟨1, int src.length, [int src.length]⟩ : BitVector)).run state).1 = .ok true
    have hc := equalityChunksRun state 0 1 state
    change (Layer5.Layer2.bitArrayChunkEqualPublic state 0 1).run state =
      (.ok (state.contents 0 == state.contents 1), state) at hc
    rw [show state.contents 0 = (encodeBits src).map some from
          equalityInitialLeft _ _ hwords,
        show state.contents 1 = (encodeBits src).map some from
          equalityInitialRight _ _ hwords, beq_self_eq_true] at hc
    have hdims : bitArraySizeRanked (⟨0, int src.length, [int src.length]⟩ : BitVector) =
        bitArraySizeRanked (⟨1, int src.length, [int src.length]⟩ : BitVector) := rfl
    simpa only [bitArrayEqual, bitArrayEqualWith, hdims, bne_self_eq_false,
      Bool.false_eq_true, ite_false] using congrArg Prod.fst hc
  · have hc :=
      _root_.JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2.BitarrayBitVectorComparisonAgrees_proven
        src src (by exact hs) (by exact hs)
    change Layer5.Layer2.BitVectorComparisonAgrees src src at hc
    unfold Layer5.Layer2.BitVectorComparisonAgrees at hc
    rw [compareBoolLists_self] at hc
    exact hc
end

section

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

def AppendPrependAgreesReasonable : Prop :=
  ∀ (left right : List Bool),
    ReasonableInt (Int.ofNat left.length) → ReasonableInt (Int.ofNat right.length) →
    AppendPrependAgreesAt left right

theorem AppendPrependAgreesReasonable_weaken : AppendPrependAgrees → AppendPrependAgreesReasonable := by
  intro h left right _ _
  unfold AppendPrependAgrees at h
  with_reducible exact h left right

end
def entriesCopyto1 : List JuliaLean.Registry.Entry := [
  { id := "bitarrays-append-prepend", juliaFile := "base/bitarray.jl", juliaFns := ["append!(::BitVector, ::BitVector)", "prepend!(::BitVector, ::BitVector)", "copy_chunks!", "copy_chunks_rtol!"],
    statement := "append!(B, C) and prepend!(B, C) compute [B; C] and [C; B] and keep the chunk invariant, also when C === B.", source := "append!/prepend! docstrings (base/array.jl); unused bits zero (base/bitarray.jl:5-6)",
    rprop := some ``JuliaLean.Proofs.base.bitarray.AppendPrependAgreesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.AppendPrependAgreesReasonable_weaken,
    status := .todo, prop := ``AppendPrependAgrees, thm := none,
    notes := "The legacy allocator leaves a primitive word unassigned when either operation grows an empty target to 65 bits. This model counterexample is not a Julia runtime refutation." }
]
def entriesCopyto2 : List JuliaLean.Registry.Entry := [
  { id := "memsafety-bitarray-copy-chunks", juliaFile := "base/bitarray.jl", juliaFns := ["copy_chunks!", "fill_chunks!", "copy_to_bitarray_chunks!", "copyto!"],
    statement := "Every bit position reached after copyto!'s public range checks maps to an in-bounds source and destination chunk.", source := "BitArray chunk-count invariant at base/bitarray.jl:5-6; copyto! checks at base/bitarray.jl:454-469",
    status := .proven, prop := ``JuliaLean.MemSafety.G4.BitArrayCopyChunksInBounds,
    thm := some ``JuliaLean.MemSafety.G4.bitArrayCopyChunksInBounds }
]
def entriesCopyto3 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-abstract-array-copy-agrees", juliaFile := "base/bitarray.jl", juliaFns := ["unsafe_copyto!@449", "_copyto_int!@456", "_copyto_bitarray!@507", "copyto!@429", "copyto!@454", "copyto!@466"],
    statement := "Copying Boolean elements from an abstract array stores them in order and leaves the unused destination suffix unchanged.", source := "obvious invariant; base/bitarray.jl:429",
    status := .todo, prop := ``AbstractArrayCopyAgrees, thm := none,
    rprop := some ``AbstractArrayCopyAgreesReasonable,
    rweaken := some ``AbstractArrayCopyAgreesReasonable_weaken,
    rstatus := .proven, rthm := some ``AbstractArrayCopyAgreesReasonable_proven,
    notes := "The full list harness permits destination lengths that wrap as Julia Int; the native-sized reasonable tier is proved." },
  { id := "bitarray-array-conversions-keep-bits", juliaFile := "base/bitarray.jl", juliaFns := ["copy_chunks!@135", "copy_chunks_rtol!@189", "copy_to_bitarray_chunks!@261", "fill!@368", "_insert_int!@885", "unsafe_copyto!@449", "_copyto_int!@456", "_copyto_bitarray!@507", "gen_bitarray@573", "gen_bitarray@594", "gen_bitarrayN@596", "gen_bitarrayN@597", "copyto!@429", "copyto!@454", "copyto!@466", "::Type{T}@535", "BitArray@536", "BitArray@566", "convert@569", "$f@1194", "/@1197", "/@1198"],
    statement := "Converting between BitArray and Boolean arrays preserves every logical element.", source := "obvious invariant; base/bitarray.jl:135",
    status := .todo, prop := ``ArrayConversionsKeepBits, thm := none,
    rprop := some ``ArrayConversionsKeepBitsReasonable,
    rweaken := some ``ArrayConversionsKeepBitsReasonable_weaken,
    rstatus := .proven, rthm := some ``_root_.JuliaLean.Derived.Topic5.Group2.ArrayConversionsKeepBitsReasonable_proven,
    notes := "An unrestricted input list can be longer than any native BitArray result. The reasonable tier is proved." }
]
namespace Layer5

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray

def BitArrayConcatenationReasonable : Prop :=
  ∀ (vectors : List (List Bool)),
    ReasonableInt (Int.ofNat vectors.length) →
    (∀ xs ∈ vectors, ReasonableInt (Int.ofNat xs.length)) →
    vectors.length > 0 →
    (∀ xs ∈ vectors, xs.length < maxVectorLength) →
    vectors.length < maxVectorLength →
    (vectors.flatten.length < maxVectorLength) →
    let handles : List BitVector :=
      (vectors.zip (List.range vectors.length)).map fun (xs, handle) =>
        ⟨handle, int xs.length, [int xs.length]⟩
    let state := MutableMemory.initialMany
      (vectors.map fun xs => (encodeBits xs).map some)
    let vertical := (bitArrayVcatVectors handles
      (fun n => _root_.JuliaLean.Proofs.base.bitarray.Layer5.Layer2.allocateBitArrayModel [n])).run state
    match vertical.1 with
    | .ok v =>
        v.dims = [int (Int.ofNat vectors.flatten.length)] ∧
        bitValues vertical.2 v = vectors.flatten ∧
        _root_.JuliaLean.Proofs.base.bitarray.Layer5.Layer2.PackedInvariant vertical.2 v ∧
        ((∀ xs ∈ vectors, xs.length = (vectors.headD []).length) →
          let horizontal := (bitArrayHcatVectors handles
            (fun rows cols => _root_.JuliaLean.Proofs.base.bitarray.Layer5.Layer2.allocateBitArrayModel [rows, cols])).run state
          match horizontal.1 with
          | .ok h =>
              h.dims = [int (Int.ofNat (vectors.headD []).length), int (Int.ofNat vectors.length)] ∧
              bitValues horizontal.2 h = vectors.flatten ∧
              _root_.JuliaLean.Proofs.base.bitarray.Layer5.Layer2.PackedInvariant horizontal.2 h
          | .error _ => False)
    | .error _ => False

theorem BitArrayConcatenationReasonable_weaken :
    BitArrayConcatenation → BitArrayConcatenationReasonable := by
  intro h vectors _ _
  apply h vectors

end Layer5
def entriesCopyto4 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-bit-array-concatenation", juliaFile := "base/bitarray.jl", juliaFns := ["hcat@1847", "vcat@1860", "hcat@1874", "_cat@1924"],
    statement := "Variadic BitVector vcat flattens inputs in order; hcat preserves dimensions and column-major order for equal-length inputs. Both results preserve packed padding.", source := "base/bitarray.jl:1847-1875; unused bits are zero (base/bitarray.jl:5-6)",
    rprop := some ``JuliaLean.Proofs.base.bitarray.Layer5.BitArrayConcatenationReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Layer5.BitArrayConcatenationReasonable_weaken,
    status := .todo, prop := ``Layer5.BitArrayConcatenation, thm := none, notes := "No complete exact proof returned. Julia's primitive words are readable, so this is an old allocator-model blocker rather than a Julia refutation." }
]
def entriesCopyto5 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-bit-array-copyto-agrees", juliaFile := "base/bitarray.jl", juliaFns := ["copy_chunks!@135", "copy_chunks_rtol!@189", "copy_to_bitarray_chunks!@261", "unsafe_copyto!@449", "_copyto_int!@456", "_copyto_bitarray!@507", "copyto!@429", "copyto!@454", "copyto!@466", "::Type{T}@535"],
    statement := "copyto! copies the source bits and preserves any untouched destination suffix.", source := "obvious invariant; base/bitarray.jl:135",
    status := .todo, prop := ``BitArrayCopytoAgrees, thm := none,
    rprop := some ``BitArrayCopytoAgreesReasonable,
    rweaken := some ``BitArrayCopytoAgreesReasonable_weaken,
    rstatus := .proven, rthm := some ``BitArrayCopytoAgreesReasonable_proven,
    notes := "The proof covers both native-sized lists. The full proposition also quantifies over lists too long to represent with a Julia Int length." }
]
section

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

def MatrixHcatAgreesReasonable : Prop :=
  ∀ (rows : Nat) (left right : List Bool),
    ReasonableInt (Int.ofNat rows) → ReasonableInt (Int.ofNat left.length) →
    ReasonableInt (Int.ofNat right.length) → left.length = right.length →
    MatrixHcatAgreesAt rows left right

theorem MatrixHcatAgreesReasonable_weaken : MatrixHcatAgrees → MatrixHcatAgreesReasonable := by
  intro h rows left right _ _ _ hl
  unfold MatrixHcatAgrees at h
  with_reducible exact h rows left right hl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrixHcat_inconsistent_shape : ¬ MatrixHcatAgreesReasonable := by
  intro h
  have witness := h 2 [true] [true] (by decide) (by decide) (by decide) rfl
  unfold MatrixHcatAgreesAt at witness
  simp only [bitArrayHcatArrays, JuliaLean.base.bitarray.copyChunks] at witness
  exact witness
end

namespace Layer5

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray

def MatrixVcatAgreesReasonable : Prop :=
  ∀ (columns : Nat) (inputs : List (Nat × List Bool)),
    ReasonableInt (Int.ofNat columns) → ReasonableInt (Int.ofNat inputs.length) →
    (∀ input ∈ inputs, ReasonableInt (Int.ofNat input.1) ∧
      ReasonableInt (Int.ofNat input.2.length)) →
    inputs.length > 0 →
    inputs.length < maxVectorLength →
    (∀ input ∈ inputs, input.2.length = input.1 * columns) →
    (∀ input ∈ inputs, input.1 < maxVectorLength) →
    (∀ input ∈ inputs, input.2.length < maxVectorLength) →
    columns < maxVectorLength →
    inputs.foldl (fun rows input => rows + input.1) 0 < maxVectorLength →
    (inputs.foldl (fun rows input => rows + input.1) 0) * columns < maxVectorLength →
    let arrays : List BitMatrix :=
      (inputs.zip (List.range inputs.length)).map fun (input, handle) =>
        ⟨handle, int (Int.ofNat input.2.length),
          [int (Int.ofNat input.1), int (Int.ofNat columns)]⟩
    let state := MutableMemory.initialMany
      (inputs.map fun input => (encodeBits input.2).map some)
    let result := (bitArrayVcatMatrices arrays
      (fun A d => (bitArraySizeRanked A).getD (d.val.toNat - 1) (int 0))
      _root_.JuliaLean.Proofs.base.bitarray.Layer5.Layer2.allocateMatrixModel).run state
    match result.1 with
    | .ok output =>
        let rows := inputs.foldl (fun total input => total + input.1) 0
        let expected := (List.range columns).flatMap fun column =>
          inputs.flatMap fun input =>
            (List.range input.1).map fun row =>
              input.2.getD (row + column * input.1) false
        output.dims = [int (Int.ofNat rows), int (Int.ofNat columns)] ∧
          bitValues result.2 output = expected ∧
          _root_.JuliaLean.Proofs.base.bitarray.Layer5.Layer2.PackedInvariant result.2 output
    | .error _ => False

theorem MatrixVcatAgreesReasonable_weaken :
    MatrixVcatAgrees → MatrixVcatAgreesReasonable := by
  intro h columns inputs _ _ _
  apply h columns inputs

end Layer5
def entriesCopyto6 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-matrix-hcat-agrees", juliaFile := "base/bitarray.jl", juliaFns := ["hcat@1847", "vcat@1860", "hcat@1874", "_cat@1924"],
    statement := "Horizontal concatenation of BitMatrices joins columns and preserves their row order.", source := "obvious invariant; base/bitarray.jl:1847",
    rprop := some ``JuliaLean.Proofs.base.bitarray.MatrixHcatAgreesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.MatrixHcatAgreesReasonable_weaken,
    status := .todo, prop := ``MatrixHcatAgrees, thm := none, notes := "The list harness admits rows=2 with left=right=[true], which cannot represent two matrices. Lean disproves both tiers on that input. The harness also loses the column count for a zero-row matrix." },
  { id := "bitarray-matrix-vcat-agrees", juliaFile := "base/bitarray.jl", juliaFns := ["vcat@1898"],
    statement := "Variadic BitMatrix vcat joins each input's rows independently in every column, preserves column-major order and dimensions, and keeps packed padding zero.", source := "base/bitarray.jl:1898-1922; unused bits are zero (base/bitarray.jl:5-6)",
    rprop := some ``JuliaLean.Proofs.base.bitarray.Layer5.MatrixVcatAgreesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Layer5.MatrixVcatAgreesReasonable_weaken,
    status := .todo, prop := ``Layer5.MatrixVcatAgrees, thm := none, notes := "The legacy allocator model produces an undefinedReference error for one 65-by-1 input (matrixVcat_model_error). Julia primitive UInt64 words are readable, so this is a model defect." }
]

namespace Models2Group11

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models2Group11

private def nov22BoolCopyArrayInput {T : Type} {N : Nat}
    (input : BoolCopyArray T N) : Prop :=
  ReasonableInt (Int.ofNat N) ∧
  ReasonableJInt input.reference.mem.ptr.address ∧
  ReasonableInt (Int.ofNat input.reference.mem.arrayElement) ∧
  ReasonableJInt input.reference.mem.layoutBytes ∧
  ReasonableJInt input.reference.ptr_or_offset ∧
  ReasonableInt (Int.ofNat input.dimensions.values.length) ∧
  (∀ dimension ∈ input.dimensions.values, ReasonableJInt dimension)

private def nov22BoolCopyStateInput (input : BoolCopyState) : Prop :=
  (∀ address : Nat, ReasonableJInt (input.heap.byteAt address)) ∧
  ReasonableInt (Int.ofNat input.accesses.length) ∧
  (∀ event ∈ input.accesses,
    ReasonableJInt event.address ∧
    ReasonableInt (Int.ofNat event.width) ∧
    ReasonableJInt event.index ∧
    (∀ length : I64, event.arrayLength = some length → ReasonableJInt length))

private theorem nov22FrameObserverWeaken {before after : BoolCopyState} {tail : Prop}
    (h : after.heap.validByte = before.heap.validByte ∧
      after.accesses.take before.accesses.length = before.accesses ∧
      (∀ address : U64,
        ¬ BoolCopyWrittenAddress (after.accesses.drop before.accesses.length) address.val.toNat →
        after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat) ∧ tail) :
    after.heap.validByte = before.heap.validByte ∧
      after.accesses.take before.accesses.length = before.accesses ∧
      (∀ address : U64, ReasonableJInt address →
        ¬ BoolCopyWrittenAddress (after.accesses.drop before.accesses.length) address.val.toNat →
        after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat) ∧ tail := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  intro address _ houtside
  exact h.2.2.1 address houtside

private theorem nov22BoolTransferObserverWeaken (N : Nat) (dst : BoolCopyArray U64 1) (posD : I64)
    (src : BoolCopyArray Bool N) (posS count : I64) (before : BoolCopyState)
    (h :
    let result := (copyBoolChunks dst posD src posS count).run before
    let after := result.2
    match result.1 with
    | .error _ => False
    | .ok returned =>
      BoolCopySafeReturn dst posD count after returned ∧
      after.heap.validByte = before.heap.validByte ∧
      after.accesses.take before.accesses.length = before.accesses ∧
      (∀ event ∈ after.accesses.drop before.accesses.length,
        event.withinArray = true ∧ event.validBytes = true ∧ event.canonicalBool = true) ∧
      (∀ bitIndex : Nat, bitIndex < 64 * (boolCopyDimensionProduct dst).toNat →
        boolCopyPackedBit after.heap (boolCopyStoredBase dst) bitIndex =
          if (posD.val - 1).toNat ≤ bitIndex ∧
              bitIndex < (posD.val - 1).toNat + count.val.toNat then
            (before.heap.readByte
              (boolCopyReadStart src posS + (bitIndex - (posD.val - 1).toNat))).val
          else boolCopyPackedBit before.heap (boolCopyStoredBase dst) bitIndex) ∧
      (∀ offset : Nat, offset < count.val.toNat →
        after.heap.readByte (boolCopyReadStart src posS + offset) =
          before.heap.readByte (boolCopyReadStart src posS + offset)) ∧
      (∀ address : U64,
        ¬ (boolCopyWriteStart dst posD ≤ address.val.toNat ∧
          address.val.toNat < boolCopyWriteStart dst posD + boolCopyWriteSize posD count) →
        after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat)) :
    let result := (copyBoolChunks dst posD src posS count).run before
    let after := result.2
    match result.1 with
    | .error _ => False
    | .ok returned =>
      BoolCopySafeReturn dst posD count after returned ∧
      after.heap.validByte = before.heap.validByte ∧
      after.accesses.take before.accesses.length = before.accesses ∧
      (∀ event ∈ after.accesses.drop before.accesses.length,
        event.withinArray = true ∧ event.validBytes = true ∧ event.canonicalBool = true) ∧
      (∀ bitIndex : Nat, ReasonableInt (Int.ofNat bitIndex) → bitIndex < 64 * (boolCopyDimensionProduct dst).toNat →
        boolCopyPackedBit after.heap (boolCopyStoredBase dst) bitIndex =
          if (posD.val - 1).toNat ≤ bitIndex ∧
              bitIndex < (posD.val - 1).toNat + count.val.toNat then
            (before.heap.readByte
              (boolCopyReadStart src posS + (bitIndex - (posD.val - 1).toNat))).val
          else boolCopyPackedBit before.heap (boolCopyStoredBase dst) bitIndex) ∧
      (∀ offset : Nat, ReasonableInt (Int.ofNat offset) → offset < count.val.toNat →
        after.heap.readByte (boolCopyReadStart src posS + offset) =
          before.heap.readByte (boolCopyReadStart src posS + offset)) ∧
      (∀ address : U64,
        ReasonableJInt address → ¬ (boolCopyWriteStart dst posD ≤ address.val.toNat ∧
          address.val.toNat < boolCopyWriteStart dst posD + boolCopyWriteSize posD count) →
        after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat) := by
  cases hrun : (copyBoolChunks dst posD src posS count).run before with
  | mk result after =>
    rw [hrun] at h
    cases result with
    | error error => exact h
    | ok returned =>
      rcases h with ⟨hreturn, hvalid, hlog, hevents, hbits, hsource, houtside⟩
      refine ⟨hreturn, hvalid, hlog, hevents, ?_, ?_, ?_⟩
      · intro bitIndex _ hindex
        exact hbits bitIndex hindex
      · intro offset _ hoffset
        exact hsource offset hoffset
      · intro address _ haddress
        exact houtside address haddress

private theorem nov22DumpTransferObserverWeaken (dst : BoolCopyArray U64 1) (bind : I64) (src : BoolCopyArray Bool 1)
    (before : BoolCopyState)
    (h :
    let posD := int (dumpBoolCacheStart bind)
    let count := int (dumpBoolCacheCount dst bind)
    let startBit := (dumpBoolCacheStart bind - 1).toNat
    let bitCount := (dumpBoolCacheCount dst bind).toNat
    let result := (dumpBoolCache dst bind src).run before
    let after := result.2
    result.1 = .ok none ∧
    after.heap.validByte = before.heap.validByte ∧
    after.accesses.take before.accesses.length = before.accesses ∧
    (∀ event ∈ after.accesses.drop before.accesses.length,
      event.withinArray = true ∧ event.validBytes = true ∧ event.canonicalBool = true) ∧
    (∀ bitIndex : Nat, bitIndex < 64 * (boolCopyDimensionProduct dst).toNat →
      boolCopyPackedBit after.heap (boolCopyStoredBase dst) bitIndex =
        if startBit ≤ bitIndex ∧ bitIndex < startBit + bitCount then
          (before.heap.readByte (boolCopyStoredBase src + (bitIndex - startBit))).val
        else boolCopyPackedBit before.heap (boolCopyStoredBase dst) bitIndex) ∧
    (∀ offset : Nat, offset < bitCount →
      after.heap.readByte (boolCopyStoredBase src + offset) =
        before.heap.readByte (boolCopyStoredBase src + offset)) ∧
    (∀ address : U64,
      ¬ (boolCopyWriteStart dst posD ≤ address.val.toNat ∧
        address.val.toNat < boolCopyWriteStart dst posD + boolCopyWriteSize posD count) →
      after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat)) :
    let posD := int (dumpBoolCacheStart bind)
    let count := int (dumpBoolCacheCount dst bind)
    let startBit := (dumpBoolCacheStart bind - 1).toNat
    let bitCount := (dumpBoolCacheCount dst bind).toNat
    let result := (dumpBoolCache dst bind src).run before
    let after := result.2
    result.1 = .ok none ∧
    after.heap.validByte = before.heap.validByte ∧
    after.accesses.take before.accesses.length = before.accesses ∧
    (∀ event ∈ after.accesses.drop before.accesses.length,
      event.withinArray = true ∧ event.validBytes = true ∧ event.canonicalBool = true) ∧
    (∀ bitIndex : Nat, ReasonableInt (Int.ofNat bitIndex) → bitIndex < 64 * (boolCopyDimensionProduct dst).toNat →
      boolCopyPackedBit after.heap (boolCopyStoredBase dst) bitIndex =
        if startBit ≤ bitIndex ∧ bitIndex < startBit + bitCount then
          (before.heap.readByte (boolCopyStoredBase src + (bitIndex - startBit))).val
        else boolCopyPackedBit before.heap (boolCopyStoredBase dst) bitIndex) ∧
    (∀ offset : Nat, ReasonableInt (Int.ofNat offset) → offset < bitCount →
      after.heap.readByte (boolCopyStoredBase src + offset) =
        before.heap.readByte (boolCopyStoredBase src + offset)) ∧
    (∀ address : U64,
      ReasonableJInt address → ¬ (boolCopyWriteStart dst posD ≤ address.val.toNat ∧
        address.val.toNat < boolCopyWriteStart dst posD + boolCopyWriteSize posD count) →
      after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat) := by
  rcases h with ⟨hreturn, hvalid, hlog, hevents, hbits, hsource, houtside⟩
  refine ⟨hreturn, hvalid, hlog, hevents, ?_, ?_, ?_⟩
  · intro bitIndex _ hindex
    exact hbits bitIndex hindex
  · intro offset _ hoffset
    exact hsource offset hoffset
  · intro address _ haddress
    exact houtside address haddress

end Models2Group11

namespace Models1Group15

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

private def nov22PackedOutcome {N M : Nat} (dest : BitArray N) (doffs : I64)
    (src : BitArray M) (soffs n : I64) (before : MutableMemory U64)
    (result : Except JuliaLean.base.array.Error (BitArray N) × MutableMemory U64) : Prop :=
  (PackedCopyInterval dest doffs src soffs n →
    result.1 = .ok dest ∧ DestinationFrame before result.2 dest.chunks ∧
    ConsistentPackedArray result.2 dest ∧
    (n.val = 0 → result.2 = before) ∧
    (∀ i : Nat, ReasonableInt (Int.ofNat i) → i < dest.len.val.toNat →
      PackedBitValue result.2 dest i =
        if doffs.val - 1 ≤ (i : Int) ∧ (i : Int) < doffs.val - 1 + n.val then
          PackedBitValue before src ((i : Int) - doffs.val + soffs.val).toNat
        else PackedBitValue before dest i)) ∧
  (¬ PackedCopyInterval dest doffs src soffs n → result.2 = before ∧
    result.1 = .error (if n.val < 0 then
      .argument "Number of elements to copy must be non-negative." else .bounds))

private theorem nov22PackedOutcomeWeaken {N M : Nat} (dest : BitArray N) (doffs : I64)
    (src : BitArray M) (soffs n : I64) (before : MutableMemory U64)
    (result : Except JuliaLean.base.array.Error (BitArray N) × MutableMemory U64)
    (h : PackedCopyOutcome dest doffs src soffs n before result) :
    nov22PackedOutcome dest doffs src soffs n before result := by
  refine ⟨?_, h.2⟩
  intro hinterval
  rcases h.1 hinterval with ⟨hreturn, hframe, hpacked, hzero, hbits⟩
  refine ⟨hreturn, hframe, hpacked, hzero, ?_⟩
  intro i _ hi
  exact hbits i hi

end Models1Group15

namespace Models2Group11

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models2Group11

def BoolCopyAllInputsFrameReasonable : Prop :=
  ∀ (N : Nat) (dst : BoolCopyArray U64 1) (posD : I64)
    (src : BoolCopyArray Bool N) (posS count : I64) (before : BoolCopyState),
    nov22BoolCopyArrayInput dst → nov22BoolCopyArrayInput src →
    ReasonableJInt posD → ReasonableJInt posS → ReasonableJInt count →
    nov22BoolCopyStateInput before →
    let result := (copyBoolChunks dst posD src posS count).run before
    let after := result.2
    let newEvents := after.accesses.drop before.accesses.length
    after.heap.validByte = before.heap.validByte ∧
    after.accesses.take before.accesses.length = before.accesses ∧
    (∀ address : U64, ReasonableJInt address → ¬ BoolCopyWrittenAddress newEvents address.val.toNat →
      after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat) ∧
    match result.1 with
    | .ok _ => True
    | .error error => ∃ message : String, error = .assertion message

theorem BoolCopyAllInputsFrameReasonable_weaken :
    BoolCopyAllInputsFrame → BoolCopyAllInputsFrameReasonable := by
  intro h N dst posD src posS count before _ _ _ _ _ _
  apply nov22FrameObserverWeaken
  apply h N dst posD src posS count before

def BoolCopySafeBitTransferReasonable : Prop :=
  ∀ (N : Nat) (dst : BoolCopyArray U64 1) (posD : I64)
    (src : BoolCopyArray Bool N) (posS count : I64) (before : BoolCopyState),
    nov22BoolCopyArrayInput dst → nov22BoolCopyArrayInput src →
    ReasonableJInt posD → ReasonableJInt posS → ReasonableJInt count →
    nov22BoolCopyStateInput before →
    BoolCopySafeInput before dst posD src posS count →
    let result := (copyBoolChunks dst posD src posS count).run before
    let after := result.2
    match result.1 with
    | .error _ => False
    | .ok returned =>
      BoolCopySafeReturn dst posD count after returned ∧
      after.heap.validByte = before.heap.validByte ∧
      after.accesses.take before.accesses.length = before.accesses ∧
      (∀ event ∈ after.accesses.drop before.accesses.length,
        event.withinArray = true ∧ event.validBytes = true ∧ event.canonicalBool = true) ∧
      (∀ bitIndex : Nat, ReasonableInt (Int.ofNat bitIndex) → bitIndex < 64 * (boolCopyDimensionProduct dst).toNat →
        boolCopyPackedBit after.heap (boolCopyStoredBase dst) bitIndex =
          if (posD.val - 1).toNat ≤ bitIndex ∧
              bitIndex < (posD.val - 1).toNat + count.val.toNat then
            (before.heap.readByte
              (boolCopyReadStart src posS + (bitIndex - (posD.val - 1).toNat))).val
          else boolCopyPackedBit before.heap (boolCopyStoredBase dst) bitIndex) ∧
      (∀ offset : Nat, ReasonableInt (Int.ofNat offset) → offset < count.val.toNat →
        after.heap.readByte (boolCopyReadStart src posS + offset) =
          before.heap.readByte (boolCopyReadStart src posS + offset)) ∧
      (∀ address : U64,
        ReasonableJInt address → ¬ (boolCopyWriteStart dst posD ≤ address.val.toNat ∧
          address.val.toNat < boolCopyWriteStart dst posD + boolCopyWriteSize posD count) →
        after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat)

theorem BoolCopySafeBitTransferReasonable_weaken :
    BoolCopySafeBitTransfer → BoolCopySafeBitTransferReasonable := by
  intro h N dst posD src posS count before _ _ _ _ _ _
  intro hsafe
  apply nov22BoolTransferObserverWeaken N dst posD src posS count before
  apply h N dst posD src posS count before hsafe

def BoolCopyReturnedWordStoredReasonable : Prop :=
  ∀ (N : Nat) (dst : BoolCopyArray U64 1) (posD : I64)
    (src : BoolCopyArray Bool N) (posS count : I64) (before : BoolCopyState),
    nov22BoolCopyArrayInput dst → nov22BoolCopyArrayInput src →
    ReasonableJInt posD → ReasonableJInt posS → ReasonableJInt count →
    nov22BoolCopyStateInput before →
    let result := (copyBoolChunks dst posD src posS count).run before
    match result.1 with
    | .ok (some word) =>
      ∃ event : BoolCopyAccess,
        (result.2.accesses.drop before.accesses.length).getLast? = some event ∧
        event.kind = .chunkWrite ∧ event.width = 8 ∧
        boolCopyWordValue result.2.heap event.address.val.toNat = word.val
    | _ => True

theorem BoolCopyReturnedWordStoredReasonable_weaken :
    BoolCopyReturnedWordStored → BoolCopyReturnedWordStoredReasonable := by
  intro h N dst posD src posS count before _ _ _ _ _ _
  apply h N dst posD src posS count before

def DumpBoolCacheAllInputsFrameReasonable : Prop :=
  ∀ (dst : BoolCopyArray U64 1) (bind : I64) (src : BoolCopyArray Bool 1)
    (before : BoolCopyState),
    nov22BoolCopyArrayInput dst → nov22BoolCopyArrayInput src →
    ReasonableJInt bind → nov22BoolCopyStateInput before →
    let result := (dumpBoolCache dst bind src).run before
    let after := result.2
    let newEvents := after.accesses.drop before.accesses.length
    after.heap.validByte = before.heap.validByte ∧
    after.accesses.take before.accesses.length = before.accesses ∧
    (∀ address : U64, ReasonableJInt address → ¬ BoolCopyWrittenAddress newEvents address.val.toNat →
      after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat) ∧
    match result.1 with
    | .ok _ => True
    | .error error => ∃ message : String, error = .assertion message

theorem DumpBoolCacheAllInputsFrameReasonable_weaken :
    DumpBoolCacheAllInputsFrame → DumpBoolCacheAllInputsFrameReasonable := by
  intro h dst bind src before _ _ _ _
  apply nov22FrameObserverWeaken
  apply h dst bind src before

def DumpBoolCacheSafeBitTransferReasonable : Prop :=
  ∀ (dst : BoolCopyArray U64 1) (bind : I64) (src : BoolCopyArray Bool 1)
    (before : BoolCopyState),
    nov22BoolCopyArrayInput dst → nov22BoolCopyArrayInput src →
    ReasonableJInt bind → nov22BoolCopyStateInput before →
    DumpBoolCacheSafeInput before dst bind src →
    let posD := int (dumpBoolCacheStart bind)
    let count := int (dumpBoolCacheCount dst bind)
    let startBit := (dumpBoolCacheStart bind - 1).toNat
    let bitCount := (dumpBoolCacheCount dst bind).toNat
    let result := (dumpBoolCache dst bind src).run before
    let after := result.2
    result.1 = .ok none ∧
    after.heap.validByte = before.heap.validByte ∧
    after.accesses.take before.accesses.length = before.accesses ∧
    (∀ event ∈ after.accesses.drop before.accesses.length,
      event.withinArray = true ∧ event.validBytes = true ∧ event.canonicalBool = true) ∧
    (∀ bitIndex : Nat, ReasonableInt (Int.ofNat bitIndex) → bitIndex < 64 * (boolCopyDimensionProduct dst).toNat →
      boolCopyPackedBit after.heap (boolCopyStoredBase dst) bitIndex =
        if startBit ≤ bitIndex ∧ bitIndex < startBit + bitCount then
          (before.heap.readByte (boolCopyStoredBase src + (bitIndex - startBit))).val
        else boolCopyPackedBit before.heap (boolCopyStoredBase dst) bitIndex) ∧
    (∀ offset : Nat, ReasonableInt (Int.ofNat offset) → offset < bitCount →
      after.heap.readByte (boolCopyStoredBase src + offset) =
        before.heap.readByte (boolCopyStoredBase src + offset)) ∧
    (∀ address : U64,
      ReasonableJInt address → ¬ (boolCopyWriteStart dst posD ≤ address.val.toNat ∧
        address.val.toNat < boolCopyWriteStart dst posD + boolCopyWriteSize posD count) →
      after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat)

theorem DumpBoolCacheSafeBitTransferReasonable_weaken :
    DumpBoolCacheSafeBitTransfer → DumpBoolCacheSafeBitTransferReasonable := by
  intro h dst bind src before _ _ _ _
  intro hsafe
  apply nov22DumpTransferObserverWeaken dst bind src before
  apply h dst bind src before hsafe

def DumpBoolCacheSuccessfulReturnReasonable : Prop :=
  ∀ (dst : BoolCopyArray U64 1) (bind : I64) (src : BoolCopyArray Bool 1)
    (before : BoolCopyState),
    nov22BoolCopyArrayInput dst → nov22BoolCopyArrayInput src →
    ReasonableJInt bind → nov22BoolCopyStateInput before →
    match ((dumpBoolCache dst bind src).run before).1 with
    | .ok returned => returned = none
    | .error _ => True

theorem DumpBoolCacheSuccessfulReturnReasonable_weaken :
    DumpBoolCacheSuccessfulReturn → DumpBoolCacheSuccessfulReturnReasonable := by
  intro h dst bind src before _ _ _ _
  apply h dst bind src before

end Models2Group11

namespace Models1Group15

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

def PackedOffsetsValuesReasonable : Prop :=
  ∀ (N M : Nat) (dest : BitArray N) (doffs : I64) (src : BitArray M)
    (soffs n : I64) (s : MutableMemory U64),
    ArrayInput dest → ArrayInput src → HeapInput s →
    ReasonableJInt doffs → ReasonableJInt soffs → ReasonableJInt n →
    ConsistentPackedArray s dest → ConsistentPackedArray s src →
    (dest.chunks = src.chunks ∨ DisjointChunkWindows s dest.chunks src.chunks) →
    nov22PackedOutcome dest doffs src soffs n s
      ((JuliaLean.base.bitarray.Models1Group15.copytoPackedInt dest doffs src soffs n).run s) ∧
    nov22PackedOutcome dest doffs src soffs n s
      ((JuliaLean.base.bitarray.Models1Group15.copytoPackedOffsets dest doffs src soffs n).run s) ∧
    (PackedCopyInterval dest doffs src soffs n →
      nov22PackedOutcome dest doffs src soffs n s
        ((JuliaLean.base.bitarray.Models1Group15.unsafeCopytoPacked dest doffs src soffs n).run s))

theorem PackedOffsetsValuesReasonable_weaken :
    PackedOffsetsValues → PackedOffsetsValuesReasonable := by
  intro h N M dest doffs src soffs n s _ _ _ _ _ _ hdest hsrc halias
  apply And.intro
  · apply nov22PackedOutcomeWeaken
    apply (h N M dest doffs src soffs n s hdest hsrc halias).1
  · apply And.intro
    · apply nov22PackedOutcomeWeaken
      apply (h N M dest doffs src soffs n s hdest hsrc halias).2.1
    · intro hinterval
      apply nov22PackedOutcomeWeaken
      apply (h N M dest doffs src soffs n s hdest hsrc halias).2.2 hinterval

theorem PackedOffsetsValues_proven : PackedOffsetsValues :=
  CopyPushHelpers.packed_offset_values_of_positive_transfer
    (fun _ _ dest doffs src soffs count before =>
      CopyPushHelpers.packed_offset_positive_transfer dest src doffs soffs count before)

theorem PackedOffsetsValuesReasonable_proven : PackedOffsetsValuesReasonable :=
  PackedOffsetsValuesReasonable_weaken PackedOffsetsValues_proven

end Models1Group15

namespace Models2Group11

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models2Group11
open JuliaLean.base.pointer hiding U64 I64 u64

private theorem nov22AddressIdempotent (address : Nat) :
    addressMod (addressMod address) = addressMod address := by
  exact Nat.mod_mod _ _

/-- Eight consecutive addresses remain distinct even across native wrap. -/
private theorem nov22EightAddressesDistinct (start i j : Nat)
    (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    addressMod (start + i) ≠ addressMod (start + j) := by
  unfold addressMod
  omega

private theorem nov22ReadByteWriteByte (heap : ByteHeap) (store read : Nat)
    (value : Byte) :
    (heap.writeByte store value).readByte read =
      if addressMod read == addressMod store then value else heap.readByte read := by
  simp only [ByteHeap.readByte, ByteHeap.writeByte, nov22AddressIdempotent]

private theorem nov22WriteBytesPreserve (heap : ByteHeap) (start read : Nat)
    (bytes : List Byte)
    (houtside : ∀ offset, offset < bytes.length →
      addressMod read ≠ addressMod (start + offset)) :
    (heap.writeBytes start bytes).readByte read = heap.readByte read := by
  induction bytes generalizing heap start with
  | nil => rfl
  | cons byte bytes ih =>
    rw [ByteHeap.writeBytes]
    rw [ih (heap.writeByte start byte) (start + 1) (by
      intro offset hoffset
      have h := houtside (offset + 1) (by
        simp only [List.length_cons]
        omega)
      rw [show start + (offset + 1) = start + 1 + offset from by omega] at h
      exact h)]
    have hfirst : addressMod read ≠ addressMod start := by
      simpa only [Nat.add_zero] using houtside 0 (by simp)
    simp only [nov22ReadByteWriteByte, beq_eq_false_iff_ne.mpr hfirst,
      Bool.false_eq_true, ite_false]

private theorem nov22WriteBytesReadAt (heap : ByteHeap) (start : Nat)
    (bytes : List Byte) (i : Nat) (hlen : bytes.length ≤ 8) (hi : i < bytes.length) :
    (heap.writeBytes start bytes).readByte (start + i) =
      bytes.getD i (JInt.wrap .u8 0) := by
  induction bytes generalizing heap start i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons byte bytes ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero, ByteHeap.writeBytes, List.getD_cons_zero]
      rw [nov22WriteBytesPreserve (heap.writeByte start byte) (start + 1) start bytes (by
        intro offset hoffset
        have h := nov22EightAddressesDistinct start 0 (offset + 1)
          (by decide) (by simp only [List.length_cons] at hlen; omega) (by omega)
        simpa only [Nat.add_zero,
          show start + (offset + 1) = start + 1 + offset from by omega] using h)]
      simp only [nov22ReadByteWriteByte, beq_self_eq_true, ite_true]
    | succ i =>
      have ht : bytes.length ≤ 8 := by simp only [List.length_cons] at hlen; omega
      have hit : i < bytes.length := by simp only [List.length_cons] at hi; omega
      have h := ih (heap.writeByte start byte) (start + 1) i ht hit
      simpa only [ByteHeap.writeBytes, List.getD_cons_succ,
        show start + (i + 1) = start + 1 + i from by omega] using h

/-- The independent weighted observation equals the native eight-byte decoder. -/
private theorem nov22EightByteSum (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    ((List.range 8).map (fun offset =>
      ([b0, b1, b2, b3, b4, b5, b6, b7].getD offset (JInt.wrap .u8 0)).val *
        (256 : Int) ^ offset)).sum =
      (littleEndianU64Decode [b0, b1, b2, b3, b4, b5, b6, b7]).val := by
  have h0 := b0.property
  have h1 := b1.property
  have h2 := b2.property
  have h3 := b3.property
  have h4 := b4.property
  have h5 := b5.property
  have h6 := b6.property
  have h7 := b7.property
  change 0 ≤ b0.val ∧ b0.val ≤ 255 at h0
  change 0 ≤ b1.val ∧ b1.val ≤ 255 at h1
  change 0 ≤ b2.val ∧ b2.val ≤ 255 at h2
  change 0 ≤ b3.val ∧ b3.val ≤ 255 at h3
  change 0 ≤ b4.val ∧ b4.val ≤ 255 at h4
  change 0 ≤ b5.val ∧ b5.val ≤ 255 at h5
  change 0 ≤ b6.val ∧ b6.val ≤ 255 at h6
  change 0 ≤ b7.val ∧ b7.val ≤ 255 at h7
  let total : Int := b0.val + 256 * (b1.val + 256 * (b2.val + 256 *
    (b3.val + 256 * (b4.val + 256 * (b5.val + 256 * (b6.val + 256 * b7.val))))))
  have hlo : 0 ≤ total := by dsimp only [total]; omega
  have hhi : total < 18446744073709551616 := by dsimp only [total]; omega
  symm
  simp only [littleEndianU64Decode, List.foldr_cons, List.foldr_nil,
    Int.mul_zero, Int.add_zero]
  change total % 18446744073709551616 =
    b0.val * 1 + (b1.val * 256 + (b2.val * 65536 +
      (b3.val * 16777216 + (b4.val * 4294967296 +
        (b5.val * 1099511627776 + (b6.val * 281474976710656 +
          (b7.val * 72057594037927936 + 0)))))))
  rw [Int.emod_eq_of_lt hlo hhi]
  dsimp only [total]
  omega

private theorem nov22EncodedWordSum (word : U64) :
    ((List.range 8).map (fun offset =>
      ((littleEndianU64Encode word).getD offset (JInt.wrap .u8 0)).val *
        (256 : Int) ^ offset)).sum = word.val := by
  unfold littleEndianU64Encode
  rw [nov22EightByteSum]
  exact congrArg Subtype.val (littleEndianU64Codec.decode_encode word)

/-- The final UInt64 store is observable as the independent base-256 sum. -/
private theorem nov22StoredWordSum (heap : ByteHeap) (start : Nat) (word : U64) :
    boolCopyWordValue (heap.writeBytes start (littleEndianU64Encode word)) start =
      word.val := by
  have hlen : (littleEndianU64Encode word).length = 8 := rfl
  have hread := nov22WriteBytesReadAt heap start (littleEndianU64Encode word)
  unfold boolCopyWordValue
  have hmap :
      (List.range 8).map (fun offset =>
        ((heap.writeBytes start (littleEndianU64Encode word)).readByte
          (start + offset)).val * (256 : Int) ^ offset) =
      (List.range 8).map (fun offset =>
        ((littleEndianU64Encode word).getD offset (JInt.wrap .u8 0)).val *
          (256 : Int) ^ offset) := by
    apply List.map_congr_left
    intro offset hoffset
    rw [hread offset (by omega) (by rw [hlen]; exact List.mem_range.mp hoffset)]
  rw [hmap]
  exact nov22EncodedWordSum word

private theorem nov22EncodedByteAt (word : U64) (offset : Nat) (ho : offset < 8) :
    (littleEndianU64Encode word).getD offset (JInt.wrap .u8 0) =
      JInt.wrap .u8 (word.val / (256 : Int) ^ offset) := by
  have hc : offset = 0 ∨ offset = 1 ∨ offset = 2 ∨ offset = 3 ∨
      offset = 4 ∨ offset = 5 ∨ offset = 6 ∨ offset = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem nov22ByteBitResidue (value : Int) (bit : Nat) (hb : bit < 8) :
    (value % 256 / (2 : Int) ^ bit) % 2 = (value / (2 : Int) ^ bit) % 2 := by
  have hc : bit = 0 ∨ bit = 1 ∨ bit = 2 ∨ bit = 3 ∨
      bit = 4 ∨ bit = 5 ∨ bit = 6 ∨ bit = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem nov22TwoPowByte (offset : Nat) :
    (2 : Int) ^ (8 * offset) = (256 : Int) ^ offset := by
  induction offset with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Int.pow_add, ih]
    rfl

private theorem nov22EncodedByteBit (word : U64) (offset bit : Nat)
    (ho : offset < 8) (hb : bit < 8) :
    (((littleEndianU64Encode word).getD offset (JInt.wrap .u8 0)).val /
        (2 : Int) ^ bit) % 2 =
      (word.val / (2 : Int) ^ (8 * offset + bit)) % 2 := by
  rw [nov22EncodedByteAt word offset ho]
  change ((word.val / (256 : Int) ^ offset) % 256 / (2 : Int) ^ bit) % 2 = _
  rw [nov22ByteBitResidue _ bit hb, Int.pow_add, nov22TwoPowByte]
  rw [Int.ediv_ediv_of_nonneg (show 0 ≤ (256 : Int) ^ offset from
    Int.pow_nonneg (by decide))]

private theorem nov22StoredChunkBit (heap : ByteHeap) (base chunk : Nat)
    (word : U64) (bit : Nat) (hb : bit < 64) :
    boolCopyPackedBit (heap.writeBytes (base + 8 * chunk) (littleEndianU64Encode word))
      base (64 * chunk + bit) = (word.val / (2 : Int) ^ bit) % 2 := by
  unfold boolCopyPackedBit
  rw [show base + (64 * chunk + bit) / 8 = base + 8 * chunk + bit / 8 by omega,
    show (64 * chunk + bit) % 8 = bit % 8 by omega,
    nov22WriteBytesReadAt heap _ (littleEndianU64Encode word) (bit / 8)
      (by change 8 ≤ 8; omega) (by change bit / 8 < 8; omega),
    nov22EncodedByteBit word (bit / 8) (bit % 8) (by omega) (by omega),
    show 8 * (bit / 8) + bit % 8 = bit by omega]

private theorem nov22WordStoreOutside (heap : ByteHeap) (start address : Nat) (word : U64)
    (hstore : start + 8 ≤ 2 ^ 64) (haddress : address < 2 ^ 64)
    (houtside : ¬ (start ≤ address ∧ address < start + 8)) :
    (heap.writeBytes start (littleEndianU64Encode word)).readByte address =
      heap.readByte address := by
  apply nov22WriteBytesPreserve
  intro offset hoffset
  change offset < 8 at hoffset
  have hs : start + offset < 2 ^ 64 := by omega
  unfold addressMod
  rw [Nat.mod_eq_of_lt haddress, Nat.mod_eq_of_lt hs]
  omega

private theorem nov22StoredChunkObservation (heap : ByteHeap) (base chunk bit : Nat)
    (word : U64) (hstore : base + 8 * chunk + 8 ≤ 2 ^ 64)
    (hread : base + bit / 8 < 2 ^ 64) :
    boolCopyPackedBit
      (heap.writeBytes (base + 8 * chunk) (littleEndianU64Encode word)) base bit =
        if 64 * chunk ≤ bit ∧ bit < 64 * (chunk + 1) then
          (word.val / (2 : Int) ^ (bit - 64 * chunk)) % 2
        else boolCopyPackedBit heap base bit := by
  by_cases hi : 64 * chunk ≤ bit ∧ bit < 64 * (chunk + 1)
  · rw [if_pos hi]
    have hindex : bit = 64 * chunk + (bit - 64 * chunk) := by omega
    exact (congrArg
      (boolCopyPackedBit (heap.writeBytes (base + 8 * chunk) (littleEndianU64Encode word)) base)
      hindex).trans (nov22StoredChunkBit heap base chunk word (bit - 64 * chunk) (by omega))
  · rw [if_neg hi]
    unfold boolCopyPackedBit
    rw [nov22WordStoreOutside heap _ _ word hstore hread (by omega)]

private def nov22DecodeBytes (bytes : List Byte) : Int :=
  bytes.foldr (fun byte total => byte.val + 256 * total) 0

private theorem nov22DecodeBytesRange (bytes : List Byte) :
    0 ≤ nov22DecodeBytes bytes ∧ nov22DecodeBytes bytes < (256 : Int) ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons b bs ih =>
    have hb := b.property
    change 0 ≤ b.val ∧ b.val ≤ 255 at hb
    change 0 ≤ b.val + 256 * nov22DecodeBytes bs ∧
      b.val + 256 * nov22DecodeBytes bs < (256 : Int) ^ (bs.length + 1)
    rw [Int.pow_succ]
    omega

private theorem nov22DecodeBytesAt (bytes : List Byte) (j : Nat) (hj : j < bytes.length) :
    (nov22DecodeBytes bytes / (256 : Int) ^ j) % 256 = bytes[j].val := by
  induction bytes generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    have hb := b.property
    change 0 ≤ b.val ∧ b.val ≤ 255 at hb
    cases j with
    | zero =>
      simp only [Int.pow_zero, Int.ediv_one]
      change (b.val + 256 * nov22DecodeBytes bs) % 256 = b.val
      omega
    | succ j =>
      change (b.val + 256 * nov22DecodeBytes bs) / (256 : Int) ^ (j + 1) % 256 =
        (bs[j]'(by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj)).val
      rw [Int.pow_succ, Int.mul_comm ((256 : Int) ^ j) 256,
        ← Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 256),
        show (b.val + 256 * nov22DecodeBytes bs) / 256 = nov22DecodeBytes bs by omega]
      exact ih j (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj)

private theorem nov22DecodedByte (bytes : List Byte) (hn : bytes.length = 8)
    (j : Nat) (hj : j < bytes.length) :
    ((littleEndianU64Decode bytes).val / (256 : Int) ^ j) % 256 = bytes[j].val := by
  have h := nov22DecodeBytesRange bytes
  rw [hn] at h
  change 0 ≤ nov22DecodeBytes bytes ∧ nov22DecodeBytes bytes < 18446744073709551616 at h
  change wrapInt .u64 (nov22DecodeBytes bytes) / (256 : Int) ^ j % 256 = bytes[j].val
  rw [wrapInt_of_inRange .u64 (nov22DecodeBytes bytes) (by
    change 0 ≤ nov22DecodeBytes bytes ∧ nov22DecodeBytes bytes ≤ 18446744073709551615
    omega)]
  exact nov22DecodeBytesAt bytes j hj

open JuliaLean.Proofs.base.int _root_.JuliaLean.Derived.Topic9.Group5 in
private theorem nov22PackDecodedBit (bytes : List Byte) (hn : bytes.length = 8)
    (hcanonical : ∀ j (hj : j < bytes.length), bytes[j].val = 0 ∨ bytes[j].val = 1)
    (bit : Nat) (hb : bit < bytes.length) :
    (pattern (JuliaLean.base.bitarray.Models1Group15.pack8bools
      (littleEndianU64Decode bytes))).testBit bit = (bytes[bit].val == 1) := by
  let word := littleEndianU64Decode bytes
  have h8 : bit < 8 := hn ▸ hb
  have hd (j : Nat) (hj : j < bytes.length) :
      byteOf (pattern word) j = bytes[j].val.toNat := by
    have hval := Int.toNat_of_nonneg word.property.1
    have hbyte := Int.toNat_of_nonneg bytes[j].property.1
    apply Int.ofNat_inj.mp
    unfold byteOf
    rw [pattern_of_nonneg word word.property.1, Int.natCast_emod, Int.natCast_ediv,
      Int.natCast_pow, hval, hbyte]
    exact nov22DecodedByte bytes hn j hj
  have hbit (k : Nat) (hk : k < 8) :
      (pattern word).testBit (bit + 7 * k) = (decide (bit = k) && (bytes[bit].val == 1)) := by
    by_cases he : bit = k
    · subst k
      rw [show bit + 7 * bit = 0 + 8 * bit by omega, ← testBit_byteOf _ 0 bit (by decide),
        hd bit hb]
      rcases hcanonical bit hb with hz | h1
      · simp [hz]
      · simp [h1]
    · let pos := bit + 7 * k
      let offset := pos % 8
      let j := pos / 8
      have hj : j < bytes.length := by dsimp only [j, pos]; omega
      have hoff : offset < 8 := Nat.mod_lt _ (by decide)
      have hpos : offset + 8 * j = bit + 7 * k := by dsimp only [offset, j, pos]; omega
      have hnonzero : offset ≠ 0 := by dsimp only [offset, pos]; omega
      have hpow : 1 < 2 ^ offset := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnonzero
        rw [hm, Nat.pow_succ]
        have h : 0 < (2 : Nat) ^ m := Nat.pow_pos (by decide)
        omega
      rw [← hpos, ← testBit_byteOf _ offset j hoff, hd j hj]
      have hv : bytes[j].val.toNat < 2 ^ offset := by
        rcases hcanonical j hj with hz | h1 <;> omega
      rw [Nat.testBit_lt_two_pow hv]
      simp only [he, decide_false, Bool.false_and]
  change (pattern (JuliaLean.base.bitarray.Models1Group15.pack8bools word)).testBit bit = _
  rw [bh_pack_pattern, bh_pack_nat_bit _ _ h8]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hk, ht⟩
    rw [hbit k (List.mem_range.mp hk), Bool.and_eq_true] at ht
    exact ht.2
  · intro hv
    exact ⟨bit, List.mem_range.mpr h8, by rw [hbit bit h8]; simp [hv]⟩

open JuliaLean.Proofs.base.int _root_.JuliaLean.Derived.Topic9.Group5 in
open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22DecodedGroupBits (bytes : List Byte) (hn : bytes.length = 8)
    (hcanonical : ∀ j (hj : j < bytes.length), bytes[j].val = 0 ∨ bytes[j].val = 1)
    (bit : Nat) :
    packedBit (JuliaLean.base.bitarray.Models1Group15.pack8bools (littleEndianU64Decode bytes)) bit =
      (decide (bit < 8) && ((bytes[bit]?.getD (JInt.wrap .u8 0)).val == 1)) := by
  let word := JuliaLean.base.bitarray.Models1Group15.pack8bools (littleEndianU64Decode bytes)
  change word.val.toNat.testBit bit = _
  rw [← pattern_of_nonneg word word.property.1]
  by_cases h : bit < 8
  · have hb : bit < bytes.length := by omega
    rw [nov22PackDecodedBit bytes hn hcanonical bit hb]
    simp only [h, decide_true, Bool.true_and, List.getElem?_eq_getElem hb, Option.getD_some]
  · have hw : pattern word < 2 ^ 8 := by
      change pattern (JuliaLean.base.bitarray.Models1Group15.pack8bools (littleEndianU64Decode bytes)) < _
      rw [bh_pack_pattern]
      exact Nat.mod_lt _ (by decide)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp only [h, decide_false, Bool.false_and]

private theorem nov22FrameRunBind {A B : Type} (action : BoolCopyM A)
    (next : A → BoolCopyM B) (before : BoolCopyState) :
    (action >>= next).run before =
      match action.run before with
      | (.ok value, middle) => (next value).run middle
      | (.error error, middle) => (.error error, middle) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases action before with
  | mk result middle => cases result <;> rfl

private theorem nov22FrameRunBindOk {A B : Type} (action : BoolCopyM A)
    (next : A → BoolCopyM B) (before middle : BoolCopyState) (value : A)
    (h : action.run before = (.ok value, middle)) :
    (action >>= next).run before = (next value).run middle := by
  rw [nov22FrameRunBind, h]

private theorem nov22WrittenAppend (left right : List BoolCopyAccess) (address : Nat) :
    BoolCopyWrittenAddress (left ++ right) address ↔
      BoolCopyWrittenAddress left address ∨ BoolCopyWrittenAddress right address := by
  constructor
  · rintro ⟨event, hmem, hkind, offset, hwidth, haddress⟩
    rcases List.mem_append.mp hmem with hleft | hright
    · exact Or.inl ⟨event, hleft, hkind, offset, hwidth, haddress⟩
    · exact Or.inr ⟨event, hright, hkind, offset, hwidth, haddress⟩
  · intro h
    rcases h with hleft | hright
    · rcases hleft with ⟨event, hmem, hkind, offset, hwidth, haddress⟩
      exact ⟨event, List.mem_append.mpr (Or.inl hmem), hkind, offset, hwidth, haddress⟩
    · rcases hright with ⟨event, hmem, hkind, offset, hwidth, haddress⟩
      exact ⟨event, List.mem_append.mpr (Or.inr hmem), hkind, offset, hwidth, haddress⟩

private def nov22ByteFrame (before after : BoolCopyState) : Prop :=
  after.heap.validByte = before.heap.validByte ∧
  ∃ events : List BoolCopyAccess,
    after.accesses = before.accesses ++ events ∧
    ∀ address : Nat, ¬ BoolCopyWrittenAddress events address →
      after.heap.readByte address = before.heap.readByte address

private theorem nov22ByteFrameRefl (state : BoolCopyState) :
    nov22ByteFrame state state := by
  refine ⟨rfl, [], ?_, ?_⟩
  · exact (List.append_nil _).symm
  · intro address houtside
    rfl

private theorem nov22ByteFrameTrans {before middle after : BoolCopyState}
    (hfirst : nov22ByteFrame before middle) (hnext : nov22ByteFrame middle after) :
    nov22ByteFrame before after := by
  rcases hfirst with ⟨hv1, events1, he1, hb1⟩
  rcases hnext with ⟨hv2, events2, he2, hb2⟩
  refine ⟨hv2.trans hv1, events1 ++ events2, ?_, ?_⟩
  · rw [he2, he1, List.append_assoc]
  · intro address houtside
    have hout1 : ¬ BoolCopyWrittenAddress events1 address := by
      intro h
      exact houtside ((nov22WrittenAppend events1 events2 address).mpr (Or.inl h))
    have hout2 : ¬ BoolCopyWrittenAddress events2 address := by
      intro h
      exact houtside ((nov22WrittenAppend events1 events2 address).mpr (Or.inr h))
    exact (hb2 address hout2).trans (hb1 address hout1)

private def nov22AssertionResult {A : Type} (result : Except Error A) : Prop :=
  match result with
  | .ok _ => True
  | .error error => ∃ message : String, error = .assertion message

private def nov22FrameAction {A : Type} (action : BoolCopyM A) : Prop :=
  ∀ before, nov22ByteFrame before (action.run before).2 ∧
    nov22AssertionResult (action.run before).1

private theorem nov22FramePure {A : Type} (value : A) :
    nov22FrameAction (pure value : BoolCopyM A) := by
  intro before
  exact ⟨nov22ByteFrameRefl before, True.intro⟩

private theorem nov22FrameGet : nov22FrameAction (get : BoolCopyM BoolCopyState) := by
  intro before
  exact ⟨nov22ByteFrameRefl before, True.intro⟩

private theorem nov22FrameAssertion {A : Type} (message : String) :
    nov22FrameAction (throw (.assertion message) : BoolCopyM A) := by
  intro before
  exact ⟨nov22ByteFrameRefl before, message, rfl⟩

private theorem nov22FrameBind {A B : Type} (action : BoolCopyM A)
    (next : A → BoolCopyM B) (ha : nov22FrameAction action)
    (hn : ∀ value, nov22FrameAction (next value)) :
    nov22FrameAction (action >>= next) := by
  intro before
  have hfirst := ha before
  simp only [nov22FrameRunBind]
  cases hrun : action.run before with
  | mk result middle =>
    rw [hrun] at hfirst
    cases result with
    | error error => exact hfirst
    | ok value =>
      have hnext := hn value middle
      exact ⟨nov22ByteFrameTrans hfirst.1 hnext.1, hnext.2⟩

private theorem nov22FrameIf {A : Type} (condition : Prop) [Decidable condition]
    (yes no : BoolCopyM A) (hy : nov22FrameAction yes) (hn : nov22FrameAction no) :
    nov22FrameAction (if condition then yes else no) := by
  by_cases h : condition
  · simpa only [if_pos h] using hy
  · simpa only [if_neg h] using hn

private theorem nov22FrameForIn {A B : Type} (indices : List A) (initial : B)
    (step : A → B → BoolCopyM (ForInStep B))
    (hstep : ∀ index previous, nov22FrameAction (step index previous)) :
    nov22FrameAction (forIn indices initial step) := by
  induction indices generalizing initial with
  | nil => exact nov22FramePure initial
  | cons index indices ih =>
    rw [List.forIn_cons]
    apply nov22FrameBind _ _ (hstep index initial)
    intro result
    cases result with
    | done final => exact nov22FramePure final
    | yield next => exact ih next

private theorem nov22FrameRecord (kind : BoolCopyAccessKind) (address : U64) (width : Nat)
    (index : I64) (length : Option I64) (canonical : Bool) :
    nov22FrameAction (boolCopyRecord kind address width index length canonical) := by
  intro before
  let event : BoolCopyAccess :=
    { kind, address, width, index, arrayLength := length
      withinArray := match length with
        | none => true
        | some n => decide (1 ≤ index.val ∧ index.val ≤ n.val)
      validBytes := boolCopyByteRangeValid before.heap address width
      canonicalBool := canonical }
  change nov22ByteFrame before { before with accesses := before.accesses ++ [event] } ∧ True
  refine ⟨⟨rfl, [event], rfl, ?_⟩, True.intro⟩
  intro read houtside
  rfl

private theorem nov22WriteBytesValid (heap : ByteHeap) (start : Nat) (bytes : List Byte) :
    (heap.writeBytes start bytes).validByte = heap.validByte := by
  induction bytes generalizing heap start with
  | nil => rfl
  | cons byte bytes ih =>
    rw [ByteHeap.writeBytes, ih]
    rfl

private def nov22GoodAccess (event : BoolCopyAccess) : Prop :=
  event.withinArray = true ∧ event.validBytes = true ∧ event.canonicalBool = true

private def nov22TransferState (before : BoolCopyState)
    (dstBase dstWords firstWord srcStart words copied : Nat) (state : BoolCopyState) : Prop :=
  state.heap.validByte = before.heap.validByte ∧
  (∃ events : List BoolCopyAccess,
    state.accesses = before.accesses ++ events ∧ ∀ event ∈ events, nov22GoodAccess event) ∧
  (∀ bit, bit < 64 * dstWords →
    boolCopyPackedBit state.heap dstBase bit =
      if 64 * firstWord ≤ bit ∧ bit < 64 * (firstWord + copied) then
        (before.heap.readByte (srcStart + (bit - 64 * firstWord))).val
      else boolCopyPackedBit before.heap dstBase bit) ∧
  (∀ offset, offset < 64 * words →
    state.heap.readByte (srcStart + offset) = before.heap.readByte (srcStart + offset)) ∧
  (∀ address, address < 2 ^ 64 →
    ¬ (dstBase + 8 * firstWord ≤ address ∧ address < dstBase + 8 * (firstWord + words)) →
      state.heap.readByte address = before.heap.readByte address)

private theorem nov22TransferStateRefl (before : BoolCopyState)
    (dstBase dstWords firstWord srcStart words : Nat) :
    nov22TransferState before dstBase dstWords firstWord srcStart words 0 before := by
  refine ⟨rfl, ⟨[], (List.append_nil _).symm, by simp⟩, ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
  intro bit _
  rw [if_neg (by omega)]

private theorem nov22TransferStateRead {before state after : BoolCopyState}
    {dstBase dstWords firstWord srcStart words copied : Nat}
    (hstate : nov22TransferState before dstBase dstWords firstWord srcStart words copied state)
    (hheap : after.heap = state.heap) (events : List BoolCopyAccess)
    (hlog : after.accesses = state.accesses ++ events)
    (hgood : ∀ event ∈ events, nov22GoodAccess event) :
    nov22TransferState before dstBase dstWords firstWord srcStart words copied after := by
  obtain ⟨hvalid, ⟨old, hold, hgoodOld⟩, hbits, hsource, hframe⟩ := hstate
  refine ⟨by rw [hheap]; exact hvalid, ⟨old ++ events, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hlog, hold, List.append_assoc]
  · intro event hm
    rcases List.mem_append.mp hm with h | h
    · exact hgoodOld event h
    · exact hgood event h
  · rw [hheap]
    exact hbits
  · rw [hheap]
    exact hsource
  · rw [hheap]
    exact hframe

private theorem nov22TransferStateStore {before state : BoolCopyState}
    {dstBase dstWords firstWord srcStart words copied : Nat} (word : U64) (event : BoolCopyAccess)
    (hstate : nov22TransferState before dstBase dstWords firstWord srcStart words copied state)
    (hgood : nov22GoodAccess event)
    (hcount : copied < words) (hfit : firstWord + words ≤ dstWords)
    (hdst : dstBase + 8 * dstWords ≤ 2 ^ 64)
    (hsrc : srcStart + 64 * words ≤ 2 ^ 64)
    (hdisjoint : dstBase + 8 * (firstWord + words) ≤ srcStart ∨
      srcStart + 64 * words ≤ dstBase + 8 * firstWord)
    (hword : ∀ bit, bit < 64 → (word.val / (2 : Int) ^ bit) % 2 =
      (before.heap.readByte (srcStart + 64 * copied + bit)).val) :
    nov22TransferState before dstBase dstWords firstWord srcStart words (copied + 1)
      ⟨state.heap.writeBytes (dstBase + 8 * (firstWord + copied)) (littleEndianU64Encode word),
        state.accesses ++ [event]⟩ := by
  obtain ⟨hvalid, ⟨events, hlog, hgoodOld⟩, hbits, hsource, hframe⟩ := hstate
  have hstore : dstBase + 8 * (firstWord + copied) + 8 ≤ 2 ^ 64 := by omega
  refine ⟨(nov22WriteBytesValid _ _ _).trans hvalid, ⟨events ++ [event], ?_, ?_⟩, ?_, ?_, ?_⟩
  · change state.accesses ++ [event] = before.accesses ++ (events ++ [event])
    rw [hlog, List.append_assoc]
  · intro observed hm
    rcases List.mem_append.mp hm with h | h
    · exact hgoodOld observed h
    · rw [List.mem_singleton.mp h]
      exact hgood
  · intro bit hbit
    change boolCopyPackedBit (state.heap.writeBytes _ _) dstBase bit = _
    rw [nov22StoredChunkObservation state.heap dstBase (firstWord + copied) bit word
      hstore (by omega)]
    by_cases hnew : 64 * (firstWord + copied) ≤ bit ∧ bit < 64 * (firstWord + copied + 1)
    · rw [if_pos hnew, hword (bit - 64 * (firstWord + copied)) (by omega),
        if_pos (show 64 * firstWord ≤ bit ∧ bit < 64 * (firstWord + (copied + 1)) by omega)]
      rw [show srcStart + 64 * copied + (bit - 64 * (firstWord + copied)) =
        srcStart + (bit - 64 * firstWord) by omega]
    · rw [if_neg hnew, hbits bit hbit]
      have he : (64 * firstWord ≤ bit ∧ bit < 64 * (firstWord + copied)) ↔
          (64 * firstWord ≤ bit ∧ bit < 64 * (firstWord + (copied + 1))) := by omega
      by_cases hp : 64 * firstWord ≤ bit ∧ bit < 64 * (firstWord + copied)
      · rw [if_pos hp, if_pos (he.mp hp)]
      · rw [if_neg hp, if_neg (fun h => hp (he.mpr h))]
  · intro offset hoffset
    change (state.heap.writeBytes _ _).readByte _ = _
    rw [nov22WordStoreOutside state.heap _ _ word hstore (by omega) (by omega)]
    exact hsource offset hoffset
  · intro address haddress houtside
    change (state.heap.writeBytes _ _).readByte _ = _
    rw [nov22WordStoreOutside state.heap _ _ word hstore haddress (by omega)]
    exact hframe address haddress houtside

private theorem nov22FrameStore (array : BoolCopyArray U64 1) (index : I64) (word : U64) :
    nov22FrameAction (boolCopyStoreChunkBytes array index word) := by
  intro before
  let p := boolCopyDataPointer array
  let address := (indexedPointer littleEndianU64Codec p index).address
  let event : BoolCopyAccess :=
    { kind := .chunkWrite, address, width := 8, index
      arrayLength := some (boolCopyArrayLength array)
      withinArray := decide (1 ≤ index.val ∧ index.val ≤ (boolCopyArrayLength array).val)
      validBytes := boolCopyByteRangeValid before.heap address 8
      canonicalBool := true }
  let after : BoolCopyState :=
    { heap := before.heap.writeBytes address.val.toNat (littleEndianU64Encode word)
      accesses := before.accesses ++ [event] }
  change nov22ByteFrame before after ∧ True
  refine ⟨⟨nov22WriteBytesValid before.heap address.val.toNat _, [event], rfl, ?_⟩,
    True.intro⟩
  intro read houtside
  apply nov22WriteBytesPreserve before.heap address.val.toNat read (littleEndianU64Encode word)
  intro offset hoffset haddress
  apply houtside
  refine ⟨event, List.mem_cons_self, rfl, offset, ?_, haddress⟩
  change offset < 8
  have hlen : (littleEndianU64Encode word).length = 8 := rfl
  exact hlen ▸ hoffset

private theorem nov22FrameWrite (array : BoolCopyArray U64 1) (index : I64) (word : U64) :
    nov22FrameAction (boolCopyWriteChunk array index word) := by
  have he : boolCopyWriteChunk array index word = boolCopyStoreChunkBytes array index word := by
    simp [boolCopyWriteChunk, setindexScalar, setindexTyped,
      bind_assoc, pure_bind, bind_pure]
  rw [he]
  exact nov22FrameStore array index word

private theorem nov22FrameReadBool {N : Nat} (array : BoolCopyArray Bool N) (index : I64) :
    nov22FrameAction (boolCopyReadBoolWord array index) := by
  unfold boolCopyReadBoolWord
  apply nov22FrameBind _ _ nov22FrameGet
  intro state
  apply nov22FrameBind _ _ (nov22FrameRecord _ _ _ _ _ _)
  intro unit
  exact nov22FramePure _

private theorem nov22FrameReadChunk (array : BoolCopyArray U64 1) (index : I64) :
    nov22FrameAction (boolCopyReadChunk array index) := by
  unfold boolCopyReadChunk
  apply nov22FrameBind _ _ (nov22FrameRecord _ _ _ _ _ _)
  intro unit
  apply nov22FrameBind _ _ nov22FrameGet
  intro state
  exact nov22FramePure _

private theorem nov22FrameLoadWord (pointer : Ptr U64) (index : I64) :
    nov22FrameAction (boolCopyLoadWord pointer index) := by
  unfold boolCopyLoadWord
  apply nov22FrameBind _ _ (nov22FrameRecord _ _ _ _ _ _)
  intro unit
  apply nov22FrameBind _ _ nov22FrameGet
  intro state
  exact nov22FramePure _

private theorem nov22RangeValid (heap : ByteHeap) (address : U64) (width : Nat) :
    boolCopyByteRangeValid heap address width = true ↔ heap.validRange address.val.toNat width := by
  unfold boolCopyByteRangeValid ByteHeap.validRange
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨fun ⟨hs, hb⟩ => ⟨hs, fun offset h => hb offset (List.mem_range.mpr h)⟩,
    fun ⟨hs, hb⟩ => ⟨hs, fun offset h => hb offset (List.mem_range.mp h)⟩⟩

private def nov22ReadEffects (before after : BoolCopyState) : Prop :=
  after.heap = before.heap ∧ ∃ events : List BoolCopyAccess,
    after.accesses = before.accesses ++ events ∧ ∀ event ∈ events, nov22GoodAccess event

private theorem nov22SafeBoolRead {N : Nat} (array : BoolCopyArray Bool N)
    (index : I64) (before : BoolCopyState)
    (hindex : 1 ≤ index.val ∧ index.val ≤ (boolCopyArrayLength array).val) :
    let address := (ptrAddI64 (boolCopyDataPointer array) (index - int 1)).address
    let byte := before.heap.readByte address.val.toNat
    before.heap.validRange address.val.toNat 1 → (byte.val = 0 ∨ byte.val = 1) →
    ∃ after, (boolCopyReadBoolWord array index).run before = (.ok (widenTo .u64 byte), after) ∧
      nov22ReadEffects before after := by
  let address := (ptrAddI64 (boolCopyDataPointer array) (index - int 1)).address
  let byte := before.heap.readByte address.val.toNat
  dsimp only
  intro hvalid hcanonical
  let event : BoolCopyAccess :=
    { kind := .boolRead, address, width := 1, index
      arrayLength := some (boolCopyArrayLength array)
      withinArray := decide (1 ≤ index.val ∧ index.val ≤ (boolCopyArrayLength array).val)
      validBytes := boolCopyByteRangeValid before.heap address 1
      canonicalBool := byte.val == 0 || byte.val == 1 }
  let after : BoolCopyState := { before with accesses := before.accesses ++ [event] }
  refine ⟨after, rfl, rfl, [event], rfl, ?_⟩
  intro observed hm
  rw [List.mem_singleton.mp hm]
  refine ⟨decide_eq_true hindex, (nov22RangeValid before.heap address 1).mpr hvalid, ?_⟩
  change (byte.val == 0 || byte.val == 1) = true
  rcases hcanonical with hzero | hone
  · have hz : byte.val = 0 := hzero
    simp only [hz, beq_self_eq_true, Bool.true_or]
  · have ho : byte.val = 1 := hone
    simp only [ho, beq_self_eq_true, Bool.or_true]

private theorem nov22SafeChunkRead (array : BoolCopyArray U64 1) (index : I64)
    (before : BoolCopyState)
    (hindex : 1 ≤ index.val ∧ index.val ≤ (boolCopyArrayLength array).val)
    (hvalid : before.heap.validRange
      (indexedPointer littleEndianU64Codec (boolCopyDataPointer array) index).address.val.toNat 8) :
    ∃ after,
      (boolCopyReadChunk array index).run before =
        (.ok (boolCopyNativeWord before.heap (boolCopyDataPointer array) index), after) ∧
      nov22ReadEffects before after := by
  let address := (indexedPointer littleEndianU64Codec (boolCopyDataPointer array) index).address
  let event : BoolCopyAccess :=
    { kind := .chunkRead, address, width := 8, index
      arrayLength := some (boolCopyArrayLength array)
      withinArray := decide (1 ≤ index.val ∧ index.val ≤ (boolCopyArrayLength array).val)
      validBytes := boolCopyByteRangeValid before.heap address 8, canonicalBool := true }
  refine ⟨{before with accesses := before.accesses ++ [event]}, rfl, rfl, [event], rfl, ?_⟩
  intro observed hm
  rw [List.mem_singleton.mp hm]
  exact ⟨decide_eq_true hindex, (nov22RangeValid before.heap address 8).mpr hvalid, rfl⟩

private theorem nov22SafeWordLoad (pointer : Ptr U64) (index : I64)
    (before : BoolCopyState)
    (hvalid : before.heap.validRange
      (indexedPointer littleEndianU64Codec pointer index).address.val.toNat 8) :
    ∃ after, (boolCopyLoadWord pointer index).run before =
      (.ok (boolCopyNativeWord before.heap pointer index), after) ∧ nov22ReadEffects before after := by
  let address := (indexedPointer littleEndianU64Codec pointer index).address
  let event : BoolCopyAccess :=
    { kind := .wordLoad, address, width := 8, index, arrayLength := none
      withinArray := true, validBytes := boolCopyByteRangeValid before.heap address 8
      canonicalBool := true }
  refine ⟨{ before with accesses := before.accesses ++ [event] }, rfl, rfl, [event], rfl, ?_⟩
  intro observed hm
  rw [List.mem_singleton.mp hm]
  exact ⟨rfl, (nov22RangeValid before.heap address 8).mpr hvalid, rfl⟩

private theorem nov22SafeChunkStore (array : BoolCopyArray U64 1) (index : I64)
    (word : U64) (before : BoolCopyState)
    (hindex : 1 ≤ index.val ∧ index.val ≤ (boolCopyArrayLength array).val) :
    let address := (indexedPointer littleEndianU64Codec (boolCopyDataPointer array) index).address
    before.heap.validRange address.val.toNat 8 →
      ∃ event, nov22GoodAccess event ∧ (boolCopyWriteChunk array index word).run before =
        (.ok (), ⟨before.heap.writeBytes address.val.toNat (littleEndianU64Encode word),
          before.accesses ++ [event]⟩) := by
  let address := (indexedPointer littleEndianU64Codec (boolCopyDataPointer array) index).address
  dsimp only
  intro hvalid
  let event : BoolCopyAccess :=
    { kind := .chunkWrite, address, width := 8, index
      arrayLength := some (boolCopyArrayLength array)
      withinArray := decide (1 ≤ index.val ∧ index.val ≤ (boolCopyArrayLength array).val)
      validBytes := boolCopyByteRangeValid before.heap address 8, canonicalBool := true }
  exact ⟨event, ⟨decide_eq_true hindex, (nov22RangeValid before.heap address 8).mpr hvalid, rfl⟩, rfl⟩

private theorem nov22NativeDataPointer {T : Type} {N : Nat} (bytes : Int)
    (array : BoolCopyArray T N) (h : BoolCopyNativeHeader bytes array) (hb : bytes ≠ 0) :
    (boolCopyDataPointer array).address = array.reference.ptr_or_offset := by
  have hnonunion := beq_eq_false_iff_ne.mpr h.1
  have hsize : (array.reference.mem.layoutBytes.val == 0) = false := by
    rw [h.2.1]
    exact beq_eq_false_iff_ne.mpr hb
  simp [boolCopyDataPointer, JuliaLean.base.abstractarray.pointerArray, cconvertArray,
    unsafeConvertMemoryRef, unsafeConvertMemoryRefCvoid, convertPtrType, hnonunion, hsize]

private theorem nov22BoolOffsetVal (index : I64) (hi : 1 ≤ index.val) :
    (index - int 1).val = index.val - 1 := by
  have hmax := index.property.2
  change index.val ≤ 9223372036854775807 at hmax
  change wrapInt .i64 (index.val - 1) = _
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ index.val - 1 ∧ index.val - 1 ≤ 9223372036854775807
  omega

private theorem nov22PointerAddAddress {T : Type} (pointer : Ptr T) (offset : I64)
    (hzero : 0 ≤ offset.val) (hfit : pointer.address.val + offset.val < 18446744073709551616) :
    (ptrAddI64 pointer offset).address.val = pointer.address.val + offset.val := by
  have hp : 0 ≤ pointer.address.val := pointer.address.property.1
  have ho : offset.val ≤ 9223372036854775807 := offset.property.2
  change (pointer.address.val + offset.val % 18446744073709551616) % 18446744073709551616 = _
  omega

private theorem nov22IndexedEightAddressNat {T : Type} (pointer : Ptr T) (index : I64)
    (hindex : 1 ≤ index.val)
    (hfit : pointer.address.val + 8 * (index.val - 1) < 18446744073709551616) :
    (indexedPointer littleEndianU64Codec (convertPtrType (S := U64) pointer) index).address.val.toNat =
      pointer.address.val.toNat + 8 * (index.val - 1).toNat := by
  have hp : 0 ≤ pointer.address.val := pointer.address.property.1
  change (wrapInt .u64
    (pointer.address.val + wrapInt .u64 (wrapInt .i64 (8 * (index - int 1).val)))).toNat = _
  rw [nov22BoolOffsetVal index hindex]
  change ((pointer.address.val + (((8 * (index.val - 1) + 9223372036854775808) %
    18446744073709551616 - 9223372036854775808) % 18446744073709551616)) %
      18446744073709551616).toNat = _
  omega

private theorem nov22NativeScalarAddress {N : Nat} (array : BoolCopyArray Bool N)
    (hheader : BoolCopyNativeHeader 1 array) (index : I64)
    (hindex : 1 ≤ index.val ∧ index.val ≤ boolCopyDimensionProduct array) :
    (ptrAddI64 (boolCopyDataPointer array) (index - int 1)).address.val.toNat =
      boolCopyStoredBase array + (index.val - 1).toNat := by
  have hd := nov22NativeDataPointer 1 array hheader (by decide)
  have hbound : array.reference.ptr_or_offset.val + boolCopyDimensionProduct array ≤
      (2 : Int) ^ 64 := by simpa only [Int.one_mul] using hheader.2.2.2.2.2
  change array.reference.ptr_or_offset.val + boolCopyDimensionProduct array ≤
    18446744073709551616 at hbound
  have hoff := nov22BoolOffsetVal index hindex.1
  have hp : 0 ≤ array.reference.ptr_or_offset.val := array.reference.ptr_or_offset.property.1
  rw [nov22PointerAddAddress _ _ (by rw [hoff]; omega) (by rw [hoff, hd]; omega), hoff, hd]
  unfold boolCopyStoredBase
  omega

private theorem nov22NativeCachedPointer {N : Nat} (src : BoolCopyArray Bool N)
    (header : BoolCopyNativeHeader 1 src) (i : I64)
    (hi : 1 ≤ i.val ∧ i.val ≤ boolCopyDimensionProduct src) :
    (convertPtrType (S := U64) (boolCopyPointer src i)).address.val.toNat =
      boolCopyStoredBase src + (i.val - 1).toNat := by
  have origin : boolCopyLinearFirst src = int 1 := by
    unfold boolCopyLinearFirst
    cases src.dimensions.values with
    | nil => rfl
    | cons x rest => cases rest <;> rfl
  have mulOne (x : I64) : x * int 1 = x := by
    apply Subtype.ext
    change wrapInt .i64 (x.val * 1) = x.val
    rw [Int.mul_one, JuliaLean.Proofs.base.int.wrapInt_val]
  have pointer : boolCopyPointer src i = ptrAddI64 (boolCopyDataPointer src) (i - int 1) := by
    simp [boolCopyPointer, JuliaLean.base.abstractarray.pointerIndex,
      JuliaLean.base.abstractarray.memoryOffsetDense, JuliaLean.base.abstractarray.toLinearScalar,
      JuliaLean.base.number.convertSame, origin, mulOne]
  rw [pointer]
  exact nov22NativeScalarAddress src header i hi

private theorem nov22NativeChunkAddress (array : BoolCopyArray U64 1)
    (hheader : BoolCopyNativeHeader 8 array) (index : I64)
    (hindex : 1 ≤ index.val ∧ index.val ≤ boolCopyDimensionProduct array) :
    (indexedPointer littleEndianU64Codec (boolCopyDataPointer array) index).address.val.toNat =
      boolCopyStoredBase array + 8 * (index.val - 1).toNat := by
  have hd := nov22NativeDataPointer 8 array hheader (by decide)
  have hbound : array.reference.ptr_or_offset.val + 8 * boolCopyDimensionProduct array ≤
    18446744073709551616 := hheader.2.2.2.2.2
  have h := nov22IndexedEightAddressNat (boolCopyDataPointer array) index hindex.1 (by rw [hd]; omega)
  change (indexedPointer littleEndianU64Codec (boolCopyDataPointer array) index).address.val.toNat = _ at h
  simpa only [hd, boolCopyStoredBase] using h

private theorem nov22FrameComplete {N : Nat} (dst : BoolCopyArray U64 1) (posD : I64)
    (src : BoolCopyArray Bool N) (posS count : I64) :
    nov22FrameAction (copyBoolChunks dst posD src posS count) := by
  unfold copyBoolChunks
  repeat' first
    | with_reducible apply nov22FrameIf
    | with_reducible apply nov22FrameBind
    | with_reducible apply nov22FrameForIn
    | with_reducible apply nov22FramePure
    | with_reducible apply nov22FrameGet
    | with_reducible apply nov22FrameAssertion
    | with_reducible apply nov22FrameReadBool
    | with_reducible apply nov22FrameReadChunk
    | with_reducible apply nov22FrameLoadWord
    | with_reducible apply nov22FrameWrite
    | split
    | intro

private theorem nov22FrameContract (N : Nat) (dst : BoolCopyArray U64 1) (posD : I64)
    (src : BoolCopyArray Bool N) (posS count : I64) (before : BoolCopyState) :
    let result := (copyBoolChunks dst posD src posS count).run before
    let after := result.2
    let newEvents := after.accesses.drop before.accesses.length
    after.heap.validByte = before.heap.validByte ∧
    after.accesses.take before.accesses.length = before.accesses ∧
    (∀ address : U64, ¬ BoolCopyWrittenAddress newEvents address.val.toNat →
      after.heap.readByte address.val.toNat = before.heap.readByte address.val.toNat) ∧
    match result.1 with
    | .ok _ => True
    | .error error => ∃ message : String, error = .assertion message := by
  have h := nov22FrameComplete dst posD src posS count before
  rcases h.1 with ⟨hvalid, events, hlog, hbytes⟩
  refine ⟨hvalid, ?_, ?_, ?_⟩
  · rw [hlog, List.take_append_length]
  · intro address houtside
    have hevents : ((copyBoolChunks dst posD src posS count).run before).2.accesses.drop
        before.accesses.length = events := by
      rw [hlog, List.drop_append_length]
    rw [hevents] at houtside
    exact hbytes address.val.toNat houtside
  · cases hr : ((copyBoolChunks dst posD src posS count).run before).1 with
    | error error =>
      have ha := h.2
      rw [hr] at ha
      exact ha
    | ok _ => exact True.intro


theorem BoolCopyAllInputsFrame_proven : BoolCopyAllInputsFrame := nov22FrameContract

theorem BoolCopyAllInputsFrameReasonable_proven : BoolCopyAllInputsFrameReasonable :=
  BoolCopyAllInputsFrameReasonable_weaken BoolCopyAllInputsFrame_proven

theorem DumpBoolCacheAllInputsFrame_proven : DumpBoolCacheAllInputsFrame := by
  intro dst bind src before
  exact nov22FrameContract 1 dst (shl_Int (bind - int 1) (int 6) + int 1) src (int 1)
    (boolCopyNativeMin bitCacheSize
      (shl_Int (boolCopyVectorLength dst - bind + int 1) (int 6))) before

theorem DumpBoolCacheAllInputsFrameReasonable_proven : DumpBoolCacheAllInputsFrameReasonable :=
  DumpBoolCacheAllInputsFrameReasonable_weaken DumpBoolCacheAllInputsFrame_proven

end Models2Group11


namespace Models2Group11

open JuliaLean JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models2Group11 JuliaLean.Proofs.base.int
open JuliaLean.base.pointer hiding U64 I64 u64
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2

private theorem nov22WrapMod8 (x : Int) : wrapInt .i64 x % 8 = x % 8 := by
  change ((x + 9223372036854775808) % 18446744073709551616 -
    9223372036854775808) % 8 = x % 8
  omega

private theorem nov22WrapMod64 (x : Int) : wrapInt .i64 x % 64 = x % 64 := by
  change ((x + 9223372036854775808) % 18446744073709551616 -
    9223372036854775808) % 64 = x % 64
  omega

private theorem nov22WrapDiv64Mod8 (x : Int) :
    (wrapInt .i64 x / 64) % 8 = (x / 64) % 8 := by
  change (((x + 9223372036854775808) % 18446744073709551616 -
    9223372036854775808) / 64) % 8 = (x / 64) % 8
  omega

private theorem nov22LeftSixVal (value : I64) :
    (shl_Int value (int 6)).val = wrapInt .i64 (value.val * 64) := by
  have h : le_BitSigned (JuliaLean.base.int.lit .i64 0) (int 6) = true := by decide
  simp only [shl_Int, h, ifelse, ite_true, shl_BitInteger_BitUnsigned]
  rw [shl_int_val]
  rfl

private theorem nov22LeftThreeVal (value : I64) :
    (shl_Int value (int 3)).val = wrapInt .i64 (value.val * 8) := by
  have h : le_BitSigned (JuliaLean.base.int.lit .i64 0) (int 3) = true := by decide
  simp only [shl_Int, h, ifelse, ite_true, shl_BitInteger_BitUnsigned]
  rw [shl_int_val]
  rfl

private theorem nov22RightThreeVal (value : I64) :
    (lshr_Int value (int 3)).val =
      wrapInt .i64 ((value.val % 18446744073709551616) / 8) := by
  have h : le_BitSigned (JuliaLean.base.int.lit .i64 0) (int 3) = true := by decide
  simp only [lshr_Int, h, ifelse, ite_true, lshr_BitInteger_BitUnsigned]
  rw [lshr_int_val, pattern_cast]
  rfl

private theorem nov22ClearThreeVal (value : I64) :
    (shl_Int (lshr_Int value (int 3)) (int 3)).val = 8 * (value.val / 8) := by
  rw [nov22LeftThreeVal, nov22RightThreeVal]
  have hv := value.property
  change -9223372036854775808 ≤ value.val ∧ value.val ≤ 9223372036854775807 at hv
  have hquot : wrapInt .i64 ((value.val % 18446744073709551616) / 8) =
      (value.val % 18446744073709551616) / 8 := by
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ (value.val % 18446744073709551616) / 8 ∧
      (value.val % 18446744073709551616) / 8 ≤ 9223372036854775807
    omega
  rw [hquot]
  change ((((value.val % 18446744073709551616) / 8) * 8 + 9223372036854775808) %
    18446744073709551616 - 9223372036854775808) = 8 * (value.val / 8)
  omega

private theorem nov22CachePositionMod64 (bind : I64) :
    (shl_Int (bind - int 1) (int 6) + int 1).val % 64 = 1 := by
  change wrapInt .i64 ((shl_Int (bind - int 1) (int 6)).val + 1) % 64 = 1
  rw [nov22WrapMod64, nov22LeftSixVal]
  have h := nov22WrapMod64 ((bind - int 1).val * 64)
  omega

private theorem nov22CacheCountMod64 (dst : BoolCopyArray U64 1) (bind : I64) :
    (boolCopyNativeMin bitCacheSize
      (shl_Int (boolCopyVectorLength dst - bind + int 1) (int 6))).val % 64 = 0 := by
  change (if lt_BitSigned
    (shl_Int (boolCopyVectorLength dst - bind + int 1) (int 6)) bitCacheSize then
      shl_Int (boolCopyVectorLength dst - bind + int 1) (int 6) else bitCacheSize).val % 64 = 0
  split
  · rw [nov22LeftSixVal, nov22WrapMod64]
    omega
  · rfl

private theorem nov22CacheStartEq (bind : I64) :
    shl_Int (bind - int 1) (int 6) + int 1 = int (dumpBoolCacheStart bind) := by
  apply Subtype.ext
  change wrapInt .i64 ((shl_Int (bind - int 1) (int 6)).val + 1) = _
  rw [nov22LeftSixVal]
  change wrapInt .i64 (wrapInt .i64 (wrapInt .i64 (bind.val - 1) * 64) + 1) = _
  rw [JuliaLean.Proofs.base.int.wrapInt_mul_left, JuliaLean.Proofs.base.int.wrapInt_add_left,
    Int.mul_comm (bind.val - 1) 64]
  exact (JuliaLean.Proofs.base.int.wrapInt_val (int (64 * (bind.val - 1) + 1))).symm

private theorem nov22CacheCountEq (dst : BoolCopyArray U64 1) (bind : I64) :
    boolCopyNativeMin bitCacheSize
      (shl_Int (boolCopyVectorLength dst - bind + int 1) (int 6)) =
        int (dumpBoolCacheCount dst bind) := by
  obtain ⟨dim, hd⟩ := List.length_eq_one_iff.mp dst.dimensions.length_eq
  have hdim : (boolCopyVectorLength dst).val = boolCopyDimensionProduct dst := by
    simp [boolCopyVectorLength, JuliaLean.base.essentials.lengthArray1,
      boolCopyDimensionProduct, hd]
  let capacity := shl_Int (boolCopyVectorLength dst - bind + int 1) (int 6)
  have hcapacity : capacity.val = dumpBoolCacheSigned64
      (64 * (boolCopyDimensionProduct dst - bind.val + 1)) := by
    dsimp only [capacity]
    rw [nov22LeftSixVal]
    change wrapInt .i64 (wrapInt .i64
      (wrapInt .i64 ((boolCopyVectorLength dst).val - bind.val) + 1) * 64) = _
    rw [hdim, JuliaLean.Proofs.base.int.wrapInt_add_left,
      JuliaLean.Proofs.base.int.wrapInt_mul_left, Int.mul_comm (boolCopyDimensionProduct dst - bind.val + 1) 64]
    rfl
  have hcmp : lt_BitSigned capacity bitCacheSize = decide (capacity.val < 4096) :=
    JuliaLean.Proofs.base.int.slt_int_eq (t := .i64) rfl capacity bitCacheSize
  have hselect : (boolCopyNativeMin bitCacheSize capacity).val = dumpBoolCacheCount dst bind := by
    unfold dumpBoolCacheCount
    rw [← hcapacity]
    change (if lt_BitSigned capacity bitCacheSize then capacity else bitCacheSize).val =
      min 4096 capacity.val
    rw [hcmp]
    by_cases hc : capacity.val < 4096
    · simp only [hc, decide_true, ite_true, Int.min_eq_right (Int.le_of_lt hc)]
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false, Int.min_eq_left (Int.le_of_not_gt hc)]
      rfl
  apply Subtype.ext
  change (boolCopyNativeMin bitCacheSize capacity).val = wrapInt .i64 (dumpBoolCacheCount dst bind)
  rw [← hselect]
  exact (JuliaLean.Proofs.base.int.wrapInt_val (boolCopyNativeMin bitCacheSize capacity)).symm

private theorem nov22AlignedChunk (position : I64) (hposition : position.val % 64 = 1) :
    (getChunksId position).2 = int 0 := by
  apply Subtype.ext
  change (mod64 (position - int 1)).val = 0
  rw [metadata_scalar_mod64_val]
  change wrapInt .i64 (position.val - 1) % 64 = 0
  rw [nov22WrapMod64]
  omega

private theorem nov22SafeAlignedGeometry (position count : I64)
    (hp : 1 ≤ position.val) (hc : 0 < count.val)
    (he : position.val + count.val - 1 ≤ 9223372036854775807)
    (ha : position.val % 64 = 1) (hm : count.val % 64 = 0) :
    (getChunksId position).2 = int 0 ∧
    (getChunksId (position + count - int 1)).1.val =
      (getChunksId position).1.val + (div64 count).val - 1 ∧
    1 ≤ (div64 count).val ∧ (div64 count).val * 64 = count.val := by
  have hend : (position + count - int 1).val = position.val + count.val - 1 := by
    change wrapInt .i64 (wrapInt .i64 (position.val + count.val) - 1) = _
    rw [JuliaLean.Proofs.base.int.wrapInt_sub_left]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ position.val + count.val - 1 ∧
      position.val + count.val - 1 ≤ 9223372036854775807
    omega
  have hs := JuliaLean.Derived.Topic3.Group1.scalar_chunks_id position hp
  have hf := JuliaLean.Derived.Topic3.Group1.scalar_chunks_id (position + count - int 1)
    (show 1 ≤ (position + count - int 1).val from by rw [hend]; omega)
  rw [hend] at hf
  refine ⟨nov22AlignedChunk position ha, ?_, ?_, ?_⟩
  · rw [hf.1, hs.1, metadata_scalar_div64_val]
    omega
  · rw [metadata_scalar_div64_val]
    omega
  · rw [metadata_scalar_div64_val]
    omega

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22NativeChunkIndices (base : Nat) (limit : base + 1 ≤ 9223372036854775807) :
    getChunksId (int ((base + 1 : Nat) : Int)) =
      (int ((base / 64 + 1 : Nat) : Int), int ((base % 64 : Nat) : Int)) := by
  have hval := packedInt_val (base + 1) limit
  have hs := JuliaLean.Derived.Topic3.Group1.scalar_chunks_id (int ((base + 1 : Nat) : Int))
    (by change 1 ≤ (int ((base + 1 : Nat) : Int)).val; rw [hval]; omega)
  apply Prod.ext <;> apply Subtype.ext
  · rw [hs.1, hval, packedInt_val (base / 64 + 1) (by omega)]
    omega
  · rw [hs.2, hval, packedInt_val (base % 64) (by omega)]
    omega

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22NativeEnd (position count : I64) (head : 1 ≤ position.val)
    (positive : 0 < count.val) (limit : position.val + count.val - 1 ≤ 9223372036854775807) :
    position + count - int 1 = int ((position.val - 1).toNat + count.val.toNat : Nat) := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 (position.val + count.val) - 1) =
    wrapInt .i64 ↑((position.val - 1).toNat + count.val.toNat)
  rw [JuliaLean.Proofs.base.int.wrapInt_sub_left]
  congr 1 <;> omega

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22SameChunk (first last : Nat)
    (hf : first + 1 ≤ 9223372036854775807) (hl : last + 1 ≤ 9223372036854775807) :
    (int ((last + 1 : Nat) : Int) - int ((first + 1 : Nat) : Int) == int 0) =
      decide (first = last) := by
  let a := int ((first + 1 : Nat) : Int)
  let b := int ((last + 1 : Nat) : Int)
  have hv : (b - a).val = (last : Int) - (first : Int) := by
    change wrapInt .i64 (b.val - a.val) = _
    have bound : (-9223372036854775808 : Int) ≤ ((last + 1 : Nat) : Int) - ((first + 1 : Nat) : Int) ∧
        ((last + 1 : Nat) : Int) - ((first + 1 : Nat) : Int) ≤ 9223372036854775807 := by omega
    have av : a.val = ((first + 1 : Nat) : Int) := packedInt_val _ hf
    have bv : b.val = ((last + 1 : Nat) : Int) := packedInt_val _ hl
    rw [av, bv, wrapInt_of_inRange .i64 _ bound]
    omega
  change (b - a == int 0) = _
  by_cases eq : first = last
  · subst last
    have hz : b - a = int 0 := by
      apply Subtype.ext
      change (b - a).val = (0 : Int)
      exact hv.trans (Int.sub_self (first : Int))
    rw [show decide (first = first) = true from decide_eq_true rfl]
    exact beq_iff_eq.mpr hz
  · rw [decide_eq_false eq]
    apply beq_eq_false_iff_ne.mpr
    intro same
    have h : (b - a).val = 0 := congrArg Subtype.val same
    rw [hv] at h
    omega

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22RemainingChunks (count posS : I64) (start consumed : Nat)
    (hs : posS = int ((start + 1 : Nat) : Int))
    (hc : consumed ≤ count.val.toNat) (positive : 0 ≤ count.val) :
    div64 (count - int ((start + consumed + 1 : Nat) : Int) + posS) =
      int (((count.val.toNat - consumed) / 64 : Nat) : Int) := by
  have hmax : count.val ≤ 9223372036854775807 := count.property.2
  have value : (count - int ((start + consumed + 1 : Nat) : Int) + posS).val =
      ((count.val.toNat - consumed : Nat) : Int) := by
    rw [hs]
    change wrapInt .i64 (wrapInt .i64 (count.val - wrapInt .i64 ↑(start + consumed + 1)) +
      wrapInt .i64 ↑(start + 1)) = _
    rw [JuliaLean.Proofs.base.int.wrapInt_sub_right, JuliaLean.Proofs.base.int.wrapInt_add_left,
      JuliaLean.Proofs.base.int.wrapInt_add_right]
    rw [show count.val - ((start + consumed + 1 : Nat) : Int) + ((start + 1 : Nat) : Int) =
      ((count.val.toNat - consumed : Nat) : Int) by omega]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
    omega
  apply Subtype.ext
  rw [metadata_scalar_div64_val, value, packedInt_val _ (by omega)]
  omega

private theorem nov22SegmentGeometry (firstBit count : Nat) (positive : 0 < count) :
    let lane := firstBit % 64
    let firstWord := firstBit / 64
    let lastWord := (firstBit + count - 1) / 64
    let head := if lane = 0 then 0 else min count (64 - lane)
    let nextWord := if lane = 0 then firstWord else firstWord + 1
    let words := (count - head) / 64
    let tail := (count - head) % 64
    head + 64 * words + tail = count ∧
    (head < count → 64 * nextWord = firstBit + head) ∧
    nextWord + words ≤ lastWord + 1 ∧
    (tail = 0 → nextWord + words = lastWord + 1) ∧
    (0 < tail → nextWord + words = lastWord ∧ (firstBit + count - 1) % 64 + 1 = tail) := by
  dsimp only
  split
  · rename_i aligned
    simp only [Nat.sub_zero, if_pos aligned]
    omega
  · rename_i unaligned
    rw [Nat.min_def]
    split <;> omega

private theorem nov22HeadGeometry (bit count : Nat) (hp : 0 < count) :
    let lane := bit % 64
    let first := bit / 64
    let last := (bit + count - 1) / 64
    let endLane := (bit + count - 1) % 64
    let head := if lane = 0 then 0 else min count (64 - lane)
    first ≤ last ∧ lane + head ≤ 64 ∧ head ≤ count ∧
    (lane ≠ 0 → 0 < head ∧
      (first = last → lane + head - 1 = endLane) ∧
      (first ≠ last → lane + head = 64)) := by
  dsimp only
  split
  · omega
  · rw [Nat.min_def]
    split <;> omega

private theorem nov22HasTail (bit count : Nat) (positive : 0 < count) :
    let lane := bit % 64
    let head := if lane = 0 then 0 else min count (64 - lane)
    0 < (count - head) % 64 ↔
      (bit + count) % 64 ≠ 0 ∧
        (lane = 0 ∨ bit / 64 < (bit + count - 1) / 64) := by
  dsimp only
  split
  · omega
  · rw [Nat.min_def]
    split <;> omega

private structure nov22WholeContext {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (before : BoolCopyState) (first start words : Nat) : Prop where
  destinationHeader : BoolCopyNativeHeader 8 dst
  sourceHeader : BoolCopyNativeHeader 1 src
  indexLimit : start + 64 * words ≤ 9223372036854775807
  destinationFit : first + words ≤ (boolCopyDimensionProduct dst).toNat
  sourceFit : start + 64 * words ≤ (boolCopyDimensionProduct src).toNat
  destinationSpace : boolCopyStoredBase dst + 8 * (boolCopyDimensionProduct dst).toNat ≤ 2 ^ 64
  sourceSpace : boolCopyStoredBase src + start + 64 * words ≤ 2 ^ 64
  destinationValid : before.heap.validRange (boolCopyStoredBase dst + 8 * first) (8 * words)
  sourceValid : before.heap.validRange (boolCopyStoredBase src + start) (64 * words)
  canonical : ∀ offset, offset < 64 * words →
    (before.heap.readByte (boolCopyStoredBase src + start + offset)).val = 0 ∨
    (before.heap.readByte (boolCopyStoredBase src + start + offset)).val = 1
  disjoint : boolCopyStoredBase dst + 8 * (first + words) ≤ boolCopyStoredBase src + start ∨
    boolCopyStoredBase src + start + 64 * words ≤ boolCopyStoredBase dst + 8 * first

private theorem nov22WholeContextFromSafe (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool 1) (before : BoolCopyState) (position count : I64)
    (hsafe : BoolCopySafeInput before dst position src (int 1) count)
    (halign : position.val % 64 = 1) (hcount : count.val % 64 = 0)
    (hsmall : count.val ≤ 4096) :
    nov22WholeContext dst src before ((position.val - 1).toNat / 64) 0 (count.val.toNat / 64) := by
  obtain ⟨hd, hs, hp, _, hc, _, hdest, hsrc, hvd, hvs, hcan, hdis⟩ := hsafe
  let first := (position.val - 1).toNat / 64
  let words := count.val.toNat / 64
  have hdn := hd.2.2.2.1
  have hsn := hs.2.2.2.1
  have hbase : 0 ≤ dst.reference.ptr_or_offset.val := dst.reference.ptr_or_offset.property.1
  have hwords : 64 * words = count.val.toNat := by dsimp [words]; omega
  have hstart : 64 * first = (position.val - 1).toNat := by dsimp [first]; omega
  have hlast : boolCopyLastWord position count = first + words - 1 := by
    unfold boolCopyLastWord
    dsimp only [first, words]
    omega
  have hsize : boolCopyWriteSize position count = 8 * words := by
    change 8 * (boolCopyLastWord position count - first + 1) = _
    rw [hlast]
    have hpos : 0 < words := by omega
    omega
  have hread : boolCopyReadStart src (int 1) = boolCopyStoredBase src := by rfl
  have hwrite : boolCopyWriteStart dst position = boolCopyStoredBase dst + 8 * first := rfl
  rw [hwrite, hsize] at hvd hdis
  rw [hread, ← hwords] at hvs hcan hdis
  change 1 + count.val - 1 ≤ boolCopyDimensionProduct src at hsrc
  have hspace := hd.2.2.2.2.2
  change dst.reference.ptr_or_offset.val + 8 * boolCopyDimensionProduct dst ≤
    18446744073709551616 at hspace
  refine ⟨hd, hs, by omega, by omega, by omega, ?_, by simpa only [Nat.add_zero] using hvs.1,
    hvd, by simpa only [Nat.add_zero] using hvs, by simpa only [Nat.add_zero] using hcan, ?_⟩
  · unfold boolCopyStoredBase
    omega
  · omega

private theorem nov22ChunkMod8 (position : I64) :
    (getChunksId position).1.val % 8 = ((position.val - 1) / 64 + 1) % 8 := by
  change wrapInt .i64 ((div64 (position - int 1)).val + 1) % 8 = _
  rw [nov22WrapMod8, metadata_scalar_div64_val]
  have h := nov22WrapDiv64Mod8 (position.val - 1)
  change (wrapInt .i64 (position.val - 1) / 64 + 1) % 8 = _
  omega

private theorem nov22EndChunkMod8 (position count : I64)
    (hposition : position.val % 64 = 1) (hcount : count.val % 64 = 0) :
    (getChunksId (position + count - int 1)).1.val % 8 =
      ((getChunksId position).1.val + (div64 count).val - 1) % 8 := by
  rw [nov22ChunkMod8, metadata_scalar_div64_val]
  have hfirst := nov22ChunkMod8 position
  have hend :
      (((position + count - int 1).val - 1) / 64 + 1) % 8 =
      ((position.val + count.val - 2) / 64 + 1) % 8 := by
    change ((wrapInt .i64 (wrapInt .i64 (position.val + count.val) - 1) - 1) / 64 + 1) % 8 = _
    change (((((position.val + count.val + 9223372036854775808) %
      18446744073709551616 - 9223372036854775808 - 1 + 9223372036854775808) %
      18446744073709551616 - 9223372036854775808 - 1) / 64 + 1) % 8) = _
    omega
  rw [hend]
  omega

private theorem nov22BulkRangeMod8 (chunks : I64) :
    ((intRange (int 1) (shl_Int (lshr_Int chunks (int 3)) (int 3))).length : Int) % 8 = 0 := by
  simp only [intRange, List.length_map, List.length_range]
  change (((shl_Int (lshr_Int chunks (int 3)) (int 3)).val - 1 + 1).toNat : Int) % 8 = 0
  rw [nov22ClearThreeVal]
  omega

private theorem nov22ScalarRangeMod8 (chunks : I64) :
    ((intRange (shl_Int (lshr_Int chunks (int 3)) (int 3) + int 1) chunks).length : Int) % 8 =
      chunks.val % 8 := by
  have hc := chunks.property
  change -9223372036854775808 ≤ chunks.val ∧ chunks.val ≤ 9223372036854775807 at hc
  have hadd : (shl_Int (lshr_Int chunks (int 3)) (int 3) + int 1).val =
      8 * (chunks.val / 8) + 1 := by
    change wrapInt .i64 ((shl_Int (lshr_Int chunks (int 3)) (int 3)).val + 1) = _
    rw [nov22ClearThreeVal]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ 8 * (chunks.val / 8) + 1 ∧
      8 * (chunks.val / 8) + 1 ≤ 9223372036854775807
    omega
  simp only [intRange, List.length_map, List.length_range, hadd]
  omega

private def nov22ValuePost {A : Type} (post : A → Prop) (action : BoolCopyM A) : Prop :=
  ∀ before, match (action.run before).1 with
    | .ok value => post value
    | .error _ => True

private theorem nov22ValuePure {A : Type} (post : A → Prop) (value : A) (h : post value) :
    nov22ValuePost post (pure value) := fun _ => h

private theorem nov22ValueThrow {A : Type} (post : A → Prop) (error : Error) :
    nov22ValuePost post (throw error) := fun _ => True.intro

private theorem nov22ValueMono {A : Type} (P Q : A → Prop) (action : BoolCopyM A)
    (ha : nov22ValuePost P action) (hpq : ∀ value, P value → Q value) :
    nov22ValuePost Q action := by
  intro before
  have h := ha before
  cases hr : (action.run before).1 with
  | error error => exact True.intro
  | ok value => rw [hr] at h; exact hpq value h

private theorem nov22ValueBind {A B : Type} (P : A → Prop) (Q : B → Prop)
    (action : BoolCopyM A) (next : A → BoolCopyM B)
    (ha : nov22ValuePost P action)
    (hn : ∀ value, P value → nov22ValuePost Q (next value)) :
    nov22ValuePost Q (action >>= next) := by
  intro before
  have hfirst := ha before
  rw [JuliaLean.CompletionState1.runBind]
  cases hr : action.run before with
  | mk result middle =>
    rw [hr] at hfirst
    cases result with
    | error error => exact True.intro
    | ok value => exact hn value hfirst middle

private theorem nov22ValueBindAny {A B : Type} (post : B → Prop)
    (action : BoolCopyM A) (next : A → BoolCopyM B)
    (hn : ∀ value, nov22ValuePost post (next value)) :
    nov22ValuePost post (action >>= next) := by
  intro before
  rw [JuliaLean.CompletionState1.runBind]
  cases hr : action.run before with
  | mk result middle =>
    cases result with
    | error error => exact True.intro
    | ok value => exact hn value middle

private theorem nov22IncrementMod8 (value : I64) :
    (value + int 1).val % 8 = (value.val + 1) % 8 := by
  change ((value.val + 1 + 9223372036854775808) % 18446744073709551616 -
    9223372036854775808) % 8 = (value.val + 1) % 8
  omega

private def nov22CountStep {R : Type} (counter : R → Int) (previous : R) :
    ForInStep R → Prop
  | .done _ => False
  | .yield next => counter next % 8 = (counter previous + 1) % 8

private theorem nov22CountForIn {A R : Type} (counter : R → Int)
    (indices : List A) (initial : R) (step : A → R → BoolCopyM (ForInStep R))
    (hstep : ∀ index previous,
      nov22ValuePost (nov22CountStep counter previous) (step index previous)) :
    nov22ValuePost (fun final => counter final % 8 =
      (counter initial + (indices.length : Int)) % 8) (forIn indices initial step) := by
  induction indices generalizing initial with
  | nil => exact nov22ValuePure _ initial (by simp)
  | cons index indices ih =>
    rw [List.forIn_cons]
    apply nov22ValueBind _ _ _ _ (hstep index initial)
    intro result hresult
    cases result with
    | done final => exact False.elim hresult
    | yield next =>
      change counter next % 8 = (counter initial + 1) % 8 at hresult
      apply nov22ValueMono _ _ _ (ih next)
      intro final hfinal
      simp only [List.length_cons]
      omega

open JuliaLean.Proofs.base.int JuliaLean.Derived.Topic2.Group4 in
private theorem nov22ScalarShift (word : U64) (bit : Nat) (hb : bit ≤ 64) :
    shl_Int word (int (bit : Int)) = shl_int word (int (bit : Int)) := by
  have hn : le_BitSigned (JuliaLean.base.int.lit .i64 0) (int bit) = true := by
    rw [JuliaLean.Proofs.base.int.le_zero_eq, packedInt_val bit (by omega)]
    simp only [Int.natCast_nonneg, decide_true]
  have hp : pattern (JuliaLean.base.int.unsigned (int bit)) = pattern (int bit) := by
    rw [pattern_of_nonneg _ (JuliaLean.base.int.unsigned (int bit)).property.1,
      pattern_of_nonneg _ (by rw [packedInt_val bit (by omega)]; omega),
      unsigned_val, packedInt_val bit (by omega)]
    have hw : wrapInt .u64 (bit : Int) = (bit : Int) := by
      apply wrapInt_of_inRange
      change 0 ≤ (bit : Int) ∧ (bit : Int) ≤ 18446744073709551615
      omega
    rw [show IntTy.i64.toUnsigned = .u64 by rfl, hw]
  simp only [shl_Int, hn, ifelse, ite_true, shl_BitInteger_BitUnsigned]
  apply Subtype.ext
  rw [shl_int_val, shl_int_val, hp]

private theorem nov22ForInProgress {A R : Type} (index : Nat → A)
    (invariant : Nat → R → BoolCopyState → Prop) (step : A → R → BoolCopyM (ForInStep R))
    (limit first count : Nat) (hfit : first + count ≤ limit)
    (initial : R) (before : BoolCopyState) (hinitial : invariant first initial before)
    (hstep : ∀ k, k < limit → ∀ register state, invariant k register state →
      ∃ next after, (step (index k) register).run state = (.ok (.yield next), after) ∧
        invariant (k + 1) next after) :
    ∃ final after, (forIn ((List.range' first count).map index) initial step).run before =
      (.ok final, after) ∧ invariant (first + count) final after := by
  induction count generalizing first initial before with
  | zero => exact ⟨initial, before, rfl, hinitial⟩
  | succ count ih =>
    obtain ⟨next, middle, hfirst, hmiddle⟩ := hstep first (by omega) initial before hinitial
    obtain ⟨final, after, hrun, hfinal⟩ := ih (first + 1) (by omega) next middle hmiddle
    refine ⟨final, after, ?_, ?_⟩
    · rw [List.range'_succ, List.map_cons, List.forIn_cons, nov22FrameRunBind, hfirst]
      exact hrun
    · rwa [show first + (count + 1) = first + 1 + count by omega]

private def nov22ScalarWordStep {N : Nat} (src : BoolCopyArray Bool N)
    (bit : I64) (r : I64 × U64) : BoolCopyM (ForInStep (I64 × U64)) := do
  let word ← boolCopyReadBoolWord src r.1
  pure (.yield (r.1 + int 1, or_int r.2 (shl_Int word bit)))

private def nov22PointerWordStep (pointer : Ptr U64)
    (bit : I64) (r : I64 × U64) : BoolCopyM (ForInStep (I64 × U64)) := do
  let word ← boolCopyLoadWord pointer r.1
  pure (.yield (r.1 + int 1,
    or_int r.2 (shl_Int (JuliaLean.base.bitarray.Models1Group15.pack8bools word) (shl_Int bit (int 3)))))

private theorem nov22ReadEffectsRefl (s : BoolCopyState) : nov22ReadEffects s s :=
  ⟨rfl, [], (List.append_nil _).symm, by simp⟩

private theorem nov22ReadEffectsTrans {before middle after : BoolCopyState}
    (h₁ : nov22ReadEffects before middle) (h₂ : nov22ReadEffects middle after) :
    nov22ReadEffects before after := by
  obtain ⟨hh₁, events₁, he₁, hg₁⟩ := h₁
  obtain ⟨hh₂, events₂, he₂, hg₂⟩ := h₂
  refine ⟨hh₂.trans hh₁, events₁ ++ events₂, ?_, ?_⟩
  · rw [he₂, he₁, List.append_assoc]
  · intro event he
    exact (List.mem_append.mp he).elim (hg₁ event) (hg₂ event)

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22PackWordRun (read : Nat → BoolCopyM U64) (bits : Nat → Bool)
    (step : I64 → (I64 × U64) → BoolCopyM (ForInStep (I64 × U64)))
    (base offset width groups : Nat) (widthPositive : 0 < width)
    (fits : offset + width * groups ≤ 64) (before : BoolCopyState)
    (hread : ∀ j, j < groups → ∀ s, nov22ReadEffects before s →
      ∃ word after, (read j).run s = (.ok word, after) ∧ nov22ReadEffects s after ∧
        ∀ bit, packedBit word bit = (decide (bit < width) && bits (offset + width * j + bit)))
    (hstep : ∀ j, j < groups → ∀ word s,
      (step (int ((offset + j : Nat) : Int)) (int ((base + j : Nat) : Int), word)).run s =
        (read j >>= fun group => pure (.yield
          (int ((base + (j + 1) : Nat) : Int),
            or_int word (shl_Int group (int ((offset + width * j : Nat) : Int)))))).run s) :
    ∃ word after,
      (forIn ((List.range' 0 groups).map (fun j : Nat => int ((offset + j : Nat) : Int)))
        (int (base : Int), u64 0) step).run before =
        (.ok (int ((base + groups : Nat) : Int), word), after) ∧
      nov22ReadEffects before after ∧ ∀ bit, bit < 64 →
        packedBit word bit = (decide (offset ≤ bit ∧ bit < offset + width * groups) && bits bit) := by
  let invariant (j : Nat) (r : I64 × U64) (s : BoolCopyState) : Prop :=
    r.1 = int ((base + j : Nat) : Int) ∧ nov22ReadEffects before s ∧
      ∀ bit, bit < 64 → packedBit r.2 bit =
        (decide (offset ≤ bit ∧ bit < offset + width * j) && bits bit)
  have hinit : invariant 0 (int (base : Int), u64 0) before := by
    refine ⟨rfl, nov22ReadEffectsRefl before, ?_⟩
    intro bit _
    have empty : ¬ (offset ≤ bit ∧ bit < offset + width * 0) := by
      simp only [Nat.mul_zero, Nat.add_zero]
      omega
    simp only [packedBit_zero, empty, decide_false, Bool.false_and]
  have hnext : ∀ j, j < groups → ∀ r s, invariant j r s →
      ∃ next after, (step (int ((offset + j : Nat) : Int)) r).run s = (.ok (.yield next), after) ∧
        invariant (j + 1) next after := by
    intro j hj r s hr
    obtain ⟨word, after, hrun, hframe, hbits⟩ := hread j hj s hr.2.1
    let next := (int ((base + (j + 1) : Nat) : Int),
      or_int r.2 (shl_Int word (int ((offset + width * j : Nat) : Int))))
    refine ⟨next, after, ?_, rfl, nov22ReadEffectsTrans hr.2.1 hframe, ?_⟩
    · have he : r = (int ((base + j : Nat) : Int), r.2) := Prod.ext hr.1 rfl
      rw [he, hstep j hj, nov22FrameRunBind, hrun]
      rfl
    · intro bit hb
      have widthLt := Nat.mul_lt_mul_of_pos_left hj widthPositive
      have hshift : offset + width * j < 64 := by omega
      have hrewrite : packedBit next.2 bit =
          (packedBit r.2 bit || packedBit (shl_Int word (int ((offset + width * j : Nat) : Int))) bit) :=
        packedBit_or _ _ _
      rw [hrewrite, hr.2.2 bit hb, nov22ScalarShift _ _ (Nat.le_of_lt hshift),
        JuliaLean.Derived.Topic3.Group1.dequePackedShiftLeft _ _ bit hshift, hbits, Nat.mul_succ]
      by_cases hlow : bit < offset + width * j
      · have hnot : ¬ offset + width * j ≤ bit := by omega
        have hwindow : (offset ≤ bit ∧ bit < offset + (width * j + width)) ↔
            (offset ≤ bit ∧ bit < offset + width * j) := by omega
        simp only [hb, hnot, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false, hwindow]
      · have hle : offset + width * j ≤ bit := by omega
        have empty : ¬ (offset ≤ bit ∧ bit < offset + width * j) := by omega
        have he : offset + width * j + (bit - (offset + width * j)) = bit := by omega
        have hwindow : (bit - (offset + width * j) < width) ↔
            (offset ≤ bit ∧ bit < offset + (width * j + width)) := by omega
        simp only [hb, empty, hle, he, hwindow, decide_true, decide_false,
          Bool.true_and, Bool.false_and, Bool.false_or]
  obtain ⟨final, after, hrun, hfinal⟩ :=
    nov22ForInProgress (fun j => int ((offset + j : Nat) : Int)) invariant step groups 0 groups
      (by omega) (int (base : Int), u64 0) before hinit hnext
  rw [Nat.zero_add] at hfinal
  refine ⟨final.2, after, ?_, hfinal.2.1, ?_⟩
  · exact hrun.trans (congrArg (fun r => (Except.ok r, after)) (Prod.ext hfinal.1 rfl))
  · exact hfinal.2.2

open JuliaLean.Proofs.base.int JuliaLean.Derived.Topic2.Group4 in
private theorem nov22WidenByteBits (byte : Byte) (h : byte.val = 0 ∨ byte.val = 1) (bit : Nat) :
    packedBit (widenTo .u64 byte) bit = (decide (bit < 1) && (byte.val == 1)) := by
  have hb := byte.property
  change 0 ≤ byte.val ∧ byte.val ≤ 255 at hb
  have hv : (widenTo .u64 byte).val = byte.val := by
    rw [widenTo_val]
    apply wrapInt_of_inRange
    change 0 ≤ byte.val ∧ byte.val ≤ 18446744073709551615
    omega
  unfold packedBit
  rw [hv]
  rcases h with hz | ho
  · simp [hz]
  · rw [ho]
    cases bit with
    | zero => decide
    | succ bit =>
      have hp : (1 : Nat) < 2 ^ (bit + 1) := by
        rw [Nat.pow_succ]
        have hpos : 0 < (2 : Nat) ^ bit := Nat.pow_pos (by decide)
        omega
      change (1 : Nat).testBit (bit + 1) = _
      rw [Nat.testBit_lt_two_pow hp]
      simp

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22NatAdd (a b : Nat) :
    int (a : Int) + int (b : Int) = int ((a + b : Nat) : Int) := by
  rw [packedInt_add, Int.natCast_add]

private theorem nov22ZeroBasedIndices (n : Nat) (hp : 0 < n) (hn : n ≤ 64) :
    intRange (int 0) (int ((n - 1 : Nat) : Int)) =
      (List.range' 0 n).map (fun j : Nat => int (j : Int)) := by
  unfold intRange
  rw [JuliaLean.Derived.Topic2.Group4.packedInt_val (n - 1) (by omega)]
  change (List.range ((((n - 1 : Nat) : Int) - 0 + 1).toNat)).map
    (fun j : Nat => int (0 + (j : Int))) = _
  rw [show ((((n - 1 : Nat) : Int) - 0 + 1).toNat) = n by omega, List.range'_eq_map_range]
  simp only [Int.zero_add, List.map_map, Function.comp_def, Nat.zero_add]

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22OffsetIndices (offset count : Nat) (positive : 0 < count)
    (fits : offset + count ≤ 64) :
    intRange (int (offset : Int)) (int ((offset + count - 1 : Nat) : Int)) =
      (List.range' 0 count).map (fun j : Nat => int ((offset + j : Nat) : Int)) := by
  unfold intRange
  rw [packedInt_val offset (by omega), packedInt_val (offset + count - 1) (by omega)]
  rw [show (((offset + count - 1 : Nat) : Int) - (offset : Int) + 1).toNat = count by omega,
    List.range'_eq_map_range]
  simp only [List.map_map, Function.comp_def, Nat.zero_add, Int.natCast_add]
  rfl

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22ScalarPrefixRun {N : Nat} (src : BoolCopyArray Bool N) (start offset count : Nat)
    (positive : 0 < count) (fitsWord : offset + count ≤ 64)
    (before : BoolCopyState) (hheader : BoolCopyNativeHeader 1 src)
    (hfit : start + count ≤ (boolCopyDimensionProduct src).toNat)
    (hvalid : before.heap.validRange (boolCopyStoredBase src + start) count)
    (hcanonical : ∀ k, k < count →
      let v := (before.heap.readByte (boolCopyStoredBase src + start + k)).val
      v = 0 ∨ v = 1) :
    ∃ word after,
      (forIn (intRange (int (offset : Int)) (int ((offset + count - 1 : Nat) : Int)))
        (int ((start + 1 : Nat) : Int), u64 0) (nov22ScalarWordStep src)).run before =
        (.ok (int ((start + 1 + count : Nat) : Int), word), after) ∧
      nov22ReadEffects before after ∧ ∀ bit, bit < 64 →
        (word.val / (2 : Int) ^ bit) % 2 =
          if offset ≤ bit ∧ bit < offset + count then
            (before.heap.readByte (boolCopyStoredBase src + start + (bit - offset))).val else 0 := by
  let index (j : Nat) := int ((start + 1 + j : Nat) : Int)
  let bits (j : Nat) := (before.heap.readByte (boolCopyStoredBase src + start + (j - offset))).val == 1
  have hmax : boolCopyDimensionProduct src ≤ 9223372036854775807 := hheader.2.2.2.2.1
  have hlen : (boolCopyArrayLength src).val = boolCopyDimensionProduct src := by
    have product (dims : List I64) :
        dims.foldr (fun d acc => d.val * acc) 1 = (dims.map Subtype.val).prod := by
      induction dims with
      | nil => rfl
      | cons d rest ih =>
        simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih]
    unfold boolCopyArrayLength
    rw [_root_.JuliaLean.Derived.Topic4.Group17.essProdDimsVal, product]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ boolCopyDimensionProduct src ∧
      boolCopyDimensionProduct src ≤ 9223372036854775807
    exact ⟨Int.le_trans (by decide) hheader.2.2.2.1, hmax⟩
  have hread j (hj : j < count) s (he : nov22ReadEffects before s) :
      ∃ word after, (boolCopyReadBoolWord src (index j)).run s = (.ok word, after) ∧
        nov22ReadEffects s after ∧ ∀ bit,
        packedBit word bit = (decide (bit < 1) && bits (offset + 1 * j + bit)) := by
    have hv : (index j).val = ((start + 1 + j : Nat) : Int) := packedInt_val _ (by omega)
    have hi : 1 ≤ (index j).val ∧ (index j).val ≤ boolCopyDimensionProduct src := by
      rw [hv]; omega
    have ha := nov22NativeScalarAddress src hheader (index j) hi
    rw [hv, show (((start + 1 + j : Nat) : Int) - 1).toNat = start + j by omega,
      ← Nat.add_assoc] at ha
    obtain ⟨after, hrun, hframe⟩ := nov22SafeBoolRead src (index j) s (by rw [hlen]; exact hi)
      (by
        rw [ha, he.1]
        refine ⟨by have hb := hvalid.1; omega, ?_⟩
        intro offset hoffset
        have hz : offset = 0 := by omega
        simpa only [hz, Nat.add_zero] using hvalid.2 j hj)
      (by rw [ha, he.1]; exact hcanonical j hj)
    refine ⟨_, after, hrun, hframe, ?_⟩
    intro bit
    rw [ha, he.1, nov22WidenByteBits _ (hcanonical j hj)]
    simp only [bits, Nat.one_mul]
    by_cases h : bit < 1
    · have hz : bit = 0 := by omega
      simp only [hz, Nat.add_zero, Nat.add_sub_cancel_left]
    · simp only [h, decide_false, Bool.false_and]
  have hstep (j : Nat) (_ : j < count) (word : U64) (s : BoolCopyState) :
      (nov22ScalarWordStep src (int ((offset + j : Nat) : Int)) (index j, word)).run s =
        (boolCopyReadBoolWord src (index j) >>= fun group => pure (.yield
          (index (j + 1), or_int word (shl_Int group (int ((offset + 1 * j : Nat) : Int)))))).run s := by
    have hnext : index j + int 1 = index (j + 1) := by
      simpa only [index, Nat.add_assoc, Int.natCast_one] using nov22NatAdd (start + 1 + j) 1
    simp only [nov22ScalarWordStep, hnext, Nat.one_mul]
  obtain ⟨word, after, hrun, he, hword⟩ :=
    nov22PackWordRun (fun j => boolCopyReadBoolWord src (index j)) bits
      (nov22ScalarWordStep src) (start + 1) offset 1 count (by decide)
      (by simpa only [Nat.one_mul] using fitsWord) before hread hstep
  have hrange := nov22OffsetIndices offset count positive fitsWord
  refine ⟨word, after, ?_, he, ?_⟩
  · rw [hrange]
    simpa only [Nat.add_assoc] using hrun
  · intro bit hb
    rw [_root_.JuliaLean.Derived.Topic9.Group5.sp_bit_value, hword bit hb]
    by_cases inside : offset ≤ bit ∧ bit < offset + count
    · simp only [Nat.one_mul, inside, decide_true, Bool.true_and, ite_true]
      change (if (before.heap.readByte (boolCopyStoredBase src + start + (bit - offset))).val == 1
        then 1 else 0) = _
      rcases hcanonical (bit - offset) (by omega) with hz | ho
      · simp [hz]
      · simp [ho]
    · simp only [Nat.one_mul, inside, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]

private theorem nov22ScalarWordRun {N : Nat} (src : BoolCopyArray Bool N) (start : Nat)
    (before : BoolCopyState) (hheader : BoolCopyNativeHeader 1 src)
    (hfit : start + 64 ≤ (boolCopyDimensionProduct src).toNat)
    (hvalid : before.heap.validRange (boolCopyStoredBase src + start) 64)
    (hcanonical : ∀ k, k < 64 →
      let v := (before.heap.readByte (boolCopyStoredBase src + start + k)).val
      v = 0 ∨ v = 1) :
    ∃ word after,
      (forIn (intRange (int 0) (int 63)) (int ((start + 1 : Nat) : Int), u64 0)
        (nov22ScalarWordStep src)).run before = (.ok (int ((start + 65 : Nat) : Int), word), after) ∧
      nov22ReadEffects before after ∧ ∀ bit, bit < 64 →
        (word.val / (2 : Int) ^ bit) % 2 =
          (before.heap.readByte (boolCopyStoredBase src + start + bit)).val := by
  obtain ⟨word, after, run, effects, bits⟩ :=
    nov22ScalarPrefixRun src start 0 64 (by decide) (by decide) before hheader hfit hvalid hcanonical
  exact ⟨word, after, by
    rw [show start + 1 + 64 = start + 65 by omega] at run
    exact run, effects,
    fun bit hb => by
      simpa only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, if_pos hb] using bits bit hb⟩

private theorem nov22ReadBytesLength (heap : ByteHeap) (base size : Nat) :
    (heap.readBytes base size).length = size := by
  induction size generalizing base with
  | zero => rfl
  | succ size ih => simp only [ByteHeap.readBytes, List.length_cons, ih]

private theorem nov22ReadBytesAt (heap : ByteHeap) (base size j : Nat) (hj : j < size) :
    (heap.readBytes base size)[j]'(by rw [nov22ReadBytesLength]; exact hj) =
      heap.readByte (base + j) := by
  induction size generalizing base j with
  | zero => omega
  | succ size ih =>
    cases j with
    | zero => simp only [ByteHeap.readBytes, List.getElem_cons_zero, Nat.add_zero]
    | succ j =>
      simpa only [ByteHeap.readBytes, List.getElem_cons_succ,
        show base + 1 + j = base + (j + 1) by omega] using ih (base + 1) j (by omega)

private theorem nov22ReadChunkObservation (heap : ByteHeap) (base chunk bit : Nat)
    (hbit : bit < 64) :
    let word := littleEndianU64Decode (heap.readBytes (base + 8 * chunk) 8)
    (word.val / (2 : Int) ^ bit) % 2 = boolCopyPackedBit heap base (64 * chunk + bit) := by
  let bytes := heap.readBytes (base + 8 * chunk) 8
  have hlen : bytes.length = 8 := nov22ReadBytesLength _ _ _
  have hj : bit / 8 < 8 := by omega
  have residue := nov22DecodedByte bytes hlen (bit / 8) (by omega)
  rw [nov22ReadBytesAt _ _ _ _ hj] at residue
  change _ = ((heap.readByte (base + (64 * chunk + bit) / 8)).val /
    (2 : Int) ^ ((64 * chunk + bit) % 8)) % 2
  rw [show base + (64 * chunk + bit) / 8 = base + 8 * chunk + bit / 8 by omega,
    show (64 * chunk + bit) % 8 = bit % 8 by omega, ← residue,
    nov22ByteBitResidue _ _ (by omega), Int.ediv_ediv_of_nonneg (Int.pow_nonneg (by decide)),
    ← nov22TwoPowByte, ← Int.pow_add, show 8 * (bit / 8) + bit % 8 = bit by omega]

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22MergedChunkBit (old copied mask : U64) (bit : Nat) (hbit : bit < 64) :
    packedBit (or_int (and_int old mask) (and_int copied (not_int mask))) bit =
      if packedBit mask bit then packedBit old bit else packedBit copied bit := by
  rw [packedBit_or, concat_and_bit, concat_and_bit, concat_not_bit _ _ hbit]
  cases packedBit mask bit <;> simp

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22LowKeepMask (offset bit : Nat) (ho : offset ≤ 64) (hb : bit < 64) :
    packedBit (not_int (shl_Int u64Max (int (offset : Int)))) bit =
      !decide (offset ≤ bit ∧ bit < 64) := by
  rw [nov22ScalarShift _ _ ho, concat_not_bit _ _ hb, concat_high_mask_bit _ _ ho hb]
  simp only [hb, and_true]

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22HighKeepMask (count bit : Nat) (hc : count ≤ 64) (hb : bit < 64) :
    packedBit (shl_Int u64Max (int (count : Int))) bit = !decide (0 ≤ bit ∧ bit < count) := by
  rw [nov22ScalarShift _ _ hc, concat_high_mask_bit _ _ hc hb]
  by_cases h : bit < count
  · simp only [h, Nat.zero_le, true_and, decide_true, Bool.not_true, show ¬ count ≤ bit by omega,
      decide_false]
  · simp only [h, Nat.zero_le, true_and, decide_false, Bool.not_false, show count ≤ bit by omega,
      decide_true]

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22SingleKeepMask (offset count bit : Nat) (fits : offset + count ≤ 64)
    (hb : bit < 64) :
    packedBit (or_int (not_int (shl_Int u64Max (int (offset : Int))))
      (shl_Int u64Max (int ((offset + count : Nat) : Int)))) bit =
      !decide (offset ≤ bit ∧ bit < offset + count) := by
  rw [packedBit_or, nov22LowKeepMask _ _ (by omega) hb, nov22HighKeepMask _ _ fits hb]
  by_cases a : offset ≤ bit <;> by_cases b : bit < offset + count <;>
    simp only [a, b, hb, Nat.zero_le, true_and, false_and, and_true, and_false, decide_true,
      decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or]

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22PointerWordRun (pointer : Ptr U64) (start : Nat)
    (before : BoolCopyState) (hfit : pointer.address.val.toNat + 8 * (start + 8) ≤ 2 ^ 64)
    (hstart : start + 8 ≤ 9223372036854775807)
    (hvalid : before.heap.validRange (pointer.address.val.toNat + 8 * start) 64)
    (hcanonical : ∀ k, k < 64 →
      let v := (before.heap.readByte (pointer.address.val.toNat + 8 * start + k)).val
      v = 0 ∨ v = 1) :
    ∃ word after,
      (forIn (intRange (int 0) (int 7)) (int ((start + 1 : Nat) : Int), u64 0)
        (nov22PointerWordStep pointer)).run before = (.ok (int ((start + 9 : Nat) : Int), word), after) ∧
      nov22ReadEffects before after ∧ ∀ bit, bit < 64 →
        (word.val / (2 : Int) ^ bit) % 2 =
          (before.heap.readByte (pointer.address.val.toNat + 8 * start + bit)).val := by
  let index (j : Nat) := int ((start + 1 + j : Nat) : Int)
  let base := pointer.address.val.toNat + 8 * start
  let bits (j : Nat) := (before.heap.readByte (base + j)).val == 1
  let pack := JuliaLean.base.bitarray.Models1Group15.pack8bools
  let read (j : Nat) : BoolCopyM U64 := boolCopyLoadWord pointer (index j) >>= fun x => pure (pack x)
  have hread j (hj : j < 8) s (he : nov22ReadEffects before s) :
      ∃ word after, (read j).run s = (.ok word, after) ∧
        nov22ReadEffects s after ∧ ∀ bit,
        packedBit word bit = (decide (bit < 8) && bits (8 * j + bit)) := by
    have hv : (index j).val = ((start + 1 + j : Nat) : Int) := packedInt_val _ (by omega)
    have hp : 0 ≤ pointer.address.val := pointer.address.property.1
    have ha := nov22IndexedEightAddressNat pointer (index j) (by rw [hv]; omega)
      (by rw [hv]; omega)
    change (indexedPointer littleEndianU64Codec pointer (index j)).address.val.toNat = _ at ha
    rw [hv, show (((start + 1 + j : Nat) : Int) - 1).toNat = start + j by omega] at ha
    have haddr : (indexedPointer littleEndianU64Codec pointer (index j)).address.val.toNat = base + 8 * j := by
      rw [ha]
      simp only [base, Nat.mul_add, Nat.add_assoc]
    obtain ⟨after, hrun, hframe⟩ := nov22SafeWordLoad pointer (index j) s (by
      rw [haddr, he.1]
      refine ⟨by have hb := hvalid.1; omega, ?_⟩
      intro k hk
      simpa only [base, Nat.add_assoc] using hvalid.2 (8 * j + k) (by omega))
    let bytes := before.heap.readBytes (base + 8 * j) 8
    refine ⟨pack (boolCopyNativeWord s.heap pointer (index j)), after, ?_, hframe, ?_⟩
    · unfold read
      rw [nov22FrameRunBind, hrun]
      rfl
    · intro bit
      have hbytes : bytes.length = 8 := nov22ReadBytesLength _ _ _
      have hbcanon k (hk : k < bytes.length) : bytes[k].val = 0 ∨ bytes[k].val = 1 := by
        have hk' : k < 8 := by omega
        rw [nov22ReadBytesAt _ _ _ _ hk']
        simpa only [bytes, base, Nat.add_assoc] using hcanonical (8 * j + k) (by omega)
      have hword : boolCopyNativeWord s.heap pointer (index j) = littleEndianU64Decode bytes := by
        change littleEndianU64Decode
          (s.heap.readBytes (indexedPointer littleEndianU64Codec pointer (index j)).address.val.toNat 8) = _
        rw [he.1, haddr]
      rw [hword, nov22DecodedGroupBits bytes hbytes hbcanon]
      by_cases hb : bit < 8
      · simp only [hb, decide_true, Bool.true_and, List.getElem?_eq_getElem (show bit < bytes.length by omega),
          Option.getD_some, bits]
        rw [nov22ReadBytesAt _ _ _ _ hb, Nat.add_assoc]
      · simp only [hb, decide_false, Bool.false_and]
  have hstep (j : Nat) (hj : j < 8) (word : U64) (s : BoolCopyState) :
      (nov22PointerWordStep pointer (int (j : Int)) (index j, word)).run s =
        (read j >>= fun group => pure (.yield
          (index (j + 1), or_int word (shl_Int group (int ((8 * j : Nat) : Int)))))).run s := by
    have hnext : index j + int 1 = index (j + 1) := by
      simpa only [index, Nat.add_assoc, Int.natCast_one] using nov22NatAdd (start + 1 + j) 1
    have hshift : shl_Int (int (j : Int)) (int 3) = int ((8 * j : Nat) : Int) := by
      apply Subtype.ext
      change (shl_Int (int (j : Int)) (int 3)).val = _
      rw [nov22LeftThreeVal, packedInt_val j (by omega)]
      change wrapInt .i64 ((j : Int) * 8) = wrapInt .i64 ((8 * j : Nat) : Int)
      congr 1
      omega
    simp only [nov22PointerWordStep, read, pack, bind_assoc, pure_bind, hnext, hshift]
  obtain ⟨word, after, hrun, he, hword⟩ :=
    nov22PackWordRun read bits (nov22PointerWordStep pointer) (start + 1) 0 8 8
      (by decide) (by decide) before (by simpa only [Nat.zero_add] using hread)
      (by simpa only [Nat.zero_add] using hstep)
  have hrange := nov22ZeroBasedIndices 8 (by decide) (by decide)
  change intRange (int 0) (int 7) = _ at hrange
  refine ⟨word, after, ?_, he, ?_⟩
  · rw [hrange]
    simpa only [Nat.add_assoc, Nat.zero_add] using hrun
  · intro bit hb
    rw [_root_.JuliaLean.Derived.Topic9.Group5.sp_bit_value, hword bit hb]
    have window : bit < 8 * 8 := hb
    simp only [Nat.zero_add, Nat.zero_le, true_and, window, decide_true, Bool.true_and]
    change (if (before.heap.readByte (base + bit)).val == 1 then 1 else 0) = _
    rcases hcanonical bit hb with hz | ho
    · simp [base, hz]
    · simp [base, ho]

private def nov22ScalarBlockStep {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (_ : I64) (r : I64 × I64) :
    BoolCopyM (ForInStep (I64 × I64)) := do
  let result ← forIn (intRange (int 0) (int 63)) (r.2, u64 0) (nov22ScalarWordStep src)
  boolCopyWriteChunk dst r.1 result.2
  pure (.yield (r.1 + int 1, result.1))

private def nov22PointerBlockStep (dst : BoolCopyArray U64 1) (pointer : Ptr U64)
    (_ : I64) (r : I64 × I64) : BoolCopyM (ForInStep (I64 × I64)) := do
  let result ← forIn (intRange (int 0) (int 7)) (r.2, u64 0) (nov22PointerWordStep pointer)
  boolCopyWriteChunk dst r.1 result.2
  pure (.yield (r.1 + int 1, result.1))

private theorem nov22RangeSlice {old current : ByteHeap} {base total offset width : Nat}
    (h : old.validRange base total) (hs : offset + width ≤ total)
    (he : current.validByte = old.validByte) : current.validRange (base + offset) width := by
  refine ⟨by have hb := h.1; omega, ?_⟩
  intro k hk
  rw [he, Nat.add_assoc]
  exact h.2 (offset + k) (by omega)

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22WholeReadStore {N : Nat} (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool N)
    (before state : BoolCopyState) (first start words copied : Nat) (sourceNext : I64)
    (context : nov22WholeContext dst src before first start words) (hcopied : copied < words)
    (hstate : nov22TransferState before (boolCopyStoredBase dst)
      (boolCopyDimensionProduct dst).toNat first (boolCopyStoredBase src + start) words copied state)
    (reader : BoolCopyM (I64 × U64))
    (hreader : ∃ word middle,
      reader.run state = (.ok (sourceNext, word), middle) ∧ nov22ReadEffects state middle ∧
      ∀ bit, bit < 64 → (word.val / (2 : Int) ^ bit) % 2 =
        (state.heap.readByte (boolCopyStoredBase src + start + 64 * copied + bit)).val) :
    ∃ after,
      (reader >>= fun result =>
        boolCopyWriteChunk dst (int ((first + copied + 1 : Nat) : Int)) result.2 >>= fun _ =>
          pure (ForInStep.yield (int ((first + (copied + 1) + 1 : Nat) : Int), result.1))).run state =
        (.ok (.yield (int ((first + (copied + 1) + 1 : Nat) : Int), sourceNext)), after) ∧
      nov22TransferState before (boolCopyStoredBase dst)
        (boolCopyDimensionProduct dst).toNat first (boolCopyStoredBase src + start) words (copied + 1) after := by
  obtain ⟨word, middle, hread, ⟨hheap, events, hlog, hgood⟩, hword⟩ := hreader
  have hmiddle := nov22TransferStateRead hstate hheap events hlog hgood
  let index := int ((first + copied + 1 : Nat) : Int)
  have hfit := context.destinationFit
  have hspace := context.destinationSpace
  have hdnonneg := context.destinationHeader.2.2.2.1
  have hval : index.val = ((first + copied + 1 : Nat) : Int) := packedInt_val _ (by omega)
  have hi : 1 ≤ index.val ∧ index.val ≤ boolCopyDimensionProduct dst := by rw [hval]; omega
  have hlen : (boolCopyArrayLength dst).val = boolCopyDimensionProduct dst := by
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp dst.dimensions.length_eq
    simp only [boolCopyArrayLength, JuliaLean.base.essentials.prodDims, boolCopyDimensionProduct,
      hd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.mul_one]
    change wrapInt .i64 (d.val * 1) = d.val
    rw [Int.mul_one, JuliaLean.Proofs.base.int.wrapInt_val]
  have ha := nov22NativeChunkAddress dst context.destinationHeader index hi
  rw [hval, show (((first + copied + 1 : Nat) : Int) - 1).toNat = first + copied by omega] at ha
  obtain ⟨event, hsafe, hwrite⟩ := nov22SafeChunkStore dst index word middle (by rw [hlen]; exact hi)
    (by
      rw [ha, Nat.mul_add, ← Nat.add_assoc]
      exact nov22RangeSlice context.destinationValid (by omega) hmiddle.1)
  rw [ha] at hwrite
  refine ⟨_, ?_, nov22TransferStateStore word event hmiddle hsafe hcopied hfit hspace context.sourceSpace
    context.disjoint ?_⟩
  · change (reader >>= fun result => boolCopyWriteChunk dst index result.2 >>= _).run state = _
    rw [nov22FrameRunBind, hread]
    change (boolCopyWriteChunk dst index word >>= _).run middle = _
    rw [nov22FrameRunBind, hwrite]
    rfl
  · intro bit hb
    rw [hword bit hb, Nat.add_assoc]
    exact congrArg Subtype.val (hstate.2.2.2.1 (64 * copied + bit) (by omega))

private def nov22PartialChunk {N : Nat} (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool N)
    (index first last source : I64) (mask : U64) : BoolCopyM (I64 × U64) := do
  let part ← forIn (intRange first last) (source, u64 0) (nov22ScalarWordStep src)
  let old ← boolCopyReadChunk dst index
  let word := or_int (and_int old mask) (and_int part.2 (not_int mask))
  boolCopyWriteChunk dst index word
  pure (part.1, word)

private theorem nov22LaneBounds (base bit : Nat) (h : base ≤ bit ∧ bit < base + 64) :
    bit - base < 64 ∧ base + (bit - base) = bit := by omega

private theorem nov22LaneInterval (base bit offset count : Nat) (h : base ≤ bit) :
    (offset ≤ bit - base ∧ bit - base < offset + count) ↔
      (base + offset ≤ bit ∧ bit < base + offset + count) := by omega

private theorem nov22OutsideLane (chunk bit offset count : Nat) (fits : offset + count ≤ 64)
    (h : ¬ (64 * chunk ≤ bit ∧ bit < 64 * (chunk + 1))) :
    ¬ (64 * chunk + offset ≤ bit ∧ bit < 64 * chunk + offset + count) := by omega

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22MaskedStoreObservation (heap : ByteHeap) (base source chunk offset count bit : Nat)
    (old packed mask : U64) (fits : offset + count ≤ 64)
    (storeSpace : base + 8 * chunk + 8 ≤ 2 ^ 64) (readSpace : base + bit / 8 < 2 ^ 64)
    (oldBits : ∀ j, j < 64 → (old.val / (2 : Int) ^ j) % 2 = boolCopyPackedBit heap base (64 * chunk + j))
    (packedBits : ∀ j, j < 64 → (packed.val / (2 : Int) ^ j) % 2 =
      if offset ≤ j ∧ j < offset + count then (heap.readByte (source + (j - offset))).val else 0)
    (maskBits : ∀ j, j < 64 → packedBit mask j = !decide (offset ≤ j ∧ j < offset + count)) :
    boolCopyPackedBit (heap.writeBytes (base + 8 * chunk)
      (littleEndianU64Encode (or_int (and_int old mask) (and_int packed (not_int mask))))) base bit =
      if 64 * chunk + offset ≤ bit ∧ bit < 64 * chunk + offset + count then
        (heap.readByte (source + (bit - (64 * chunk + offset)))).val
      else boolCopyPackedBit heap base bit := by
  rw [nov22StoredChunkObservation heap base chunk bit _ storeSpace readSpace]
  by_cases inside : 64 * chunk ≤ bit ∧ bit < 64 * (chunk + 1)
  · let j := bit - 64 * chunk
    have hi : 64 * chunk ≤ bit ∧ bit < 64 * chunk + 64 := by
      simpa only [Nat.mul_succ] using inside
    obtain ⟨hj, glob⟩ := nov22LaneBounds (64 * chunk) bit hi
    simp only [if_pos inside]
    change ((or_int (and_int old mask) (and_int packed (not_int mask))).val / (2 : Int) ^ j) % 2 = _
    rw [_root_.JuliaLean.Derived.Topic9.Group5.sp_bit_value, nov22MergedChunkBit old packed mask j hj,
      maskBits j hj]
    by_cases lane : offset ≤ j ∧ j < offset + count
    · have selected := (nov22LaneInterval (64 * chunk) bit offset count inside.1).mp lane
      simp only [decide_eq_true lane, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [← _root_.JuliaLean.Derived.Topic9.Group5.sp_bit_value, packedBits j hj, if_pos lane,
        if_pos selected, show j - offset = bit - (64 * chunk + offset) from Nat.sub_sub _ _ _]
    · have outside := fun selected => lane
        ((nov22LaneInterval (64 * chunk) bit offset count inside.1).mpr selected)
      simp only [decide_eq_false lane, Bool.not_false, ite_true]
      rw [← _root_.JuliaLean.Derived.Topic9.Group5.sp_bit_value, oldBits j hj, if_neg outside, glob]
  · rw [if_neg inside, if_neg (nov22OutsideLane chunk bit offset count fits inside)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22PartialChunkRun {N : Nat}
    (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool N) (before : BoolCopyState)
    (chunk offset start count : Nat) (mask : U64)
    (destHeader : BoolCopyNativeHeader 8 dst) (srcHeader : BoolCopyNativeHeader 1 src)
    (hchunk : chunk < (boolCopyDimensionProduct dst).toNat)
    (positive : 0 < count) (fits : offset + count ≤ 64)
    (hsource : start + count ≤ (boolCopyDimensionProduct src).toNat)
    (hread : before.heap.validRange (boolCopyStoredBase src + start) count)
    (hwrite : before.heap.validRange (boolCopyStoredBase dst + 8 * chunk) 8)
    (hcanonical : ∀ k, k < count →
      let v := (before.heap.readByte (boolCopyStoredBase src + start + k)).val
      v = 0 ∨ v = 1)
    (hmask : ∀ k, k < 64 → packedBit mask k = !decide (offset ≤ k ∧ k < offset + count)) :
    let dstBase := boolCopyStoredBase dst
    let srcBase := boolCopyStoredBase src
    let index := int ((chunk + 1 : Nat) : Int)
    ∃ word after,
      (nov22PartialChunk dst src index (int (offset : Int))
        (int ((offset + count - 1 : Nat) : Int)) (int ((start + 1 : Nat) : Int)) mask).run before =
          (.ok (int ((start + 1 + count : Nat) : Int), word), after) ∧
      boolCopyWordValue after.heap (dstBase + 8 * chunk) = word.val ∧
      after.heap.validByte = before.heap.validByte ∧
      (∃ events, after.accesses = before.accesses ++ events ∧ ∀ event ∈ events, nov22GoodAccess event) ∧
      (∀ bit, bit < 64 * (boolCopyDimensionProduct dst).toNat →
        boolCopyPackedBit after.heap dstBase bit =
          if 64 * chunk + offset ≤ bit ∧ bit < 64 * chunk + offset + count then
            (before.heap.readByte (srcBase + start + (bit - (64 * chunk + offset)))).val
          else boolCopyPackedBit before.heap dstBase bit) ∧
      (∀ address, address < 2 ^ 64 →
        ¬ (dstBase + 8 * chunk ≤ address ∧ address < dstBase + 8 * chunk + 8) →
        after.heap.readByte address = before.heap.readByte address) := by
  dsimp only
  let base := boolCopyStoredBase dst
  let index := int ((chunk + 1 : Nat) : Int)
  have hmax : boolCopyDimensionProduct dst ≤ 9223372036854775807 := destHeader.2.2.2.2.1
  have hnonneg := destHeader.2.2.2.1
  have bound := destHeader.2.2.2.2.2
  change dst.reference.ptr_or_offset.val + 8 * boolCopyDimensionProduct dst ≤
    18446744073709551616 at bound
  have hspace : base + 8 * (boolCopyDimensionProduct dst).toNat ≤ 2 ^ 64 := by
    have haddr := dst.reference.ptr_or_offset.property.1
    change 0 ≤ dst.reference.ptr_or_offset.val at haddr
    change (dst.reference.ptr_or_offset.val.toNat + 8 * (boolCopyDimensionProduct dst).toNat ≤
      18446744073709551616)
    omega
  have indexBound : chunk + 1 ≤ 9223372036854775807 := by omega
  have indexVal : index.val = ((chunk + 1 : Nat) : Int) :=
    packedInt_val (chunk + 1) indexBound
  have storeSpace : base + 8 * chunk + 8 ≤ 2 ^ 64 := by omega
  have readSpace (bit : Nat) (h : bit < 64 * (boolCopyDimensionProduct dst).toNat) :
      base + bit / 8 < 2 ^ 64 := by omega
  have hindex : 1 ≤ index.val ∧ index.val ≤ boolCopyDimensionProduct dst := by
    rw [indexVal]
    omega
  have hlen : (boolCopyArrayLength dst).val = boolCopyDimensionProduct dst := by
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp dst.dimensions.length_eq
    simp only [boolCopyArrayLength, JuliaLean.base.essentials.prodDims, boolCopyDimensionProduct,
      hd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.mul_one]
    change wrapInt .i64 (d.val * 1) = d.val
    rw [Int.mul_one, JuliaLean.Proofs.base.int.wrapInt_val]
  have ha := nov22NativeChunkAddress dst destHeader index hindex
  have hoff : (index.val - 1).toNat = chunk := by
    rw [indexVal]
    omega
  rw [hoff] at ha
  obtain ⟨packed, packedState, hpack, hpeffects, hpacked⟩ :=
    nov22ScalarPrefixRun src start offset count positive fits before srcHeader hsource hread hcanonical
  obtain ⟨readState, hold, heffects⟩ :=
    nov22SafeChunkRead dst index packedState (by rw [hlen]; exact hindex)
      (by rw [ha, hpeffects.1]; exact hwrite)
  obtain ⟨hheap, events, hlog, hgood⟩ := nov22ReadEffectsTrans hpeffects heffects
  let old := littleEndianU64Decode (before.heap.readBytes (base + 8 * chunk) 8)
  have holdValue : boolCopyNativeWord packedState.heap (boolCopyDataPointer dst) index = old := by
    change littleEndianU64Decode (packedState.heap.readBytes
      (indexedPointer littleEndianU64Codec (boolCopyDataPointer dst) index).address.val.toNat 8) = old
    rw [ha, hpeffects.1]
  rw [holdValue] at hold
  let word := or_int (and_int old mask) (and_int packed (not_int mask))
  obtain ⟨event, hsafe, hstore⟩ :=
    nov22SafeChunkStore dst index word readState (by rw [hlen]; exact hindex)
      (by rw [ha, hheap]; exact hwrite)
  rw [ha, hheap] at hstore
  let after : BoolCopyState :=
    ⟨before.heap.writeBytes (base + 8 * chunk) (littleEndianU64Encode word),
      readState.accesses ++ [event]⟩
  refine ⟨word, after, ?_, nov22StoredWordSum _ _ _, nov22WriteBytesValid _ _ _,
    ⟨events ++ [event], ?_, ?_⟩, ?_, ?_⟩
  · change (_ >>= _ : BoolCopyM (I64 × U64)).run before = _
    rw [nov22FrameRunBindOk _ _ _ _ _ hpack]
    change (boolCopyReadChunk dst index >>= _ : BoolCopyM (I64 × U64)).run packedState = _
    rw [nov22FrameRunBindOk _ _ _ _ _ hold]
    change (boolCopyWriteChunk dst index word >>= _ : BoolCopyM (I64 × U64)).run readState = _
    rw [nov22FrameRunBindOk _ _ _ _ _ hstore]
    rfl
  · change readState.accesses ++ [event] = before.accesses ++ (events ++ [event])
    rw [hlog, List.append_assoc]
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hgood e he
    · rw [List.mem_singleton.mp he]
      exact hsafe
  · intro bit hbit
    apply nov22MaskedStoreObservation before.heap base (boolCopyStoredBase src + start)
      chunk offset count bit old packed mask fits storeSpace (readSpace bit hbit) _ hpacked hmask
    exact nov22ReadChunkObservation before.heap base chunk
  · intro address ht outside
    exact nov22WordStoreOutside before.heap _ address word storeSpace ht outside

private theorem nov22WholeSourceSlice {N : Nat} (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool N)
    (before state : BoolCopyState) (first start words copied : Nat)
    (context : nov22WholeContext dst src before first start words) (hcopied : copied < words)
    (hstate : nov22TransferState before (boolCopyStoredBase dst)
      (boolCopyDimensionProduct dst).toNat first (boolCopyStoredBase src + start) words copied state) :
    state.heap.validRange (boolCopyStoredBase src + start + 64 * copied) 64 ∧
      ∀ bit, bit < 64 →
        let v := (state.heap.readByte (boolCopyStoredBase src + start + 64 * copied + bit)).val
        v = 0 ∨ v = 1 := by
  refine ⟨nov22RangeSlice context.sourceValid (by omega) hstate.1, ?_⟩
  intro bit hb
  have hi : 64 * copied + bit < 64 * words := by omega
  rw [Nat.add_assoc, hstate.2.2.2.1 _ hi]
  exact context.canonical _ hi

private theorem nov22WholeScalarStep {N : Nat} (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool N)
    (before state : BoolCopyState) (first start words copied : Nat) (iteration : I64)
    (context : nov22WholeContext dst src before first start words) (hc : copied < words)
    (hstate : nov22TransferState before (boolCopyStoredBase dst)
      (boolCopyDimensionProduct dst).toNat first (boolCopyStoredBase src + start) words copied state) :
    ∃ after, (nov22ScalarBlockStep dst src iteration
      (int ((first + copied + 1 : Nat) : Int), int ((start + 64 * copied + 1 : Nat) : Int))).run state =
        (.ok (.yield (int ((first + (copied + 1) + 1 : Nat) : Int),
          int ((start + 64 * (copied + 1) + 1 : Nat) : Int))), after) ∧
      nov22TransferState before (boolCopyStoredBase dst)
        (boolCopyDimensionProduct dst).toNat first (boolCopyStoredBase src + start) words (copied + 1) after := by
  obtain ⟨hvalid, hcanonical⟩ := nov22WholeSourceSlice dst src before state first start words copied context hc hstate
  have hsrc := context.sourceFit
  have hreader := nov22ScalarWordRun src (start + 64 * copied) state context.sourceHeader (by omega)
    (by simpa only [Nat.add_assoc] using hvalid) (by simpa only [Nat.add_assoc] using hcanonical)
  rw [show start + 64 * copied + 65 = start + 64 * (copied + 1) + 1 by omega] at hreader
  simp only [← Nat.add_assoc] at hreader
  obtain ⟨after, hrun, hnext⟩ := nov22WholeReadStore dst src before state first start words copied _
    context hc hstate _ hreader
  refine ⟨after, ?_, hnext⟩
  unfold nov22ScalarBlockStep
  dsimp only
  rw [show int ((first + copied + 1 : Nat) : Int) + int 1 = _ from nov22NatAdd (first + copied + 1) 1,
    show first + copied + 1 + 1 = first + (copied + 1) + 1 by omega]
  exact hrun

private theorem nov22WholePointerStep {N : Nat} (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool N)
    (before state : BoolCopyState) (first start words copied : Nat) (iteration : I64)
    (pointer : Ptr U64) (hpointer : pointer.address.val.toNat = boolCopyStoredBase src + start)
    (context : nov22WholeContext dst src before first start words) (hc : copied < words)
    (hstate : nov22TransferState before (boolCopyStoredBase dst)
      (boolCopyDimensionProduct dst).toNat first (boolCopyStoredBase src + start) words copied state) :
    ∃ after, (nov22PointerBlockStep dst pointer iteration
      (int ((first + copied + 1 : Nat) : Int), int ((8 * copied + 1 : Nat) : Int))).run state =
        (.ok (.yield (int ((first + (copied + 1) + 1 : Nat) : Int),
          int ((8 * (copied + 1) + 1 : Nat) : Int))), after) ∧
      nov22TransferState before (boolCopyStoredBase dst)
        (boolCopyDimensionProduct dst).toNat first (boolCopyStoredBase src + start) words (copied + 1) after := by
  obtain ⟨hvalid, hcanonical⟩ := nov22WholeSourceSlice dst src before state first start words copied context hc hstate
  have hspace := context.sourceSpace
  have hlimit := context.indexLimit
  have hbase : pointer.address.val.toNat + 8 * (8 * copied) = boolCopyStoredBase src + start + 64 * copied := by
    exact (congrArg (fun n => n + 8 * (8 * copied)) hpointer).trans (by rw [← Nat.mul_assoc])
  have hreader := nov22PointerWordRun pointer (8 * copied) state (by rw [hpointer]; omega)
    (by omega) (by rwa [hbase]) (by rwa [hbase])
  rw [hbase, show 8 * copied + 9 = 8 * (copied + 1) + 1 by omega] at hreader
  obtain ⟨after, hrun, hnext⟩ := nov22WholeReadStore dst src before state first start words copied _
    context hc hstate _ hreader
  refine ⟨after, ?_, hnext⟩
  unfold nov22PointerBlockStep
  dsimp only
  rw [show int ((first + copied + 1 : Nat) : Int) + int 1 = _ from nov22NatAdd (first + copied + 1) 1,
    show first + copied + 1 + 1 = first + (copied + 1) + 1 by omega]
  exact hrun

private theorem nov22WholeRange (dst : BoolCopyArray U64 1)
    (before state : BoolCopyState) (first sourceBase words copied count width origin : Nat)
    (step : I64 → (I64 × I64) → BoolCopyM (ForInStep (I64 × I64)))
    (hfit : copied + count ≤ words)
    (hstate : nov22TransferState before (boolCopyStoredBase dst)
      (boolCopyDimensionProduct dst).toNat first sourceBase words copied state)
    (hstep : ∀ j, j < words → ∀ s,
      nov22TransferState before (boolCopyStoredBase dst)
        (boolCopyDimensionProduct dst).toNat first sourceBase words j s →
      ∃ after, (step (int ((j + 1 : Nat) : Int))
        (int ((first + j + 1 : Nat) : Int), int ((origin + width * j + 1 : Nat) : Int))).run s =
        (.ok (.yield (int ((first + (j + 1) + 1 : Nat) : Int),
          int ((origin + width * (j + 1) + 1 : Nat) : Int))), after) ∧
        nov22TransferState before (boolCopyStoredBase dst)
          (boolCopyDimensionProduct dst).toNat first sourceBase words (j + 1) after) :
    ∃ after, (forIn ((List.range' copied count).map (fun j => int ((j + 1 : Nat) : Int)))
      (int ((first + copied + 1 : Nat) : Int), int ((origin + width * copied + 1 : Nat) : Int)) step).run state =
      (.ok (int ((first + (copied + count) + 1 : Nat) : Int),
        int ((origin + width * (copied + count) + 1 : Nat) : Int)), after) ∧
      nov22TransferState before (boolCopyStoredBase dst)
        (boolCopyDimensionProduct dst).toNat first sourceBase words (copied + count) after := by
  let r (j : Nat) := (int ((first + j + 1 : Nat) : Int), int ((origin + width * j + 1 : Nat) : Int))
  let inv (j : Nat) (register : I64 × I64) s := register = r j ∧
    nov22TransferState before (boolCopyStoredBase dst)
      (boolCopyDimensionProduct dst).toNat first sourceBase words j s
  obtain ⟨final, after, hrun, hfin⟩ :=
    nov22ForInProgress (fun j => int ((j + 1 : Nat) : Int)) inv step words copied count hfit
      (r copied) state ⟨rfl, hstate⟩ (by
        intro j hj register s hin
        obtain ⟨he, hh⟩ := hin
        subst register
        obtain ⟨after, hrun, hnext⟩ := hstep j hj s hh
        exact ⟨r (j + 1), after, hrun, rfl, hnext⟩)
  refine ⟨after, ?_, hfin.2⟩
  rw [hfin.1] at hrun
  exact hrun

private theorem nov22ScalarBlockCount {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (index : I64) (r : I64 × I64) :
    nov22ValuePost (nov22CountStep (fun s : I64 × I64 => s.1.val) r)
      (nov22ScalarBlockStep dst src index r) := by
  let post := nov22CountStep (fun s : I64 × I64 => s.1.val) r
  let next (result : I64 × U64) : BoolCopyM (ForInStep (I64 × I64)) :=
    boolCopyWriteChunk dst r.1 result.2 >>= fun _ => pure (.yield (r.1 + int 1, result.1))
  let action : BoolCopyM (I64 × U64) := forIn (intRange (int 0) (int 63)) (r.2, u64 0) (nov22ScalarWordStep src)
  change nov22ValuePost post (action >>= next)
  refine @nov22ValueBindAny (I64 × U64) (ForInStep (I64 × I64)) post action next ?_
  intro result
  refine @nov22ValueBindAny Unit (ForInStep (I64 × I64)) post
    (boolCopyWriteChunk dst r.1 result.2) (fun _ => pure (.yield (r.1 + int 1, result.1))) ?_
  intro _
  exact nov22ValuePure post (.yield (r.1 + int 1, result.1)) (nov22IncrementMod8 r.1)

private theorem nov22PointerBlockCount (dst : BoolCopyArray U64 1) (pointer : Ptr U64)
    (index : I64) (r : I64 × I64) :
    nov22ValuePost (nov22CountStep (fun s : I64 × I64 => s.1.val) r)
      (nov22PointerBlockStep dst pointer index r) := by
  let post := nov22CountStep (fun s : I64 × I64 => s.1.val) r
  let next (result : I64 × U64) : BoolCopyM (ForInStep (I64 × I64)) :=
    boolCopyWriteChunk dst r.1 result.2 >>= fun _ => pure (.yield (r.1 + int 1, result.1))
  let action : BoolCopyM (I64 × U64) := forIn (intRange (int 0) (int 7)) (r.2, u64 0) (nov22PointerWordStep pointer)
  change nov22ValuePost post (action >>= next)
  refine @nov22ValueBindAny (I64 × U64) (ForInStep (I64 × I64)) post action next ?_
  intro result
  refine @nov22ValueBindAny Unit (ForInStep (I64 × I64)) post
    (boolCopyWriteChunk dst r.1 result.2) (fun _ => pure (.yield (r.1 + int 1, result.1))) ?_
  intro _
  exact nov22ValuePure post (.yield (r.1 + int 1, result.1)) (nov22IncrementMod8 r.1)

private theorem nov22PointerForInCount (dst : BoolCopyArray U64 1) (ptr : Ptr U64)
    (indices : List I64) (initial : I64 × I64) :
    nov22ValuePost (fun result => result.1.val % 8 = (initial.1.val + (indices.length : Int)) % 8)
      (forIn indices initial (nov22PointerBlockStep dst ptr)) := by
  refine @nov22CountForIn I64 (I64 × I64) (fun r => r.1.val) indices initial
    (nov22PointerBlockStep dst ptr) ?_
  intro i r
  with_reducible exact nov22PointerBlockCount dst ptr i r

private theorem nov22ScalarForInCount {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (indices : List I64) (initial : I64 × I64) :
    nov22ValuePost (fun result => result.1.val % 8 = (initial.1.val + (indices.length : Int)) % 8)
      (forIn indices initial (nov22ScalarBlockStep dst src)) := by
  refine @nov22CountForIn I64 (I64 × I64) (fun r => r.1.val) indices initial
    (nov22ScalarBlockStep dst src) ?_
  intro i r
  with_reducible exact nov22ScalarBlockCount dst src i r

private def nov22AlignedPrefix {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (sourceStart firstChunk chunks eightChunks : I64) :
    BoolCopyM (I64 × I64) :=
  (if eightChunks > int 0 then do
      let pointer : Ptr U64 := convertPtrType (boolCopyPointer src sourceStart)
      let result ← forIn (intRange (int 1) eightChunks) (firstChunk, int 1)
        (nov22PointerBlockStep dst pointer)
      pure (result.1, sourceStart + shl_Int (result.2 - int 1) (int 3))
    else pure (firstChunk, sourceStart)) >>= fun first =>
    forIn (intRange (eightChunks + int 1) chunks) first (nov22ScalarBlockStep dst src)

private theorem nov22AlignedPrefixCount {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (sourceStart firstChunk chunks eightChunks : I64)
    (hbulk : ((intRange (int 1) eightChunks).length : Int) % 8 = 0)
    (hscalar : ((intRange (eightChunks + int 1) chunks).length : Int) % 8 = chunks.val % 8) :
    nov22ValuePost (fun result => result.1.val % 8 =
      (firstChunk.val + chunks.val) % 8)
      (nov22AlignedPrefix dst src sourceStart firstChunk chunks eightChunks) := by
  unfold nov22AlignedPrefix
  apply nov22ValueBind (fun result : I64 × I64 => result.1.val % 8 = firstChunk.val % 8)
  · by_cases hp : eightChunks > int 0
    · rw [if_pos hp]
      let pointer : Ptr U64 := convertPtrType (boolCopyPointer src sourceStart)
      let indices := intRange (int 1) eightChunks
      have hrun := nov22PointerForInCount dst pointer indices (firstChunk, int 1)
      refine nov22ValueBind _ (fun r : I64 × I64 => r.1.val % 8 = firstChunk.val % 8)
        (forIn indices (firstChunk, int 1) (nov22PointerBlockStep dst pointer))
        (fun r => pure (r.1, sourceStart + shl_Int (r.2 - int 1) (int 3))) hrun ?_
      intro result hresult
      change result.1.val % 8 = (firstChunk.val + (indices.length : Int)) % 8 at hresult
      exact nov22ValuePure _ (result.1, sourceStart + shl_Int (result.2 - int 1) (int 3)) (by
        change result.1.val % 8 = firstChunk.val % 8
        change (indices.length : Int) % 8 = 0 at hbulk
        omega)
    · rw [if_neg hp]
      exact nov22ValuePure _ _ rfl
  · intro result hresult
    let indices := intRange (eightChunks + int 1) chunks
    have hrun := nov22ScalarForInCount dst src indices result
    refine nov22ValueMono _ _ (forIn indices result (nov22ScalarBlockStep dst src)) hrun ?_
    intro final hfinal
    change final.1.val % 8 = (result.1.val + (indices.length : Int)) % 8 at hfinal
    change (indices.length : Int) % 8 = chunks.val % 8 at hscalar
    change result.1.val % 8 = firstChunk.val % 8 at hresult
    change final.1.val % 8 = (firstChunk.val + chunks.val) % 8
    omega

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22WholeIndices (first count : Nat) (hfit : first + count + 1 ≤ 9223372036854775807) :
    intRange (int ((first + 1 : Nat) : Int)) (int ((first + count : Nat) : Int)) =
      (List.range' first count).map (fun j => int ((j + 1 : Nat) : Int)) := by
  unfold intRange
  rw [packedInt_val (first + 1) (by omega), packedInt_val (first + count) (by omega),
    show (((first + count : Nat) : Int) - ((first + 1 : Nat) : Int) + 1).toNat = count by omega,
    List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro j _
  apply congrArg int
  simp only [Function.comp_apply, Int.natCast_add, Int.natCast_one]
  omega

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22WholePointerAdvance (start bulk : Nat) (hb : 64 * bulk ≤ 9223372036854775807) :
    int ((start + 1 : Nat) : Int) + shl_Int (int ((8 * bulk + 1 : Nat) : Int) - int 1) (int 3) =
      int ((start + 64 * bulk + 1 : Nat) : Int) := by
  have hi := packedInt_val (8 * bulk + 1) (by omega)
  have ho := nov22BoolOffsetVal (int ((8 * bulk + 1 : Nat) : Int)) (by rw [hi]; omega)
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 ((start + 1 : Nat) : Int) + (shl_Int _ (int 3)).val) = _
  rw [JuliaLean.Proofs.base.int.wrapInt_add_left]
  rw [nov22LeftThreeVal, ho, hi]
  have hv : wrapInt .i64 ((((8 * bulk + 1 : Nat) : Int) - 1) * 8) =
      ((64 * bulk : Nat) : Int) := by
    rw [wrapInt_of_inRange .i64 _ (by
      change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
      omega)]
    omega
  rw [hv]
  change wrapInt .i64 (((start + 1 : Nat) : Int) + ((64 * bulk : Nat) : Int)) =
    wrapInt .i64 ((start + 64 * bulk + 1 : Nat) : Int)
  exact congrArg (wrapInt .i64) (by simp only [Int.natCast_add]; omega)

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22WholePointerPrefix {N : Nat} (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool N)
    (before : BoolCopyState) (first start words bulk : Nat) (hb : bulk ≤ words)
    (context : nov22WholeContext dst src before first start words) :
    let sourceStart := int ((start + 1 : Nat) : Int)
    let pointer : Ptr U64 := convertPtrType (boolCopyPointer src sourceStart)
    ∃ middle,
      (if int (bulk : Int) > int 0 then do
        let r ← forIn (intRange (int 1) (int (bulk : Int))) (int ((first + 1 : Nat) : Int), int 1)
          (nov22PointerBlockStep dst pointer)
        pure (r.1, sourceStart + shl_Int (r.2 - int 1) (int 3))
      else pure (int ((first + 1 : Nat) : Int), sourceStart) : BoolCopyM (I64 × I64)).run before =
      (.ok (int ((first + bulk + 1 : Nat) : Int), int ((start + 64 * bulk + 1 : Nat) : Int)), middle) ∧
      nov22TransferState before (boolCopyStoredBase dst)
        (boolCopyDimensionProduct dst).toNat first (boolCopyStoredBase src + start) words bulk middle := by
  let sourceStart := int ((start + 1 : Nat) : Int)
  let pointer : Ptr U64 := convertPtrType (boolCopyPointer src sourceStart)
  have hw := context.indexLimit
  have hinitial := nov22TransferStateRefl before (boolCopyStoredBase dst)
    (boolCopyDimensionProduct dst).toNat first (boolCopyStoredBase src + start) words
  dsimp only
  by_cases hz : bulk = 0
  · rw [hz]
    simp only [Int.natCast_zero, if_neg (by decide : ¬ int 0 > int 0), Nat.mul_zero, Nat.add_zero]
    exact ⟨before, rfl, hinitial⟩
  · have hpos : int (bulk : Int) > int 0 := by
      change 0 < (int (bulk : Int)).val
      rw [packedInt_val bulk (by omega)]
      omega
    have hsource := context.sourceFit
    have hsval : sourceStart.val = ((start + 1 : Nat) : Int) := packedInt_val _ (by omega)
    have hp := nov22NativeCachedPointer src context.sourceHeader sourceStart (by rw [hsval]; omega)
    rw [hsval, show (((start + 1 : Nat) : Int) - 1).toNat = start by omega] at hp
    rw [if_pos hpos]
    have hrange := nov22WholeIndices 0 bulk (by omega)
    simp only [Nat.zero_add, Int.natCast_one] at hrange
    obtain ⟨middle, hrun, hstate⟩ := nov22WholeRange dst before before
      first (boolCopyStoredBase src + start) words 0 bulk 8 0
      (nov22PointerBlockStep dst pointer) (by omega) hinitial (fun j hj s hs => by
        simpa only [Nat.zero_add] using
          nov22WholePointerStep dst src before s first start words j _ pointer hp context hj hs)
    simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero, Int.natCast_one] at hrun hstate
    refine ⟨middle, ?_, hstate⟩
    change ((forIn (intRange (int 1) (int (bulk : Int))) (int ((first + 1 : Nat) : Int), int 1)
      (nov22PointerBlockStep dst pointer)) >>= fun r : I64 × I64 =>
        pure (r.1, sourceStart + shl_Int (r.2 - int 1) (int 3))).run before = _
    rw [hrange, nov22FrameRunBind, hrun]
    change (Except.ok (int ((first + bulk + 1 : Nat) : Int),
      sourceStart + shl_Int (int ((8 * bulk + 1 : Nat) : Int) - int 1) (int 3)), middle) = _
    exact congrArg (fun i => (Except.ok (int ((first + bulk + 1 : Nat) : Int), i), middle))
      (nov22WholePointerAdvance start bulk (by omega))

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22WholePrefixRun {N : Nat} (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool N)
    (before : BoolCopyState) (first start words : Nat) (context : nov22WholeContext dst src before first start words) :
    ∃ after,
      (nov22AlignedPrefix dst src (int ((start + 1 : Nat) : Int)) (int ((first + 1 : Nat) : Int))
        (int (words : Int)) (int ((8 * (words / 8) : Nat) : Int))).run before =
        (.ok (int ((first + words + 1 : Nat) : Int), int ((start + 64 * words + 1 : Nat) : Int)), after) ∧
      nov22TransferState before (boolCopyStoredBase dst)
        (boolCopyDimensionProduct dst).toNat first (boolCopyStoredBase src + start) words words after := by
  let bulk := 8 * (words / 8)
  have hb : bulk ≤ words := by dsimp [bulk]; omega
  have hw := context.indexLimit
  obtain ⟨middle, hrun, hstate⟩ := nov22WholePointerPrefix dst src before first start words bulk hb context
  obtain ⟨after, htail, hfinal⟩ := nov22WholeRange dst before middle
    first (boolCopyStoredBase src + start) words bulk (words - bulk) 64 start
    (nov22ScalarBlockStep dst src) (by omega) hstate (fun j hj s hs =>
      nov22WholeScalarStep dst src before s first start words j _ context hj hs)
  have htotal : bulk + (words - bulk) = words := by omega
  rw [htotal] at htail hfinal
  have hrange := nov22WholeIndices bulk (words - bulk) (by omega)
  rw [htotal] at hrange
  refine ⟨after, ?_, hfinal⟩
  unfold nov22AlignedPrefix
  change (_ >>= fun r => forIn (intRange (int (bulk : Int) + int 1) (int (words : Int))) r
    (nov22ScalarBlockStep dst src)).run before = _
  rw [nov22FrameRunBindOk _ _ _ _ _ hrun]
  change (forIn _ _ (nov22ScalarBlockStep dst src)).run middle = _
  rw [show int (bulk : Int) + int 1 = _ from nov22NatAdd bulk 1, hrange]
  exact htail

private def nov22AlignedTail {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (lastChunk lastBit : I64) (lastMask : U64)
    (r : I64 × I64) : BoolCopyM (Option U64) := do
  if r.1 ≤ lastChunk then
    if r.1 != lastChunk then throw (.assertion "bind != kd1")
    let result ← forIn (intRange (int 0) lastBit) (r.2, u64 0) (nov22ScalarWordStep src)
    let old ← boolCopyReadChunk dst lastChunk
    let word := or_int (and_int old lastMask) (and_int result.2 (not_int lastMask))
    boolCopyWriteChunk dst lastChunk word
    pure (some word)
  else pure none

private theorem nov22AlignedTailSkip {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (lastChunk lastBit : I64) (lastMask : U64)
    (r : I64 × I64) (h : ¬ r.1 ≤ lastChunk) (state : BoolCopyState) :
    (nov22AlignedTail dst src lastChunk lastBit lastMask r).run state = (.ok none, state) := by
  rw [nov22AlignedTail, if_neg h]
  rfl

private theorem nov22AlignedTailNone {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (lastChunk lastBit : I64) (lastMask : U64)
    (r : I64 × I64) (hne : r.1.val % 8 ≠ lastChunk.val % 8) :
    nov22ValuePost (fun returned => returned = none)
      (nov22AlignedTail dst src lastChunk lastBit lastMask r) := by
  have hne' : r.1 ≠ lastChunk := fun h => hne (congrArg (fun n : I64 => n.val % 8) h)
  unfold nov22AlignedTail
  by_cases hle : r.1 ≤ lastChunk
  · simp only [if_pos hle, bne_iff_ne, if_pos hne']
    intro before
    exact True.intro
  · simp only [if_neg hle]
    exact nov22ValuePure _ _ rfl

private theorem nov22SubAddCancel (left right : I64) :
    left - right + right = left := by
  apply Subtype.ext
  change wrapInt .i64 (wrapInt .i64 (left.val - right.val) + right.val) = left.val
  rw [JuliaLean.Proofs.base.int.wrapInt_add_left, Int.sub_add_cancel]
  exact wrapInt_of_inRange .i64 left.val left.property

private theorem nov22ByteReturnPair {A B : Type} (action : BoolCopyM (A × B)) :
    (do let p ← action; pure (p.1, p.2)) = action := by
  have h : (fun p : A × B => (pure (p.1, p.2) : BoolCopyM (A × B))) = pure := by
    funext p
    cases p
    rfl
  rw [h, bind_pure]

private theorem nov22IfBind {A B : Type} (p : Prop) [Decidable p]
    (yes no : BoolCopyM A) (next : A → BoolCopyM B) :
    ((if p then yes else no) >>= next) = (if p then (yes >>= next) else (no >>= next)) := by
  by_cases h : p <;> simp only [h, if_true, if_false]

private theorem nov22AlignedFactor {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (position sourceStart count : I64)
    (haligned : (getChunksId position).2 = int 0) :
    copyBoolChunks dst position src sourceStart count = (do
      let (firstChunk, firstBit) := getChunksId position
      let (lastChunk, lastBit) := getChunksId (position + count - int 1)
      let delta := lastChunk - firstChunk
      let full := u64Max
      let (_, lastMask, _) :=
        if delta == int 0 then
          let mask := or_int (not_int (shl_Int full firstBit))
            (shl_Int full (lastBit + int 1))
          (mask, mask, lastBit)
        else (not_int (shl_Int full firstBit),
          shl_Int full (lastBit + int 1), int 63)
      let chunks := div64 count
      let eightChunks := shl_Int (lshr_Int chunks (int 3)) (int 3)
      let r ← nov22AlignedPrefix dst src sourceStart firstChunk chunks eightChunks
      nov22AlignedTail dst src lastChunk lastBit lastMask r) := by
  have hfalse : ¬ (getChunksId position).2 > int 0 := by
    rw [haligned]
    decide
  simp only [copyBoolChunks, hfalse, ite_false, pure_bind, nov22SubAddCancel,
    nov22AlignedPrefix, nov22AlignedTail, nov22ScalarBlockStep,
    nov22PointerBlockStep, nov22ScalarWordStep, nov22PointerWordStep,
    nov22IfBind, bind_assoc, pure_bind, bind_pure, nov22ByteReturnPair]
  split <;> rfl

private theorem nov22AlignedRunFromPrefix (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool 1)
    (position count first chunks bulk last : I64) (result : I64 × I64) (before after : BoolCopyState)
    (halign : (getChunksId position).2 = int 0)
    (hfirst : (getChunksId position).1 = first)
    (hchunks : div64 count = chunks)
    (hbulk : shl_Int (lshr_Int chunks (int 3)) (int 3) = bulk)
    (hlast : (getChunksId (position + count - int 1)).1 = last)
    (hpassed : ¬ result.1 ≤ last)
    (hprefix : (nov22AlignedPrefix dst src (int 1) first chunks bulk).run before =
      (.ok result, after)) :
    (copyBoolChunks dst position src (int 1) count).run before = (.ok none, after) := by
  have hskip (lastBit : I64) (lastMask : U64) :
      (nov22AlignedTail dst src last lastBit lastMask result).run after =
        (.ok none, after) :=
    nov22AlignedTailSkip dst src last lastBit lastMask result hpassed after
  rw [nov22AlignedFactor dst src position (int 1) count halign]
  simp only [hfirst, hchunks, hbulk, hlast]
  rw [nov22FrameRunBindOk _ _ _ _ _ hprefix]
  exact hskip _ _

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22WholeCopyRun (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool 1)
    (before : BoolCopyState) (position count : I64)
    (hsafe : BoolCopySafeInput before dst position src (int 1) count)
    (halign : position.val % 64 = 1) (hcount : count.val % 64 = 0) (hsmall : count.val ≤ 4096) :
    ∃ after, (copyBoolChunks dst position src (int 1) count).run before = (.ok none, after) ∧
      nov22TransferState before (boolCopyStoredBase dst) (boolCopyDimensionProduct dst).toNat
        ((position.val - 1).toNat / 64) (boolCopyStoredBase src) (count.val.toNat / 64)
        (count.val.toNat / 64) after := by
  let first := (position.val - 1).toNat / 64
  let words := count.val.toNat / 64
  have hp := hsafe.2.2.1
  have hc := hsafe.2.2.2.2.1
  have he : position.val + count.val - 1 ≤ 9223372036854775807 := hsafe.2.2.2.2.2.1
  have hgeometry := nov22SafeAlignedGeometry position count hp hc he halign hcount
  have hfields := JuliaLean.Derived.Topic3.Group1.scalar_chunks_id position hp
  have hw : words ≤ 64 := by dsimp only [words]; omega
  have hf : first + words + 1 ≤ 9223372036854775807 := by
    dsimp only [first, words]
    omega
  have hfirst : (getChunksId position).1 = int ((first + 1 : Nat) : Int) := by
    apply Subtype.ext
    rw [hfields.1, packedInt_val (first + 1) (by omega)]
    dsimp only [first]
    omega
  have hchunks : div64 count = int (words : Int) := by
    apply Subtype.ext
    rw [metadata_scalar_div64_val, packedInt_val words (by omega)]
    dsimp only [words]
    omega
  have hbulk : shl_Int (lshr_Int (int (words : Int)) (int 3)) (int 3) =
      int ((8 * (words / 8) : Nat) : Int) := by
    apply Subtype.ext
    rw [nov22ClearThreeVal, packedInt_val words (by omega),
      packedInt_val (8 * (words / 8)) (by omega)]
    omega
  have hlast : ¬ int ((first + words + 1 : Nat) : Int) ≤ (getChunksId (position + count - int 1)).1 := by
    change ¬ (int ((first + words + 1 : Nat) : Int)).val ≤
      (getChunksId (position + count - int 1)).1.val
    rw [hgeometry.2.1, hfirst, hchunks, packedInt_val (first + words + 1) hf,
      packedInt_val (first + 1) (by omega), packedInt_val words (by omega)]
    omega
  obtain ⟨after, hprefix, hstate⟩ := nov22WholePrefixRun dst src before first 0 words
    (nov22WholeContextFromSafe dst src before position count hsafe halign hcount hsmall)
  simp only [Nat.zero_add, Nat.add_zero, Int.natCast_one] at hprefix hstate
  refine ⟨after, ?_, hstate⟩
  exact nov22AlignedRunFromPrefix dst src position count
    (int ((first + 1 : Nat) : Int)) (int (words : Int)) (int ((8 * (words / 8) : Nat) : Int))
    (getChunksId (position + count - int 1)).1
    (int ((first + words + 1 : Nat) : Int), int ((64 * words + 1 : Nat) : Int))
    before after hgeometry.1 hfirst hchunks hbulk rfl hlast hprefix

private theorem nov22DumpSignedBounds (x : Int) :
    -9223372036854775808 ≤ dumpBoolCacheSigned64 x ∧
      dumpBoolCacheSigned64 x ≤ 9223372036854775807 := by
  change -9223372036854775808 ≤
    (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 ∧
    (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 ≤ 9223372036854775807
  omega

private theorem nov22DumpStartVal (bind : I64) :
    (int (dumpBoolCacheStart bind)).val = dumpBoolCacheStart bind := by
  change wrapInt .i64 (dumpBoolCacheStart bind) = _
  exact wrapInt_of_inRange .i64 _ (nov22DumpSignedBounds _)

private theorem nov22DumpCountVal (dst : BoolCopyArray U64 1) (bind : I64) :
    (int (dumpBoolCacheCount dst bind)).val = dumpBoolCacheCount dst bind := by
  change wrapInt .i64 (dumpBoolCacheCount dst bind) = _
  apply wrapInt_of_inRange
  have h := nov22DumpSignedBounds (64 * (boolCopyDimensionProduct dst - bind.val + 1))
  change -9223372036854775808 ≤ dumpBoolCacheCount dst bind ∧
    dumpBoolCacheCount dst bind ≤ 9223372036854775807
  unfold dumpBoolCacheCount
  rw [Int.min_def]
  split <;> omega

theorem DumpBoolCacheSafeBitTransfer_proven : DumpBoolCacheSafeBitTransfer := by
  intro dst bind src before hsafe
  let position := int (dumpBoolCacheStart bind)
  let count := int (dumpBoolCacheCount dst bind)
  have hn : BoolCopySafeInput before dst position src (int 1) count := hsafe
  have hp : position.val = dumpBoolCacheStart bind := nov22DumpStartVal bind
  have hc : count.val = dumpBoolCacheCount dst bind := nov22DumpCountVal dst bind
  have ha : position.val % 64 = 1 := by
    change (int (dumpBoolCacheStart bind)).val % 64 = 1
    rw [← nov22CacheStartEq bind]
    exact nov22CachePositionMod64 bind
  have hm : count.val % 64 = 0 := by
    change (int (dumpBoolCacheCount dst bind)).val % 64 = 0
    rw [← nov22CacheCountEq dst bind]
    exact nov22CacheCountMod64 dst bind
  have hl : count.val ≤ 4096 := by rw [hc]; exact Int.min_le_left _ _
  obtain ⟨after, hrun, hstate⟩ := nov22WholeCopyRun dst src before position count hn ha hm hl
  have hcache : (dumpBoolCache dst bind src).run before = (.ok none, after) := by
    unfold dumpBoolCache
    rw [nov22CacheStartEq, nov22CacheCountEq]
    exact hrun
  let first := (position.val - 1).toNat / 64
  let words := count.val.toNat / 64
  have hpos := hn.2.2.1
  have hcount := hn.2.2.2.2.1
  have hfirst : (dumpBoolCacheStart bind - 1).toNat = 64 * first := by
    rw [← hp]
    dsimp only [first]
    omega
  have hnum : (dumpBoolCacheCount dst bind).toNat = 64 * words := by
    rw [← hc]
    dsimp only [words]
    omega
  have hsize : boolCopyWriteSize position count = 8 * words := by
    unfold boolCopyWriteSize boolCopyFirstWord boolCopyLastWord
    dsimp only [words]
    omega
  obtain ⟨hvalid, ⟨events, hlog, hgood⟩, hbits, hsource, hframe⟩ := hstate
  dsimp only
  rw [hcache]
  refine ⟨rfl, hvalid, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlog, List.take_append_length]
  · rw [hlog, List.drop_append_length]
    exact hgood
  · intro bit hbit
    rw [hfirst, hnum]
    simpa only [Nat.mul_add] using hbits bit hbit
  · intro offset hoffset
    rw [hnum] at hoffset
    exact hsource offset hoffset
  · intro address houtside
    change ¬ (boolCopyWriteStart dst position ≤ address.val.toNat ∧
      address.val.toNat < boolCopyWriteStart dst position + boolCopyWriteSize position count) at houtside
    rw [hsize] at houtside
    change ¬ (boolCopyStoredBase dst + 8 * first ≤ address.val.toNat ∧
      address.val.toNat < boolCopyStoredBase dst + 8 * first + 8 * words) at houtside
    have hb : address.val ≤ 18446744073709551615 := address.property.2
    apply hframe _ (by omega)
    omega

theorem DumpBoolCacheSafeBitTransferReasonable_proven : DumpBoolCacheSafeBitTransferReasonable :=
  DumpBoolCacheSafeBitTransferReasonable_weaken DumpBoolCacheSafeBitTransfer_proven


private theorem nov22AlignedCopyNone {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (position sourceStart count : I64)
    (hposition : position.val % 64 = 1) (hcount : count.val % 64 = 0) :
    nov22ValuePost (fun returned => returned = none)
      (copyBoolChunks dst position src sourceStart count) := by
  rw [nov22AlignedFactor dst src position sourceStart count (nov22AlignedChunk position hposition)]
  apply nov22ValueBind _ _ _ _
    (nov22AlignedPrefixCount dst src sourceStart (getChunksId position).1 (div64 count)
      (shl_Int (lshr_Int (div64 count) (int 3)) (int 3))
      (nov22BulkRangeMod8 (div64 count)) (nov22ScalarRangeMod8 (div64 count)))
  intro result hresult
  apply nov22AlignedTailNone
  have hend := nov22EndChunkMod8 position count hposition hcount
  change result.1.val % 8 = ((getChunksId position).1.val + (div64 count).val) % 8 at hresult
  change result.1.val % 8 ≠ (getChunksId (position + count - int 1)).1.val % 8
  rw [hresult, hend]
  omega

private theorem nov22CacheReturnContract (dst : BoolCopyArray U64 1) (bind : I64)
    (src : BoolCopyArray Bool 1) (before : BoolCopyState) :
    match ((dumpBoolCache dst bind src).run before).1 with
    | .ok returned => returned = none
    | .error _ => True := by
  have h := nov22AlignedCopyNone dst src
    (shl_Int (bind - int 1) (int 6) + int 1) (int 1)
    (boolCopyNativeMin bitCacheSize
      (shl_Int (boolCopyVectorLength dst - bind + int 1) (int 6)))
    (nov22CachePositionMod64 bind) (nov22CacheCountMod64 dst bind) before
  unfold dumpBoolCache
  generalize ((copyBoolChunks dst (shl_Int (bind - int 1) (int 6) + int 1) src (int 1)
    (boolCopyNativeMin bitCacheSize (shl_Int (boolCopyVectorLength dst - bind + int 1) (int 6)))).run before).1 = result at h ⊢
  cases result <;> exact h


theorem DumpBoolCacheSuccessfulReturn_proven : DumpBoolCacheSuccessfulReturn := nov22CacheReturnContract

theorem DumpBoolCacheSuccessfulReturnReasonable_proven : DumpBoolCacheSuccessfulReturnReasonable :=
  DumpBoolCacheSuccessfulReturnReasonable_weaken DumpBoolCacheSuccessfulReturn_proven

private def nov22ReturnPost (oldLength : Nat) (action : BoolCopyM (Option U64)) : Prop :=
  ∀ before, oldLength ≤ before.accesses.length →
    let result := action.run before
    match result.1 with
    | .ok (some word) =>
      ∃ event : BoolCopyAccess,
        (result.2.accesses.drop oldLength).getLast? = some event ∧
        event.kind = .chunkWrite ∧ event.width = 8 ∧
        boolCopyWordValue result.2.heap event.address.val.toNat = word.val
    | _ => True

private theorem nov22ReturnBind {A : Type} (oldLength : Nat) (action : BoolCopyM A)
    (next : A → BoolCopyM (Option U64))
    (ha : nov22FrameAction action) (hn : ∀ value, nov22ReturnPost oldLength (next value)) :
    nov22ReturnPost oldLength (action >>= next) := by
  intro before hbefore
  obtain ⟨_, events, hlog, _⟩ := (ha before).1
  simp only [nov22FrameRunBind]
  rcases hrun : action.run before with ⟨result, middle⟩
  rw [hrun] at hlog
  cases result with
  | error error => exact True.intro
  | ok value =>
    apply hn value middle
    change middle.accesses = before.accesses ++ events at hlog
    rw [hlog, List.length_append]
    omega

private theorem nov22ReturnNone (oldLength : Nat) :
    nov22ReturnPost oldLength (pure none) := fun _ _ => True.intro

private theorem nov22ReturnFinalStore (oldLength : Nat) (array : BoolCopyArray U64 1)
    (index : I64) (word : U64) :
    nov22ReturnPost oldLength (do boolCopyWriteChunk array index word; pure (some word)) := by
  intro before hbefore
  let address := (indexedPointer littleEndianU64Codec (boolCopyDataPointer array) index).address
  let event : BoolCopyAccess :=
    { kind := .chunkWrite, address, width := 8, index
      arrayLength := some (boolCopyArrayLength array)
      withinArray := decide (1 ≤ index.val ∧ index.val ≤ (boolCopyArrayLength array).val)
      validBytes := boolCopyByteRangeValid before.heap address 8
      canonicalBool := true }
  refine ⟨event, ?_, rfl, rfl, ?_⟩
  · change ((before.accesses ++ [event]).drop oldLength).getLast? = some event
    rw [List.drop_append_of_le_length hbefore]
    simp
  · exact nov22StoredWordSum before.heap address.val.toNat word

private theorem nov22ReturnScalarWord {N : Nat} (src : BoolCopyArray Bool N)
    (index : I64) (previous : I64 × U64) :
    nov22FrameAction (nov22ScalarWordStep src index previous) := by
  unfold nov22ScalarWordStep
  exact nov22FrameBind _ _ (nov22FrameReadBool _ _) (fun _ => nov22FramePure _)

private theorem nov22ReturnTail (oldLength : Nat) {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (lastChunk lastBit : I64) (lastMask : U64)
    (r : I64 × I64) :
    nov22ReturnPost oldLength (nov22AlignedTail dst src lastChunk lastBit lastMask r) := by
  unfold nov22AlignedTail
  by_cases hle : r.1 ≤ lastChunk
  · by_cases hne : r.1 ≠ lastChunk
    · simp only [if_pos hle, bne_iff_ne, if_pos hne]
      intro before hbefore
      exact True.intro
    · simp only [if_pos hle, bne_iff_ne, if_neg hne, pure_bind]
      apply nov22ReturnBind _ _ _ (nov22FrameForIn _ _ _ (nov22ReturnScalarWord src))
      intro result
      exact nov22ReturnBind _ _ _ (nov22FrameReadChunk _ _) (fun _ => nov22ReturnFinalStore _ _ _ _)
  · simp only [if_neg hle]
    exact nov22ReturnNone _

private def nov22CopyHead {N : Nat} (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool N)
    (firstChunk firstBit stopBit sourceStart : I64) (mask : U64) : BoolCopyM (I64 × I64) := do
  if firstBit > int 0 then
    let part ← forIn (intRange firstBit stopBit) (sourceStart, u64 0) (nov22ScalarWordStep src)
    let old ← boolCopyReadChunk dst firstChunk
    boolCopyWriteChunk dst firstChunk (or_int (and_int old mask) (and_int part.2 (not_int mask)))
    pure (firstChunk + int 1, part.1)
  else pure (firstChunk, sourceStart)

private theorem nov22FrameCopyHead {N : Nat} (dst : BoolCopyArray U64 1) (src : BoolCopyArray Bool N)
    (firstChunk firstBit stopBit sourceStart : I64) (mask : U64) :
    nov22FrameAction (nov22CopyHead dst src firstChunk firstBit stopBit sourceStart mask) := by
  unfold nov22CopyHead
  apply nov22FrameIf
  · apply nov22FrameBind _ _ (nov22FrameForIn _ _ _ (nov22ReturnScalarWord src))
    intro part
    apply nov22FrameBind _ _ (nov22FrameReadChunk _ _)
    intro old
    exact nov22FrameBind _ _ (nov22FrameWrite _ _ _) (fun _ => nov22FramePure _)
  · exact nov22FramePure _

private theorem nov22FrameScalarBlock {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (index : I64) (r : I64 × I64) :
    nov22FrameAction (nov22ScalarBlockStep dst src index r) := by
  unfold nov22ScalarBlockStep
  apply nov22FrameBind _ _ (nov22FrameForIn _ _ _ (nov22ReturnScalarWord src))
  intro part
  exact nov22FrameBind _ _ (nov22FrameWrite _ _ _) (fun _ => nov22FramePure _)

private theorem nov22FramePointerWord (pointer : Ptr U64) (i : I64) (r : I64 × U64) :
    nov22FrameAction (nov22PointerWordStep pointer i r) := by
  unfold nov22PointerWordStep
  exact nov22FrameBind _ _ (nov22FrameLoadWord _ _) (fun _ => nov22FramePure _)

private theorem nov22FramePointerBlock (dst : BoolCopyArray U64 1) (pointer : Ptr U64)
    (index : I64) (r : I64 × I64) :
    nov22FrameAction (nov22PointerBlockStep dst pointer index r) := by
  unfold nov22PointerBlockStep
  apply nov22FrameBind _ _ (nov22FrameForIn _ _ _ (nov22FramePointerWord pointer))
  intro part
  exact nov22FrameBind _ _ (nov22FrameWrite _ _ _) (fun _ => nov22FramePure _)

private theorem nov22FrameAlignedPrefix {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (sourceStart firstChunk chunks eightChunks : I64) :
    nov22FrameAction (nov22AlignedPrefix dst src sourceStart firstChunk chunks eightChunks) := by
  unfold nov22AlignedPrefix
  apply nov22FrameBind
  · apply nov22FrameIf
    · apply nov22FrameBind _ _ (nov22FrameForIn _ _ _ (nov22FramePointerBlock dst _))
      intro part
      exact nov22FramePure _
    · exact nov22FramePure _
  · intro first
    exact nov22FrameForIn _ _ _ (nov22FrameScalarBlock dst src)

private def nov22CopyBody {N : Nat} (dst : BoolCopyArray U64 1) (posD : I64)
    (src : BoolCopyArray Bool N) (posS count : I64) : BoolCopyM (Option U64) :=
  let (kd0, ld0) := getChunksId posD
  let (kd1, ld1) := getChunksId (posD + count - int 1)
  let (firstMask, lastMask, stopBit) :=
    if kd1 - kd0 == int 0 then
      let mask := or_int (not_int (shl_Int u64Max ld0)) (shl_Int u64Max (ld1 + int 1))
      (mask, mask, ld1)
    else (not_int (shl_Int u64Max ld0), shl_Int u64Max (ld1 + int 1), int 63)
  do
    let first ← nov22CopyHead dst src kd0 ld0 stopBit posS firstMask
    let chunks := div64 (count - first.2 + posS)
    let eightChunks := shl_Int (lshr_Int chunks (int 3)) (int 3)
    let last ← nov22AlignedPrefix dst src first.2 first.1 chunks eightChunks
    nov22AlignedTail dst src kd1 ld1 lastMask last

private def nov22Segment (before after : BoolCopyState)
    (dstBase dstWords srcStart first length : Nat) : Prop :=
  after.heap.validByte = before.heap.validByte ∧
  (∃ events, after.accesses = before.accesses ++ events ∧ ∀ e ∈ events, nov22GoodAccess e) ∧
  (∀ bit, bit < 64 * dstWords → boolCopyPackedBit after.heap dstBase bit =
    if first ≤ bit ∧ bit < first + length then
      (before.heap.readByte (srcStart + (bit - first))).val
    else boolCopyPackedBit before.heap dstBase bit)

private theorem nov22SegmentEmpty (s : BoolCopyState) (dst words src first : Nat) :
    nov22Segment s s dst words src first 0 := by
  refine ⟨rfl, ⟨[], (List.append_nil _).symm, by simp⟩, ?_⟩
  intro bit _
  rw [if_neg (by omega)]

private theorem nov22SegmentAppend {before mid after : BoolCopyState}
    {dstBase dstWords srcStart first left right : Nat}
    (hleft : nov22Segment before mid dstBase dstWords srcStart first left)
    (hright : nov22Segment mid after dstBase dstWords (srcStart + left) (first + left) right)
    (hsource : ∀ k, k < right →
      mid.heap.readByte (srcStart + left + k) = before.heap.readByte (srcStart + left + k)) :
    nov22Segment before after dstBase dstWords srcStart first (left + right) := by
  obtain ⟨hvl, ⟨es, hl, hgl⟩, bitsl⟩ := hleft
  obtain ⟨hvr, ⟨fs, hr, hgr⟩, bitsr⟩ := hright
  refine ⟨hvr.trans hvl, ⟨es ++ fs, ?_, ?_⟩, ?_⟩
  · rw [hr, hl, List.append_assoc]
  · intro e m
    exact (List.mem_append.mp m).elim (hgl e) (hgr e)
  · intro bit hb
    rw [bitsr bit hb]
    by_cases hi : first + left ≤ bit ∧ bit < first + left + right
    · have total : first ≤ bit ∧ bit < first + (left + right) := by omega
      have shift : srcStart + left + (bit - (first + left)) = srcStart + (bit - first) := by omega
      rw [if_pos hi, hsource _ (by omega), if_pos total, shift]
    · rw [if_neg hi, bitsl bit hb]
      have same : (first ≤ bit ∧ bit < first + left) ↔
          (first ≤ bit ∧ bit < first + (left + right)) := by omega
      simp only [same]

private def nov22WindowFrame (before after : BoolCopyState) (first last : Nat) : Prop :=
  ∀ addr, addr < 2 ^ 64 → ¬ (first ≤ addr ∧ addr < last) →
    after.heap.readByte addr = before.heap.readByte addr

private theorem nov22WindowFrame.trans {x y z : BoolCopyState} {lo hi : Nat}
    (hxy : nov22WindowFrame x y lo hi) (hyz : nov22WindowFrame y z lo hi) :
    nov22WindowFrame x z lo hi :=
  fun a ha outside => (hyz a ha outside).trans (hxy a ha outside)

private theorem nov22WindowFrame.extend {x y : BoolCopyState} {lo hi first last : Nat}
    (h : nov22WindowFrame x y first last) (lower : lo ≤ first) (upper : last ≤ hi) :
    nov22WindowFrame x y lo hi :=
  fun a ha outside => h a ha (fun inside => outside
    ⟨Nat.le_trans lower inside.1, Nat.lt_of_lt_of_le inside.2 upper⟩)

private theorem nov22WindowFrame.source {x y : BoolCopyState} {lo hi src count : Nat}
    (h : nov22WindowFrame x y lo hi) (space : src + count ≤ 2 ^ 64)
    (disjoint : hi ≤ src ∨ src + count ≤ lo) :
    ∀ k, k < count → y.heap.readByte (src + k) = x.heap.readByte (src + k) := by
  intro k hk
  apply h _ (by omega)
  rcases disjoint with left | right <;> omega

private theorem nov22CanonicalSlice {before current : BoolCopyState} {base total skip width : Nat}
    (canonical : ∀ k, k < total →
      (before.heap.readByte (base + k)).val = 0 ∨ (before.heap.readByte (base + k)).val = 1)
    (preserved : ∀ k, k < total → current.heap.readByte (base + k) = before.heap.readByte (base + k))
    (fits : skip + width ≤ total) :
    ∀ k, k < width →
      (current.heap.readByte (base + skip + k)).val = 0 ∨
      (current.heap.readByte (base + skip + k)).val = 1 := by
  intro k hk
  rw [Nat.add_assoc, preserved _ (by omega)]
  exact canonical _ (by omega)

private theorem nov22WholeSegment {before after : BoolCopyState}
    {base dstWords first source words : Nat}
    (h : nov22TransferState before base dstWords first source words words after) :
    nov22Segment before after base dstWords source (64 * first) (64 * words) ∧
    nov22WindowFrame before after (base + 8 * first) (base + 8 * (first + words)) := by
  obtain ⟨valid, events, value, _, outside⟩ := h
  refine ⟨⟨valid, events, ?_⟩, outside⟩
  simpa only [Nat.mul_add] using value

private theorem nov22WholeContextSlice {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (before current : BoolCopyState)
    (first last start total next skip words : Nat)
    (hd : BoolCopyNativeHeader 8 dst) (hs : BoolCopyNativeHeader 1 src)
    (fitDst : last + 1 ≤ (boolCopyDimensionProduct dst).toNat)
    (fitSrc : start + total ≤ (boolCopyDimensionProduct src).toNat)
    (hfirst : first ≤ next) (hlast : next + words ≤ last + 1)
    (hskip : skip + 64 * words ≤ total)
    (vd : before.heap.validRange (boolCopyStoredBase dst + 8 * first) (8 * (last + 1 - first)))
    (vs : before.heap.validRange (boolCopyStoredBase src + start) total)
    (canonical : ∀ k, k < total →
      (before.heap.readByte (boolCopyStoredBase src + start + k)).val = 0 ∨
      (before.heap.readByte (boolCopyStoredBase src + start + k)).val = 1)
    (disjoint : boolCopyStoredBase dst + 8 * (last + 1) ≤ boolCopyStoredBase src + start ∨
      boolCopyStoredBase src + start + total ≤ boolCopyStoredBase dst + 8 * first)
    (valid : current.heap.validByte = before.heap.validByte)
    (source : ∀ k, k < total →
      current.heap.readByte (boolCopyStoredBase src + start + k) =
        before.heap.readByte (boolCopyStoredBase src + start + k)) :
    nov22WholeContext dst src current next (start + skip) words := by
  have srcLimit : boolCopyDimensionProduct src ≤ 9223372036854775807 := hs.2.2.2.2.1
  have destSpace := hd.2.2.2.2.2
  change dst.reference.ptr_or_offset.val + 8 * boolCopyDimensionProduct dst ≤
    18446744073709551616 at destSpace
  have addr : 0 ≤ dst.reference.ptr_or_offset.val := dst.reference.ptr_or_offset.property.1
  have dn := hd.2.2.2.1
  have sn := hs.2.2.2.1
  have space := vs.1
  refine ⟨hd, hs, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold boolCopyStoredBase
    omega
  · rw [← Nat.add_assoc]
    omega
  · have dx : boolCopyStoredBase dst + 8 * next =
        boolCopyStoredBase dst + 8 * first + 8 * (next - first) := by omega
    rw [dx]
    exact nov22RangeSlice vd (by omega) valid
  · rw [← Nat.add_assoc]
    exact nov22RangeSlice vs hskip valid
  · simp only [← Nat.add_assoc]
    exact nov22CanonicalSlice canonical source hskip
  · rcases disjoint with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

private theorem nov22HeadFromPartial {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (chunk first last source next : I64) (mask word : U64)
    (before after : BoolCopyState) (positive : int 0 < first)
    (run : (nov22PartialChunk dst src chunk first last source mask).run before =
      (.ok (next, word), after)) :
    (nov22CopyHead dst src chunk first last source mask).run before =
      (.ok (chunk + int 1, next), after) := by
  unfold nov22CopyHead
  rw [if_pos positive]
  have eq : (do
      let part ← forIn (intRange first last) (source, u64 0) (nov22ScalarWordStep src)
      let old ← boolCopyReadChunk dst chunk
      boolCopyWriteChunk dst chunk (or_int (and_int old mask) (and_int part.2 (not_int mask)))
      pure (chunk + int 1, part.1) : BoolCopyM (I64 × I64)) =
      (nov22PartialChunk dst src chunk first last source mask >>= fun r =>
        pure (chunk + int 1, r.1)) := by
    simp only [nov22PartialChunk, bind_assoc, pure_bind]
  rw [eq, nov22FrameRunBind, run]
  rfl

private theorem nov22TailFromPartial {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (chunk last source next : I64) (mask word : U64)
    (before after : BoolCopyState)
    (run : (nov22PartialChunk dst src chunk (int 0) last source mask).run before =
      (.ok (next, word), after)) :
    (nov22AlignedTail dst src chunk last mask (chunk, source)).run before =
      (.ok (some word), after) := by
  unfold nov22AlignedTail
  have self : chunk ≤ chunk := Int.le_refl chunk.val
  simp only [Prod.fst, Prod.snd, if_pos self, ite_true, bne_self_eq_false, Bool.false_eq_true,
    ite_false, pure_bind]
  have eq : (do
      let part ← forIn (intRange (int 0) last) (source, u64 0) (nov22ScalarWordStep src)
      let old ← boolCopyReadChunk dst chunk
      let word := or_int (and_int old mask) (and_int part.2 (not_int mask))
      boolCopyWriteChunk dst chunk word
      pure (some word) : BoolCopyM (Option U64)) =
      (nov22PartialChunk dst src chunk (int 0) last source mask >>= fun r => pure (some r.2)) := by
    simp only [nov22PartialChunk, bind_assoc, pure_bind]
  rw [eq, nov22FrameRunBind, run]
  rfl

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22HeadSegment {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (before : BoolCopyState)
    (chunk lane start count : Nat) (stop : I64) (mask : U64)
    (hd : BoolCopyNativeHeader 8 dst) (hs : BoolCopyNativeHeader 1 src)
    (chunkFit : chunk < (boolCopyDimensionProduct dst).toNat)
    (fits : lane + count ≤ 64) (positive : lane ≠ 0 → 0 < count)
    (srcFit : start + count ≤ (boolCopyDimensionProduct src).toNat)
    (srcValid : before.heap.validRange (boolCopyStoredBase src + start) count)
    (dstValid : before.heap.validRange (boolCopyStoredBase dst + 8 * chunk) 8)
    (canonical : ∀ k, k < count →
      (before.heap.readByte (boolCopyStoredBase src + start + k)).val = 0 ∨
      (before.heap.readByte (boolCopyStoredBase src + start + k)).val = 1)
    (empty : lane = 0 → count = 0)
    (stopEq : lane ≠ 0 → stop = int ((lane + count - 1 : Nat) : Int))
    (maskBits : lane ≠ 0 → ∀ k, k < 64 → packedBit mask k = !decide (lane ≤ k ∧ k < lane + count)) :
    let next := if lane = 0 then chunk else chunk + 1
    ∃ after, (nov22CopyHead dst src (int ((chunk + 1 : Nat) : Int)) (int (lane : Int)) stop
        (int ((start + 1 : Nat) : Int)) mask).run before =
        (.ok (int ((next + 1 : Nat) : Int), int ((start + count + 1 : Nat) : Int)), after) ∧
      nov22Segment before after (boolCopyStoredBase dst) (boolCopyDimensionProduct dst).toNat
        (boolCopyStoredBase src + start) (64 * chunk + lane) count ∧
      nov22WindowFrame before after (boolCopyStoredBase dst + 8 * chunk)
        (boolCopyStoredBase dst + 8 * chunk + 8) := by
  dsimp only
  by_cases hz : lane = 0
  · rw [hz, empty hz, if_pos rfl]
    simp only [Int.natCast_zero, Nat.add_zero, nov22CopyHead,
      if_neg (by decide : ¬ int 0 > int 0)]
    exact ⟨before, rfl, nov22SegmentEmpty _ _ _ _ _, fun _ _ _ => rfl⟩
  · have hp : int 0 < int (lane : Int) := by
      change 0 < (int (lane : Int)).val
      rw [packedInt_val lane (by omega)]
      omega
    obtain ⟨word, after, run, _, valid, events, value, frame⟩ :=
      nov22PartialChunkRun dst src before chunk lane start count mask hd hs
        chunkFit (positive hz) fits srcFit srcValid dstValid canonical (maskBits hz)
    have hrun := nov22HeadFromPartial dst src _ _ _ _ _ _ word before after hp run
    refine ⟨after, ?_, ⟨valid, events, ?_⟩, frame⟩
    · have advance : int ((chunk + 1 : Nat) : Int) + int 1 = int ((chunk + 1 + 1 : Nat) : Int) :=
        nov22NatAdd (chunk + 1) 1
      rw [if_neg hz, stopEq hz, hrun, advance]
      rw [show start + 1 + count = start + count + 1 by omega]
    · simpa only [Nat.add_assoc] using value

private theorem nov22CopyBody_eq {N : Nat} (dst : BoolCopyArray U64 1) (posD : I64)
    (src : BoolCopyArray Bool N) (posS count : I64) :
    copyBoolChunks dst posD src posS count = nov22CopyBody dst posD src posS count := by
  simp only [copyBoolChunks, nov22CopyBody, nov22CopyHead, nov22AlignedPrefix, nov22AlignedTail,
    nov22ScalarBlockStep, nov22PointerBlockStep, nov22ScalarWordStep, nov22PointerWordStep,
    nov22IfBind, bind_assoc, pure_bind, bind_pure, nov22ByteReturnPair]
  split <;> rfl

private theorem nov22RunThroughPrefix {N : Nat} (dst : BoolCopyArray U64 1)
    (src : BoolCopyArray Bool N) (posD posS count first last lane endBit stop : I64)
    (frontMask lastMask : U64) (same : Prop) [Decidable same]
    (before middle after : BoolCopyState) (head whole : I64 × I64) (words bulk : I64)
    (firstChunk : getChunksId posD = (first, lane))
    (lastChunk : getChunksId (posD + count - int 1) = (last, endBit))
    (sameWord : (last - first == int 0) = decide same)
    (masks :
      let low := not_int (shl_Int u64Max lane)
      let high := shl_Int u64Max (endBit + int 1)
      (if same then (or_int low high, or_int low high, endBit) else (low, high, int 63)) =
        (frontMask, lastMask, stop))
    (headRun : (nov22CopyHead dst src first lane stop posS frontMask).run before = (.ok head, middle))
    (chunkCount : div64 (count - head.2 + posS) = words)
    (bulkEq : shl_Int (lshr_Int words (int 3)) (int 3) = bulk)
    (wholeRun : (nov22AlignedPrefix dst src head.2 head.1 words bulk).run middle = (.ok whole, after)) :
    (copyBoolChunks dst posD src posS count).run before =
      (nov22AlignedTail dst src last endBit lastMask whole).run after := by
  rw [nov22CopyBody_eq]
  unfold nov22CopyBody
  rw [firstChunk, lastChunk]
  change ((do
    let low := not_int (shl_Int u64Max lane)
    let high := shl_Int u64Max (endBit + int 1)
    let m := if (last - first == int 0) then (or_int low high, or_int low high, endBit)
      else (low, high, int 63)
    let r ← nov22CopyHead dst src first lane m.2.2 posS m.1
    let nc := div64 (count - r.2 + posS)
    let r ← nov22AlignedPrefix dst src r.2 r.1 nc (shl_Int (lshr_Int nc (int 3)) (int 3))
    nov22AlignedTail dst src last endBit m.2.1 r : BoolCopyM (Option U64))).run before = _
  rw [sameWord]
  simp only [decide_eq_true_eq]
  rw [masks, nov22FrameRunBind, headRun]
  simp only [Prod.fst, Prod.snd, chunkCount, bulkEq]
  rw [nov22FrameRunBind, wholeRun]

open JuliaLean.Derived.Topic2.Group4 in
private theorem nov22ZeroOr (word : U64) : or_int (u64 0) word = word := by
  apply packedBit_ext
  intro k hk
  rw [packedBit_or, packedBit_zero]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
open JuliaLean.Derived.Topic2.Group4 in
theorem BoolCopySafeBitTransfer_proven : BoolCopySafeBitTransfer := by
  intro N dst posD src posS count before safe
  obtain ⟨hd, hs, dpos, spos, positive, dlimit, dbound, sbound, vd, vs, canonical, disjoint⟩ := safe
  change posD.val + count.val - 1 ≤ 9223372036854775807 at dlimit
  have srcNative : boolCopyDimensionProduct src ≤ 9223372036854775807 := hs.2.2.2.2.1
  have dstNonneg := hd.2.2.2.1
  have srcNonneg := hs.2.2.2.1
  let d := (posD.val - 1).toNat
  let s := (posS.val - 1).toNat
  let n := count.val.toNat
  let first := d / 64
  let last := (d + n - 1) / 64
  let lane := d % 64
  let endLane := (d + n - 1) % 64
  let head := if lane = 0 then 0 else min n (64 - lane)
  let next := if lane = 0 then first else first + 1
  let words := (n - head) / 64
  let tail := (n - head) % 64
  let base := boolCopyStoredBase dst
  let source := boolCopyStoredBase src + s
  change before.heap.validRange source n at vs
  change (∀ k : Nat, k < n →
    (before.heap.readByte (source + k)).val = 0 ∨
    (before.heap.readByte (source + k)).val = 1) at canonical
  let lo := base + 8 * first
  let hi := base + 8 * (last + 1)
  have npos : 0 < n := by dsimp only [n]; omega
  have posDEq : posD = int ((d + 1 : Nat) : Int) := by
    apply Subtype.ext
    have hv := packedInt_val (d + 1) (by dsimp only [d]; omega)
    rw [hv]
    dsimp only [d]
    omega
  have posSEq : posS = int ((s + 1 : Nat) : Int) := by
    apply Subtype.ext
    have hv := packedInt_val (s + 1) (by dsimp only [s]; omega)
    rw [hv]
    dsimp only [s]
    omega
  have destLim : d + n ≤ 9223372036854775807 := by dsimp only [d, n]; omega
  have sourceFit : s + n ≤ (boolCopyDimensionProduct src).toNat := by dsimp only [s, n]; omega
  have lastFit : last + 1 ≤ (boolCopyDimensionProduct dst).toNat := by
    dsimp only [last, d, n]
    omega
  have firstChunk : getChunksId posD = (int ((first + 1 : Nat) : Int), int (lane : Int)) := by
    rw [posDEq]
    exact nov22NativeChunkIndices d (by omega)
  have lastChunk : getChunksId (posD + count - int 1) =
      (int ((last + 1 : Nat) : Int), int (endLane : Int)) := by
    rw [nov22NativeEnd posD count dpos positive dlimit]
    change getChunksId (int ((d + n : Nat) : Int)) = _
    rw [show d + n = d + n - 1 + 1 by omega]
    exact nov22NativeChunkIndices (d + n - 1) (by omega)
  have lastEq : boolCopyLastWord posD count = last := by
    unfold boolCopyLastWord
    dsimp only [last, d, n]
    omega
  have sizeEq : boolCopyWriteSize posD count = 8 * (last + 1 - first) := by
    unfold boolCopyWriteSize
    rw [lastEq]
    change 8 * (last - first + 1) = _
    have order : first ≤ last := (nov22HeadGeometry d n npos).1
    omega
  have trailing : BoolCopyHasTrailingWord posD count ↔ 0 < tail := by
    unfold BoolCopyHasTrailingWord
    rw [lastEq]
    have eq : posD.val + count.val - 1 = ((d + n : Nat) : Int) := by
      dsimp only [d, n]; omega
    rw [eq]
    have laneEq : (posD.val - 1) % 64 = (lane : Int) := by dsimp only [lane, d]; omega
    rw [laneEq]
    change ((d + n : Nat) : Int) % ((64 : Nat) : Int) ≠ 0 ∧
      ((lane : Int) = 0 ∨ first < last) ↔ 0 < tail
    rw [Int.ofNat_mod_ofNat]
    have modEq : (((d + n) % 64 : Nat) : Int) ≠ 0 ↔ (d + n) % 64 ≠ 0 :=
      not_congr Int.ofNat_eq_zero
    rw [modEq, Int.ofNat_eq_zero]
    exact (nov22HasTail d n npos).symm
  have geo : head + 64 * words + tail = n ∧
      (head < n → 64 * next = d + head) ∧ next + words ≤ last + 1 ∧
      (tail = 0 → next + words = last + 1) ∧
      (0 < tail → next + words = last ∧ endLane + 1 = tail) :=
    nov22SegmentGeometry d n npos
  have headGeo : first ≤ last ∧ lane + head ≤ 64 ∧ head ≤ n ∧
      (lane ≠ 0 → 0 < head ∧ (first = last → lane + head - 1 = endLane) ∧
        (first ≠ last → lane + head = 64)) := nov22HeadGeometry d n npos
  have srcSpace : source + n ≤ 2 ^ 64 := vs.1
  have dstWindow : before.heap.validRange lo (8 * (last + 1 - first)) := by
    rw [sizeEq] at vd
    exact vd
  have apart : hi ≤ source ∨ source + n ≤ lo := by
    rw [sizeEq] at disjoint
    change lo + 8 * (last + 1 - first) ≤ source ∨ source + n ≤ lo at disjoint
    have order := headGeo.1
    dsimp only [lo, hi] at disjoint ⊢
    omega
  have dstSlice (current : BoolCopyState) (chunk : Nat) (hl : first ≤ chunk) (hu : chunk ≤ last)
      (valid : current.heap.validByte = before.heap.validByte) :
      current.heap.validRange (base + 8 * chunk) 8 := by
    have adr : base + 8 * chunk = lo + 8 * (chunk - first) := by dsimp only [lo]; omega
    rw [adr]
    exact nov22RangeSlice dstWindow (by omega) valid
  let firstNative := int ((first + 1 : Nat) : Int)
  let lastNative := int ((last + 1 : Nat) : Int)
  let laneNative := int (lane : Int)
  let endNative := int (endLane : Int)
  have firstBound : first + 1 ≤ 9223372036854775807 := by dsimp only [first]; omega
  have lastBound : last + 1 ≤ 9223372036854775807 := by dsimp only [last]; omega
  have sameWord : (lastNative - firstNative == int 0) = decide (first = last) :=
    nov22SameChunk first last firstBound lastBound
  let high := shl_Int u64Max (endNative + int 1)
  let low := not_int (shl_Int u64Max laneNative)
  let frontMask := if first = last then or_int low high else low
  let stop := if first = last then endNative else int 63
  have hend : endNative + int 1 = int ((endLane + 1 : Nat) : Int) := nov22NatAdd endLane 1
  have hstop (hn : lane ≠ 0) : stop = int ((lane + head - 1 : Nat) : Int) := by
    dsimp only [stop, endNative]
    obtain ⟨_, same, diff⟩ := headGeo.2.2.2 hn
    split
    · rename_i eq
      rw [same eq]
    · rename_i ne
      rw [diff ne] <;> rfl
  have hmask (hn : lane ≠ 0) (k : Nat) (hk : k < 64) :
      packedBit frontMask k = !decide (lane ≤ k ∧ k < lane + head) := by
    unfold frontMask low high laneNative
    rw [hend]
    obtain ⟨hp, same, diff⟩ := headGeo.2.2.2 hn
    by_cases eq : first = last
    · rw [if_pos eq, show endLane + 1 = lane + head by have hh := same eq; omega]
      exact nov22SingleKeepMask lane head k headGeo.2.1 hk
    · rw [if_neg eq, diff eq]
      exact nov22LowKeepMask lane k (by dsimp only [lane]; omega) hk
  have headRead : before.heap.validRange source head := by
    simpa only [Nat.add_zero] using nov22RangeSlice vs (offset := 0) (by have h := headGeo.2.2.1; omega) rfl
  obtain ⟨afterHead, headRun, headEffect, headFrame⟩ :=
    nov22HeadSegment dst src before first lane s head stop frontMask hd hs (by have ho := headGeo.1; omega)
      headGeo.2.1 (fun h => (headGeo.2.2.2 h).1)
      (by have hb := headGeo.2.2.1; omega) headRead (dstSlice before first (Nat.le_refl _) headGeo.1 rfl)
      (fun k hk => canonical k (by have hb := headGeo.2.2.1; omega)) (by intro h; simp only [head, h, ite_true])
      hstop hmask
  have headEffect' : nov22Segment before afterHead base (boolCopyDimensionProduct dst).toNat source d head := by
    have eql : 64 * first + lane = d := by dsimp only [first, lane]; omega
    simpa only [eql] using headEffect
  have headWindow : nov22WindowFrame before afterHead lo hi :=
    nov22WindowFrame.extend headFrame (Nat.le_refl _) (by have h := headGeo.1; dsimp only [hi]; omega)
  have headSource := nov22WindowFrame.source headWindow srcSpace apart
  have nextLo : first ≤ next := by dsimp only [next]; split <;> omega
  have wholeCtx := nov22WholeContextSlice dst src before afterHead first last s n next head words hd hs
    lastFit sourceFit nextLo geo.2.2.1 (by have h := geo.1; omega) dstWindow vs canonical apart headEffect'.1 headSource
  obtain ⟨afterWhole, wholeRun, wholeEffect⟩ := nov22WholePrefixRun dst src afterHead next (s + head) words wholeCtx
  obtain ⟨wholeSegment, wholeFrame⟩ := nov22WholeSegment wholeEffect
  have wholeSegment' : nov22Segment afterHead afterWhole base (boolCopyDimensionProduct dst).toNat
      (source + head) (d + head) (64 * words) := by
    by_cases h : head < n
    · rw [show source + head = boolCopyStoredBase src + (s + head) by simp only [source, Nat.add_assoc],
        ← geo.2.1 h]
      exact wholeSegment
    · have zero : 64 * words = 0 := by have eq := geo.1; omega
      obtain ⟨valid, events, bits⟩ := wholeSegment
      refine ⟨valid, events, ?_⟩
      intro i hi'
      rw [bits i hi', zero, if_neg (by omega), if_neg (by omega)]
  have wholeWindow : nov22WindowFrame afterHead afterWhole lo hi :=
    nov22WindowFrame.extend wholeFrame (by dsimp only [lo]; omega)
      (by have h := geo.2.2.1; dsimp only [hi]; omega)
  have prefixWindow := nov22WindowFrame.trans headWindow wholeWindow
  have prefixEffect := nov22SegmentAppend headEffect' wholeSegment'
    (fun k hk => by rw [Nat.add_assoc]; exact headSource _ (by have eq := geo.1; omega))
  have prefixSource := nov22WindowFrame.source prefixWindow srcSpace apart
  have chunkCount : div64 (count - int ((s + head + 1 : Nat) : Int) + posS) = int (words : Int) :=
    nov22RemainingChunks count posS s head posSEq headGeo.2.2.1 (by omega)
  have bulkEq : shl_Int (lshr_Int (int (words : Int)) (int 3)) (int 3) =
      int ((8 * (words / 8) : Nat) : Int) := by
    have hlim : words ≤ 9223372036854775807 := by have h := geo.1; omega
    apply Subtype.ext
    rw [nov22ClearThreeVal, packedInt_val words hlim, packedInt_val (8 * (words / 8)) (by omega)]
    omega
  have action : (copyBoolChunks dst posD src posS count).run before =
      (nov22AlignedTail dst src lastNative endNative
        (if first = last then frontMask else high)
        (int ((next + words + 1 : Nat) : Int), int ((s + head + 64 * words + 1 : Nat) : Int))).run afterWhole := by
    have shaped : (if first = last then (or_int low high, or_int low high, endNative)
        else (low, high, int 63)) = (frontMask, if first = last then frontMask else high, stop) := by
      by_cases h : first = last <;> simp only [frontMask, stop, h, ite_true, ite_false]
    have hrun : (nov22CopyHead dst src firstNative laneNative stop posS frontMask).run before =
        (.ok (int ((next + 1 : Nat) : Int), int ((s + head + 1 : Nat) : Int)), afterHead) := by
      rw [posSEq]
      exact headRun
    exact nov22RunThroughPrefix dst src posD posS count firstNative lastNative laneNative endNative
      stop frontMask _ (first = last) before afterHead afterWhole _ _ _ _
      firstChunk lastChunk sameWord shaped hrun chunkCount bulkEq wholeRun
  have finish {after : BoolCopyState} {returned : Option U64}
      (run : (copyBoolChunks dst posD src posS count).run before = (.ok returned, after))
      (ret : BoolCopySafeReturn dst posD count after returned)
      (effect : nov22Segment before after base (boolCopyDimensionProduct dst).toNat source d n)
      (frame : nov22WindowFrame before after lo hi) :
      let result := (copyBoolChunks dst posD src posS count).run before
      match result.1 with
      | .error _ => False
      | .ok returned =>
        BoolCopySafeReturn dst posD count result.2 returned ∧
        result.2.heap.validByte = before.heap.validByte ∧
        result.2.accesses.take before.accesses.length = before.accesses ∧
        (∀ e ∈ result.2.accesses.drop before.accesses.length, nov22GoodAccess e) ∧
        (∀ bit, bit < 64 * (boolCopyDimensionProduct dst).toNat →
          boolCopyPackedBit result.2.heap base bit =
            if d ≤ bit ∧ bit < d + n then (before.heap.readByte (source + (bit - d))).val
            else boolCopyPackedBit before.heap base bit) ∧
        (∀ k, k < n → result.2.heap.readByte (source + k) = before.heap.readByte (source + k)) ∧
        (∀ addr : U64, ¬ (boolCopyWriteStart dst posD ≤ addr.val.toNat ∧
          addr.val.toNat < boolCopyWriteStart dst posD + boolCopyWriteSize posD count) →
          result.2.heap.readByte addr.val.toNat = before.heap.readByte addr.val.toNat) := by
    obtain ⟨valid, ⟨events, log, good⟩, bits⟩ := effect
    dsimp only
    rw [run]
    refine ⟨ret, valid, ?_, ?_, bits, nov22WindowFrame.source frame srcSpace apart, ?_⟩
    · rw [log, List.take_append_length]
    · rw [log, List.drop_append_length]
      exact good
    · intro addr outside
      apply frame
      · have hb : addr.val ≤ 18446744073709551615 := addr.property.2
        omega
      · have order := headGeo.1
        rw [sizeEq] at outside
        change ¬ (lo ≤ addr.val.toNat ∧ addr.val.toNat < lo + 8 * (last + 1 - first)) at outside
        dsimp only [lo, hi] at outside ⊢
        omega
  by_cases empty : tail = 0
  · have hl := geo.2.2.2.1 empty
    have skip : ¬ int ((next + words + 1 : Nat) : Int) ≤ lastNative := by
      change ¬ (int ((next + words + 1 : Nat) : Int)).val ≤ lastNative.val
      have hlast : last + 2 ≤ 9223372036854775807 := by dsimp only [last]; omega
      rw [packedInt_val (next + words + 1) (by omega), packedInt_val (last + 1) (by omega)]
      omega
    have run := nov22AlignedTailSkip dst src lastNative endNative
      (if first = last then frontMask else high)
      (int ((next + words + 1 : Nat) : Int), int ((s + head + 64 * words + 1 : Nat) : Int))
      skip afterWhole
    have total : head + 64 * words = n := by have eq := geo.1; omega
    exact finish (action.trans run) (fun h => by have p := trailing.mp h; omega)
      (total ▸ prefixEffect) prefixWindow
  · have tailpos : 0 < tail := by omega
    have tailGeo := geo.2.2.2.2 tailpos
    let done := head + 64 * words
    have doneEq : done + tail = n := geo.1
    have align : 64 * last = d + done := by
      have h := geo.2.1 (by dsimp only [done] at doneEq; omega)
      dsimp only [done]
      omega
    have distinct : first ≠ last ∨ lane = 0 := by
      have e := (nov22HasTail d n npos).mp tailpos
      rcases e.2 with h | h
      · exact Or.inr h
      · exact Or.inl (by omega)
    have tailMask : (if first = last then frontMask else high) = high := by
      by_cases same : first = last
      · have zero := distinct.resolve_left (fun h => h same)
        have zh : low = u64 0 := by rw [show low = not_int (shl_Int u64Max (int 0)) by simp only [low, laneNative, zero, Int.natCast_zero]]; decide
        simp only [same, ite_true, frontMask, zh]
        exact nov22ZeroOr high
      · rw [if_neg same]
    have tailRead : afterWhole.heap.validRange (boolCopyStoredBase src + (s + done)) tail := by
      rw [← Nat.add_assoc]
      exact nov22RangeSlice vs (by omega) prefixEffect.1
    obtain ⟨word, after, run, stored, valid, events, bits, frame⟩ :=
      nov22PartialChunkRun dst src afterWhole last 0 (s + done) tail high hd hs (by omega)
        tailpos (by dsimp only [tail]; omega) (by omega) tailRead
        (dstSlice afterWhole last headGeo.1 (Nat.le_refl _) prefixEffect.1)
        (by
          simpa only [source, Nat.add_assoc] using
            (nov22CanonicalSlice (base := source) (skip := done) (width := tail)
              canonical prefixSource (by omega : done + tail ≤ n)))
        (by intro k hk; dsimp only [high]; rw [hend, tailGeo.2]
            simpa only [Nat.zero_add] using nov22HighKeepMask tail k (by dsimp only [tail]; omega) hk)
    have tailRun := nov22TailFromPartial dst src lastNative endNative (int ((s + done + 1 : Nat) : Int)) _ high word
      afterWhole after (by
        simpa only [lastNative, endNative, Int.natCast_zero, Nat.zero_add,
          show tail - 1 = endLane by omega] using run)
    have tailEffect : nov22Segment afterWhole after base (boolCopyDimensionProduct dst).toNat
        (source + done) (d + done) tail := by
      refine ⟨valid, events, ?_⟩
      simpa only [Nat.add_zero, ← Nat.add_assoc, align] using bits
    have effect := nov22SegmentAppend prefixEffect tailEffect
      (fun k hk => by rw [Nat.add_assoc]; exact prefixSource _ (by omega))
    have tailWindow : nov22WindowFrame afterWhole after lo hi :=
      nov22WindowFrame.extend frame (by dsimp only [lo]; omega) (by dsimp only [hi]; omega)
    have fullRun := action.trans (show _ = (.ok (some word), after) by
      rw [tailMask, tailGeo.1]
      simpa only [done, Nat.add_assoc] using tailRun)
    have ret : BoolCopySafeReturn dst posD count after (some word) := by
      refine ⟨trailing.mpr tailpos, ?_⟩
      rw [lastEq]
      exact stored.symm
    exact finish fullRun ret (doneEq ▸ effect) (nov22WindowFrame.trans prefixWindow tailWindow)

theorem BoolCopySafeBitTransferReasonable_proven : BoolCopySafeBitTransferReasonable :=
  BoolCopySafeBitTransferReasonable_weaken BoolCopySafeBitTransfer_proven

private theorem nov22ReturnComplete (oldLength : Nat) {N : Nat}
    (dst : BoolCopyArray U64 1) (posD : I64) (src : BoolCopyArray Bool N) (posS count : I64) :
    nov22ReturnPost oldLength (copyBoolChunks dst posD src posS count) := by
  rw [nov22CopyBody_eq]
  unfold nov22CopyBody
  apply nov22ReturnBind _ _ _ (nov22FrameCopyHead _ _ _ _ _ _ _)
  intro first
  exact nov22ReturnBind _ _ _ (nov22FrameAlignedPrefix _ _ _ _ _ _)
    (fun last => nov22ReturnTail _ _ _ _ _ _ last)

theorem BoolCopyReturnedWordStored_proven : BoolCopyReturnedWordStored :=
  fun _ dst posD src posS count before =>
    nov22ReturnComplete before.accesses.length dst posD src posS count before (Nat.le_refl _)

theorem BoolCopyReturnedWordStoredReasonable_proven : BoolCopyReturnedWordStoredReasonable :=
  BoolCopyReturnedWordStoredReasonable_weaken BoolCopyReturnedWordStored_proven

end Models2Group11


def entriesCopyto7 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-bool-copy-frame",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["copy_to_bitarray_chunks!(Bc::Vector{UInt64}, pos_d::Int, C::Array{Bool}, pos_s::Int, numbits::Int)"],
    statement := "Every instrumented signed-input execution preserves validity metadata, its prior access log, and every byte outside actual destination stores; only the source AssertionError is reported. Unchecked access failures remain explicit obligations.",
    source := "base/bitarray.jl:274-337,454-470; base/pointer.jl:92-104,131-151; doc/src/devdocs/ub.md:39-64",
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyAllInputsFrameReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyAllInputsFrameReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyAllInputsFrameReasonable_proven,
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyAllInputsFrame,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyAllInputsFrame_proven },
  { id := "bitarray-bool-copy-transfer",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["copy_to_bitarray_chunks!(Bc::Vector{UInt64}, pos_d::Int, C::Array{Bool}, pos_s::Int, numbits::Int)"],
    statement := "For every safe native positive-count call, the destination interval equals the original Bool sequence, other bits and bytes remain unchanged, access obligations hold, and the exact UInt64-or-nothing return follows independent interval geometry.",
    source := "base/bitarray.jl:274-337,454-470; base/pointer.jl:92-104,131-151; doc/src/devdocs/ub.md:39-64",
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopySafeBitTransferReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopySafeBitTransferReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopySafeBitTransferReasonable_proven,
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopySafeBitTransfer,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopySafeBitTransfer_proven },
  { id := "bitarray-bool-copy-return",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["copy_to_bitarray_chunks!(Bc::Vector{UInt64}, pos_d::Int, C::Array{Bool}, pos_s::Int, numbits::Int)"],
    statement := "For all signed positions/counts and shared byte heaps, any returned UInt64 equals the actual last stored destination word, observed independently as a base-256 byte sum.",
    source := "base/bitarray.jl:274-337,454-470; base/pointer.jl:92-104,131-151; doc/src/devdocs/ub.md:39-64",
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyReturnedWordStoredReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyReturnedWordStoredReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyReturnedWordStoredReasonable_proven,
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyReturnedWordStored,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyReturnedWordStored_proven },
  { id := "bitarray-bool-copy-zero",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["copy_to_bitarray_chunks!(Bc::Vector{UInt64}, pos_d::Int, C::Array{Bool}, pos_s::Int, numbits::Int)"],
    statement := "At every positive word-aligned destination, zero bits returns nothing without reading any header, source element, or destination element and leaves all state unchanged, regardless of source rank or offset.",
    source := "base/bitarray.jl:274-337,454-470; base/pointer.jl:92-104,131-151; doc/src/devdocs/ub.md:39-64",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyZeroAlignedNoAccess,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.BoolCopyZeroAlignedNoAccess_proven },
  { id := "bitarray-dump-cache-frame",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["dumpbitcache(Bc::Vector{UInt64}, bind::Int, C::Vector{Bool})"],
    statement := "For every signed bind and raw heap, only bytes named by actual chunk stores may change; validity and prior access events are preserved, and only the delegated source assertion may report an error.",
    source := "base/bitarray.jl:342-348,274-337; base/essentials.jl:1296; base/promotion.jl:677",
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheAllInputsFrameReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheAllInputsFrameReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheAllInputsFrameReasonable_proven,
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheAllInputsFrame,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheAllInputsFrame_proven },
  { id := "bitarray-dump-cache-transfer",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["dumpbitcache(Bc::Vector{UInt64}, bind::Int, C::Vector{Bool})"],
    statement := "Whenever the interval selected by native wrapping is a safe positive copy, exactly the cache prefix is copied into it, other bits and bytes are preserved, and the wrapper returns nothing. Capacity is counted in bits.",
    source := "base/bitarray.jl:342-348,274-337; base/essentials.jl:1296; base/promotion.jl:677",
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheSafeBitTransferReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheSafeBitTransferReasonable_weaken,
    status := .proven,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheSafeBitTransferReasonable_proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheSafeBitTransfer,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheSafeBitTransfer_proven },
  { id := "bitarray-dump-cache-return",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["dumpbitcache(Bc::Vector{UInt64}, bind::Int, C::Vector{Bool})"],
    statement := "Every successful cache dump returns nothing for all native bind values, including wrapping and negative capacities; the source-mirrored model retains the delegated UInt64-or-nothing type and assertion paths.",
    source := "base/bitarray.jl:342-348,274-337; base/essentials.jl:1296; base/promotion.jl:677",
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheSuccessfulReturnReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheSuccessfulReturnReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheSuccessfulReturnReasonable_proven,
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheSuccessfulReturn,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheSuccessfulReturn_proven },
  { id := "bitarray-dump-cache-zero",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["dumpbitcache(Bc::Vector{UInt64}, bind::Int, C::Vector{Bool})"],
    statement := "A selected zero count with a positive wrapped destination position returns nothing with the entire state unchanged and without source or destination accesses.",
    source := "base/bitarray.jl:342-348,274-337; base/essentials.jl:1296; base/promotion.jl:677",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheZeroNoAccess,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models2Group11.DumpBoolCacheZeroNoAccess_proven }
]
namespace Models1Group15

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

def CopytoNonoverlappingValuesReasonable : Prop :=
  ∀ (N M : Nat) (dest : BitArray N) (src : BitArray M) (s : MutableMemory U64),
    ArrayInput dest → ArrayInput src → HeapInput s →
    ConsistentPackedArray s dest → ConsistentPackedArray s src →
    DisjointChunkWindows s dest.chunks src.chunks →
    let result := (JuliaLean.base.bitarray.Models1Group15.copyto dest src).run s
    if src.len.val > dest.len.val then result.1 = .error .bounds ∧ result.2 = s
    else result.1 = .ok dest ∧ DestinationFrame s result.2 dest.chunks ∧
      ConsistentPackedArray result.2 dest ∧
      result.2.contents src.chunks = s.contents src.chunks ∧
      (∀ i : Nat, i < dest.len.val.toNat →
        PackedBitValue result.2 dest i =
          if i < src.len.val.toNat then PackedBitValue s src i else PackedBitValue s dest i)

theorem CopytoNonoverlappingValuesReasonable_weaken : CopytoNonoverlappingValues → CopytoNonoverlappingValuesReasonable := by
  intro h N M dest src s _ _ _
  apply h N M dest src s

theorem CopytoNonoverlappingValuesReasonable_proven : CopytoNonoverlappingValuesReasonable :=
  CopytoNonoverlappingValuesReasonable_weaken CopyPushHelpers.copyto_nonoverlapping_values

end Models1Group15
def entriesCopyto8 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-copyto-frame", juliaFile := "base/bitarray.jl",
    juliaFns := ["copyto!(dest::BitArray, src::BitArray)"],
    statement := "For every heap and pair of BitArrays, a too-long source raises BoundsError before heap access, successful return preserves the destination header, and every run preserves heap metadata and cells outside the valid physical destination chunk window, including failures and overlapping aliases.",
    source := "base/bitarray.jl:429-447; base/abstractarray.jl:1043-1051 (error-order and mutation-frame invariant)", status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.CopytoBoundsAndGlobalFrame, thm := some ``JuliaLean.Derived.Topic9.Group5.Models1G15CopytoFrame_proven,
    notes := "No exact chunk-count, padding, source-validity or nonaliasing premise is imposed on this global contract. The physical frame only needs the destination vector's actual valid-window invariant." },
  { id := "bitarray-copyto-same-chunks", juliaFile := "base/bitarray.jl",
    juliaFns := ["copyto!(dest::BitArray, src::BitArray)"],
    statement := "When source and destination use the same valid chunk vector, copyto! leaves the entire heap unchanged even if logical lengths or ranks differ; readable storage ensures successful return when the source-length check passes.",
    source := "base/bitarray.jl:429-447 (same-chunk alias invariant)", status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.CopytoSameChunksUnchanged, thm := some ``JuliaLean.Derived.Topic9.Group5.Models1G15CopytoSameChunks_proven,
    notes := "Allows alias-resized logical/physical length mismatches and unassigned cells; the latter may stop reading but cannot induce a mutation. Does not generalize to distinct overlapping array headers." },
  { id := "bitarray-copyto-values", juliaFile := "base/bitarray.jl",
    juliaFns := ["copyto!(dest::BitArray, src::BitArray)"],
    statement := "For self-consistent machine-sized packed arrays with disjoint physical windows, copyto! copies the complete source into the destination prefix, preserves remaining destination values, source storage and padding, and returns the destination; a too-long source errors before mutation.",
    source := "base/bitarray.jl:429-447; base/abstractarray.jl:1043-1051; base/Base_compiler.jl:222-225 (documented alias warning)", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.CopytoNonoverlappingValuesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.CopytoNonoverlappingValuesReasonable_weaken,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.CopytoNonoverlappingValues,
    thm := some ``JuliaLean.Proofs.base.bitarray.CopyPushHelpers.copyto_nonoverlapping_values,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.CopytoNonoverlappingValuesReasonable_proven },
  { id := "bitarray-copy-offset-preflight", juliaFile := "base/bitarray.jl",
    juliaFns := ["copyto!(dest::BitArray, doffs::Integer, src::Union{BitArray,Array}, soffs::Integer, n::Integer) (native Int packed-source specialization)"],
    statement := "Native-offset packed copying returns immediately for zero count, rejects negative count before offsets, and rejects nonpositive offsets before heap access; each such outcome preserves the heap. Later successes or failures preserve the physical destination frame.",
    source := "base/bitarray.jl:454-464; base/array.jl:282-287 (ordered error and zero-count invariant)", status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.PackedOffsetsEarlyErrors, thm := some ``JuliaLean.Derived.Topic9.Group5.Models1G15CopyOffsetPreflight_proven,
    notes := "Useful partial result only; covers all heaps and native offset values, including invalid chunk handles. Generic Integer conversions and Array sources remain blocked." },
  { id := "bitarray-copy-offset-values", juliaFile := "base/bitarray.jl",
    juliaFns := ["unsafe_copyto!(dest::BitArray, doffs::Integer, src::Union{BitArray,Array}, soffs::Integer, n::Integer) (native Int packed-source specialization)", "_copyto_int! (packed-source specialization)", "copyto! with native offsets and packed source"],
    statement := "Native-offset packed copies use the requested mathematical intervals, copy snapshot values into the destination slice and preserve all other destination bits and padding, for disjoint windows and same-chunk overlap. Invalid checked intervals error without mutation; unsafe copying is specified on the valid-interval domain.",
    source := "base/bitarray.jl:135-141,189-233,449-464; base/array.jl:265-287", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.PackedOffsetsValuesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.PackedOffsetsValuesReasonable_weaken,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.PackedOffsetsValues,
    thm := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.PackedOffsetsValues_proven,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.PackedOffsetsValuesReasonable_proven,
    notes := "Useful partial result only. Lengths are machine-sized and chunk windows are concrete; same-vector overlap is included, distinct overlapping headers are not assigned undocumented snapshot semantics. Generic Integer conversions and Array sources remain blocked." }
]
namespace Models1Group15

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray.Part1Reasonable
open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int
open JuliaLean.base.bitarray JuliaLean.Proofs.base.bitarray
open JuliaLean.base.bitarray.Models1Group15
open JuliaLean.Proofs.base.bitarray.Part1Reasonable

def AppendPrependEarlyErrorsAndFrameReasonable : Prop :=
  ∀ (runtime : AllocationData) (target items : Ref 1) (B I : BitVector)
    (state : ObjectState),
    RuntimeInput runtime → ReferenceInput target → ReferenceInput items →
    ArrayInput B → ArrayInput I → ObjectInput state → ObjectContains state target B → ObjectContains state items I →
    ∀ result ∈ [
      (JuliaLean.base.bitarray.Models1Group15.append runtime target items).run state,
      (JuliaLean.base.bitarray.Models1Group15.prepend runtime target items).run state],
      let sum := B.len.val + I.len.val
      VectorMutationFrame state result.2 target B (int sum) ∧
      (if I.len.val = 0 then result.1 = .ok target ∧ result.2 = state
       else if sum < IntTy.min .i64 ∨ IntTy.max .i64 < sum then
         result.1 = .error .overflow ∧ result.2 = state
       else match result.1 with
         | .ok returned => returned = target ∧
             ∃ updated : BitVector, ObjectContains result.2 target updated ∧ updated.len.val = sum
         | .error _ => True)

theorem AppendPrependEarlyErrorsAndFrameReasonable_weaken : AppendPrependEarlyErrorsAndFrame → AppendPrependEarlyErrorsAndFrameReasonable := by
  intro h runtime target items B I state _ _ _ _ _ _
  apply h runtime target items B I state

def AppendPrependConcatenationAndNativeLimitsReasonable : Prop :=
  ∀ (runtime : AllocationData) (target items : Ref 1) (B I : BitVector)
    (state : ObjectState),
    RuntimeInput runtime → ReferenceInput target → ReferenceInput items →
    ArrayInput B → ArrayInput I → ObjectInput state → ObjectContains state target B → ObjectContains state items I →
    AllocationInput runtime state.memory → NativeRawChunkMemory state.memory →
    ReadablePackedExtent state.memory B → ReadablePackedExtent state.memory I →
    ConcatStorageIndependent state.memory B I →
    ConcatValueOutcome false runtime target B I state
      ((JuliaLean.base.bitarray.Models1Group15.append runtime target items).run state) ∧
    ConcatValueOutcome true runtime target B I state
      ((JuliaLean.base.bitarray.Models1Group15.prepend runtime target items).run state)

theorem AppendPrependConcatenationAndNativeLimitsReasonable_weaken : AppendPrependConcatenationAndNativeLimits → AppendPrependConcatenationAndNativeLimitsReasonable := by
  intro h runtime target items B I state _ _ _ _ _ _
  apply h runtime target items B I state

theorem AppendPrependConcatenationAndNativeLimitsReasonable_proven :
    AppendPrependConcatenationAndNativeLimitsReasonable :=
  AppendPrependConcatenationAndNativeLimitsReasonable_weaken
    CopyPushHelpers.append_prepend_concatenation_and_native_limits

def AppendPrependUnderbackedSourceKeepsLengthReasonable : Prop :=
  ∀ (runtime : AllocationData) (target items : Ref 1) (B I : BitVector)
    (state : ObjectState),
    RuntimeInput runtime → ReferenceInput target → ReferenceInput items →
    ArrayInput B → ArrayInput I → ObjectInput state → ObjectContains state target B → ObjectContains state items I →
    0 ≤ B.len.val → 0 < I.len.val → B.len.val + I.len.val ≤ IntTy.max .i64 →
    NativeRawChunkMemory state.memory →
    state.memory.validVector B.chunks → state.memory.validVector I.chunks →
    ((B.len.val + I.len.val).toNat + 63) / 64 ≤ (state.memory.contents B.chunks).length →
    64 * (state.memory.contents I.chunks).length < I.len.val.toNat →
    ∀ result ∈ [
      (JuliaLean.base.bitarray.Models1Group15.append runtime target items).run state,
      (JuliaLean.base.bitarray.Models1Group15.prepend runtime target items).run state],
      result.1 = .error .bounds ∧
      ∃ updated : BitVector, ObjectContains result.2 target updated ∧
        updated.len.val = B.len.val + I.len.val ∧ updated.chunks = B.chunks ∧
        updated.dims = B.dims ∧ VectorMutationFrame state result.2 target B (int updated.len.val)

theorem AppendPrependUnderbackedSourceKeepsLengthReasonable_weaken : AppendPrependUnderbackedSourceKeepsLength → AppendPrependUnderbackedSourceKeepsLengthReasonable := by
  intro h runtime target items B I state _ _ _ _ _ _
  apply h runtime target items B I state

theorem AppendPrependUnderbackedSourceKeepsLengthReasonable_proven :
    AppendPrependUnderbackedSourceKeepsLengthReasonable :=
  AppendPrependUnderbackedSourceKeepsLengthReasonable_weaken
    CopyPushHelpers.append_prepend_underbacked_source_keeps_length

theorem AppendPrependEarlyErrorsAndFrameReasonable_proven :
    AppendPrependEarlyErrorsAndFrameReasonable :=
  AppendPrependEarlyErrorsAndFrameReasonable_weaken
    CopyPushHelpers.append_prepend_early_errors_and_frame

end Models1Group15
def entriesCopyto9 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-append-prepend-frame", juliaFile := "base/bitarray.jl",
    juliaFns := ["append!(B::BitVector, items::BitVector)", "prepend!(B::BitVector, items::BitVector)"],
    statement := "Empty items return the identical target before any chunk access, and checked native length overflow raises OverflowError before mutation. Every execution preserves other object headers, other chunk-array headers, old memory sizes and unrelated backing memories; target metadata can only change its length, including when a later copy fails.",
    source := "base/bitarray.jl:757-772,777-793; base/array.jl:1384-1420,1449-1478", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependEarlyErrorsAndFrameReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependEarlyErrorsAndFrameReasonable_weaken,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependEarlyErrorsAndFrame,
    thm := some ``JuliaLean.Proofs.base.bitarray.CopyPushHelpers.append_prepend_early_errors_and_frame,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependEarlyErrorsAndFrameReasonable_proven },
  { id := "bitarray-append-prepend-values", juliaFile := "base/bitarray.jl",
    juliaFns := ["append!(B::BitVector, items::BitVector)", "prepend!(B::BitVector, items::BitVector)"],
    statement := "For full-size native readable packed extents, append and prepend return the exact corresponding concatenation and the original target identity, including self-concatenation and different object headers sharing one chunk vector. Checked length overflow and too-large native growth allocation are classified explicitly and leave the state unchanged.",
    source := "base/bitarray.jl:757-772,777-793; base/array.jl:1102-1112,1171-1223,1384-1420,1449-1478; src/genericmemory.c:55-73; base/Base_compiler.jl:222-225", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependConcatenationAndNativeLimitsReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependConcatenationAndNativeLimitsReasonable_weaken,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependConcatenationAndNativeLimits,
    thm := some ``JuliaLean.Proofs.base.bitarray.CopyPushHelpers.append_prepend_concatenation_and_native_limits,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependConcatenationAndNativeLimitsReasonable_proven,
    notes := "All native capacities and offsets are quantified with the exact raw-memory byte bound. Source snapshots are promised for identical chunk handles or separate backing memory objects; different shared-memory windows retain the unrestricted frame, since growth can change their overlap. No convenience bound such as 2^31 is imposed." },
  { id := "bitarray-append-prepend-error-length", juliaFile := "base/bitarray.jl",
    juliaFns := ["append!(B::BitVector, items::BitVector)", "prepend!(B::BitVector, items::BitVector)"],
    statement := "When alias shrinkage leaves the source underbacked and the destination already has enough capacity, copying raises BoundsError after the summed target length has been committed. The real mutable target header retains that length, and preceding shifts/writes are not rolled back.",
    source := "base/bitarray.jl:768-770,789-792; base/Base_compiler.jl:222-225", status := .proven,
    rprop := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependUnderbackedSourceKeepsLengthReasonable,
    rweaken := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependUnderbackedSourceKeepsLengthReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependUnderbackedSourceKeepsLengthReasonable_proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.AppendPrependUnderbackedSourceKeepsLength,
    thm := some ``JuliaLean.Proofs.base.bitarray.CopyPushHelpers.append_prepend_underbacked_source_keeps_length }
]
def entriesCopyto10 : List JuliaLean.Registry.Entry := [
  { id := "bitarray-pack8bools-bit-incidence",
    juliaFile := "base/bitarray.jl",
    juliaFns := ["pack8bools(z::UInt64)"],
    statement := "For every UInt64 word, the result is a byte whose bit j is the disjunction of original input bits j+7k for k from zero through seven.",
    source := "base/bitarray.jl:266-272",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.bitarray.Models1Group15.Pack8BoolsBitIncidence,
    thm := some ``JuliaLean.Derived.Topic9.Group5.Models1G15Pack8boolsBitIncidence_proven,
    notes := "Independent mathematical bit observations cover every UInt64 input, including noncanonical Boolean-byte encodings." }
]
end JuliaLean.Proofs.base.bitarray

