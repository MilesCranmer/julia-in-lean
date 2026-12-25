import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedReverse

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.array (intRange)
open JuliaLean.base.bitarray.Models1Group15 (AllocationData nativeTupleUndef)
open JuliaLean.base.bitarray.Models1Group16 (getBit setBit)

private abbrev Heap := JuliaLean.base.array.MutableMemory U64

private def stepped (stop step : I64) : BitMutationM (List I64) := do
  if step = int 0 then throw (.argument "step cannot be zero")
  else if stop = int 0 then pure [int 0]
  else if (stop < int 0) != (step < int 0) then pure []
  else
    let count := stop.val.natAbs / step.val.natAbs + 1
    pure ((List.range count).map fun k => int (Int.ofNat k * step.val))

private def reverseInto {N : Nat} (a b : BitArray N)
    (dims : Models1Group15.Dims N) (axis : I64) : BitMutationM (BitArray N) := do
  let nd := int N
  let sd := dims.val.getD (axis.val.toNat - 1) (int 1)
  let others := (intRange (int 1) nd).all fun i =>
    i == axis || dims.val.getD (i.val.toNat - 1) (int 1) == int 1
  if others then
    for i in intRange (int 1) sd do
      let _ ← setBit b (← getBit a (sd + int 1 - i)) i
    return b
  let m := (dims.val.take (axis.val.toNat - 1)).foldl (· * ·) (int 1)
  let stride := m * sd
  if m = int 1 then
    for j in (← stepped (a.len - stride) stride) do
      for i in intRange (int 1) sd do
        let ri := sd + int 1 - i
        let _ ← setBit b (← getBit a (j + i)) (j + ri)
  else
    for i in intRange (int 1) sd do
      let ri := sd + int 1 - i
      for j in (← stepped (a.len - stride) stride) do
        let offs := j + int 1 + (i - int 1) * m
        let boffs := j + int 1 + (ri - int 1) * m
        Models1Group15.copyChunks b.chunks boffs a.chunks offs m
  return b

private def reverseDim {N : Nat} (rt : AllocationData) (a : BitArray N)
    (dims : Models1Group15.Dims N) (axis : I64) : BitMutationM (BitArray N) :=
  if int 1 ≤ axis && axis ≤ int N then do
    let sd := dims.val.getD (axis.val.toNat - 1) (int 1)
    let b ← nativeTupleUndef rt dims
    if sd = int 1 then bitArrayCopyto b a else reverseInto a b dims axis
  else throw (.argument s!"dimension {axis.val} is not 1 ≤ {axis.val} ≤ {(int N).val}")

private theorem runBind {A B : Type} (act : BitMutationM A) (next : A → BitMutationM B)
    (s : Heap) : ((act >>= next).run s) = match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def ReverseEffects (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (rt : AllocationData) (a : BitArray N) (dims : Models1Group15.Dims N)
    (axis : I64) (s : Heap), dims.val = bitArraySizeRanked a →
    (reasonable = true → ReasonableArray (dims.val.map fun d => (1, d.val)) a.len.val.toNat) →
    let actual := (reverseDim rt a dims axis).run s
    if int 1 ≤ axis && axis ≤ int N then
      match (nativeTupleUndef rt dims).run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok b, ready) =>
        if dims.val.getD (axis.val.toNat - 1) (int 1) = int 1 then
          actual = (bitArrayCopyto b a).run ready
        else actual = (reverseInto a b dims axis).run ready
    else actual = (.error (.argument s!"dimension {axis.val} is not 1 ≤ {axis.val} ≤ {(int N).val}"), s)

def reverseProp : Prop := ReverseEffects false
def reverseRprop : Prop := ReverseEffects true

theorem reverseProven : reverseProp := by
  intro N rt a dims axis s _ _
  by_cases h : (decide (int 1 ≤ axis) && decide (axis ≤ int N)) = true
  · simp only [reverseDim, if_pos h, runBind]
    cases (nativeTupleUndef rt dims).run s with
    | mk result after =>
      cases result with
      | error _ => rfl
      | ok b =>
        by_cases hsd : dims.val.getD (axis.val.toNat - 1) (int 1) = int 1
        · simp only [if_pos hsd]
        · simp only [if_neg hsd]
  · simp only [reverseDim, if_neg h]
    rfl

theorem reverseRweaken : reverseProp → reverseRprop :=
  fun h N rt a dims axis s eq _ =>
    h N rt a dims axis s eq (fun impossible => Bool.noConfusion impossible)

theorem reverseRproven : reverseRprop := reverseRweaken reverseProven

private def EmptyReverse (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (rt : AllocationData) (a : BitArray N) (dims : Models1Group15.Dims N)
    (axis : I64) (s : Heap),
    dims.val = bitArraySizeRanked a → a.len = int 0 →
    (dims.val.map (·.val)).any (· == 0) = true → int 1 ≤ axis → axis ≤ int N →
    (reasonable = true → ReasonableArray (dims.val.map fun d => (1, d.val)) a.len.val.toNat) →
    ∃ b after, (reverseDim rt a dims axis).run s = (.ok b, after) ∧
      bitArraySizeRanked b = bitArraySizeRanked a ∧ b.len = int 0

def emptyReverseProp : Prop := EmptyReverse false
def emptyReverseRprop : Prop := EmptyReverse true

theorem emptyReverseRweaken : emptyReverseProp → emptyReverseRprop :=
  fun h N rt a dims axis s hs he hz lo hi _ =>
    h N rt a dims axis s hs he hz lo hi (fun impossible => Bool.noConfusion impossible)

private def dims : Models1Group15.Dims 2 := ⟨[int 0, int 7], rfl⟩
private def witness : BitArray 2 := ⟨0, int 0, dims.val⟩
private def runtime : AllocationData := ⟨0, fun _ _ => u64 0⟩
private def heap : Heap := JuliaLean.base.array.MutableMemory.initial []

private theorem witnessFails :
    ((reverseDim runtime witness dims (int 2)).run heap).1 =
      .error (.argument "step cannot be zero") := by rfl

private theorem witnessReasonable :
    ReasonableArray (dims.val.map fun d => (1, d.val)) witness.len.val.toNat := by
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  simp [dims, ReasonableAxis]
  decide

theorem emptyReverseReasonableRefuted : ¬emptyReverseRprop := by
  intro h
  obtain ⟨b, after, run, _, _⟩ := h 2 runtime witness dims (int 2) heap rfl rfl
    (by decide) (by decide) (by decide) (fun _ => witnessReasonable)
  have result := congrArg Prod.fst run
  rw [witnessFails] at result
  cases result

theorem emptyReverseRefuted : ¬emptyReverseProp :=
  fun h => emptyReverseReasonableRefuted (emptyReverseRweaken h)

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1226-1270", juliaFile := "base/bitarray.jl"
    juliaFns := ["_reverse(A::BitArray, d::Int)"]
    source := "base/bitarray.jl:1226-1270; base/range.jl:353-386"
    statement := "An invalid axis rejects before allocation. A valid axis allocates the original shape, then takes the whole-copy path for a singleton axis or the scalar or packed-block reversal path for other axes. Errors retain their prior effects."
    status := .proven, prop := ``reverseProp, thm := some ``reverseProven
    rstatus := .proven, rprop := some ``reverseRprop, rweaken := some ``reverseRweaken
    rthm := some ``reverseRproven },
  { id := "bitarray-extended-1226-1270-empty", juliaFile := "base/bitarray.jl"
    juliaFns := ["_reverse(A::BitArray, d::Int)"]
    source := "base/bitarray.jl:1226-1270; base/range.jl:353-361"
    statement := "Reversing an empty packed array along an in-range dimension returns an empty packed array of the original shape."
    status := .refuted, prop := ``emptyReverseProp, thm := some ``emptyReverseRefuted
    rstatus := .refuted, rprop := some ``emptyReverseRprop, rweaken := some ``emptyReverseRweaken
    rthm := some ``emptyReverseReasonableRefuted, refutationEvidence := .runtime
    issue := "#58085 (closed, related); issues: reverse dims empty"
    notes := "reverse(falses(0, 7); dims=2) constructs a range whose step is zero. See bugs/bitarrays-reverse-dims-empty.yaml and repro/bitarrays-reverse-dims-empty.jl." }]

end JuliaLean.Proofs.base.bitarray.ExtendedReverse
