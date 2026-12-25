import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedSplitRest

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models1Group15 (AllocationData nativeTupleUndef)
open JuliaLean.base.bitarray.Models1Group16 (resizeLiftRange nativeUnitRangeLength resizeLast)

private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev Error := JuliaLean.base.array.Error

private def check (len n : I64) : BitMutationM Unit :=
  if len < n then
    throw (.argument s!"The iterator only contains {len.val} elements, but at least {n.val} were requested.")
  else pure ()

private def suffix (rt : AllocationData) (a : BitArray 1) (n : I64) : BitMutationM (BitArray 1) := do
  let range ← resizeLiftRange (JuliaLean.base.range.colon_T_T_Real (a.len - n + int 1) a.len)
  let inBounds := JuliaLean.base.abstractarray.checkindexOneTo a.len
  unless range.start > range.stop || (inBounds range.start && inBounds range.stop) do
    throw .bounds
  let count ← nativeUnitRangeLength range
  let out ← nativeTupleUndef (N := 1) rt ⟨[count], rfl⟩
  Models1Group15.copyChunks out.chunks (int 1) a.chunks range.start count
  return out

private def splitPacked (rt : AllocationData) (a : BitArray 1) (n : I64) :
    BitMutationM (BitArray 1 × BitArray 1) := do
  check a.len n
  let tail ← suffix rt a n
  let rest ← resizeLast a (a.len - n)
  return (rest, tail)

private theorem runBind {A B α : Type} (act : JuliaLean.base.array.MutationM α A)
    (next : A → JuliaLean.base.array.MutationM α B) (s : JuliaLean.base.array.MutableMemory α) :
    ((act >>= next).run s) = match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def Effects (reasonable : Bool) : Prop :=
  ∀ (rt : AllocationData) (a : BitArray 1) (n : I64) (s : Heap),
    (reasonable = true → ReasonableArray [(1, a.len.val)] a.len.val.toNat) →
    let actual := (splitPacked rt a n).run s
    if a.len < n then
      actual = (.error (.argument s!"The iterator only contains {a.len.val} elements, but at least {n.val} were requested."), s)
    else
      match (suffix rt a n).run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok tail, ready) =>
        match (resizeLast a (a.len - n)).run ready with
        | (.error e, after) => actual = (.error e, after)
        | (.ok rest, after) => actual = (.ok (rest, tail), after)

def effectsProp : Prop := Effects false
def effectsRprop : Prop := Effects true

theorem effectsProven : effectsProp := by
  intro rt a n s _
  by_cases h : a.len < n
  · simp only [splitPacked, check, if_pos h, runBind]
    rfl
  · simp only [splitPacked, check, if_neg h, pure_bind, runBind]
    split <;> simp_all only
    split <;> simp_all only <;> rfl

theorem effectsRweaken : effectsProp → effectsRprop :=
  fun h rt a n s _ => h rt a n s (fun impossible => Bool.noConfusion impossible)

theorem effectsRproven : effectsRprop := effectsRweaken effectsProven

private def Partition (reasonable : Bool) : Prop :=
  ∀ (rt : AllocationData) (a : BitArray 1) (n : I64) (s : Heap),
    (reasonable = true → ReasonableArray [(1, a.len.val)] a.len.val.toNat) →
    match ((splitPacked rt a n).run s).1 with
    | .error _ => True
    | .ok (rest, tail) => rest.len.val + tail.len.val = a.len.val

def partitionProp : Prop := Partition false
def partitionRprop : Prop := Partition true

theorem partitionRweaken : partitionProp → partitionRprop :=
  fun h rt a n s _ => h rt a n s (fun impossible => Bool.noConfusion impossible)

private def witness : BitArray 1 := ⟨0, int 1, []⟩
private def runtime : AllocationData := ⟨1, fun _ _ => u64 0⟩
private def heap : Heap := ⟨[[some (u64 1)], []], [⟨(0, int 1), int 1⟩]⟩

private def outcome : Except Error (Int × Int) :=
  ((splitPacked runtime witness (int (-1))).run heap).1.map fun (rest, tail) =>
    (rest.len.val, tail.len.val)
private theorem witnessOutcome : outcome = .ok (2, 0) := by decide +kernel

private theorem witnessReasonable : ReasonableArray [(1, witness.len.val)] witness.len.val.toNat := by
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  simp [witness, ReasonableAxis]
  decide

theorem partitionReasonableRefuted : ¬partitionRprop := by
  intro h
  have result := h runtime witness (int (-1)) heap (fun _ => witnessReasonable)
  have observed := witnessOutcome
  unfold outcome at observed
  cases run : ((splitPacked runtime witness (int (-1))).run heap).1 with
  | error e =>
    have impossible := observed
    rw [run] at impossible
    cases impossible
  | ok value =>
    obtain ⟨rest, tail⟩ := value
    have lengths := observed
    rw [run] at lengths
    have eq := Except.ok.inj lengths
    change (rest.len.val, tail.len.val) = (2, 0) at eq
    rw [run] at result
    change rest.len.val + tail.len.val = 1 at result
    have hrest := congrArg Prod.fst eq
    have htail := congrArg Prod.snd eq
    omega

theorem partitionRefuted : ¬partitionProp :=
  fun h => partitionReasonableRefuted (partitionRweaken h)

open JuliaLean.base.array (MemoryLayoutMetadata MutableMemory mutableLength
  mutableAllocate mutableCopyto mutableStorage)

private abbrev NativeRange := JuliaLean.base.range.UnitRange I64

private def denseRange {α : Type} (first last : I64) : MutationM α NativeRange :=
  match (resizeLiftRange (JuliaLean.base.range.colon_T_T_Real first last)).run
      (JuliaLean.base.array.MutableMemory.initial []) with
  | (.ok r, _) => pure r
  | (.error e, _) => throw e

private def denseRangeLength {α : Type} (r : NativeRange) : MutationM α I64 :=
  match (nativeUnitRangeLength r).run (JuliaLean.base.array.MutableMemory.initial []) with
  | (.ok n, _) => pure n
  | (.error e, _) => throw e

private def denseBounds {α : Type} (a : Nat) (r : NativeRange) : MutationM α Unit := do
  let length ← mutableLength a
  let endpoint := JuliaLean.base.abstractarray.checkindexOneTo length
  unless r.start > r.stop || (endpoint r.start && endpoint r.stop) do throw .bounds

private def denseSlice {α : Type} (layout : MemoryLayoutMetadata) (a : Nat) (r : NativeRange) :
    MutationM α Nat :=
  JuliaLean.base.array.getindexUnitRange (fun n : I64 => pure (decide (n > int 0)))
    denseBounds denseRangeLength denseRangeLength (mutableAllocate layout.allocation)
    (fun a => do let _ ← mutableLength a; pure (int 1))
    (fun r => pure r.start) mutableCopyto a r

private def denseResize {α : Type} (layout : MemoryLayoutMetadata) (a : Nat) (n : I64) :
    MutationM α Nat :=
  let storage := mutableStorage (α := α) layout
  JuliaLean.base.array.resize pure mutableLength JuliaLean.base.int.and_int
    (JuliaLean.base.array.growbeg storage pure (JuliaLean.base.array.growbegInternal storage))
    (JuliaLean.base.array.growend storage pure (JuliaLean.base.array.growendInternal storage))
    (JuliaLean.base.array.deletebeg storage pure) (JuliaLean.base.array.deleteend storage pure)
    a n false

private def checkDense {α : Type} (a : Nat) (n : I64) : MutationM α Unit := do
  let len ← mutableLength a
  if len < n then
    throw (.argument s!"The iterator only contains {len.val} elements, but at least {n.val} were requested.")

private def denseSuffix {α : Type} (layout : MemoryLayoutMetadata) (a : Nat) (n : I64) :
    MutationM α Nat := do
  let first := (← mutableLength a) - n + int 1
  let last ← mutableLength a
  denseSlice layout a (← denseRange first last)

private def densePrefix {α : Type} (layout : MemoryLayoutMetadata) (a : Nat) (n : I64) :
    MutationM α Nat := do
  denseResize layout a ((← mutableLength a) - n)

-- base/bitarray.jl:1941-1946, with the Array slice and resize overloads.
private def splitDense {α : Type} (layout : MemoryLayoutMetadata) (a : Nat) (n : I64) :
    MutationM α (Nat × Nat) := do
  checkDense a n
  let suffix ← denseSuffix layout a n
  let rest ← densePrefix layout a n
  return (rest, suffix)

private def DenseEffects (reasonable : Bool) : Prop :=
  ∀ (α : Type) (layout : MemoryLayoutMetadata) (a : Nat) (n : I64) (s : MutableMemory α),
    (reasonable = true → ∀ len after,
      (mutableLength a).run s = (.ok len, after) →
        ReasonableArray [(1, len.val)] len.val.toNat) →
    let actual := (splitDense layout a n).run s
    match (checkDense a n).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok (), ready) =>
      match (denseSuffix layout a n).run ready with
      | (.error e, after) => actual = (.error e, after)
      | (.ok suffix, copied) =>
        match (densePrefix layout a n).run copied with
        | (.error e, after) => actual = (.error e, after)
        | (.ok rest, after) => actual = (.ok (rest, suffix), after)

def denseProp : Prop := DenseEffects false
def denseRprop : Prop := DenseEffects true

theorem denseProven : denseProp := by
  intro α layout a n s _
  simp only [splitDense, runBind]
  split <;> simp_all only
  split <;> simp_all only
  split <;> simp_all only <;> rfl

theorem denseRweaken : denseProp → denseRprop :=
  fun h α layout a n s _ => h α layout a n s (fun impossible => Bool.noConfusion impossible)

theorem denseRproven : denseRprop := denseRweaken denseProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1941-1946-dense", juliaFile := "base/bitarray.jl"
    juliaFns := ["_split_rest(a::Union{Vector, BitVector}, n::Int)"]
    source := "base/bitarray.jl:1941-1946; base/array.jl:981-990,1559-1574"
    statement := "For dense vectors of any element layout, the length check precedes fresh suffix allocation and copying. The original header is resized only after copying, with the resulting prefix retaining its handle and prior effects surviving any later failure."
    status := .proven, prop := ``denseProp, thm := some ``denseProven
    rstatus := .proven, rprop := some ``denseRprop, rweaken := some ``denseRweaken
    rthm := some ``denseRproven },
  { id := "bitarray-extended-1941-1946-packed", juliaFile := "base/bitarray.jl"
    juliaFns := ["_split_rest(a::Union{Vector, BitVector}, n::Int)"]
    source := "base/bitarray.jl:1941-1946; base/multidimensional.jl:1374-1377"
    statement := "For a packed vector, the length check precedes suffix allocation and packed copying. Only a successful slice can resize the original storage, and failures retain prior effects."
    status := .proven, prop := ``effectsProp, thm := some ``effectsProven
    rstatus := .proven, rprop := some ``effectsRprop, rweaken := some ``effectsRweaken
    rthm := some ``effectsRproven },
  { id := "bitarray-extended-1941-1946-packed-partition", juliaFile := "base/bitarray.jl"
    juliaFns := ["_split_rest(a::Union{Vector, BitVector}, n::Int)"]
    source := "base/bitarray.jl:1941-1946; base/tuple.jl:255-259"
    statement := "A successful split of a BitVector preserves its original length across the returned prefix and suffix."
    status := .refuted, prop := ``partitionProp, thm := some ``partitionRefuted
    rstatus := .refuted, rprop := some ``partitionRprop, rweaken := some ``partitionRweaken
    rthm := some ``partitionReasonableRefuted, refutationEvidence := .runtime
    issue := "issues: split_rest negative"
    notes := "Base._split_rest(BitVector([true]), -1) returns an empty suffix and grows the prefix to length two. See bugs/tuples-split-rest-negative.yaml and repro/tuples-split-rest-negative.jl (dense vectors share the implementation)." }]

end JuliaLean.Proofs.base.bitarray.ExtendedSplitRest
