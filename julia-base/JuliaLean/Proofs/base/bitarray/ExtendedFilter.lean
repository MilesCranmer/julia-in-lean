import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedFilter

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.array (intRange)
open JuliaLean.base.bitarray.Models1Group15 (AllocationData nativeTupleUndef)

private abbrev Heap := JuliaLean.base.array.MutableMemory U64

private structure DenseMask (M : Type) where
  dims : M → List I64
  len : M → I64
  read : M → I64 → BitMutationM Bool

private def checkMask {M : Type} (native : DenseMask M) (mask : M) (b : BitArray N) : Bool :=
  match native.dims mask with
  | [n] => n == b.len
  | dims =>
    let sizes := bitArraySizeRanked b
    (List.zipWith (· == ·) sizes dims).all id &&
      ((sizes.drop dims.length) ++ (dims.drop sizes.length)).all (· == int 1)

private def countMask {M : Type} (native : DenseMask M) (mask : M) : BitMutationM I64 := do
  let mut count := int 0
  for i in intRange (int 1) (native.len mask) do
    if ← native.read mask i then count := count + int 1
  return count

private def copyMask {M : Type} (native : DenseMask M) (mask : M) (b : BitArray N)
    (out : BitArray 1) (count : I64) : BitMutationM (BitArray 1) := do
  let mut pos := int 1
  for i in intRange (int 1) (native.len mask) do
    if pos > count then break
    if ← native.read mask i then
      let value ← unsafeBitGetIndex b.chunks i
      unsafeBitSetIndex out.chunks value pos
      pos := pos + int 1
  return out

private def masked {M : Type} (rt : AllocationData) (native : DenseMask M)
    (b : BitArray N) (mask : M) : BitMutationM (BitArray 1) := do
  let count ← countMask native mask
  unless checkMask native mask b do throw .bounds
  let out ← nativeTupleUndef (N := 1) rt ⟨[count], rfl⟩
  copyMask native mask b out count

private def filterPacked {F M A : Type} (rt : AllocationData) (native : DenseMask M)
    (map : F → BitArray N → BitMutationM A) (convert : A → BitMutationM M)
    (f : F) (b : BitArray N) : BitMutationM (BitArray 1) := do
  let mapped ← map f b
  let mask ← convert mapped
  masked rt native b mask

private theorem runBind {A B : Type} (a : BitMutationM A) (k : A → BitMutationM B)
    (s : Heap) : ((a >>= k).run s) = match a.run s with
      | (.ok x, after) => (k x).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases a s with
  | mk result after => cases result <;> rfl

private def maskOutcome {M : Type} (rt : AllocationData) (native : DenseMask M)
    (b : BitArray N) (mask : M) (s : Heap) :
    Except JuliaLean.base.array.Error (BitArray 1) × Heap :=
  match (countMask native mask).run s with
  | (.error e, after) => (.error e, after)
  | (.ok count, ready) =>
    if checkMask native mask b then
      match (nativeTupleUndef (N := 1) rt ⟨[count], rfl⟩).run ready with
      | (.error e, after) => (.error e, after)
      | (.ok out, start) => (copyMask native mask b out count).run start
    else (.error .bounds, ready)

private theorem maskedRun {M : Type} (rt : AllocationData) (native : DenseMask M)
    (b : BitArray N) (mask : M) (s : Heap) :
    (masked rt native b mask).run s = maskOutcome rt native b mask s := by
  simp only [masked, maskOutcome, runBind]
  split <;> simp_all only
  cases h : checkMask native mask b <;>
    simp only [h, Bool.false_eq_true, ite_false, ite_true, runBind]
  · rfl
  · split <;> simp_all only

private def Filter (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (F M A : Type) (rt : AllocationData) (native : DenseMask M)
    (map : F → BitArray N → BitMutationM A) (convert : A → BitMutationM M)
    (f : F) (b : BitArray N) (s : Heap),
    (reasonable = true →
      ReasonableArray ((bitArraySizeRanked b).map fun d => (1, d.val)) b.len.val.toNat) →
    let actual := (filterPacked rt native map convert f b).run s
    match (map f b).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok mapped, after) =>
      match (convert mapped).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok mask, ready) => actual = maskOutcome rt native b mask ready

def filterProp : Prop := Filter false
def filterRprop : Prop := Filter true

theorem filterProven : filterProp := by
  intro N F M A rt native map convert f b s _
  simp only [filterPacked, runBind, maskedRun]
  split <;> simp_all only
  split <;> simp_all only

theorem filterRweaken : filterProp → filterRprop :=
  fun h N F M A rt native map convert f b s _ =>
    h N F M A rt native map convert f b s (fun impossible => Bool.noConfusion impossible)

theorem filterRproven : filterRprop := filterRweaken filterProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1839-1842", juliaFile := "base/bitarray.jl"
    juliaFns := ["filter(f, Bs::BitArray)"]
    source := "base/bitarray.jl:1839-1842; base/multidimensional.jl:834-864,901-920,946-949,995-1012"
    statement := "Maps the predicate before converting its result to Array{Bool}. Logical indexing counts the mask before bounds checking, allocates a packed vector, and copies selected bits in linear order. Failure retains preceding effects."
    status := .proven, prop := ``filterProp, thm := some ``filterProven
    rstatus := .proven, rprop := some ``filterRprop, rweaken := some ``filterRweaken
    rthm := some ``filterRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedFilter
