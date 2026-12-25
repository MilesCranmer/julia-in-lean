import JuliaLean.base.bitarray
import JuliaLean.base.multidimensional
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedMask

open JuliaLean JuliaLean.base.bitarray JuliaLean.Reasonable
open JuliaLean.base.array (mutableGet mutableSet mutableLength)
open JuliaLean.base.int (and_int or_int not_int shl_int)

private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev positions := JuliaLean.base.array.intRange (int 1)

private structure Values (K : Type) where
  length : BitMutationM I64
  firstKey : BitMutationM K
  readBool : K → BitMutationM Bool
  next : K → BitMutationM K

private def mismatch {M : Nat} {K A : Type} (mask : BitArray M) (source : Values K) :
    BitMutationM A := do
  let expected ← Models1Group16.countMachine mask (int 0)
  let actual ← source.length
  throw (.dimensionMismatch s!"tried to assign {actual.val} elements to {expected.val} destinations")

-- base/bitarray.jl:712-734. Each output word is committed only after its
-- source reads and conversions succeed. The next word re-reads the live mask.
private def writeMatches {N M : Nat} {K : Type} (dest : BitArray N) (mask : BitArray M)
    (source : Values K) (wordCount : I64) : BitMutationM (BitArray N) := do
  let last := mod64 (dest.len - int 1) + int 1
  let available ← source.length
  let mut consumed := int 0
  let mut key ← source.firstKey
  for i in positions wordCount do
    let select ← mutableGet mask.chunks i
    let mut word ← mutableGet dest.chunks i
    let mut flag := u64 1
    for _ in positions (if i < wordCount then int 64 else last) do
      if and_int select flag != u64 0 then
        if consumed == available then mismatch mask source
        let bit ← source.readBool key
        word := if bit then or_int word flag else and_int word (not_int flag)
        key ← source.next key
        consumed := consumed + int 1
      flag := shl_int flag (int 1)
    mutableSet dest.chunks word i
  if consumed != available then mismatch mask source
  return dest

private def unsafeAssign {N M : Nat} {K : Type} (dest : BitArray N) (mask : BitArray M)
    (source : Values K) : BitMutationM (BitArray N) := do
  let n ← mutableLength dest.chunks
  let m ← mutableLength mask.chunks
  if n = m then writeMatches dest mask source n else throw .bounds

private def maskFits {N M : Nat} (dest : BitArray N) (mask : BitArray M) : Bool :=
  if M = 1 then dest.len == mask.len
  else
    let sizes := bitArraySizeRanked dest
    let targets := bitArraySizeRanked mask
    JuliaLean.base.multidimensional.checkBooleanAxesDispatch (int 1) (sizes.take M) targets &&
      (sizes.drop M).all (· == int 1)

private def assign {N M : Nat} {K : Type} (checked : Bool) (dest : BitArray N) (mask : BitArray M)
    (source : Values K) : BitMutationM (BitArray N) :=
  if checked && !maskFits dest mask then throw .bounds else unsafeAssign dest mask source

private def input {N : Nat} (b : BitArray N) : Prop :=
  ReasonableArray ((bitArraySizeRanked b).map fun n => (1, n.val)) b.len.val.toNat

private theorem runBind {A B : Type} (act : BitMutationM A) (next : A → BitMutationM B)
    (s : Heap) : ((act >>= next).run s) =
      match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def UnsafeMask (reasonable : Bool) : Prop :=
  ∀ (N M : Nat) (K : Type) (dest : BitArray N) (mask : BitArray M) (source : Values K) (s : Heap),
    (reasonable = true → input dest ∧ input mask) →
    let actual := (unsafeAssign dest mask source).run s
    match (mutableLength dest.chunks).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok n, s') =>
      match (mutableLength mask.chunks).run s' with
      | (.error e, after) => actual = (.error e, after)
      | (.ok m, s'') =>
        (n ≠ m → actual = (.error .bounds, s'')) ∧
        (n = m → actual = (writeMatches dest mask source n).run s'')

def unsafeMaskProp : Prop := UnsafeMask false
def unsafeMaskRprop : Prop := UnsafeMask true

theorem unsafeMaskProven : unsafeMaskProp := by
  intro N M K dest mask source s _
  simp only [unsafeAssign, runBind]
  split <;> simp_all only
  split <;> simp_all only
  constructor
  · intro _
    rw [if_false]
    rfl
  · intro _
    rw [if_pos True.intro]

theorem unsafeMaskRweaken : unsafeMaskProp → unsafeMaskRprop :=
  fun h N M K dest mask source s _ => h N M K dest mask source s (fun impossible => Bool.noConfusion impossible)

theorem unsafeMaskRproven : unsafeMaskRprop := unsafeMaskRweaken unsafeMaskProven

private def CheckedMask (reasonable : Bool) : Prop :=
  ∀ (N M : Nat) (K : Type) (dest : BitArray N) (mask : BitArray M) (source : Values K)
    (checked : Bool) (s : Heap), (reasonable = true → input dest ∧ input mask) →
    (checked = true → maskFits dest mask = false →
      (assign checked dest mask source).run s = (.error .bounds, s)) ∧
    ((checked = false ∨ maskFits dest mask = true) →
      (assign checked dest mask source).run s = (unsafeAssign dest mask source).run s)

def checkedMaskProp : Prop := CheckedMask false
def checkedMaskRprop : Prop := CheckedMask true

theorem checkedMaskProven : checkedMaskProp := by
  intro N M K dest mask source checked s _
  refine ⟨?_, ?_⟩
  · intro hc hf
    simp only [assign, hc, hf, Bool.not_false, Bool.and_true, if_pos rfl, if_pos True.intro]
    rfl
  · rintro (hc | hf) <;> simp [assign, *]

theorem checkedMaskRweaken : checkedMaskProp → checkedMaskRprop :=
  fun h N M K dest mask source checked s _ =>
    h N M K dest mask source checked s (fun impossible => Bool.noConfusion impossible)

theorem checkedMaskRproven : checkedMaskRprop := checkedMaskRweaken checkedMaskProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-703-706", juliaFile := "base/bitarray.jl"
    juliaFns := ["setindex!(B::BitArray, X::AbstractArray, I::BitArray)"]
    source := "base/bitarray.jl:703-706; base/multidimensional.jl:907-920"
    statement := "Checked logical indexing rejects an incompatible mask before accessing the heap. Vector masks compare linear lengths; other ranks compare axes with singleton padding."
    status := .proven, prop := ``checkedMaskProp, thm := some ``checkedMaskProven
    rprop := some ``checkedMaskRprop, rweaken := some ``checkedMaskRweaken
    rstatus := .proven, rthm := some ``checkedMaskRproven },
  { id := "bitarray-extended-707-735", juliaFile := "base/bitarray.jl"
    juliaFns := ["_unsafe_setindex!(B::BitArray, X::AbstractArray, I::BitArray)"]
    source := "base/bitarray.jl:707-735; base/indices.jl:205-212"
    statement := "Mismatched packed word counts fail before the source is queried. A matching pair writes whole words in order and observes the live mask before each word, including aliased storage."
    status := .proven, prop := ``unsafeMaskProp, thm := some ``unsafeMaskProven
    rprop := some ``unsafeMaskRprop, rweaken := some ``unsafeMaskRweaken
    rstatus := .proven, rthm := some ``unsafeMaskRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedMask
