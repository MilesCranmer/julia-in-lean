import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedFront

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.array (mutableLength mutableGet mutableSet intRange)
open JuliaLean.base.int (and_int not_int or_int shl_int lshr_int)
open JuliaLean.base.bitarray.Models1Group15 (Ref ObjectM ObjectState AllocationData
  readObject setObjectLength liftBit growRawChunks)

private def growAndSetLength (rt : AllocationData) (b : Ref 1) (header : BitVector) :
    ObjectM Unit := do
  if mod64 header.len = int 0 then
    liftBit (growRawChunks rt header.chunks (int 1))
    liftBit (do mutableSet header.chunks (u64 0) (← mutableLength header.chunks))
  setObjectLength b (header.len + int 1)

private def shiftWords (chunks : Nat) (first : I64) : BitMutationM Unit := do
  for word in (intRange first (← mutableLength chunks)).reverse do
    let current ← mutableGet chunks word
    let previous ← mutableGet chunks (word - int 1)
    mutableSet chunks (or_int (shl_int current (int 1)) (lshr_int previous (int 63))) word

private def pushConverted (rt : AllocationData) (b : Ref 1) (item : Bool) : ObjectM (Ref 1) := do
  let before ← readObject b
  growAndSetLength rt b before
  let head := u64 (if item then 1 else 0)
  if before.len + int 1 = int 1 then
    liftBit (mutableSet before.chunks head (int 1))
  else
    liftBit (do
      shiftWords before.chunks (int 2)
      let word ← mutableGet before.chunks (int 1)
      mutableSet before.chunks (or_int head (shl_int word (int 1))) (int 1))
  return b

private def pushFront (rt : AllocationData) (b : Ref 1) (convert : ObjectM Bool) :
    ObjectM (Ref 1) := do
  pushConverted rt b (← convert)

private def setConverted (b : Ref 1) (item : Bool) (i : I64) : ObjectM Unit := do
  let header ← readObject b
  if int 1 ≤ i ∧ i ≤ header.len then liftBit (unsafeBitSetIndex header.chunks item i)
  else throw .bounds

private def insertConverted (rt : AllocationData) (b : Ref 1) (i : I64) (item : Bool) :
    ObjectM (Ref 1) := do
  let before ← readObject b
  let (k, j) := getChunksId i
  growAndSetLength rt b before
  liftBit (do
    shiftWords before.chunks (k + int 1)
    let high := shl_int u64Max j
    let low := not_int high
    let left ← mutableGet before.chunks k
    let right ← mutableGet before.chunks k
    mutableSet before.chunks
      (or_int (and_int low left) (shl_int (and_int high right) (int 1))) k)
  setConverted b item i
  return b

private def insertInt (rt : AllocationData) (b : Ref 1) (i : I64)
    (convert : ObjectM Bool) : ObjectM (Ref 1) := do
  let before ← readObject b
  if i < int 1 ∨ before.len + int 1 < i then throw .bounds
  insertConverted rt b i (← convert)

private theorem runBind {A B : Type} (act : ObjectM A) (next : A → ObjectM B) (s : ObjectState) :
    ((act >>= next).run s) = match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def input (b : Ref 1) (s : ObjectState) : Prop :=
  ∀ header after, (readObject b).run s = (.ok header, after) →
    ReasonableArray [(1, header.len.val)] header.len.val.toNat

private def PushFront (reasonable : Bool) : Prop :=
  ∀ (rt : AllocationData) (b : Ref 1) (convert : ObjectM Bool) (s : ObjectState),
    (reasonable = true → input b s) →
    let actual := (pushFront rt b convert).run s
    match convert.run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok bit, after) => actual = (pushConverted rt b bit).run after

def pushProp : Prop := PushFront false
def pushRprop : Prop := PushFront true

theorem pushProven : pushProp := by
  intro rt b c s _
  simp only [pushFront, runBind]
  split <;> simp_all only

theorem pushRweaken : pushProp → pushRprop :=
  fun h rt b c s _ => h rt b c s (fun impossible => Bool.noConfusion impossible)

theorem pushRproven : pushRprop := pushRweaken pushProven

private def Insert (reasonable : Bool) : Prop :=
  ∀ (rt : AllocationData) (b : Ref 1) (i : I64) (convert : ObjectM Bool) (s : ObjectState),
    (reasonable = true → input b s) →
    let actual := (insertInt rt b i convert).run s
    match (readObject b).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok header, after) =>
      if i < int 1 ∨ header.len + int 1 < i then actual = (.error .bounds, after)
      else match convert.run after with
        | (.error e, after) => actual = (.error e, after)
        | (.ok bit, after) => actual = (insertConverted rt b i bit).run after

def insertProp : Prop := Insert false
def insertRprop : Prop := Insert true

theorem insertProven : insertProp := by
  intro rt b i c s _
  simp only [insertInt, runBind]
  split <;> simp_all only
  split
  · rfl
  · simp only [ite_false, runBind]
    split <;> simp_all only

theorem insertRweaken : insertProp → insertRprop :=
  fun h rt b i c s _ => h rt b i c s (fun impossible => Bool.noConfusion impossible)

theorem insertRproven : insertRprop := insertRweaken insertProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-839-859", juliaFile := "base/bitarray.jl"
    juliaFns := ["pushfirst!(B::BitVector, item)"]
    source := "base/bitarray.jl:839-859"
    statement := "Boolean conversion precedes the header read, growth and length update. The native body retains a failed conversion's effects and shifts packed words in descending order after committing length."
    status := .proven, prop := ``pushProp, thm := some ``pushProven,
    rprop := some ``pushRprop, rweaken := some ``pushRweaken, rstatus := .proven,
    rthm := some ``pushRproven },
  { id := "bitarray-extended-885-911", juliaFile := "base/bitarray.jl"
    juliaFns := ["_insert_int!(B::BitVector, i::Int, item)"]
    source := "base/bitarray.jl:885-911"
    statement := "Checks the original insertion bounds before converting the item. After conversion, the native body reads the live header, commits the new length before shifting words, and checks the final scalar write."
    status := .proven, prop := ``insertProp, thm := some ``insertProven,
    rprop := some ``insertRprop, rweaken := some ``insertRweaken, rstatus := .proven,
    rthm := some ``insertRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedFront
