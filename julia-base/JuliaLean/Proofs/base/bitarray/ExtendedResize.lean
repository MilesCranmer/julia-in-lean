import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedResize

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.array (mutableLength mutableGet mutableSet)
open JuliaLean.base.bitarray.Models1Group15 (AllocationData Ref ObjectM ObjectState liftBit
  readObject setObjectLength growRawChunks)
open JuliaLean.base.bitarray.Models1Group16 (nativeUnitRangeLength)

private structure RangeCalls where
  first : ObjectM I64
  last : ObjectM I64
  length : ObjectM I64

private def nativeRange (first last : I64) : RangeCalls where
  first := pure first
  last := pure last
  length := liftBit (nativeUnitRangeLength ⟨first, last⟩)

private def deleteRangeBody (b : Ref 1) (n first last : I64) (len : ObjectM I64) :
    ObjectM (Ref 1) := do
  let current ← readObject b
  let bc := current.chunks
  let newLength := current.len - (← len)
  let delta := numBitChunks newLength - (← liftBit (mutableLength bc))
  liftBit (Models1Group15.copyChunks bc first bc (last + int 1) (n - last))
  if delta < int 0 then liftBit (deleteChunkEnd bc (-delta))
  setObjectLength b newLength
  if newLength > int 0 then
    liftBit (do
      let last ← mutableLength bc
      let word ← mutableGet bc last
      mutableSet bc (JuliaLean.base.int.and_int word (maskEnd newLength)) last)
  return b

-- base/bitarray.jl:955-977, with open range methods and native packed storage.
private def deleteRange (b : Ref 1) (r : RangeCalls) : ObjectM (Ref 1) := do
  let start ← readObject b
  let first ← r.first
  let last ← r.last
  if first < int 1 then throw .bounds
  if last > start.len then throw .bounds
  deleteRangeBody b start.len first last r.length

private def resizeGrow (runtime : AllocationData) (b : Ref 1) (old : BitVector)
    (n : I64) (front : Bool) : ObjectM (Ref 1) := do
  let bc := old.chunks
  let used ← liftBit (mutableLength bc)
  let required := numBitChunks n
  if required > used then
    liftBit (growRawChunks runtime bc (required - used))
    liftBit (do
      let last ← mutableLength bc
      mutableSet bc (u64 0) last)
  if front then liftBit (Models1Group15.copyChunks bc (int 1 + n - old.len) bc (int 1) old.len)
  setObjectLength b n
  return b

-- base/bitarray.jl:804-825. Both shrink ranges are nonempty once n < old.len.
private def resizeInt (runtime : AllocationData) (b : Ref 1) (n : I64) (front : Bool) :
    ObjectM (Ref 1) := do
  let old ← readObject b
  if n = old.len then return b
  if n < int 0 then throw .bounds
  if n < old.len then
    let range := if front then nativeRange (int 1) (old.len - n)
      else nativeRange (n + int 1) old.len
    deleteRange b range
  else resizeGrow runtime b old n front

private def resizePublic (runtime : AllocationData) (b : Ref 1) (toInt : ObjectM I64)
    (front : Bool) : ObjectM (Ref 1) := do
  resizeInt runtime b (← toInt) front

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

private def ResizeNative (reasonable : Bool) : Prop :=
  ∀ (runtime : AllocationData) (b : Ref 1) (n : I64) (front : Bool) (s : ObjectState),
    (reasonable = true → input b s) →
    let actual := (resizeInt runtime b n front).run s
    match (readObject b).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok old, after) =>
      (n = old.len → actual = (.ok b, after)) ∧
      (n ≠ old.len → n < int 0 → actual = (.error .bounds, after)) ∧
      (n ≠ old.len → ¬ n < int 0 → n < old.len →
        actual = (deleteRange b (if front then nativeRange (int 1) (old.len - n)
          else nativeRange (n + int 1) old.len)).run after) ∧
      (n ≠ old.len → ¬ n < int 0 → ¬ n < old.len → actual = (resizeGrow runtime b old n front).run after)

def nativeResizeProp : Prop := ResizeNative false
def nativeResizeRprop : Prop := ResizeNative true

theorem nativeResizeProven : nativeResizeProp := by
  intro runtime b n front s _
  simp only [resizeInt, runBind]
  split <;> simp_all only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [h, if_pos True.intro]; rfl
  · intro h hn; simp [h, hn]; rfl
  · intro h hn hl; simp [h, hn, hl]
  · intro h hn hl; simp [h, hn, hl]

theorem nativeResizeRweaken : nativeResizeProp → nativeResizeRprop :=
  fun h rt b n front s _ => h rt b n front s (fun impossible => Bool.noConfusion impossible)

theorem nativeResizeRproven : nativeResizeRprop := nativeResizeRweaken nativeResizeProven

private def ResizePublic (reasonable : Bool) : Prop :=
  ∀ (rt : AllocationData) (b : Ref 1) (toInt : ObjectM I64) (front : Bool) (s : ObjectState),
    (reasonable = true → input b s) →
    let actual := (resizePublic rt b toInt front).run s
    match toInt.run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok n, after) => actual = (resizeInt rt b n front).run after

def publicResizeProp : Prop := ResizePublic false
def publicResizeRprop : Prop := ResizePublic true

theorem publicResizeProven : publicResizeProp := by
  intro rt b toInt front s _
  simp only [resizePublic, runBind]
  split <;> simp_all only

theorem publicResizeRweaken : publicResizeProp → publicResizeRprop :=
  fun h rt b toInt front s _ => h rt b toInt front s (fun impossible => Bool.noConfusion impossible)

theorem publicResizeRproven : publicResizeRprop := publicResizeRweaken publicResizeProven

private def RangeDeletion (reasonable : Bool) : Prop :=
  ∀ (b : Ref 1) (r : RangeCalls) (s : ObjectState),
    (reasonable = true → input b s) →
    let actual := (deleteRange b r).run s
    match (readObject b).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok old, beforeFirst) =>
      match r.first.run beforeFirst with
      | (.error e, after) => actual = (.error e, after)
      | (.ok first, beforeLast) =>
        match r.last.run beforeLast with
        | (.error e, after) => actual = (.error e, after)
        | (.ok last, after) =>
          if first < int 1 ∨ last > old.len then actual = (.error .bounds, after)
          else actual = (deleteRangeBody b old.len first last r.length).run after

def rangeDeletionProp : Prop := RangeDeletion false
def rangeDeletionRprop : Prop := RangeDeletion true

theorem rangeDeletionProven : rangeDeletionProp := by
  intro b r s _
  simp only [deleteRange, runBind]
  split <;> simp_all only
  split <;> simp_all only
  split <;> simp_all only
  split <;> rename_i h
  · rcases h with h | h
    · rw [if_pos h]
      rfl
    · split <;> rfl
  · rw [if_neg (fun hf => h (Or.inl hf)), if_neg (fun hl => h (Or.inr hl))]

theorem rangeDeletionRweaken : rangeDeletionProp → rangeDeletionRprop :=
  fun h b r s _ => h b r s (fun impossible => Bool.noConfusion impossible)

theorem rangeDeletionRproven : rangeDeletionRprop := rangeDeletionRweaken rangeDeletionProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-955-977", juliaFile := "base/bitarray.jl"
    juliaFns := ["deleteat!(B::BitVector, r::AbstractUnitRange{Int})"]
    source := "base/bitarray.jl:955-977"
    statement := "Reads both range endpoints in order, then rejects an invalid endpoint before querying the range length or changing storage. Accepted ranges use overlap-safe packed copying and commit the new length before masking the tail."
    status := .proven, prop := ``rangeDeletionProp, thm := some ``rangeDeletionProven
    rprop := some ``rangeDeletionRprop, rweaken := some ``rangeDeletionRweaken
    rstatus := .proven, rthm := some ``rangeDeletionRproven },
  { id := "bitarray-extended-803", juliaFile := "base/bitarray.jl"
    juliaFns := ["resize!(B::BitVector, n::Integer; first::Bool=false)"]
    source := "base/bitarray.jl:803-825"
    statement := "Evaluates the Integer conversion before resize and preserves its failure effects. Success forwards the native length and original first flag."
    status := .proven, prop := ``publicResizeProp, thm := some ``publicResizeProven
    rprop := some ``publicResizeRprop, rweaken := some ``publicResizeRweaken
    rstatus := .proven, rthm := some ``publicResizeRproven },
  { id := "bitarray-extended-804-825", juliaFile := "base/bitarray.jl"
    juliaFns := ["_resize_int!(B::BitVector, n::Int, first::Bool)"]
    source := "base/bitarray.jl:804-825,955-977"
    statement := "Equal and invalid lengths leave the header untouched. Shrink chooses the indicated end; growth initializes the final new word and performs any front copy before committing length."
    status := .proven, prop := ``nativeResizeProp, thm := some ``nativeResizeProven
    rprop := some ``nativeResizeRprop, rweaken := some ``nativeResizeRweaken
    rstatus := .proven, rthm := some ``nativeResizeRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedResize
