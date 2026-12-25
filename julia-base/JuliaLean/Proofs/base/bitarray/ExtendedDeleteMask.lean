import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedDeleteMask

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.array (mutableLength mutableGet mutableSet)
open JuliaLean.base.bitarray.Models1Group15 (Ref ObjectM ObjectState readObject liftBit setObjectLength)

private structure MaskOps (M : Type) where
  length : M → ObjectM I64
  first : M → ObjectM (Option I64)
  next : M → I64 → ObjectM (Option I64)
  axes : M → List (Int × Int)
  originalLength : M → Nat

private def compact {M : Type} (ops : MaskOps M) (mask : M) (b : Ref 1)
    (n : I64) (first : I64) : ObjectM (Ref 1) := do
  let live ← readObject b
  let bc := live.chunks
  if first < int 1 ∨ live.len < first then throw .bounds
  let mut p := first
  let mut q := first + int 1
  let mut newLength := n - int 1
  let mut next ← ops.next mask q
  while next.isSome do
    match next with
    | none => pure ()
    | some index =>
      newLength := newLength - int 1
      if index > q then
        let retained := index - q
        liftBit (Models1Group15.copyChunks bc p bc q retained)
        p := p + retained
      q := index + int 1
      next ← ops.next mask q
  if q ≤ n then liftBit (Models1Group15.copyChunks bc p bc q (n - q + int 1))
  let delta := numBitChunks newLength - (← liftBit (mutableLength bc))
  if delta < int 0 then liftBit (deleteChunkEnd bc (-delta))
  setObjectLength b newLength
  if newLength > int 0 then
    liftBit (do
      let final ← mutableLength bc
      let word ← mutableGet bc final
      mutableSet bc (JuliaLean.base.int.and_int word (maskEnd newLength)) final)
  return b

private def deleteMask {M : Type} (ops : MaskOps M) (mask : M) (b : Ref 1) :
    ObjectM (Ref 1) := do
  let maskLength ← ops.length mask
  let old ← readObject b
  if maskLength ≠ old.len then throw .bounds
  match ← ops.first mask with
  | none => return b
  | some first => compact ops mask b old.len first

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

private def DeleteMask (reasonable : Bool) : Prop :=
  ∀ (M : Type) (ops : MaskOps M) (mask : M) (b : Ref 1) (s : ObjectState),
    (reasonable = true → input b s ∧ ReasonableArray (ops.axes mask) (ops.originalLength mask)) →
    let actual := (deleteMask ops mask b).run s
    match (ops.length mask).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok n, beforeRead) =>
      match (readObject b).run beforeRead with
      | (.error e, after) => actual = (.error e, after)
      | (.ok old, after) =>
        if n ≠ old.len then actual = (.error .bounds, after)
        else match (ops.first mask).run after with
          | (.error e, final) => actual = (.error e, final)
          | (.ok none, final) => actual = (.ok b, final)
          | (.ok (some i), ready) => actual = (compact ops mask b old.len i).run ready

def deleteProp : Prop := DeleteMask false
def deleteRprop : Prop := DeleteMask true

theorem deleteProven : deleteProp := by
  intro M ops mask b s _
  simp only [deleteMask, runBind]
  split <;> simp_all only
  split <;> simp_all only
  split
  · rfl
  · simp only [ite_false, runBind]
    split <;> simp_all only <;> rfl

theorem deleteRweaken : deleteProp → deleteRprop :=
  fun h M ops mask b s _ => h M ops mask b s (fun impossible => Bool.noConfusion impossible)

theorem deleteRproven : deleteRprop := deleteRweaken deleteProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1022-1061", juliaFile := "base/bitarray.jl"
    juliaFns := ["deleteat!(B::BitVector, inds::AbstractVector{Bool})"]
    source := "base/bitarray.jl:1022-1061"
    statement := "Compares lengths before searching the mask. An empty selection preserves the header; otherwise the compaction reads the live mask between packed copies, commits length and masks the tail."
    status := .proven, prop := ``deleteProp, thm := some ``deleteProven,
    rprop := some ``deleteRprop, rweaken := some ``deleteRweaken, rstatus := .proven,
    rthm := some ``deleteRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedDeleteMask
