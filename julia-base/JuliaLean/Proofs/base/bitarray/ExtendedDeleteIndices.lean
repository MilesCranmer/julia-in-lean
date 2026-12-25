import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedDeleteIndices

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.array (mutableLength mutableGet mutableSet)
open JuliaLean.base.bitarray.Models1Group15 (Ref ObjectM ObjectState readObject liftBit setObjectLength)

private structure Indices (I X S : Type) where
  step : I → Option S → ObjectM (Option (X × S))
  check : Ref 1 → X → ObjectM Unit
  asBool : X → Option Bool
  less : X → X → ObjectM Bool
  le : X → X → ObjectM Bool
  toInt : X → ObjectM I64
  fromInt : I64 → X
  add : X → X → ObjectM X
  sub : X → X → ObjectM X

private def rejectBool {I X S : Type} (ops : Indices I X S) (x : X) : ObjectM Unit :=
  match ops.asBool x with
  | some b => throw (.argument s!"invalid index {b} of type Bool")
  | none => pure ()

private def move {I X S : Type} (ops : Indices I X S) (chunks : Nat)
    (target source : X) (count : ObjectM X) : ObjectM Unit := do
  let dest ← ops.toInt target
  let start ← ops.toInt source
  let length ← ops.toInt (← count)
  liftBit (Models1Group15.copyChunks chunks dest chunks start length)

private def deleteTail (chunks : Nat) (b : Ref 1) (n : I64) : ObjectM Unit := do
  let delta := numBitChunks n - (← liftBit (mutableLength chunks))
  if delta < int 0 then liftBit (deleteChunkEnd chunks (-delta))
  setObjectLength b n
  if n > int 0 then
    liftBit (do
      let final ← mutableLength chunks
      let word ← mutableGet chunks final
      mutableSet chunks (JuliaLean.base.int.and_int word (maskEnd n)) final)

private def compact {I X S : Type} (ops : Indices I X S) (inds : I) (b : Ref 1)
    (n : I64) (chunks : Nat) (first : X) (state : S) : ObjectM (Ref 1) := do
  ops.check b first
  rejectBool ops first
  let one := ops.fromInt (int 1)
  let last := ops.fromInt n
  let mut p := first
  let mut q ← ops.add p one
  let mut len := n - int 1
  let mut next ← ops.step inds (some state)
  while next.isSome do
    match next with
    | none => pure ()
    | some (i, state) =>
      let ordered ← ops.le q i
      let valid ← if ordered then ops.le i last else pure false
      unless valid do
        rejectBool ops i
        if ← ops.less i q then throw (.argument "indices must be unique and sorted")
        throw .bounds
      len := len - int 1
      if ← ops.less q i then
        move ops chunks p q (ops.sub i q)
        p ← ops.add p (← ops.sub i q)
      q ← ops.add i one
      next ← ops.step inds (some state)
  if ← ops.le q last then
    move ops chunks p q (do ops.add (← ops.sub last q) one)
  deleteTail chunks b len
  return b

private def deleteIndices {I X S : Type} (ops : Indices I X S) (inds : I) (b : Ref 1) :
    ObjectM (Ref 1) := do
  let old ← readObject b
  match ← ops.step inds none with
  | none => return b
  | some (first, state) =>
    let live ← readObject b
    compact ops inds b old.len live.chunks first state

private theorem runBind {A B : Type} (act : ObjectM A) (next : A → ObjectM B) (s : ObjectState) :
    ((act >>= next).run s) = match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def Deletion (reasonable : Bool) : Prop :=
  ∀ (I X S : Type) (ops : Indices I X S) (inds : I) (b : Ref 1) (s : ObjectState),
    (reasonable = true → ∀ header after, (readObject b).run s = (.ok header, after) →
      ReasonableArray [(1, header.len.val)] header.len.val.toNat) →
    let actual := (deleteIndices ops inds b).run s
    match (readObject b).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok old, beforeIteration) =>
      match (ops.step inds none).run beforeIteration with
      | (.error e, after) => actual = (.error e, after)
      | (.ok none, after) => actual = (.ok b, after)
      | (.ok (some (first, state)), after) =>
        match (readObject b).run after with
        | (.error e, final) => actual = (.error e, final)
        | (.ok live, ready) => actual = (compact ops inds b old.len live.chunks first state).run ready

def deletionProp : Prop := Deletion false
def deletionRprop : Prop := Deletion true

theorem deletionProven : deletionProp := by
  intro I X S ops inds b s _
  simp only [deleteIndices, runBind]
  rcases (readObject b).run s with ⟨result, after⟩
  cases result with
  | error e => rfl
  | ok old =>
    dsimp only
    rcases (ops.step inds none).run after with ⟨next, ready⟩
    cases next with
    | error e => rfl
    | ok next =>
      cases next with
      | none => rfl
      | some first =>
        rcases first with ⟨value, state⟩
        simp only [runBind]
        rcases (readObject b).run ready with ⟨result, final⟩
        cases result <;> rfl

theorem deletionRweaken : deletionProp → deletionRprop :=
  fun h I X S ops inds b s _ => h I X S ops inds b s (fun impossible => Bool.noConfusion impossible)

theorem deletionRproven : deletionRprop := deletionRweaken deletionProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-979-1020", juliaFile := "base/bitarray.jl"
    juliaFns := ["deleteat!(B::BitVector, inds)"]
    source := "base/bitarray.jl:979-1020"
    statement := "Captures the original length before iterating and the live chunks after the first index. Each validated deletion compacts the kept run before advancing the iterator. Earlier copies survive a subsequent error; the length and padding are committed after the final retained run."
    status := .proven, prop := ``deletionProp, thm := some ``deletionProven
    rstatus := .proven, rprop := some ``deletionRprop, rweaken := some ``deletionRweaken
    rthm := some ``deletionRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedDeleteIndices
