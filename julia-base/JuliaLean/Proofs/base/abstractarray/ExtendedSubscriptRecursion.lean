import JuliaLean.base.abstractarray
import JuliaLean.base.iterators
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedSubscriptRecursion

open JuliaLean JuliaLean.Reasonable
open JuliaLean.base.abstractarray (ArrayError)

private abbrev Run (H A : Type) := JuliaLean.base.iterators.Exec ArrayError H A

private inductive Case (Axis : Type) where
  | emptyTuple
  | singleTuple (axis : Axis)
  | generic

private structure Calls (H Container Axis Index Coordinate : Type) where
  classify : Container → Case Axis
  first : Container → Run H Axis
  tail : Container → Run H Container
  length : Axis → Run H Index
  divrem : Index → Index → Run H (Index × Index)
  lookup : Index → Axis → Run H Coordinate
  addOne : Index → Run H Coordinate

private def prepare {H C A I K : Type} (calls : Calls H C A I K) (inds : C) (i : I) :
    Run H (K × C × I) := do
  let axis ← calls.first inds
  let (next, offset) ← calls.divrem i (← calls.length axis)
  let coordinate ← calls.lookup offset axis
  let tail ← calls.tail inds
  return (coordinate, tail, next)

private def prepend {H K : Type} (coord : K)
    (result : Option (Except ArrayError (List K) × H)) :
    Option (Except ArrayError (List K) × H) :=
  result.map fun (values, after) => (values.map (coord :: ·), after)

@[partial_fixpoint_monotone]
private theorem prependMono {H K : Type} {G : Sort _} [Lean.Order.PartialOrder G]
    (coord : K) (f : G → Option (Except ArrayError (List K) × H))
    (mono : Lean.Order.monotone f) :
    Lean.Order.monotone (fun x => prepend coord (f x)) := by
  intro a b h
  have hab : Lean.Order.FlatOrder.rel (b := none) (f a) (f b) := mono a b h
  change Lean.Order.FlatOrder.rel (b := none) (prepend coord (f a)) (prepend coord (f b))
  revert hab
  generalize f a = x
  generalize f b = y
  intro h
  cases h
  · exact Lean.Order.FlatOrder.rel.bot
  · exact Lean.Order.FlatOrder.rel.refl

private def recurse {H C A I K : Type} (calls : Calls H C A I K) (inds : C) (i : I) (s : H) :
    Option (Except ArrayError (List K) × H) :=
  match calls.classify inds with
  | .emptyTuple => ((calls.addOne i) >>= fun k => pure [k]) s
  | .singleTuple a => ((calls.lookup i a) >>= fun k => pure [k]) s
  | .generic =>
    match prepare calls inds i s with
    | none => none
    | some (.error e, after) => some (.error e, after)
    | some (.ok (coord, tail, next), ready) =>
      prepend coord (recurse calls tail next ready)
partial_fixpoint

private def Recursion (reasonable : Bool) : Prop :=
  ∀ (H C A I K : Type) (calls : Calls H C A I K) (inds : C) (i : I) (s : H)
    (axes : C → List (Int × Int)),
    (reasonable = true → ReasonableAxes (axes inds)) → calls.classify inds = .generic →
    let actual := recurse calls inds i s
    (∀ e after, prepare calls inds i s = some (.error e, after) → actual = some (.error e, after)) ∧
    (∀ coordinate tail next ready,
      prepare calls inds i s = some (.ok (coordinate, tail, next), ready) →
      ∀ result after, recurse calls tail next ready = some (result, after) →
      actual = some (result.map (coordinate :: ·), after)) ∧
    (prepare calls inds i s = none → actual = none)

def recursionProp : Prop := Recursion false
def recursionRprop : Prop := Recursion true

theorem recursionProven : recursionProp := by
  intro H C A I K calls inds i s _ _ hc
  dsimp only
  rw [recurse.eq_1, hc]
  refine ⟨?_, ?_, ?_⟩
  · intro e after h
    rw [h]
  · intro coordinate tail next ready h result after hr
    rw [h]
    change prepend coordinate (recurse calls tail next ready) =
      some (result.map (coordinate :: ·), after)
    rw [hr]
    rfl
  · intro h
    rw [h]

theorem recursionRweaken : recursionProp → recursionRprop :=
  fun h H C A I K calls inds i s axes _ hc => h H C A I K calls inds i s axes
    (fun impossible => Bool.noConfusion impossible) hc

theorem recursionRproven : recursionRprop := recursionRweaken recursionProven

def entries : List Registry.Entry := [
  { id := "abstractarray-extended-3222-3227", juliaFile := "base/abstractarray.jl"
    juliaFns := ["_ind2sub_recurse(inds, ind)"]
    source := "base/abstractarray.jl:3217-3232"
    statement := "Queries the head, divides by its length, and computes the local coordinate before calling tail. Successful recursion prepends exactly that coordinate. The first failure retains its effects, and nontermination is represented without a depth limit."
    status := .proven, prop := ``recursionProp, thm := some ``recursionProven
    rstatus := .proven, rprop := some ``recursionRprop, rweaken := some ``recursionRweaken
    rthm := some ``recursionRproven }]

end JuliaLean.Proofs.base.abstractarray.ExtendedSubscriptRecursion
