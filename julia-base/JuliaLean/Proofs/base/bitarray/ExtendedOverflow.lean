import JuliaLean.base.bitarray
import JuliaLean.base.iterators
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedOverflow

open JuliaLean.Reasonable

-- base/bitarray.jl:1677-1680 on a positive axis. Subtract one from i1 for
-- the zero-based residual; the second component counts increments of i2.
private def carry (value width : Nat) (positive : 0 < width) : Nat × Nat :=
  if h : width ≤ value then
    let (rem, count) := carry (value - width) width positive
    (rem, count + 1)
  else (value, 0)
termination_by value
decreasing_by omega

private theorem carry_eq (value width : Nat) (positive : 0 < width) :
    carry value width positive = (value % width, value / width) := by
  rw [carry]
  split
  · rename_i enough
    rw [carry_eq (value - width) width positive, Nat.mod_eq_sub_mod enough,
      Nat.div_eq_sub_div positive enough]
  · rename_i smaller
    rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
termination_by value
decreasing_by omega

private def CarryContract (reasonable : Bool) : Prop :=
  ∀ (coordinate width : Nat) (positive : 0 < width),
    (reasonable = true → ReasonableAxes [(1, width)]) →
    let (rem, count) := carry coordinate width positive
    (1 ≤ rem + 1 ∧ rem + 1 ≤ width) ∧ coordinate = width * count + rem

def carryProp : Prop := CarryContract false
def carryRprop : Prop := CarryContract true

theorem carryProven : carryProp := by
  intro coordinate width positive _
  rw [carry_eq]
  dsimp only
  have bound := Nat.mod_lt coordinate positive
  exact ⟨⟨by omega, by omega⟩, (by simpa only [Nat.add_comm] using (Nat.mod_add_div coordinate width).symm)⟩

theorem carryRweaken : carryProp → carryRprop :=
  fun h coord width positive _ => h coord width positive (fun impossible => Bool.noConfusion impossible)

theorem carryRproven : carryRprop := carryRweaken carryProven

private abbrev Run (S A : Type) := JuliaLean.base.iterators.Exec JuliaLean.base.array.Error S A

private structure OverflowOps (S V Tail Shape : Type) where
  emptyTuple : Tail → Bool
  first : Tail → Run S V
  tail : Tail → Run S Tail
  width : Shape → Run S V
  nextShape : Shape → Run S Shape
  greater : V → V → Run S Bool
  sub : V → V → Run S V
  increment : V → Run S V

private def step {S V Tail Shape : Type} (ops : OverflowOps S V Tail Shape)
    (dims : Shape) (a b : V) : Run S (Option (V × V)) := do
  if ← ops.greater a (← ops.width dims) then
    let a ← ops.sub a (← ops.width dims)
    let b ← ops.increment b
    pure (some (a, b))
  else pure none

private def runCarry {S V Tail Shape : Type} (ops : OverflowOps S V Tail Shape)
    (dims : Shape) (a b : V) (s : S) :
    Option (Except JuliaLean.base.array.Error (V × V) × S) :=
  match step ops dims a b s with
  | none => none
  | some (.error e, after) => some (.error e, after)
  | some (.ok none, after) => some (.ok (a, b), after)
  | some (.ok (some (a, b)), after) => runCarry ops dims a b after
partial_fixpoint

private def descend {S V Tail Shape : Type} (ops : OverflowOps S V Tail Shape)
    (a : V) (rest : Tail) (dims : Shape) : Run S (V × V × Tail × Shape) := do
  let b ← ops.first rest
  let (a, b) ← runCarry ops dims a b
  let rest ← ops.tail rest
  let dims ← ops.nextShape dims
  return (a, b, rest, dims)

private def runOverflow {S V Tail Shape : Type} (ops : OverflowOps S V Tail Shape)
    (a : V) (rest : Tail) (dims : Shape) (rev : List V) (s : S) :
    Option (Except JuliaLean.base.array.Error (List V) × S) :=
  if ops.emptyTuple rest then some (.ok ((a :: rev).reverse), s)
  else
    match descend ops a rest dims s with
    | none => none
    | some (.error e, after) => some (.error e, after)
    | some (.ok (a, b, rest, dims), after) => runOverflow ops b rest dims (a :: rev) after
partial_fixpoint

private def Overflow (reasonable : Bool) : Prop :=
  ∀ (S V Tail Shape : Type) (ops : OverflowOps S V Tail Shape) (a b : V)
    (rest : Tail) (dims : Shape) (s : S) (axes : List (Int × Int)),
    (reasonable = true → ReasonableAxes axes) →
    (∀ after, step ops dims a b s = some (.ok none, after) →
      runCarry ops dims a b s = some (.ok (a, b), after)) ∧
    (∀ after a' b', step ops dims a b s = some (.ok (some (a', b')), after) →
      runCarry ops dims a b s = runCarry ops dims a' b' after) ∧
    (∀ after error, descend ops a rest dims s = some (.error error, after) →
      ops.emptyTuple rest = false →
      runOverflow ops a rest dims [] s = some (.error error, after))

def overflowProp : Prop := Overflow false
def overflowRprop : Prop := Overflow true

theorem overflowProven : overflowProp := by
  intro S V Tail Shape ops a b rest dims s _ _
  refine ⟨?_, ?_, ?_⟩
  · intro after h
    rw [runCarry.eq_1, h]
  · intro after a' b' h
    rw [runCarry.eq_1, h]
  · intro after error h none
    simp only [runOverflow.eq_1, none, Bool.false_eq_true, ite_false, h]

theorem overflowRweaken : overflowProp → overflowRprop :=
  fun h S V T Shape ops a b rest dims s axes _ =>
    h S V T Shape ops a b rest dims s axes (fun impossible => Bool.noConfusion impossible)

theorem overflowRproven : overflowRprop := overflowRweaken overflowProven

def entries : List JuliaLean.Registry.Entry := [
  { id := "bitarray-extended-1675-1683", juliaFile := "base/bitarray.jl"
    juliaFns := ["_overflowind(i1, irest, size)"], source := "base/bitarray.jl:1675-1683"
    statement := "Each successful subtraction and increment advances the carry once. The loop stops before either operation when the coordinate no longer exceeds the width; errors preserve the current state. An infinite carry is represented without a limit."
    status := .proven, prop := ``overflowProp, thm := some ``overflowProven
    rprop := some ``overflowRprop, rweaken := some ``overflowRweaken
    rstatus := .proven, rthm := some ``overflowRproven },
  { id := "bitarray-extended-1675-1683-positive-carry", juliaFile := "base/bitarray.jl"
    juliaFns := ["_overflowind(i1, irest, size)"], source := "base/bitarray.jl:1675-1683"
    statement := "On a positive axis the subtraction loop reaches a coordinate in the one-based axis and carries exactly the quotient into the next coordinate."
    status := .proven, prop := ``carryProp, thm := some ``carryProven
    rprop := some ``carryRprop, rweaken := some ``carryRweaken
    rstatus := .proven, rthm := some ``carryRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedOverflow
