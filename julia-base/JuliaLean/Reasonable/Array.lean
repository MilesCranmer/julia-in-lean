import JuliaLean.Reasonable

/-!
Array and axis input restrictions for the reasonable-input tier of registry properties.

Extends `JuliaLean.Reasonable` to exclude offset arrays (non-1-based axes) and
stride/length-overflowing shapes while leaving outputs unrestricted:

* A reasonable axis is 1-based `OneTo(n)` (`first = 1`, `0 ≤ last ≤ 2^31`).
* Reasonable axes have every axis 1-based `OneTo`, rank at most `32`, and exact
  total element count `∏ len ≤ 2^31` (preventing native `Int64` stride and
  length wraparound).
* A reasonable shape is a list of nonnegative dimensions with exact product at
  most `2^31` (equivalently, the dimension lengths of `ReasonableAxes`).
-/

namespace JuliaLean.Reasonable

/-- A 1-based `OneTo(n)` axis with `0 ≤ n ≤ 2^31` (excludes offset arrays). -/
def ReasonableAxis (first last : Int) : Prop :=
  first = 1 ∧ 0 ≤ last ∧ last ≤ 2 ^ 31

instance (first last : Int) : Decidable (ReasonableAxis first last) :=
  inferInstanceAs (Decidable (first = 1 ∧ 0 ≤ last ∧ last ≤ 2 ^ 31))

/-- Exact total element count of a list of `(first, last)` axes. -/
def axesTotalLength (axes : List (Int × Int)) : Nat :=
  axes.foldl (fun acc a => acc * (a.2 - a.1 + 1).toNat) 1

/-- Exact total element count of a list of dimension lengths. -/
def shapeTotalLength (dims : List Int) : Nat :=
  dims.foldl (fun acc d => acc * d.toNat) 1

/-- 1-based `OneTo` axes with bounded rank and non-overflowing total element count. -/
def ReasonableAxes (axes : List (Int × Int)) : Prop :=
  axes.length ≤ 32 ∧
  (∀ a ∈ axes, ReasonableAxis a.1 a.2) ∧
  axesTotalLength axes ≤ 2 ^ 31

instance (axes : List (Int × Int)) : Decidable (ReasonableAxes axes) :=
  inferInstanceAs (Decidable (axes.length ≤ 32 ∧
    (∀ a ∈ axes, ReasonableAxis a.1 a.2) ∧
    axesTotalLength axes ≤ 2 ^ 31))

/-- Nonnegative 1-based array shape with bounded rank and total length `≤ 2^31`. -/
def ReasonableShape (dims : List Int) : Prop :=
  dims.length ≤ 32 ∧
  (∀ d ∈ dims, 0 ≤ d ∧ d ≤ 2 ^ 31) ∧
  shapeTotalLength dims ≤ 2 ^ 31

instance (dims : List Int) : Decidable (ReasonableShape dims) :=
  inferInstanceAs (Decidable (dims.length ≤ 32 ∧
    (∀ d ∈ dims, 0 ≤ d ∧ d ≤ 2 ^ 31) ∧
    shapeTotalLength dims ≤ 2 ^ 31))

/-- A reasonable 1-based array descriptor (1-based `OneTo` axes matching stored length). -/
def ReasonableArray (axes : List (Int × Int)) (dataLen : Nat) : Prop :=
  ReasonableAxes axes ∧ dataLen = axesTotalLength axes

instance (axes : List (Int × Int)) (dataLen : Nat) :
    Decidable (ReasonableArray axes dataLen) :=
  inferInstanceAs (Decidable (ReasonableAxes axes ∧ dataLen = axesTotalLength axes))

end JuliaLean.Reasonable
