import JuliaLean.Core
import JuliaLean.Registry.Types

/-!
Finite grids shared by the rational searches. These are test inputs,
not replacements for Julia arithmetic and not premises of the properties.

For either eight-bit type every representable integer occurs. Wider grids
contain both endpoints and their two inner neighbours, zero, one, minus
one when representable, and every representable signed power of two or ten
with its immediate neighbours. Values outside the component type are
discarded before constructing a model integer.
-/

namespace JuliaLean.Proofs.Search.rational

open JuliaLean

def searchTypes : List IntTy :=
  [.i8, .u8, .i16, .u16, .i32, .u32, .i64, .u64, .i128, .u128]

def searchWideGrid (t : IntTy) : List Int :=
  let endpoints := [t.min, t.min + 1, t.min + 2,
    t.max - 2, t.max - 1, t.max, 0, 1, -1]
  let powers := (List.range (t.bits + 1)).flatMap fun k =>
    let a : Int := 2 ^ k
    let b : Int := 10 ^ k
    [a - 1, a, a + 1, -a - 1, -a, -a + 1,
     b - 1, b, b + 1, -b - 1, -b, -b + 1]
  ((endpoints ++ powers).filter fun x => decide (t.min ≤ x ∧ x ≤ t.max)).eraseDups

def searchGrid (t : IntTy) : List Int :=
  if t.bits = 8 then
    (List.range 256).map fun k => t.min + Int.ofNat k
  else searchWideGrid t

def searchIntegerGrid (t : IntTy) : List (JInt t) :=
  (searchGrid t).map (JInt.wrap t)

def searchRoundingNames : List String :=
  ["RoundToZero", "RoundDown", "RoundUp", "RoundNearest",
   "RoundNearestTiesAway", "RoundNearestTiesUp", "RoundFromZero"]

structure SearchCounts where
  inputs : Nat := 0
  checks : Nat := 0
  failures : Nat := 0
  unavailable : Nat := 0
  examples : List String := []
  deriving Repr, Inhabited

def SearchCounts.record (s : SearchCounts) (label : String) (ok : Bool) : SearchCounts :=
  { s with
    checks := s.checks + 1
    failures := s.failures + if ok then 0 else 1
    examples := if ok || s.examples.length ≥ 12 then s.examples
      else s.examples ++ [label] }

def searchGridSizes : List (String × Nat × Nat) :=
  searchTypes.map fun t => (t.name, (searchGrid t).length, (searchGrid t).length ^ 2)

end JuliaLean.Proofs.Search.rational
