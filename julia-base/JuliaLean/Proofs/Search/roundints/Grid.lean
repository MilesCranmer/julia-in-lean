import JuliaLean.Core
import JuliaLean.Registry.Types

/-!
Finite input sets shared by the rounding and integer searches.
These definitions enumerate tests; they make no claim that a finite test proves
a universal property. The integer edge grid includes all representable neighbours
of positive and negative powers of two and ten, as well as the type endpoints.
-/

namespace JuliaLean.Proofs.Search.roundints

open JuliaLean

def integerTypes : List IntTy :=
  [.i8, .u8, .i16, .u16, .i32, .u32, .i64, .u64, .i128, .u128]

/-- Every bit pattern, in unsigned bit-pattern order, for either eight-bit type. -/
def byteInputs (t : IntTy) : List (JInt t) :=
  (List.range 256).map (fun (n : Nat) => JInt.wrap t (n : Int))

def integerEdgeValues (t : IntTy) : List Int :=
  let powers := (List.range 129).map (fun k => (2 : Int) ^ k) ++
    (List.range 40).map (fun k => (10 : Int) ^ k)
  let nearby := powers.flatMap (fun p => [p - 1, p, p + 1, -p - 1, -p, -p + 1])
  ([t.min, t.min + 1, t.min + 2, t.max - 2, t.max - 1, t.max,
    -2, -1, 0, 1, 2] ++ nearby).filter
      (fun z => decide (t.min ≤ z ∧ z ≤ t.max)) |>.eraseDups

def integerEdgeInputs (t : IntTy) : List (JInt t) :=
  (integerEdgeValues t).map (JInt.wrap t)

structure SearchSummary where
  tested : Nat := 0
  failures : Nat := 0
  first : List String := []
  deriving Repr

def SearchSummary.add (s : SearchSummary) (pass : Bool) (description : String)
    (keep : Nat := 12) : SearchSummary :=
  { tested := s.tested + 1
    failures := s.failures + if pass then 0 else 1
    first := if pass || s.first.length ≥ keep then s.first else s.first ++ [description] }

def SearchSummary.combine (a b : SearchSummary) : SearchSummary :=
  { tested := a.tested + b.tested
    failures := a.failures + b.failures
    first := (a.first ++ b.first).take 12 }

end JuliaLean.Proofs.Search.roundints
