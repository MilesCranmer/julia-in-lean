import JuliaLean.Reasonable
import JuliaLean.base.bitarray

namespace JuliaLean.Proofs.base.bitarray.Part1Reasonable

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models1Group15

/-- Bounds on every numerical field of an input BitArray header. -/
def ArrayInput {N : Nat} (B : BitArray N) : Prop :=
  ReasonableInt (Int.ofNat N) ∧
  ReasonableInt (Int.ofNat B.chunks) ∧
  ReasonableJInt B.len ∧
  ReasonableInt (Int.ofNat B.dims.length) ∧
  (∀ d ∈ B.dims, ReasonableJInt d)

/-- Bounds on existing input storage, including offsets, capacities and words. -/
def HeapInput {t : IntTy} (s : MutableMemory (JInt t)) : Prop :=
  ReasonableInt (Int.ofNat s.memories.length) ∧
  ReasonableInt (Int.ofNat s.arrays.length) ∧
  (∀ slots ∈ s.memories,
    ReasonableInt (Int.ofNat slots.length) ∧
    ∀ word : JInt t, some word ∈ slots → ReasonableJInt word) ∧
  (∀ header ∈ s.arrays,
    ReasonableInt (Int.ofNat header.reference.1) ∧
    ReasonableJInt header.reference.2 ∧ ReasonableJInt header.size)

/-- Newly allocated words are outputs, so the raw-word callback is unrestricted. -/
def RuntimeInput (runtime : AllocationData) : Prop :=
  ReasonableInt (Int.ofNat runtime.emptyMemory)

def ReferenceInput {N : Nat} (r : Ref N) : Prop :=
  ReasonableInt (Int.ofNat r.identity)

def ObjectInput (s : ObjectState) : Prop :=
  HeapInput s.memory ∧
  ReasonableInt (Int.ofNat s.objects.length) ∧
  (∀ object ∈ s.objects, ArrayInput object.2)

end JuliaLean.Proofs.base.bitarray.Part1Reasonable

namespace JuliaLean.Proofs.base.bitarray.Part1Reasonable

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.Float JuliaLean.Promotion

def ScalarInput : JuliaLean.base.bitarray.Models1Group16.ScalarItem → Prop
  | .boolean _ => True
  | .integer _ value => ReasonableJInt value

/-- Reasonability belongs to the original source value, including on conversion
failure. The first branch leaves types with no represented numeric observation
unrestricted; the other branches use the supplied numeric predicates directly.
Conversion results and all operation outputs remain unrestricted. -/
def OriginalNumericInput {X : Type} (input : X) : Prop :=
  (X ≠ Int ∧ X ≠ Nat ∧ (∀ t : IntTy, X ≠ JInt t) ∧
    X ≠ JuliaLean.Float.F64 ∧ (∀ f : Fmt, X ≠ Fl f)) ∨
  (∃ value : Int, HEq input value ∧ ReasonableInt value) ∨
  (∃ value : Nat, HEq input value ∧ ReasonableInt (value : Int)) ∨
  (∃ (t : IntTy) (value : JInt t), HEq input value ∧ ReasonableJInt value) ∨
  (∃ value : JuliaLean.Float.F64, HEq input value ∧ ReasonableF64 value) ∨
  (∃ (f : Fmt) (value : Fl f), HEq input value ∧ ReasonableFl value)

end JuliaLean.Proofs.base.bitarray.Part1Reasonable
