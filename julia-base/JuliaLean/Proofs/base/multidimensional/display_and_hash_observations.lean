import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Registry

inductive PairsShowEvent (E IO TypeObject Rendered Value : Type) where
  | interpolate (initialPart : String) (typeObject : TypeObject) (suffix : String)
      (reply : Except E Rendered)
  | print (io : IO) (rendered : Rendered) (reply : Except E Value)

def observePairsShowOps {E S IO TypeObject Rendered Value : Type}
    (ops : PairsShowOps (DimensionObservationM E S) IO TypeObject Rendered Value) :
    PairsShowOps
      (DimensionObservationM E
        (S × List (S × S × PairsShowEvent E IO TypeObject Rendered Value)))
      IO TypeObject Rendered Value where
  interpolate := fun initialPart typeObject suffix =>
    observeDimensionAction (ops.interpolate initialPart typeObject suffix)
      (.interpolate initialPart typeObject suffix)
  print := fun io rendered => observeDimensionAction (ops.print io rendered) (.print io rendered)

/-- Display provenance, independent of interpolation and IO implementations:
formatting observes the actual static type object between the fixed literal
parts; its actual returned object reaches the original stream exactly once.
The result is the final print result, and the first error retains its mutation
while suppressing later output. -/
def PairsShowTrace {E S IO TypeObject Rendered Value : Type}
    (initialPart : String) (io : IO) (typeObject : TypeObject)
    (initial final : S) (result : Except E Value)
    (records : List (S × S × PairsShowEvent E IO TypeObject Rendered Value)) : Prop :=
  (∃ error, result = .error error ∧
    records = [(initial, final, .interpolate initialPart typeObject ")" (.error error))]) ∨
  (∃ rendered middle, records =
    [(initial, middle, .interpolate initialPart typeObject ")" (.ok rendered)),
     (middle, final, .print io rendered result)])

/-- Both ordinary Pairs showarg overloads retain the same exact static T
binding and stream and never inspect the pair payload or toplevel argument.
The interpolation and print methods may return nonstandard objects, mutate
shared IO state, fail, or diverge. No formatting-correctness or purity premise
is imposed. Source: base/multidimensional.jl:1839-1844. -/
def PairsOrdinaryShowObservations : Prop :=
  ∀ (E S IO TypeObject Pair Top Rendered Value : Type)
    (ops : PairsShowOps (DimensionObservationM E S) IO TypeObject Rendered Value)
    (io : IO) (typeObject : TypeObject) (pair replacement : Pair)
    (toplevel replacementTop : Top) (initial : S),
    let observed := observePairsShowOps ops
    let result := (showPairsOrdinaryOpen observed io typeObject pair toplevel).run (initial, [])
    result = (showPairsOrdinaryOpen observed io typeObject replacement replacementTop).run (initial, []) ∧
    match result with
    | none => True
    | some (reply, (final, records)) =>
        PairsShowTrace "pairs(::" io typeObject initial final reply records

theorem pairsOrdinaryShowObservations_proven :
    Models2Group3.PairsOrdinaryShowObservations := by
  intro E S IO TypeObject Pair Top Rendered Value ops io typeObject pair replacement toplevel replacementTop initial
  refine ⟨rfl, ?_⟩
  unfold Models2Group3.showPairsOrdinaryOpen Models2Group3.observePairsShowOps
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.interpolate "pairs(::" typeObject ")").run initial with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e => exact Or.inl ⟨e, rfl, rfl⟩
      | ok rendered =>
          dsimp only
          rw [observeDimensionAction_run]
          cases (ops.print io rendered).run s1 with
          | none => trivial
          | some p2 => exact Or.inr ⟨rendered, s1, rfl⟩

/-- Cartesian-vector Pairs use the literal IndexCartesian marker before the
actual static T binding. All callback choices, arbitrary return values, shared
mutations and errors remain in the domain; changing the unused pair/toplevel
values cannot affect this selected method. Source:1839-1848, specifically1846. -/
def PairsCartesianVectorShowObservations : Prop :=
  ∀ (E S IO TypeObject Pair Top Rendered Value : Type)
    (ops : PairsShowOps (DimensionObservationM E S) IO TypeObject Rendered Value)
    (io : IO) (typeObject : TypeObject) (pair replacement : Pair)
    (toplevel replacementTop : Top) (initial : S),
    let observed := observePairsShowOps ops
    let result := (showPairsCartesianVectorOpen observed io typeObject pair toplevel).run (initial, [])
    result = (showPairsCartesianVectorOpen observed io typeObject replacement replacementTop).run (initial, []) ∧
    match result with
    | none => True
    | some (reply, (final, records)) =>
        PairsShowTrace "pairs(IndexCartesian(), ::" io typeObject initial final reply records

theorem pairsCartesianVectorShowObservations_proven :
    Models2Group3.PairsCartesianVectorShowObservations := by
  intro E S IO TypeObject Pair Top Rendered Value ops io typeObject pair replacement toplevel replacementTop initial
  refine ⟨rfl, ?_⟩
  unfold Models2Group3.showPairsCartesianVectorOpen Models2Group3.observePairsShowOps
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.interpolate "pairs(IndexCartesian(), ::" typeObject ")").run initial with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e => exact Or.inl ⟨e, rfl, rfl⟩
      | ok rendered =>
          dsimp only
          rw [observeDimensionAction_run]
          cases (ops.print io rendered).run s1 with
          | none => trivial
          | some p2 => exact Or.inr ⟨rendered, s1, rfl⟩

/-- Zero-rank Cartesian reference access has no coordinates to inspect. The
actual zero-index getter receives the original shared reference once and its
entire result/error/state transition survives; the setter is never reached.
This includes all Ref subtypes. Source:base/multidimensional.jl:1992. -/
def RefCartesianGetObservations : Prop :=
  ∀ (E S Ref Value Read Write : Type)
    (ops : RefCartesianOps (DimensionObservationM E S) Ref Value Read Write)
    (ref : Ref) (initial : S),
    let observed : RefCartesianOps
        (DimensionObservationM E
          (S × List (S × S × Sum (Ref × Except E Read) (Ref × Value × Except E Write))))
        Ref Value Read Write := {
      get := fun actual => observeDimensionAction (ops.get actual) (fun reply => .inl (actual, reply))
      set := fun actual value => observeDimensionAction (ops.set actual value)
        (fun reply => .inr (actual, value, reply)) }
    match (refGetCartesianZeroOpen observed ref).run (initial, []) with
    | none => True
    | some (reply, (final, records)) => records = [(initial, final, .inl (ref, reply))]

theorem refCartesianGetObservations_proven :
    Models2Group3.RefCartesianGetObservations := by
  intro E S Ref Value Read Write ops ref initial
  unfold Models2Group3.refGetCartesianZeroOpen Models2Group3.observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.get ref).run initial with
  | none => trivial
  | some _ => rfl

/-- Zero-rank reference assignment retains both reference and untyped value
identities, performs exactly one actual setter call, and returns its raw result.
The getter is never called. Aliases and mutation before arbitrary exceptions
remain in the single state. Source:base/multidimensional.jl:1993. -/
def RefCartesianSetObservations : Prop :=
  ∀ (E S Ref Value Read Write : Type)
    (ops : RefCartesianOps (DimensionObservationM E S) Ref Value Read Write)
    (ref : Ref) (value : Value) (initial : S),
    let observed : RefCartesianOps
        (DimensionObservationM E
          (S × List (S × S × Sum (Ref × Except E Read) (Ref × Value × Except E Write))))
        Ref Value Read Write := {
      get := fun actual => observeDimensionAction (ops.get actual) (fun reply => .inl (actual, reply))
      set := fun actual argument => observeDimensionAction (ops.set actual argument)
        (fun reply => .inr (actual, argument, reply)) }
    match (refSetCartesianZeroOpen observed ref value).run (initial, []) with
    | none => True
    | some (reply, (final, records)) => records = [(initial, final, .inr (ref, value, reply))]

theorem refCartesianSetObservations_proven :
    Models2Group3.RefCartesianSetObservations := by
  intro E S Ref Value Read Write ops ref value initial
  unfold Models2Group3.refSetCartesianZeroOpen Models2Group3.observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.set ref value).run initial with
  | none => trivial
  | some _ => rfl

/-- Independent word-level description of the hash seed transformation: each
of the 64 output bits is one precisely when the corresponding input bit differs
from the fixed platform seed bit. This does not invoke the model's xor helper. -/
def ArrayHashSeedBits (input forwarded : JInt .u64) : Prop :=
  ∀ bit : Nat, bit < 64 →
    forwarded.val.toNat.testBit bit =
      ((input.val.toNat.testBit bit) != ((0x7e2d6fb6448beb77 : Nat).testBit bit))

/-- The fixed native UInt seed is correct on the pinned 64-bit platform. Every
input UInt, including the extreme values, is transformed bitwise before the
one actual hash_shaped call on the original array; no iteration, extra callback
or return-type assertion is introduced. That selected target may return any
value or throw after any shared mutation. Source:base/multidimensional.jl:2122-2123. -/
def ArrayHashObservations : Prop :=
  arrayHashSeed64.val = (0x7e2d6fb6448beb77 : Int) ∧
  ∀ (E S A Value : Type)
    (ops : ArrayHashOps (DimensionObservationM E S) A Value)
    (array : A) (seed : JInt .u64) (initial : S),
    let observed : ArrayHashOps
        (DimensionObservationM E (S × List (S × S × (A × JInt .u64 × Except E Value))))
        A Value := {
      hashShaped := fun actual forwarded =>
        observeDimensionAction (ops.hashShaped actual forwarded)
          (fun reply => (actual, forwarded, reply)) }
    match (hashArrayOpen observed array seed).run (initial, []) with
    | none => True
    | some (reply, (final, records)) =>
        ∃ forwarded, ArrayHashSeedBits seed forwarded ∧
          records = [(initial, final, (array, forwarded, reply))]

private theorem uint64_pattern (x : JInt .u64) :
    JuliaLean.Proofs.base.int.pattern x = x.val.toNat := by
  unfold JuliaLean.Proofs.base.int.pattern
  have hx := x.property
  have hlo : 0 ≤ x.val := hx.1
  have hhi : x.val < ((2 ^ IntTy.u64.bits : Nat) : Int) := by
    have := hx.2
    simp [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at *
    omega
  rw [Int.emod_eq_of_lt hlo hhi]

private theorem hashSeedBits (seed : JInt .u64) :
    ArrayHashSeedBits seed (JuliaLean.base.int.xor_int seed arrayHashSeed64) := by
  intro bit _
  have h := JuliaLean.Proofs.base.int.bitOf_bxor seed arrayHashSeed64 bit
  simp only [JuliaLean.Proofs.base.int.bitOf_eq, uint64_pattern] at h
  have hs : arrayHashSeed64.val = (0x7e2d6fb6448beb77 : Int) := by decide
  have hb : ∀ a b : Bool, (a ^^ b) = (a != b) := by decide
  simpa [JuliaLean.base.int.bxor, hs, hb] using h

theorem arrayHashObservations_proven : ArrayHashObservations := by
  refine ⟨by decide, ?_⟩
  intro E S A Value ops array seed initial
  unfold hashArrayOpen observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.hashShaped array (JuliaLean.base.int.xor_int seed arrayHashSeed64)).run initial with
  | none => trivial
  | some pair =>
    rcases pair with ⟨reply, final⟩
    exact ⟨_, hashSeedBits seed, rfl⟩

def LateEntries : List Entry := [
  { id := "multidimensional-pairs-ordinary-show-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.showarg(io::IO, r::Iterators.Pairs{<:Integer,<:Any,<:Any,T}, toplevel) where T<:Union{AbstractVector,Tuple}", "Base.showarg(io::IO, r::Iterators.Pairs{<:CartesianIndex,<:Any,<:Any,T}, toplevel) where T<:AbstractArray"],
    statement := "Both ordinary Pairs display methods interpolate the actual static type between exact literal parts, then print the actual result once to the original stream; unused pair/toplevel values are irrelevant and all returns, errors and shared IO effects survive.",
    source := "base/multidimensional.jl:1839-1844", status := .proven, prop := ``PairsOrdinaryShowObservations, thm := some ``pairsOrdinaryShowObservations_proven },
  { id := "multidimensional-pairs-cartesian-vector-show-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.showarg(io::IO, r::Iterators.Pairs{<:CartesianIndex,<:Any,<:Any,T}, toplevel) where T<:AbstractVector"],
    statement := "Cartesian-vector Pairs display preserves the exact IndexCartesian prefix, static type binding and stream, performs interpolation before print, ignores pair/toplevel payloads, and retains arbitrary results and first errors with their mutations.",
    source := "base/multidimensional.jl:1846-1848", status := .proven, prop := ``PairsCartesianVectorShowObservations, thm := some ``pairsCartesianVectorShowObservations_proven },
  { id := "multidimensional-ref-cartesian-get-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex(b::Ref, ::CartesianIndex{0})"],
    statement := "Zero-rank Cartesian reference access invokes only the actual zero-index getter once on the original shared reference and preserves its arbitrary result, exception and state transition.",
    source := "base/multidimensional.jl:1992", status := .proven, prop := ``RefCartesianGetObservations, thm := some ``refCartesianGetObservations_proven },
  { id := "multidimensional-ref-cartesian-set-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["setindex!(b::Ref, x, ::CartesianIndex{0})"],
    statement := "Zero-rank Cartesian reference assignment invokes only the selected setter once with original reference/value identities and preserves its raw result, arbitrary exception and shared mutations.",
    source := "base/multidimensional.jl:1993", status := .proven, prop := ``RefCartesianSetObservations, thm := some ``refCartesianSetObservations_proven },
  { id := "multidimensional-array-hash-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["hash(A::AbstractArray, h::UInt)"],
    statement := "Array hashing flips precisely the bits selected by the pinned UInt64 seed before one hash_shaped call on the original array; all UInt inputs, arbitrary callback returns, exceptions and shared-state transitions are retained.",
    source := "base/multidimensional.jl:2122-2123", status := .proven, prop := ``ArrayHashObservations, thm := some ``arrayHashObservations_proven,
    notes := "Closed native xor is characterized by 64 independent bit relations; the actual AbstractArray-selected hash_shaped target is quantified without correctness laws." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3
