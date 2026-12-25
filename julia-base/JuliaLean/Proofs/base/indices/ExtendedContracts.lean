import JuliaLean.Proofs.base.indices
import JuliaLean.base.multidimensional
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.indices.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable
open JuliaLean.base.indices JuliaLean.base.promotion
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.PromotionMetadata

private def tupleFields : PType → List PType
  | .data _ _ fields _ => fields
  | _ => []

def TupleArity : Prop :=
  ∀ promoteType left right n,
    (tupleFields (indices_promote_type promoteType left right n)).length = n + 1

theorem tupleArity_proven : TupleArity := by
  intro promoteType left right n
  simp [tupleFields, indices_promote_type, homogeneousTupleType]

inductive InputAxis where
  | oneTo (last : I64)
  | unit (first last : I64)

def InputAxis.kind : InputAxis → RangeType64
  | .oneTo _ => .oneTo
  | .unit _ _ => .unitRange

def InputAxis.bounds : InputAxis → Int × Int
  | .oneTo stop => (1, stop.val)
  | .unit lo hi => (lo.val, hi.val)

def linearRule (rank : Nat) (left right : List InputAxis) :
    Except (MethodError PType) PType :=
  let leftKinds := left.map InputAxis.kind
  let rightKinds := right.map InputAxis.kind
  promote_rule_LinearIndices
    (fun _ _ => promoteKnownHeads (leftKinds.headD .oneTo) (rightKinds.headD .oneTo))
    rank (rangeTupleType leftKinds) (rangeTupleType rightKinds)

def LinearCompatibility : Prop :=
  ∀ (left right : List InputAxis),
    left.length = right.length → left.map InputAxis.kind ≠ right.map InputAxis.kind →
    ∃ result, linearRule left.length left right = .ok result

def LinearCompatibilityReasonable : Prop :=
  ∀ (left right : List InputAxis),
    ReasonableAxes (left.map InputAxis.bounds) → ReasonableAxes (right.map InputAxis.bounds) →
    left.length = right.length → left.map InputAxis.kind ≠ right.map InputAxis.kind →
    ∃ result, linearRule left.length left right = .ok result

theorem linearCompatibility_weaken : LinearCompatibility → LinearCompatibilityReasonable :=
  fun h left right _ _ => h left right

private def witnessLeft : List InputAxis := [.unit (int 1) (int 2), .oneTo (int 2)]
private def witnessRight : List InputAxis := [.unit (int 1) (int 2), .unit (int 1) (int 2)]

theorem linearCompatibility_witness :
    linearRule 2 witnessLeft witnessRight =
      .error ⟨"indices_promote_type",
        [.value (rangeTupleType [.unitRange, .oneTo]),
         .value (rangeTupleType [.unitRange, .unitRange])]⟩ := rfl

theorem linearCompatibility_reasonable_refuted : ¬ LinearCompatibilityReasonable := by
  intro h
  obtain ⟨result, hr⟩ := h witnessLeft witnessRight
    (by decide) (by decide) rfl (by decide)
  change linearRule 2 witnessLeft witnessRight = .ok result at hr
  rw [linearCompatibility_witness] at hr
  cases hr

theorem linearCompatibility_refuted : ¬ LinearCompatibility :=
  fun h => linearCompatibility_reasonable_refuted (linearCompatibility_weaken h)

def SliceRejoin : Prop :=
  ∀ promoteType a b, pEqual (promoteType a b) (primitivePType (.int .i64)) = false →
    indexWrapperPromotion sliceType promoteType a b =
      primitivePromoteTypejoinDispatch (sliceType a) (sliceType b)

def IdentityRejoin : Prop :=
  ∀ promoteType a b, pEqual (promoteType a b) (primitivePType (.int .i64)) = false →
    indexWrapperPromotion identityUnitRangeType promoteType a b =
      primitivePromoteTypejoinDispatch (identityUnitRangeType a) (identityUnitRangeType b)

theorem sliceRejoin_proven : SliceRejoin := by
  intro promoteType a b h
  simp [indexWrapperPromotion, h]

theorem identityRejoin_proven : IdentityRejoin := by
  intro promoteType a b h
  simp [indexWrapperPromotion, h]

def entries : List Entry := [
  { id := "indices-homogeneous-tuple-arity", juliaFile := "base/indices.jl"
    juliaFns := ["indices_promote_type"]
    statement := "Promotion of nonempty homogeneous index tuples preserves arity."
    source := "base/indices.jl:492-495", status := .proven
    prop := ``TupleArity, thm := some ``tupleArity_proven },
  { id := "indices-heterogeneous-linear-promotion", juliaFile := "base/indices.jl"
    juliaFns := ["promote_rule(::Type{LinearIndices{N,R1}}, ::Type{LinearIndices{N,R2}})"]
    statement := "Distinct equal-rank LinearIndices types with built-in unit range fields admit promotion."
    source := "doc/src/manual/arrays.md, Array literals; base/indices.jl:492-498"
    status := .refuted, prop := ``LinearCompatibility, thm := some ``linearCompatibility_refuted
    rprop := some ``LinearCompatibilityReasonable, rweaken := some ``linearCompatibility_weaken
    rstatus := .refuted, rthm := some ``linearCompatibility_reasonable_refuted
    issue := "JuliaLang/julia#64773"
    notes := "The LinearIndices variant is reproduced by repro/indices-heterogeneous-cartesian-promotion.jl." },
  { id := "indices-slice-promote-wrapper-join", juliaFile := "base/indices.jl"
    juliaFns := ["promote_rule(::Type{Slice{T1}}, ::Type{Slice{T2}})"]
    statement := "If the promoted range type differs from the wrapper's element type, Slice promotion joins the wrappers."
    source := "base/indices.jl:499-500; base/range.jl:1331-1334", status := .proven
    prop := ``SliceRejoin, thm := some ``sliceRejoin_proven },
  { id := "indices-identity-promote-wrapper-join", juliaFile := "base/indices.jl"
    juliaFns := ["promote_rule(::Type{IdentityUnitRange{T1}}, ::Type{IdentityUnitRange{T2}})"]
    statement := "If the promoted range type differs from the wrapper's element type, IdentityUnitRange promotion joins the wrappers."
    source := "base/indices.jl:501-502; base/range.jl:1331-1334", status := .proven
    prop := ``IdentityRejoin, thm := some ``identityRejoin_proven }
]

end JuliaLean.Proofs.base.indices.ExtendedContracts
