import JuliaLean.Proofs.Search.roundints.SquareRoot

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

def IsqrtNativeFloorReasonable : Prop :=
  ∀ (W : Type) (t : IntTy) (x : JInt t) (world : W),
    ReasonableJInt x →
    if x.val < 0 then
      ∃ message, isqrtNative x world = some (.error (.jl (.domainError message), world))
    else
      ∃ result, isqrtNative x world = some (.ok (result, world)) ∧
        0 ≤ result.val ∧ result.val * result.val ≤ x.val ∧
        x.val < (result.val + 1) * (result.val + 1)

theorem IsqrtNativeFloorReasonable_weaken :
    IsqrtNativeFloor → IsqrtNativeFloorReasonable := by
  intro h W t x world _
  apply h

theorem IsqrtNativeFloorReasonable_proven : IsqrtNativeFloorReasonable :=
  IsqrtNativeFloorReasonable_weaken JuliaLean.Proofs.Search.roundints.isqrtNativeFloor_proven

end JuliaLean.Proofs.base.intfuncs.Models2Group16
