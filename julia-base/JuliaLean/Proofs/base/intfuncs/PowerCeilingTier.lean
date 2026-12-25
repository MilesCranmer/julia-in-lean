import JuliaLean.Proofs.base.intfuncs
import JuliaLean.Proofs.Search.roundints.PowersIdempotent

namespace JuliaLean.Proofs.Search.roundints.Powers

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs

def NextIdempotentReasonable : Prop :=
  ∀ (t : IntTy) (log : JInt .i64 → JInt t → Jl Int) (x y : JInt t),
    ReasonableJInt x →
    0 < x.val → 0 < y.val →
    nextpowBits log (JuliaLean.base.int.lit .i64 2) x = .ok y.val →
    nextpowBits log (JuliaLean.base.int.lit .i64 2) y = .ok y.val

theorem NextIdempotentReasonable_weaken : NextIdempotent → NextIdempotentReasonable := by
  intro h t log x y _
  apply h

theorem NextIdempotentReasonable_proven : NextIdempotentReasonable := by
  intro t log x y _ hx hy hxy
  exact JuliaLean.Proofs.Search.roundints.PowersIdempotent.nextIdempotent_proven t log x y hx hy hxy

end JuliaLean.Proofs.Search.roundints.Powers

namespace JuliaLean.Proofs.base.intfuncs.PowerCeilingTier

open JuliaLean.Registry

def entries : List Entry := [
  { id := "roundints-powers-next-idempotent", juliaFile := "base/intfuncs.jl",
    juliaFns := ["nextpow"], statement := "A positive power-of-two ceiling result is fixed by another ceiling call.",
    source := "docstring base/intfuncs.jl:626-631", status := .proven,
    prop := ``JuliaLean.Proofs.Search.roundints.Powers.NextIdempotent,
    thm := some ``JuliaLean.Proofs.Search.roundints.PowersIdempotent.nextIdempotent_proven,
    rprop := some ``JuliaLean.Proofs.Search.roundints.Powers.NextIdempotentReasonable,
    rweaken := some ``JuliaLean.Proofs.Search.roundints.Powers.NextIdempotentReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.Search.roundints.Powers.NextIdempotentReasonable_proven }
]

end JuliaLean.Proofs.base.intfuncs.PowerCeilingTier

