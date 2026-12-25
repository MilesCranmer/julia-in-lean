import JuliaLean.base.twiceprecision
import JuliaLean.base.special.exp
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.twiceprecision.ExtendedTailContracts

open JuliaLean.Promotion JuliaLean.base.twiceprecision JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableFl)

private def expPair (x : TwicePrecision F64) : F64 :=
  expAllowingTwice64 (fun hi lo _ => JuliaLean.base.special.exp.expImpl64Lo hi lo .e) () x

private def zeroPair (hi lo : Bool) : TwicePrecision F64 := ⟨Fl.zero hi, Fl.zero lo⟩

def ExpSignedZeroParts : Prop := ∀ hi lo, (expPair (zeroPair hi lo)).toBits = 0x3ff0000000000000

def ExpSignedZeroPartsReasonable : Prop := ∀ hi lo,
  ReasonableFl (zeroPair hi lo).hi → ReasonableFl (zeroPair hi lo).lo →
  (expPair (zeroPair hi lo)).toBits = 0x3ff0000000000000

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem expSignedZeroParts_proven : ExpSignedZeroParts := by
  intro hi lo
  cases hi <;> cases lo <;> decide +kernel

theorem expSignedZeroParts_weaken : ExpSignedZeroParts → ExpSignedZeroPartsReasonable :=
  fun h hi lo _ _ => h hi lo

theorem expSignedZeroParts_reasonable : ExpSignedZeroPartsReasonable :=
  expSignedZeroParts_weaken expSignedZeroParts_proven

def entries : List Entry := [
  { id := "twiceprecision-exp-signed-zero-parts", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["_exp_allowing_twice64(::TwicePrecision{Float64})"], source := "base/twiceprecision.jl:795",
    statement := "The exponential of any pair of signed binary64 zero components is exactly one.",
    status := .proven, prop := ``ExpSignedZeroParts, thm := some ``expSignedZeroParts_proven,
    rprop := some ``ExpSignedZeroPartsReasonable, rstatus := .proven,
    rweaken := some ``expSignedZeroParts_weaken, rthm := some ``expSignedZeroParts_reasonable }
]

end JuliaLean.Proofs.base.twiceprecision.ExtendedTailContracts
