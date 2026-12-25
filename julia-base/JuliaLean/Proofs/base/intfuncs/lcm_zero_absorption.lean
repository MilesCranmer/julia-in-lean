import JuliaLean.base.intfuncs
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.lcm_zero_absorption

open JuliaLean JuliaLean.base.intfuncs

/-- The documented n-argument LCM is zero whenever any argument is zero.
Source promise: base/intfuncs.jl:98-101; implementation: base/intfuncs.jl:162
at f755f49a9e41380d7da126b3c1db9fe7f83dd027. All inputs are fixed-width
integers; the result zero is representable at every width. -/
def LcmZeroAbsorption : Prop :=
  ∀ (t : IntTy) (a b c : JInt t) (cs : List (JInt t)),
    (∃ x ∈ a :: b :: c :: cs, x.val = 0) →
    (lcm_Nary lcmBits
      (lcm_Unary (gcd_Unary_Integer JuliaLean.base.checked.checkedAbsBits))
      a b (c :: cs)).map Subtype.val = .ok 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lcmZeroAbsorption_refuted : ¬ LcmZeroAbsorption := by
  intro h
  let a := JuliaLean.base.int.lit .i8 0
  let b := JuliaLean.base.int.lit .i8 64
  let c := JuliaLean.base.int.lit .i8 3
  have hzero : ∃ x ∈ a :: b :: c :: [], x.val = 0 :=
    ⟨a, by simp, by decide⟩
  have hresult := h .i8 a b c [] hzero
  have hfailed : ((lcm_Nary lcmBits
      (lcm_Unary (gcd_Unary_Integer JuliaLean.base.checked.checkedAbsBits))
      a b [c]).map Subtype.val).isOk = false := by decide
  rw [hresult] at hfailed
  exact Bool.noConfusion hfailed

open JuliaLean JuliaLean.base.intfuncs JuliaLean.Reasonable

private theorem appendix_lcm64_3_overflows :
    JuliaLean.Proofs.base.intfuncs.overflowError
      (lcmBits (JuliaLean.base.int.lit .i8 64) (JuliaLean.base.int.lit .i8 3)) := by
  have h := JuliaLean.Proofs.base.intfuncs.opusBinGcd.lcmExact_proven .i8
    (JuliaLean.base.int.lit .i8 64) (JuliaLean.base.int.lit .i8 3)
  have hm : JuliaLean.Proofs.base.intfuncs.lcmMath
      (JuliaLean.base.int.lit .i8 64).val
      (JuliaLean.base.int.lit .i8 3).val = 192 := by decide
  have hf : ¬ JuliaLean.Proofs.base.intfuncs.fits .i8 192 := by decide
  rw [hm] at h
  simpa only [JuliaLean.Proofs.base.intfuncs.ExactOrOverflow, if_neg hf] using h

private theorem appendix_lcm64_3_error :
    ∃ error, lcmBits (JuliaLean.base.int.lit .i8 64)
      (JuliaLean.base.int.lit .i8 3) = .error error := by
  have h := appendix_lcm64_3_overflows
  cases hr : lcmBits (JuliaLean.base.int.lit .i8 64)
      (JuliaLean.base.int.lit .i8 3) with
  | ok value =>
      simp only [hr, JuliaLean.Proofs.base.intfuncs.overflowError] at h
  | error error => exact ⟨error, rfl⟩

open JuliaLean JuliaLean.base.intfuncs JuliaLean.Reasonable

def LcmZeroAbsorptionReasonable : Prop :=
  ∀ (t : IntTy) (a b c : JInt t) (cs : List (JInt t)),
    ReasonableJInt a → ReasonableJInt b → ReasonableJInt c →
    ReasonableInt (cs.length : Int) → (∀ value ∈ cs, ReasonableJInt value) →
    (∃ x ∈ a :: b :: c :: cs, x.val = 0) →
    (lcm_Nary lcmBits
      (lcm_Unary (gcd_Unary_Integer JuliaLean.base.checked.checkedAbsBits))
      a b (c :: cs)).map Subtype.val = .ok 0

open JuliaLean JuliaLean.base.intfuncs JuliaLean.Reasonable

open JuliaLean JuliaLean.base.intfuncs JuliaLean.Reasonable

theorem LcmZeroAbsorptionReasonable_weaken :
    LcmZeroAbsorption → LcmZeroAbsorptionReasonable := by
  intro h t a b c cs ha hb hc hlen hcs hzero
  apply h t a b c cs hzero

open JuliaLean JuliaLean.base.intfuncs JuliaLean.Reasonable

/-- The right-associated inner call overflows before the leading zero can
be inspected. Only the mathematical value 192 is evaluated here. -/
theorem LcmZeroAbsorptionReasonable_refuted : ¬ LcmZeroAbsorptionReasonable := by
  intro h
  let a := JuliaLean.base.int.lit .i8 0
  let b := JuliaLean.base.int.lit .i8 64
  let c := JuliaLean.base.int.lit .i8 3
  have hzero : ∃ value ∈ a :: b :: c :: [], value.val = 0 :=
    ⟨a, by simp, by rfl⟩
  have hresult := h .i8 a b c [] (by decide) (by decide) (by decide)
    (by decide) (by intro value hv; cases hv) hzero
  obtain ⟨error, herror⟩ := appendix_lcm64_3_error
  have hp : lcmBits b c = .error error := herror
  simp only [lcm_Nary, hp, Bind.bind, Except.bind, Except.map] at hresult
  all_goals cases hresult

def entries : List JuliaLean.Registry.Entry := [
  { id := "intfuncs-lcm-nary-zero", juliaFile := "base/intfuncs.jl",
    juliaFns := ["lcm(a::Real, b::Real, c::Real...)"],
    statement := "For every fixed-width integer type and every list of at least three inputs, lcm returns zero if any input is zero.",
    source := "base/intfuncs.jl:98-101,136-144,162", status := .refuted,
    prop := ``LcmZeroAbsorption, thm := some ``lcmZeroAbsorption_refuted,
    rprop := some ``LcmZeroAbsorptionReasonable,
    rweaken := some ``LcmZeroAbsorptionReasonable_weaken,
    rstatus := .refuted, rthm := some ``LcmZeroAbsorptionReasonable_refuted,
    issue := "none found (issues: lcm zero; lcm. PRs: lcm overflow; lcm zero)",
    notes := "lcm(Int8(0), Int8(64), Int8(3)) overflows in the right-hand pair before considering the zero; moving zero into that pair returns zero." }
]

end JuliaLean.Proofs.base.intfuncs.lcm_zero_absorption
