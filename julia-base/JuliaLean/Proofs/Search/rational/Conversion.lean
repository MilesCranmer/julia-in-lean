import JuliaLean.base.rational
import JuliaLean.Proofs.Search.rational.Common
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.Search.rational
open JuliaLean JuliaLean.base.rational JuliaLean.Registry
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Reasonable

/-- Order preservation follows mathematically from the manual's promise that
conversion to a floating type returns the nearest representable value.
The manual does not separately name rational-conversion monotonicity.
This relational property is distinct from the supplied pointwise nearest
conversion contract.
Source: base/rational.jl:204-216; manual/mathematical-operations.md,
Numerical Conversions, floating-target conversion rule. -/
def RationalFloatMonotone : Prop :=
  ∀ (s t : IntTy) (f : JuliaLean.base.float.FTy) (x : Rat s) (y : Rat t),
    Normalized x → Normalized y → 0 < x.den.val → 0 < y.den.val →
    x.num.val * y.den.val ≤ y.num.val * x.den.val →
    JuliaLean.base.float.le_IEEEFloat (remainingToIEEE f x) (remainingToIEEE f y) = true

def monotoneLower : Rat .i64 :=
  ⟨JInt.lit .i64 9007199254740995, JInt.lit .i64 9007199254740996⟩
def monotoneUpper : Rat .i64 :=
  ⟨JInt.lit .i64 9007199254740997, JInt.lit .i64 9007199254740998⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rationalFloatMonotone_refuted : ¬ RationalFloatMonotone := by
  intro h
  have bad := h .i64 .i64 .f64 monotoneLower monotoneUpper
    (by unfold Normalized monotoneLower; decide)
    (by unfold Normalized monotoneUpper; decide)
    (by decide) (by decide) (by decide)
  have actual : JuliaLean.base.float.le_IEEEFloat
      (remainingToIEEE .f64 monotoneLower) (remainingToIEEE .f64 monotoneUpper) = false := by
    decide +kernel
  rw [actual] at bad
  cases bad

def RationalFloatMonotoneReasonable : Prop :=
  ∀ (s t : IntTy) (f : JuliaLean.base.float.FTy) (x : Rat s) (y : Rat t),
    ReasonableJInt x.num → ReasonableJInt x.den →
    ReasonableJInt y.num → ReasonableJInt y.den →
    Normalized x → Normalized y → 0 < x.den.val → 0 < y.den.val →
    x.num.val * y.den.val ≤ y.num.val * x.den.val →
    JuliaLean.base.float.le_IEEEFloat (remainingToIEEE f x) (remainingToIEEE f y) = true

theorem RationalFloatMonotoneReasonable_weaken :
    RationalFloatMonotone → RationalFloatMonotoneReasonable :=
  fun h s t f x y _ _ _ _ => h s t f x y

def monotoneLowerF32 : Rat .i64 :=
  ⟨JInt.lit .i64 16777219, JInt.lit .i64 16777220⟩
def monotoneUpperF32 : Rat .i64 :=
  ⟨JInt.lit .i64 16777221, JInt.lit .i64 16777222⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem RationalFloatMonotoneReasonable_refuted : ¬ RationalFloatMonotoneReasonable := by
  intro h
  have bad := h .i64 .i64 .f32 monotoneLowerF32 monotoneUpperF32
    (by decide) (by decide) (by decide) (by decide)
    (by unfold Normalized monotoneLowerF32; decide)
    (by unfold Normalized monotoneUpperF32; decide)
    (by decide) (by decide) (by decide)
  have actual : JuliaLean.base.float.le_IEEEFloat
      (remainingToIEEE .f32 monotoneLowerF32) (remainingToIEEE .f32 monotoneUpperF32) = false := by
    decide +kernel
  rw [actual] at bad
  cases bad

def conversionEntries : List Entry := [
  { id := "search-rational-conversion-monotone", juliaFile := "base/rational.jl",
    juliaFns := ["float", "Float64(::Rational)"],
    statement := "Converting two ordered finite normalized rationals to the same IEEE format preserves their order.",
    source := "base/rational.jl:204-216; https://docs.julialang.org/en/v1/manual/mathematical-operations/#Numerical-Conversions; order preservation derived from nearest conversion",
    status := .refuted, prop := ``RationalFloatMonotone,
    thm := some ``rationalFloatMonotone_refuted,
    rprop := some ``RationalFloatMonotoneReasonable,
    rweaken := some ``RationalFloatMonotoneReasonable_weaken,
    rstatus := .refuted, rthm := some ``RationalFloatMonotoneReasonable_refuted,
    issue := "none found",
    notes := "9007199254740995//9007199254740996 < 9007199254740997//9007199254740998, but their Float64 conversions are 1.0 and 0.9999999999999998. Both Julia runtime checks are recorded in NOTES. The manual explicitly promises nearest floating conversion; monotonicity is a derived consequence, not a separately named rational-method promise. A focused issue search found no direct monotonicity report; this is not a claim of novelty." }
]
end JuliaLean.Proofs.Search.rational
