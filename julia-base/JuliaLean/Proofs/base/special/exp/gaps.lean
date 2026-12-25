import JuliaLean.Proofs.base.special.exp
import JuliaLean.Proofs.RemainingGaps.NaN.Arithmetic

/-!
# Property gaps of `base/special/exp.jl`: NaN propagation

The registered exponential properties cover non-NaN inputs (results are non-NaN and
nonnegative) and the extended `exp_impl(x, xlo, base)` exceptional values. No
registered property says what the public `exp`, `exp2` and `exp10` return for a NaN
input. IEEE 754-2019 §6.2 and §9.2 require a NaN operand of an exponential to yield
a NaN; Julia's own sources rely on it (`base/special/hyperbolic.jl:69,114`: the
exponential branch "automatically deals with Infs and NaNs").

The NaN statement below quantifies over every NaN bit pattern (sign, quiet bit and
payload) of every format the public methods accept (`Union{Float16,Float32,Float64}`,
`base/special/exp.jl:1007` in the `@eval` loop at `base/special/exp.jl:325-332`), and
over the three bases. It is stated for an arbitrary `exp_impl` family so the same
statement can be evaluated on a pre-fix source model; the registered property is its
instance at the master `exp_impl` (`base/special/exp.jl:207-231,276-295,310-323`).

The extended Float64 kernel is covered by the existing registered statement
`exp-extended-exceptional-values`; `ExtendedExceptionalFor` only exposes that same
statement for an arbitrary kernel, and `extendedExponentialExceptionalValues_iff`
shows the two coincide on the master kernel.
-/

namespace JuliaLean.Proofs.base.special.exp.gaps

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov JuliaLean.MathCov.FP
open JuliaLean.MathFuncs (ExpBase)
open JuliaLean.base.special.exp

/-- NaN propagation of the public exponentials built from an `exp_impl` family by
the `@eval` loop at `base/special/exp.jl:325-332`: `exp2 = exp_impl(x, Val(2))`,
`exp = exp_impl(x, Val(:ℯ))`, `exp10 = exp_impl(x, Val(10))`. Every NaN input of
every accepted format produces a NaN. -/
def ExpNaNPropagationFor (impl : ExpBase → (T : FTy) → FV T → FV T) : Prop :=
  ∀ (T : FTy) (x : FV T), x.isnan = true →
    (impl .two T x).isnan = true ∧ (impl .e T x).isnan = true ∧
    (impl .ten T x).isnan = true

/-- `exp2`, `exp` and `exp10` of every Float16, Float32 and Float64 NaN, with any
sign and payload, are NaN. -/
def ExpNaNPropagation : Prop :=
  ∀ (T : FTy) (x : FV T), x.isnan = true →
    (exp2 x).isnan = true ∧ (exp x).isnan = true ∧ (exp10 x).isnan = true

/-- The public statement is the master instance of the parametric statement. -/
theorem expNaNPropagation_iff : ExpNaNPropagation ↔ ExpNaNPropagationFor expImpl :=
  Iff.rfl

/-- The registered `exp-extended-exceptional-values` statement
(`ExtendedExponentialExceptionalValues`) for an arbitrary
`exp_impl(x::Float64, xlo::Float64, base)` kernel. -/
def ExtendedExceptionalFor (implLo : F64 → F64 → ExpBase → F64) : Prop :=
  ∀ (b : ExpBase) (x lo : F64),
    (x.isnan = true → implLo x lo b = x) ∧
    (FP.le (maxExp64 b) x = true → implLo x lo b = FP.inf .f64) ∧
    (FP.le x (minExp64 b) = true → implLo x lo b = FP.zero .f64)

theorem extendedExponentialExceptionalValues_iff :
    ExtendedExponentialExceptionalValues ↔ ExtendedExceptionalFor expImpl64Lo :=
  Iff.rfl

open JuliaLean.Registry
open JuliaLean.Proofs.RemainingGaps.NaNEncoding JuliaLean.Proofs.RemainingGaps.NaNArithmetic

/-- A Horner polynomial with at least two coefficients propagates every NaN. -/
private theorem horner_nan (T : FTy) (x c d : FV T) (cs : List (FV T))
    (h : x.isnan = true) : (MathCov.Exp.horner x (c :: d :: cs)).isnan = true := by
  exact fma_left T x (MathCov.Exp.horner x (d :: cs)) c h

private theorem expbKernel32_nan (b : ExpBase) (x : FV .f32) (h : x.isnan = true) :
    (expbKernel32 b x).isnan = true := by
  cases b <;> exact horner_nan .f32 x _ _ _ h

/-- The Float64 early return preserves the entire input NaN representation. -/
private theorem expImpl64_nan_identity (b : ExpBase) (x : FV .f64) (h : x.isnan = true) :
    expImpl64 x b = x := by
  simp [expImpl64, FP.le, FP.isnan,
    nan_le_false (FP.abs x) (subnormExp64 b) (abs_nan .f64 x h), h]

private theorem expImpl64_nan (b : ExpBase) (x : FV .f64) (h : x.isnan = true) :
    (expImpl64 x b).isnan = true := by
  rw [expImpl64_nan_identity b x h]
  exact h

private theorem expImpl32_nan (b : ExpBase) (x : FV .f32) (h : x.isnan = true) :
    (expImpl32 x b).isnan = true := by
  simp only [expImpl32, FP.lt, FP.le, lt_nan_false _ _ h, nan_lt_false _ _ h,
    nan_le_false _ _ h, Bool.false_eq_true, ite_false]
  split <;> dsimp only
  · apply mul_left .f32
    apply mul_left .f32
    apply expbKernel32_nan
    apply fma_right .f32
    apply fma_right .f32
    exact h
  · apply mul_left .f32
    apply expbKernel32_nan
    apply fma_right .f32
    apply fma_right .f32
    exact h

private theorem expImpl16_nan (b : ExpBase) (x : FV .f16) (h : x.isnan = true) :
    (expImpl16 x b).isnan = true := by
  have hc : (FP.conv x : FV .f32).isnan = true := convert_nan .f16 .f32 x h
  have ha := abs_nan .f32 (FP.conv x) hc
  simp only [expImpl16, FP.le, FP.lt, nan_le_false _ _ ha, Bool.not_false,
    ite_true, lt_nan_false _ _ hc, nan_lt_false _ _ hc,
    Bool.false_eq_true, ite_false]
  apply convert_nan .f32 .f16
  apply mul_right .f32
  apply expbKernel32_nan
  apply fma_right .f32
  exact hc

private theorem expImpl_nan (b : ExpBase) (T : FTy) (x : FV T) (h : x.isnan = true) :
    (expImpl b T x).isnan = true := by
  cases T with
  | f16 => exact expImpl16_nan b x h
  | f32 => exact expImpl32_nan b x h
  | f64 => exact expImpl64_nan b x h

theorem expNaNPropagation_proven : ExpNaNPropagation := by
  intro T x h
  exact ⟨expImpl_nan .two T x h, expImpl_nan .e T x h, expImpl_nan .ten T x h⟩


/-- Entries of this gap file. -/
def entries : List JuliaLean.Registry.Entry := [
  { id := "exp-public-nan-propagation", juliaFile := "base/special/exp.jl"
    juliaFns := ["exp2", "exp", "exp10", "exp_impl(::Float64,base)", "exp_impl(::Float32,base)",
      "exp_impl(::Float16,base)"]
    statement := "For every Float16, Float32 and Float64 NaN input, with any sign bit and any payload, exp2, exp and exp10 return a NaN."
    source := "base/special/exp.jl:207-231,276-295,310-323,325-332 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027; IEEE 754-2019 6.2 and 9.2 (NaN operands propagate); base/special/hyperbolic.jl:69,114 (callers rely on exp handling NaNs)"
    status := .proven
    prop := ``ExpNaNPropagation, thm := some ``expNaNPropagation_proven
    notes := "Stated over all NaN payloads, not the default NaN. The parametric form ExpNaNPropagationFor is refuted on the pre-fix exp_impl(::Float64, base) of 19e06d3914^ (research/expansion/prefix/issue-56782/PreFix.lean), which lacked the isnan guard at base/special/exp.jl:218. The same pre-fix file refutes ExtendedExceptionalFor, the existing exp-extended-exceptional-values statement, on the pre-fix xlo kernel." }
]

end JuliaLean.Proofs.base.special.exp.gaps
