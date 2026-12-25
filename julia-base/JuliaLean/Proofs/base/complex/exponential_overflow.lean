import JuliaLean.base.complex
import JuliaLean.base.special.exp
import JuliaLean.base.special.trig
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.complex.ExponentialOverflow

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl)

/-- The imaginary output of the finite-input branches, with the installed
scalar exponential, trigonometric and multiplication operations. The Boolean
selects expm1, which tests the sum expm1(x) + 1 for overflow. -/
def finiteImaginary (minusOne : Bool) (x y : FV .f64) : Jl (FV .f64) := do
  if y.iszero then return y
  if minusOne then
    let scale := add_float (T := .f64) (JuliaLean.base.special.exp.expm164 x)
      (Fl.ofBits 0x3ff0000000000000)
    if scale.isfinite then
      return mul_float (T := .f64) scale (← JuliaLean.base.special.trig.sin .f64 y)
    else
      return mul_float (T := .f64) scale (← JuliaLean.base.special.trig.sincos .f64 y).1
  else
    let scale := JuliaLean.base.special.exp.exp (T := .f64) x
    return mul_float (T := .f64) scale (← JuliaLean.base.special.trig.sincos .f64 y).1

/-- Sufficient room to represent the exact imaginary part of exp and expm1:
for x ≤ 710, use exp(x) ≤ 4^710 = 2^1420. An exponent field at most 625
implies |sin(y)| ≤ |y| < 2^-397, so the exact product is less than 2^1023.
These bounds depend only on the inputs. -/
def SafeImaginaryMagnitude (x y : FV .f64) : Prop :=
  x.isfinite = true ∧ y.isfinite = true ∧
  x.toRat.1 ≤ (710 * x.toRat.2 : Nat) ∧
  y.expField ≤ 625

def NoIntermediateOverflow : Prop :=
  ∀ (minusOne : Bool) (x y : FV .f64), SafeImaginaryMagnitude x y →
    (finiteImaginary minusOne x y).map (fun value => value.isfinite) = .ok true

private def realInput : FV .f64 := Fl.ofBits 0x4086300000000000
private def imagInput : FV .f64 := Fl.ofBits 0x000730d67819e8d2

private theorem safeInput : SafeImaginaryMagnitude realInput imagInput := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private theorem positiveInf : (Fl.ofBits 0x7ff0000000000000 : FV .f64).isfinite = false := by
  decide

open JuliaLean.MathCov in
private theorem nativeExpOverflows :
    JuliaLean.base.special.exp.exp (T := .f64) realInput =
      (Fl.ofBits 0x7ff0000000000000 : FV .f64) := by
  have hsub : FP.le (T := .f64) (FP.abs (T := .f64) realInput)
      (JuliaLean.base.special.exp.subnormExp64 .e) = false := by decide
  have hn : FP.isnan (T := .f64) realInput = false := by decide
  have hmax : FP.le (T := .f64) (JuliaLean.base.special.exp.maxExp64 .e) realInput = true := by decide
  simp only [JuliaLean.base.special.exp.exp, JuliaLean.base.special.exp.expImpl,
    JuliaLean.base.special.exp.expImpl64, hsub, hn, hmax, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  rfl

open JuliaLean.MathCov in
private theorem nativeExpm1Overflows :
    JuliaLean.base.special.exp.expm164 realInput =
      (Fl.ofBits 0x7ff0000000000000 : FV .f64) := by
  have hhi : FP.le (T := .f64) realInput (FP.lit .f64 0x3fcc8ff7c79a9a22) = false := by decide
  have hsub : FP.le (T := .f64) (FP.abs (T := .f64) realInput)
      JuliaLean.base.special.exp.expm1Limits.min64 = false := by decide
  have hn : FP.isnan (T := .f64) realInput = false := by decide
  have hmax : FP.lt (T := .f64) JuliaLean.base.special.exp.expm1Limits.max64 realInput = true := by decide
  unfold JuliaLean.base.special.exp.expm164 JuliaLean.base.special.exp.expm164With
  change (if FP.le (T := .f64) (FP.lit .f64 0xbfd269621134db92) realInput &&
      FP.le (T := .f64) realInput (FP.lit .f64 0x3fcc8ff7c79a9a22) then _ else _) = _
  simp only [hhi, Bool.and_false, hsub, hn, hmax, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  rfl

open JuliaLean.MathCov in
private theorem nativeSinPart :
    (JuliaLean.base.special.trig.sincos .f64 imagInput).map Prod.fst = .ok imagInput := by
  have hs : FP.lt (T := .f64) (FP.abs (T := .f64) imagInput)
      (JuliaLean.base.special.trig.piO4 .f64) = true := by decide
  have hn : FP.eq (T := .f64) imagInput (FP.zero .f64) = false := by decide
  simp only [JuliaLean.base.special.trig.sincos, hs, hn, Bool.false_eq_true,
    ↓reduceIte, Except.map, JuliaLean.base.special.trig.sincosK1, JuliaLean.base.special.trig.sinK1]
  decide +kernel

/-- For z = complex(710.0, 1e-308), both operations return positive infinity
in the imaginary coordinate before their exact imaginary magnitude can overflow. -/
theorem finiteImaginary_witness (minusOne : Bool) :
    finiteImaginary minusOne realInput imagInput =
      .ok (Fl.ofBits 0x7ff0000000000000) := by
  have hz : imagInput.iszero = false := by decide
  have hadd : add_float (T := .f64) (Fl.ofBits 0x7ff0000000000000)
      (Fl.ofBits 0x3ff0000000000000) = Fl.ofBits 0x7ff0000000000000 := by decide
  have hmul : mul_float (T := .f64) (Fl.ofBits 0x7ff0000000000000) imagInput =
      Fl.ofBits 0x7ff0000000000000 := by decide
  cases minusOne <;>
    simp only [finiteImaginary, hz, nativeExpOverflows, nativeExpm1Overflows,
      hadd, positiveInf, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hv := nativeSinPart
    cases ht : JuliaLean.base.special.trig.sincos .f64 imagInput with
    | error error => simp [ht, Except.map] at hv
    | ok value =>
      simp only [ht, Except.map] at hv
      have hs := Except.ok.inj hv
      simp [bind, pure, Except.bind, Except.pure, ht, hs, hmul]

theorem complexExpIntermediateOverflow_refuted : ¬ NoIntermediateOverflow := by
  intro property
  have expected := property false realInput imagInput safeInput
  rw [finiteImaginary_witness] at expected
  simp [Except.map, positiveInf] at expected

open JuliaLean.Reasonable

def NoIntermediateOverflowReasonable : Prop :=
  ∀ (minusOne : Bool) (x y : FV .f64), ReasonableFl x → ReasonableFl y →
    SafeImaginaryMagnitude x y →
    (finiteImaginary minusOne x y).map (fun value => value.isfinite) = .ok true

theorem NoIntermediateOverflowReasonable_weaken :
    NoIntermediateOverflow → NoIntermediateOverflowReasonable :=
  fun h minusOne x y _ _ => h minusOne x y

private def reasonableImagInput : FV .f64 := Fl.ofBits 0x20b0000000000000

open JuliaLean.MathCov in
private theorem reasonableSinPart :
    (JuliaLean.base.special.trig.sincos .f64 reasonableImagInput).map Prod.fst = .ok reasonableImagInput := by
  have hs : FP.lt (T := .f64) (FP.abs (T := .f64) reasonableImagInput)
      (JuliaLean.base.special.trig.piO4 .f64) = true := by decide
  have hn : FP.eq (T := .f64) reasonableImagInput (FP.zero .f64) = false := by decide
  simp only [JuliaLean.base.special.trig.sincos, hs, hn, Bool.false_eq_true,
    ↓reduceIte, Except.map, JuliaLean.base.special.trig.sincosK1, JuliaLean.base.special.trig.sinK1]
  decide +kernel

theorem noIntermediateOverflowReasonable_refuted : ¬ NoIntermediateOverflowReasonable := by
  intro property
  have hsafe : SafeImaginaryMagnitude realInput reasonableImagInput := by
    exact ⟨by decide, by decide, by decide, by decide⟩
  have expected := property false realInput reasonableImagInput (by decide) (by decide) hsafe
  have hz : reasonableImagInput.iszero = false := by decide
  have hmul : mul_float (T := .f64) (Fl.ofBits 0x7ff0000000000000) reasonableImagInput =
      Fl.ofBits 0x7ff0000000000000 := by decide
  simp only [finiteImaginary, hz, nativeExpOverflows, Bool.false_eq_true, ↓reduceIte] at expected
  have hs := reasonableSinPart
  cases ht : JuliaLean.base.special.trig.sincos .f64 reasonableImagInput with
  | error e => simp [ht, Except.map] at hs
  | ok v =>
    simp only [ht, Except.map] at hs
    have hfirst := Except.ok.inj hs
    simp [ht, bind, pure, Except.bind, Except.pure, hfirst, Except.map, hmul, positiveInf] at expected

end JuliaLean.Proofs.base.complex.ExponentialOverflow
