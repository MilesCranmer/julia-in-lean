import JuliaLean.Proofs.base.rational.ConversionAndRounding
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational

attribute [local instance] instDecidableEqExceptTJlErrorOption

private theorem genericRationalizeSteps_sound {T F : Type} (ops : RatIntOps T)
    (gtF : F → F → Bool) (subF addF mulF cldF : F → F → F)
    (divremF : F → F → F × F) (convertTF : F → Jl T)
    (leTwo : F → Bool) (gtHalf : T → F → Bool)
    (exactDivide : T → T → Jl (Rational T)) (fuel : Nat)
    (s : GenericRatState T F) (result : Jl (Rational T))
    (h : genericRationalizeSteps ops gtF subF addF mulF cldF divremF convertTF leTwo gtHalf exactDivide fuel s = some result) :
    genericRationalizeWhile ops gtF subF addF mulF cldF divremF convertTF leTwo gtHalf exactDivide s = some result := by
  induction fuel generalizing s with
  | zero => cases h
  | succ fuel ih =>
    rw [genericRationalizeWhile.eq_1]
    cases hgt : gtF s.r s.nt <;>
      simp only [genericRationalizeSteps, hgt, Bool.false_eq_true, if_false, if_true] at h ⊢
    · exact h
    · cases hc : genericConvergentStep ops convertTF s.a s.p s.q s.pp s.qq with
      | error e => simpa only [hc] using h
      | ok pair =>
        rcases pair with ⟨np, nq⟩
        simp only [hc] at h ⊢
        exact ih _ h

/-- A finite Float64 converted to a rational must be exactly equal to that
rational. -/
def RationalOfFloatExact : Prop :=
  ∀ (t : IntTy) (x : JuliaLean.base.float.FV .f64) (r : Rat t) (showTol : JuliaLean.base.float.FV .f64 → String),
    rationalOfFloatSource (JInt t)
      (fun f => rationalizeF64 t f (JuliaLean.base.float.zero_float .f64) showTol)
      (abstractFloatRatSource JuliaLean.base.float.float_BitInteger JuliaLean.base.float.div_IEEEFloat) JuliaLean.base.float.eq_IEEEFloat x inexactErrorCore = some (.ok r) →
    JuliaLean.base.float.isfinite_IEEEFloat x = true →
    r.num.val * Int.ofNat (Fl.toRat x).2 = (Fl.toRat x).1 * r.den.val

def pointOne : JuliaLean.base.float.FV .f64 := Fl.ofBits 0x3fb999999999999a
def oneTenth8 : Rat .i8 := ⟨JInt.lit .i8 1, JInt.lit .i8 10⟩

private theorem pointOne_rationalize (showTol : JuliaLean.base.float.FV .f64 → String) : rationalizeF64 .i8 pointOne (JuliaLean.base.float.zero_float .f64) showTol = some (.ok oneTenth8) := by
  dsimp [rationalizeF64, rationalizeAbstractFloatSource, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure]
  apply genericRationalizeSteps_sound (fuel := 100)
  decide +kernel

theorem rationalOfFloatExact_refuted : ¬ RationalOfFloatExact := by
  intro h
  let showTol : JuliaLean.base.float.FV .f64 → String := reprStr
  have bad := h .i8 pointOne oneTenth8 showTol (by
    simp only [rationalOfFloatSource, pointOne_rationalize, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, Option.bind]
    decide +kernel) (by decide)
  have actual : (Fl.toRat pointOne).1 * oneTenth8.den.val ≠
      oneTenth8.num.val * Int.ofNat (Fl.toRat pointOne).2 := by decide +kernel
  omega

/-- Exact Float64 values with a representable normalized rational should
convert to that rational. -/
def RationalOfFloatRepresentable : Prop :=
  ∀ (t : IntTy) (x : JuliaLean.base.float.FV .f64) (r : Rat t) (showTol : JuliaLean.base.float.FV .f64 → String),
    Normalized r → 0 < r.den.val → JuliaLean.base.float.isfinite_IEEEFloat x = true →
    r.num.val * Int.ofNat (Fl.toRat x).2 = (Fl.toRat x).1 * r.den.val →
    rationalOfFloatSource (JInt t)
      (fun f => rationalizeF64 t f (JuliaLean.base.float.zero_float .f64) showTol)
      (abstractFloatRatSource JuliaLean.base.float.float_BitInteger JuliaLean.base.float.div_IEEEFloat) JuliaLean.base.float.eq_IEEEFloat x inexactErrorCore = some (.ok r)

def minus128 : JuliaLean.base.float.FV .f64 := Fl.ofInt (-128)
def minus128Rat : Rat .i8 := ⟨JInt.lit .i8 (-128), JInt.lit .i8 1⟩

private theorem minus128_rationalize (showTol : JuliaLean.base.float.FV .f64 → String) : rationalizeF64 .i8 minus128 (JuliaLean.base.float.zero_float .f64) showTol = some (.ok (⟨JInt.lit .i8 (-127), JInt.lit .i8 1⟩ : Rat .i8)) := by
  dsimp [rationalizeF64, rationalizeAbstractFloatSource, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure]
  apply genericRationalizeSteps_sound (fuel := 100)
  decide +kernel

theorem rationalOfFloatRepresentable_refuted : ¬ RationalOfFloatRepresentable := by
  intro h
  let showTol : JuliaLean.base.float.FV .f64 → String := reprStr
  have bad := h .i8 minus128 minus128Rat showTol
    (by unfold Normalized minus128Rat; decide) (by decide) (by decide) (by decide)
  have actual : rationalOfFloatSource (JInt .i8)
      (fun f => rationalizeF64 .i8 f (JuliaLean.base.float.zero_float .f64) showTol)
      (abstractFloatRatSource JuliaLean.base.float.float_BitInteger JuliaLean.base.float.div_IEEEFloat) JuliaLean.base.float.eq_IEEEFloat minus128 inexactErrorCore ≠ some (.ok minus128Rat) := by
    simp only [rationalOfFloatSource, minus128_rationalize, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, Option.bind]
    decide +kernel
  exact actual bad

/-- The documented floating-input tolerance bounds the exact rational error. -/
def RationalFloatingTolerance : Prop :=
  ∀ (t : IntTy) (x tol : JuliaLean.base.float.FV .f64) (r : Rat t) (showTol : JuliaLean.base.float.FV .f64 → String),
    JuliaLean.base.float.isfinite_IEEEFloat x = true →
    JuliaLean.base.float.isfinite_IEEEFloat tol = true →
    0 ≤ (Fl.toRat tol).1 →
    rationalizeF64 t x tol showTol = some (.ok r) →
    0 < r.den.val ∧
      ((Fl.toRat x).1 * r.den.val - r.num.val * (Fl.toRat x).2).natAbs * (Fl.toRat tol).2 ≤
        (Fl.toRat tol).1.natAbs * (Fl.toRat x).2 * r.den.val.natAbs

private theorem float128_rationalize (showTol : JuliaLean.base.float.FV .f64 → String) : rationalizeF64 .i8 (Fl.ofInt 128) (JuliaLean.base.float.zero_float .f64) showTol = some (.ok (⟨JInt.lit .i8 127, JInt.lit .i8 1⟩ : Rat .i8)) := by
  dsimp [rationalizeF64, rationalizeAbstractFloatSource, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure]
  apply genericRationalizeSteps_sound (fuel := 100)
  decide +kernel

set_option maxRecDepth 10000 in
theorem rationalFloatingTolerance_refuted : ¬ RationalFloatingTolerance := by
  intro h
  let showTol : JuliaLean.base.float.FV .f64 → String := reprStr
  let x : JuliaLean.base.float.FV .f64 := Fl.ofInt 128
  let tol := JuliaLean.base.float.zero_float .f64
  let r : Rat .i8 := ⟨JInt.lit .i8 127, JInt.lit .i8 1⟩
  have actual : rationalizeF64 .i8 x tol showTol = some (.ok r) := float128_rationalize showTol
  have bad := h .i8 x tol r showTol (by decide) (by decide) (by decide) actual
  have impossible : ¬ (0 < r.den.val ∧
      ((Fl.toRat x).1 * r.den.val - r.num.val * (Fl.toRat x).2).natAbs * (Fl.toRat tol).2 ≤
        (Fl.toRat tol).1.natAbs * (Fl.toRat x).2 * r.den.val.natAbs) := by decide +kernel
  exact impossible bad

/-- A successful rational-input approximation must obey its requested tolerance. -/
def RationalInputApproximationTolerance : Prop :=
  ∀ (s target : IntTy) (x : Rat s) (tol : JuliaLean.base.float.FV .f64) (q : Rat target) (showTol : JuliaLean.base.float.FV .f64 → String),
    Normalized x → 0 < x.den.val → JuliaLean.base.float.isfinite_IEEEFloat tol = true →
    0 ≤ (Fl.toRat tol).1 →
    rationalizeRatToleranceSource (fun _ => true) id
      (fun tol threshold => JuliaLean.base.float.le_IEEEFloat threshold tol)
      JuliaLean.base.float.isfinite_IEEEFloat JuliaLean.base.float.eps_IEEEFloat
      (fun eps => JuliaLean.base.float.div_IEEEFloat eps (Fl.ofInt 2)) target x tol showTol = some (.ok q) →
    0 < q.den.val ∧
      (x.num.val * q.den.val - q.num.val * x.den.val).natAbs * (Fl.toRat tol).2 ≤
        (Fl.toRat tol).1.natAbs * x.den.val.natAbs * q.den.val.natAbs

set_option maxRecDepth 10000 in
theorem rationalInputApproximationTolerance_refuted : ¬ RationalInputApproximationTolerance := by
  intro h
  let showTol : JuliaLean.base.float.FV .f64 → String := reprStr
  let x : Rat .i16 := ⟨JInt.lit .i16 128, JInt.lit .i16 1⟩
  let tol : JuliaLean.base.float.FV .f64 := JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.eps_IEEEFloat (Fl.ofInt 128)) (Fl.ofInt 2)
  let q : Rat .i8 := ⟨JInt.lit .i8 127, JInt.lit .i8 1⟩
  have actual : rationalizeRatToleranceSource (fun _ => true) id
      (fun tol threshold => JuliaLean.base.float.le_IEEEFloat threshold tol)
      JuliaLean.base.float.isfinite_IEEEFloat JuliaLean.base.float.eps_IEEEFloat
      (fun eps => JuliaLean.base.float.div_IEEEFloat eps (Fl.ofInt 2)) .i8 x tol showTol = some (.ok q) := by
    dsimp [x, tol, IntTy.signed, IntTy.min, IntTy.max, rationalizeRatToleranceSource, rationalizeRatToleranceGeneric, rationalizeF64,
      rationalizeAbstractFloatSource, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure]
    apply genericRationalizeSteps_sound (fuel := 100)
    decide +kernel
  have bad := h .i16 .i8 x tol q showTol (by unfold Normalized x; decide) (by decide) (by decide) (by decide) actual
  have impossible : ¬ (0 < q.den.val ∧
      (x.num.val * q.den.val - q.num.val * x.den.val).natAbs * (Fl.toRat tol).2 ≤
        (Fl.toRat tol).1.natAbs * x.den.val.natAbs * q.den.val.natAbs) := by decide +kernel
  exact impossible bad

namespace Layer4

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.float JuliaLean.base.float
set_option maxRecDepth 4096
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas

set_option maxRecDepth 10000 in
private theorem approx_128_i8 :
    approx (.bits .i8) (.ieee .f64 dummyIEEEPair) (.ieee .f64 dummyIEEEPair) reprStr
      (Fl.ofInt 128) (JuliaLean.base.float.zero_float .f64) =
      some (.ok (⟨JInt.lit .i8 127, JInt.lit .i8 1⟩ : Rat .i8)) := by
  dsimp [approx, rationalizeAbstractFloatSource, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure]
  apply genericRationalizeSteps_sound (fuel := 100)
  decide +kernel

set_option maxRecDepth 10000 in
theorem rationalize_tolerance_refuted : ¬ rationalize_tolerance := by
  intro h
  let f := FloatParameters.ieee .f64 dummyIEEEPair
  let x : JuliaLean.base.float.FV .f64 := Fl.ofInt 128
  let tol : JuliaLean.base.float.FV .f64 := JuliaLean.base.float.zero_float .f64
  obtain ⟨q, hq_eq, _, hwithin⟩ := h (.bits .i8) f f reprStr x tol
    (by decide) (by decide) (by intro hu; cases hu)
  rw [approx_128_i8] at hq_eq
  injection hq_eq with hq_ok
  injection hq_ok with hq_val
  subst hq_val
  unfold Within at hwithin
  revert hwithin
  decide +kernel

set_option maxRecDepth 10000 in
theorem approx_two31_i32 :
    approx (.bits .i32) (.ieee .f32 dummyIEEEPair) (.ieee .f32 dummyIEEEPair) reprStr
      (Fl.ofInt (2^31) : JuliaLean.base.float.FV .f32) (JuliaLean.base.float.zero_float .f32) =
      some (.ok (⟨JInt.lit .i32 2147483647, JInt.lit .i32 1⟩ : Rat .i32)) := by
  dsimp [approx, rationalizeAbstractFloatSource, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure]
  apply genericRationalizeSteps_sound (fuel := 100)
  decide +kernel

set_option maxRecDepth 10000 in
theorem from_float_exact_refuted : ¬ from_float_exact := by
  intro h
  let f := FloatParameters.ieee .f32 dummyIEEEPair
  let x : JuliaLean.base.float.FV .f32 := Fl.ofInt (2^31)
  let r : Rat .i32 := ⟨JInt.lit .i32 2147483647, JInt.lit .i32 1⟩
  have hexact : exactFromFloat (.bits .i32) f reprStr x = some (.ok r) := by
    dsimp only [exactFromFloat, rationalOfFloatSource, FloatParameters.zero]
    rw [approx_two31_i32]
    decide +kernel
  obtain ⟨res, hres_eq, hres_prop⟩ := h (.bits .i32) f reprStr x
  rw [hexact] at hres_eq
  injection hres_eq with hres_val
  subst hres_val
  have hrep := (hres_prop.2.2 (by decide)).2
  unfold Represents at hrep
  have hcross := hrep.2.1
  revert hcross
  decide +kernel

set_option maxRecDepth 10000 in
private theorem approx_neg128_i8 :
    approx (.bits .i8) (.ieee .f64 dummyIEEEPair) (.ieee .f64 dummyIEEEPair) reprStr
      (Fl.ofInt (-128)) (JuliaLean.base.float.zero_float .f64) =
      some (.ok (⟨JInt.lit .i8 (-127), JInt.lit .i8 1⟩ : Rat .i8)) := by
  dsimp [approx, rationalizeAbstractFloatSource, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure]
  apply genericRationalizeSteps_sound (fuel := 100)
  decide +kernel

set_option maxRecDepth 10000 in
theorem from_float_representable_refuted : ¬ from_float_representable := by
  intro h
  let f := FloatParameters.ieee .f64 dummyIEEEPair
  let x : JuliaLean.base.float.FV .f64 := Fl.ofInt (-128)
  let q : Rat .i8 := ⟨JInt.lit .i8 (-128), JInt.lit .i8 1⟩
  have hbad := h (.bits .i8) f reprStr x q (by decide)
    ⟨⟨by decide, by decide⟩, by decide, fun _ => by decide, fun hd => absurd hd (by decide)⟩
  have hne : exactFromFloat (.bits .i8) f reprStr x ≠ some (.ok q) := by
    dsimp only [exactFromFloat, rationalOfFloatSource, FloatParameters.zero]
    rw [approx_neg128_i8]
    decide +kernel
  exact hne hbad

theorem to_float_nearest_refuted : ¬ to_float_nearest := by
  intro h
  let f := FloatParameters.ieee .f64 dummyIEEEPair
  let q : Rat .i64 := ⟨JInt.lit .i64 9007199254740995, JInt.lit .i64 3⟩
  have hbad := (h (.bits .i64) f q ⟨by decide, by decide⟩).1 (by decide)
  revert hbad
  decide +kernel

def toFloatNearestReasonable : Prop :=
  ∀ {T F : Type} (i : IntegerParameters T) (f : FloatParameters F)
    (q : Rational T) (hq : Canonical i q),
    JuliaLean.Reasonable.ReasonableInt (rn i q) →
    JuliaLean.Reasonable.ReasonableInt (rd i q) →
    (rd i q > 0 → toFloat i f q = f.roundFormat (rn i q) (rd i q).toNat) ∧
    (rd i q = 0 → f.isinf (toFloat i f q) = true ∧
      f.negative (toFloat i f q) = decide (rn i q < 0))

theorem toFloatNearestReasonable_weaken : to_float_nearest → toFloatNearestReasonable :=
  fun h {_ _} i f q hq _ _ => h i f q hq

theorem toFloatNearestReasonable_refuted : ¬ toFloatNearestReasonable := by
  intro h
  let f := FloatParameters.ieee .f16 dummyIEEEPair
  let q : Rat .i16 := ⟨JInt.lit .i16 6322, JInt.lit .i16 8583⟩
  have hbad := (h (.bits .i16) f q ⟨by decide, by decide⟩ (by decide) (by decide)).1 (by decide)
  revert hbad
  decide +kernel

end Layer4

namespace Layer5

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas

set_option maxRecDepth 10000 in
private theorem approx_128_tol_i8 :
    let f := FloatParameters.ieee .f64 Layer4.dummyIEEEPair
    let x : Rat .i16 := ⟨JInt.lit .i16 128, JInt.lit .i16 1⟩
    let tol := epsilonHalf f (abstractFloat (.bits .i16) x)
    approx (.bits .i8) f f reprStr (abstractFloat (.bits .i16) x) tol =
      some (.ok (⟨JInt.lit .i8 127, JInt.lit .i8 1⟩ : Rat .i8)) := by
  dsimp [approx, rationalizeAbstractFloatSource, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure]
  apply genericRationalizeSteps_sound (fuel := 100)
  decide +kernel

set_option maxRecDepth 10000 in
theorem rational_input_tolerance_refuted : ¬ rational_input_tolerance := by
  intro h
  let f := FloatParameters.ieee .f64 Layer4.dummyIEEEPair
  let wide : Widening .i16 .i64 (JInt (IntTy.i32.promote .i128)) :=
    .same .i16 .i64 .i32 .i128 rfl rfl rfl
  let x : Rat .i16 := ⟨JInt.lit .i16 128, JInt.lit .i16 1⟩
  let tol := epsilonHalf f (abstractFloat (.bits .i16) x)
  have h1 := ((h .i8 .i16 wide Layer4.dummyIEEEPair reprStr x tol ⟨by decide, by decide⟩).2
    (fun hu => absurd hu (by decide))).2 (by unfold FitsPair IntegerParameters.fits x; decide)
  obtain ⟨q, hq_eq, _, _, hbound⟩ := h1.1 ⟨by decide, by decide, by decide, by decide⟩
  have hrun : toleranceRun .i8 .i16 wide Layer4.dummyIEEEPair reprStr x tol =
      some (.ok (⟨JInt.lit .i8 127, JInt.lit .i8 1⟩ : Rat .i8)) := by
    dsimp [f, wide, x, tol, toleranceRun, rationalizeRatToleranceGeneric, convertRat, convertRatSource,
      ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure, Option.bind]
    exact approx_128_tol_i8
  rw [hrun] at hq_eq
  injection hq_eq with hq_ok
  injection hq_ok with hq_val
  subst hq_val
  revert hbound
  decide +kernel

end Layer5
end JuliaLean.Proofs.base.rational
