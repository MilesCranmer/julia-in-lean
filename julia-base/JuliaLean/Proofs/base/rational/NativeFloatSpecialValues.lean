import JuliaLean.Proofs.base.rational.Remainders

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption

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

private theorem floatLtZero_of_ratio_lt_zero {F : JuliaLean.base.float.FTy}
    (x : JuliaLean.base.float.FV F) (h : x.toRat.1 < 0) :
    JuliaLean.base.float.lt_IEEEFloat x (JuliaLean.base.float.zero_float F) = true := by
  by_cases hfinite : x.isfinite = true
  · have hnan : x.isnan = false := Fl.isnan_of_finite hfinite
    have hz := Fl.zero_spec (good_fty F) false
    have hnanZero : (Fl.zero false : JuliaLean.base.float.FV F).isnan = false := Fl.isnan_of_finite hz.1
    have hdNat := (Fl.toRat_key (good_fty F) x hfinite).1
    have hd : (0 : Int) < (x.toRat.2 : Int) := by exact_mod_cast hdNat
    have hDen : (0 : Int) < F.fmt.den := by exact_mod_cast F.fmt.den_pos
    have hscale := (Fl.toRat_key (good_fty F) x hfinite).2
    have hnum : x.toRat.1 * (F.fmt.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h hDen
    have hkey : x.key < 0 := by
      by_cases hkeyNeg : x.key < 0
      · exact hkeyNeg
      · have hkeyNonneg : 0 ≤ x.key := by omega
        have hprod : 0 ≤ x.key * (x.toRat.2 : Int) := Int.mul_nonneg hkeyNonneg (by omega)
        rw [← hscale] at hprod
        omega
    unfold JuliaLean.base.float.zero_float
    rw [lt_IEEEFloat_eq, Fl.lt_key hnan hnanZero, hz.2]
    exact decide_eq_true hkey
  · have hnotfinite : x.isfinite = false := Bool.eq_false_iff.mpr hfinite
    simp [Fl.toRat, hnotfinite] at h

private theorem floatLtZero_of_negative_infinity {F : JuliaLean.base.float.FTy}
    (x : JuliaLean.base.float.FV F) (hinf : x.isinf = true) (hsign : x.signbit = true) :
    JuliaLean.base.float.lt_IEEEFloat x (JuliaLean.base.float.zero_float F) = true := by
  have hnan : x.isnan = false := by
    unfold Fl.isinf at hinf
    simp only [Bool.and_eq_true, beq_iff_eq] at hinf
    simp [Fl.isnan, hinf.1, hinf.2]
  have hz := Fl.zero_spec (good_fty F) false
  have hnanZero : (Fl.zero false : JuliaLean.base.float.FV F).isnan = false := Fl.isnan_of_finite hz.1
  have hkey := Fl.inf_key_eq (good_fty F) x hinf
  have hpos : (0 : Int) <
      ((2 ^ F.fmt.sb * 2 ^ (F.fmt.emax - 1) : Nat) : Int) := by
    exact_mod_cast Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hkeyNeg : x.key < 0 := by
    rw [hkey, if_pos hsign]
    omega
  unfold JuliaLean.base.float.zero_float
  rw [lt_IEEEFloat_eq, Fl.lt_key hnan hnanZero, hz.2]
  exact decide_eq_true hkeyNeg

private theorem floatLtZero_of_ratio_nonnegative {F : JuliaLean.base.float.FTy}
    (x : JuliaLean.base.float.FV F) (hnum : 0 ≤ x.toRat.1)
    (hnotNegInf : ¬ (x.isinf = true ∧ x.signbit = true)) :
    JuliaLean.base.float.lt_IEEEFloat x (JuliaLean.base.float.zero_float F) = false := by
  have hz := Fl.zero_spec (good_fty F) false
  have hnanZero : (Fl.zero false : JuliaLean.base.float.FV F).isnan = false := Fl.isnan_of_finite hz.1
  by_cases hnanTrue : x.isnan = true
  · rw [lt_IEEEFloat_eq]
    simp [Fl.lt, hnanTrue]
  · have hnan : x.isnan = false := Bool.eq_false_iff.mpr hnanTrue
    by_cases hfinite : x.isfinite = true
    · have hdNat := (Fl.toRat_key (good_fty F) x hfinite).1
      have hd : (0 : Int) < (x.toRat.2 : Int) := by exact_mod_cast hdNat
      have hDen : (0 : Int) < F.fmt.den := by exact_mod_cast F.fmt.den_pos
      have hscale := (Fl.toRat_key (good_fty F) x hfinite).2
      have hnum' : 0 ≤ x.toRat.1 * (F.fmt.den : Int) := Int.mul_nonneg hnum (by omega)
      have hkey : 0 ≤ x.key := by
        by_cases hkeyNeg : x.key < 0
        · have hprod : x.key * (x.toRat.2 : Int) < 0 := Int.mul_neg_of_neg_of_pos hkeyNeg hd
          rw [← hscale] at hprod
          omega
        · omega
      unfold JuliaLean.base.float.zero_float
      rw [lt_IEEEFloat_eq, Fl.lt_key hnan hnanZero, hz.2]
      exact decide_eq_false (by omega)
    · have hnotfinite : x.isfinite = false := Bool.eq_false_iff.mpr hfinite
      have hexp : x.expField = F.fmt.emax := by
        unfold Fl.isfinite at hnotfinite
        simp only [bne_eq_false_iff_eq] at hnotfinite
        exact hnotfinite
      have hfrac : x.frac = 0 := by
        by_cases hfrac : x.frac = 0
        · exact hfrac
        · have hbad : x.isnan = true := by simp [Fl.isnan, hexp, hfrac]
          have : False := by simp [hnan] at hbad
          exact this.elim
      have hinf : x.isinf = true := by simp [Fl.isinf, hexp, hfrac]
      have hsign : x.signbit = false := by
        cases hs : x.signbit with
        | false => rfl
        | true => exact (hnotNegInf ⟨hinf, hs⟩).elim
      have hkey := Fl.inf_key_eq (good_fty F) x hinf
      have hpos : (0 : Int) <
          ((2 ^ F.fmt.sb * 2 ^ (F.fmt.emax - 1) : Nat) : Int) := by
        exact_mod_cast Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      have hkeyNonneg : 0 ≤ x.key := by
        rw [hkey, if_neg (by simpa [hsign])]
        omega
      unfold JuliaLean.base.float.zero_float
      rw [lt_IEEEFloat_eq, Fl.lt_key hnan hnanZero, hz.2]
      exact decide_eq_false (by omega)

theorem rationalize_negative_tolerance_proven : rationalize_negative_tolerance := by
  intro T F Tol i f tf showTol x tol ht
  cases tf with
  | ieee ft ops =>
    have hratio : tol.toRat.1 < 0 ∨
        (tol.isinf = true ∧ JuliaLean.base.float.signbit_float tol = true) := by
      simpa [FloatParameters.ratio, FloatParameters.isinf, FloatParameters.signbit,
        isinf_IEEEFloat_eq] using ht
    have hnegative := hratio.elim
      (floatLtZero_of_ratio_lt_zero tol)
      (fun h => by
        have hsign : tol.signbit = true := by
          have hsign := h.2
          rw [signbit_float_eq] at hsign
          exact hsign
        exact floatLtZero_of_negative_infinity tol h.1 hsign)
    have hnegative' : FloatParameters.negative (.ieee ft ops) tol = true := by
      simpa [FloatParameters.negative] using hnegative
    simp [approx, rationalizeAbstractFloatSource, hnegative', throw, throwThe,
      MonadExceptOf.throw, Bind.bind, ExceptT.bind, ExceptT.pure, ExceptT.mk,
      ExceptT.bindCont, Option.bind, Except.bind]

theorem rationalize_unsigned_negative_proven : rationalize_unsigned_negative := by
  intro T F Tol i f tf showTol x tol ht hu hx
  cases f with
  | ieee ft ops =>
    cases tf with
    | ieee tfmt tops =>
      have htol : 0 ≤ tol.toRat.1 ∧ ¬ (tol.isinf = true ∧ tol.signbit = true) := by
        simpa [FloatParameters.ratio, FloatParameters.isinf, FloatParameters.signbit,
          isinf_IEEEFloat_eq, signbit_float_eq] using ht
      have htolNegative : FloatParameters.negative (.ieee tfmt tops) tol = false := by
        simpa [FloatParameters.negative] using
          floatLtZero_of_ratio_nonnegative tol htol.1 htol.2
      have hx' : x.toRat.1 < 0 ∨
          (x.isinf = true ∧ JuliaLean.base.float.signbit_float x = true) := by
        simpa [FloatParameters.ratio, FloatParameters.isinf, FloatParameters.signbit,
          isinf_IEEEFloat_eq] using hx
      have hxNegative : FloatParameters.negative (.ieee ft ops) x = true := by
        have hlt := hx'.elim
          (floatLtZero_of_ratio_lt_zero x)
          (fun h => by
            have hsign : x.signbit = true := by
              have hsign := h.2
              rw [signbit_float_eq] at hsign
              exact hsign
            exact floatLtZero_of_negative_infinity x h.1 hsign)
        simpa [FloatParameters.negative] using hlt
      simp [approx, rationalizeAbstractFloatSource, htolNegative, hu, hxNegative,
        throwNegateUnsignedSource, throw, throwThe, MonadExceptOf.throw, ExceptT.mk,
        ExceptT.bind, ExceptT.bindCont, Option.bind, Bind.bind, ExceptT.pure, Except.bind]

theorem rationalize_infinity_proven : rationalize_infinity := by
  intro T F Tol i f tf showTol x tol ht hn hx hu hm
  cases i with
  | bits t =>
    cases f with
    | ieee ft ops =>
      cases tf with
      | ieee tfmt tops =>
        have htol : 0 ≤ tol.toRat.1 ∧ ¬ (tol.isinf = true ∧ tol.signbit = true) := by
          simpa [FloatParameters.ratio, FloatParameters.isinf, FloatParameters.signbit,
            isinf_IEEEFloat_eq, signbit_float_eq] using ht
        have htolNegative : FloatParameters.negative (.ieee tfmt tops) tol = false := by
          simpa [FloatParameters.negative] using
            floatLtZero_of_ratio_nonnegative tol htol.1 htol.2
        have hnan : x.isnan = false := by
          simpa [FloatParameters.isnan, isnan_IEEEFloat_eq] using hn
        have hinf : x.isinf = true := by
          simpa [FloatParameters.isinf, isinf_IEEEFloat_eq] using hx
        have htolLess : JuliaLean.base.float.lt_IEEEFloat tol
            (JuliaLean.base.float.zero_float tfmt) = false := by
          simpa [FloatParameters.negative] using htolNegative
        by_cases hnegative : FloatParameters.negative (.ieee ft ops) x = true
        · have hnegativeLess : JuliaLean.base.float.lt_IEEEFloat x
              (JuliaLean.base.float.zero_float ft) = true := by
            simpa [FloatParameters.negative] using hnegative
          let q : Rat t := unsafeRationalSameSource (jintOps t).minusOne (jintOps t).zero
          have hzero : val (.bits t) (jintOps t).zero = 0 := by
            change wrapInt t 0 = 0
            apply wrapInt_of_inRange
            cases t <;> decide
          have hminus : val (.bits t) (jintOps t).minusOne = -1 := by
            simpa [val, IntegerParameters.ops] using hm hnegative
          have hunsignedFalseJ : (jintOps t).isUnsignedOrBool = false := by
            cases hunsigned : (jintOps t).isUnsignedOrBool with
            | false => rfl
            | true =>
              have hnegativeFalse : FloatParameters.negative (.ieee ft ops) x = false :=
                hu (by simpa [IntegerParameters.ops] using hunsigned)
              rw [hnegative] at hnegativeFalse
              cases hnegativeFalse
          have htSigned : t.signed = true := by
            cases ht : t.signed with
            | false =>
              have hunsigned : (jintOps t).isUnsignedOrBool = true := by
                simp [jintOps, ht]
              rw [hunsigned] at hunsignedFalseJ
              cases hunsignedFalseJ
            | true => rfl
          have hrun : approx (.bits t) (.ieee ft ops) (.ieee tfmt tops) showTol x tol =
              some (.ok q) := by
            unfold approx
            dsimp only [IntegerParameters.ops]
            simp [rationalizeAbstractFloatSource, htolLess, htSigned,
              hnegativeLess, hnan, hinf, q, FloatParameters.negative,
              FloatParameters.isnan, FloatParameters.isinf, isinf_IEEEFloat_eq,
              isnan_IEEEFloat_eq, jintOps, Bind.bind, ExceptT.bind, ExceptT.pure,
              ExceptT.mk, ExceptT.bindCont, Option.bind, Pure.pure, Except.pure,
              Except.bind]
          have hrd : rd (.bits t) q = 0 := by
            change val (.bits t) (jintOps t).zero = 0
            exact hzero
          have hrn : rn (.bits t) q = -1 := by
            change val (.bits t) (jintOps t).minusOne = -1
            exact hminus
          have hcan : Canonical (.bits t) q := by
            unfold Canonical
            rw [hrd, hrn]
            simp
          refine ⟨q, hrun, hcan, hrd, ?_⟩
          simpa [hnegative] using hrn
        · have hnegativeFalse : FloatParameters.negative (.ieee ft ops) x = false :=
            Bool.eq_false_iff.mpr hnegative
          have hnegativeLess : JuliaLean.base.float.lt_IEEEFloat x
              (JuliaLean.base.float.zero_float ft) = false := by
            simpa [FloatParameters.negative] using hnegativeFalse
          let q : Rat t := unsafeRationalSameSource (jintOps t).one (jintOps t).zero
          have hzero : val (.bits t) (jintOps t).zero = 0 := by
            change wrapInt t 0 = 0
            apply wrapInt_of_inRange
            cases t <;> decide
          have hone : val (.bits t) (jintOps t).one = 1 := by
            change wrapInt t 1 = 1
            apply wrapInt_of_inRange
            cases t <;> decide
          have hrun : approx (.bits t) (.ieee ft ops) (.ieee tfmt tops) showTol x tol =
              some (.ok q) := by
            unfold approx
            dsimp only [IntegerParameters.ops]
            simp [rationalizeAbstractFloatSource, htolLess, hnegativeLess,
              hnan, hinf, q, FloatParameters.negative, FloatParameters.isnan,
              FloatParameters.isinf, isinf_IEEEFloat_eq, isnan_IEEEFloat_eq,
              jintOps, Bind.bind, ExceptT.bind, ExceptT.pure, ExceptT.mk,
              ExceptT.bindCont, Option.bind, Pure.pure, Except.pure, Except.bind]
          have hrd : rd (.bits t) q = 0 := by
            change val (.bits t) (jintOps t).zero = 0
            exact hzero
          have hrn : rn (.bits t) q = 1 := by
            change val (.bits t) (jintOps t).one = 1
            exact hone
          have hcan : Canonical (.bits t) q := by
            unfold Canonical
            rw [hrd, hrn]
            simp
          refine ⟨q, hrun, hcan, hrd, ?_⟩
          simpa [hnegativeFalse] using hrn

theorem rationalize_nan_proven : rationalize_nan := by
  intro T F Tol i f tf showTol x tol ht hn hs
  cases i with
  | bits t =>
    cases f with
    | ieee ft ops =>
      cases tf with
      | ieee tfmt tops =>
        have htol : 0 ≤ tol.toRat.1 ∧ ¬ (tol.isinf = true ∧ tol.signbit = true) := by
          simpa [FloatParameters.ratio, FloatParameters.isinf, FloatParameters.signbit,
            isinf_IEEEFloat_eq, signbit_float_eq] using ht
        have htolNegative : FloatParameters.negative (.ieee tfmt tops) tol = false := by
          simpa [FloatParameters.negative] using
            floatLtZero_of_ratio_nonnegative tol htol.1 htol.2
        have htolLess : JuliaLean.base.float.lt_IEEEFloat tol
            (JuliaLean.base.float.zero_float tfmt) = false := by
          simpa [FloatParameters.negative] using htolNegative
        have hnan : x.isnan = true := by
          simpa [FloatParameters.isnan, isnan_IEEEFloat_eq] using hn
        have hsLess : JuliaLean.base.float.lt_IEEEFloat x
            (JuliaLean.base.float.zero_float ft) = false := by
          simpa [FloatParameters.negative] using hs
        have hfinite : x.isfinite = false := by
          have hnan' := hnan
          unfold Fl.isnan at hnan'
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnan'
          simp [Fl.isfinite, hnan'.1]
        have hnotInteger : x.isinteger = false := by simp [Fl.isinteger, hfinite]
        have hconvert : floatToInteger (.bits t) (.ieee ft ops) x =
            .error (.inexactError (jintOps t).typeName) := by
          change JuliaLean.base.float.intOfFloat t x = _
          unfold JuliaLean.base.float.intOfFloat
          simp [JuliaLean.base.float.intOfFloat_small,
            JuliaLean.base.float.intOfFloat_large, JuliaLean.base.float.isinteger_callee,
            hnotInteger, IntegerParameters.ops, jintOps]
        simp [approx, rationalizeAbstractFloatSource, htolLess, hsLess, hnan, hconvert,
          FloatParameters.negative, FloatParameters.isnan, isnan_IEEEFloat_eq,
          IntegerParameters.ops, jintOps, throw, throwThe, MonadExceptOf.throw,
          Bind.bind, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont,
          Option.bind, Except.bind]

def dummyIEEE (T : JuliaLean.base.float.FTy) : JuliaLean.base.math.IEEEOps T where
  sqrtLlvm x := x
  eps := JuliaLean.base.float.zero_float T
  floatmin := JuliaLean.base.float.zero_float T
  floatmax := JuliaLean.base.float.zero_float T
  invFloatmin := JuliaLean.base.float.zero_float T
  pi := JuliaLean.base.float.zero_float T
  fma x _ _ := x
  twoMul x y := (x, y)
  trunc x := x
  rem x _ := x
  flipsign x _ := x
  minFloat x _ := x
  maxFloat x _ := x
  clampUnsigned n _ _ := n
  addFast x _ := x
  oneunit x := x
  inverse x := x
  greater _ _ := false
  muladd x _ _ := x
  abs2 x := x
  haveFma := false

def dummyIEEEPair : JuliaLean.base.math.IEEEOps .f32 × JuliaLean.base.math.IEEEOps .f64 :=
  (dummyIEEE .f32, dummyIEEE .f64)

end Layer4
end JuliaLean.Proofs.base.rational
