import JuliaLean.Proofs.base.complex.square_root
import JuliaLean.Proofs.base.complex.trig_hyperbolic
import JuliaLean.Proofs.base.complex.counterexamples

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

/-- Exponential and logarithmic laws across `angle`, `log`, `log10`, `log2`, `exp`, `expm1`, `log1p`, `exp2`, and `exp10` (using `f64Ops tr` and the real `ssqs_F64_tr tr` from `JuliaLean.base.complex`):
1. For all `tr : F64Transcendentals` with odd `sin`, even `cos`, `ldexp(-y, k) = -ldexp(y, k)`, and `atan2(-y, x) = -atan2(y, x)`:
   - For all non-NaN `zr, zi : F64`, `(exp_Complex(conj z)).re = (exp_Complex z).re` and `(expm1_Complex(conj z)).re = (expm1_Complex z).re` across BOTH the half-angle `erm1 - 2*er*sin(0.5*zi)^2` branch and the `er * sincos(zi)` branch, and `(exp2_Complex(conj z)).re = (exp2_Complex z).re` and `(exp10_Complex(conj z)).re = (exp10_Complex z).re` on the real axis `zi = +0.0`
   - On the real axis `⟨zr, ±0.0⟩`, `exp_Complex` and `expm1_Complex` preserve the exact signed zero `±0.0` in `imag`
   - For `zr = -Inf` and any non-finite `zi`, `exp(-Inf + zi*im) = -0.0 + copysign(0.0, zi)*im` and `expm1(-Inf + zi*im) = -1.0 + copysign(0.0, zi)*im`, while for `zr = +Inf` and non-finite `zi`, `exp` and `expm1` return `-Inf + NaN*im`.
2. In `angle_Complex`, `log_Complex`, `log10_Complex`, and `log2_Complex` (instantiated with the real `ssqs_F64_tr tr`):
   - For all non-NaN `z : ComplexF64`:
     - `angle_Complex (conj z) = -angle_Complex z`
     - `log_Complex (conj z) = conj (log_Complex z)` (both real AND imaginary parts!)
     - `(log_Complex (-z)).re = (log_Complex z).re`
     - `(log10_Complex (conj z)).re = (log10_Complex z).re` and `(log10_Complex (-z)).re = (log10_Complex z).re`
     - `(log2_Complex (conj z)).re = (log2_Complex z).re` and `(log2_Complex (-z)).re = (log2_Complex z).re`.
3. In `log1p_Complex` (instantiated with the real `ssqs_F64_tr tr`):
   - All 4 signed zeros `(±0.0, ±0.0)` are fixed points via Kahan's `1 + z == 1` branch
   - For all non-NaN `zr, zi : F64` with `isfinite zr && isinf zi`, `log1p_Complex (conj z) = conj (log1p_Complex z)`
   - For all finite `zi : F64`, `log1p(+Inf + zi*im) = +Inf + copysign(0.0, zi)*im` and `log1p(-Inf + zi*im) = +Inf + copysign(pi, zi)*im`, and for non-finite `zi`, `log1p(±Inf + zi*im) = +Inf + NaN*im`. -/
def ExpLogOutcomeIdentities : Prop :=
  ∀ (tr : F64Transcendentals),
    (∀ x y : F64, F64.isnan x = false → F64.isnan y = false →
      tr.sincos (F64.neg x) = (F64.neg (tr.sincos x).1, (tr.sincos x).2) ∧
      (tr.sincos (F64.mul Fl64.half (F64.neg x))).1 = F64.neg (tr.sincos (F64.mul Fl64.half x)).1 ∧
      F64.isnan (tr.sincos (F64.mul Fl64.half x)).1 = false ∧
      tr.atan2 (F64.neg y) x = F64.neg (tr.atan2 y x) ∧
      (∀ k, tr.ldexp (F64.neg y) k = F64.neg (tr.ldexp y k) ∧ F64.isnan (tr.ldexp y k) = false)) →
    let o := f64Ops tr
    let sqs := ssqs_F64_tr tr
    (∀ (zr zi : F64), F64.isnan zr = false → F64.isnan zi = false →
      (exp_Complex o (conj_Complex F64.neg ⟨zr, zi⟩)).re = (exp_Complex o ⟨zr, zi⟩).re ∧
      (expm1_Complex o (conj_Complex F64.neg ⟨zr, zi⟩)).re = (expm1_Complex o ⟨zr, zi⟩).re) ∧
    (∀ (zr : F64) (s : Bool), F64.isnan zr = false →
      exp_Complex o ⟨zr, F64.zero s⟩ = ⟨tr.exp zr, F64.zero s⟩ ∧
      expm1_Complex o ⟨zr, F64.zero s⟩ = ⟨tr.expm1 zr, F64.zero s⟩) ∧
    (∀ (zr zi : F64),
      let theta2 := F64.mul zi (tr.log (F64.ofInt 2))
      let theta10 := F64.mul zi (tr.log (F64.ofInt 10))
      exp2_Complex o id ⟨zr, zi⟩ =
        (cis_Real o.sincosResult theta2).map (mul_Real_Complex F64.mul (tr.exp2 zr)) ∧
      exp10_Complex o id ⟨zr, zi⟩ =
        (cis_Real o.sincosResult theta10).map (mul_Real_Complex F64.mul (tr.exp10 zr)) ∧
      (F64.isfinite zi = true →
       F64.isfinite (tr.log (F64.ofInt 2)) = true →
       F64.isnan theta2 = false →
        (exp2_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩)).map Complex.re =
          (exp2_Complex o id ⟨zr, zi⟩).map Complex.re ∧
        (F64.isfinite (tr.exp2 zr) = true → F64.isfinite (tr.sincos theta2).1 = true →
          exp2_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩) =
            (exp2_Complex o id ⟨zr, zi⟩).map (conj_Complex F64.neg))) ∧
      (F64.isfinite zi = true →
       F64.isfinite (tr.log (F64.ofInt 10)) = true →
       F64.isnan theta10 = false →
        (exp10_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩)).map Complex.re =
          (exp10_Complex o id ⟨zr, zi⟩).map Complex.re ∧
        (F64.isfinite (tr.exp10 zr) = true → F64.isfinite (tr.sincos theta10).1 = true →
          exp10_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩) =
            (exp10_Complex o id ⟨zr, zi⟩).map (conj_Complex F64.neg)))) ∧
    (∀ zi : F64, F64.isfinite zi = false →
      exp_Complex o ⟨Fl64.ninf, zi⟩ = ⟨Fl64.nzero, Fl64.copysign Fl64.pzero zi⟩ ∧
      expm1_Complex o ⟨Fl64.ninf, zi⟩ = ⟨F64.neg F64.one, Fl64.copysign Fl64.pzero zi⟩ ∧
      exp_Complex o ⟨Fl64.inf, zi⟩ = ⟨Fl64.ninf, F64.nan⟩ ∧
      expm1_Complex o ⟨Fl64.inf, zi⟩ = ⟨Fl64.ninf, F64.nan⟩) ∧
    (∀ (z : ComplexF64), F64.isnan z.re = false → F64.isnan z.im = false →
      imag_Complex (log_Complex o id sqs z) = angle_Complex o.atan2 z ∧
      angle_Complex o.atan2 (conj_Complex F64.neg z) = F64.neg (angle_Complex o.atan2 z) ∧
      log_Complex o id sqs (conj_Complex F64.neg z) = conj_Complex F64.neg (log_Complex o id sqs z) ∧
      real_Complex (log_Complex o id sqs (neg_Complex F64.neg z)) = real_Complex (log_Complex o id sqs z) ∧
      real_Complex (log10_Complex o id sqs (conj_Complex F64.neg z)) = real_Complex (log10_Complex o id sqs z) ∧
      real_Complex (log10_Complex o id sqs (neg_Complex F64.neg z)) = real_Complex (log10_Complex o id sqs z) ∧
      real_Complex (log2_Complex o id sqs (conj_Complex F64.neg z)) = real_Complex (log2_Complex o id sqs z) ∧
      real_Complex (log2_Complex o id sqs (neg_Complex F64.neg z)) = real_Complex (log2_Complex o id sqs z)) ∧
    (∀ (zr : F64) (si : Bool), F64.isfinite zr = true → F64.eq (F64.add F64.one zr) F64.one = true →
      log1p_Complex o sqs ⟨zr, F64.zero si⟩ = ⟨zr, F64.zero si⟩) ∧
    (∀ (zr zi : F64), F64.isfinite zr = true → F64.isinf zi = true →
      log1p_Complex o sqs (conj_Complex F64.neg ⟨zr, zi⟩) =
        conj_Complex F64.neg (log1p_Complex o sqs ⟨zr, zi⟩)) ∧
    (∀ zi : F64,
      (F64.isfinite zi = true →
        log1p_Complex o sqs ⟨Fl64.inf, zi⟩ = ⟨Fl64.inf, Fl64.copysign Fl64.pzero zi⟩ ∧
        log1p_Complex o sqs ⟨Fl64.ninf, zi⟩ = ⟨Fl64.inf, Fl64.copysign Fl64.pi zi⟩) ∧
      (F64.isfinite zi = false →
        log1p_Complex o sqs ⟨Fl64.inf, zi⟩ = ⟨Fl64.inf, F64.nan⟩ ∧
        log1p_Complex o sqs ⟨Fl64.ninf, zi⟩ = ⟨Fl64.inf, F64.nan⟩))

private theorem expLogOutcomeIdentities_proven : ExpLogOutcomeIdentities := by
  intro tr htr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro zr zi hzr hzi
    have hsc := (htr zi zr hzi hzr).1
    have hsh := (htr zi zr hzi hzr).2.1
    have hsh_nan := (htr zi zr hzi hzr).2.2.1
    have hsh_sq :
        F64.mul (F64.neg (tr.sincos (F64.mul Fl64.half zi)).1) (F64.neg (tr.sincos (F64.mul Fl64.half zi)).1) =
        F64.mul (tr.sincos (F64.mul Fl64.half zi)).1 (tr.sincos (F64.mul Fl64.half zi)).1 :=
      mul_neg_neg_of_not_nan _ _ hsh_nan hsh_nan
    constructor
    · unfold exp_Complex conj_Complex f64Ops reim real_Complex imag_Complex
      simp only [hzr, isfinite_neg, iszero_neg, hsc, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : F64.isfinite zi = true
      · by_cases h2 : F64.iszero zi = true <;> simp [h1, h2]
      · by_cases h2 : F64.eq zr Fl64.inf = true
        · simp [h1, h2]
        · by_cases h3 : F64.eq zr Fl64.ninf = true <;> simp [h1, h2, h3]
    · unfold expm1_Complex conj_Complex f64Ops reim real_Complex imag_Complex
      simp only [hzr, isfinite_neg, eq_zero_neg, hsc, hsh, hsh_sq, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : F64.isfinite zi = true
      · by_cases h2 : F64.eq zi Fl64.pzero = true
        · simp [h1, h2]
        · simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split <;> rfl
      · by_cases h2 : F64.eq zr Fl64.inf = true
        · simp [h1, h2]
        · by_cases h3 : F64.eq zr Fl64.ninf = true <;> simp [h1, h2, h3]
  · intro zr s hnan
    have hfin0 : F64.isfinite (F64.zero s) = true := by cases s <;> decide
    have hz0 : F64.iszero (F64.zero s) = true := by cases s <;> decide
    have heq0 : F64.eq (F64.zero s) Fl64.pzero = true := by cases s <;> decide
    unfold exp_Complex expm1_Complex f64Ops reim real_Complex imag_Complex
    simp [hnan, hfin0, hz0, heq0]
  · intro zr zi
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [exp2_Complex, cis_Real, real_Complex, imag_Complex, id_eq,
        f64Ops_exp2, f64Ops_mul, f64Ops_log, f64Ops_ofInt]
      cases (f64Ops tr).sincosResult (F64.mul zi (tr.log (F64.ofInt 2))) with
      | ok pair => cases pair; rfl
      | error e => rfl
    · simp only [exp10_Complex, cis_Real, real_Complex, imag_Complex, id_eq,
        f64Ops_exp10, f64Ops_mul, f64Ops_log, f64Ops_ofInt]
      cases (f64Ops tr).sincosResult (F64.mul zi (tr.log (F64.ofInt 10))) with
      | ok pair => cases pair; rfl
      | error e => rfl
    · intro hzi hlog2 hth2
      have hsc := (htr (F64.mul zi (tr.log (F64.ofInt 2))) Fl64.pzero hth2 (by decide)).1
      have hmul_neg := mul_neg_left_of_finite zi (tr.log (F64.ofInt 2)) hzi hlog2
      unfold exp2_Complex conj_Complex real_Complex imag_Complex id
      by_cases hi : F64.isinf (F64.mul zi (tr.log (F64.ofInt 2))) = true
      · simp [FloatOps.sincosResult, checkedFloatTrigPair, hmul_neg, hth2, hi, isnan_neg, isinf_neg,
          bind, pure, Except.bind, Except.pure, Except.map]
      · simp [FloatOps.sincosResult, checkedFloatTrigPair, hmul_neg, hth2, hi, hsc, isnan_neg, isinf_neg,
          bind, pure, Except.bind, Except.pure, Except.map]
        intro hexp2 hs2
        exact mul_neg_right_of_finite (tr.exp2 zr) _ hexp2 hs2
    · intro hzi hlog10 hth10
      have hsc := (htr (F64.mul zi (tr.log (F64.ofInt 10))) Fl64.pzero hth10 (by decide)).1
      have hmul_neg := mul_neg_left_of_finite zi (tr.log (F64.ofInt 10)) hzi hlog10
      unfold exp10_Complex conj_Complex real_Complex imag_Complex id
      by_cases hi : F64.isinf (F64.mul zi (tr.log (F64.ofInt 10))) = true
      · simp [FloatOps.sincosResult, checkedFloatTrigPair, hmul_neg, hth10, hi, isnan_neg, isinf_neg,
          bind, pure, Except.bind, Except.pure, Except.map]
      · simp [FloatOps.sincosResult, checkedFloatTrigPair, hmul_neg, hth10, hi, hsc, isnan_neg, isinf_neg,
          bind, pure, Except.bind, Except.pure, Except.map]
        intro hexp10 hs10
        exact mul_neg_right_of_finite (tr.exp10 zr) _ hexp10 hs10
  · intro zi hnf
    have h1 : F64.isnan Fl64.ninf = false := by decide
    have h2 : F64.eq Fl64.ninf Fl64.inf = false := by decide
    have h3 : F64.eq Fl64.ninf Fl64.ninf = true := by decide
    have h4 : F64.neg Fl64.pzero = Fl64.nzero := by decide
    have h5 : F64.isnan Fl64.inf = false := by decide
    have h6 : F64.eq Fl64.inf Fl64.inf = true := by decide
    have h7 : F64.neg Fl64.inf = Fl64.ninf := by decide
    unfold exp_Complex expm1_Complex f64Ops reim real_Complex imag_Complex
    simp [h1, hnf, h2, h3, h4, h5, h6, h7]
  · intro z hzr hzi
    have hld : ∀ v k, F64.isnan v = false →
        tr.ldexp (F64.neg v) k = F64.neg (tr.ldexp v k) ∧ F64.isnan (tr.ldexp v k) = false := by
      intro v k hv
      exact (htr v v hv hv).2.2.2.2 k
    have hss := ssqs_F64_tr_symm tr hld z.re z.im hzr hzi
    have hatan := (htr z.re z.im hzr hzi).2.2.2.1
    unfold log10_Complex log2_Complex log_Complex div_Complex_Real angle_Complex
      conj_Complex neg_Complex f64Ops reim real_Complex imag_Complex
    simp only [id_eq, abs_neg_f64, hatan]
    change True ∧ True ∧
      ({ re := (let (ρ, k) := ssqs_F64_tr tr z.re (F64.neg z.im); _), im := F64.neg (tr.atan2 z.im z.re) } : ComplexF64) = _ ∧
      (let (ρ, k) := ssqs_F64_tr tr (F64.neg z.re) (F64.neg z.im); _) = (let (ρ, k) := ssqs_F64_tr tr z.re z.im; _) ∧
      F64.div (let (ρ, k) := ssqs_F64_tr tr z.re (F64.neg z.im); _) _ = _ ∧
      F64.div (let (ρ, k) := ssqs_F64_tr tr (F64.neg z.re) (F64.neg z.im); _) _ = _ ∧
      F64.div (let (ρ, k) := ssqs_F64_tr tr z.re (F64.neg z.im); _) _ = _ ∧
      F64.div (let (ρ, k) := ssqs_F64_tr tr (F64.neg z.re) (F64.neg z.im); _) _ = _
    rw [hss.1, hss.2]
    exact ⟨trivial, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro zr si hfin heq1
    have hinf : F64.isinf (F64.zero si) = false := by cases si <;> decide
    have hz0 : F64.iszero (F64.zero si) = true := by cases si <;> decide
    unfold log1p_Complex eq_Complex_Real isreal_Complex reim real_Complex imag_Complex
    simp [hfin, hinf, hz0, heq1]
  · intro zr zi hfin hinf
    have hzr : F64.isnan zr = false := by
      rw [isfinite_iff_not_nan_not_inf] at hfin
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfin
      exact hfin.1
    have hzi : F64.isnan zi = false := by
      unfold F64.isinf F64.abs F64.toBits F64.ofBits at hinf
      unfold F64.isnan F64.exponentField F64.fraction F64.toBits
      simp only [BitVec.toNat_ofNat, beq_iff_eq] at hinf ⊢
      have : zi.toNat % 2^52 = 0 := by omega
      simp [this]
    have hld : ∀ v k, F64.isnan v = false →
        tr.ldexp (F64.neg v) k = F64.neg (tr.ldexp v k) ∧ F64.isnan (tr.ldexp v k) = false := by
      intro v k hv
      exact (htr v v hv hv).2.2.2.2 k
    have hss := (ssqs_F64_tr_symm tr hld zr zi hzr hzi).1
    have hatan := (htr zr zi hzr hzi).2.2.2.1
    have hinf_neg : F64.isinf (F64.neg zi) = true := by rw [isinf_neg, hinf]
    unfold log1p_Complex log_Complex angle_Complex conj_Complex f64Ops reim real_Complex imag_Complex
    simp only [hfin, hinf, hinf_neg, ↓reduceIte, id_eq, abs_neg_f64, hatan]
    change ({ re := (let (ρ, k) := ssqs_F64_tr tr zr (F64.neg zi); _), im := _ } : ComplexF64) = _
    rw [hss]
  · intro zi
    have h1 : F64.isfinite Fl64.inf = false := by decide
    have h2 : F64.isnan Fl64.inf = false := by decide
    have h3 : F64.lt Fl64.pzero Fl64.inf = true := by decide
    have h4 : F64.isfinite Fl64.ninf = false := by decide
    have h5 : F64.isnan Fl64.ninf = false := by decide
    have h6 : F64.lt Fl64.pzero Fl64.ninf = false := by decide
    constructor
    · intro hfin
      unfold log1p_Complex f64Ops reim real_Complex imag_Complex
      simp [h1, h2, h3, h4, h5, h6, hfin]
    · intro hnf
      unfold log1p_Complex f64Ops reim real_Complex imag_Complex
      simp [h1, h2, h4, h5, hnf]

/-- The binary64 bits of `log(10.0)` used by `exp10(::ComplexF64)`. -/
private def logTen64 : F64 := F64.ofBits 0x40026bb1bbb55516

def ExpLogSpecialValues : Prop :=
  ExpLogOutcomeIdentities ∧
  ∀ (tr : F64Transcendentals), tr.log (F64.ofInt 10) = logTen64 →
    ∀ (zr zi : F64), F64.isfinite zr = true → F64.isfinite zi = true →
    ∃ v, exp10_Complex (f64Ops tr) id ⟨zr, zi⟩ = .ok v

private theorem largest_phase_overflows : F64.mul F64.floatmax logTen64 = Fl64.inf := by
  let m : Nat := (2^53 - 1) * 2^971
  have hx : F64.toRat F64.floatmax = ((m : Int), 1) := by decide +kernel
  have hy : F64.toRat logTen64 = (5184960683398422, 2251799813685248) := by decide +kernel
  have hc : F64.isnan F64.floatmax = false ∧ F64.isnan logTen64 = false ∧
      F64.isinf F64.floatmax = false ∧ F64.isinf logTen64 = false ∧
      (F64.signbit F64.floatmax != F64.signbit logTen64) = false := by decide
  unfold F64.mul
  simp only [hx, hy, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
    Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
  let n : Nat := m * 5184960683398422
  have hnum : (m : Int) * 5184960683398422 = (n : Int) := rfl
  have hn : ((n : Int) == 0) = false := by decide +kernel
  have he : 1024 ≤ F64.floorLog2Rat n 2251799813685248 := by decide +kernel
  exact (congrArg (fun v => F64.roundRat v 2251799813685248 false) hnum).trans
    (positiveRoundOverflow _ _ (by decide) hn he)

theorem exp10ImaginaryPhaseOverflow_witness (tr : F64Transcendentals)
    (hlog : tr.log (F64.ofInt 10) = logTen64) :
    exp10_Complex (f64Ops tr) id ⟨Fl64.pzero, F64.floatmax⟩ =
      .error (.domainError "sincos") := by
  have hphase := largest_phase_overflows
  have hinf : F64.isinf Fl64.inf = true := by decide
  have hnan : F64.isnan Fl64.inf = false := by decide
  simp only [exp10_Complex, id_eq, real_Complex, imag_Complex, f64Ops_mul, f64Ops_ofInt, f64Ops_log,
    hlog, hphase, FloatOps.sincosResult, checkedFloatTrigPair, f64Ops_isinf, f64Ops_isnan,
    hinf, hnan, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]

theorem expLogSpecialValues_refuted : ¬ ExpLogSpecialValues := by
  intro claim
  let tr := { overflowWitnessCalls with log := fun _ => logTen64 }
  obtain ⟨v, h⟩ := claim.2 tr rfl Fl64.pzero F64.floatmax (by decide) (by decide)
  have incompatible := (exp10ImaginaryPhaseOverflow_witness tr rfl).symm.trans h
  cases incompatible

open JuliaLean.Reasonable

private def ExpLogOutcomeIdentitiesReasonable : Prop :=
  ∀ (tr : F64Transcendentals),
    (∀ x y : F64, F64.isnan x = false → F64.isnan y = false →
      tr.sincos (F64.neg x) = (F64.neg (tr.sincos x).1, (tr.sincos x).2) ∧
      (tr.sincos (F64.mul Fl64.half (F64.neg x))).1 = F64.neg (tr.sincos (F64.mul Fl64.half x)).1 ∧
      F64.isnan (tr.sincos (F64.mul Fl64.half x)).1 = false ∧
      tr.atan2 (F64.neg y) x = F64.neg (tr.atan2 y x) ∧
      (∀ k, tr.ldexp (F64.neg y) k = F64.neg (tr.ldexp y k) ∧ F64.isnan (tr.ldexp y k) = false)) →
    let o := f64Ops tr
    let sqs := ssqs_F64_tr tr
    (∀ (zr zi : F64), ReasonableF64 zr → ReasonableF64 zi → F64.isnan zr = false → F64.isnan zi = false →
      (exp_Complex o (conj_Complex F64.neg ⟨zr, zi⟩)).re = (exp_Complex o ⟨zr, zi⟩).re ∧
      (expm1_Complex o (conj_Complex F64.neg ⟨zr, zi⟩)).re = (expm1_Complex o ⟨zr, zi⟩).re) ∧
    (∀ (zr : F64) (s : Bool), ReasonableF64 zr → F64.isnan zr = false →
      exp_Complex o ⟨zr, F64.zero s⟩ = ⟨tr.exp zr, F64.zero s⟩ ∧
      expm1_Complex o ⟨zr, F64.zero s⟩ = ⟨tr.expm1 zr, F64.zero s⟩) ∧
    (∀ (zr zi : F64), ReasonableF64 zr → ReasonableF64 zi →
      let theta2 := F64.mul zi (tr.log (F64.ofInt 2))
      let theta10 := F64.mul zi (tr.log (F64.ofInt 10))
      exp2_Complex o id ⟨zr, zi⟩ =
        (cis_Real o.sincosResult theta2).map (mul_Real_Complex F64.mul (tr.exp2 zr)) ∧
      exp10_Complex o id ⟨zr, zi⟩ =
        (cis_Real o.sincosResult theta10).map (mul_Real_Complex F64.mul (tr.exp10 zr)) ∧
      (F64.isfinite zi = true →
       F64.isfinite (tr.log (F64.ofInt 2)) = true →
       F64.isnan theta2 = false →
        (exp2_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩)).map Complex.re =
          (exp2_Complex o id ⟨zr, zi⟩).map Complex.re ∧
        (F64.isfinite (tr.exp2 zr) = true → F64.isfinite (tr.sincos theta2).1 = true →
          exp2_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩) =
            (exp2_Complex o id ⟨zr, zi⟩).map (conj_Complex F64.neg))) ∧
      (F64.isfinite zi = true →
       F64.isfinite (tr.log (F64.ofInt 10)) = true →
       F64.isnan theta10 = false →
        (exp10_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩)).map Complex.re =
          (exp10_Complex o id ⟨zr, zi⟩).map Complex.re ∧
        (F64.isfinite (tr.exp10 zr) = true → F64.isfinite (tr.sincos theta10).1 = true →
          exp10_Complex o id (conj_Complex F64.neg ⟨zr, zi⟩) =
            (exp10_Complex o id ⟨zr, zi⟩).map (conj_Complex F64.neg)))) ∧
    (∀ zi : F64, ReasonableF64 zi → F64.isfinite zi = false →
      exp_Complex o ⟨Fl64.ninf, zi⟩ = ⟨Fl64.nzero, Fl64.copysign Fl64.pzero zi⟩ ∧
      expm1_Complex o ⟨Fl64.ninf, zi⟩ = ⟨F64.neg F64.one, Fl64.copysign Fl64.pzero zi⟩ ∧
      exp_Complex o ⟨Fl64.inf, zi⟩ = ⟨Fl64.ninf, F64.nan⟩ ∧
      expm1_Complex o ⟨Fl64.inf, zi⟩ = ⟨Fl64.ninf, F64.nan⟩) ∧
    (∀ (z : ComplexF64), ReasonableF64 z.re → ReasonableF64 z.im →
        F64.isnan z.re = false → F64.isnan z.im = false →
      imag_Complex (log_Complex o id sqs z) = angle_Complex o.atan2 z ∧
      angle_Complex o.atan2 (conj_Complex F64.neg z) = F64.neg (angle_Complex o.atan2 z) ∧
      log_Complex o id sqs (conj_Complex F64.neg z) = conj_Complex F64.neg (log_Complex o id sqs z) ∧
      real_Complex (log_Complex o id sqs (neg_Complex F64.neg z)) = real_Complex (log_Complex o id sqs z) ∧
      real_Complex (log10_Complex o id sqs (conj_Complex F64.neg z)) = real_Complex (log10_Complex o id sqs z) ∧
      real_Complex (log10_Complex o id sqs (neg_Complex F64.neg z)) = real_Complex (log10_Complex o id sqs z) ∧
      real_Complex (log2_Complex o id sqs (conj_Complex F64.neg z)) = real_Complex (log2_Complex o id sqs z) ∧
      real_Complex (log2_Complex o id sqs (neg_Complex F64.neg z)) = real_Complex (log2_Complex o id sqs z)) ∧
    (∀ (zr : F64) (si : Bool), ReasonableF64 zr →
        F64.isfinite zr = true → F64.eq (F64.add F64.one zr) F64.one = true →
      log1p_Complex o sqs ⟨zr, F64.zero si⟩ = ⟨zr, F64.zero si⟩) ∧
    (∀ (zr zi : F64), ReasonableF64 zr → ReasonableF64 zi → F64.isfinite zr = true → F64.isinf zi = true →
      log1p_Complex o sqs (conj_Complex F64.neg ⟨zr, zi⟩) =
        conj_Complex F64.neg (log1p_Complex o sqs ⟨zr, zi⟩)) ∧
    (∀ zi : F64, ReasonableF64 zi →
      (F64.isfinite zi = true →
        log1p_Complex o sqs ⟨Fl64.inf, zi⟩ = ⟨Fl64.inf, Fl64.copysign Fl64.pzero zi⟩ ∧
        log1p_Complex o sqs ⟨Fl64.ninf, zi⟩ = ⟨Fl64.inf, Fl64.copysign Fl64.pi zi⟩) ∧
      (F64.isfinite zi = false →
        log1p_Complex o sqs ⟨Fl64.inf, zi⟩ = ⟨Fl64.inf, F64.nan⟩ ∧
        log1p_Complex o sqs ⟨Fl64.ninf, zi⟩ = ⟨Fl64.inf, F64.nan⟩))

private theorem expLogOutcomeIdentities_weaken (h : ExpLogOutcomeIdentities) :
    ExpLogOutcomeIdentitiesReasonable := by
  intro tr ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h tr ht
  exact ⟨fun zr zi _ _ => h1 zr zi, fun zr s _ => h2 zr s,
    fun zr zi _ _ => h3 zr zi, fun zi _ => h4 zi, fun z _ _ => h5 z,
    fun zr si _ => h6 zr si, fun zr zi _ _ => h7 zr zi, fun zi _ => h8 zi⟩

def ExpLogSpecialValuesReasonable : Prop :=
  ExpLogOutcomeIdentitiesReasonable ∧
  ∀ (tr : F64Transcendentals), tr.log (F64.ofInt 10) = logTen64 →
    ∀ (zr zi : F64), ReasonableF64 zr → ReasonableF64 zi →
      F64.isfinite zr = true → F64.isfinite zi = true →
      ∃ v, exp10_Complex (f64Ops tr) id ⟨zr, zi⟩ = .ok v

theorem ExpLogSpecialValuesReasonable_weaken : ExpLogSpecialValues → ExpLogSpecialValuesReasonable :=
  fun h => ⟨expLogOutcomeIdentities_weaken h.1, fun tr hlog zr zi _ _ => h.2 tr hlog zr zi⟩

theorem expLogSpecialValuesReasonable_proven : ExpLogSpecialValuesReasonable := by
  refine ⟨expLogOutcomeIdentities_weaken expLogOutcomeIdentities_proven, ?_⟩
  intro tr hlog zr zi _ hzi _ hzf
  have hp := reasonableMulFinite zi logTen64 hzf (by decide) hzi (by decide)
  have hp' : (!F64.isnan (F64.mul zi logTen64) && !F64.isinf (F64.mul zi logTen64)) = true :=
    (isfinite_iff_not_nan_not_inf _).symm.trans hp
  have ⟨hn, hi⟩ := Bool.and_eq_true_iff.mp hp'
  have hpn : F64.isnan (F64.mul zi logTen64) = false := by simpa only [Bool.not_eq_true'] using hn
  have hpi : F64.isinf (F64.mul zi logTen64) = false := by simpa only [Bool.not_eq_true'] using hi
  simp only [exp10_Complex, id_eq, real_Complex, imag_Complex, f64Ops_mul, f64Ops_ofInt,
    f64Ops_log, hlog, FloatOps.sincosResult, checkedFloatTrigPair, f64Ops_isinf, f64Ops_isnan,
    hpn, hpi, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  exact ⟨_, rfl⟩


end JuliaLean.Proofs.base.complex
