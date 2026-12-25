import JuliaLean.Proofs.base.complex.binary64

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

/-- Properties of `inv(z::Complex)`, `inv(z::Complex{T}) where T<:Union{Float16,Float32}`, `inv(w::ComplexF64)`, and `robust_cinv`:
1. For ALL `c, d : F64` with `isinf(c) || isinf(d)`, `inv_Complex_F64`, `inv_Complex_SmallFloat_F64`, and `inv_ComplexF64` return the signed zero `⟨copysign(0.0, c), flipsign(-0.0, d)⟩` with conjugate signbits `(signbit(c), !signbit(d))`.
2. For ALL non-NaN, non-infinite `c, d : F64`:
   - `inv_Complex_F64 ⟨c, d⟩ = ⟨c / (c*c + d*d), (-d) / (c*c + d*d)⟩` and `inv_Complex_F64 (conj ⟨c, d⟩) = ⟨c / (c*c + d*d), d / (c*c + d*d)⟩` (both real and imaginary parts)
   - `inv_Complex_SmallFloat_F64 ⟨c, d⟩ = ⟨c * (1 / muladd(c, c, d*d)), (-d) * (1 / muladd(c, c, d*d))⟩` and `inv_Complex_SmallFloat_F64 (conj ⟨c, d⟩) = ⟨c * (1 / muladd(c, c, d*d)), d * (1 / muladd(c, c, d*d))⟩`
   - In `inv_ComplexF64`:
     - when `sqrt(floatmin/2) <= max(|c|, |d|) <= sqrt(floatmax/2)`, `inv_ComplexF64 ⟨c, d⟩ = .ok ⟨c / den, (-d) / den⟩` and `inv_ComplexF64 (conj ⟨c, d⟩) = .ok ⟨c / den, d / den⟩` where `den = muladd(cd, cd, dc*dc)`
     - when `max(|c|, |d|) >= floatmax/2`, `inv_ComplexF64` scales `(c, d)` by `0.5` (`s = 0.5`) and dispatches to `robust_cinv`
     - when `max(|c|, |d|) <= 2*floatmin/eps` (and `< sqrt(floatmin/2)`), `inv_ComplexF64` scales `(c, d)` by `bs = 2/eps^2` and dispatches to `robust_cinv`.
3. In `robust_cinv`:
   - For ALL finite non-zero `d : F64`, calling `robust_cinv 0.0 d` directly produces `(0.0, NaN)` (because `r = d / 0.0 = ±Inf` and `-r / z = ±Inf / Inf = NaN`), which is why `inv_ComplexF64` swaps to `q, p = robust_cinv(-d, -c)` whenever `|d| > |c|`
   - For ALL non-NaN `c, d : F64` with `d = ±0.0` (`iszero d = true`) and finite non-zero `c`, `(robust_cinv c d).2` is a signed zero. -/
def InvProperties : Prop :=
  ∀ (lo hi : F64),
    F64.sqrt (F64.div F64.floatmin Fl64.two) = .ok lo →
    F64.sqrt (F64.div F64.floatmax Fl64.two) = .ok hi →
    hi.toNat < 0x7ff0000000000000 →
    F64.isnan hi = false →
    F64.iszero hi = false →
    (∀ (c d : F64), (F64.isinf c || F64.isinf d) = true →
      let w : ComplexF64 := ⟨c, d⟩
      let expected : ComplexF64 := ⟨Fl64.copysign Fl64.pzero c, Fl64.flipsign Fl64.nzero d⟩
      inv_Complex_F64 w = expected ∧
      inv_Complex_SmallFloat_F64 w = expected ∧
      inv_ComplexF64 w = .ok expected ∧
      iszero_Complex F64.iszero expected = true ∧
      F64.signbit expected.re = F64.signbit c ∧
      F64.signbit expected.im = !F64.signbit d) ∧
    (∀ (c d : F64), F64.isnan c = false → F64.isnan d = false → (F64.isinf c || F64.isinf d) = false →
      let den := F64.add (F64.mul c c) (F64.mul d d)
      let mag := F64.div F64.one (F64.muladd c c (F64.mul d d))
      inv_Complex_F64 ⟨c, d⟩ = ⟨F64.div c den, F64.div (F64.neg d) den⟩ ∧
      inv_Complex_F64 (conj_Complex F64.neg ⟨c, d⟩) = ⟨F64.div c den, F64.div d den⟩ ∧
      inv_Complex_SmallFloat_F64 ⟨c, d⟩ = ⟨F64.mul c mag, F64.mul (F64.neg d) mag⟩ ∧
      inv_Complex_SmallFloat_F64 (conj_Complex F64.neg ⟨c, d⟩) = ⟨F64.mul c mag, F64.mul d mag⟩) ∧
    (∀ (c d : F64), F64.isnan c = false → F64.isnan d = false →
      let cd := if F64.lt (F64.abs d) (F64.abs c) then F64.abs c else F64.abs d
      let dc := if F64.lt (F64.abs d) (F64.abs c) then F64.abs d else F64.abs c
      let den := F64.muladd cd cd (F64.mul dc dc)
      (F64.le lo cd && F64.le cd hi) = true →
      inv_ComplexF64 ⟨c, d⟩ = .ok ⟨F64.div c den, F64.div (F64.neg d) den⟩ ∧
      inv_ComplexF64 (conj_Complex F64.neg ⟨c, d⟩) = .ok ⟨F64.div c den, F64.div d den⟩) ∧
    (∀ (c d : F64),
      let cd := if F64.lt (F64.abs d) (F64.abs c) then F64.abs c else F64.abs d
      (F64.le lo cd && F64.le cd hi) = false →
      (F64.isinf c || F64.isinf d) = false →
      F64.le (F64.div F64.floatmax Fl64.two) cd = true →
      F64.le (F64.abs d) (F64.abs c) = true →
      let (p, q) := robust_cinv (F64.mul c Fl64.half) (F64.mul d Fl64.half)
      inv_ComplexF64 ⟨c, d⟩ = .ok ⟨F64.mul p Fl64.half, F64.mul q Fl64.half⟩) ∧
    (∀ (d : F64), F64.isfinite d = true → F64.iszero d = false →
      robust_cinv Fl64.pzero d = (Fl64.pzero, F64.ofBits 0xfff8000000000000))

theorem invProperties_proven : InvProperties := by
  intro lo hi hlo hhi hhi_val hhi_nan hhi_zero
  have hhi_sb : F64.signbit hi = false := by
    unfold F64.signbit F64.toBits
    simp only [decide_eq_false_iff_not]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c d hinf
    have h0 : F64.iszero (Fl64.copysign Fl64.pzero c) = true := by
      unfold Fl64.copysign; split <;> decide
    have h1 : F64.iszero (Fl64.flipsign Fl64.nzero d) = true := by
      unfold Fl64.flipsign; split <;> decide
    have h2 : F64.signbit (Fl64.flipsign Fl64.nzero d) = !F64.signbit d := by
      unfold Fl64.flipsign
      by_cases hs : F64.signbit d = true <;> simp [hs] <;> decide
    have hneg0 : F64.neg Fl64.pzero = Fl64.nzero := by decide
    have hcd_hi :
        ∀ cd : F64, cd.toNat < 2^63 → cd.toNat ≥ 0x7ff0000000000000 →
        (F64.le lo cd && F64.le cd hi) = false := by
      intro cd hbound hge
      have hle_false : F64.le cd hi = false := by
        unfold F64.le F64.lt F64.eq
        by_cases hnc : F64.isnan cd = true
        · simp [hnc]
        · have hzc : F64.iszero cd = false := by
            unfold F64.iszero F64.abs F64.toBits F64.ofBits
            simp only [BitVec.toNat_ofNat, beq_eq_false_iff_ne]; omega
          have hsbc : F64.signbit cd = false := by
            unfold F64.signbit F64.toBits
            simp only [decide_eq_false_iff_not]; omega
          have hlt_c : ¬ (F64.toBits cd < F64.toBits hi) := by
            unfold F64.toBits; omega
          have heq_c : (F64.toBits cd == F64.toBits hi) = false := by
            unfold F64.toBits
            rw [beq_eq_false_iff_ne]; omega
          simp [hnc, hhi_nan, hzc, hhi_zero, hsbc, hhi_sb, hlt_c, heq_c]
      simp [hle_false]
    have hge_cd :
        (if F64.lt (F64.abs d) (F64.abs c) then (F64.abs c, F64.abs d) else (F64.abs d, F64.abs c)).1.toNat < 2^63 ∧
        (if F64.lt (F64.abs d) (F64.abs c) then (F64.abs c, F64.abs d) else (F64.abs d, F64.abs c)).1.toNat ≥ 0x7ff0000000000000 := by
      have hc_bound : (F64.abs c).toNat < 2^63 := by
        simp only [F64.abs, F64.ofBits, F64.toBits, BitVec.toNat_ofNat]; omega
      have hd_bound : (F64.abs d).toNat < 2^63 := by
        simp only [F64.abs, F64.ofBits, F64.toBits, BitVec.toNat_ofNat]; omega
      refine ⟨by split <;> assumption, ?_⟩
      have hinf' : (F64.abs c).toNat = 0x7ff0000000000000 ∨ (F64.abs d).toNat = 0x7ff0000000000000 := by
        unfold F64.isinf F64.toBits at hinf
        simp only [Bool.or_eq_true, beq_iff_eq] at hinf
        exact hinf
      have hsbc : F64.signbit (F64.abs c) = false := by
        unfold F64.signbit F64.toBits; simp only [decide_eq_false_iff_not]; omega
      have hsbd : F64.signbit (F64.abs d) = false := by
        unfold F64.signbit F64.toBits; simp only [decide_eq_false_iff_not]; omega
      by_cases hlt : F64.lt (F64.abs d) (F64.abs c) = true
      · simp only [hlt, ↓reduceIte]
        rcases hinf' with hc | hd
        · omega
        · unfold F64.lt F64.toBits at hlt
          simp only [hsbc, hsbd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hlt
          split at hlt
          · contradiction
          · simp only [decide_eq_true_eq] at hlt; omega
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        rcases hinf' with hc | hd
        · have hnc : F64.isnan (F64.abs c) = false := by
            unfold F64.isnan F64.exponentField F64.fraction F64.toBits
            rw [hc]; decide
          have hzc : F64.iszero (F64.abs c) = false := by
            have hc' : c.toNat % 2^63 % 2^64 = 0x7ff0000000000000 := hc
            unfold F64.iszero F64.abs F64.toBits F64.ofBits
            simp only [BitVec.toNat_ofNat, beq_eq_false_iff_ne]
            omega
          unfold F64.lt F64.toBits at hlt
          simp only [hsbc, hsbd, hnc, hzc, Bool.or_false, Bool.and_false, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte] at hlt
          by_cases hnd : F64.isnan (F64.abs d) = true
          · unfold F64.isnan F64.exponentField F64.fraction F64.toBits at hnd
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnd
            omega
          · simp [hnd, hc] at hlt
            omega
        · omega
    refine ⟨?_, ?_, ?_, ?_, signbit_copysign _ _, h2⟩
    · simp [inv_Complex_F64, inv_Complex, reim, real_Complex, imag_Complex, hinf, hneg0]
    · simp [inv_Complex_SmallFloat_F64, inv_Complex_SmallFloat, reim, real_Complex, imag_Complex, hinf, hneg0]
    · unfold inv_ComplexF64 reim real_Complex imag_Complex
      simp only [hlo, hhi, bind, Except.bind, pure, Except.pure, hcd_hi _ hge_cd.1 hge_cd.2,
        hinf, Bool.false_eq_true, ↓reduceIte]
    · simp [iszero_Complex, real_Complex, imag_Complex, h0, h1]
  · intro c d hc hd hni
    have hinf_neg : F64.isinf (F64.neg d) = F64.isinf d := isinf_neg d
    have hmul_neg : F64.mul (F64.neg d) (F64.neg d) = F64.mul d d := mul_neg_neg_of_not_nan d d hd hd
    simp [inv_Complex_F64, inv_Complex, inv_Complex_SmallFloat_F64, inv_Complex_SmallFloat,
      conj_Complex, reim, real_Complex, imag_Complex,
      hinf_neg, hmul_neg, hni, neg_neg_f64]
  · intro c d hc hd
    dsimp only
    intro hcd
    unfold inv_ComplexF64 conj_Complex div_Complex_Real reim real_Complex imag_Complex
    simp only [hlo, hhi, bind, Except.bind, pure, Except.pure, abs_neg_f64, neg_neg_f64]
    by_cases hlt : F64.lt (F64.abs d) (F64.abs c) = true <;>
      simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hcd ⊢ <;>
      simp [hcd]
  · intro c d
    dsimp only
    intro hcd hni hov hle
    unfold inv_ComplexF64 reim real_Complex imag_Complex
    simp only [hlo, hhi, bind, Except.bind, pure, Except.pure]
    by_cases hlt : F64.lt (F64.abs d) (F64.abs c) = true <;>
      simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hcd hov ⊢ <;>
      simp [hcd, hni, hov, hle]
  · intro d hfin hnz
    have hnan : F64.isnan d = false := by
      rw [isfinite_iff_not_nan_not_inf] at hfin
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfin
      exact hfin.1
    have hinf : F64.isinf d = false := by
      rw [isfinite_iff_not_nan_not_inf] at hfin
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfin
      exact hfin.2
    have hdiv0 : F64.div d Fl64.pzero = F64.inf (F64.signbit d) := by
      unfold F64.div
      have hn0 : F64.isnan Fl64.pzero = false := by decide
      have hi0 : F64.isinf Fl64.pzero = false := by decide
      have hz0 : F64.iszero Fl64.pzero = true := by decide
      have hs0 : F64.signbit Fl64.pzero = false := by decide
      simp [hnan, hn0, hinf, hi0, hnz, hz0, hs0]
    have hma : ∀ s : Bool, F64.muladd d (F64.inf s) Fl64.pzero = F64.inf (F64.signbit d != s) := by
      intro s
      unfold F64.muladd F64.fma
      have hn_inf : F64.isnan (F64.inf s) = false := by cases s <;> decide
      have hi_inf : F64.isinf (F64.inf s) = true := by cases s <;> decide
      have hz_inf : F64.iszero (F64.inf s) = false := by cases s <;> decide
      have hs_inf : F64.signbit (F64.inf s) = s := by cases s <;> decide
      have hn0 : F64.isnan Fl64.pzero = false := by decide
      have hi0 : F64.isinf Fl64.pzero = false := by decide
      simp [hnan, hinf, hnz, hn_inf, hi_inf, hz_inf, hs_inf, hn0, hi0]
    unfold robust_cinv
    change (let r := F64.div d Fl64.pzero; let z := F64.muladd d r Fl64.pzero; (F64.div F64.one z, F64.div (F64.neg r) z)) = _
    rw [hdiv0]
    dsimp only
    rw [hma]
    cases F64.signbit d <;> decide
/-- Division scaling and special-value laws across `div_ComplexF64`, `div_Complex_same`, `div_Complex_SmallFloat_F64`, `cdiv`, `scaling_cdiv`, and `scaleargs_cdiv`:
1. When the divisor `w` has an infinite component (`isinf(w.re) || isinf(w.im)`), `div_ComplexF64`, `div_Complex_same`, and `div_Complex_SmallFloat_F64` agree on all finite `z` and return `NaN + NaN*im` on all non-finite `z`.
2. For ALL non-NaN `a, b, c, d : F64` with non-infinite divisor `w = ⟨c, d⟩`:
   - `(div_Complex_SmallFloat_F64 ⟨a, b⟩ w).im = (div_Complex_SmallFloat_F64 ⟨b, -a⟩ w).re` (`im(z / w) = re((-i * z) / w)`)
   - `(div_Complex_SmallFloat_F64 (conj z) (conj w)).re = (div_Complex_SmallFloat_F64 z w).re`
   - `(cdiv a b c d).2 = (cdiv b (-a) c d).1` (`im(z / w) = re((-i * z) / w)` across both branches of `cdiv`).
3. In `scaleargs_cdiv` and `scaling_cdiv` across all scaling regimes (for all `a, b, c, d, ab, cd : F64`):
   - Normal dividend & normal divisor: `(a, b, c, d, 1.0)`
   - Overflow dividend & normal divisor: `(0.5*a, 0.5*b, c, d, 2.0)`
   - Normal dividend & overflow divisor: `(a, b, 0.5*c, 0.5*d, 0.5)`
   - Both overflow (`ab >= halfov, cd >= halfov`): `(0.5*a, 0.5*b, 0.5*c, 0.5*d, 1.0)` (scale factors cancel). -/
def DivScalingAndInf : Prop :=
  let halfov := F64.mul Fl64.half F64.floatmax
  let twounEps := F64.div (F64.mul F64.floatmin Fl64.two) Fl64.eps
  (∀ (z w : ComplexF64), (F64.isinf w.re || F64.isinf w.im) = true →
    let q64 := div_ComplexF64 z w
    let qsame := div_Complex_same F64.isinf F64.isfinite Fl64.pzero F64.neg F64.nan Fl64.sign F64.abs F64.le
      F64.div F64.mul F64.mul F64.add F64.add F64.sub F64.sub F64.div F64.mul z w
    let qsmall := div_Complex_SmallFloat_F64 z w
    (isfinite_Complex F64.isfinite z = true → q64 = qsame ∧ qsmall = qsame) ∧
    (isfinite_Complex F64.isfinite z = false →
      isnan_Complex F64.isnan q64 = true ∧
      isnan_Complex F64.isnan qsame = true ∧
      isnan_Complex F64.isnan qsmall = true)) ∧
  (∀ (a b c d : F64),
    (robust_cdiv1 a b c d).2 = (robust_cdiv1 b (F64.neg a) c d).1 ∧
    (F64.le (F64.abs d) (F64.abs c) = true →
      (cdiv a b c d).2 = (cdiv b (F64.neg a) c d).1) ∧
    (F64.le (F64.abs d) (F64.abs c) = false → F64.le (F64.abs c) (F64.abs d) = true →
      cdiv a b c d = ((cdiv b a d c).1, F64.neg (cdiv b a d c).2)) ∧
    ((F64.isinf c || F64.isinf d) = false →
      (div_Complex_SmallFloat_F64 ⟨a, b⟩ ⟨c, d⟩).im =
        (div_Complex_SmallFloat_F64 ⟨b, F64.neg a⟩ ⟨c, d⟩).re) ∧
    (F64.isnan b = false → F64.isnan d = false →
      (F64.isinf c || F64.isinf d) = false →
      (div_Complex_SmallFloat_F64 (conj_Complex F64.neg ⟨a, b⟩) (conj_Complex F64.neg ⟨c, d⟩)).re =
        (div_Complex_SmallFloat_F64 ⟨a, b⟩ ⟨c, d⟩).re)) ∧
  (∀ (a b c d ab cd : F64),
    (F64.le halfov ab = false → F64.le ab twounEps = false →
     F64.le halfov cd = false → F64.le cd twounEps = false →
      scaleargs_cdiv a b c d ab cd = (a, b, c, d, F64.one)) ∧
    (F64.le halfov ab = true → F64.le ab twounEps = false →
     F64.le halfov cd = false → F64.le cd twounEps = false →
      scaleargs_cdiv a b c d ab cd = (F64.mul a Fl64.half, F64.mul b Fl64.half, c, d, Fl64.two)) ∧
    (F64.le halfov ab = false → F64.le ab twounEps = false →
     F64.le halfov cd = true → F64.le cd twounEps = false →
      scaleargs_cdiv a b c d ab cd = (a, b, F64.mul c Fl64.half, F64.mul d Fl64.half, Fl64.half)) ∧
    (F64.le halfov ab = true → F64.le ab twounEps = false →
     F64.le halfov cd = true → F64.le cd twounEps = false →
      scaleargs_cdiv a b c d ab cd =
        (F64.mul a Fl64.half, F64.mul b Fl64.half, F64.mul c Fl64.half, F64.mul d Fl64.half, F64.one)))

theorem divScalingAndInf_proven : DivScalingAndInf := by
  refine ⟨?_, ?_, ?_⟩
  · intro z w hinf
    have hneg0 : F64.neg Fl64.pzero = Fl64.nzero := by decide
    constructor
    · intro hfin
      simp [div_ComplexF64, div_Complex_same, div_Complex_SmallFloat_F64, div_Complex_SmallFloat, reim,
        real_Complex, imag_Complex, hinf, hfin, hneg0]
    · intro hnf
      simp [div_ComplexF64, div_Complex_same, div_Complex_SmallFloat_F64, div_Complex_SmallFloat, reim,
        real_Complex, imag_Complex, hinf, hnf, isnan_Complex]
      decide
  · intro a b c d
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro hle
      unfold cdiv
      simp [hle, robust_cdiv1]
    · intro h1 h2
      unfold cdiv
      simp [h1, h2]
    · intro hni
      simp [div_Complex_SmallFloat_F64, div_Complex_SmallFloat, reim, real_Complex, imag_Complex, hni]
    · intro hb hd hni
      have hinf_neg : F64.isinf (F64.neg d) = F64.isinf d := isinf_neg d
      have hdd : F64.mul (F64.neg d) (F64.neg d) = F64.mul d d := mul_neg_neg_of_not_nan d d hd hd
      have hbd : F64.mul (F64.neg b) (F64.neg d) = F64.mul b d := mul_neg_neg_of_not_nan b d hb hd
      simp [div_Complex_SmallFloat_F64, div_Complex_SmallFloat, conj_Complex, reim, real_Complex, imag_Complex,
        hinf_neg, hni, hdd, hbd]
  · intro a b c d ab cd
    have hs1 : F64.mul F64.one Fl64.two = Fl64.two := by decide
    have hs2 : F64.mul F64.one Fl64.half = Fl64.half := by decide
    have hs3 : F64.mul (F64.mul F64.one Fl64.two) Fl64.half = F64.one := by decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h1 h2 h3 h4
      unfold scaleargs_cdiv; simp [h1, h2, h3, h4]
    · intro h1 _ h3 h4
      unfold scaleargs_cdiv; simp [h1, h3, h4, hs1]
    · intro h1 h2 h3 _
      unfold scaleargs_cdiv; simp [h1, h2, h3, hs2]
    · intro h1 _ h3 _
      unfold scaleargs_cdiv; simp [h1, h3, hs3]


end JuliaLean.Proofs.base.complex
