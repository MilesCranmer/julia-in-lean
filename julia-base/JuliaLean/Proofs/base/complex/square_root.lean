import JuliaLean.Proofs.base.complex.binary64

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

/-- Branch cut and conjugation/negation symmetry of `sqrt` and `ssqs`:
1. For `real(z) < 0` (including `-Inf`), `imag(sqrt(z))` has the signbit of `imag(z)` (`-0.0im` lies below the branch cut).
2. For all non-NaN `x, y : F64` and `tr : F64Transcendentals` with `ldexp(-y, k) = -ldexp(y, k)`:
   - `ssqs(x, -y) = ssqs(x, y)` and `ssqs(-x, -y) = ssqs(x, y)` across all three scaling branches of `ssqs`
   - For `x ≥ 0` (`!(x < 0)`), `real(sqrt(conj(z))) = real(sqrt(z))`
   - For `x < 0` (along the entire left half-plane and negative real branch cut), `imag(sqrt(conj(z))) = -imag(sqrt(z))` (exact 64-bit negation). -/
def SqrtBranchCut : Prop :=
  (∀ x y : F64,
    F64.lt x Fl64.pzero = true →
    F64.signbit (imag_Complex (sqrt_ComplexF64 ⟨x, y⟩)) = F64.signbit y) ∧
  (∀ (tr : F64Transcendentals),
    (∀ v k, F64.isnan v = false → tr.ldexp (F64.neg v) k = F64.neg (tr.ldexp v k) ∧ F64.isnan (tr.ldexp v k) = false) →
    ∀ x y : F64, F64.isnan x = false → F64.isnan y = false →
      ssqs_F64_tr tr x (F64.neg y) = ssqs_F64_tr tr x y ∧
      ssqs_F64_tr tr (F64.neg x) (F64.neg y) = ssqs_F64_tr tr x y ∧
      (F64.lt x Fl64.pzero = false →
        real_Complex (sqrt_ComplexF64_tr tr (conj_Complex F64.neg ⟨x, y⟩)) =
          real_Complex (sqrt_ComplexF64_tr tr ⟨x, y⟩)) ∧
      (F64.lt x Fl64.pzero = true →
        imag_Complex (sqrt_ComplexF64_tr tr (conj_Complex F64.neg ⟨x, y⟩)) =
          F64.neg (imag_Complex (sqrt_ComplexF64_tr tr ⟨x, y⟩))))

theorem toBits_zero_false_of_iszero_false (x : F64) (hx : F64.iszero x = false) :
    (F64.toBits x == F64.toBits Fl64.pzero) = false := by
  have h : x.toNat % 2^63 ≠ 0 := by
    unfold F64.iszero F64.abs F64.toBits F64.ofBits at hx
    simp only [BitVec.toNat_ofNat, beq_eq_false_iff_ne] at hx
    omega
  have hz0 : F64.toBits Fl64.pzero = 0 := by decide
  rw [hz0]
  unfold F64.toBits
  simp only [beq_eq_false_iff_ne]
  omega

theorem eq_zero_neg (x : F64) : F64.eq (F64.neg x) Fl64.pzero = F64.eq x Fl64.pzero := by
  unfold F64.eq
  rw [isnan_neg, iszero_neg]
  have hz : F64.iszero Fl64.pzero = true := by decide
  have hn : F64.isnan Fl64.pzero = false := by decide
  simp only [hz, hn, Bool.not_false, Bool.and_true]
  by_cases hx : F64.iszero x = true
  · simp [hx]
  · have hx' : F64.iszero x = false := Bool.eq_false_iff.mpr hx
    have hng : F64.iszero (F64.neg x) = false := by rw [iszero_neg, hx']
    rw [toBits_zero_false_of_iszero_false x hx', toBits_zero_false_of_iszero_false (F64.neg x) hng]

theorem ssqs_F64_tr_symm (tr : F64Transcendentals)
    (hld : ∀ v k, F64.isnan v = false → tr.ldexp (F64.neg v) k = F64.neg (tr.ldexp v k) ∧ F64.isnan (tr.ldexp v k) = false)
    (x y : F64) (hx : F64.isnan x = false) (hy : F64.isnan y = false) :
    ssqs_F64_tr tr x (F64.neg y) = ssqs_F64_tr tr x y ∧
    ssqs_F64_tr tr (F64.neg x) (F64.neg y) = ssqs_F64_tr tr x y := by
  have hxx : F64.mul (F64.neg x) (F64.neg x) = F64.mul x x := mul_neg_neg_of_not_nan x x hx hx
  have hyy : F64.mul (F64.neg y) (F64.neg y) = F64.mul y y := mul_neg_neg_of_not_nan y y hy hy
  have hldx : ∀ k, F64.mul (tr.ldexp (F64.neg x) k) (tr.ldexp (F64.neg x) k) =
      F64.mul (tr.ldexp x k) (tr.ldexp x k) := by
    intro k
    rw [(hld x k hx).1]
    exact mul_neg_neg_of_not_nan _ _ (hld x k hx).2 (hld x k hx).2
  have hldy : ∀ k, F64.mul (tr.ldexp (F64.neg y) k) (tr.ldexp (F64.neg y) k) =
      F64.mul (tr.ldexp y k) (tr.ldexp y k) := by
    intro k
    rw [(hld y k hy).1]
    exact mul_neg_neg_of_not_nan _ _ (hld y k hy).2 (hld y k hy).2
  unfold ssqs_F64_tr ssqs
  simp only [hxx, hyy, isinf_neg, eq_zero_neg, abs_neg_f64, hldx, hldy, and_self]


theorem ssqs_F64_tr_conj_right (tr : F64Transcendentals)
    (hld : ∀ v k, F64.isnan v = false → tr.ldexp (F64.neg v) k = F64.neg (tr.ldexp v k) ∧ F64.isnan (tr.ldexp v k) = false)
    (x y : F64) (hy : F64.isnan y = false) :
    ssqs_F64_tr tr x (F64.neg y) = ssqs_F64_tr tr x y := by
  have hyy : F64.mul (F64.neg y) (F64.neg y) = F64.mul y y := mul_neg_neg_of_not_nan y y hy hy
  have hldy : ∀ k, F64.mul (tr.ldexp (F64.neg y) k) (tr.ldexp (F64.neg y) k) =
      F64.mul (tr.ldexp y k) (tr.ldexp y k) := by
    intro k
    rw [(hld y k hy).1]
    exact mul_neg_neg_of_not_nan _ _ (hld y k hy).2 (hld y k hy).2
  unfold ssqs_F64_tr ssqs
  simp only [hyy, isinf_neg, eq_zero_neg, abs_neg_f64, hldy]
theorem iszero_of_eq_pzero (y : F64) (h : F64.eq y Fl64.pzero = true) : F64.iszero y = true := by
  by_cases hz : F64.iszero y = true
  · exact hz
  · have hz' : F64.iszero y = false := Bool.eq_false_iff.mpr hz
    unfold F64.eq at h
    rw [toBits_zero_false_of_iszero_false y hz'] at h
    simp [hz'] at h

theorem toBits_ne_of_iszero_false_iszero_true (x y : F64)
    (hx : F64.iszero x = false) (hy : F64.iszero y = true) :
    (F64.toBits x == F64.toBits y) = false := by
  unfold F64.iszero F64.abs F64.toBits F64.ofBits at hx hy
  unfold F64.toBits
  simp only [BitVec.toNat_ofNat, beq_eq_false_iff_ne, beq_iff_eq] at hx hy ⊢
  omega

theorem eq_of_iszero_right (x y : F64) (hy_nan : F64.isnan y = false) (hy_zero : F64.iszero y = true) :
    F64.eq x y = (!F64.isnan x && F64.iszero x) := by
  unfold F64.eq
  simp only [hy_nan, hy_zero, Bool.not_false, Bool.and_true]
  by_cases hx : F64.iszero x = true
  · simp [hx]
  · have hx' : F64.iszero x = false := Bool.eq_false_iff.mpr hx
    rw [toBits_ne_of_iszero_false_iszero_true x y hx' hy_zero]
    simp [hx']

theorem eq_conj_zero_iff (x y : F64) (hy : F64.isnan y = false) :
    (F64.eq x (F64.neg y) && F64.eq (F64.neg y) Fl64.pzero) =
    (F64.eq x y && F64.eq y Fl64.pzero) := by
  rw [eq_zero_neg]
  by_cases hy0 : F64.eq y Fl64.pzero = true
  · have hiz := iszero_of_eq_pzero y hy0
    have hiz_neg : F64.iszero (F64.neg y) = true := by rw [iszero_neg, hiz]
    have hnan_neg : F64.isnan (F64.neg y) = false := by rw [isnan_neg, hy]
    rw [eq_of_iszero_right x y hy hiz, eq_of_iszero_right x (F64.neg y) hnan_neg hiz_neg]
  · simp [hy0]

theorem sqrtBranchCut_proven : SqrtBranchCut := by
  have hbr : ∀ (c : Bool) (ξ ρ y : F64),
      F64.signbit (if c then ({ re := ξ, im := Fl64.copysign ρ y } : ComplexF64) else { re := ρ, im := y }).im =
      F64.signbit y := by
    intro c _ _ _; cases c <;> simp [signbit_copysign]
  have hbr_re : ∀ (c : Bool) (η1 η2 y1 y2 ρ : F64),
      (if c then ({ re := ρ, im := η1 } : ComplexF64) else { re := ρ, im := y1 }).re =
      (if c then ({ re := ρ, im := η2 } : ComplexF64) else { re := ρ, im := y2 }).re := by
    intro c _ _ _ _ _; cases c <;> rfl
  have hbr_im : ∀ (c : Bool) (ξ1 ξ2 ρ y : F64),
      (if c then ({ re := ξ1, im := Fl64.copysign ρ (F64.neg y) } : ComplexF64) else { re := ρ, im := F64.neg y }).im =
      F64.neg (if c then ({ re := ξ2, im := Fl64.copysign ρ y } : ComplexF64) else { re := ρ, im := y }).im := by
    intro c _ _ _ _; cases c
    · rfl
    · simp only [↓reduceIte]
      rw [← neg_copysign_neg, neg_neg_f64]
  constructor
  · intro x y hx
    unfold sqrt_ComplexF64 sqrt_Complex reim real_Complex imag_Complex
    by_cases h1 : (F64.eq x y && F64.eq y Fl64.pzero) = true
    · simp [h1]
    · simp only [id_eq, h1, hx, Bool.false_eq_true, ↓reduceIte]
      apply hbr
  · intro tr hld x y hx hy
    have hss := ssqs_F64_tr_symm tr hld x y hx hy
    have hss_raw :
        ssqs F64.isfinite F64.isinf F64.eq F64.lt Fl64.pzero Fl64.two Fl64.inf Fl64.eps F64.abs
          Fl64.max F64.add F64.mul F64.div F64.nextfloat tr.exponent tr.ldexp x (F64.neg y) =
        ssqs F64.isfinite F64.isinf F64.eq F64.lt Fl64.pzero Fl64.two Fl64.inf Fl64.eps F64.abs
          Fl64.max F64.add F64.mul F64.div F64.nextfloat tr.exponent tr.ldexp x y := hss.1
    have heq := eq_conj_zero_iff x y hy
    refine ⟨hss.1, hss.2, ?_, ?_⟩
    · intro hlt
      unfold sqrt_ComplexF64_tr sqrt_Complex conj_Complex reim real_Complex imag_Complex
      simp only [id_eq, heq, hss_raw, hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (F64.eq x y && F64.eq y Fl64.pzero) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        apply hbr_re
    · intro hlt
      unfold sqrt_ComplexF64_tr sqrt_Complex conj_Complex reim real_Complex imag_Complex
      simp only [id_eq, heq, hss_raw, hlt, ↓reduceIte]
      by_cases h1 : (F64.eq x y && F64.eq y Fl64.pzero) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        apply hbr_im

theorem sqrt_tail_conj (x y ρ : F64) (_hy : F64.isnan y = false) (hρ_nan : F64.isnan ρ = false) :
    (if !F64.eq ρ Fl64.pzero then
      let η := if F64.isfinite (F64.neg y) then F64.div (F64.div (F64.neg y) ρ) Fl64.two else F64.neg y
      if F64.lt x Fl64.pzero then (⟨F64.abs η, Fl64.copysign ρ (F64.neg y)⟩ : ComplexF64)
      else ⟨ρ, η⟩
    else ⟨ρ, F64.neg y⟩) =
    conj_Complex F64.neg
      (if !F64.eq ρ Fl64.pzero then
        let η := if F64.isfinite y then F64.div (F64.div y ρ) Fl64.two else y
        if F64.lt x Fl64.pzero then ⟨F64.abs η, Fl64.copysign ρ y⟩
        else ⟨ρ, η⟩
      else ⟨ρ, y⟩) := by
  by_cases hρ0 : F64.eq ρ Fl64.pzero = true
  · simp [hρ0, conj_Complex, real_Complex, imag_Complex]
  · have hρ_nz : F64.iszero ρ = false := by
      by_cases hz : F64.iszero ρ = true
      · have heq : F64.eq ρ Fl64.pzero = true := by
          unfold F64.eq
          simp [hρ_nan, hz, show F64.isnan Fl64.pzero = false by decide, show F64.iszero Fl64.pzero = true by decide]
        rw [heq] at hρ0; contradiction
      · exact Bool.eq_false_iff.mpr hz
    have hη : (if F64.isfinite (F64.neg y) then F64.div (F64.div (F64.neg y) ρ) Fl64.two else F64.neg y) =
        F64.neg (if F64.isfinite y then F64.div (F64.div y ρ) Fl64.two else y) := by
      rw [isfinite_neg]
      by_cases hfy : F64.isfinite y = true
      · have hiy : F64.isinf y = false := by
          rw [isfinite_iff_not_nan_not_inf] at hfy; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfy; exact hfy.2
        have h1 : F64.div (F64.neg y) ρ = F64.neg (F64.div y ρ) :=
          div_neg_left_of_not_inf_zero y ρ (by simp [hiy]) (by simp [hρ_nz]) hρ_nan
        simp [hfy, h1, div_two_neg]
      · simp [hfy]
    simp only [hρ0, Bool.not_false, ↓reduceIte, hη]
    by_cases hlt : F64.lt x Fl64.pzero = true
    · simp only [hlt, ↓reduceIte, conj_Complex, real_Complex, imag_Complex, abs_neg_f64]
      rw [← neg_copysign_neg, neg_neg_f64]
    · simp [hlt, conj_Complex, real_Complex, imag_Complex]
theorem sqrt_ComplexF64_tr_conj (tr : F64Transcendentals)
    (hld : ∀ v k, F64.isnan v = false → tr.ldexp (F64.neg v) k = F64.neg (tr.ldexp v k) ∧ F64.isnan (tr.ldexp v k) = false)
    (hsq : ∀ v, F64.isnan (tr.sqrt v) = false)
    (x y : F64) (hy : F64.isnan y = false) :
    sqrt_ComplexF64_tr tr (conj_Complex F64.neg ⟨x, y⟩) =
      conj_Complex F64.neg (sqrt_ComplexF64_tr tr ⟨x, y⟩) := by
  have hss :
      ssqs F64.isfinite F64.isinf F64.eq F64.lt Fl64.pzero Fl64.two Fl64.inf Fl64.eps F64.abs
        Fl64.max F64.add F64.mul F64.div F64.nextfloat tr.exponent tr.ldexp x (F64.neg y) =
      ssqs F64.isfinite F64.isinf F64.eq F64.lt Fl64.pzero Fl64.two Fl64.inf Fl64.eps F64.abs
        Fl64.max F64.add F64.mul F64.div F64.nextfloat tr.exponent tr.ldexp x y :=
    ssqs_F64_tr_conj_right tr hld x y hy
  have heq := eq_conj_zero_iff x y hy
  unfold sqrt_ComplexF64_tr sqrt_Complex conj_Complex reim real_Complex imag_Complex
  dsimp only [id_eq]
  rw [heq, hss]
  by_cases h1 : (F64.eq x y && F64.eq y Fl64.pzero) = true
  · simp [h1]
  · have h1f : (F64.eq x y && F64.eq y Fl64.pzero) = false := Bool.eq_false_iff.mpr h1
    rw [h1f]
    exact sqrt_tail_conj x y _ hy (hld _ _ (hsq _)).2

end JuliaLean.Proofs.base.complex
