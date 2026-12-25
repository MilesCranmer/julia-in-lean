import JuliaLean.Proofs.base.special.trig.PiReduce

/-!
Unit-range kernel bounds (`|sinpiKernel T r| ≤ 1`, `|cospiKernel T r| ≤ 1`, and
their `0 - _`) on reduced inputs `|r| ≤ 1/4` across `Float16`, `Float32`, and `Float64`.
-/

namespace JuliaLean.Proofs.base.special.trig.PiKernels

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.Proofs.RemainingGaps
open RationalError RationalFinite RationalRounding RationalScale RationalOrder
open DecodedPacking FloatOrdering RoundTrip FloatOperations
open JuliaLean.Proofs.base.special.exp.RoundBound
open JuliaLean.Proofs.base.special.trig.PiReduce

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 4096

/-! ## Shared helper lemmas for reduced-input squares and `BelowOne` conversions -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hsq := Int.mul_nonneg hneg hneg
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hsq
    exact hsq

private theorem prod_nonneg_signed (S a b dx dy X A B pLo pHi : Int)
    (hS : 0 < S) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (ha0 : 0 ≤ S * a) (haU : S * a ≤ X * dx)
    (hbL : A * dy ≤ S * b) (hbU : S * b ≤ B * dy)
    (hpL : pLo ≤ 0) (hpLA : pLo ≤ X * A)
    (hpH : 0 ≤ pHi) (hpHB : X * B ≤ pHi) :
    pLo * (dx * dy) ≤ (S * S) * (a * b) ∧ (S * S) * (a * b) ≤ pHi * (dx * dy) := by
  have h1 := Int.mul_le_mul_of_nonneg_left hbL ha0
  have h2 := Int.mul_le_mul_of_nonneg_left hbU ha0
  have hS_prod : (S * a) * (S * b) = (S * S) * (a * b) := by ac_rfl
  rw [hS_prod] at h1 h2
  have hlo : pLo * (dx * dy) ≤ (S * a) * (A * dy) := by
    by_cases hA : 0 ≤ A
    · have hnn : 0 ≤ (S * a) * (A * dy) := Int.mul_nonneg ha0 (Int.mul_nonneg hA hdy)
      have hnp : pLo * (dx * dy) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hpL (Int.mul_nonneg hdx hdy)
      omega
    · have hAneg : 0 ≤ -A := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right haU (Int.mul_nonneg hAneg hdy)
      have hneg := Int.neg_le_neg hmul
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg] at hneg
      have h3 := Int.mul_le_mul_of_nonneg_right hpLA (Int.mul_nonneg hdx hdy)
      have hr : (X * A) * (dx * dy) = X * dx * (A * dy) := by ac_rfl
      rw [hr] at h3
      exact Int.le_trans h3 hneg
  have hhi : (S * a) * (B * dy) ≤ pHi * (dx * dy) := by
    by_cases hB : 0 ≤ B
    · have hmul := Int.mul_le_mul_of_nonneg_right haU (Int.mul_nonneg hB hdy)
      have h3 := Int.mul_le_mul_of_nonneg_right hpHB (Int.mul_nonneg hdx hdy)
      have hr : (X * dx) * (B * dy) = (X * B) * (dx * dy) := by ac_rfl
      rw [hr] at hmul
      exact Int.le_trans hmul h3
    · have hnp : (S * a) * (B * dy) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos ha0 (Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hdy)
      have hnn : 0 ≤ pHi * (dx * dy) := Int.mul_nonneg hpH (Int.mul_nonneg hdx hdy)
      omega
  exact ⟨Int.le_trans hlo h1, Int.le_trans h2 hhi⟩

private theorem f64_eq_roundRat_signbit (r : FV .f64) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (heq : r = Fl.ofF64 (Float.F64.roundRat n d s)) :
    r.signbit = if n = 0 then s else decide (n < 0) := by
  have h1 : (Fl.ofF64 (Float.F64.roundRat n d s) : FV .f64).signbit =
      (Float.F64.roundRat n d s).signbit := Binary64Rounding.ofF64_signbit _
  have h2 : r.signbit = (Fl.ofF64 (Float.F64.roundRat n d s) : FV .f64).signbit :=
    congrArg Fl.signbit heq
  exact h2.trans (h1.trans (Binary64Rounding.roundRat_class n d s hd).2)

private theorem raw64_box3_between (n : Int) (d : Nat) (s : Bool) (lo hi : Int)
    (hd : 0 < d) (hlo : -18014398509481984 ≤ lo) (hhi : hi ≤ 18014398509481984)
    (hL : (lo + 1) * (d : Int) ≤ 2251799813685248 * n)
    (hU : 2251799813685248 * n ≤ (hi - 1) * (d : Int)) :
    Box64_3 lo hi (Fl.ofF64 (Float.F64.roundRat n d s)) := by
  have hD : (0 : Int) < d := Int.natCast_pos.mpr hd
  have hcap : n.natAbs < d * 2 ^ 3 := by
    have h1 := Int.mul_le_mul_of_nonneg_right (show -18014398509481983 ≤ lo + 1 by omega) (Int.le_of_lt hD)
    have h2 := Int.mul_le_mul_of_nonneg_right (show hi - 1 ≤ 18014398509481983 by omega) (Int.le_of_lt hD)
    omega
  let r : FV .f64 := Fl.ofF64 (Float.F64.roundRat n d s)
  change Box64_3 lo hi r
  by_cases hn : n = 0
  · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hr : r = Fl.zero s := by
      simp only [r, Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, ite_true,
        Binary64Rounding.ofF64_zero]
    have h1 : lo ≤ 0 := by
      by_cases h : lo ≤ 0
      · exact h
      · have := Int.mul_pos (show 0 < lo + 1 by omega) hD; omega
    have h2 : 0 ≤ hi := by
      by_cases h : 0 ≤ hi
      · exact h
      · have := Int.mul_neg_of_neg_of_pos (show hi - 1 < 0 by omega) hD; omega
    rw [hr]
    refine ⟨zero_finite .f64 s, ?_, ?_⟩
    · rw [zero_numerator, Int.mul_zero]
      exact Int.mul_nonpos_of_nonpos_of_nonneg h1 (Int.natCast_nonneg _)
    · rw [zero_numerator, Int.mul_zero]
      exact Int.mul_nonneg h2 (Int.natCast_nonneg _)
  by_cases he : -1075 ≤ Float.F64.floorLog2Rat n.natAbs d
  · have hr : r = Fl.roundRat n d s := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn he
    rw [hr]
    exact round_between .f64 n d s 3 lo hi hd (by decide) hcap hL hU
  · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hlt : Float.F64.floorLog2Rat n.natAbs d < -1075 := by omega
    have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
    have hr : r = Fl.zero (decide (n < 0)) := by
      simp only [r, Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, hover, hlt, ite_true,
        Binary64Rounding.ofF64_zero]
    have hs := scaled_numerator_lt n.natAbs d 0 (-52) hd (by
      change Fl.floorLog2Rat n.natAbs d < -1075 at hlt; omega)
    change n.natAbs * 4503599627370496 < d * 1 * 2 at hs
    have ha : ((n.natAbs : Nat) : Int) * 4503599627370496 < (d : Int) * 2 := by
      have h := Int.ofNat_lt.mpr hs
      simp only [Nat.mul_one, Int.natCast_mul] at h
      exact h
    have h1 : lo ≤ 0 := by
      by_cases h : lo ≤ 0
      · exact h
      · have hp := Int.mul_le_mul_of_nonneg_right (show 1 ≤ lo + 1 by omega) (Int.le_of_lt hD)
        rw [Int.one_mul] at hp; omega
    have h2 : 0 ≤ hi := by
      by_cases h : 0 ≤ hi
      · exact h
      · have hp := Int.mul_le_mul_of_nonneg_right (show hi - 1 ≤ -1 by omega) (Int.le_of_lt hD)
        rw [Int.neg_mul, Int.one_mul] at hp; omega
    rw [hr]
    refine ⟨zero_finite .f64 _, ?_, ?_⟩
    · rw [zero_numerator, Int.mul_zero]
      exact Int.mul_nonpos_of_nonpos_of_nonneg h1 (Int.natCast_nonneg _)
    · rw [zero_numerator, Int.mul_zero]
      exact Int.mul_nonneg h2 (Int.natCast_nonneg _)

private theorem sq_bound_f32 (x : FV .f32) (hx : x.isfinite = true)
    (hb : 4 * x.toRat.1.natAbs ≤ x.toRat.2) :
    (FP.mul x x).isfinite = true ∧ (FP.mul x x).signbit = false ∧ 0 ≤ (FP.mul x x).toRat.1 ∧
      16 * (FP.mul x x).toRat.1 ≤ ((FP.mul x x).toRat.2 : Int) ∧ Box32_3 0 262144 (FP.mul x x) := by
  have hd := finite_denominator_positive x hx
  have hmul := mul32_eq_roundRat x x hx hx
  rw [bne_self_eq_false] at hmul
  have hsq_nn : 0 ≤ x.toRat.1 * x.toRat.1 := int_sq_nonneg _
  have hsq_le : 16 * (x.toRat.1 * x.toRat.1).natAbs ≤ x.toRat.2 * x.toRat.2 := by
    rw [Int.natAbs_mul]
    have h1 := Nat.mul_le_mul hb hb
    calc
      16 * (x.toRat.1.natAbs * x.toRat.1.natAbs) =
          (4 * x.toRat.1.natAbs) * (4 * x.toRat.1.natAbs) := by ac_rfl
      _ ≤ x.toRat.2 * x.toRat.2 := h1
  have hr := roundRat_abs_le_pow_neg .f32 (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2)
    false 4 (Nat.mul_pos hd hd) (by decide) (by simpa using hsq_le)
  have hs : (FP.mul x x).signbit = false := by
    rw [hmul, roundRat_sign .f32 _ _ false (Nat.mul_pos hd hd)]
    split
    · rfl
    · exact decide_eq_false (by omega)
  have hfin : (FP.mul x x).isfinite = true := hmul ▸ hr.1
  have hnn : 0 ≤ (FP.mul x x).toRat.1 := (finite_numerator_sign _ hfin).1 hs
  have h16 : 16 * (FP.mul x x).toRat.1 ≤ ((FP.mul x x).toRat.2 : Int) := by
    have hnat : 16 * (FP.mul x x).toRat.1.natAbs ≤ (FP.mul x x).toRat.2 := by
      simpa only [hmul] using hr.2
    have hI := Int.ofNat_le.mpr hnat
    rw [Int.natCast_mul, Int.natAbs_of_nonneg hnn] at hI
    exact hI
  refine ⟨hfin, hs, hnn, h16, hfin, ?_, ?_⟩
  · rw [Int.zero_mul]; exact Int.mul_nonneg (by decide) hnn
  · have h := Int.mul_le_mul_of_nonneg_left h16 (by decide : (0 : Int) ≤ 262144)
    have h4 : (4194304 : Int) = 262144 * 16 := rfl
    rw [h4, Int.mul_assoc]
    exact h

private theorem sq_bound_f64 (x : FV .f64) (hx : x.isfinite = true)
    (hb : 4 * x.toRat.1.natAbs ≤ x.toRat.2) :
    (FP.mul x x).isfinite = true ∧ (FP.mul x x).signbit = false ∧ 0 ≤ (FP.mul x x).toRat.1 ∧
      16 * (FP.mul x x).toRat.1 ≤ ((FP.mul x x).toRat.2 : Int) ∧ Box64_3 0 140737488355328 (FP.mul x x) := by
  have hd := finite_denominator_positive x hx
  have hmul := f64_mul_raw x x hx hx
  rw [bne_self_eq_false] at hmul
  have hsq_nn : 0 ≤ x.toRat.1 * x.toRat.1 := int_sq_nonneg _
  have hsq_le : 16 * (x.toRat.1 * x.toRat.1).natAbs ≤ x.toRat.2 * x.toRat.2 := by
    rw [Int.natAbs_mul]
    have h1 := Nat.mul_le_mul hb hb
    calc
      16 * (x.toRat.1.natAbs * x.toRat.1.natAbs) =
          (4 * x.toRat.1.natAbs) * (4 * x.toRat.1.natAbs) := by ac_rfl
      _ ≤ x.toRat.2 * x.toRat.2 := h1
  have hr := raw64_roundRat_abs_le_pow_neg (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2)
    false 4 (Nat.mul_pos hd hd) (by decide) (by simpa using hsq_le)
  have hs : (FP.mul x x).signbit = false := by
    rw [f64_eq_roundRat_signbit (FP.mul x x) _ _ false (Nat.mul_pos hd hd) hmul]
    split
    · rfl
    · exact decide_eq_false (by omega)
  have hfin : (FP.mul x x).isfinite = true := hmul ▸ hr.1
  have hnn : 0 ≤ (FP.mul x x).toRat.1 := (finite_numerator_sign _ hfin).1 hs
  have h16 : 16 * (FP.mul x x).toRat.1 ≤ ((FP.mul x x).toRat.2 : Int) := by
    have hnat : 16 * (FP.mul x x).toRat.1.natAbs ≤ (FP.mul x x).toRat.2 := by
      simpa only [hmul] using hr.2
    have hI := Int.ofNat_le.mpr hnat
    rw [Int.natCast_mul, Int.natAbs_of_nonneg hnn] at hI
    exact hI
  refine ⟨hfin, hs, hnn, h16, hfin, ?_, ?_⟩
  · rw [Int.zero_mul]; exact Int.mul_nonneg (by decide) hnn
  · have h := Int.mul_le_mul_of_nonneg_left h16 (by decide : (0 : Int) ≤ 140737488355328)
    have h4 : (2251799813685248 : Int) = 140737488355328 * 16 := rfl
    rw [h4, Int.mul_assoc]
    exact h

/-! ## `Float16` kernels (`sinpiKernelWide .f16` and `cospiKernelWide .f16`) -/

private theorem widen16_to_f32_exact (x : FV .f16) (hf : x.isfinite = true) :
    let w : FV .f32 := FP.conv x
    w.isfinite = true ∧ w.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (w.toRat.2 : Int) := by
  have hn := UnitValue.finite_not_nan x hf
  have hne : x.expField ≠ FTy.f16.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hf
  have hi : x.isinf = false := by simp [Fl.isinf, hne]
  have hm := (decodedSignificand_bounds x).1
  have hk := decodedScale_bounds .f16 x hf
  change decodedSignificand x < 2 ^ 11 at hm
  change -24 ≤ decodedScale x ∧ decodedScale x + 15 + 10 < 31 at hk
  have h := round_dyadic_exact .f32 x.signbit (decodedSignificand x) (decodedScale x)
    (by change decodedSignificand x < 2 ^ 24; omega)
    (by change -149 ≤ decodedScale x; omega)
    (by change decodedScale x + 23 + 1 < 128; omega)
  simp only [← toRat_dyadic x hf] at h
  have hfmt : FTy.f32.fmt ≠ FTy.f16.fmt := by decide
  change (Fl.convert x : FV .f32).isfinite = true ∧
    (Fl.convert x : FV .f32).toRat.1 * (x.toRat.2 : Int) =
      x.toRat.1 * ((Fl.convert x : FV .f32).toRat.2 : Int)
  simp only [Fl.convert, beq_iff_eq, hfmt, hn, hi, Bool.false_eq_true, ite_false]
  exact h

private theorem sinpi16_unit (r : FV .f16) (hr : r.isfinite = true)
    (hb : 4 * r.toRat.1.natAbs ≤ r.toRat.2) :
    let s := JuliaLean.base.special.trig.sinpiKernel .f16 r
    s.isfinite = true ∧ s.toRat.1.natAbs ≤ s.toRat.2 := by
  let w : FV .f32 := FP.conv r
  have hw := widen16_to_f32_exact r hr
  have hwr_abs : 4 * w.toRat.1.natAbs ≤ w.toRat.2 := by
    have hprod := congrArg Int.natAbs hw.2
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hprod
    have hrd := finite_denominator_positive r hr
    apply Nat.le_of_mul_le_mul_right _ hrd
    calc
      4 * w.toRat.1.natAbs * r.toRat.2 = 4 * (w.toRat.1.natAbs * r.toRat.2) := by ac_rfl
      _ = 4 * (r.toRat.1.natAbs * w.toRat.2) := by rw [hprod]
      _ = (4 * r.toRat.1.natAbs) * w.toRat.2 := by ac_rfl
      _ ≤ r.toRat.2 * w.toRat.2 := Nat.mul_le_mul_right w.toRat.2 hb
      _ = w.toRat.2 * r.toRat.2 := Nat.mul_comm _ _
  let w2 := FP.mul w w
  have hw2 := (sq_bound_f32 w hw.1 hwr_abs).2.2.2.2
  have h0 : Box32_3 339746 339747 (FP.lit .f32 0x3da5e44d) := by decide
  have h1 := box32_3_fma 262144 339746 339747 (-2513236) (-2513235) 0 89062637568
    (-2513237) (-2491999) w2 _ (FP.lit .f32 0xbf19654f) hw2 h0 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := box32_3_fma 262144 (-2513237) (-2491999) 10696157 10696157 (-658830000128) 0
    10539078 10696158 w2 _ (FP.lit .f32 0x402335dd) hw2 h1 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := box32_3_fma 262144 10539078 10696158 (-21674958) (-21674958) 0 2803933642752
    (-21674959) (-21006447) w2 _ (FP.lit .f32 0xc0a55de7) hw2 h2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := box32_3_fma 262144 (-21674959) (-21006447) 13176795 13176795 (-5681960452096) 0
    11822109 13176796 w2 _ (FP.lit .f32 0x40490fdb) hw2 h3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let p : FV .f32 := JuliaLean.base.special.trig.horner w2 JuliaLean.MathCov.C.sinpiWide16
  have hp : Box32_3 11822109 13176796 p := h4
  have hp_le4 : p.toRat.1.natAbs ≤ 4 * p.toRat.2 := by
    have hL := hp.2.1; have hU := hp.2.2
    have hpd : (0 : Int) ≤ p.toRat.2 := Int.natCast_nonneg _
    have h1 : (0 : Int) ≤ 4194304 * p.toRat.1 := by
      have := Int.mul_nonneg (by decide : (0 : Int) ≤ 11822109) hpd; omega
    have h2 : 4194304 * p.toRat.1 ≤ (4 * 4194304) * (p.toRat.2 : Int) := by
      have := Int.mul_le_mul_of_nonneg_right (by decide : (13176796 : Int) ≤ 4 * 4194304) hpd
      omega
    omega
  let y : FV .f32 := FP.mul w p
  have hy_eq := mul32_eq_roundRat w p hw.1 hp.1
  have hy_abs : (w.toRat.1 * p.toRat.1).natAbs ≤ w.toRat.2 * p.toRat.2 := by
    rw [Int.natAbs_mul]
    have h1 := Nat.mul_le_mul hwr_abs hp_le4
    have h2 : 4 * (w.toRat.1.natAbs * p.toRat.1.natAbs) ≤ 4 * (w.toRat.2 * p.toRat.2) := by
      calc
        4 * (w.toRat.1.natAbs * p.toRat.1.natAbs) = (4 * w.toRat.1.natAbs) * p.toRat.1.natAbs := by ac_rfl
        _ ≤ w.toRat.2 * (4 * p.toRat.2) := h1
        _ = 4 * (w.toRat.2 * p.toRat.2) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h2 (by decide)
  have hy_d := Nat.mul_pos (finite_denominator_positive w hw.1) (finite_denominator_positive p hp.1)
  have hy_b := roundRat_abs_le_pow_neg .f32 (w.toRat.1 * p.toRat.1) (w.toRat.2 * p.toRat.2)
    (w.signbit != p.signbit) 0 hy_d (by decide) (by simpa using hy_abs)
  dsimp only at hy_b
  rw [← hy_eq, Nat.pow_zero, Nat.one_mul] at hy_b
  change (Fl.convert y : FV .f16).isfinite = true ∧
    (Fl.convert y : FV .f16).toRat.1.natAbs ≤ (Fl.convert y : FV .f16).toRat.2
  have hfmt : FTy.f16.fmt ≠ FTy.f32.fmt := by decide
  have hyn := UnitValue.finite_not_nan y hy_b.1
  have hyi : y.isinf = false := by
    have he : y.expField ≠ FTy.f32.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hy_b.1
    simp [Fl.isinf, he]
  simp only [Fl.convert, JuliaLean.base.special.trig.wideTy, beq_iff_eq, hfmt, hyn, hyi,
    Bool.false_eq_true, ite_false]
  have hfinal := roundRat_abs_le_pow_neg .f16 y.toRat.1 y.toRat.2 y.signbit 0
    (finite_denominator_positive y hy_b.1) (by decide) (by simpa using hy_b.2)
  simpa using hfinal

private theorem cospi16_unit (r : FV .f16) (hr : r.isfinite = true)
    (hb : 4 * r.toRat.1.natAbs ≤ r.toRat.2) :
    let c := JuliaLean.base.special.trig.cospiKernel .f16 r
    c.isfinite = true ∧ c.toRat.1.natAbs ≤ c.toRat.2 := by
  let w : FV .f32 := FP.conv r
  have hw := widen16_to_f32_exact r hr
  have hwr_abs : 4 * w.toRat.1.natAbs ≤ w.toRat.2 := by
    have hprod := congrArg Int.natAbs hw.2
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hprod
    have hrd := finite_denominator_positive r hr
    apply Nat.le_of_mul_le_mul_right _ hrd
    calc
      4 * w.toRat.1.natAbs * r.toRat.2 = 4 * (w.toRat.1.natAbs * r.toRat.2) := by ac_rfl
      _ = 4 * (r.toRat.1.natAbs * w.toRat.2) := by rw [hprod]
      _ = (4 * r.toRat.1.natAbs) * w.toRat.2 := by ac_rfl
      _ ≤ r.toRat.2 * w.toRat.2 := Nat.mul_le_mul_right w.toRat.2 hb
      _ = w.toRat.2 * r.toRat.2 := Nat.mul_comm _ _
  let w2 := FP.mul w w
  have hw2_all := sq_bound_f32 w hw.1 hwr_abs
  have hw2_fin : w2.isfinite = true := hw2_all.1
  have hw2_nn : 0 ≤ w2.toRat.1 := hw2_all.2.2.1
  have hw2_16 : 16 * w2.toRat.1 ≤ (w2.toRat.2 : Int) := hw2_all.2.2.2.1
  have hw2 : Box32_3 0 262144 w2 := hw2_all.2.2.2.2
  have h0 : Box32_3 (-106985) (-106984) (FP.lit .f32 0xbcd0f444) := by decide
  have h1 := box32_3_fma 262144 (-106985) (-106984) 986979 986980 (-28045475840) 0
    980291 986981 w2 _ (FP.lit .f32 0x3e70f639) hw2 h0 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := box32_3_fma 262144 980291 986981 (-5600497) (-5600496) 0 258731147264
    (-5600498) (-5538808) w2 _ (FP.lit .f32 0xbfaae9e1) hw2 h1 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := box32_3_fma 262144 (-5600498) (-5538808) 17023472 17023472 (-1468136947712) 0
    16673439 17023473 w2 _ (FP.lit .f32 0x4081e0f8) hw2 h2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := box32_3_fma 262144 16673439 17023473 (-20698060) (-20698060) 0 4462601306112
    (-20698061) (-19634091) w2 _ (FP.lit .f32 0xc09de9e6) hw2 h3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- `cospiWide16 = [1.0, c1, c2, c3, c4, c5]`, so `horner w2 cospiWide16 = FP.muladd w2 tail 1.0`.
  -- Since `w2 ∈ [0, 1/16]` and `tail ∈ [-5, -4]`, `1 + w2 * tail ∈ [11/16, 1]`!
  let tail : FV .f32 := JuliaLean.base.special.trig.horner w2 (JuliaLean.MathCov.C.cospiWide16.drop 1)
  have htail : Box32_3 (-20698061) (-19634091) tail := h4
  have htail_neg : tail.toRat.1 ≤ 0 := by
    have hU := htail.2.2
    have hd : (0 : Int) ≤ tail.toRat.2 := Int.natCast_nonneg _
    have hle := Int.mul_nonpos_of_nonpos_of_nonneg (by decide : (-19634091 : Int) ≤ 0) hd
    omega
  have htail_low : -5 * (tail.toRat.2 : Int) ≤ tail.toRat.1 := by
    have hL := htail.2.1
    have hd : (0 : Int) ≤ tail.toRat.2 := Int.natCast_nonneg _
    have hle := Int.mul_le_mul_of_nonneg_right (by decide : (-20971520 : Int) ≤ -20698061) hd
    omega
  let y : FV .f32 := FP.muladd w2 tail (FP.lit .f32 0x3f800000)
  have hone : (FP.lit .f32 0x3f800000).isfinite = true ∧
      (FP.lit .f32 0x3f800000).toRat.1 = ((FP.lit .f32 0x3f800000).toRat.2 : Int) ∧
      0 < (FP.lit .f32 0x3f800000).toRat.2 := by
    decide
  obtain ⟨s, hs⟩ := fma_eq_roundRat_narrow .f32 (by decide) w2 tail (FP.lit .f32 0x3f800000)
    hw2_fin htail.1 hone.1
  let d1 := (FP.lit .f32 0x3f800000).toRat.2
  have hhs : y = Fl.roundRat (w2.toRat.1 * tail.toRat.1 + ((w2.toRat.2 * tail.toRat.2 : Nat) : Int))
      (w2.toRat.2 * tail.toRat.2) s := by
    change FP.muladd w2 tail (FP.lit .f32 0x3f800000) = _
    rw [hs, hone.2.1]
    have hd1 : 0 < d1 := hone.2.2
    have hwd := Nat.mul_pos (finite_denominator_positive w2 hw2_fin) (finite_denominator_positive tail htail.1)
    apply ratios_round_equal s (Nat.mul_pos hwd hd1) hwd
    simp only [d1, Int.natCast_mul]
    grind
  let num := w2.toRat.1 * tail.toRat.1 + ((w2.toRat.2 * tail.toRat.2 : Nat) : Int)
  let den := w2.toRat.2 * tail.toRat.2
  have hden : 0 < den := Nat.mul_pos (finite_denominator_positive w2 hw2_fin)
    (finite_denominator_positive tail htail.1)
  have hprod_le0 : w2.toRat.1 * tail.toRat.1 ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos hw2_nn htail_neg
  have hprod_ge : -(5 * ((w2.toRat.2 * tail.toRat.2 : Nat) : Int)) ≤ 16 * (w2.toRat.1 * tail.toRat.1) := by
    have h1 := Int.mul_le_mul_of_nonneg_left htail_low hw2_nn
    have h2 := Int.mul_le_mul_of_nonneg_right hw2_16 (by decide : (0 : Int) ≤ 5)
    have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg tail.toRat.2)
    simp only [Int.natCast_mul]
    have h4 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 16)
    have hr1 : 16 * (w2.toRat.1 * (-5 * (tail.toRat.2 : Int))) =
        -((16 * w2.toRat.1) * 5 * (tail.toRat.2 : Int)) := by
      simp only [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    have hr2 : (w2.toRat.2 : Int) * 5 * (tail.toRat.2 : Int) =
        5 * ((w2.toRat.2 : Int) * (tail.toRat.2 : Int)) := by ac_rfl
    rw [hr1] at h4; rw [hr2] at h3
    omega
  have hnum_nn : 0 ≤ num := by dsimp only [num]; omega
  have hnum_le : num ≤ (den : Int) := by dsimp only [num, den]; omega
  have hy_abs : num.natAbs ≤ den := by omega
  have hy_b := roundRat_abs_le_pow_neg .f32 num den s 0 hden (by decide) (by simpa using hy_abs)
  have hy_eq : JuliaLean.base.special.trig.cospiKernelWide .f16 r = Fl.roundRat num den s := by
    change y = Fl.roundRat num den s
    exact hhs
  change (Fl.convert (JuliaLean.base.special.trig.cospiKernelWide .f16 r) : FV .f16).isfinite = true ∧
    (Fl.convert (JuliaLean.base.special.trig.cospiKernelWide .f16 r) : FV .f16).toRat.1.natAbs ≤
      (Fl.convert (JuliaLean.base.special.trig.cospiKernelWide .f16 r) : FV .f16).toRat.2
  rw [hy_eq]
  have hfmt : FTy.f16.fmt ≠ FTy.f32.fmt := by decide
  have hyf : (Fl.roundRat num den s : FV .f32).isfinite = true := hy_b.1
  have hyn := UnitValue.finite_not_nan (Fl.roundRat num den s : FV .f32) hyf
  have hyi : (Fl.roundRat num den s : FV .f32).isinf = false := by
    have he : (Fl.roundRat num den s : FV .f32).expField ≠ FTy.f32.fmt.emax := by
      simpa only [Fl.isfinite, bne_iff_ne] using hyf
    simp [Fl.isinf, he]
  simp only [Fl.convert, JuliaLean.base.special.trig.wideTy, beq_iff_eq, hfmt, hyn, hyi,
    Bool.false_eq_true, ite_false]
  have hfinal := roundRat_abs_le_pow_neg .f16
    (Fl.roundRat num den s : FV .f32).toRat.1 (Fl.roundRat num den s : FV .f32).toRat.2
    (Fl.roundRat num den s : FV .f32).signbit 0
    (finite_denominator_positive _ hyf) (by decide) (by simpa using hy_b.2)
  simpa using hfinal

/-! ## `Float32` and `Float64` `sinpiKernelSch` unit bounds -/

private theorem sinpi32_unit (r : FV .f32) (hr : r.isfinite = true)
    (hb : 4 * r.toRat.1.natAbs ≤ r.toRat.2) :
    let s := JuliaLean.base.special.trig.sinpiKernel .f32 r
    s.isfinite = true ∧ s.toRat.1.natAbs ≤ s.toRat.2 := by
  let x2 := FP.mul r r
  have hx2_all := sq_bound_f32 r hr hb
  have hx2_fin : x2.isfinite = true := hx2_all.1
  have hx2_nn : 0 ≤ x2.toRat.1 := hx2_all.2.2.1
  have hx2_16 : 16 * x2.toRat.1 ≤ (x2.toRat.2 : Int) := hx2_all.2.2.2.1
  have hx2 : Box32_3 0 262144 x2 := hx2_all.2.2.2.2
  -- `sinpiPoly32 = [c1, c1lo, c3, r0, r1, r2]`
  have h0 : Box32_3 335281 335282 (FP.lit .f32 0x3da3b622) := by decide
  have h1 := box32_3_fma 262144 335281 335282 (-2512651) (-2512651) 0 87892164608
    (-2512652) (-2491694) x2 _ (FP.lit .f32 0xbf195c2c) hx2 h0 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := box32_3_fma 262144 (-2512652) (-2491694) 10696133 10696133 (-658676645888) 0
    10539091 10696134 x2 _ (FP.lit .f32 0x402335c5) hx2 h1 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let restPoly : FV .f32 := JuliaLean.base.special.trig.horner x2 (JuliaLean.MathCov.C.sinpiPoly32.drop 3)
  have hrest : Box32_3 10539091 10696134 restPoly := h2
  have hx4_16 : Box32_3 0 262144 (FP.mul x2 x2) :=
    (sq_bound_f32 x2 hx2_fin (by omega)).2.2.2.2
  have hc1lo : Box32_3 (-1) 0 (FP.lit .f32 0xb3bc367f) := by decide
  have ht1 := box32_3_fma 262144 10539091 10696134 (-1) 0 0 2803927351296
    (-2) 668510 (FP.mul x2 x2) restPoly (FP.lit .f32 0xb3bc367f) hx4_16 hrest hc1lo
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let t1 := FP.muladd (FP.mul x2 x2) restPoly (FP.lit .f32 0xb3bc367f)
  let c3 := FP.lit .f32 0xc0a55de7
  have hc3 : Box32_3 (-21674959) (-21674957) c3 := by decide
  let t2 := FP.muladd c3 x2 t1
  have ht2 : Box32_3 (-1400000) 700000 t2 := by
    dsimp only [t2]
    obtain ⟨s, hs⟩ := fma_eq_roundRat_narrow .f32 (by decide) c3 x2 t1 hc3.1 hx2_fin ht1.1
    rw [hs]
    let S : Int := 4194304
    let dc : Int := c3.toRat.2; let dx : Int := x2.toRat.2; let dt : Int := t1.toRat.2
    let d := c3.toRat.2 * x2.toRat.2 * t1.toRat.2
    let n := c3.toRat.1 * x2.toRat.1 * dt + t1.toRat.1 * ((c3.toRat.2 * x2.toRat.2 : Nat) : Int)
    have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive c3 hc3.1)
      (finite_denominator_positive x2 hx2_fin)) (finite_denominator_positive t1 ht1.1)
    have hprod := prod_nonneg_signed S x2.toRat.1 c3.toRat.1 dx dc 262144 (-21674959) (-21674957)
      (-5681961172992) 0 (by decide) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by simpa only [Int.zero_mul] using hx2.2.1) hx2.2.2 hc3.2.1 hc3.2.2
      (by decide) (by decide) (by decide) (by decide)
    rw [Int.mul_comm x2.toRat.1 c3.toRat.1, Int.mul_comm dx dc] at hprod
    have hdI : (d : Int) = dc * dx * dt := by simp only [d, dc, dx, dt, Int.natCast_mul]
    have hD : (0 : Int) < d := Int.natCast_pos.mpr hd
    have hpl := Int.mul_le_mul_of_nonneg_right hprod.1 (Int.natCast_nonneg t1.toRat.2)
    have hpu := Int.mul_le_mul_of_nonneg_right hprod.2 (Int.natCast_nonneg t1.toRat.2)
    rw [Int.mul_assoc (-5681961172992), Int.mul_assoc (S * S), ← hdI] at hpl
    rw [Int.mul_assoc 0, Int.mul_assoc (S * S), ← hdI] at hpu
    have hzt_pos : 0 ≤ S * (dc * dx) := Int.mul_nonneg (by decide)
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    have hzl : (-2 * S) * (d : Int) ≤ (S * S) * (t1.toRat.1 * (dc * dx)) := by
      have h := Int.mul_le_mul_of_nonneg_right ht1.2.1 hzt_pos
      change (-2 * dt) * (S * (dc * dx)) ≤ (S * t1.toRat.1) * (S * (dc * dx)) at h
      rw [hdI]; simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
    have hzu : (S * S) * (t1.toRat.1 * (dc * dx)) ≤ (668510 * S) * (d : Int) := by
      have h := Int.mul_le_mul_of_nonneg_right ht1.2.2 hzt_pos
      change (S * t1.toRat.1) * (S * (dc * dx)) ≤ (668510 * dt) * (S * (dc * dx)) at h
      rw [hdI]; simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
    have hL : ((-1400000 + 1) * S) * (d : Int) ≤ ((-2) * S + (-5681961172992)) * (d : Int) :=
      Int.mul_le_mul_of_nonneg_right (by decide) (Int.le_of_lt hD)
    have hU : (668510 * S + 0) * (d : Int) ≤ ((700000 - 1) * S) * (d : Int) :=
      Int.mul_le_mul_of_nonneg_right (by decide) (Int.le_of_lt hD)
    rw [Int.add_mul ((-2) * S) (-5681961172992)] at hL
    rw [Int.add_mul (668510 * S) 0] at hU
    have hlow : (-1400000 + 1) * (d : Int) ≤ S * n := by
      have h : ((-1400000 + 1) * (d : Int)) * S ≤ (S * n) * S := by
        rw [Int.mul_right_comm (-1400000 + 1), Int.mul_right_comm S n S]
        have hn' : n = c3.toRat.1 * x2.toRat.1 * dt + t1.toRat.1 * (dc * dx) := by
          simp only [n, dc, dx, dt, Int.natCast_mul]
        rw [hn', Int.mul_add]
        dsimp only [dt] at *
        omega
      exact Int.le_of_mul_le_mul_right h (by decide : 0 < S)
    have hhigh : S * n ≤ (700000 - 1) * (d : Int) := by
      have h : (S * n) * S ≤ ((700000 - 1) * (d : Int)) * S := by
        rw [Int.mul_right_comm (700000 - 1), Int.mul_right_comm S n S]
        have hn' : n = c3.toRat.1 * x2.toRat.1 * dt + t1.toRat.1 * (dc * dx) := by
          simp only [n, dc, dx, dt, Int.natCast_mul]
        rw [hn', Int.mul_add]
        dsimp only [dt] at *
        omega
      exact Int.le_of_mul_le_mul_right h (by decide : 0 < S)
    have hcap : n.natAbs < d * 2 ^ 3 := by
      change (-1400000 + 1) * (d : Int) ≤ 4194304 * n at hlow
      change 4194304 * n ≤ (700000 - 1) * (d : Int) at hhigh
      omega
    exact round_between .f32 n d s 3 (-1400000) 700000 hd (by decide) hcap hlow hhigh
  -- Now `t3 = mul r t2`: `|r| ≤ 1/4`, `|t2| ≤ 1/2` (since `1400000 < 2097152 = S/2`), so `|t3| ≤ 1/8`!
  let t3 := FP.mul r t2
  have ht2_half : 2 * t2.toRat.1.natAbs ≤ t2.toRat.2 := by
    have hL := ht2.2.1; have hU := ht2.2.2
    have htd : (0 : Int) ≤ t2.toRat.2 := Int.natCast_nonneg _
    have h1 := Int.mul_le_mul_of_nonneg_right (by decide : (-2097152 : Int) ≤ -1400000) htd
    have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (700000 : Int) ≤ 2097152) htd
    omega
  have ht3_8 : t3.isfinite = true ∧ 8 * t3.toRat.1.natAbs ≤ t3.toRat.2 := by
    have hmul := mul32_eq_roundRat r t2 hr ht2.1
    dsimp only [t3]
    rw [hmul]
    have h8 : 8 * (r.toRat.1 * t2.toRat.1).natAbs ≤ r.toRat.2 * t2.toRat.2 := by
      rw [Int.natAbs_mul]
      calc
        8 * (r.toRat.1.natAbs * t2.toRat.1.natAbs) =
            (4 * r.toRat.1.natAbs) * (2 * t2.toRat.1.natAbs) := by grind
        _ ≤ r.toRat.2 * t2.toRat.2 := Nat.mul_le_mul hb ht2_half
    exact roundRat_abs_le_pow_neg .f32 _ _ _ 3
      (Nat.mul_pos (finite_denominator_positive r hr) (finite_denominator_positive t2 ht2.1))
      (by decide) (by simpa using h8)
  -- Finally `res = muladd c1 r t3`: `c1 < 7/2`, `|r| ≤ 1/4`, `|t3| ≤ 1/8`, so `|c1*r + t3| ≤ 7/8 + 1/8 = 1`!
  let c1 := FP.lit .f32 0x40490fdb
  have hc1 : c1.isfinite = true ∧ 2 * c1.toRat.1.natAbs ≤ 7 * c1.toRat.2 := by decide
  obtain ⟨s, hs⟩ := fma_eq_roundRat_narrow .f32 (by decide) c1 r t3 hc1.1 hr ht3_8.1
  change (FP.muladd c1 r t3).isfinite = true ∧
    (FP.muladd c1 r t3).toRat.1.natAbs ≤ (FP.muladd c1 r t3).toRat.2
  rw [hs]
  have hd_pos := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive c1 hc1.1)
    (finite_denominator_positive r hr)) (finite_denominator_positive t3 ht3_8.1)
  have hbound : (c1.toRat.1 * r.toRat.1 * (t3.toRat.2 : Int) +
      t3.toRat.1 * ((c1.toRat.2 * r.toRat.2 : Nat) : Int)).natAbs ≤
      c1.toRat.2 * r.toRat.2 * t3.toRat.2 := by
    have htri := Int.natAbs_add_le (c1.toRat.1 * r.toRat.1 * (t3.toRat.2 : Int))
      (t3.toRat.1 * ((c1.toRat.2 * r.toRat.2 : Nat) : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have hterm1 : 8 * (c1.toRat.1.natAbs * r.toRat.1.natAbs * t3.toRat.2) ≤
        7 * (c1.toRat.2 * r.toRat.2 * t3.toRat.2) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul hc1.2 hb) (Nat.le_refl t3.toRat.2)
      calc
        8 * (c1.toRat.1.natAbs * r.toRat.1.natAbs * t3.toRat.2) =
            (2 * c1.toRat.1.natAbs) * (4 * r.toRat.1.natAbs) * t3.toRat.2 := by grind
        _ ≤ (7 * c1.toRat.2) * r.toRat.2 * t3.toRat.2 := h
        _ = 7 * (c1.toRat.2 * r.toRat.2 * t3.toRat.2) := by ac_rfl
    have hterm2 : 8 * (t3.toRat.1.natAbs * (c1.toRat.2 * r.toRat.2)) ≤
        1 * (c1.toRat.2 * r.toRat.2 * t3.toRat.2) := by
      have h := Nat.mul_le_mul_left (c1.toRat.2 * r.toRat.2) ht3_8.2
      calc
        8 * (t3.toRat.1.natAbs * (c1.toRat.2 * r.toRat.2)) =
            (c1.toRat.2 * r.toRat.2) * (8 * t3.toRat.1.natAbs) := by ac_rfl
        _ ≤ (c1.toRat.2 * r.toRat.2) * t3.toRat.2 := h
        _ = 1 * (c1.toRat.2 * r.toRat.2 * t3.toRat.2) := by simp
    omega
  have hres := roundRat_abs_le_pow_neg .f32 _ _ s 0 hd_pos (by decide) (by simpa using hbound)
  simpa using hres

private theorem sinpi64_unit (r : FV .f64) (hr : r.isfinite = true)
    (hb : 4 * r.toRat.1.natAbs ≤ r.toRat.2) :
    let s := JuliaLean.base.special.trig.sinpiKernel .f64 r
    s.isfinite = true ∧ s.toRat.1.natAbs ≤ s.toRat.2 := by
  let x2 := FP.mul r r
  have hx2_all := sq_bound_f64 r hr hb
  have hx2_fin : x2.isfinite = true := hx2_all.1
  have hx2_nn : 0 ≤ x2.toRat.1 := hx2_all.2.2.1
  have hx2_16 : 16 * x2.toRat.1 ≤ (x2.toRat.2 : Int) := hx2_all.2.2.2.1
  have hx2 : Box64_3 0 140737488355328 x2 := hx2_all.2.2.2.2
  have h0 : Box64_3 (-49372940436) (-49372940435) (FP.lit .f64 0xbef6fdb69126ffe7) := by decide
  have h1 := box64_3_fma 140737488355328 (-49372940436) (-49372940435)
    1050081693992 1050081693993 (-6948623629679852947243008) 0
    1046995885213 1050081693994 x2 _ (FP.lit .f64 0x3f3e8fb7e22504ca) hx2 h0 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := box64_3_fma 140737488355328 1046995885213 1050081693994
    (-16596742170041) (-16596742170040) 0 147785860180623675235500032
    (-16596742170042) (-16531112064164) x2 _ (FP.lit .f64 0xbf7e3075d7cb71a7) hx2 h1 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := box64_3_fma 140737488355328 (-16596742170042) (-16531112064164)
    184976092524121 184976092524122 (-2335783807892667136292683776) 0
    183938796138492 184976092524123 x2 _ (FP.lit .f64 0x3fb50783492dcb22) hx2 h2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := box64_3_fma 140737488355328 183938796138492 184976092524123
    (-1349423755481673) (-1349423755481673) 0 26033070667627835427435577344
    (-1349423755481674) (-1337862749698914) x2 _ (FP.lit .f64 0xbfe32d2cce634924) hx2 h3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 := box64_3_fma 140737488355328 (-1349423755481674) (-1337862749698914)
    5742458909862733 5742458909862733 (-189914510073505072982704259072) 0
    5658119925145127 5742458909862734 x2 _ (FP.lit .f64 0x400466bc6775ab4d) hx2 h4 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let restPoly : FV .f64 := JuliaLean.base.special.trig.horner x2 (JuliaLean.MathCov.C.sinpiPoly64.drop 3)
  have hrest : Box64_3 5658119925145127 5742458909862734 restPoly := h5
  have hx4_16 : Box64_3 0 140737488355328 (FP.mul x2 x2) :=
    (sq_bound_f64 x2 hx2_fin (by omega)).2.2.2.2
  have hc1lo : Box64_3 0 1 (FP.lit .f64 0x3ca1adc7bbf1b141) := by decide
  have ht1 := box64_3_fma 140737488355328 5658119925145127 5742458909862734 0 1
    0 808179243957756047495897546752 (-1) 358903681866424 (FP.mul x2 x2) restPoly
    (FP.lit .f64 0x3ca1adc7bbf1b141) hx4_16 hrest hc1lo
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let t1 := FP.muladd (FP.mul x2 x2) restPoly (FP.lit .f64 0x3ca1adc7bbf1b141)
  let c3 := FP.lit .f64 0xc014abbce625be53
  have hc3 : Box64_3 (-11636654675295398) (-11636654675295398) c3 := by decide
  let t2 := FP.muladd c3 x2 t1
  have ht2 : Box64_3 (-750000000000000) 400000000000000 t2 := by
    dsimp only [t2]
    rw [f64_fma_raw c3 x2 t1 hc3.1 hx2_fin ht1.1]
    let S : Int := 2251799813685248
    let dc : Int := c3.toRat.2; let dx : Int := x2.toRat.2; let dt : Int := t1.toRat.2
    let d := c3.toRat.2 * x2.toRat.2 * t1.toRat.2
    let n := c3.toRat.1 * x2.toRat.1 * dt + t1.toRat.1 * ((c3.toRat.2 * x2.toRat.2 : Nat) : Int)
    have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive c3 hc3.1)
      (finite_denominator_positive x2 hx2_fin)) (finite_denominator_positive t1 ht1.1)
    have hprod := prod_nonneg_signed S x2.toRat.1 c3.toRat.1 dx dc 140737488355328
      (-11636654675295398) (-11636654675295398) (-1637713566574520105513209757696) 0
      (by decide) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by simpa only [Int.zero_mul] using hx2.2.1) hx2.2.2 hc3.2.1 hc3.2.2
      (by decide) (by decide) (by decide) (by decide)
    rw [Int.mul_comm x2.toRat.1 c3.toRat.1, Int.mul_comm dx dc] at hprod
    have hdI : (d : Int) = dc * dx * dt := by simp only [d, dc, dx, dt, Int.natCast_mul]
    have hD : (0 : Int) < d := Int.natCast_pos.mpr hd
    have hpl := Int.mul_le_mul_of_nonneg_right hprod.1 (Int.natCast_nonneg t1.toRat.2)
    have hpu := Int.mul_le_mul_of_nonneg_right hprod.2 (Int.natCast_nonneg t1.toRat.2)
    rw [Int.mul_assoc (-1637713566574520105513209757696), Int.mul_assoc (S * S), ← hdI] at hpl
    rw [Int.mul_assoc 0, Int.mul_assoc (S * S), ← hdI] at hpu
    have hzt_pos : 0 ≤ S * (dc * dx) := Int.mul_nonneg (by decide)
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    have hzl : (-1 * S) * (d : Int) ≤ (S * S) * (t1.toRat.1 * (dc * dx)) := by
      have h := Int.mul_le_mul_of_nonneg_right ht1.2.1 hzt_pos
      change (-1 * dt) * (S * (dc * dx)) ≤ (S * t1.toRat.1) * (S * (dc * dx)) at h
      rw [hdI]; simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
    have hzu : (S * S) * (t1.toRat.1 * (dc * dx)) ≤ (358903681866424 * S) * (d : Int) := by
      have h := Int.mul_le_mul_of_nonneg_right ht1.2.2 hzt_pos
      change (S * t1.toRat.1) * (S * (dc * dx)) ≤ (358903681866424 * dt) * (S * (dc * dx)) at h
      rw [hdI]; simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
    have hL : ((-750000000000000 + 1) * S) * (d : Int) ≤
        ((-1) * S + (-1637713566574520105513209757696)) * (d : Int) :=
      Int.mul_le_mul_of_nonneg_right (by decide) (Int.le_of_lt hD)
    have hU : (358903681866424 * S + 0) * (d : Int) ≤ ((400000000000000 - 1) * S) * (d : Int) :=
      Int.mul_le_mul_of_nonneg_right (by decide) (Int.le_of_lt hD)
    rw [Int.add_mul ((-1) * S) (-1637713566574520105513209757696)] at hL
    rw [Int.add_mul (358903681866424 * S) 0] at hU
    have hlow : (-750000000000000 + 1) * (d : Int) ≤ S * n := by
      have h : ((-750000000000000 + 1) * (d : Int)) * S ≤ (S * n) * S := by
        rw [Int.mul_right_comm (-750000000000000 + 1), Int.mul_right_comm S n S]
        have hn' : n = c3.toRat.1 * x2.toRat.1 * dt + t1.toRat.1 * (dc * dx) := by
          simp only [n, dc, dx, dt, Int.natCast_mul]
        rw [hn', Int.mul_add]
        dsimp only [dt] at *
        omega
      exact Int.le_of_mul_le_mul_right h (by decide : 0 < S)
    have hhigh : S * n ≤ (400000000000000 - 1) * (d : Int) := by
      have h : (S * n) * S ≤ ((400000000000000 - 1) * (d : Int)) * S := by
        rw [Int.mul_right_comm (400000000000000 - 1), Int.mul_right_comm S n S]
        have hn' : n = c3.toRat.1 * x2.toRat.1 * dt + t1.toRat.1 * (dc * dx) := by
          simp only [n, dc, dx, dt, Int.natCast_mul]
        rw [hn', Int.mul_add]
        dsimp only [dt] at *
        omega
      exact Int.le_of_mul_le_mul_right h (by decide : 0 < S)
    exact raw64_box3_between n d _ (-750000000000000) 400000000000000 hd (by decide) (by decide) hlow hhigh
  let t3 := FP.mul r t2
  have ht2_half : 2 * t2.toRat.1.natAbs ≤ t2.toRat.2 := by
    have hL := ht2.2.1; have hU := ht2.2.2
    have htd : (0 : Int) ≤ t2.toRat.2 := Int.natCast_nonneg _
    have h1 := Int.mul_le_mul_of_nonneg_right (by decide : (-1125899906842624 : Int) ≤ -750000000000000) htd
    have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (400000000000000 : Int) ≤ 1125899906842624) htd
    omega
  have ht3_8 : t3.isfinite = true ∧ 8 * t3.toRat.1.natAbs ≤ t3.toRat.2 := by
    dsimp only [t3]
    rw [f64_mul_raw r t2 hr ht2.1]
    have h8 : 8 * (r.toRat.1 * t2.toRat.1).natAbs ≤ r.toRat.2 * t2.toRat.2 := by
      rw [Int.natAbs_mul]
      calc
        8 * (r.toRat.1.natAbs * t2.toRat.1.natAbs) =
            (4 * r.toRat.1.natAbs) * (2 * t2.toRat.1.natAbs) := by grind
        _ ≤ r.toRat.2 * t2.toRat.2 := Nat.mul_le_mul hb ht2_half
    exact raw64_roundRat_abs_le_pow_neg _ _ _ 3
      (Nat.mul_pos (finite_denominator_positive r hr) (finite_denominator_positive t2 ht2.1))
      (by decide) (by simpa using h8)
  let c1 := FP.lit .f64 0x400921fb54442d18
  have hc1 : c1.isfinite = true ∧ 2 * c1.toRat.1.natAbs ≤ 7 * c1.toRat.2 := by decide
  change (FP.muladd c1 r t3).isfinite = true ∧
    (FP.muladd c1 r t3).toRat.1.natAbs ≤ (FP.muladd c1 r t3).toRat.2
  rw [f64_fma_raw c1 r t3 hc1.1 hr ht3_8.1]
  have hd_pos := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive c1 hc1.1)
    (finite_denominator_positive r hr)) (finite_denominator_positive t3 ht3_8.1)
  have hbound : (c1.toRat.1 * r.toRat.1 * (t3.toRat.2 : Int) +
      t3.toRat.1 * ((c1.toRat.2 * r.toRat.2 : Nat) : Int)).natAbs ≤
      c1.toRat.2 * r.toRat.2 * t3.toRat.2 := by
    have htri := Int.natAbs_add_le (c1.toRat.1 * r.toRat.1 * (t3.toRat.2 : Int))
      (t3.toRat.1 * ((c1.toRat.2 * r.toRat.2 : Nat) : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have hterm1 : 8 * (c1.toRat.1.natAbs * r.toRat.1.natAbs * t3.toRat.2) ≤
        7 * (c1.toRat.2 * r.toRat.2 * t3.toRat.2) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul hc1.2 hb) (Nat.le_refl t3.toRat.2)
      calc
        8 * (c1.toRat.1.natAbs * r.toRat.1.natAbs * t3.toRat.2) =
            (2 * c1.toRat.1.natAbs) * (4 * r.toRat.1.natAbs) * t3.toRat.2 := by grind
        _ ≤ (7 * c1.toRat.2) * r.toRat.2 * t3.toRat.2 := h
        _ = 7 * (c1.toRat.2 * r.toRat.2 * t3.toRat.2) := by ac_rfl
    have hterm2 : 8 * (t3.toRat.1.natAbs * (c1.toRat.2 * r.toRat.2)) ≤
        1 * (c1.toRat.2 * r.toRat.2 * t3.toRat.2) := by
      have h := Nat.mul_le_mul_left (c1.toRat.2 * r.toRat.2) ht3_8.2
      calc
        8 * (t3.toRat.1.natAbs * (c1.toRat.2 * r.toRat.2)) =
            (c1.toRat.2 * r.toRat.2) * (8 * t3.toRat.1.natAbs) := by ac_rfl
        _ ≤ (c1.toRat.2 * r.toRat.2) * t3.toRat.2 := h
        _ = 1 * (c1.toRat.2 * r.toRat.2 * t3.toRat.2) := by simp
    omega
  have hres := raw64_roundRat_abs_le_pow_neg _ _ (c1.signbit != r.signbit && t3.signbit)
    0 hd_pos (by decide) (by simpa using hbound)
  simpa using hres

/-! ## Universal `cospiKernelSch` unit proof for `.f32` and `.f64` -/

/-- Exact representation of `1 - w` when `w : FV T` is finite and `1/2 ≤ w ≤ 1`:
`w = (2^(sb+1) - K) / 2^(sb+1)` with `0 ≤ K ≤ 2^sb`, and `FP.sub (one T) w` is exact. -/
private theorem sub_one_in_half_one (T : FTy) (w : FV T) (hwf : w.isfinite = true)
    (hlo : (w.toRat.2 : Int) ≤ 2 * w.toRat.1) (hhi : w.toRat.1 ≤ (w.toRat.2 : Int)) :
    ∃ K : Nat, K ≤ 2 ^ T.fmt.sb ∧
      (2 ^ (T.fmt.sb + 1) : Nat) * ((w.toRat.2 : Int) - w.toRat.1) = (K : Int) * (w.toRat.2 : Int) ∧
      (FP.sub (Promotion.one T) w).isfinite = true ∧
      (2 ^ (T.fmt.sb + 1) : Nat) * (FP.sub (Promotion.one T) w).toRat.1 =
        (K : Int) * ((FP.sub (Promotion.one T) w).toRat.2 : Int) := by
  have hwd := finite_denominator_positive w hwf
  have hpos : 0 < w.toRat.1 := by omega
  have hws : w.signbit = false := by
    cases hs : w.signbit
    · rfl
    · have := (finite_numerator_sign w hwf).2 hs; omega
  have hle1 := (UnitValue.le_one_iff T w hwf hws).mpr hhi
  have hbits := (UnitValue.bits_le_one_iff T w hws).mp
    ((nonnegative_le_iff w (Promotion.one T) (UnitValue.finite_not_nan w hwf)
      (UnitValue.one_class T).1 hws (UnitValue.one_class T).2).mp hle1
      |> fun h => by rwa [UnitValue.one_bits] at h)
  -- Determine `K : Nat` with `K ≤ 2^sb` and `2^(sb+1) * (1 - w) = K`.
  have hK_exists : ∃ K : Nat, K ≤ 2 ^ T.fmt.sb ∧
      (2 ^ (T.fmt.sb + 1) : Nat) * ((w.toRat.2 : Int) - w.toRat.1) = (K : Int) * (w.toRat.2 : Int) := by
    rcases hbits with hlt | ⟨heq, hfr⟩
    · -- `w.expField < bias`; since `w ≥ 1/2`, we MUST have `w.expField = bias - 1`!
      have hbias : 2 ≤ T.fmt.bias := by cases T <;> decide
      have heq_m1 : w.expField = T.fmt.bias - 1 := by
        by_cases hne : w.expField = T.fmt.bias - 1
        · exact hne
        · have hlt2 : w.expField + 1 < T.fmt.bias := by omega
          by_cases hz : w.expField = 0
          · rw [UnitValue.subnormal_toRat T w hwf hws hz] at hlo
            have hfr : w.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
            have hp : T.fmt.sb + 1 ≤ (-(1 - (T.fmt.bias : Int) - T.fmt.sb)).toNat := by
              have : (15 : Int) ≤ T.fmt.bias := by cases T <;> decide
              omega
            have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hp
            dsimp only at hlo
            rw [Nat.pow_succ] at hpow
            omega
          · have hneg : ¬ (w.expField : Int) - T.fmt.bias - T.fmt.sb ≥ 0 := by omega
            rw [UnitValue.normal_toRat T w hwf hws hz, ite_eq_right hneg] at hlo
            have hfr : w.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
            have hden : T.fmt.sb + 2 ≤ (-((w.expField : Int) - T.fmt.bias - T.fmt.sb)).toNat := by omega
            have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hden
            dsimp only at hlo
            rw [Nat.pow_succ, Nat.pow_succ] at hpow
            omega
      have hnz : w.expField ≠ 0 := by omega
      have hneg : ¬ (w.expField : Int) - T.fmt.bias - T.fmt.sb ≥ 0 := by omega
      have hrat := UnitValue.normal_toRat T w hwf hws hnz
      rw [ite_eq_right hneg, heq_m1] at hrat
      have hexp_eq : (-(((T.fmt.bias - 1 : Nat) : Int) - T.fmt.bias - T.fmt.sb)).toNat =
          T.fmt.sb + 1 := by omega
      rw [hexp_eq] at hrat
      have hfr : w.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
      refine ⟨2 ^ T.fmt.sb - w.frac, Nat.sub_le _ _, ?_⟩
      rw [hrat]
      dsimp only
      rw [Nat.pow_succ, Int.ofNat_sub (Nat.le_of_lt hfr)]
      grind
    · -- `w = 1`, so `K = 0`!
      have hrat := UnitValue.toRat_at_bias T w hwf hws heq
      rw [hfr, Nat.zero_add] at hrat
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [hrat]
      simp
  obtain ⟨K, hKle, hKeq⟩ := hK_exists
  refine ⟨K, hKle, hKeq, ?_⟩
  -- Now prove `FP.sub (one T) w` equals `K / 2^(sb+1)` exactly!
  have honef : (Promotion.one T).isfinite = true := by cases T <;> decide
  have hone_d : (FP.toD (Promotion.one T)).toRat.1 = ((FP.toD (Promotion.one T)).toRat.2 : Int) ∧
      0 < (FP.toD (Promotion.one T)).toRat.2 ∧
      (FP.toD (Promotion.one T)).signbit = false := by cases T <;> decide
  have hww := widen_exact T w hwf
  have hsub := fp_sub_via_toD T (Promotion.one T) w honef hwf
  dsimp only at hsub
  rw [hone_d.1, hone_d.2.2] at hsub
  simp only [Bool.false_and] at hsub
  let d1 := (FP.toD (Promotion.one T)).toRat.2
  let dw := FP.toD w
  have hdw_d := Binary64Zeros.finite_denominator dw hww.1
  -- Exact rational equality `(dw.den - dw.num) / dw.den = K / 2^(sb+1)`
  let dyad := dyadicPair false K (-((T.fmt.sb + 1 : Nat) : Int))
  have hdyad_eq : dyad = ((K : Int), 2 ^ (T.fmt.sb + 1)) := by
    unfold dyad dyadicPair signedMantissa
    have hneg : ¬ -((T.fmt.sb + 1 : Nat) : Int) ≥ 0 := by omega
    simp only [hneg, ite_false, Bool.false_eq_true, Int.neg_neg, Int.toNat_natCast]
  have hrat_eq : ((dw.toRat.2 : Int) - dw.toRat.1) * (dyad.2 : Int) = dyad.1 * (dw.toRat.2 : Int) := by
    rw [hdyad_eq]
    dsimp only
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hwd))
    calc
      ((dw.toRat.2 : Int) - dw.toRat.1) * (2 ^ (T.fmt.sb + 1) : Nat) * (w.toRat.2 : Int) =
          (2 ^ (T.fmt.sb + 1) : Nat) * ((w.toRat.2 : Int) * (dw.toRat.2 : Int) -
            (dw.toRat.1 * (w.toRat.2 : Int))) := by grind
      _ = (2 ^ (T.fmt.sb + 1) : Nat) * ((w.toRat.2 : Int) * (dw.toRat.2 : Int) -
            (w.toRat.1 * (dw.toRat.2 : Int))) := by rw [hww.2.1]
      _ = ((2 ^ (T.fmt.sb + 1) : Nat) * ((w.toRat.2 : Int) - w.toRat.1)) * (dw.toRat.2 : Int) := by grind
      _ = ((K : Int) * (w.toRat.2 : Int)) * (dw.toRat.2 : Int) := by rw [hKeq]
      _ = (K : Int) * (dw.toRat.2 : Int) * (w.toRat.2 : Int) := by ac_rfl
  have hdyad_d : 0 < dyad.2 := by rw [hdyad_eq]; exact Nat.pow_pos (by decide)
  have hrat_eq1 : ((d1 : Int) * (dw.toRat.2 : Int) - dw.toRat.1 * (d1 : Int)) * (dyad.2 : Int) =
      dyad.1 * ((d1 * dw.toRat.2 : Nat) : Int) := by
    simp only [Int.natCast_mul]
    calc
      ((d1 : Int) * (dw.toRat.2 : Int) - dw.toRat.1 * (d1 : Int)) * (dyad.2 : Int) =
          (d1 : Int) * (((dw.toRat.2 : Int) - dw.toRat.1) * (dyad.2 : Int)) := by grind
      _ = (d1 : Int) * (dyad.1 * (dw.toRat.2 : Int)) := by rw [hrat_eq]
      _ = dyad.1 * ((d1 : Int) * (dw.toRat.2 : Int)) := by ac_rfl
  have hd1dw_d : 0 < d1 * dw.toRat.2 := Nat.mul_pos hone_d.2.1 hdw_d
  have hraw_eq : Fl.ofF64 (Float.F64.roundRat
      ((d1 : Int) * (dw.toRat.2 : Int) - dw.toRat.1 * (d1 : Int)) (d1 * dw.toRat.2) false) =
      (Fl.roundRat dyad.1 dyad.2 false : FV .f64) := by
    by_cases hK0 : K = 0
    · have hnum0 : (d1 : Int) * (dw.toRat.2 : Int) - dw.toRat.1 * (d1 : Int) = 0 := by
        rw [hdyad_eq, hK0, Int.natCast_zero, Int.zero_mul] at hrat_eq1
        exact (Int.mul_eq_zero.mp hrat_eq1).resolve_right (Int.ne_of_gt (Int.natCast_pos.mpr hdyad_d))
      have hd1 : d1 * dw.toRat.2 ≠ 0 := Nat.ne_of_gt hd1dw_d
      rw [hnum0, hdyad_eq, hK0]
      simp only [Int.natCast_zero, Float.F64.roundRat, Fl.roundRat, beq_iff_eq, hd1,
        show (2 ^ (T.fmt.sb + 1) : Nat) ≠ 0 from Nat.ne_of_gt (Nat.pow_pos (by decide)),
        ite_false, ite_true, Binary64Rounding.ofF64_zero]
      rfl
    · have hKpos : 0 < K := by omega
      have hnum_ne : (d1 : Int) * (dw.toRat.2 : Int) - dw.toRat.1 * (d1 : Int) ≠ 0 := by
        intro hz
        rw [hz, Int.zero_mul, hdyad_eq] at hrat_eq1
        have := (Int.mul_eq_zero.mp hrat_eq1.symm).resolve_right
          (Int.ne_of_gt (Int.natCast_pos.mpr hd1dw_d))
        omega
      have heq_abs : ((d1 : Int) * (dw.toRat.2 : Int) - dw.toRat.1 * (d1 : Int)).natAbs * dyad.2 =
          dyad.1.natAbs * (d1 * dw.toRat.2) := by
        have h := congrArg Int.natAbs hrat_eq1
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
      have he_eq : Fl.floorLog2Rat ((d1 : Int) * (dw.toRat.2 : Int) - dw.toRat.1 * (d1 : Int)).natAbs (d1 * dw.toRat.2) =
          Fl.floorLog2Rat dyad.1.natAbs dyad.2 := by
        rw [← floorLog2Rat_common_factor _ _ dyad.2 (Int.natAbs_pos.mpr hnum_ne) hd1dw_d hdyad_d,
          heq_abs, Nat.mul_comm (d1 * dw.toRat.2) dyad.2,
          floorLog2Rat_common_factor _ _ (d1 * dw.toRat.2) (by rw [hdyad_eq]; simp; omega) hdyad_d hd1dw_d]
      have hge := dyadic_exponent_ge K 0 (-((T.fmt.sb + 1 : Nat) : Int)) (by simp; omega)
      have hparts := dyadicPair_parts false K (-((T.fmt.sb + 1 : Nat) : Int))
      rw [← hparts.1, ← hparts.2] at hge
      have hge' : -((T.fmt.sb + 1 : Nat) : Int) ≤ Fl.floorLog2Rat dyad.1.natAbs dyad.2 := by
        simpa only [Int.natCast_zero, Int.add_zero] using hge
      have hmin64 : (-1075 : Int) ≤ -((T.fmt.sb + 1 : Nat) : Int) := by cases T <;> decide
      rw [FloatOperations.ofF64_roundRat_above_underflow _ _ false hd1dw_d hnum_ne
        (by change -1075 ≤ Fl.floorLog2Rat _ _; rw [he_eq]; omega)]
      exact ratios_round_equal false hd1dw_d hdyad_d hrat_eq1
  have hK_ltT : K < 2 ^ (T.fmt.sb + 1) := by
    have hp : 0 < 2 ^ T.fmt.sb := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega
  have hK_lt64 : K < 2 ^ 53 :=
    Nat.lt_of_lt_of_le hK_ltT (Nat.pow_le_pow_right (by decide) (by cases T <;> decide))
  have hex64 := round_dyadic_exact .f64 false K (-((T.fmt.sb + 1 : Nat) : Int))
    hK_lt64 (by cases T <;> decide) (by cases T <;> decide)
  have hexT := round_dyadic_exact T false K (-((T.fmt.sb + 1 : Nat) : Int))
    hK_ltT (by cases T <;> decide) (by cases T <;> decide)
  let u64 : FV .f64 := Fl.roundRat dyad.1 dyad.2 false
  have hu64_s : u64.signbit = false := by
    change (Fl.roundRat dyad.1 dyad.2 false : FV .f64).signbit = false
    rw [roundRat_sign .f64 dyad.1 dyad.2 false hdyad_d]
    split
    · rfl
    · rw [hdyad_eq]; exact decide_eq_false (by omega)
  have hsub_eq : FP.sub (Promotion.one T) w = (Fl.roundRat dyad.1 dyad.2 false : FV T) := by
    rw [hsub, hraw_eq]
    change (Fl.convert u64 : FV T) = _
    cases T with
    | f64 =>
      simp only [Fl.convert, show (FTy.f64.fmt == FTy.f64.fmt) = true from rfl,
        ite_true, NaNEncoding.ofBits_toBits]
      rfl
    | f32 =>
      have hfmt : FTy.f32.fmt ≠ FTy.f64.fmt := by decide
      have hun := UnitValue.finite_not_nan u64 hex64.1
      have hui : u64.isinf = false := by
        have he : u64.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hex64.1
        simp [Fl.isinf, he]
      simp only [Fl.convert, beq_iff_eq, hfmt, hun, hui, Bool.false_eq_true, ite_false, hu64_s]
      exact ratios_round_equal false (finite_denominator_positive u64 hex64.1) hdyad_d hex64.2
    | f16 =>
      have hfmt : FTy.f16.fmt ≠ FTy.f64.fmt := by decide
      have hun := UnitValue.finite_not_nan u64 hex64.1
      have hui : u64.isinf = false := by
        have he : u64.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hex64.1
        simp [Fl.isinf, he]
      simp only [Fl.convert, beq_iff_eq, hfmt, hun, hui, Bool.false_eq_true, ite_false, hu64_s]
      exact ratios_round_equal false (finite_denominator_positive u64 hex64.1) hdyad_d hex64.2
  rw [hsub_eq]
  refine ⟨hexT.1, ?_⟩
  have h2 := hexT.2
  dsimp only [dyad] at hdyad_eq
  rw [hdyad_eq] at h2
  dsimp only at h2
  rw [Int.mul_comm] at h2
  exact h2

/-- Helper: `FP.add x (FP.neg x) = Fl.zero false` for any finite `x : FV .f32` or `FV .f64`. -/
private theorem add_self_neg_eq_zero (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    FP.add x (FP.neg x) = (Fl.zero false : FV T) := by
  change FP.add x (Fl.neg x) = (Fl.zero false : FV T)
  obtain ⟨he, hfr, hfin, hns⟩ := neg_fields_poly x
  have hnx : (Fl.neg x).isfinite = true := hfin.trans hx
  have hnr : (Fl.neg x).toRat = (-x.toRat.1, x.toRat.2) := by
    have hd1 : decodedSignificand (Fl.neg x) = decodedSignificand x := by simp [decodedSignificand, hfr, he]
    have hd2 : decodedScale (Fl.neg x) = decodedScale x := by simp [decodedScale, he]
    rw [toRat_dyadic (Fl.neg x) hnx, toRat_dyadic x hx, hns, hd1, hd2]
    unfold dyadicPair signedMantissa
    cases x.signbit <;> split <;> simp [Int.neg_mul]
  have hadd := fp_add_via_toD T x (Fl.neg x) hx hnx
  dsimp only at hadd
  have hw1 := widen_exact T x hx
  have hw2 := widen_exact T (Fl.neg x) hnx
  have hxd := finite_denominator_positive x hx
  have hnum0 : (FP.toD x).toRat.1 * ((FP.toD (Fl.neg x)).toRat.2 : Int) +
      (FP.toD (Fl.neg x)).toRat.1 * ((FP.toD x).toRat.2 : Int) = 0 := by
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hxd))
    rw [Int.zero_mul, Int.add_mul]
    have h1 : (FP.toD x).toRat.1 * ((FP.toD (Fl.neg x)).toRat.2 : Int) * (x.toRat.2 : Int) =
        ((FP.toD x).toRat.1 * (x.toRat.2 : Int)) * ((FP.toD (Fl.neg x)).toRat.2 : Int) := by ac_rfl
    have h2 : (FP.toD (Fl.neg x)).toRat.1 * ((FP.toD x).toRat.2 : Int) * (x.toRat.2 : Int) =
        ((FP.toD (Fl.neg x)).toRat.1 * ((Fl.neg x).toRat.2 : Int)) * ((FP.toD x).toRat.2 : Int) := by
      rw [hnr]; ac_rfl
    rw [h1, h2, hw1.2.1, hw2.2.1, hnr]
    dsimp only
    grind
  have hsign0 : ((FP.toD x).signbit && (FP.toD (Fl.neg x)).signbit) = false := by
    rw [hw1.2.2, hw2.2.2, hns]; cases x.signbit <;> rfl
  have hd_ne : (FP.toD x).toRat.2 * (FP.toD (Fl.neg x)).toRat.2 ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (Binary64Zeros.finite_denominator _ hw1.1)
      (Binary64Zeros.finite_denominator _ hw2.1))
  rw [hadd, hnum0, hsign0]
  simp only [Float.F64.roundRat, beq_iff_eq, hd_ne, ite_false, ite_true, Binary64Rounding.ofF64_zero]
  cases T <;> decide

/-- Helper: `FP.add y (Fl.zero false)` is finite and preserves `y.toRat` (when `y.signbit = false`). -/
private theorem add_zero_pos (T : FTy) (y : FV T) (hy : y.isfinite = true) (hs : y.signbit = false)
    (hsmall : y.toRat.1.natAbs ≤ y.toRat.2) :
    (FP.add y (Fl.zero false)).isfinite = true ∧
      (FP.add y (Fl.zero false)).toRat = y.toRat := by
  have hz : (Fl.zero false : FV T).isfinite = true := zero_finite T false
  have hadd := fp_add_via_toD T y (Fl.zero false) hy hz
  dsimp only at hadd
  have hzr : (FP.toD (Fl.zero false : FV T)).toRat.1 = 0 ∧
      0 < (FP.toD (Fl.zero false : FV T)).toRat.2 ∧
      (FP.toD (Fl.zero false : FV T)).signbit = false := by cases T <;> decide
  rw [hzr.1, hzr.2.2] at hadd
  simp only [Int.zero_mul, Int.add_zero, Bool.and_false] at hadd
  let dz := (FP.toD (Fl.zero false : FV T)).toRat.2
  have hwy := widen_exact T y hy
  have hyd := finite_denominator_positive y hy
  have hdw_d := Binary64Zeros.finite_denominator (FP.toD y) hwy.1
  have hdwz_d : 0 < (FP.toD y).toRat.2 * dz := Nat.mul_pos hdw_d hzr.2.1
  -- `Float.F64.roundRat ((toD y).num * dz) ((toD y).den * dz) false` equals `toD y` (exact dyadic)!
  let m := decodedSignificand y
  let k := decodedScale y
  have hm := (decodedSignificand_bounds y).1
  have hk := decodedScale_bounds T y hy
  have hy_dyad : y.toRat = dyadicPair false m k := by simpa only [hs] using toRat_dyadic y hy
  have hk_neg : k < 0 := by
    by_cases hkn : 0 ≤ k
    · exfalso
      have hparts := dyadicPair_parts false m k
      rw [← hy_dyad] at hparts
      have hne : y.expField ≠ 0 := by
        intro h0
        have hk0 : k = 1 - (T.fmt.bias : Int) - T.fmt.sb := by
          dsimp only [k]; unfold decodedScale; simp [h0]
        cases T <;> simp [FTy.fmt, half, single, double, Fmt.bias, Fmt.sb] at hk0 <;> omega
      have hm_ge : 2 ^ T.fmt.sb ≤ m := by
        dsimp only [m]; unfold decodedSignificand; simp [hne]
      have hsb_ge : 2 ≤ 2 ^ T.fmt.sb := by cases T <;> decide
      have hpow_ge : 1 ≤ 2 ^ k.toNat := Nat.one_le_two_pow
      have hneg0 : (-k).toNat = 0 := by omega
      have hden1 : y.toRat.2 = 1 := by simpa [hneg0] using hparts.2
      have hnum_ge : 2 ≤ y.toRat.1.natAbs := by
        rw [hparts.1]
        exact Nat.le_trans hsb_ge (Nat.le_trans hm_ge (Nat.le_mul_of_pos_right m hpow_ge))
      omega
    · omega
  have hm64 : m < 2 ^ 53 :=
    Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by cases T <;> decide))
  have hk64_lo : -1074 ≤ k := by
    have hminT : (-1074 : Int) ≤ 1 - (T.fmt.bias : Int) - T.fmt.sb := by cases T <;> decide
    dsimp only [k]; omega
  have hk64_hi : k + 52 + 1 < 1024 := by omega
  have hex64 := round_dyadic_exact .f64 false m k hm64 hk64_lo hk64_hi
  have hexT := round_dyadic_exact T false m k hm hk.1 (by
    have hsb_lt : (T.fmt.sb : Int) < (T.fmt.emax : Int) - T.fmt.bias := by cases T <;> decide
    omega)
  rw [← hy_dyad] at hex64 hexT
  have hwyz : ((FP.toD y).toRat.1 * (dz : Int)) * (y.toRat.2 : Int) =
      y.toRat.1 * (((FP.toD y).toRat.2 * dz : Nat) : Int) := by
    simp only [Int.natCast_mul]
    calc
      (FP.toD y).toRat.1 * (dz : Int) * (y.toRat.2 : Int) =
          ((FP.toD y).toRat.1 * (y.toRat.2 : Int)) * (dz : Int) := by ac_rfl
      _ = (y.toRat.1 * ((FP.toD y).toRat.2 : Int)) * (dz : Int) := by rw [hwy.2.1]
      _ = y.toRat.1 * (((FP.toD y).toRat.2 : Int) * (dz : Int)) := by ac_rfl
  have hraw : Fl.ofF64 (Float.F64.roundRat ((FP.toD y).toRat.1 * (dz : Int)) ((FP.toD y).toRat.2 * dz) false) =
      (Fl.roundRat y.toRat.1 y.toRat.2 false : FV .f64) := by
    by_cases hy0 : y.toRat.1 = 0
    · have hd0 : (FP.toD y).toRat.1 * (dz : Int) = 0 := by
        rw [hy0, Int.zero_mul] at hwyz
        exact (Int.mul_eq_zero.mp hwyz).resolve_right (Int.ne_of_gt (Int.natCast_pos.mpr hyd))
      have hd1 : (FP.toD y).toRat.2 * dz ≠ 0 := Nat.ne_of_gt hdwz_d
      have hd2 : y.toRat.2 ≠ 0 := Nat.ne_of_gt hyd
      rw [hd0, hy0]
      simp only [Float.F64.roundRat, Fl.roundRat, beq_iff_eq, hd1, hd2, ite_false, ite_true,
        Binary64Rounding.ofF64_zero]
      rfl
    · have hdnz : (FP.toD y).toRat.1 * (dz : Int) ≠ 0 := by
        intro hz
        rw [hz, Int.zero_mul] at hwyz
        exact hy0 ((Int.mul_eq_zero.mp hwyz.symm).resolve_right (Int.ne_of_gt (Int.natCast_pos.mpr hdwz_d)))
      have heq_abs : ((FP.toD y).toRat.1 * (dz : Int)).natAbs * y.toRat.2 =
          y.toRat.1.natAbs * ((FP.toD y).toRat.2 * dz) := by
        have h := congrArg Int.natAbs hwyz
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
      have he_eq : Fl.floorLog2Rat ((FP.toD y).toRat.1 * (dz : Int)).natAbs ((FP.toD y).toRat.2 * dz) =
          Fl.floorLog2Rat y.toRat.1.natAbs y.toRat.2 := by
        rw [← floorLog2Rat_common_factor _ _ y.toRat.2 (Int.natAbs_pos.mpr hdnz) hdwz_d hyd,
          heq_abs, Nat.mul_comm ((FP.toD y).toRat.2 * dz) y.toRat.2,
          floorLog2Rat_common_factor _ _ ((FP.toD y).toRat.2 * dz) (Int.natAbs_pos.mpr hy0) hyd hdwz_d]
      have hmpos : 0 < m := by
        have hparts := dyadicPair_parts false m k
        rw [← hy_dyad] at hparts
        have h1 : 0 < y.toRat.1.natAbs := Int.natAbs_pos.mpr hy0
        rw [hparts.1] at h1
        exact Nat.pos_of_mul_pos_right h1
      have hge := dyadic_exponent_ge m 0 k (by simp; omega)
      have hparts := dyadicPair_parts false m k
      rw [← hy_dyad] at hparts
      rw [← hparts.1, ← hparts.2] at hge
      have hge' : k ≤ Fl.floorLog2Rat y.toRat.1.natAbs y.toRat.2 := by
        simpa only [Int.natCast_zero, Int.add_zero] using hge
      rw [FloatOperations.ofF64_roundRat_above_underflow _ _ false hdwz_d hdnz
        (by change -1075 ≤ Fl.floorLog2Rat _ _; rw [he_eq]; omega)]
      exact ratios_round_equal false hdwz_d hyd hwyz
  have hres_eq : FP.add y (Fl.zero false) = (Fl.roundRat y.toRat.1 y.toRat.2 false : FV T) := by
    rw [hadd, hraw]
    let u64 : FV .f64 := Fl.roundRat y.toRat.1 y.toRat.2 false
    change (Fl.convert u64 : FV T) = _
    cases T with
    | f64 =>
      simp only [Fl.convert, show (FTy.f64.fmt == FTy.f64.fmt) = true from rfl,
        ite_true, NaNEncoding.ofBits_toBits]
      rfl
    | f32 =>
      have hfmt : FTy.f32.fmt ≠ FTy.f64.fmt := by decide
      have hun := UnitValue.finite_not_nan u64 hex64.1
      have hui : u64.isinf = false := by
        have he : u64.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hex64.1
        simp [Fl.isinf, he]
      have hus : u64.signbit = false := by
        change (Fl.roundRat y.toRat.1 y.toRat.2 false : FV .f64).signbit = false
        rw [roundRat_sign .f64 _ _ false hyd]
        split
        · rfl
        · exact decide_eq_false (by have := (finite_numerator_sign y hy).1 hs; omega)
      simp only [Fl.convert, beq_iff_eq, hfmt, hun, hui, Bool.false_eq_true, ite_false, hus]
      exact ratios_round_equal false (finite_denominator_positive u64 hex64.1) hyd hex64.2
    | f16 =>
      have hfmt : FTy.f16.fmt ≠ FTy.f64.fmt := by decide
      have hun := UnitValue.finite_not_nan u64 hex64.1
      have hui : u64.isinf = false := by
        have he : u64.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hex64.1
        simp [Fl.isinf, he]
      have hus : u64.signbit = false := by
        change (Fl.roundRat y.toRat.1 y.toRat.2 false : FV .f64).signbit = false
        rw [roundRat_sign .f64 _ _ false hyd]
        split
        · rfl
        · exact decide_eq_false (by have := (finite_numerator_sign y hy).1 hs; omega)
      simp only [Fl.convert, beq_iff_eq, hfmt, hun, hui, Bool.false_eq_true, ite_false, hus]
      exact ratios_round_equal false (finite_denominator_positive u64 hex64.1) hyd hex64.2
  -- Even simpler: `Fl.roundRat y.toRat.1 y.toRat.2 false = y` when `y.signbit = false`!
  -- Actually we only need `isfinite = true` and exact rational equality (so return `r.toRat.1 * y.toRat.2 = y.toRat.1 * r.toRat.2`),
  -- wait: `RoundTrip.roundRat_toRat` gives exact equality `Fl.roundRat y.toRat.1 y.toRat.2 y.signbit = y`!
  rw [hres_eq, ← hs, RoundTrip.roundRat_toRat T y hy]
  exact ⟨hy, rfl⟩

/-- `FP.sub` error bound in `Float32` relative to a positive `Float32` unit `u`:
if `|a - b| < 15` and `|a - b| ≤ 2^20 * u`, then `|FP.sub a b - (a - b)| ≤ (5/8) * u`. -/
private theorem sub32_err_le (a b u : FV .f32)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (hu : u.isfinite = true)
    (hupos : 0 < u.toRat.1)
    (hcap : (a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)).natAbs <
      a.toRat.2 * b.toRat.2 * 15)
    (hrel : (a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)).natAbs * u.toRat.2 ≤
      2 ^ 20 * u.toRat.1.natAbs * (a.toRat.2 * b.toRat.2)) :
    let r := FP.sub a b
    let n := a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)
    let d := a.toRat.2 * b.toRat.2
    r.isfinite = true ∧
      8 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * u.toRat.2 ≤
        5 * u.toRat.1.natAbs * (d * r.toRat.2) := by
  let n := a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)
  let d := a.toRat.2 * b.toRat.2
  have hd : 0 < d := Nat.mul_pos (finite_denominator_positive a ha) (finite_denominator_positive b hb)
  have hud := finite_denominator_positive u hu
  have hwa := widen_exact .f32 a ha
  have hwb := widen_exact .f32 b hb
  let da := FP.toD a; let db := FP.toD b
  let nd := da.toRat.1 * (db.toRat.2 : Int) - db.toRat.1 * (da.toRat.2 : Int)
  let dd := da.toRat.2 * db.toRat.2
  have hdd : 0 < dd := Nat.mul_pos (Binary64Zeros.finite_denominator da hwa.1)
    (Binary64Zeros.finite_denominator db hwb.1)
  have hnd_eq : nd * (d : Int) = n * (dd : Int) := by
    simp only [nd, dd, n, d, Int.natCast_mul, Int.sub_mul]
    calc
      _ = (da.toRat.1 * (a.toRat.2 : Int)) * ((db.toRat.2 : Int) * (b.toRat.2 : Int)) -
          (db.toRat.1 * (b.toRat.2 : Int)) * ((da.toRat.2 : Int) * (a.toRat.2 : Int)) := by
          congr 1 <;> ac_rfl
      _ = _ := by dsimp only [da, db]; rw [hwa.2.1, hwb.2.1]; grind
  have hnd_abs : nd.natAbs * d = n.natAbs * dd := by
    have h := congrArg Int.natAbs hnd_eq
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hnd_cap : nd.natAbs < dd * 16 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hcap hdd
    have h2 : nd.natAbs * d < dd * 15 * d := by
      calc
        nd.natAbs * d = n.natAbs * dd := hnd_abs
        _ < a.toRat.2 * b.toRat.2 * 15 * dd := h1
        _ = dd * 15 * d := by dsimp only [d]; ac_rfl
    have h3 := Nat.lt_of_mul_lt_mul_right h2
    omega
  have humin32 := finite_pos_ge_min_subnormal .f32 u hu hupos
  have humin64 : 4 * u.toRat.2 ≤ u.toRat.1.natAbs * 2 ^ 1074 := by
    have h1 := Nat.mul_le_mul_left 4 humin32
    have hpow : 4 * 2 ^ 149 ≤ 2 ^ 1074 := by
      change 2 ^ 2 * 2 ^ 149 ≤ 2 ^ 1074
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    calc
      4 * u.toRat.2 ≤ 4 * (u.toRat.1.natAbs * 2 ^ 149) := h1
      _ = u.toRat.1.natAbs * (4 * 2 ^ 149) := by ac_rfl
      _ ≤ u.toRat.1.natAbs * 2 ^ 1074 := Nat.mul_le_mul_left _ hpow
  have hnd_rel : nd.natAbs * (4 * u.toRat.2) ≤ 2 ^ 52 * u.toRat.1.natAbs * dd := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      nd.natAbs * (4 * u.toRat.2) * d = 4 * ((nd.natAbs * d) * u.toRat.2) := by ac_rfl
      _ = 4 * ((n.natAbs * dd) * u.toRat.2) := by rw [hnd_abs]
      _ = 4 * dd * (n.natAbs * u.toRat.2) := by ac_rfl
      _ ≤ 4 * dd * (2 ^ 20 * u.toRat.1.natAbs * d) := Nat.mul_le_mul_left _ hrel
      _ = (4 * 2 ^ 20) * (u.toRat.1.natAbs * dd * d) := by ac_rfl
      _ ≤ 2 ^ 52 * (u.toRat.1.natAbs * dd * d) :=
        Nat.mul_le_mul_right _ (by decide : 4 * 2 ^ 20 ≤ 2 ^ 52)
      _ = 2 ^ 52 * u.toRat.1.natAbs * dd * d := by ac_rfl
  let mid : FV .f64 := Fl.ofF64 (Float.F64.roundRat nd dd (da.signbit && !db.signbit))
  have hmid := raw64_roundRat_err_le_half_unit nd dd (da.signbit && !db.signbit)
    u.toRat.1.natAbs (4 * u.toRat.2) hdd (Nat.mul_pos (by decide) hud) hnd_cap humin64 hnd_rel
  change mid.isfinite = true ∧
    2 * (mid.toRat.1 * (dd : Int) - nd * (mid.toRat.2 : Int)).natAbs * (4 * u.toRat.2) ≤
      u.toRat.1.natAbs * (dd * mid.toRat.2) at hmid
  have hmid_err : 8 * (mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)).natAbs * u.toRat.2 ≤
      u.toRat.1.natAbs * (d * mid.toRat.2) := by
    have hEq : (mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)) * (dd : Int) =
        (mid.toRat.1 * (dd : Int) - nd * (mid.toRat.2 : Int)) * (d : Int) := by
      have h1 : (n * (dd : Int)) * (mid.toRat.2 : Int) = (nd * (d : Int)) * (mid.toRat.2 : Int) := by
        rw [hnd_eq]
      grind
    have hAbs := congrArg Int.natAbs hEq
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hAbs
    apply Nat.le_of_mul_le_mul_right _ hdd
    calc
      8 * (mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)).natAbs * u.toRat.2 * dd =
          2 * ((mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)).natAbs * dd) * (4 * u.toRat.2) := by grind
      _ = 2 * ((mid.toRat.1 * (dd : Int) - nd * (mid.toRat.2 : Int)).natAbs * d) * (4 * u.toRat.2) := by rw [hAbs]
      _ = d * (2 * (mid.toRat.1 * (dd : Int) - nd * (mid.toRat.2 : Int)).natAbs * (4 * u.toRat.2)) := by ac_rfl
      _ ≤ d * (u.toRat.1.natAbs * (dd * mid.toRat.2)) := Nat.mul_le_mul_left d hmid.2
      _ = u.toRat.1.natAbs * (d * mid.toRat.2) * dd := by ac_rfl
  have hmid_d := finite_denominator_positive mid hmid.1
  -- Also `u ≤ 1` is NOT even needed for `mid.natAbs < mid.den * 16` if we note `u ≤ 1` or wait:
  -- Wait: `|mid - n/d| ≤ (1/8) * u` — what if `u > 8`? Add `hu1 : u.toRat.1 ≤ u.toRat.2` or just note:
  -- Actually in `cospiKernelSch`, `u = x2 ≤ 1/16 < 1`! Wait: check `mid.natAbs * u.den ≤ 2^23 * u.num * mid.den`!
  -- From `hmid_err` and `hrel`: `8 * mid.natAbs * d * u.den ≤ 8 * n.natAbs * mid.den * u.den + u.num * d * mid.den ≤ (8 * 2^20 + 1) * u.num * d * mid.den`!
  -- Wait: for `mid.natAbs < mid.den * 16`, we need `|mid| < 16`. Since `u` is arbitrary in `sub32_err_le`,
  -- let's just add `(hu1 : u.toRat.1 ≤ u.toRat.2)`? Wait — check! If `u ≤ 1`, then `(1/8)*u ≤ 1/8 < 1`, so `|mid| < 15 + 1/8 < 16`!
  -- Even simpler: let's add `hu1 : u.toRat.1 ≤ (u.toRat.2 : Int)` to `sub32_err_le`? No, check where it's called: `u = x2 ≤ 1/16 ≤ 1`!
  -- WAIT: let's prove `mid.natAbs < mid.den * 16` using `hnd_cap : nd.natAbs < dd * 16` directly via `roundRat_abs_le_pow_neg`?
  -- No! `16` is a power of 2 (`2^4`), so `nd.natAbs < dd * 16` implies `mid.natAbs ≤ mid.den * 16` (wait, could round to `16` if `15 < |nd/dd| < 16`, NOT if `< 15`!).
  -- Since `n.natAbs < d * 15`, `|mid| ≤ 15 + 15 * 2^-53 < 16` via `round_error_below_pow .f64` with `e = 4`!
  have hmid_cap : mid.toRat.1.natAbs < mid.toRat.2 * 16 := by
    have h15 : nd.natAbs < dd * 15 := by
      have h1 := Nat.mul_lt_mul_of_pos_right hcap hdd
      have h2 : nd.natAbs * d < dd * 15 * d := by
        calc
          nd.natAbs * d = n.natAbs * dd := hnd_abs
          _ < a.toRat.2 * b.toRat.2 * 15 * dd := h1
          _ = dd * 15 * d := by dsimp only [d]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right h2
    have hmid_e : 2 ^ 50 * (mid.toRat.1 * (dd : Int) - nd * (mid.toRat.2 : Int)).natAbs ≤ dd * mid.toRat.2 := by
      by_cases hnd0 : nd = 0
      · have hdd0 : dd ≠ 0 := Nat.ne_of_gt hdd
        have hmz : mid = Fl.zero (da.signbit && !db.signbit) := by
          simp only [mid, Float.F64.roundRat, beq_iff_eq, hdd0, hnd0, ite_false, ite_true,
            Binary64Rounding.ofF64_zero]
        rw [hmz, hnd0, zero_numerator]; simp
      · by_cases he : -1075 ≤ Float.F64.floorLog2Rat nd.natAbs dd
        · have hm' : mid = Fl.roundRat nd dd (da.signbit && !db.signbit) :=
            FloatOperations.ofF64_roundRat_above_underflow _ _ _ hdd hnd0 he
          rw [hm']
          exact (round_error_below_pow .f64 nd dd _ 4 hdd (by decide) (by omega)).2
        · have hdd0 : dd ≠ 0 := Nat.ne_of_gt hdd
          have hlt : Float.F64.floorLog2Rat nd.natAbs dd < -1075 := by omega
          have hov : ¬ Float.F64.floorLog2Rat nd.natAbs dd ≥ 1024 := by omega
          have hmz : mid = Fl.zero (decide (nd < 0)) := by
            simp only [mid, Float.F64.roundRat, beq_iff_eq, hdd0, hnd0, ite_false, hov, hlt,
              ite_true, Binary64Rounding.ofF64_zero]
          have hs := scaled_numerator_lt nd.natAbs dd 0 (-51) hdd (by
            change Fl.floorLog2Rat nd.natAbs dd < -1075 at hlt; omega)
          have h0 : (-51 : Int).toNat = 0 := rfl
          have h51 : (-(-51 : Int)).toNat = 51 := rfl
          simp only [h0, h51, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one] at hs
          have h50 : 2 ^ 50 * nd.natAbs ≤ dd := by
            have hp : 2 ^ 51 = 2 ^ 50 * 2 := by rw [Nat.pow_succ]
            rw [hp] at hs
            have h' : (2 ^ 50 * nd.natAbs) * 2 < dd * 2 := by
              calc
                (2 ^ 50 * nd.natAbs) * 2 = nd.natAbs * (2 ^ 50 * 2) := by ac_rfl
                _ < dd * 2 := hs
            exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right h')
          rw [hmz, zero_numerator]
          simp only [Int.zero_mul, Int.zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
          have hmul := Nat.mul_le_mul_right (Fl.zero (decide (nd < 0)) : FV .f64).toRat.2 h50
          simpa only [Nat.mul_assoc] using hmul
    have htri : (mid.toRat.1 * (dd : Int)).natAbs ≤
        (mid.toRat.1 * (dd : Int) - nd * (mid.toRat.2 : Int)).natAbs +
        (nd * (mid.toRat.2 : Int)).natAbs := by
      have h := Int.natAbs_add_le (mid.toRat.1 * (dd : Int) - nd * (mid.toRat.2 : Int))
        (nd * (mid.toRat.2 : Int))
      simpa only [Int.sub_add_cancel] using h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have hmul : mid.toRat.1.natAbs * dd < (mid.toRat.2 * 16) * dd := by
      have h1 : (mid.toRat.1 * (dd : Int) - nd * (mid.toRat.2 : Int)).natAbs < dd * mid.toRat.2 := by
        have hpos : 0 < dd * mid.toRat.2 := Nat.mul_pos hdd hmid_d
        have hp50 : 2 ≤ 2 ^ 50 := by decide
        have := Nat.mul_le_mul_right (mid.toRat.1 * (dd : Int) - nd * (mid.toRat.2 : Int)).natAbs hp50
        omega
      have h2 := Nat.mul_lt_mul_of_pos_right h15 hmid_d
      calc
        mid.toRat.1.natAbs * dd ≤
            (mid.toRat.1 * (dd : Int) - nd * (mid.toRat.2 : Int)).natAbs + nd.natAbs * mid.toRat.2 := htri
        _ < dd * mid.toRat.2 + dd * 15 * mid.toRat.2 := Nat.add_lt_add h1 h2
        _ = (mid.toRat.2 * 16) * dd := by grind
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hmid_rel : mid.toRat.1.natAbs * u.toRat.2 ≤ 2 ^ 23 * u.toRat.1.natAbs * mid.toRat.2 := by
    have htri : (mid.toRat.1 * (d : Int)).natAbs ≤
        (mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)).natAbs +
        (n * (mid.toRat.2 : Int)).natAbs := by
      have h := Int.natAbs_add_le (mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int))
        (n * (mid.toRat.2 : Int))
      simpa only [Int.sub_add_cancel] using h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have hmul : 8 * (mid.toRat.1.natAbs * u.toRat.2) * d ≤
        8 * (2 ^ 23 * u.toRat.1.natAbs * mid.toRat.2) * d := by
      have h1 := Nat.mul_le_mul_right (8 * u.toRat.2) htri
      have h2 := Nat.mul_le_mul_left (8 * mid.toRat.2) hrel
      calc
        8 * (mid.toRat.1.natAbs * u.toRat.2) * d = (mid.toRat.1.natAbs * d) * (8 * u.toRat.2) := by ac_rfl
        _ ≤ ((mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)).natAbs + n.natAbs * mid.toRat.2) *
            (8 * u.toRat.2) := h1
        _ = 8 * (mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)).natAbs * u.toRat.2 +
            8 * mid.toRat.2 * (n.natAbs * u.toRat.2) := by grind
        _ ≤ u.toRat.1.natAbs * (d * mid.toRat.2) +
            8 * mid.toRat.2 * (2 ^ 20 * u.toRat.1.natAbs * d) := Nat.add_le_add hmid_err h2
        _ = (1 + 8 * 2 ^ 20) * (u.toRat.1.natAbs * mid.toRat.2 * d) := by grind
        _ ≤ (8 * 2 ^ 23) * (u.toRat.1.natAbs * mid.toRat.2 * d) :=
          Nat.mul_le_mul_right _ (by decide : 1 + 8 * 2 ^ 20 ≤ 8 * 2 ^ 23)
        _ = 8 * (2 ^ 23 * u.toRat.1.natAbs * mid.toRat.2) * d := by ac_rfl
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hmul hd) (by decide : 0 < 8)
  have hsub := fp_sub_via_toD .f32 a b ha hb
  dsimp only at hsub
  have hfmt : FTy.f32.fmt ≠ FTy.f64.fmt := by decide
  have hmn := UnitValue.finite_not_nan mid hmid.1
  have hmi : mid.isinf = false := by
    have he : mid.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hmid.1
    simp [Fl.isinf, he]
  have hconv : FP.sub a b = (Fl.roundRat mid.toRat.1 mid.toRat.2 mid.signbit : FV .f32) := by
    rw [hsub]
    change (Fl.convert mid : FV .f32) = _
    simp only [Fl.convert, beq_iff_eq, hfmt, hmn, hmi, Bool.false_eq_true, ite_false]
  have hr := roundRat_err_le_half_unit .f32 mid.toRat.1 mid.toRat.2 mid.signbit
    u.toRat.1.natAbs u.toRat.2 hmid_d hud hmid_cap humin32 hmid_rel
  dsimp only
  rw [hconv]
  refine ⟨hr.1, ?_⟩
  let r : FV .f32 := Fl.roundRat mid.toRat.1 mid.toRat.2 mid.signbit
  have hdecomp : (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) * (mid.toRat.2 : Int) =
      (r.toRat.1 * (mid.toRat.2 : Int) - mid.toRat.1 * (r.toRat.2 : Int)) * (d : Int) +
      (mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)) * (r.toRat.2 : Int) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have h1 : mid.toRat.1 * (r.toRat.2 : Int) * (d : Int) = mid.toRat.1 * (d : Int) * (r.toRat.2 : Int) := by ac_rfl
    have h2 : r.toRat.1 * (d : Int) * (mid.toRat.2 : Int) = r.toRat.1 * (mid.toRat.2 : Int) * (d : Int) := by ac_rfl
    have h3 : n * (r.toRat.2 : Int) * (mid.toRat.2 : Int) = n * (mid.toRat.2 : Int) * (r.toRat.2 : Int) := by ac_rfl
    omega
  have htri := Int.natAbs_add_le
    ((r.toRat.1 * (mid.toRat.2 : Int) - mid.toRat.1 * (r.toRat.2 : Int)) * (d : Int))
    ((mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)) * (r.toRat.2 : Int))
  rw [← hdecomp] at htri
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
  apply Nat.le_of_mul_le_mul_right _ hmid_d
  have h1 := Nat.mul_le_mul_right (8 * u.toRat.2) htri
  have h2 := Nat.mul_le_mul_left (4 * d) hr.2
  have h3 := Nat.mul_le_mul_left r.toRat.2 hmid_err
  calc
    8 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * u.toRat.2 * mid.toRat.2 =
        ((r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * mid.toRat.2) * (8 * u.toRat.2) := by ac_rfl
    _ ≤ ((r.toRat.1 * (mid.toRat.2 : Int) - mid.toRat.1 * (r.toRat.2 : Int)).natAbs * d +
        (mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)).natAbs * r.toRat.2) * (8 * u.toRat.2) := h1
    _ = 4 * d * (2 * (r.toRat.1 * (mid.toRat.2 : Int) - mid.toRat.1 * (r.toRat.2 : Int)).natAbs * u.toRat.2) +
        r.toRat.2 * (8 * (mid.toRat.1 * (d : Int) - n * (mid.toRat.2 : Int)).natAbs * u.toRat.2) := by grind
    _ ≤ 4 * d * (u.toRat.1.natAbs * (mid.toRat.2 * r.toRat.2)) +
        r.toRat.2 * (u.toRat.1.natAbs * (d * mid.toRat.2)) := Nat.add_le_add h2 h3
    _ = 5 * u.toRat.1.natAbs * (d * r.toRat.2) * mid.toRat.2 := by grind

/-- Helper: `FP.add w t` is in `[0, 1]` when `w, t : FV T` are finite with `0 < w + t ≤ 1`. -/
private theorem add_in_unit (T : FTy) (w t : FV T) (hw : w.isfinite = true) (ht : t.isfinite = true)
    (hpos : 0 < w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int))
    (hle : w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int) ≤
      ((w.toRat.2 * t.toRat.2 : Nat) : Int)) :
    (FP.add w t).isfinite = true ∧ (FP.add w t).toRat.1.natAbs ≤ (FP.add w t).toRat.2 := by
  have hadd := fp_add_via_toD T w t hw ht
  dsimp only at hadd
  have hww := widen_exact T w hw
  have hwt := widen_exact T t ht
  let dw := FP.toD w; let dt := FP.toD t
  have hwd := finite_denominator_positive w hw
  have htd := finite_denominator_positive t ht
  have hdwd := Binary64Zeros.finite_denominator dw hww.1
  have hdtd := Binary64Zeros.finite_denominator dt hwt.1
  let n := w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int)
  let d := w.toRat.2 * t.toRat.2
  let nd := dw.toRat.1 * (dt.toRat.2 : Int) + dt.toRat.1 * (dw.toRat.2 : Int)
  let dd := dw.toRat.2 * dt.toRat.2
  have hEq : nd * (d : Int) = n * (dd : Int) := by
    simp only [nd, dd, n, d, Int.natCast_mul, Int.add_mul]
    calc
      _ = (dw.toRat.1 * (w.toRat.2 : Int)) * ((dt.toRat.2 : Int) * (t.toRat.2 : Int)) +
          (dt.toRat.1 * (t.toRat.2 : Int)) * ((dw.toRat.2 : Int) * (w.toRat.2 : Int)) := by
          congr 1 <;> ac_rfl
      _ = _ := by dsimp only [dw, dt]; rw [hww.2.1, hwt.2.1]; grind
  have hnd_pos : 0 < nd := by
    have h1 : 0 < n * (dd : Int) := Int.mul_pos hpos (Int.natCast_pos.mpr (Nat.mul_pos hdwd hdtd))
    rw [← hEq] at h1
    have hdI : (0 : Int) < d := Int.natCast_pos.mpr (Nat.mul_pos hwd htd)
    by_cases hle0 : nd ≤ 0
    · have := Int.mul_nonpos_of_nonpos_of_nonneg hle0 (Int.le_of_lt hdI)
      omega
    · omega
  have hnd_le : nd ≤ (dd : Int) := by
    apply Int.le_of_mul_le_mul_right _ (Int.natCast_pos.mpr (Nat.mul_pos hwd htd))
    rw [hEq]
    have h := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg dd)
    simpa only [Int.mul_comm (dd : Int)] using h
  have hnd_abs : nd.natAbs ≤ dd := by omega
  have hmid := raw64_roundRat_abs_le_pow_neg nd dd (dw.signbit && dt.signbit) 0
    (Nat.mul_pos hdwd hdtd) (by decide) (by simpa using hnd_abs)
  dsimp only at hmid
  rw [Nat.pow_zero, Nat.one_mul] at hmid
  rw [hadd]
  let y : FV .f64 := Fl.ofF64 (Float.F64.roundRat nd dd (dw.signbit && dt.signbit))
  change (Fl.convert y : FV T).isfinite = true ∧
    (Fl.convert y : FV T).toRat.1.natAbs ≤ (Fl.convert y : FV T).toRat.2
  cases T with
  | f64 =>
    simp only [Fl.convert, show (FTy.f64.fmt == FTy.f64.fmt) = true from rfl, ite_true, NaNEncoding.ofBits_toBits]
    exact hmid
  | f32 =>
    have hfmt : FTy.f32.fmt ≠ FTy.f64.fmt := by decide
    have hyn := UnitValue.finite_not_nan y hmid.1
    have hyi : y.isinf = false := by
      have he : y.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hmid.1
      simp [Fl.isinf, he]
    simp only [Fl.convert, JuliaLean.base.special.trig.wideTy, beq_iff_eq, hfmt, hyn, hyi,
    Bool.false_eq_true, ite_false]
    have hres := roundRat_abs_le_pow_neg .f32 y.toRat.1 y.toRat.2 y.signbit 0
      (finite_denominator_positive y hmid.1) (by decide) (by simpa using hmid.2)
    simpa using hres
  | f16 =>
    have hfmt : FTy.f16.fmt ≠ FTy.f64.fmt := by decide
    have hyn := UnitValue.finite_not_nan y hmid.1
    have hyi : y.isinf = false := by
      have he : y.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hmid.1
      simp [Fl.isinf, he]
    simp only [Fl.convert, JuliaLean.base.special.trig.wideTy, beq_iff_eq, hfmt, hyn, hyi,
    Bool.false_eq_true, ite_false]
    have hres := roundRat_abs_le_pow_neg .f16 y.toRat.1 y.toRat.2 y.signbit 0
      (finite_denominator_positive y hmid.1) (by decide) (by simpa using hmid.2)
    simpa using hres

private theorem cospi32_unit (r : FV .f32) (hr : r.isfinite = true)
    (hb : 4 * r.toRat.1.natAbs ≤ r.toRat.2) :
    let c := JuliaLean.base.special.trig.cospiKernel .f32 r
    c.isfinite = true ∧ c.toRat.1.natAbs ≤ c.toRat.2 := by
  let x2 := FP.mul r r
  have hx2_all := sq_bound_f32 r hr hb
  have hx2_fin : x2.isfinite = true := hx2_all.1
  have hx2_s : x2.signbit = false := hx2_all.2.1
  have hx2_nn : 0 ≤ x2.toRat.1 := hx2_all.2.2.1
  have hx2_16 : 16 * x2.toRat.1 ≤ (x2.toRat.2 : Int) := hx2_all.2.2.2.1
  have hx2 : Box32_3 0 262144 x2 := hx2_all.2.2.2.2
  have h0 : Box32_3 970501 970502 (FP.lit .f32 0x3e6cf05a) := by decide
  have h1 := box32_3_fma 262144 970501 970502 (-5599619) (-5599619) 0 254411276288
    (-5599620) (-5538961) x2 _ (FP.lit .f32 0xbfaae306) hx2 h0 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := box32_3_fma 262144 (-5599620) (-5538961) 17023454 17023454 (-1467906785280) 0
    16673476 17023455 x2 _ (FP.lit .f32 0x4081e0ef) hx2 h1 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let hpoly : FV .f32 := JuliaLean.base.special.trig.horner x2 (JuliaLean.MathCov.C.cospiPoly32.drop 3)
  have hhpoly : Box32_3 16673476 17023455 hpoly := h2
  -- Case 1: `x2.toRat.1 = 0`, so `x2 = Fl.zero false`, and the kernel evaluates to `1.0`!
  by_cases hx2z : x2.toRat.1 = 0
  · have hx2_eq : x2 = Fl.zero false := by
      have h := RoundTrip.roundRat_toRat .f32 x2 hx2_fin
      rw [hx2_s, hx2z] at h
      have hd0 : x2.toRat.2 ≠ 0 := Nat.ne_of_gt (finite_denominator_positive x2 hx2_fin)
      simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true] at h
      exact h.symm
    have hmul_z (y : FV .f32) (hy : y.isfinite = true) :
        FP.mul y (Fl.zero false) = Fl.zero y.signbit := by
      rw [mul32_eq_roundRat y (Fl.zero false) hy (zero_finite .f32 false)]
      have hzr : (Fl.zero false : FV .f32).toRat.1 = 0 ∧ 0 < (Fl.zero false : FV .f32).toRat.2 := by decide
      have hzs : (Fl.zero false : FV .f32).signbit = false := by decide
      rw [hzr.1, hzs]
      have hd0 : y.toRat.2 * (Fl.zero false : FV .f32).toRat.2 ≠ 0 :=
        Nat.ne_of_gt (Nat.mul_pos (finite_denominator_positive y hy) hzr.2)
      simp only [Int.mul_zero, Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true, Bool.bne_false]
    have hpoly_s : hpoly.signbit = false := by
      cases hs : hpoly.signbit
      · rfl
      · have hn := (finite_numerator_sign hpoly hhpoly.1).2 hs
        have hL := hhpoly.2.1
        have hd : (0 : Int) < hpoly.toRat.2 := Int.natCast_pos.mpr (finite_denominator_positive hpoly hhpoly.1)
        have := Int.mul_pos (by decide : (0 : Int) < 16673476) hd
        omega
    have hr_z : FP.mul hpoly x2 = Fl.zero false := by rw [hx2_eq, hmul_z hpoly hhpoly.1, hpoly_s]
    have hc2_z : FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 1)) x2 =
        Fl.zero false := by rw [hx2_eq]; decide
    have hc2lo_z : FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 2)) x2 =
        Fl.zero false := by rw [hx2_eq]; decide
    have hker_eq : JuliaLean.base.special.trig.cospiKernel .f32 r =
        FP.add (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 0) (Fl.zero false))
          (FP.muladd (Fl.zero false) (Fl.zero false)
            (FP.sub (FP.sub (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 0)
              (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 0) (Fl.zero false)))
              (Fl.zero false))
            (FP.add (Fl.zero false) (FP.add (Fl.zero false) (FP.neg (Fl.zero false)))))) := by
      change JuliaLean.base.special.trig.cospiKernelSch JuliaLean.MathCov.C.cospiPoly32 r = _
      unfold JuliaLean.base.special.trig.cospiKernelSch
      dsimp only
      change FP.add (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 0)
          (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 1)) x2))
        (FP.muladd x2 (FP.mul hpoly x2)
          (FP.sub (FP.sub (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 0)
            (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 0)
              (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 1)) x2)))
            (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 1)) x2))
          (FP.add (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 2)) x2)
            (FP.add (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 1)) x2)
              (FP.neg (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 1)) x2)))))) = _
      rw [hr_z, hc2_z, hc2lo_z, hx2_eq]
    dsimp only
    rw [hker_eq]
    decide
  -- Case 2: `0 < x2.toRat.1`!
  have hx2_pos : 0 < x2.toRat.1 := by omega
  have hx2_nat : (x2.toRat.1.natAbs : Int) = x2.toRat.1 := Int.natAbs_of_nonneg hx2_nn
  have hx2_d := finite_denominator_positive x2 hx2_fin
  have hx2_min := finite_pos_ge_min_subnormal .f32 x2 hx2_fin hx2_pos
  -- Step 1: `rk = mul hpoly x2`, `0 ≤ rk ≤ 5 * x2`.
  let rk := FP.mul hpoly x2
  have hh_bounds : 0 ≤ hpoly.toRat.1 ∧ 2 * hpoly.toRat.1 ≤ 9 * (hpoly.toRat.2 : Int) := by
    have hL := hhpoly.2.1; have hU := hhpoly.2.2
    have hd : (0 : Int) ≤ hpoly.toRat.2 := Int.natCast_nonneg _
    have h1 := Int.mul_nonneg (by decide : (0 : Int) ≤ 16673476) hd
    have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (2 * 17023455 : Int) ≤ 9 * 4194304) hd
    omega
  have hrk : rk.isfinite = true ∧ 0 ≤ rk.toRat.1 ∧
      rk.toRat.1 * (x2.toRat.2 : Int) ≤ 5 * x2.toRat.1 * (rk.toRat.2 : Int) := by
    have hmul := mul32_eq_roundRat hpoly x2 hhpoly.1 hx2_fin
    have hhd := finite_denominator_positive hpoly hhpoly.1
    have hprod_nn : 0 ≤ hpoly.toRat.1 * x2.toRat.1 := Int.mul_nonneg hh_bounds.1 hx2_nn
    have hprod_le : 2 * (hpoly.toRat.1 * x2.toRat.1) ≤ 9 * x2.toRat.1 * (hpoly.toRat.2 : Int) := by
      have h := Int.mul_le_mul_of_nonneg_right hh_bounds.2 hx2_nn
      calc
        2 * (hpoly.toRat.1 * x2.toRat.1) = (2 * hpoly.toRat.1) * x2.toRat.1 := by ac_rfl
        _ ≤ (9 * (hpoly.toRat.2 : Int)) * x2.toRat.1 := h
        _ = 9 * x2.toRat.1 * (hpoly.toRat.2 : Int) := by ac_rfl
    have hcap : (hpoly.toRat.1 * x2.toRat.1).natAbs < (hpoly.toRat.2 * x2.toRat.2) * 16 := by
      have h1 : 9 * x2.toRat.1 * (hpoly.toRat.2 : Int) ≤ (x2.toRat.2 : Int) * (hpoly.toRat.2 : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg hpoly.toRat.2)
      have hpos : (0 : Int) < (hpoly.toRat.2 : Int) * (x2.toRat.2 : Int) :=
        Int.mul_pos (Int.natCast_pos.mpr hhd) (Int.natCast_pos.mpr hx2_d)
      have hI : ((hpoly.toRat.1 * x2.toRat.1).natAbs : Int) = hpoly.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      have hcomm : (x2.toRat.2 : Int) * (hpoly.toRat.2 : Int) = (hpoly.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
      apply Int.ofNat_lt.mp
      simp only [Int.natCast_mul, hI]
      omega
    have hrel : (hpoly.toRat.1 * x2.toRat.1).natAbs * x2.toRat.2 ≤
        2 ^ 23 * x2.toRat.1.natAbs * (hpoly.toRat.2 * x2.toRat.2) := by
      have hI : ((hpoly.toRat.1 * x2.toRat.1).natAbs : Int) = hpoly.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul, hI, hx2_nat]
      have h1 : (hpoly.toRat.1 * x2.toRat.1) * (x2.toRat.2 : Int) ≤
          (9 * x2.toRat.1 * (hpoly.toRat.2 : Int)) * (x2.toRat.2 : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (9 : Int) ≤ 2 ^ 23)
        (Int.mul_nonneg hx2_nn (Int.mul_nonneg (Int.natCast_nonneg hpoly.toRat.2) (Int.natCast_nonneg x2.toRat.2)))
      calc
        (hpoly.toRat.1 * x2.toRat.1) * (x2.toRat.2 : Int) ≤ 9 * x2.toRat.1 * (hpoly.toRat.2 : Int) * (x2.toRat.2 : Int) := h1
        _ = 9 * (x2.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int))) := by ac_rfl
        _ ≤ (2 ^ 23 : Nat) * (x2.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int))) := h2
        _ = (2 ^ 23 : Nat) * x2.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
    have herr := roundRat_err_le_half_unit .f32 (hpoly.toRat.1 * x2.toRat.1) (hpoly.toRat.2 * x2.toRat.2)
      (hpoly.signbit != x2.signbit) x2.toRat.1.natAbs x2.toRat.2 (Nat.mul_pos hhd hx2_d) hx2_d
      hcap hx2_min hrel
    rw [← hmul] at herr
    change rk.isfinite = true ∧
      2 * (rk.toRat.1 * ((hpoly.toRat.2 * x2.toRat.2 : Nat) : Int) -
        hpoly.toRat.1 * x2.toRat.1 * (rk.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
        x2.toRat.1.natAbs * (hpoly.toRat.2 * x2.toRat.2 * rk.toRat.2) at herr
    have hnn : 0 ≤ rk.toRat.1 := by
      have hs : rk.signbit = false := by
        dsimp only [rk]
        rw [hmul, roundRat_sign .f32 _ _ _ (Nat.mul_pos hhd hx2_d)]
        split
        · have hps : hpoly.signbit = false := by
            cases hs' : hpoly.signbit
            · rfl
            · have := (finite_numerator_sign hpoly hhpoly.1).2 hs'
              have hL := hhpoly.2.1
              have hd := Int.natCast_pos.mpr hhd
              have := Int.mul_pos (by decide : (0 : Int) < 16673476) hd; omega
          rw [hps, hx2_s]; rfl
        · exact decide_eq_false (by omega)
      exact (finite_numerator_sign rk herr.1).1 hs
    refine ⟨herr.1, hnn, ?_⟩
    have herrI := Int.ofNat_le.mpr herr.2
    simp only [Int.natCast_mul, hx2_nat] at herrI
    change 2 * _ * _ ≤ _ at herrI
    have hdiff : rk.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        hpoly.toRat.1 * x2.toRat.1 * (rk.toRat.2 : Int) ≤
        ((rk.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) -
          hpoly.toRat.1 * x2.toRat.1 * (rk.toRat.2 : Int)).natAbs : Int) := by omega
    have hdiff2 := Int.mul_le_mul_of_nonneg_left hdiff (by decide : (0 : Int) ≤ 2)
    have hdiff3 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hdiff2 (Int.natCast_nonneg x2.toRat.2)) herrI
    have h3 : 2 * (rk.toRat.1 * (x2.toRat.2 : Int)) * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) ≤
        2 * (5 * x2.toRat.1 * (rk.toRat.2 : Int)) * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) := by
      have hp' := Int.mul_le_mul_of_nonneg_right hprod_le (Int.mul_nonneg (Int.natCast_nonneg rk.toRat.2) (Int.natCast_nonneg x2.toRat.2))
      have hcomb : 2 * (rk.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) ≤
          2 * (hpoly.toRat.1 * x2.toRat.1 * (rk.toRat.2 : Int)) * (x2.toRat.2 : Int) +
          x2.toRat.1 * (((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) * (rk.toRat.2 : Int)) := by
        simp only [Int.mul_sub, Int.sub_mul] at hdiff3; omega
      calc
        2 * (rk.toRat.1 * (x2.toRat.2 : Int)) * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) =
            2 * (rk.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) := by ac_rfl
        _ ≤ 2 * (hpoly.toRat.1 * x2.toRat.1 * (rk.toRat.2 : Int)) * (x2.toRat.2 : Int) +
            x2.toRat.1 * (((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) * (rk.toRat.2 : Int)) := hcomb
        _ = 2 * (hpoly.toRat.1 * x2.toRat.1) * ((rk.toRat.2 : Int) * (x2.toRat.2 : Int)) +
            x2.toRat.1 * (((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) * (rk.toRat.2 : Int)) := by ac_rfl
        _ ≤ (9 * x2.toRat.1 * (hpoly.toRat.2 : Int)) * ((rk.toRat.2 : Int) * (x2.toRat.2 : Int)) +
            x2.toRat.1 * (((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) * (rk.toRat.2 : Int)) :=
          Int.add_le_add_right hp' _
        _ = 2 * (5 * x2.toRat.1 * (rk.toRat.2 : Int)) * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) := by grind
    exact Int.le_of_mul_le_mul_left
      (Int.le_of_mul_le_mul_right h3 (Int.mul_pos (Int.natCast_pos.mpr hhd) (Int.natCast_pos.mpr hx2_d)))
      (by decide : (0 : Int) < 2)
  -- Step 2: `c2 = neg (nth cospiPoly32 1) ≈ 4.9348`, `ax2 = mul c2 x2`: `4 * x2 ≤ ax2 ≤ (11/2) * x2`.
  let c2 := FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 1)
  have hc2 : c2.isfinite = true ∧ c2.signbit = false ∧
      9 * (c2.toRat.2 : Int) ≤ 2 * c2.toRat.1 ∧ c2.toRat.1 ≤ 5 * (c2.toRat.2 : Int) := by decide
  let ax2 := FP.mul c2 x2
  have hax2 : ax2.isfinite = true ∧ ax2.signbit = false ∧
      4 * x2.toRat.1 * (ax2.toRat.2 : Int) ≤ ax2.toRat.1 * (x2.toRat.2 : Int) ∧
      2 * ax2.toRat.1 * (x2.toRat.2 : Int) ≤ 11 * x2.toRat.1 * (ax2.toRat.2 : Int) := by
    have hmul := mul32_eq_roundRat c2 x2 hc2.1 hx2_fin
    have hc2d := finite_denominator_positive c2 hc2.1
    have hc2_nn : 0 ≤ c2.toRat.1 := by omega
    have hprod_nn : 0 ≤ c2.toRat.1 * x2.toRat.1 := Int.mul_nonneg hc2_nn hx2_nn
    have hprod_lo : 9 * x2.toRat.1 * (c2.toRat.2 : Int) ≤ 2 * (c2.toRat.1 * x2.toRat.1) := by
      have h := Int.mul_le_mul_of_nonneg_right hc2.2.2.1 hx2_nn
      calc
        9 * x2.toRat.1 * (c2.toRat.2 : Int) = (9 * (c2.toRat.2 : Int)) * x2.toRat.1 := by ac_rfl
        _ ≤ (2 * c2.toRat.1) * x2.toRat.1 := h
        _ = 2 * (c2.toRat.1 * x2.toRat.1) := by ac_rfl
    have hprod_hi : c2.toRat.1 * x2.toRat.1 ≤ 5 * x2.toRat.1 * (c2.toRat.2 : Int) := by
      have h := Int.mul_le_mul_of_nonneg_right hc2.2.2.2 hx2_nn
      calc
        c2.toRat.1 * x2.toRat.1 ≤ (5 * (c2.toRat.2 : Int)) * x2.toRat.1 := h
        _ = 5 * x2.toRat.1 * (c2.toRat.2 : Int) := by ac_rfl
    have hcap : (c2.toRat.1 * x2.toRat.1).natAbs < (c2.toRat.2 * x2.toRat.2) * 16 := by
      have h1 : 5 * x2.toRat.1 * (c2.toRat.2 : Int) ≤ (x2.toRat.2 : Int) * (c2.toRat.2 : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg c2.toRat.2)
      have hpos : (0 : Int) < (c2.toRat.2 : Int) * (x2.toRat.2 : Int) :=
        Int.mul_pos (Int.natCast_pos.mpr hc2d) (Int.natCast_pos.mpr hx2_d)
      have hI : ((c2.toRat.1 * x2.toRat.1).natAbs : Int) = c2.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      have hcomm : (x2.toRat.2 : Int) * (c2.toRat.2 : Int) = (c2.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
      apply Int.ofNat_lt.mp
      simp only [Int.natCast_mul, hI]
      omega
    have hrel : (c2.toRat.1 * x2.toRat.1).natAbs * x2.toRat.2 ≤
        2 ^ 23 * x2.toRat.1.natAbs * (c2.toRat.2 * x2.toRat.2) := by
      have hI : ((c2.toRat.1 * x2.toRat.1).natAbs : Int) = c2.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul, hI, hx2_nat]
      have h1 := Int.mul_le_mul_of_nonneg_right hprod_hi (Int.natCast_nonneg x2.toRat.2)
      have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (5 : Int) ≤ 2 ^ 23)
        (Int.mul_nonneg hx2_nn (Int.mul_nonneg (Int.natCast_nonneg c2.toRat.2) (Int.natCast_nonneg x2.toRat.2)))
      calc
        c2.toRat.1 * x2.toRat.1 * (x2.toRat.2 : Int) ≤ 5 * x2.toRat.1 * (c2.toRat.2 : Int) * (x2.toRat.2 : Int) := h1
        _ = 5 * (x2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) := by ac_rfl
        _ ≤ (2 ^ 23 : Nat) * (x2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) := h2
        _ = (2 ^ 23 : Nat) * x2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
    have herr := roundRat_err_le_half_unit .f32 (c2.toRat.1 * x2.toRat.1) (c2.toRat.2 * x2.toRat.2)
      (c2.signbit != x2.signbit) x2.toRat.1.natAbs x2.toRat.2 (Nat.mul_pos hc2d hx2_d) hx2_d
      hcap hx2_min hrel
    rw [← hmul] at herr
    change ax2.isfinite = true ∧
      2 * (ax2.toRat.1 * ((c2.toRat.2 * x2.toRat.2 : Nat) : Int) -
        c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
        x2.toRat.1.natAbs * (c2.toRat.2 * x2.toRat.2 * ax2.toRat.2) at herr
    have hs : ax2.signbit = false := by
      dsimp only [ax2]
      rw [hmul, roundRat_sign .f32 _ _ _ (Nat.mul_pos hc2d hx2_d)]
      split
      · rw [hc2.2.1, hx2_s]; rfl
      · exact decide_eq_false (by omega)
    have herrI := Int.ofNat_le.mpr herr.2
    simp only [Int.natCast_mul, hx2_nat] at herrI
    change 2 * _ * _ ≤ _ at herrI
    have hlo_err : -((ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)).natAbs : Int) ≤
        ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int) := by omega
    have hhi_err : ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int) ≤
        ((ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)).natAbs : Int) := by omega
    have hd_pos := Int.mul_pos (Int.natCast_pos.mpr hc2d) (Int.natCast_pos.mpr hx2_d)
    refine ⟨herr.1, hs, ?_, ?_⟩
    · have hl2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hlo_err (by decide : (0 : Int) ≤ 2))
        (Int.natCast_nonneg x2.toRat.2)
      simp only [Int.mul_neg, Int.neg_mul] at hl2
      have hl2' := Int.le_trans (Int.neg_le_neg herrI) hl2
      have hp' := Int.mul_le_mul_of_nonneg_right hprod_lo
        (Int.mul_nonneg (Int.natCast_nonneg ax2.toRat.2) (Int.natCast_nonneg x2.toRat.2))
      have hcomb : 2 * (4 * x2.toRat.1 * (ax2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) ≤
          2 * (ax2.toRat.1 * (x2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) := by
        simp only [Int.mul_sub, Int.sub_mul] at hl2'
        have hstep : 2 * (c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)) * (x2.toRat.2 : Int) -
            x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) ≤
            2 * (ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) := by omega
        calc
          2 * (4 * x2.toRat.1 * (ax2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) =
              (9 * x2.toRat.1 * (c2.toRat.2 : Int)) * ((ax2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) := by grind
          _ ≤ 2 * (c2.toRat.1 * x2.toRat.1) * ((ax2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) :=
            Int.sub_le_sub_right hp' _
          _ = 2 * (c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)) * (x2.toRat.2 : Int) -
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) := by ac_rfl
          _ ≤ 2 * (ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) := hstep
          _ = 2 * (ax2.toRat.1 * (x2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
      exact Int.le_of_mul_le_mul_left (Int.le_of_mul_le_mul_right hcomb hd_pos) (by decide : (0 : Int) < 2)
    · have hh2 := Int.le_trans
        (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hhi_err (by decide : (0 : Int) ≤ 2))
          (Int.natCast_nonneg x2.toRat.2)) herrI
      have hp' := Int.mul_le_mul_of_nonneg_right hprod_hi
        (Int.mul_nonneg (Int.natCast_nonneg ax2.toRat.2) (Int.natCast_nonneg x2.toRat.2))
      have hcomb : (2 * ax2.toRat.1 * (x2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) ≤
          (11 * x2.toRat.1 * (ax2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) := by
        simp only [Int.mul_sub, Int.sub_mul] at hh2
        have hstep : 2 * (ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) ≤
            2 * (c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)) * (x2.toRat.2 : Int) +
            x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) := by omega
        calc
          (2 * ax2.toRat.1 * (x2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) =
              2 * (ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) := by ac_rfl
          _ ≤ 2 * (c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)) * (x2.toRat.2 : Int) +
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) := hstep
          _ = 2 * (c2.toRat.1 * x2.toRat.1 * ((ax2.toRat.2 : Int) * (x2.toRat.2 : Int))) +
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) := by ac_rfl
          _ ≤ 2 * (5 * x2.toRat.1 * (c2.toRat.2 : Int) * ((ax2.toRat.2 : Int) * (x2.toRat.2 : Int))) +
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) :=
            Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left hp' (by decide : (0 : Int) ≤ 2)) _
          _ = (11 * x2.toRat.1 * (ax2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) := by grind
      exact Int.le_of_mul_le_mul_right hcomb hd_pos
  have hax2_d := finite_denominator_positive ax2 hax2.1
  have hax2_pos : 0 < ax2.toRat.1 := by
    have h1 := hax2.2.2.1
    have h2 : 0 < 4 * x2.toRat.1 * (ax2.toRat.2 : Int) :=
      Int.mul_pos (Int.mul_pos (by decide) hx2_pos) (Int.natCast_pos.mpr hax2_d)
    have h3 : (0 : Int) < x2.toRat.2 := Int.natCast_pos.mpr hx2_d
    by_cases hle : ax2.toRat.1 ≤ 0
    · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt h3); omega
    · omega
  have hax2_11_32 : 32 * ax2.toRat.1 ≤ 11 * (ax2.toRat.2 : Int) := by
    apply Int.le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hx2_d)
    have h1 := Int.mul_le_mul_of_nonneg_left hax2.2.2.2 (by decide : (0 : Int) ≤ 16)
    have h2 := Int.mul_le_mul_of_nonneg_left hx2_16 (by decide : (0 : Int) ≤ 11)
    have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg ax2.toRat.2)
    calc
      32 * ax2.toRat.1 * (x2.toRat.2 : Int) = 16 * (2 * ax2.toRat.1 * (x2.toRat.2 : Int)) := by grind
      _ ≤ 16 * (11 * x2.toRat.1 * (ax2.toRat.2 : Int)) := h1
      _ = 11 * (16 * x2.toRat.1) * (ax2.toRat.2 : Int) := by ac_rfl
      _ ≤ 11 * (x2.toRat.2 : Int) * (ax2.toRat.2 : Int) := h3
      _ = 11 * (ax2.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
  -- Step 3: `ax2lo = add (mul c2lo x2) (add ax2 (neg ax2)) = mul c2lo x2`: `0 ≤ ax2lo ≤ x2`.
  let c2lo := FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 2)
  have hc2lo : c2lo.isfinite = true ∧ c2lo.signbit = false ∧
      0 ≤ c2lo.toRat.1 ∧ 2 * c2lo.toRat.1 ≤ (c2lo.toRat.2 : Int) := by decide
  let ax2lo_raw := FP.mul c2lo x2
  have hax2lo_raw : ax2lo_raw.isfinite = true ∧ ax2lo_raw.signbit = false ∧
      0 ≤ ax2lo_raw.toRat.1 ∧ ax2lo_raw.toRat.1 * (x2.toRat.2 : Int) ≤ x2.toRat.1 * (ax2lo_raw.toRat.2 : Int) := by
    have hmul := mul32_eq_roundRat c2lo x2 hc2lo.1 hx2_fin
    have hc2lod := finite_denominator_positive c2lo hc2lo.1
    have hprod_nn : 0 ≤ c2lo.toRat.1 * x2.toRat.1 := Int.mul_nonneg hc2lo.2.2.1 hx2_nn
    have hprod_hi : 2 * (c2lo.toRat.1 * x2.toRat.1) ≤ x2.toRat.1 * (c2lo.toRat.2 : Int) := by
      have h := Int.mul_le_mul_of_nonneg_right hc2lo.2.2.2 hx2_nn
      calc
        2 * (c2lo.toRat.1 * x2.toRat.1) = (2 * c2lo.toRat.1) * x2.toRat.1 := by ac_rfl
        _ ≤ (c2lo.toRat.2 : Int) * x2.toRat.1 := h
        _ = x2.toRat.1 * (c2lo.toRat.2 : Int) := by ac_rfl
    have hcap : (c2lo.toRat.1 * x2.toRat.1).natAbs < (c2lo.toRat.2 * x2.toRat.2) * 16 := by
      have h1 : x2.toRat.1 * (c2lo.toRat.2 : Int) ≤ (x2.toRat.2 : Int) * (c2lo.toRat.2 : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg c2lo.toRat.2)
      have hpos : (0 : Int) < (c2lo.toRat.2 : Int) * (x2.toRat.2 : Int) :=
        Int.mul_pos (Int.natCast_pos.mpr hc2lod) (Int.natCast_pos.mpr hx2_d)
      have hI : ((c2lo.toRat.1 * x2.toRat.1).natAbs : Int) = c2lo.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      have hcomm : (x2.toRat.2 : Int) * (c2lo.toRat.2 : Int) = (c2lo.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
      apply Int.ofNat_lt.mp
      simp only [Int.natCast_mul, hI]
      omega
    have hrel : (c2lo.toRat.1 * x2.toRat.1).natAbs * x2.toRat.2 ≤
        2 ^ 23 * x2.toRat.1.natAbs * (c2lo.toRat.2 * x2.toRat.2) := by
      have hI : ((c2lo.toRat.1 * x2.toRat.1).natAbs : Int) = c2lo.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul, hI, hx2_nat]
      have h1 := Int.mul_le_mul_of_nonneg_right (show c2lo.toRat.1 * x2.toRat.1 ≤ x2.toRat.1 * (c2lo.toRat.2 : Int) by omega)
        (Int.natCast_nonneg x2.toRat.2)
      have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (1 : Int) ≤ 2 ^ 23)
        (Int.mul_nonneg hx2_nn (Int.mul_nonneg (Int.natCast_nonneg c2lo.toRat.2) (Int.natCast_nonneg x2.toRat.2)))
      calc
        c2lo.toRat.1 * x2.toRat.1 * (x2.toRat.2 : Int) ≤ x2.toRat.1 * (c2lo.toRat.2 : Int) * (x2.toRat.2 : Int) := h1
        _ = 1 * (x2.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int))) := by grind
        _ ≤ (2 ^ 23 : Nat) * (x2.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int))) := h2
        _ = (2 ^ 23 : Nat) * x2.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
    have herr := roundRat_err_le_half_unit .f32 (c2lo.toRat.1 * x2.toRat.1) (c2lo.toRat.2 * x2.toRat.2)
      (c2lo.signbit != x2.signbit) x2.toRat.1.natAbs x2.toRat.2 (Nat.mul_pos hc2lod hx2_d) hx2_d
      hcap hx2_min hrel
    rw [← hmul] at herr
    change ax2lo_raw.isfinite = true ∧
      2 * (ax2lo_raw.toRat.1 * ((c2lo.toRat.2 * x2.toRat.2 : Nat) : Int) -
        c2lo.toRat.1 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
        x2.toRat.1.natAbs * (c2lo.toRat.2 * x2.toRat.2 * ax2lo_raw.toRat.2) at herr
    have hs : ax2lo_raw.signbit = false := by
      dsimp only [ax2lo_raw]
      rw [hmul, roundRat_sign .f32 _ _ _ (Nat.mul_pos hc2lod hx2_d)]
      split
      · rw [hc2lo.2.1, hx2_s]; rfl
      · exact decide_eq_false (by omega)
    have hnn := (finite_numerator_sign ax2lo_raw herr.1).1 hs
    refine ⟨herr.1, hs, hnn, ?_⟩
    have herrI := Int.ofNat_le.mpr herr.2
    simp only [Int.natCast_mul, hx2_nat] at herrI
    change 2 * _ * _ ≤ _ at herrI
    have hhi_err : ax2lo_raw.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2lo.toRat.1 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int) ≤
        ((ax2lo_raw.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2lo.toRat.1 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)).natAbs : Int) := by omega
    have hh2 := Int.le_trans
      (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hhi_err (by decide : (0 : Int) ≤ 2))
        (Int.natCast_nonneg x2.toRat.2)) herrI
    have hp' := Int.mul_le_mul_of_nonneg_right hprod_hi
      (Int.mul_nonneg (Int.natCast_nonneg ax2lo_raw.toRat.2) (Int.natCast_nonneg x2.toRat.2))
    have hcomb : 2 * (ax2lo_raw.toRat.1 * (x2.toRat.2 : Int)) * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) ≤
        2 * (x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) := by
      simp only [Int.mul_sub, Int.sub_mul] at hh2
      have hstep : 2 * (ax2lo_raw.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) ≤
          2 * (c2lo.toRat.1 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) * (x2.toRat.2 : Int) +
          x2.toRat.1 * (((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2lo_raw.toRat.2 : Int)) := by omega
      calc
        2 * (ax2lo_raw.toRat.1 * (x2.toRat.2 : Int)) * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) =
            2 * (ax2lo_raw.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) := by ac_rfl
        _ ≤ 2 * (c2lo.toRat.1 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) * (x2.toRat.2 : Int) +
            x2.toRat.1 * (((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2lo_raw.toRat.2 : Int)) := hstep
        _ = 2 * (c2lo.toRat.1 * x2.toRat.1) * ((ax2lo_raw.toRat.2 : Int) * (x2.toRat.2 : Int)) +
            x2.toRat.1 * (((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2lo_raw.toRat.2 : Int)) := by ac_rfl
        _ ≤ x2.toRat.1 * (c2lo.toRat.2 : Int) * ((ax2lo_raw.toRat.2 : Int) * (x2.toRat.2 : Int)) +
            x2.toRat.1 * (((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2lo_raw.toRat.2 : Int)) :=
          Int.add_le_add_right hp' _
        _ = 2 * (x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) := by grind
    exact Int.le_of_mul_le_mul_left
      (Int.le_of_mul_le_mul_right hcomb (Int.mul_pos (Int.natCast_pos.mpr hc2lod) (Int.natCast_pos.mpr hx2_d)))
      (by decide : (0 : Int) < 2)
  let ax2lo := FP.add ax2lo_raw (FP.add ax2 (FP.neg ax2))
  have hax2lo_eq : ax2lo.isfinite = true ∧ ax2lo.toRat = ax2lo_raw.toRat := by
    dsimp only [ax2lo]
    rw [add_self_neg_eq_zero .f32 ax2 hax2.1]
    have hsmall : ax2lo_raw.toRat.1.natAbs ≤ ax2lo_raw.toRat.2 := by
      have hle : ax2lo_raw.toRat.1 * (x2.toRat.2 : Int) ≤ x2.toRat.1 * (ax2lo_raw.toRat.2 : Int) :=
        hax2lo_raw.2.2.2
      have h16 := Int.mul_le_mul_of_nonneg_right hx2_16 (Int.natCast_nonneg ax2lo_raw.toRat.2)
      have hmul := Int.mul_le_mul_of_nonneg_left hle (by decide : (0 : Int) ≤ 16)
      have hcomb : 16 * ax2lo_raw.toRat.1 * (x2.toRat.2 : Int) ≤
          (ax2lo_raw.toRat.2 : Int) * (x2.toRat.2 : Int) := by
        calc
          16 * ax2lo_raw.toRat.1 * (x2.toRat.2 : Int) =
              16 * (ax2lo_raw.toRat.1 * (x2.toRat.2 : Int)) := by ac_rfl
          _ ≤ 16 * (x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) := hmul
          _ = 16 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int) := by ac_rfl
          _ ≤ (x2.toRat.2 : Int) * (ax2lo_raw.toRat.2 : Int) := h16
          _ = (ax2lo_raw.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
      have h16le := Int.le_of_mul_le_mul_right hcomb (Int.natCast_pos.mpr hx2_d)
      have hnn := hax2lo_raw.2.2.1
      omega
    exact add_zero_pos .f32 ax2lo_raw hax2lo_raw.1 hax2lo_raw.2.1 hsmall
  -- Step 4: `w = sub 1 ax2`: `5/8 ≤ w ≤ 1`, `c0w = sub 1 w = K / 2^24` exact (`K ≤ 2^23`), and `|(1 - w) - ax2| ≤ 3 * ax2`!
  let c0 : FV .f32 := Promotion.one .f32
  have hc0_eq : JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly32 0 = c0 := by decide
  let w := FP.sub c0 ax2
  have hw_bounds : w.isfinite = true ∧ 5 * (w.toRat.2 : Int) ≤ 8 * w.toRat.1 ∧ w.toRat.1 ≤ (w.toRat.2 : Int) ∧
      ((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int) ≤
        3 * ax2.toRat.1 * (w.toRat.2 : Int) ∧
      -(3 * ax2.toRat.1 * (w.toRat.2 : Int)) ≤
        ((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int) := by
    have honef : c0.isfinite = true := by decide
    have hone_d : (FP.toD c0).toRat.1 = ((FP.toD c0).toRat.2 : Int) ∧
        0 < (FP.toD c0).toRat.2 ∧ (FP.toD c0).signbit = false := by decide
    let d1 := (FP.toD c0).toRat.2
    have hsub := fp_sub_via_toD .f32 c0 ax2 honef hax2.1
    dsimp only at hsub
    rw [hone_d.1, hone_d.2.2] at hsub
    simp only [Bool.false_and] at hsub
    have hwa := widen_exact .f32 ax2 hax2.1
    let da := FP.toD ax2
    have hdad := Binary64Zeros.finite_denominator da hwa.1
    have hda_pos : 0 < da.toRat.1 := by
      have h : da.toRat.1 * (ax2.toRat.2 : Int) = ax2.toRat.1 * (da.toRat.2 : Int) := hwa.2.1
      have h1 : 0 < ax2.toRat.1 * (da.toRat.2 : Int) := Int.mul_pos hax2_pos (Int.natCast_pos.mpr hdad)
      rw [← h] at h1
      by_cases hle : da.toRat.1 ≤ 0
      · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg ax2.toRat.2); omega
      · omega
    have hda_11 : 32 * da.toRat.1 ≤ 11 * (da.toRat.2 : Int) := by
      apply Int.le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hax2_d)
      calc
        32 * da.toRat.1 * (ax2.toRat.2 : Int) = 32 * (da.toRat.1 * (ax2.toRat.2 : Int)) := by ac_rfl
        _ = 32 * (ax2.toRat.1 * (da.toRat.2 : Int)) := by rw [hwa.2.1]
        _ = (32 * ax2.toRat.1) * (da.toRat.2 : Int) := by ac_rfl
        _ ≤ (11 * (ax2.toRat.2 : Int)) * (da.toRat.2 : Int) := Int.mul_le_mul_of_nonneg_right hax2_11_32 (Int.natCast_nonneg _)
        _ = 11 * (da.toRat.2 : Int) * (ax2.toRat.2 : Int) := by ac_rfl
    let mid : FV .f64 := Fl.ofF64 (Float.F64.roundRat ((d1 : Int) * (da.toRat.2 : Int) - da.toRat.1 * (d1 : Int)) (d1 * da.toRat.2) false)
    have hmid_nn : 0 < (da.toRat.2 : Int) - da.toRat.1 := by omega
    have hmid_lt1 : ((da.toRat.2 : Int) - da.toRat.1).natAbs < da.toRat.2 * 2 ^ 0 := by omega
    have hmid_above : -1075 ≤ Fl.floorLog2Rat ((da.toRat.2 : Int) - da.toRat.1).natAbs da.toRat.2 := by
      have hge' : da.toRat.2 * 2 ^ (-1 : Int).toNat * 2 ^ 0 ≤
          ((da.toRat.2 : Int) - da.toRat.1).natAbs * 2 ^ (-(-1 : Int)).toNat := by
        change da.toRat.2 * 1 * 1 ≤ ((da.toRat.2 : Int) - da.toRat.1).natAbs * 2
        omega
      have hsc := exponent_ge_of_scaled ((da.toRat.2 : Int) - da.toRat.1).natAbs da.toRat.2 0 (-1) hdad hge'
      omega
    have hmid_eq : mid = Fl.roundRat ((da.toRat.2 : Int) - da.toRat.1) da.toRat.2 false := by
      have hd1da : 0 < d1 * da.toRat.2 := Nat.mul_pos hone_d.2.1 hdad
      have hrat_eq : ((d1 : Int) * (da.toRat.2 : Int) - da.toRat.1 * (d1 : Int)) * (da.toRat.2 : Int) =
          ((da.toRat.2 : Int) - da.toRat.1) * ((d1 * da.toRat.2 : Nat) : Int) := by
        simp only [Int.natCast_mul]; grind
      have hnum_ne : (d1 : Int) * (da.toRat.2 : Int) - da.toRat.1 * (d1 : Int) ≠ 0 := by
        intro hz
        rw [hz, Int.zero_mul] at hrat_eq
        have := (Int.mul_eq_zero.mp hrat_eq.symm).resolve_right (Int.ne_of_gt (Int.natCast_pos.mpr hd1da))
        omega
      have heq_abs : ((d1 : Int) * (da.toRat.2 : Int) - da.toRat.1 * (d1 : Int)).natAbs * da.toRat.2 =
          ((da.toRat.2 : Int) - da.toRat.1).natAbs * (d1 * da.toRat.2) := by
        have h := congrArg Int.natAbs hrat_eq
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
      have he_eq : Fl.floorLog2Rat ((d1 : Int) * (da.toRat.2 : Int) - da.toRat.1 * (d1 : Int)).natAbs (d1 * da.toRat.2) =
          Fl.floorLog2Rat ((da.toRat.2 : Int) - da.toRat.1).natAbs da.toRat.2 := by
        rw [← floorLog2Rat_common_factor _ _ da.toRat.2 (Int.natAbs_pos.mpr hnum_ne) hd1da hdad,
          heq_abs, Nat.mul_comm (d1 * da.toRat.2) da.toRat.2,
          floorLog2Rat_common_factor _ _ (d1 * da.toRat.2) (by omega) hdad hd1da]
      dsimp only [mid]
      rw [FloatOperations.ofF64_roundRat_above_underflow _ _ false hd1da hnum_ne
        (by change -1075 ≤ Fl.floorLog2Rat _ _; rw [he_eq]; exact hmid_above)]
      exact ratios_round_equal false hd1da hdad hrat_eq
    have hmid_err := round_error_below_pow .f64 ((da.toRat.2 : Int) - da.toRat.1) da.toRat.2 false 0
      hdad (by decide) hmid_lt1
    rw [← hmid_eq] at hmid_err
    have hmid_d := finite_denominator_positive mid hmid_err.1
    have hmid_s : mid.signbit = false := by
      rw [hmid_eq, roundRat_sign .f64 _ _ false hdad]
      split
      · rfl
      · exact decide_eq_false (by omega)
    have hmid_le1 : mid.toRat.1 ≤ (mid.toRat.2 : Int) := by
      have hb1 := roundRat_at_most_one .f64 ((da.toRat.2 : Int) - da.toRat.1) da.toRat.2 hdad (by omega) (by omega)
      rw [← hmid_eq] at hb1
      exact (UnitValue.le_one_iff .f64 mid hmid_err.1 hmid_s).mp hb1
    have hmid_nn' : 0 ≤ mid.toRat.1 := (finite_numerator_sign mid hmid_err.1).1 hmid_s
    have hfmt : FTy.f32.fmt ≠ FTy.f64.fmt := by decide
    have hmn := UnitValue.finite_not_nan mid hmid_err.1
    have hmi : mid.isinf = false := by
      have he : mid.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hmid_err.1
      simp [Fl.isinf, he]
    have hw_eq : w = Fl.roundRat mid.toRat.1 mid.toRat.2 false := by
      dsimp only [w]
      rw [hsub]
      change (Fl.convert mid : FV .f32) = _
      simp only [Fl.convert, beq_iff_eq, hfmt, hmn, hmi, Bool.false_eq_true, ite_false, hmid_s]
    have hw_le1 : w.isfinite = true ∧ w.toRat.1 ≤ (w.toRat.2 : Int) := by
      have hb1 := roundRat_at_most_one .f32 mid.toRat.1 mid.toRat.2 hmid_d hmid_nn' hmid_le1
      rw [← hw_eq] at hb1
      have hwf : w.isfinite = true := by
        rw [hw_eq]
        exact (roundRat_abs_le_pow_neg .f32 mid.toRat.1 mid.toRat.2 false 0 hmid_d (by decide) (by omega)).1
      have hws : w.signbit = false := by
        rw [hw_eq, roundRat_sign .f32 _ _ false hmid_d]
        split
        · rfl
        · exact decide_eq_false (by omega)
      exact ⟨hwf, (UnitValue.le_one_iff .f32 w hwf hws).mp hb1⟩
    have hw_d := finite_denominator_positive w hw_le1.1
    by_cases hw1 : w.toRat.1 = (w.toRat.2 : Int)
    · refine ⟨hw_le1.1, by omega, hw_le1.2, ?_, ?_⟩
      · rw [hw1, Int.sub_self, Int.zero_mul, Int.zero_sub, Int.mul_assoc]
        have := Int.mul_pos hax2_pos (Int.natCast_pos.mpr hw_d); omega
      · rw [hw1, Int.sub_self, Int.zero_mul, Int.zero_sub, Int.mul_assoc]
        have := Int.mul_pos hax2_pos (Int.natCast_pos.mpr hw_d); omega
    · -- `w < 1`, so `mid < 1` (if `mid = 1`, `w = Fl.roundRat mid.den mid.den false = 1`!).
      have hmid_lt : mid.toRat.1 < (mid.toRat.2 : Int) := by
        by_cases hge : (mid.toRat.2 : Int) ≤ mid.toRat.1
        · have hmeq : mid.toRat.1 = (mid.toRat.2 : Int) := by omega
          have hwone : w = Promotion.one .f32 := by
            rw [hw_eq, hmeq]; exact roundRat_self .f32 mid.toRat.2 false hmid_d
          have h1 : (Promotion.one .f32).toRat.1 = ((Promotion.one .f32).toRat.2 : Int) := by decide
          rw [hwone] at hw1
          exact absurd h1 hw1
        · omega
      -- Since `mid < 1`, `round_error_below_pow .f32` with `e = 0` gives `2^25 * |w - mid| ≤ 1`!
      have hw_err := round_error_below_pow .f32 mid.toRat.1 mid.toRat.2 false 0 hmid_d (by decide)
        (by omega)
      rw [← hw_eq] at hw_err
      have hmid_ge41 : 41 * (mid.toRat.2 : Int) ≤ 64 * mid.toRat.1 := by
        have herrI := Int.ofNat_le.mpr hmid_err.2
        simp only [Int.natCast_mul] at herrI
        have h1 : ((2 ^ 54 : Nat) : Int) * ((((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int)) -
            mid.toRat.1 * (da.toRat.2 : Int)) ≤ (da.toRat.2 : Int) * (mid.toRat.2 : Int) := by
          have hdiff : ((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int) - mid.toRat.1 * (da.toRat.2 : Int) ≤
              ((mid.toRat.1 * (da.toRat.2 : Int) - ((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int)).natAbs : Int) := by omega
          exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hdiff (Int.natCast_nonneg _)) herrI
        have h42 : 42 * (da.toRat.2 : Int) ≤ 64 * ((da.toRat.2 : Int) - da.toRat.1) := by omega
        have h3 := Int.mul_le_mul_of_nonneg_right h42 (Int.natCast_nonneg mid.toRat.2)
        have h4 := Int.mul_le_mul_of_nonneg_left h3 (by decide : (0 : Int) ≤ (2 ^ 54 : Nat))
        have h5 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 64)
        have hdm : (0 : Int) ≤ (da.toRat.2 : Int) * (mid.toRat.2 : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hposD : (0 : Int) < (da.toRat.2 : Int) * (2 ^ 54 : Nat) :=
          Int.mul_pos (Int.natCast_pos.mpr hdad) (by decide)
        apply Int.le_of_mul_le_mul_right _ hposD
        have hcoef := Int.mul_le_mul_of_nonneg_left (by decide : (64 : Int) ≤ (2 ^ 54 : Nat)) hdm
        simp only [Int.mul_sub] at h5
        have hA : (2 ^ 54 : Nat) * (42 * (da.toRat.2 : Int) * (mid.toRat.2 : Int)) =
            42 * ((da.toRat.2 : Int) * (mid.toRat.2 : Int)) * (2 ^ 54 : Nat) := by grind
        have hB : (2 ^ 54 : Nat) * (64 * ((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int)) =
            64 * ((2 ^ 54 : Nat) * (((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int))) := by grind
        have hC : 64 * ((2 ^ 54 : Nat) * (mid.toRat.1 * (da.toRat.2 : Int))) =
            64 * mid.toRat.1 * ((da.toRat.2 : Int) * (2 ^ 54 : Nat)) := by grind
        have hD : 41 * (mid.toRat.2 : Int) * ((da.toRat.2 : Int) * (2 ^ 54 : Nat)) =
            41 * ((da.toRat.2 : Int) * (mid.toRat.2 : Int)) * (2 ^ 54 : Nat) := by grind
        omega
      have hw_ge58 : 5 * (w.toRat.2 : Int) ≤ 8 * w.toRat.1 := by
        have herrI := Int.ofNat_le.mpr hw_err.2
        simp only [Int.natCast_mul] at herrI
        have h1 : ((2 ^ 25 : Nat) : Int) * (mid.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (mid.toRat.2 : Int)) ≤
            (mid.toRat.2 : Int) * (w.toRat.2 : Int) := by
          have hdiff : mid.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (mid.toRat.2 : Int) ≤
              ((w.toRat.1 * (mid.toRat.2 : Int) - mid.toRat.1 * (w.toRat.2 : Int)).natAbs : Int) := by omega
          exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hdiff (Int.natCast_nonneg _)) herrI
        have h3 := Int.mul_le_mul_of_nonneg_right hmid_ge41 (Int.natCast_nonneg w.toRat.2)
        have h4 := Int.mul_le_mul_of_nonneg_left h3 (by decide : (0 : Int) ≤ (2 ^ 25 : Nat))
        have h5 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 64)
        have hmw : (0 : Int) ≤ (mid.toRat.2 : Int) * (w.toRat.2 : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hposM : (0 : Int) < (mid.toRat.2 : Int) * (2 ^ 25 : Nat) :=
          Int.mul_pos (Int.natCast_pos.mpr hmid_d) (by decide)
        apply Int.le_of_mul_le_mul_right _ hposM
        have hcoef := Int.mul_le_mul_of_nonneg_left (by decide : (64 : Int) ≤ (2 ^ 25 : Nat)) hmw
        simp only [Int.mul_sub] at h5
        have hA : (2 ^ 25 : Nat) * (41 * (mid.toRat.2 : Int) * (w.toRat.2 : Int)) =
            41 * ((mid.toRat.2 : Int) * (w.toRat.2 : Int)) * (2 ^ 25 : Nat) := by grind
        have hB : (2 ^ 25 : Nat) * (64 * mid.toRat.1 * (w.toRat.2 : Int)) =
            64 * ((2 ^ 25 : Nat) * (mid.toRat.1 * (w.toRat.2 : Int))) := by grind
        have hC : 64 * ((2 ^ 25 : Nat) * (w.toRat.1 * (mid.toRat.2 : Int))) =
            8 * (8 * w.toRat.1 * ((mid.toRat.2 : Int) * (2 ^ 25 : Nat))) := by grind
        have hD : 8 * (5 * (w.toRat.2 : Int) * ((mid.toRat.2 : Int) * (2 ^ 25 : Nat))) =
            40 * ((mid.toRat.2 : Int) * (w.toRat.2 : Int)) * (2 ^ 25 : Nat) := by grind
        omega
      -- Now combine `|w - mid| ≤ 2^-25` and `|mid - (1 - ax2)| ≤ 2^-54` to get `|(1 - w) - ax2| ≤ (3/2) * 2^-25`!
      -- And since `1/2 ≤ w < 1` in `.f32`, `1 - w ≥ 2^-24 = 2 * 2^-25`, so `ax2 ≥ (1/2) * 2^-25`, hence `|(1 - w) - ax2| ≤ 3 * ax2`!
      obtain ⟨Kw, hKw_le, hKw_eq, _, _⟩ := sub_one_in_half_one .f32 w hw_le1.1 (by omega) hw_le1.2
      change (2 ^ 24 : Nat) * ((w.toRat.2 : Int) - w.toRat.1) = (Kw : Int) * (w.toRat.2 : Int) at hKw_eq
      have hKw_pos : 1 ≤ Kw := by
        by_cases h0 : Kw = 0
        · rw [h0, Int.natCast_zero, Int.zero_mul] at hKw_eq
          have := (Int.mul_eq_zero.mp hKw_eq).resolve_left (by decide)
          omega
        · omega
      have h1mw_ge : (w.toRat.2 : Int) ≤ (2 ^ 24 : Nat) * ((w.toRat.2 : Int) - w.toRat.1) := by
        rw [hKw_eq]
        have := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hKw_pos) (Int.natCast_nonneg w.toRat.2)
        simpa only [Int.natCast_one, Int.one_mul] using this
      -- Total error `|w - (1 - ax2)| ≤ 2^-25 + 2^-54 ≤ (3/2) * 2^-25 = 3 / 2^26`:
      have herr_total : (2 ^ 26 : Nat) * (((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) -
          ax2.toRat.1 * (w.toRat.2 : Int)).natAbs ≤ 3 * (w.toRat.2 * ax2.toRat.2) := by
        -- Clear denominators `mid.toRat.2 * da.toRat.2`!
        have hEq : (((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int)) *
            ((mid.toRat.2 * da.toRat.2 : Nat) : Int) =
            (mid.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (mid.toRat.2 : Int)) *
              ((ax2.toRat.2 * da.toRat.2 : Nat) : Int) +
            (((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int) - mid.toRat.1 * (da.toRat.2 : Int)) *
              ((w.toRat.2 * ax2.toRat.2 : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.sub_mul, Int.mul_sub]
          have hbridge : da.toRat.1 * (mid.toRat.2 : Int) * ((w.toRat.2 : Int) * (ax2.toRat.2 : Int)) =
              ax2.toRat.1 * (w.toRat.2 : Int) * ((mid.toRat.2 : Int) * (da.toRat.2 : Int)) := by
            calc
              da.toRat.1 * (mid.toRat.2 : Int) * ((w.toRat.2 : Int) * (ax2.toRat.2 : Int)) =
                  (da.toRat.1 * (ax2.toRat.2 : Int)) * ((w.toRat.2 : Int) * (mid.toRat.2 : Int)) := by ac_rfl
              _ = (ax2.toRat.1 * (da.toRat.2 : Int)) * ((w.toRat.2 : Int) * (mid.toRat.2 : Int)) := by rw [hwa.2.1]
              _ = ax2.toRat.1 * (w.toRat.2 : Int) * ((mid.toRat.2 : Int) * (da.toRat.2 : Int)) := by ac_rfl
          rw [hbridge]; grind
        have htri := Int.natAbs_add_le
          ((mid.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (mid.toRat.2 : Int)) *
            ((ax2.toRat.2 * da.toRat.2 : Nat) : Int))
          ((((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int) - mid.toRat.1 * (da.toRat.2 : Int)) *
            ((w.toRat.2 * ax2.toRat.2 : Nat) : Int))
        rw [← hEq] at htri
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
        have hsym1 : (mid.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (mid.toRat.2 : Int)).natAbs =
            (w.toRat.1 * (mid.toRat.2 : Int) - mid.toRat.1 * (w.toRat.2 : Int)).natAbs := by
          rw [← Int.natAbs_neg]; congr 1; omega
        have hsym2 : (((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int) - mid.toRat.1 * (da.toRat.2 : Int)).natAbs =
            (mid.toRat.1 * (da.toRat.2 : Int) - ((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int)).natAbs := by
          rw [← Int.natAbs_neg]; congr 1; omega
        rw [hsym1, hsym2] at htri
        apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hmid_d hdad)
        have h1 := Nat.mul_le_mul_left (2 ^ 26) htri
        have h2 := Nat.mul_le_mul_right (2 * (ax2.toRat.2 * da.toRat.2)) hw_err.2
        have hp54 : 2 ^ 26 ≤ 2 ^ 54 := Nat.pow_le_pow_right (by decide) (by decide)
        have h3' := Nat.le_trans (Nat.mul_le_mul_right _ hp54) hmid_err.2
        have h3'' := Nat.mul_le_mul_right (w.toRat.2 * ax2.toRat.2) h3'
        calc
          2 ^ 26 * (((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int)).natAbs *
              (mid.toRat.2 * da.toRat.2) =
              2 ^ 26 * ((((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int)).natAbs *
                (mid.toRat.2 * da.toRat.2)) := by ac_rfl
          _ ≤ 2 ^ 26 * ((w.toRat.1 * (mid.toRat.2 : Int) - mid.toRat.1 * (w.toRat.2 : Int)).natAbs *
                (ax2.toRat.2 * da.toRat.2) +
              (mid.toRat.1 * (da.toRat.2 : Int) - ((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int)).natAbs *
                (w.toRat.2 * ax2.toRat.2)) := h1
          _ = 2 ^ 25 * (w.toRat.1 * (mid.toRat.2 : Int) - mid.toRat.1 * (w.toRat.2 : Int)).natAbs *
                (2 * (ax2.toRat.2 * da.toRat.2)) +
              2 ^ 26 * (mid.toRat.1 * (da.toRat.2 : Int) - ((da.toRat.2 : Int) - da.toRat.1) * (mid.toRat.2 : Int)).natAbs *
                (w.toRat.2 * ax2.toRat.2) := by
              have h26 : 2 ^ 26 = 2 ^ 25 * 2 := by decide
              rw [h26]; grind
          _ ≤ (mid.toRat.2 * w.toRat.2) * (2 * (ax2.toRat.2 * da.toRat.2)) +
              (da.toRat.2 * mid.toRat.2) * (w.toRat.2 * ax2.toRat.2) := Nat.add_le_add h2 h3''
          _ = 3 * (w.toRat.2 * ax2.toRat.2) * (mid.toRat.2 * da.toRat.2) := by grind
      have herr_I := Int.ofNat_le.mpr herr_total
      simp only [Int.natCast_mul] at herr_I
      let A : Int := ((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int)
      let B : Int := ax2.toRat.1 * (w.toRat.2 : Int)
      let W : Int := (w.toRat.2 : Int) * (ax2.toRat.2 : Int)
      have hA_ge : 4 * W ≤ (2 ^ 26 : Nat) * A := by
        have hmul := Int.mul_le_mul_of_nonneg_right
          (Int.mul_le_mul_of_nonneg_left h1mw_ge (by decide : (0 : Int) ≤ 4))
          (Int.natCast_nonneg ax2.toRat.2)
        have hL : 4 * W = 4 * (w.toRat.2 : Int) * (ax2.toRat.2 : Int) := by dsimp only [W]; grind
        have hR : 4 * ((2 ^ 24 : Nat) * ((w.toRat.2 : Int) - w.toRat.1)) * (ax2.toRat.2 : Int) =
            (2 ^ 26 : Nat) * A := by dsimp only [A]; grind
        rw [hL, ← hR]; exact hmul
      have hE : (2 ^ 26 : Nat) * (A - B) ≤ 3 * W ∧ -(3 * W) ≤ (2 ^ 26 : Nat) * (A - B) := by
        change ((2 ^ 26 : Nat) : Int) * ((A - B).natAbs : Int) ≤ 3 * W at herr_I
        have h1 : A - B ≤ ((A - B).natAbs : Int) := by omega
        have h2 : -((A - B).natAbs : Int) ≤ A - B := by omega
        have h1' := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ (2 ^ 26 : Nat))
        have h2' := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ (2 ^ 26 : Nat))
        rw [Int.mul_neg] at h2'
        omega
      have hW_le : W ≤ (2 ^ 26 : Nat) * B := by
        have : (2 ^ 26 : Nat) * A - (2 ^ 26 : Nat) * B ≤ 3 * W := by rw [← Int.mul_sub]; exact hE.1
        omega
      have hAB_hi : A - B ≤ 3 * B := by
        have : (2 ^ 26 : Nat) * (A - B) ≤ (2 ^ 26 : Nat) * (3 * B) := by grind
        exact Int.le_of_mul_le_mul_left this (by decide)
      have hAB_lo : -(3 * B) ≤ A - B := by
        have : (2 ^ 26 : Nat) * (-(3 * B)) ≤ (2 ^ 26 : Nat) * (A - B) := by grind
        exact Int.le_of_mul_le_mul_left this (by decide)
      refine ⟨hw_le1.1, hw_ge58, hw_le1.2, ?_, ?_⟩
      · change A - B ≤ 3 * ax2.toRat.1 * (w.toRat.2 : Int)
        rw [Int.mul_assoc]; exact hAB_hi
      · change -(3 * ax2.toRat.1 * (w.toRat.2 : Int)) ≤ A - B
        rw [Int.mul_assoc]; exact hAB_lo
  -- Step 5: `c0w = sub c0 w` (exact `K / 2^24`), `e1 = sub c0w ax2`, `e2 = sub e1 ax2lo`!
  obtain ⟨K, hK_le, hK_eq, hc0w_f, hc0w_eq⟩ := sub_one_in_half_one .f32 w hw_bounds.1
    (by omega) hw_bounds.2.2.1
  let c0w := FP.sub c0 w
  change (2 ^ 24 : Nat) * ((w.toRat.2 : Int) - w.toRat.1) = (K : Int) * (w.toRat.2 : Int) at hK_eq
  change c0w.isfinite = true at hc0w_f
  change (2 ^ 24 : Nat) * c0w.toRat.1 = (K : Int) * (c0w.toRat.2 : Int) at hc0w_eq
  have hc0w_d := finite_denominator_positive c0w hc0w_f
  have hc0w_eq_1mw : c0w.toRat.1 * (w.toRat.2 : Int) = ((w.toRat.2 : Int) - w.toRat.1) * (c0w.toRat.2 : Int) := by
    apply Int.eq_of_mul_eq_mul_left (by decide : ((2 ^ 24 : Nat) : Int) ≠ 0)
    calc
      (2 ^ 24 : Nat) * (c0w.toRat.1 * (w.toRat.2 : Int)) =
          ((2 ^ 24 : Nat) * c0w.toRat.1) * (w.toRat.2 : Int) := by ac_rfl
      _ = ((K : Int) * (c0w.toRat.2 : Int)) * (w.toRat.2 : Int) := by rw [hc0w_eq]
      _ = ((K : Int) * (w.toRat.2 : Int)) * (c0w.toRat.2 : Int) := by ac_rfl
      _ = ((2 ^ 24 : Nat) * ((w.toRat.2 : Int) - w.toRat.1)) * (c0w.toRat.2 : Int) := by rw [← hK_eq]
      _ = (2 ^ 24 : Nat) * (((w.toRat.2 : Int) - w.toRat.1) * (c0w.toRat.2 : Int)) := by ac_rfl
  -- Transfer `|c0w - ax2| ≤ 3 * ax2 ≤ 17 * x2`:
  have hc0w_sub_ax2 : (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
      17 * x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2) := by
    have hEq : (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (w.toRat.2 : Int) =
        (((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int)) *
          (c0w.toRat.2 : Int) := by
      rw [Int.sub_mul, Int.sub_mul]
      have h1 : c0w.toRat.1 * (ax2.toRat.2 : Int) * (w.toRat.2 : Int) =
          (c0w.toRat.1 * (w.toRat.2 : Int)) * (ax2.toRat.2 : Int) := by ac_rfl
      rw [h1, hc0w_eq_1mw]
      congr 1 <;> ac_rfl
    have hwd := finite_denominator_positive w hw_bounds.1
    have hle3 : (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs ≤
        3 * ax2.toRat.1.natAbs * c0w.toRat.2 := by
      have h1 : (((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int)).natAbs ≤
          3 * ax2.toRat.1.natAbs * w.toRat.2 := by
        have hA := hw_bounds.2.2.2.1; have hB := hw_bounds.2.2.2.2
        have ha : (ax2.toRat.1.natAbs : Int) = ax2.toRat.1 := Int.natAbs_of_nonneg (by omega)
        apply Int.ofNat_le.mp
        simp only [Int.natCast_mul, ha]
        change _ ≤ 3 * ax2.toRat.1 * (w.toRat.2 : Int)
        omega
      have hAbs := congrArg Int.natAbs hEq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hAbs
      apply Nat.le_of_mul_le_mul_right _ hwd
      rw [hAbs]
      have := Nat.mul_le_mul_right c0w.toRat.2 h1
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
    have hax_le : 2 * ax2.toRat.1.natAbs * x2.toRat.2 ≤ 11 * x2.toRat.1.natAbs * ax2.toRat.2 := by
      have ha : (ax2.toRat.1.natAbs : Int) = ax2.toRat.1 := Int.natAbs_of_nonneg (by omega)
      have h := hax2.2.2.2
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul, ha, hx2_nat]
      exact h
    have hmul := Nat.mul_le_mul_right (2 * x2.toRat.2) hle3
    have hmul2 := Nat.mul_le_mul_left (3 * c0w.toRat.2) hax_le
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      2 * ((c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs * x2.toRat.2) =
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs * (2 * x2.toRat.2) := by ac_rfl
      _ ≤ (3 * ax2.toRat.1.natAbs * c0w.toRat.2) * (2 * x2.toRat.2) := hmul
      _ = (3 * c0w.toRat.2) * (2 * ax2.toRat.1.natAbs * x2.toRat.2) := by ac_rfl
      _ ≤ (3 * c0w.toRat.2) * (11 * x2.toRat.1.natAbs * ax2.toRat.2) := hmul2
      _ = 33 * (x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2)) := by grind
      _ ≤ 34 * (x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2)) :=
        Nat.mul_le_mul_right _ (by decide)
      _ = 2 * (17 * x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2)) := by grind
  let e1 := FP.sub c0w ax2
  have he1_err := sub32_err_le c0w ax2 x2 hc0w_f hax2.1 hx2_fin hx2_pos
    (by
      -- `|c0w - ax2| ≤ 17 * x2 ≤ 17/16 < 15`!
      have h16 : 16 * x2.toRat.1.natAbs ≤ x2.toRat.2 := by omega
      have h1 := Nat.mul_le_mul_left 16 hc0w_sub_ax2
      have h2 := Nat.mul_le_mul_right (17 * (c0w.toRat.2 * ax2.toRat.2)) h16
      have h3 : (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs *
          (16 * x2.toRat.2) < (c0w.toRat.2 * ax2.toRat.2 * 15) * (16 * x2.toRat.2) := by
        have hpos : 0 < c0w.toRat.2 * ax2.toRat.2 * x2.toRat.2 :=
          Nat.mul_pos (Nat.mul_pos hc0w_d hax2_d) hx2_d
        calc
          _ = 16 * ((c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs * x2.toRat.2) := by ac_rfl
          _ ≤ 16 * (17 * x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2)) := h1
          _ = (16 * x2.toRat.1.natAbs) * (17 * (c0w.toRat.2 * ax2.toRat.2)) := by ac_rfl
          _ ≤ x2.toRat.2 * (17 * (c0w.toRat.2 * ax2.toRat.2)) := h2
          _ = 17 * (c0w.toRat.2 * ax2.toRat.2 * x2.toRat.2) := by ac_rfl
          _ < 240 * (c0w.toRat.2 * ax2.toRat.2 * x2.toRat.2) := by omega
          _ = (c0w.toRat.2 * ax2.toRat.2 * 15) * (16 * x2.toRat.2) := by grind
      exact Nat.lt_of_mul_lt_mul_right h3)
    (Nat.le_trans hc0w_sub_ax2
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 17 ≤ 2 ^ 20))))
  have he1_d := finite_denominator_positive e1 he1_err.1
  -- `|e1| ≤ 17 * x2 + (5/8) * x2 ≤ 18 * x2`
  have he1_abs : e1.toRat.1.natAbs * x2.toRat.2 ≤ 18 * x2.toRat.1.natAbs * e1.toRat.2 := by
    have htri : (e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int)).natAbs ≤
        (e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs +
        ((c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs := by
      have h := Int.natAbs_add_le
        (e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int))
        ((c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int))
      simpa only [Int.sub_add_cancel] using h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hc0w_d hax2_d)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
    have h1 := Nat.mul_le_mul_right (8 * x2.toRat.2) htri
    have h2 := Nat.mul_le_mul_left (8 * e1.toRat.2) hc0w_sub_ax2
    calc
      8 * (e1.toRat.1.natAbs * x2.toRat.2 * (c0w.toRat.2 * ax2.toRat.2)) =
          e1.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2) * (8 * x2.toRat.2) := by ac_rfl
      _ ≤ _ := h1
      _ = 8 * (e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
            (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs * x2.toRat.2 +
          8 * e1.toRat.2 * ((c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs * x2.toRat.2) := by grind
      _ ≤ 5 * x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2 * e1.toRat.2) +
          8 * e1.toRat.2 * (17 * x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2)) := Nat.add_le_add he1_err.2 h2
      _ = 141 * (x2.toRat.1.natAbs * e1.toRat.2 * (c0w.toRat.2 * ax2.toRat.2)) := by grind
      _ ≤ 144 * (x2.toRat.1.natAbs * e1.toRat.2 * (c0w.toRat.2 * ax2.toRat.2)) :=
        Nat.mul_le_mul_right _ (by decide)
      _ = 8 * (18 * x2.toRat.1.natAbs * e1.toRat.2 * (c0w.toRat.2 * ax2.toRat.2)) := by grind
  -- `e2 = sub e1 ax2lo`: `|e1 - ax2lo| ≤ 19 * x2`
  have hax2lo_abs : ax2lo.toRat.1.natAbs * x2.toRat.2 ≤ x2.toRat.1.natAbs * ax2lo.toRat.2 := by
    rw [hax2lo_eq.2]
    have hnn := hax2lo_raw.2.2.1; have hle := hax2lo_raw.2.2.2
    have h1 : (ax2lo_raw.toRat.1.natAbs : Int) = ax2lo_raw.toRat.1 := Int.natAbs_of_nonneg hnn
    apply Int.ofNat_le.mp; simp only [Int.natCast_mul, h1, hx2_nat]; exact hle
  have he1_sub_lo : (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
      19 * x2.toRat.1.natAbs * (e1.toRat.2 * ax2lo.toRat.2) := by
    have htri := Int.natAbs_sub_le (e1.toRat.1 * (ax2lo.toRat.2 : Int)) (ax2lo.toRat.1 * (e1.toRat.2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right x2.toRat.2 htri
    have h2 := Nat.mul_le_mul_left ax2lo.toRat.2 he1_abs
    have h3 := Nat.mul_le_mul_left e1.toRat.2 hax2lo_abs
    calc
      (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
          (e1.toRat.1.natAbs * ax2lo.toRat.2 + ax2lo.toRat.1.natAbs * e1.toRat.2) * x2.toRat.2 := h1
      _ = ax2lo.toRat.2 * (e1.toRat.1.natAbs * x2.toRat.2) + e1.toRat.2 * (ax2lo.toRat.1.natAbs * x2.toRat.2) := by grind
      _ ≤ ax2lo.toRat.2 * (18 * x2.toRat.1.natAbs * e1.toRat.2) + e1.toRat.2 * (x2.toRat.1.natAbs * ax2lo.toRat.2) :=
        Nat.add_le_add h2 h3
      _ = 19 * x2.toRat.1.natAbs * (e1.toRat.2 * ax2lo.toRat.2) := by grind
  let e2 := FP.sub e1 ax2lo
  have hax2lo_d := finite_denominator_positive ax2lo hax2lo_eq.1
  have he2_err := sub32_err_le e1 ax2lo x2 he1_err.1 hax2lo_eq.1 hx2_fin hx2_pos
    (by
      have h16 : 16 * x2.toRat.1.natAbs ≤ x2.toRat.2 := by omega
      have h1 := Nat.mul_le_mul_left 16 he1_sub_lo
      have h2 := Nat.mul_le_mul_right (19 * (e1.toRat.2 * ax2lo.toRat.2)) h16
      have h3 : (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)).natAbs *
          (16 * x2.toRat.2) < (e1.toRat.2 * ax2lo.toRat.2 * 15) * (16 * x2.toRat.2) := by
        have hpos : 0 < e1.toRat.2 * ax2lo.toRat.2 * x2.toRat.2 := Nat.mul_pos (Nat.mul_pos he1_d hax2lo_d) hx2_d
        calc
          _ = 16 * ((e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)).natAbs * x2.toRat.2) := by ac_rfl
          _ ≤ 16 * (19 * x2.toRat.1.natAbs * (e1.toRat.2 * ax2lo.toRat.2)) := h1
          _ = (16 * x2.toRat.1.natAbs) * (19 * (e1.toRat.2 * ax2lo.toRat.2)) := by ac_rfl
          _ ≤ x2.toRat.2 * (19 * (e1.toRat.2 * ax2lo.toRat.2)) := h2
          _ = 19 * (e1.toRat.2 * ax2lo.toRat.2 * x2.toRat.2) := by ac_rfl
          _ < 240 * (e1.toRat.2 * ax2lo.toRat.2 * x2.toRat.2) := by omega
          _ = (e1.toRat.2 * ax2lo.toRat.2 * 15) * (16 * x2.toRat.2) := by grind
      exact Nat.lt_of_mul_lt_mul_right h3)
    (Nat.le_trans he1_sub_lo
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 19 ≤ 2 ^ 20))))
  have he2_d := finite_denominator_positive e2 he2_err.1
  -- Step 6: Upper bound `x2 * rk + e2 ≤ 1 - w = K / 2^24` AND lower bound `x2 * rk + e2 ≥ -1/2`!
  -- First show `e2 ≤ c0w - ax2 + (5/4) * x2` (since `e1 ≤ c0w - ax2 + (5/8) * x2`, `ax2lo ≥ 0`, `e2 ≤ e1 + (5/8) * x2`),
  -- and `ax2 ≥ 4 * x2`, `x2 * rk ≤ (5/16) * x2`, so `x2 * rk + e2 ≤ c0w - (4 - 5/4 - 5/16) * x2 < c0w = K / 2^24`!
  -- Also lower bound `e2 ≥ -12/32`: `c0w ≥ 0`, `ax2 ≤ 11/32`, `ax2lo ≤ 1/16 = 2/32`, error `5/4 * x2 ≤ 5/64`,
  -- so `e2 ≥ -11/32 - 2/32 - 5/64 = -31/64 > -1/2`!
  have he1_upper : 8 * (e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
      (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)) *
      (x2.toRat.2 : Int) ≤ 5 * x2.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int) * (e1.toRat.2 : Int)) := by
    have hI := Int.ofNat_le.mpr he1_err.2
    simp only [Int.natCast_mul, hx2_nat] at hI
    have h1 : e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
        (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int) ≤
        ((e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs : Int) := by
      simp only [Int.natCast_mul]; omega
    have h2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 8))
      (Int.natCast_nonneg x2.toRat.2)
    exact Int.le_trans h2 hI
  have he1_lower : -(5 * x2.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int) * (e1.toRat.2 : Int))) ≤
      8 * (e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
        (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)) *
        (x2.toRat.2 : Int) := by
    have hI := Int.ofNat_le.mpr he1_err.2
    simp only [Int.natCast_mul, hx2_nat] at hI
    have h1 : -((e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs : Int) ≤
        e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
        (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int) := by
      simp only [Int.natCast_mul]; omega
    have h2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 8))
      (Int.natCast_nonneg x2.toRat.2)
    rw [Int.mul_neg, Int.neg_mul] at h2
    exact Int.le_trans (Int.neg_le_neg hI) h2
  have he2_upper : 8 * (e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
      (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)) *
      (x2.toRat.2 : Int) ≤ 5 * x2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)) := by
    have hI := Int.ofNat_le.mpr he2_err.2
    simp only [Int.natCast_mul, hx2_nat] at hI
    have h1 : e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
        (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int) ≤
        ((e2.toRat.1 * ((e1.toRat.2 * ax2lo.toRat.2 : Nat) : Int) -
          (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)).natAbs : Int) := by
      simp only [Int.natCast_mul]; omega
    have h2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 8))
      (Int.natCast_nonneg x2.toRat.2)
    exact Int.le_trans h2 hI
  have he2_lower : -(5 * x2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int))) ≤
      8 * (e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
        (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)) *
        (x2.toRat.2 : Int) := by
    have hI := Int.ofNat_le.mpr he2_err.2
    simp only [Int.natCast_mul, hx2_nat] at hI
    have h1 : -((e2.toRat.1 * ((e1.toRat.2 * ax2lo.toRat.2 : Nat) : Int) -
          (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)).natAbs : Int) ≤
        e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
        (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int) := by
      simp only [Int.natCast_mul]; omega
    have h2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 8))
      (Int.natCast_nonneg x2.toRat.2)
    rw [Int.mul_neg, Int.neg_mul] at h2
    exact Int.le_trans (Int.neg_le_neg hI) h2
  -- Cleanly combine into `e2 ≤ c0w - (11/4) * x2` and `-(31/64) ≤ e2`:
  have he2_vs_c0w : 4 * (e2.toRat.1 * (c0w.toRat.2 : Int) - c0w.toRat.1 * (e2.toRat.2 : Int)) * (x2.toRat.2 : Int) ≤
      -(11 * x2.toRat.1 * ((c0w.toRat.2 : Int) * (e2.toRat.2 : Int))) := by
    -- Clear positive factor `2 * ax2.den * e1.den * ax2lo.den`:
    let F : Int := 2 * ((ax2.toRat.2 : Int) * (e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int))
    have hF : 0 < F := Int.mul_pos (by decide)
      (Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr hax2_d) (Int.natCast_pos.mpr he1_d))
        (Int.natCast_pos.mpr hax2lo_d))
    apply Int.le_of_mul_le_mul_right _ hF
    have h1 := Int.mul_le_mul_of_nonneg_right he2_upper
      (Int.mul_nonneg (Int.natCast_nonneg c0w.toRat.2) (Int.natCast_nonneg ax2.toRat.2))
    have h2 := Int.mul_le_mul_of_nonneg_right he1_upper
      (Int.mul_nonneg (Int.natCast_nonneg e2.toRat.2) (Int.natCast_nonneg ax2lo.toRat.2))
    have hax_lo : 0 ≤ ax2lo.toRat.1 := by rw [hax2lo_eq.2]; exact hax2lo_raw.2.2.1
    have h3 : 0 ≤ 8 * ax2lo.toRat.1 * ((e1.toRat.2 : Int) * (e2.toRat.2 : Int) *
        (x2.toRat.2 : Int) * (c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) hax_lo)
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _)
          (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
    have h4 := Int.mul_le_mul_of_nonneg_right hax2.2.2.1
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 8)
        (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg c0w.toRat.2) (Int.natCast_nonneg e1.toRat.2))
          (Int.mul_nonneg (Int.natCast_nonneg ax2lo.toRat.2) (Int.natCast_nonneg e2.toRat.2))))
    -- Pure linear combination of `h1`, `h2`, `h3`, `h4`:
    have hlhs : 4 * (e2.toRat.1 * (c0w.toRat.2 : Int) - c0w.toRat.1 * (e2.toRat.2 : Int)) *
        (x2.toRat.2 : Int) * F =
        8 * (e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
          (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)) *
          (x2.toRat.2 : Int) * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) +
        8 * (e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)) *
          (x2.toRat.2 : Int) * ((e2.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
        8 * ax2lo.toRat.1 * ((e1.toRat.2 : Int) * (e2.toRat.2 : Int) *
          (x2.toRat.2 : Int) * (c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
        (ax2.toRat.1 * (x2.toRat.2 : Int)) * (8 * (((c0w.toRat.2 : Int) * (e1.toRat.2 : Int)) *
          ((ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)))) := by
      dsimp only [F]; grind
    have hrhs : -(11 * x2.toRat.1 * ((c0w.toRat.2 : Int) * (e2.toRat.2 : Int))) * F =
        5 * x2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)) *
          ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) +
        5 * x2.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int) * (e1.toRat.2 : Int)) *
          ((e2.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
        (4 * x2.toRat.1 * (ax2.toRat.2 : Int)) * (8 * (((c0w.toRat.2 : Int) * (e1.toRat.2 : Int)) *
          ((ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)))) := by
      dsimp only [F]; grind
    rw [hlhs, hrhs]
    omega
  have he2_ge_neg_half : -(e2.toRat.2 : Int) < 2 * e2.toRat.1 := by
    -- Clear `64 * x2.den * c0w.den * ax2.den * e1.den * ax2lo.den` (actually `8 * ...` suffices, check `-31/64 > -32/64`):
    let G : Int := 8 * ((x2.toRat.2 : Int) * (c0w.toRat.2 : Int) * (ax2.toRat.2 : Int) *
      (e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int))
    have hG : 0 < G := Int.mul_pos (by decide)
      (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr hx2_d)
        (Int.natCast_pos.mpr hc0w_d)) (Int.natCast_pos.mpr hax2_d)) (Int.natCast_pos.mpr he1_d))
        (Int.natCast_pos.mpr hax2lo_d))
    have hc0w_nn : 0 ≤ c0w.toRat.1 := by
      have := hc0w_eq
      have hKnn : (0 : Int) ≤ (K : Int) * (c0w.toRat.2 : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      omega
    have h1 := Int.mul_le_mul_of_nonneg_right he2_lower
      (Int.mul_nonneg (Int.natCast_nonneg c0w.toRat.2) (Int.natCast_nonneg ax2.toRat.2))
    have h2 := Int.mul_le_mul_of_nonneg_right he1_lower
      (Int.mul_nonneg (Int.natCast_nonneg e2.toRat.2) (Int.natCast_nonneg ax2lo.toRat.2))
    -- `8 * e2 ≥ 8 * (c0w - ax2 - ax2lo) - 10 * x2 ≥ -8 * (11/32) - 8 * (1/16) - 10 * (1/16) = -31/8 > -4`!
    have hax2_bound := Int.mul_le_mul_of_nonneg_right hax2_11_32
      (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg x2.toRat.2) (Int.natCast_nonneg c0w.toRat.2))
        (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg e1.toRat.2) (Int.natCast_nonneg ax2lo.toRat.2))
          (Int.natCast_nonneg e2.toRat.2)))
    have hax2lo_bound : 16 * ax2lo.toRat.1 ≤ (ax2lo.toRat.2 : Int) := by
      rw [hax2lo_eq.2]
      apply Int.le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hx2_d)
      have hA := Int.mul_le_mul_of_nonneg_left hax2lo_raw.2.2.2 (by decide : (0 : Int) ≤ 16)
      have hB := Int.mul_le_mul_of_nonneg_right hx2_16 (Int.natCast_nonneg ax2lo_raw.toRat.2)
      calc
        16 * ax2lo_raw.toRat.1 * (x2.toRat.2 : Int) = 16 * (ax2lo_raw.toRat.1 * (x2.toRat.2 : Int)) := by ac_rfl
        _ ≤ 16 * (x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) := hA
        _ = (16 * x2.toRat.1) * (ax2lo_raw.toRat.2 : Int) := by ac_rfl
        _ ≤ (x2.toRat.2 : Int) * (ax2lo_raw.toRat.2 : Int) := hB
        _ = (ax2lo_raw.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
    have hlo_b := Int.mul_le_mul_of_nonneg_right hax2lo_bound
      (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg x2.toRat.2) (Int.natCast_nonneg c0w.toRat.2))
        (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg ax2.toRat.2) (Int.natCast_nonneg e1.toRat.2))
          (Int.natCast_nonneg e2.toRat.2)))
    have hx2_b := Int.mul_le_mul_of_nonneg_right hx2_16
      (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg c0w.toRat.2) (Int.natCast_nonneg ax2.toRat.2))
        (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg e1.toRat.2) (Int.natCast_nonneg ax2lo.toRat.2))
          (Int.natCast_nonneg e2.toRat.2)))
    have hc0w_b : 0 ≤ c0w.toRat.1 * ((x2.toRat.2 : Int) * (ax2.toRat.2 : Int) *
        (e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)) :=
      Int.mul_nonneg hc0w_nn
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _)
          (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
    have hGe2 : 0 < (e2.toRat.2 : Int) * G := Int.mul_pos (Int.natCast_pos.mpr he2_d) hG
    have hstrict : (-(e2.toRat.2 : Int)) * (4 * G) < (2 * e2.toRat.1) * (4 * G) := by
      let Q : Int := (x2.toRat.2 : Int) * (((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) *
        (((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) * (e2.toRat.2 : Int)))
      have hQpos : 0 < Q := by
        have hGeq : (e2.toRat.2 : Int) * G = 8 * Q := by dsimp only [G, Q]; grind
        omega
      have h1' := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 8)
      have h2' := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 8)
      simp only [Int.mul_neg, Int.neg_mul] at h1' h2'
      have hid : 2 * e2.toRat.1 * (4 * G) =
          8 * (8 * (e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
            (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)) *
            (x2.toRat.2 : Int) * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int))) +
          8 * (8 * (e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
            (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)) *
            (x2.toRat.2 : Int) * ((e2.toRat.2 : Int) * (ax2lo.toRat.2 : Int))) +
          64 * (c0w.toRat.1 * ((x2.toRat.2 : Int) * (ax2.toRat.2 : Int) *
            (e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int))) -
          2 * ((32 * ax2.toRat.1) * (((x2.toRat.2 : Int) * (c0w.toRat.2 : Int)) *
            (((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) * (e2.toRat.2 : Int)))) -
          4 * ((16 * ax2lo.toRat.1) * (((x2.toRat.2 : Int) * (c0w.toRat.2 : Int)) *
            (((ax2.toRat.2 : Int) * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)))) := by
        dsimp only [G]; grind
      have htermX : 8 * (5 * x2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)) *
            ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int))) +
          8 * (5 * x2.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int) * (e1.toRat.2 : Int)) *
            ((e2.toRat.2 : Int) * (ax2lo.toRat.2 : Int))) =
          5 * ((16 * x2.toRat.1) * (((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) *
            (((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) * (e2.toRat.2 : Int)))) := by grind
      have hA : (11 * (ax2.toRat.2 : Int)) * (((x2.toRat.2 : Int) * (c0w.toRat.2 : Int)) *
            (((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) * (e2.toRat.2 : Int))) = 11 * Q := by
        dsimp only [Q]; grind
      have hB : (ax2lo.toRat.2 : Int) * (((x2.toRat.2 : Int) * (c0w.toRat.2 : Int)) *
            (((ax2.toRat.2 : Int) * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int))) = Q := by
        dsimp only [Q]; grind
      have hC : -(e2.toRat.2 : Int) * (4 * G) = -(32 * Q) := by dsimp only [G, Q]; grind
      have hx2_b' : (16 * x2.toRat.1) * (((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) *
          (((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) * (e2.toRat.2 : Int))) ≤ Q := hx2_b
      rw [hid, hC]; rw [hA] at hax2_bound; rw [hB] at hlo_b
      omega
    by_cases hle : 2 * e2.toRat.1 ≤ -(e2.toRat.2 : Int)
    · have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Int.mul_pos (by decide : (0 : Int) < 4) hG)); omega
    · omega
  -- Step 7: `t = muladd x2 rk e2`: show `t ≤ K / 2^24` AND `t ≥ -1/2` (in fact `-5/8 < t`), so `0 < w + t ≤ 1`!
  let t := FP.muladd x2 rk e2
  obtain ⟨st, hst⟩ := fma_eq_roundRat_narrow .f32 (by decide) x2 rk e2 hx2_fin hrk.1 he2_err.1
  let nt := x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) + e2.toRat.1 * ((x2.toRat.2 * rk.toRat.2 : Nat) : Int)
  let dt := x2.toRat.2 * rk.toRat.2 * e2.toRat.2
  have hdt : 0 < dt := Nat.mul_pos (Nat.mul_pos hx2_d (finite_denominator_positive rk hrk.1)) he2_d
  have hnt_le_K : (2 ^ 24 : Nat) * nt ≤ (K : Int) * (dt : Int) := by
    -- `x2 * rk ≤ (5/16) * x2`, `e2 ≤ c0w - (11/4) * x2`, so `x2 * rk + e2 ≤ c0w = K / 2^24`!
    apply Int.le_of_mul_le_mul_right _ (Int.mul_pos (by decide : (0 : Int) < 16) (Int.natCast_pos.mpr hc0w_d))
    have h1 := Int.mul_le_mul_of_nonneg_right hrk.2.2
      (Int.mul_nonneg hx2_nn (Int.mul_nonneg (Int.natCast_nonneg e2.toRat.2) (Int.natCast_nonneg c0w.toRat.2)))
    have h2 := Int.mul_le_mul_of_nonneg_right hx2_16
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 5) hx2_nn)
        (Int.mul_nonneg (Int.natCast_nonneg rk.toRat.2)
          (Int.mul_nonneg (Int.natCast_nonneg e2.toRat.2) (Int.natCast_nonneg c0w.toRat.2))))
    have h3 := Int.mul_le_mul_of_nonneg_right he2_vs_c0w
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) (Int.natCast_nonneg rk.toRat.2))
    have hcomb : 16 * (nt * (c0w.toRat.2 : Int)) ≤ 16 * (c0w.toRat.1 * (dt : Int)) := by
      let P : Int := x2.toRat.1 * ((x2.toRat.2 : Int) * (rk.toRat.2 : Int) * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int))
      have hPnn : 0 ≤ P :=
        Int.mul_nonneg hx2_nn
          (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
            (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
      have hxr : 16 * (x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) * (x2.toRat.2 : Int) ≤
          5 * P := by
        have h1' : 16 * (x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) * (x2.toRat.2 : Int) ≤
            5 * (16 * x2.toRat.1) * x2.toRat.1 * ((rk.toRat.2 : Int) * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) := by
          have := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 16)
          have hL : 16 * (rk.toRat.1 * (x2.toRat.2 : Int) * (x2.toRat.1 * ((e2.toRat.2 : Int) * (c0w.toRat.2 : Int)))) =
              16 * (x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) * (x2.toRat.2 : Int) := by grind
          have hR : 16 * (5 * x2.toRat.1 * (rk.toRat.2 : Int) * (x2.toRat.1 * ((e2.toRat.2 : Int) * (c0w.toRat.2 : Int)))) =
              5 * (16 * x2.toRat.1) * x2.toRat.1 * ((rk.toRat.2 : Int) * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) := by grind
          rw [hL, hR] at this; exact this
        have h2' : 5 * (16 * x2.toRat.1) * x2.toRat.1 * ((rk.toRat.2 : Int) * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) ≤
            5 * P := by
          have hL : (16 * x2.toRat.1) * (5 * x2.toRat.1 * ((rk.toRat.2 : Int) * ((e2.toRat.2 : Int) * (c0w.toRat.2 : Int)))) =
              5 * (16 * x2.toRat.1) * x2.toRat.1 * ((rk.toRat.2 : Int) * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) := by grind
          have hR : (x2.toRat.2 : Int) * (5 * x2.toRat.1 * ((rk.toRat.2 : Int) * ((e2.toRat.2 : Int) * (c0w.toRat.2 : Int)))) =
              5 * P := by dsimp only [P]; grind
          rw [hL, hR] at h2; exact h2
        exact Int.le_trans h1' h2'
      apply Int.le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hx2_d)
      have hdiff : 16 * (nt * (c0w.toRat.2 : Int)) * (x2.toRat.2 : Int) -
          16 * (c0w.toRat.1 * (dt : Int)) * (x2.toRat.2 : Int) =
          16 * (x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) * (x2.toRat.2 : Int) +
          (4 * (e2.toRat.1 * (c0w.toRat.2 : Int) - c0w.toRat.1 * (e2.toRat.2 : Int)) * (x2.toRat.2 : Int)) *
            (4 * (rk.toRat.2 : Int)) * (x2.toRat.2 : Int) := by
        dsimp only [nt, dt]; simp only [Int.natCast_mul]; grind
      have h3' := Int.mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg x2.toRat.2)
      have hR3 : -(11 * x2.toRat.1 * ((c0w.toRat.2 : Int) * (e2.toRat.2 : Int))) * (4 * (rk.toRat.2 : Int)) *
          (x2.toRat.2 : Int) = -(44 * P) := by dsimp only [P]; grind
      rw [hR3] at h3'
      omega
    have h4 := Int.mul_le_mul_of_nonneg_left hcomb (by decide : (0 : Int) ≤ (2 ^ 24 : Nat))
    calc
      (2 ^ 24 : Nat) * nt * (16 * (c0w.toRat.2 : Int)) =
          (2 ^ 24 : Nat) * (16 * (nt * (c0w.toRat.2 : Int))) := by grind
      _ ≤ (2 ^ 24 : Nat) * (16 * (c0w.toRat.1 * (dt : Int))) := h4
      _ = 16 * (((2 ^ 24 : Nat) * c0w.toRat.1) * (dt : Int)) := by grind
      _ = 16 * (((K : Int) * (c0w.toRat.2 : Int)) * (dt : Int)) := by rw [hc0w_eq]
      _ = (K : Int) * (dt : Int) * (16 * (c0w.toRat.2 : Int)) := by grind
  have hnt_gt_neg_half : -(dt : Int) < 2 * nt := by
    have hprod_nn : 0 ≤ x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) :=
      Int.mul_nonneg (Int.mul_nonneg hx2_nn hrk.2.1) (Int.natCast_nonneg _)
    have h1 := Int.mul_lt_mul_of_pos_right he2_ge_neg_half
      (Int.natCast_pos.mpr (Nat.mul_pos hx2_d (finite_denominator_positive rk hrk.1)))
    dsimp only [nt, dt]
    simp only [Int.natCast_mul] at h1 ⊢
    have hL : -(e2.toRat.2 : Int) * ((x2.toRat.2 : Int) * (rk.toRat.2 : Int)) =
        -((x2.toRat.2 : Int) * (rk.toRat.2 : Int) * (e2.toRat.2 : Int)) := by grind
    have hR : 2 * e2.toRat.1 * ((x2.toRat.2 : Int) * (rk.toRat.2 : Int)) =
        2 * (e2.toRat.1 * ((x2.toRat.2 : Int) * (rk.toRat.2 : Int))) := by grind
    rw [hL, hR] at h1
    omega
  have hnt_cap : nt.natAbs < dt * 16 := by
    have hK_half : (K : Int) ≤ (2 ^ 23 : Nat) := Int.ofNat_le.mpr hK_le
    have hU : 2 * nt ≤ (dt : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hK_half (Int.natCast_nonneg dt)
      have h24 : ((2 ^ 24 : Nat) : Int) = (2 ^ 23 : Nat) * 2 := by decide
      rw [h24, Int.mul_assoc] at hnt_le_K
      exact Int.le_of_mul_le_mul_left (Int.le_trans hnt_le_K h1) (by decide : (0 : Int) < (2 ^ 23 : Nat))
    omega
  have ht_le_K := roundRat_le_dyadic_half .f32 nt dt st K hdt hK_le hnt_cap hnt_le_K
  rw [← hst] at ht_le_K
  change t.isfinite = true ∧ (2 ^ 24 : Nat) * t.toRat.1 ≤ (K : Int) * (t.toRat.2 : Int) at ht_le_K
  -- Lower bound `t ≥ -1/2` (using `roundRat_abs_le_pow_neg` with `p = 1` on `|nt| ≤ dt / 2`!):
  have ht_abs_half : 2 * t.toRat.1.natAbs ≤ t.toRat.2 := by
    have hK_half : (K : Int) ≤ (2 ^ 23 : Nat) := Int.ofNat_le.mpr hK_le
    have hU : 2 * nt ≤ (dt : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hK_half (Int.natCast_nonneg dt)
      have h24 : ((2 ^ 24 : Nat) : Int) = (2 ^ 23 : Nat) * 2 := by decide
      rw [h24, Int.mul_assoc] at hnt_le_K
      exact Int.le_of_mul_le_mul_left (Int.le_trans hnt_le_K h1) (by decide : (0 : Int) < (2 ^ 23 : Nat))
    have habs : 2 ^ 1 * nt.natAbs ≤ dt := by omega
    have h := (roundRat_abs_le_pow_neg .f32 nt dt st 1 hdt (by decide) habs).2
    rw [← hst] at h
    simpa using h
  -- Step 8: `0 < w + t ≤ 1` (since `w ≥ 5/8`, `t ≥ -1/2`, and `t ≤ K/2^24 = 1 - w`)!
  have hwt_pos : 0 < w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int) := by
    have ht_lo : -(t.toRat.2 : Int) ≤ 2 * t.toRat.1 := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right hw_bounds.2.1 (Int.natCast_nonneg t.toRat.2)
    have h1' : 5 * ((w.toRat.2 : Int) * (t.toRat.2 : Int)) ≤ 8 * w.toRat.1 * (t.toRat.2 : Int) := by
      rw [← Int.mul_assoc]; exact h1
    have h2 := Int.mul_le_mul_of_nonneg_right ht_lo (Int.natCast_nonneg w.toRat.2)
    have hpos : (0 : Int) < (w.toRat.2 : Int) * (t.toRat.2 : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr (finite_denominator_positive w hw_bounds.1))
        (Int.natCast_pos.mpr (finite_denominator_positive t ht_le_K.1))
    have hmul : (w.toRat.2 : Int) * (t.toRat.2 : Int) ≤
        8 * (w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int)) := by
      have hA : 8 * (w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int)) =
          8 * w.toRat.1 * (t.toRat.2 : Int) + 4 * (2 * t.toRat.1 * (w.toRat.2 : Int)) := by grind
      have hB : 4 * (-(t.toRat.2 : Int) * (w.toRat.2 : Int)) = -(4 * ((w.toRat.2 : Int) * (t.toRat.2 : Int))) := by grind
      have h2' := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 4)
      rw [hB] at h2'
      rw [hA]; omega
    omega
  have hwt_le1 : w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int) ≤
      ((w.toRat.2 * t.toRat.2 : Nat) : Int) := by
    apply Int.le_of_mul_le_mul_left _ (by decide : (0 : Int) < (2 ^ 24 : Nat))
    have h1 := Int.mul_le_mul_of_nonneg_right ht_le_K.2 (Int.natCast_nonneg w.toRat.2)
    have h2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_eq hK_eq.symm) (Int.natCast_nonneg t.toRat.2)
    simp only [Int.natCast_mul]
    have hL : (2 ^ 24 : Nat) * (w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int)) =
        (2 ^ 24 : Nat) * w.toRat.1 * (t.toRat.2 : Int) + ((2 ^ 24 : Nat) * t.toRat.1) * (w.toRat.2 : Int) := by grind
    have hR : (2 ^ 24 : Nat) * ((w.toRat.2 : Int) * (t.toRat.2 : Int)) =
        (2 ^ 24 : Nat) * w.toRat.1 * (t.toRat.2 : Int) +
        ((2 ^ 24 : Nat) * ((w.toRat.2 : Int) - w.toRat.1)) * (t.toRat.2 : Int) := by grind
    have hM : (K : Int) * (t.toRat.2 : Int) * (w.toRat.2 : Int) =
        (K : Int) * (w.toRat.2 : Int) * (t.toRat.2 : Int) := by grind
    rw [hL, hR]; rw [hM] at h1
    omega
  -- Wire back to `cospiKernelSch cospiPoly32 r`:
  have hfinal := add_in_unit .f32 w t hw_bounds.1 ht_le_K.1 hwt_pos hwt_le1
  change (JuliaLean.base.special.trig.cospiKernelSch JuliaLean.MathCov.C.cospiPoly32 r).isfinite = true ∧
    (JuliaLean.base.special.trig.cospiKernelSch JuliaLean.MathCov.C.cospiPoly32 r).toRat.1.natAbs ≤
      (JuliaLean.base.special.trig.cospiKernelSch JuliaLean.MathCov.C.cospiPoly32 r).toRat.2
  unfold JuliaLean.base.special.trig.cospiKernelSch
  dsimp only
  rw [hc0_eq]
  exact hfinal

private theorem cospi64_unit (r : FV .f64) (hr : r.isfinite = true)
    (hb : 4 * r.toRat.1.natAbs ≤ r.toRat.2) :
    let c := JuliaLean.base.special.trig.cospiKernel .f64 r
    c.isfinite = true ∧ c.toRat.1.natAbs ≤ c.toRat.2 := by
  let x2 := FP.mul r r
  have hx2_all := sq_bound_f64 r hr hb
  have hx2_fin : x2.isfinite = true := hx2_all.1
  have hx2_s : x2.signbit = false := hx2_all.2.1
  have hx2_nn : 0 ≤ x2.toRat.1 := hx2_all.2.2.1
  have hx2_16 : 16 * x2.toRat.1 ≤ (x2.toRat.2 : Int) := hx2_all.2.2.2.1
  have hx2 : Box64_3 0 140737488355328 x2 := hx2_all.2.2.2.2
  have h0 : Box64_3 (-233210050998) (-233210050997) (FP.lit .f64 0xbf1b26337cdaa924) := by decide
  have h1 := box64_3_fma 140737488355328 (-233210050998) (-233210050997)
    4344770294614 4344770294615 (-32821396836676474025017344) 0
    4330194666425 4344770294616 x2 _ (FP.lit .f64 0x3f5f9cc3eb9ab614) hx2 h0 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := box64_3_fma 140737488355328 4330194666425 4344770294616
    (-58111940323750) (-58111940323749) 0 611472058745094303853314048
    (-58111940323751) (-57840392180334) x2 _ (FP.lit .f64 0xbf9a6d1ec7b4d288) hx2 h1 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := box64_3_fma 140737488355328 (-58111940323751) (-57840392180334)
    529917469221853 529917469221854 (-8178528524619422008845795328) 0
    526285472951617 529917469221855 x2 _ (FP.lit .f64 0x3fce1f5068363dd1) hx2 h2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := box64_3_fma 140737488355328 526285472951617 529917469221855
    (-3006744454121770) (-3006744454121770) 0 74579253653895701903903293440
    (-3006744454121771) (-2973624612295403) x2 _ (FP.lit .f64 0xbff55d3c7e3c9254) hx2 h3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 := box64_3_fma 140737488355328 (-3006744454121771) (-2973624612295403)
    9139407210067292 9139407210067292 (-423161662599409790045428645888) 0
    8951485681684680 9139407210067293 x2 _ (FP.lit .f64 0x40103c1f081b5aae) hx2 h4 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let hpoly : FV .f64 := JuliaLean.base.special.trig.horner x2 (JuliaLean.MathCov.C.cospiPoly64.drop 3)
  have hhpoly : Box64_3 8951485681684680 9139407210067293 hpoly := h5
  by_cases hx2z : x2.toRat.1 = 0
  · have hx2_eq : x2 = Fl.zero false := by
      have h := RoundTrip.roundRat_toRat .f64 x2 hx2_fin
      rw [hx2_s, hx2z] at h
      have hd0 : x2.toRat.2 ≠ 0 := Nat.ne_of_gt (finite_denominator_positive x2 hx2_fin)
      simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true] at h
      exact h.symm
    have hmul_z (y : FV .f64) (hy : y.isfinite = true) :
        FP.mul y (Fl.zero false) = Fl.zero y.signbit := by
      rw [f64_mul_raw y (Fl.zero false) hy (zero_finite .f64 false)]
      have hzr : (Fl.zero false : FV .f64).toRat.1 = 0 ∧ 0 < (Fl.zero false : FV .f64).toRat.2 := by decide
      have hzs : (Fl.zero false : FV .f64).signbit = false := by decide
      rw [hzr.1, hzs]
      have hd0 : y.toRat.2 * (Fl.zero false : FV .f64).toRat.2 ≠ 0 :=
        Nat.ne_of_gt (Nat.mul_pos (finite_denominator_positive y hy) hzr.2)
      simp only [Int.mul_zero, Float.F64.roundRat, beq_iff_eq, hd0, ite_false, ite_true,
        Bool.bne_false, Binary64Rounding.ofF64_zero]
    have hpoly_s : hpoly.signbit = false := by
      cases hs : hpoly.signbit
      · rfl
      · have hn := (finite_numerator_sign hpoly hhpoly.1).2 hs
        have hL := hhpoly.2.1
        have hd : (0 : Int) < hpoly.toRat.2 := Int.natCast_pos.mpr (finite_denominator_positive hpoly hhpoly.1)
        have := Int.mul_pos (by decide : (0 : Int) < 8951485681684680) hd
        omega
    have hr_z : FP.mul hpoly x2 = Fl.zero false := by rw [hx2_eq, hmul_z hpoly hhpoly.1, hpoly_s]
    have hc2_z : FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 1)) x2 =
        Fl.zero false := by rw [hx2_eq]; decide
    have hc2lo_z : FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 2)) x2 =
        Fl.zero false := by rw [hx2_eq]; decide
    have hker_eq : JuliaLean.base.special.trig.cospiKernel .f64 r =
        FP.add (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 0) (Fl.zero false))
          (FP.muladd (Fl.zero false) (Fl.zero false)
            (FP.sub (FP.sub (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 0)
              (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 0) (Fl.zero false)))
              (Fl.zero false))
            (FP.add (Fl.zero false) (FP.add (Fl.zero false) (FP.neg (Fl.zero false)))))) := by
      change JuliaLean.base.special.trig.cospiKernelSch JuliaLean.MathCov.C.cospiPoly64 r = _
      unfold JuliaLean.base.special.trig.cospiKernelSch
      dsimp only
      change FP.add (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 0)
          (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 1)) x2))
        (FP.muladd x2 (FP.mul hpoly x2)
          (FP.sub (FP.sub (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 0)
            (FP.sub (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 0)
              (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 1)) x2)))
            (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 1)) x2))
          (FP.add (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 2)) x2)
            (FP.add (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 1)) x2)
              (FP.neg (FP.mul (FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 1)) x2)))))) = _
      rw [hr_z, hc2_z, hc2lo_z, hx2_eq]
    dsimp only
    rw [hker_eq]
    decide
  -- Case 2: `0 < x2.toRat.1`! Single rounding everywhere in `Float64` (`error ≤ (1/2) * x2`)!
  have hx2_pos : 0 < x2.toRat.1 := by omega
  have hx2_nat : (x2.toRat.1.natAbs : Int) = x2.toRat.1 := Int.natAbs_of_nonneg hx2_nn
  have hx2_d := finite_denominator_positive x2 hx2_fin
  have hx2_min : x2.toRat.2 ≤ x2.toRat.1.natAbs * 2 ^ 1074 :=
    finite_pos_ge_min_subnormal .f64 x2 hx2_fin hx2_pos
  -- Step 1: `rk = mul hpoly x2`: `0 ≤ rk ≤ 5 * x2`
  let rk := FP.mul hpoly x2
  have hh_bounds : 0 ≤ hpoly.toRat.1 ∧ 2 * hpoly.toRat.1 ≤ 9 * (hpoly.toRat.2 : Int) := by
    have hL := hhpoly.2.1; have hU := hhpoly.2.2
    have hd : (0 : Int) ≤ hpoly.toRat.2 := Int.natCast_nonneg _
    have h1 := Int.mul_nonneg (by decide : (0 : Int) ≤ 8951485681684680) hd
    have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (2 * 9139407210067293 : Int) ≤ 9 * 2251799813685248) hd
    omega
  have hrk : rk.isfinite = true ∧ 0 ≤ rk.toRat.1 ∧
      rk.toRat.1 * (x2.toRat.2 : Int) ≤ 5 * x2.toRat.1 * (rk.toRat.2 : Int) := by
    have hmul := f64_mul_raw hpoly x2 hhpoly.1 hx2_fin
    have hhd := finite_denominator_positive hpoly hhpoly.1
    have hprod_nn : 0 ≤ hpoly.toRat.1 * x2.toRat.1 := Int.mul_nonneg hh_bounds.1 hx2_nn
    have hprod_le : 2 * (hpoly.toRat.1 * x2.toRat.1) ≤ 9 * x2.toRat.1 * (hpoly.toRat.2 : Int) := by
      have h := Int.mul_le_mul_of_nonneg_right hh_bounds.2 hx2_nn
      calc
        2 * (hpoly.toRat.1 * x2.toRat.1) = (2 * hpoly.toRat.1) * x2.toRat.1 := by ac_rfl
        _ ≤ (9 * (hpoly.toRat.2 : Int)) * x2.toRat.1 := h
        _ = 9 * x2.toRat.1 * (hpoly.toRat.2 : Int) := by ac_rfl
    have hcap : (hpoly.toRat.1 * x2.toRat.1).natAbs < (hpoly.toRat.2 * x2.toRat.2) * 16 := by
      have h1 : 9 * x2.toRat.1 * (hpoly.toRat.2 : Int) ≤ (x2.toRat.2 : Int) * (hpoly.toRat.2 : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg hpoly.toRat.2)
      have hpos : (0 : Int) < (hpoly.toRat.2 : Int) * (x2.toRat.2 : Int) :=
        Int.mul_pos (Int.natCast_pos.mpr hhd) (Int.natCast_pos.mpr hx2_d)
      have hI : ((hpoly.toRat.1 * x2.toRat.1).natAbs : Int) = hpoly.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      have hcomm : (x2.toRat.2 : Int) * (hpoly.toRat.2 : Int) = (hpoly.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
      apply Int.ofNat_lt.mp
      simp only [Int.natCast_mul, hI]
      omega
    have hrel : (hpoly.toRat.1 * x2.toRat.1).natAbs * x2.toRat.2 ≤
        2 ^ 52 * x2.toRat.1.natAbs * (hpoly.toRat.2 * x2.toRat.2) := by
      have hI : ((hpoly.toRat.1 * x2.toRat.1).natAbs : Int) = hpoly.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul, hI, hx2_nat]
      have h1 : (hpoly.toRat.1 * x2.toRat.1) * (x2.toRat.2 : Int) ≤
          (9 * x2.toRat.1 * (hpoly.toRat.2 : Int)) * (x2.toRat.2 : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (9 : Int) ≤ 2 ^ 52)
        (Int.mul_nonneg hx2_nn (Int.mul_nonneg (Int.natCast_nonneg hpoly.toRat.2) (Int.natCast_nonneg x2.toRat.2)))
      calc
        (hpoly.toRat.1 * x2.toRat.1) * (x2.toRat.2 : Int) ≤ 9 * x2.toRat.1 * (hpoly.toRat.2 : Int) * (x2.toRat.2 : Int) := h1
        _ = 9 * (x2.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int))) := by ac_rfl
        _ ≤ (2 ^ 52 : Nat) * (x2.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int))) := h2
        _ = (2 ^ 52 : Nat) * x2.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
    have herr := raw64_roundRat_err_le_half_unit (hpoly.toRat.1 * x2.toRat.1) (hpoly.toRat.2 * x2.toRat.2)
      (hpoly.signbit != x2.signbit) x2.toRat.1.natAbs x2.toRat.2 (Nat.mul_pos hhd hx2_d) hx2_d
      hcap hx2_min hrel
    rw [← hmul] at herr
    change rk.isfinite = true ∧
      2 * (rk.toRat.1 * ((hpoly.toRat.2 * x2.toRat.2 : Nat) : Int) -
        hpoly.toRat.1 * x2.toRat.1 * (rk.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
        x2.toRat.1.natAbs * (hpoly.toRat.2 * x2.toRat.2 * rk.toRat.2) at herr
    have hnn : 0 ≤ rk.toRat.1 := by
      have hs : rk.signbit = false := by
        rw [f64_eq_roundRat_signbit rk _ _ _ (Nat.mul_pos hhd hx2_d) hmul]
        split
        · have hps : hpoly.signbit = false := by
            cases hs' : hpoly.signbit
            · rfl
            · have := (finite_numerator_sign hpoly hhpoly.1).2 hs'
              have hL := hhpoly.2.1
              have hd := Int.natCast_pos.mpr hhd
              have := Int.mul_pos (by decide : (0 : Int) < 8951485681684680) hd; omega
          rw [hps, hx2_s]; rfl
        · exact decide_eq_false (by omega)
      exact (finite_numerator_sign rk herr.1).1 hs
    refine ⟨herr.1, hnn, ?_⟩
    have herrI := Int.ofNat_le.mpr herr.2
    simp only [Int.natCast_mul, hx2_nat] at herrI
    change 2 * _ * _ ≤ _ at herrI
    have hdiff : rk.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        hpoly.toRat.1 * x2.toRat.1 * (rk.toRat.2 : Int) ≤
        ((rk.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) -
          hpoly.toRat.1 * x2.toRat.1 * (rk.toRat.2 : Int)).natAbs : Int) := by omega
    have hdiff3 := Int.le_trans
      (Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left hdiff (by decide : (0 : Int) ≤ 2)) (Int.natCast_nonneg x2.toRat.2))
      herrI
    have h3 : 2 * (rk.toRat.1 * (x2.toRat.2 : Int)) * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) ≤
        2 * (5 * x2.toRat.1 * (rk.toRat.2 : Int)) * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) := by
      have hp' := Int.mul_le_mul_of_nonneg_right hprod_le
        (Int.mul_nonneg (Int.natCast_nonneg rk.toRat.2) (Int.natCast_nonneg x2.toRat.2))
      have hcomb : 2 * (rk.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) ≤
          2 * (hpoly.toRat.1 * x2.toRat.1 * (rk.toRat.2 : Int)) * (x2.toRat.2 : Int) +
          x2.toRat.1 * (((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) * (rk.toRat.2 : Int)) := by
        simp only [Int.mul_sub, Int.sub_mul] at hdiff3; omega
      calc
        2 * (rk.toRat.1 * (x2.toRat.2 : Int)) * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) =
            2 * (rk.toRat.1 * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) := by ac_rfl
        _ ≤ 2 * (hpoly.toRat.1 * x2.toRat.1 * (rk.toRat.2 : Int)) * (x2.toRat.2 : Int) +
            x2.toRat.1 * (((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) * (rk.toRat.2 : Int)) := hcomb
        _ = 2 * (hpoly.toRat.1 * x2.toRat.1) * ((rk.toRat.2 : Int) * (x2.toRat.2 : Int)) +
            x2.toRat.1 * (((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) * (rk.toRat.2 : Int)) := by ac_rfl
        _ ≤ (9 * x2.toRat.1 * (hpoly.toRat.2 : Int)) * ((rk.toRat.2 : Int) * (x2.toRat.2 : Int)) +
            x2.toRat.1 * (((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) * (rk.toRat.2 : Int)) :=
          Int.add_le_add_right hp' _
        _ = 2 * (5 * x2.toRat.1 * (rk.toRat.2 : Int)) * ((hpoly.toRat.2 : Int) * (x2.toRat.2 : Int)) := by grind
    exact Int.le_of_mul_le_mul_left
      (Int.le_of_mul_le_mul_right h3 (Int.mul_pos (Int.natCast_pos.mpr hhd) (Int.natCast_pos.mpr hx2_d)))
      (by decide : (0 : Int) < 2)
  -- Step 2: `ax2 = mul c2 x2`: `4 * x2 ≤ ax2 ≤ (11/2) * x2`
  let c2 := FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 1)
  have hc2 : c2.isfinite = true ∧ c2.signbit = false ∧
      9 * (c2.toRat.2 : Int) ≤ 2 * c2.toRat.1 ∧ c2.toRat.1 ≤ 5 * (c2.toRat.2 : Int) := by decide
  let ax2 := FP.mul c2 x2
  have hax2 : ax2.isfinite = true ∧ ax2.signbit = false ∧
      4 * x2.toRat.1 * (ax2.toRat.2 : Int) ≤ ax2.toRat.1 * (x2.toRat.2 : Int) ∧
      2 * ax2.toRat.1 * (x2.toRat.2 : Int) ≤ 11 * x2.toRat.1 * (ax2.toRat.2 : Int) := by
    have hmul := f64_mul_raw c2 x2 hc2.1 hx2_fin
    have hc2d := finite_denominator_positive c2 hc2.1
    have hc2_nn : 0 ≤ c2.toRat.1 := by omega
    have hprod_nn : 0 ≤ c2.toRat.1 * x2.toRat.1 := Int.mul_nonneg hc2_nn hx2_nn
    have hprod_lo : 9 * x2.toRat.1 * (c2.toRat.2 : Int) ≤ 2 * (c2.toRat.1 * x2.toRat.1) := by
      have h := Int.mul_le_mul_of_nonneg_right hc2.2.2.1 hx2_nn
      calc
        9 * x2.toRat.1 * (c2.toRat.2 : Int) = (9 * (c2.toRat.2 : Int)) * x2.toRat.1 := by ac_rfl
        _ ≤ (2 * c2.toRat.1) * x2.toRat.1 := h
        _ = 2 * (c2.toRat.1 * x2.toRat.1) := by ac_rfl
    have hprod_hi : c2.toRat.1 * x2.toRat.1 ≤ 5 * x2.toRat.1 * (c2.toRat.2 : Int) := by
      have h := Int.mul_le_mul_of_nonneg_right hc2.2.2.2 hx2_nn
      calc
        c2.toRat.1 * x2.toRat.1 ≤ (5 * (c2.toRat.2 : Int)) * x2.toRat.1 := h
        _ = 5 * x2.toRat.1 * (c2.toRat.2 : Int) := by ac_rfl
    have hcap : (c2.toRat.1 * x2.toRat.1).natAbs < (c2.toRat.2 * x2.toRat.2) * 16 := by
      have h1 : 5 * x2.toRat.1 * (c2.toRat.2 : Int) ≤ (x2.toRat.2 : Int) * (c2.toRat.2 : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg c2.toRat.2)
      have hpos : (0 : Int) < (c2.toRat.2 : Int) * (x2.toRat.2 : Int) :=
        Int.mul_pos (Int.natCast_pos.mpr hc2d) (Int.natCast_pos.mpr hx2_d)
      have hI : ((c2.toRat.1 * x2.toRat.1).natAbs : Int) = c2.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      have hcomm : (x2.toRat.2 : Int) * (c2.toRat.2 : Int) = (c2.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
      apply Int.ofNat_lt.mp
      simp only [Int.natCast_mul, hI]
      omega
    have hrel : (c2.toRat.1 * x2.toRat.1).natAbs * x2.toRat.2 ≤
        2 ^ 52 * x2.toRat.1.natAbs * (c2.toRat.2 * x2.toRat.2) := by
      have hI : ((c2.toRat.1 * x2.toRat.1).natAbs : Int) = c2.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul, hI, hx2_nat]
      have h1 := Int.mul_le_mul_of_nonneg_right hprod_hi (Int.natCast_nonneg x2.toRat.2)
      have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (5 : Int) ≤ 2 ^ 52)
        (Int.mul_nonneg hx2_nn (Int.mul_nonneg (Int.natCast_nonneg c2.toRat.2) (Int.natCast_nonneg x2.toRat.2)))
      calc
        c2.toRat.1 * x2.toRat.1 * (x2.toRat.2 : Int) ≤ 5 * x2.toRat.1 * (c2.toRat.2 : Int) * (x2.toRat.2 : Int) := h1
        _ = 5 * (x2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) := by ac_rfl
        _ ≤ (2 ^ 52 : Nat) * (x2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) := h2
        _ = (2 ^ 52 : Nat) * x2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
    have herr := raw64_roundRat_err_le_half_unit (c2.toRat.1 * x2.toRat.1) (c2.toRat.2 * x2.toRat.2)
      (c2.signbit != x2.signbit) x2.toRat.1.natAbs x2.toRat.2 (Nat.mul_pos hc2d hx2_d) hx2_d
      hcap hx2_min hrel
    rw [← hmul] at herr
    change ax2.isfinite = true ∧
      2 * (ax2.toRat.1 * ((c2.toRat.2 * x2.toRat.2 : Nat) : Int) -
        c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
        x2.toRat.1.natAbs * (c2.toRat.2 * x2.toRat.2 * ax2.toRat.2) at herr
    have hs : ax2.signbit = false := by
      rw [f64_eq_roundRat_signbit ax2 _ _ _ (Nat.mul_pos hc2d hx2_d) hmul]
      split
      · rw [hc2.2.1, hx2_s]; rfl
      · exact decide_eq_false (by omega)
    have herrI := Int.ofNat_le.mpr herr.2
    simp only [Int.natCast_mul, hx2_nat] at herrI
    change 2 * _ * _ ≤ _ at herrI
    have hlo_err : -((ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)).natAbs : Int) ≤
        ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int) := by omega
    have hhi_err : ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int) ≤
        ((ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)).natAbs : Int) := by omega
    have hd_pos := Int.mul_pos (Int.natCast_pos.mpr hc2d) (Int.natCast_pos.mpr hx2_d)
    refine ⟨herr.1, hs, ?_, ?_⟩
    · have hl2 := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left hlo_err (by decide : (0 : Int) ≤ 2)) (Int.natCast_nonneg x2.toRat.2)
      simp only [Int.mul_neg, Int.neg_mul] at hl2
      have hl2' := Int.le_trans (Int.neg_le_neg herrI) hl2
      have hp' := Int.mul_le_mul_of_nonneg_right hprod_lo
        (Int.mul_nonneg (Int.natCast_nonneg ax2.toRat.2) (Int.natCast_nonneg x2.toRat.2))
      have hcomb : 2 * (4 * x2.toRat.1 * (ax2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) ≤
          2 * (ax2.toRat.1 * (x2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) := by
        simp only [Int.mul_sub, Int.sub_mul] at hl2'
        have hstep : 2 * (c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)) * (x2.toRat.2 : Int) -
            x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) ≤
            2 * (ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) := by omega
        calc
          2 * (4 * x2.toRat.1 * (ax2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) =
              (9 * x2.toRat.1 * (c2.toRat.2 : Int)) * ((ax2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) := by grind
          _ ≤ 2 * (c2.toRat.1 * x2.toRat.1) * ((ax2.toRat.2 : Int) * (x2.toRat.2 : Int)) -
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) :=
            Int.sub_le_sub_right hp' _
          _ = 2 * (c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)) * (x2.toRat.2 : Int) -
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) := by ac_rfl
          _ ≤ 2 * (ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) := hstep
          _ = 2 * (ax2.toRat.1 * (x2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
      exact Int.le_of_mul_le_mul_left (Int.le_of_mul_le_mul_right hcomb hd_pos) (by decide : (0 : Int) < 2)
    · have hh2 := Int.le_trans
        (Int.mul_le_mul_of_nonneg_right
          (Int.mul_le_mul_of_nonneg_left hhi_err (by decide : (0 : Int) ≤ 2)) (Int.natCast_nonneg x2.toRat.2))
        herrI
      have hp' := Int.mul_le_mul_of_nonneg_right hprod_hi
        (Int.mul_nonneg (Int.natCast_nonneg ax2.toRat.2) (Int.natCast_nonneg x2.toRat.2))
      have hcomb : (2 * ax2.toRat.1 * (x2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) ≤
          (11 * x2.toRat.1 * (ax2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) := by
        simp only [Int.mul_sub, Int.sub_mul] at hh2
        have hstep : 2 * (ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) ≤
            2 * (c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)) * (x2.toRat.2 : Int) +
            x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) := by omega
        calc
          (2 * ax2.toRat.1 * (x2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) =
              2 * (ax2.toRat.1 * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) := by ac_rfl
          _ ≤ 2 * (c2.toRat.1 * x2.toRat.1 * (ax2.toRat.2 : Int)) * (x2.toRat.2 : Int) +
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) := hstep
          _ = 2 * (c2.toRat.1 * x2.toRat.1 * ((ax2.toRat.2 : Int) * (x2.toRat.2 : Int))) +
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) := by ac_rfl
          _ ≤ 2 * (5 * x2.toRat.1 * (c2.toRat.2 : Int) * ((ax2.toRat.2 : Int) * (x2.toRat.2 : Int))) +
              x2.toRat.1 * (((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2.toRat.2 : Int)) :=
            Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left hp' (by decide : (0 : Int) ≤ 2)) _
          _ = (11 * x2.toRat.1 * (ax2.toRat.2 : Int)) * ((c2.toRat.2 : Int) * (x2.toRat.2 : Int)) := by grind
      exact Int.le_of_mul_le_mul_right hcomb hd_pos
  have hax2_d := finite_denominator_positive ax2 hax2.1
  have hax2_pos : 0 < ax2.toRat.1 := by
    have h1 := hax2.2.2.1
    have h2 : 0 < 4 * x2.toRat.1 * (ax2.toRat.2 : Int) :=
      Int.mul_pos (Int.mul_pos (by decide) hx2_pos) (Int.natCast_pos.mpr hax2_d)
    by_cases hle : ax2.toRat.1 ≤ 0
    · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg x2.toRat.2); omega
    · omega
  have hax2_11_32 : 32 * ax2.toRat.1 ≤ 11 * (ax2.toRat.2 : Int) := by
    apply Int.le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hx2_d)
    have h1 := Int.mul_le_mul_of_nonneg_left hax2.2.2.2 (by decide : (0 : Int) ≤ 16)
    have h2 := Int.mul_le_mul_of_nonneg_left hx2_16 (by decide : (0 : Int) ≤ 11)
    have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg ax2.toRat.2)
    calc
      32 * ax2.toRat.1 * (x2.toRat.2 : Int) = 16 * (2 * ax2.toRat.1 * (x2.toRat.2 : Int)) := by grind
      _ ≤ 16 * (11 * x2.toRat.1 * (ax2.toRat.2 : Int)) := h1
      _ = 11 * (16 * x2.toRat.1) * (ax2.toRat.2 : Int) := by ac_rfl
      _ ≤ 11 * (x2.toRat.2 : Int) * (ax2.toRat.2 : Int) := h3
      _ = 11 * (ax2.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
  -- Step 3: `ax2lo`: `0 ≤ ax2lo ≤ x2`
  let c2lo := FP.neg (JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 2)
  have hc2lo : c2lo.isfinite = true ∧ c2lo.signbit = false ∧
      0 ≤ c2lo.toRat.1 ∧ 2 * c2lo.toRat.1 ≤ (c2lo.toRat.2 : Int) := by decide
  let ax2lo_raw := FP.mul c2lo x2
  have hax2lo_raw : ax2lo_raw.isfinite = true ∧ ax2lo_raw.signbit = false ∧
      0 ≤ ax2lo_raw.toRat.1 ∧ ax2lo_raw.toRat.1 * (x2.toRat.2 : Int) ≤ x2.toRat.1 * (ax2lo_raw.toRat.2 : Int) := by
    have hmul := f64_mul_raw c2lo x2 hc2lo.1 hx2_fin
    have hc2lod := finite_denominator_positive c2lo hc2lo.1
    have hprod_nn : 0 ≤ c2lo.toRat.1 * x2.toRat.1 := Int.mul_nonneg hc2lo.2.2.1 hx2_nn
    have hprod_hi : 2 * (c2lo.toRat.1 * x2.toRat.1) ≤ x2.toRat.1 * (c2lo.toRat.2 : Int) := by
      have h := Int.mul_le_mul_of_nonneg_right hc2lo.2.2.2 hx2_nn
      calc
        2 * (c2lo.toRat.1 * x2.toRat.1) = (2 * c2lo.toRat.1) * x2.toRat.1 := by ac_rfl
        _ ≤ (c2lo.toRat.2 : Int) * x2.toRat.1 := h
        _ = x2.toRat.1 * (c2lo.toRat.2 : Int) := by ac_rfl
    have hcap : (c2lo.toRat.1 * x2.toRat.1).natAbs < (c2lo.toRat.2 * x2.toRat.2) * 16 := by
      have h1 : x2.toRat.1 * (c2lo.toRat.2 : Int) ≤ (x2.toRat.2 : Int) * (c2lo.toRat.2 : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg c2lo.toRat.2)
      have hpos : (0 : Int) < (c2lo.toRat.2 : Int) * (x2.toRat.2 : Int) :=
        Int.mul_pos (Int.natCast_pos.mpr hc2lod) (Int.natCast_pos.mpr hx2_d)
      have hI : ((c2lo.toRat.1 * x2.toRat.1).natAbs : Int) = c2lo.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      have hcomm : (x2.toRat.2 : Int) * (c2lo.toRat.2 : Int) = (c2lo.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
      apply Int.ofNat_lt.mp
      simp only [Int.natCast_mul, hI]
      omega
    have hrel : (c2lo.toRat.1 * x2.toRat.1).natAbs * x2.toRat.2 ≤
        2 ^ 52 * x2.toRat.1.natAbs * (c2lo.toRat.2 * x2.toRat.2) := by
      have hI : ((c2lo.toRat.1 * x2.toRat.1).natAbs : Int) = c2lo.toRat.1 * x2.toRat.1 :=
        Int.natAbs_of_nonneg hprod_nn
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul, hI, hx2_nat]
      have h1 := Int.mul_le_mul_of_nonneg_right
        (show c2lo.toRat.1 * x2.toRat.1 ≤ x2.toRat.1 * (c2lo.toRat.2 : Int) by omega) (Int.natCast_nonneg x2.toRat.2)
      have h2 := Int.mul_le_mul_of_nonneg_right (by decide : (1 : Int) ≤ 2 ^ 52)
        (Int.mul_nonneg hx2_nn (Int.mul_nonneg (Int.natCast_nonneg c2lo.toRat.2) (Int.natCast_nonneg x2.toRat.2)))
      calc
        c2lo.toRat.1 * x2.toRat.1 * (x2.toRat.2 : Int) ≤ x2.toRat.1 * (c2lo.toRat.2 : Int) * (x2.toRat.2 : Int) := h1
        _ = 1 * (x2.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int))) := by grind
        _ ≤ (2 ^ 52 : Nat) * (x2.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int))) := h2
        _ = (2 ^ 52 : Nat) * x2.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) := by ac_rfl
    have herr := raw64_roundRat_err_le_half_unit (c2lo.toRat.1 * x2.toRat.1) (c2lo.toRat.2 * x2.toRat.2)
      (c2lo.signbit != x2.signbit) x2.toRat.1.natAbs x2.toRat.2 (Nat.mul_pos hc2lod hx2_d) hx2_d
      hcap hx2_min hrel
    rw [← hmul] at herr
    change ax2lo_raw.isfinite = true ∧
      2 * (ax2lo_raw.toRat.1 * ((c2lo.toRat.2 * x2.toRat.2 : Nat) : Int) -
        c2lo.toRat.1 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
        x2.toRat.1.natAbs * (c2lo.toRat.2 * x2.toRat.2 * ax2lo_raw.toRat.2) at herr
    have hs : ax2lo_raw.signbit = false := by
      rw [f64_eq_roundRat_signbit ax2lo_raw _ _ _ (Nat.mul_pos hc2lod hx2_d) hmul]
      split
      · rw [hc2lo.2.1, hx2_s]; rfl
      · exact decide_eq_false (by omega)
    have hnn := (finite_numerator_sign ax2lo_raw herr.1).1 hs
    refine ⟨herr.1, hs, hnn, ?_⟩
    have herrI := Int.ofNat_le.mpr herr.2
    simp only [Int.natCast_mul, hx2_nat] at herrI
    change 2 * _ * _ ≤ _ at herrI
    have hhi_err : ax2lo_raw.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2lo.toRat.1 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int) ≤
        ((ax2lo_raw.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) -
        c2lo.toRat.1 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)).natAbs : Int) := by omega
    have hh2 := Int.le_trans
      (Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left hhi_err (by decide : (0 : Int) ≤ 2)) (Int.natCast_nonneg x2.toRat.2))
      herrI
    have hp' := Int.mul_le_mul_of_nonneg_right hprod_hi
      (Int.mul_nonneg (Int.natCast_nonneg ax2lo_raw.toRat.2) (Int.natCast_nonneg x2.toRat.2))
    have hcomb : 2 * (ax2lo_raw.toRat.1 * (x2.toRat.2 : Int)) * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) ≤
        2 * (x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) := by
      simp only [Int.mul_sub, Int.sub_mul] at hh2
      have hstep : 2 * (ax2lo_raw.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) ≤
          2 * (c2lo.toRat.1 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) * (x2.toRat.2 : Int) +
          x2.toRat.1 * (((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2lo_raw.toRat.2 : Int)) := by omega
      calc
        2 * (ax2lo_raw.toRat.1 * (x2.toRat.2 : Int)) * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) =
            2 * (ax2lo_raw.toRat.1 * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int))) * (x2.toRat.2 : Int) := by ac_rfl
        _ ≤ 2 * (c2lo.toRat.1 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) * (x2.toRat.2 : Int) +
            x2.toRat.1 * (((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2lo_raw.toRat.2 : Int)) := hstep
        _ = 2 * (c2lo.toRat.1 * x2.toRat.1) * ((ax2lo_raw.toRat.2 : Int) * (x2.toRat.2 : Int)) +
            x2.toRat.1 * (((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2lo_raw.toRat.2 : Int)) := by ac_rfl
        _ ≤ x2.toRat.1 * (c2lo.toRat.2 : Int) * ((ax2lo_raw.toRat.2 : Int) * (x2.toRat.2 : Int)) +
            x2.toRat.1 * (((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) * (ax2lo_raw.toRat.2 : Int)) :=
          Int.add_le_add_right hp' _
        _ = 2 * (x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) * ((c2lo.toRat.2 : Int) * (x2.toRat.2 : Int)) := by grind
    exact Int.le_of_mul_le_mul_left
      (Int.le_of_mul_le_mul_right hcomb (Int.mul_pos (Int.natCast_pos.mpr hc2lod) (Int.natCast_pos.mpr hx2_d)))
      (by decide : (0 : Int) < 2)
  let ax2lo := FP.add ax2lo_raw (FP.add ax2 (FP.neg ax2))
  have hax2lo_eq : ax2lo.isfinite = true ∧ ax2lo.toRat = ax2lo_raw.toRat := by
    dsimp only [ax2lo]
    rw [add_self_neg_eq_zero .f64 ax2 hax2.1]
    have hsmall : ax2lo_raw.toRat.1.natAbs ≤ ax2lo_raw.toRat.2 := by
      have hle : ax2lo_raw.toRat.1 * (x2.toRat.2 : Int) ≤ x2.toRat.1 * (ax2lo_raw.toRat.2 : Int) :=
        hax2lo_raw.2.2.2
      have h16 := Int.mul_le_mul_of_nonneg_right hx2_16 (Int.natCast_nonneg ax2lo_raw.toRat.2)
      have hmul := Int.mul_le_mul_of_nonneg_left hle (by decide : (0 : Int) ≤ 16)
      have hcomb : 16 * ax2lo_raw.toRat.1 * (x2.toRat.2 : Int) ≤
          (ax2lo_raw.toRat.2 : Int) * (x2.toRat.2 : Int) := by
        calc
          16 * ax2lo_raw.toRat.1 * (x2.toRat.2 : Int) =
              16 * (ax2lo_raw.toRat.1 * (x2.toRat.2 : Int)) := by ac_rfl
          _ ≤ 16 * (x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) := hmul
          _ = 16 * x2.toRat.1 * (ax2lo_raw.toRat.2 : Int) := by ac_rfl
          _ ≤ (x2.toRat.2 : Int) * (ax2lo_raw.toRat.2 : Int) := h16
          _ = (ax2lo_raw.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
      have h16le := Int.le_of_mul_le_mul_right hcomb (Int.natCast_pos.mpr hx2_d)
      have hnn := hax2lo_raw.2.2.1
      omega
    exact add_zero_pos .f64 ax2lo_raw hax2lo_raw.1 hax2lo_raw.2.1 hsmall
  -- Step 4: `w = sub 1 ax2`: single rounding in `Float64`, `5/8 ≤ w ≤ 1` and `|(1 - w) - ax2| ≤ ax2`!
  let c0 : FV .f64 := Promotion.one .f64
  have hc0_eq : JuliaLean.base.special.trig.nth JuliaLean.MathCov.C.cospiPoly64 0 = c0 := by decide
  let w := FP.sub c0 ax2
  have hw_bounds : w.isfinite = true ∧ 5 * (w.toRat.2 : Int) ≤ 8 * w.toRat.1 ∧ w.toRat.1 ≤ (w.toRat.2 : Int) ∧
      ((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int) ≤
        ax2.toRat.1 * (w.toRat.2 : Int) ∧
      -(ax2.toRat.1 * (w.toRat.2 : Int)) ≤
        ((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int) := by
    have honef : c0.isfinite = true := by decide
    have hone_r : c0.toRat.1 = (c0.toRat.2 : Int) ∧ 0 < c0.toRat.2 ∧ c0.signbit = false := by decide
    let d1 := c0.toRat.2
    have hsub := f64_sub_raw c0 ax2 honef hax2.1
    rw [hone_r.1, hone_r.2.2] at hsub
    simp only [Bool.false_and] at hsub
    have h1m_nn : 0 < (ax2.toRat.2 : Int) - ax2.toRat.1 := by omega
    have h1m_lt1 : ((ax2.toRat.2 : Int) - ax2.toRat.1).natAbs < ax2.toRat.2 * 2 ^ 0 := by omega
    have hw_above : -1075 ≤ Fl.floorLog2Rat ((ax2.toRat.2 : Int) - ax2.toRat.1).natAbs ax2.toRat.2 := by
      have hge' : ax2.toRat.2 * 2 ^ (-1 : Int).toNat * 2 ^ 0 ≤
          ((ax2.toRat.2 : Int) - ax2.toRat.1).natAbs * 2 ^ (-(-1 : Int)).toNat := by
        change ax2.toRat.2 * 1 * 1 ≤ ((ax2.toRat.2 : Int) - ax2.toRat.1).natAbs * 2
        omega
      have hsc := exponent_ge_of_scaled ((ax2.toRat.2 : Int) - ax2.toRat.1).natAbs ax2.toRat.2 0 (-1) hax2_d hge'
      omega
    have hw_eq : w = Fl.roundRat ((ax2.toRat.2 : Int) - ax2.toRat.1) ax2.toRat.2 false := by
      have hd1ax : 0 < d1 * ax2.toRat.2 := Nat.mul_pos hone_r.2.1 hax2_d
      have hrat_eq : ((d1 : Int) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (d1 : Int)) * (ax2.toRat.2 : Int) =
          ((ax2.toRat.2 : Int) - ax2.toRat.1) * ((d1 * ax2.toRat.2 : Nat) : Int) := by
        simp only [Int.natCast_mul]; grind
      have hnum_ne : (d1 : Int) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (d1 : Int) ≠ 0 := by
        intro hz
        rw [hz, Int.zero_mul] at hrat_eq
        have := (Int.mul_eq_zero.mp hrat_eq.symm).resolve_right (Int.ne_of_gt (Int.natCast_pos.mpr hd1ax))
        omega
      have heq_abs : ((d1 : Int) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (d1 : Int)).natAbs * ax2.toRat.2 =
          ((ax2.toRat.2 : Int) - ax2.toRat.1).natAbs * (d1 * ax2.toRat.2) := by
        have h := congrArg Int.natAbs hrat_eq
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
      have he_eq : Fl.floorLog2Rat ((d1 : Int) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (d1 : Int)).natAbs (d1 * ax2.toRat.2) =
          Fl.floorLog2Rat ((ax2.toRat.2 : Int) - ax2.toRat.1).natAbs ax2.toRat.2 := by
        rw [← floorLog2Rat_common_factor _ _ ax2.toRat.2 (Int.natAbs_pos.mpr hnum_ne) hd1ax hax2_d,
          heq_abs, Nat.mul_comm (d1 * ax2.toRat.2) ax2.toRat.2,
          floorLog2Rat_common_factor _ _ (d1 * ax2.toRat.2) (by omega) hax2_d hd1ax]
      dsimp only [w]; rw [hsub]
      rw [FloatOperations.ofF64_roundRat_above_underflow _ _ false hd1ax hnum_ne
        (by change -1075 ≤ Fl.floorLog2Rat _ _; rw [he_eq]; exact hw_above)]
      exact ratios_round_equal false hd1ax hax2_d hrat_eq
    have hw_err := round_error_below_pow .f64 ((ax2.toRat.2 : Int) - ax2.toRat.1) ax2.toRat.2 false 0
      hax2_d (by decide) h1m_lt1
    rw [← hw_eq] at hw_err
    have hw_d := finite_denominator_positive w hw_err.1
    have hw_le1 : w.toRat.1 ≤ (w.toRat.2 : Int) := by
      have hb1 := roundRat_at_most_one .f64 ((ax2.toRat.2 : Int) - ax2.toRat.1) ax2.toRat.2 hax2_d (by omega) (by omega)
      rw [← hw_eq] at hb1
      have hws : w.signbit = false := by
        rw [hw_eq, roundRat_sign .f64 _ _ false hax2_d]
        split
        · rfl
        · exact decide_eq_false (by omega)
      exact (UnitValue.le_one_iff .f64 w hw_err.1 hws).mp hb1
    have hw_ge58 : 5 * (w.toRat.2 : Int) ≤ 8 * w.toRat.1 := by
      have herrI := Int.ofNat_le.mpr hw_err.2
      simp only [Int.natCast_mul] at herrI
      have h1 : ((2 ^ 54 : Nat) : Int) * ((((ax2.toRat.2 : Int) - ax2.toRat.1) * (w.toRat.2 : Int)) -
          w.toRat.1 * (ax2.toRat.2 : Int)) ≤ (ax2.toRat.2 : Int) * (w.toRat.2 : Int) := by
        have hdiff : ((ax2.toRat.2 : Int) - ax2.toRat.1) * (w.toRat.2 : Int) - w.toRat.1 * (ax2.toRat.2 : Int) ≤
            ((w.toRat.1 * (ax2.toRat.2 : Int) - ((ax2.toRat.2 : Int) - ax2.toRat.1) * (w.toRat.2 : Int)).natAbs : Int) := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hdiff (Int.natCast_nonneg _)) herrI
      have h21 : 21 * (ax2.toRat.2 : Int) ≤ 32 * ((ax2.toRat.2 : Int) - ax2.toRat.1) := by omega
      have h3 := Int.mul_le_mul_of_nonneg_right h21 (Int.natCast_nonneg w.toRat.2)
      have h4 := Int.mul_le_mul_of_nonneg_left h3 (by decide : (0 : Int) ≤ (2 ^ 54 : Nat))
      have h5 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 32)
      have hdw : (0 : Int) ≤ (ax2.toRat.2 : Int) * (w.toRat.2 : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have hposA : (0 : Int) < (ax2.toRat.2 : Int) * (2 ^ 54 : Nat) :=
        Int.mul_pos (Int.natCast_pos.mpr hax2_d) (by decide)
      apply Int.le_of_mul_le_mul_right _ hposA
      have hcoef := Int.mul_le_mul_of_nonneg_left (by decide : (32 : Int) ≤ (2 ^ 54 : Nat)) hdw
      simp only [Int.mul_sub] at h5
      have hA : (2 ^ 54 : Nat) * (21 * (ax2.toRat.2 : Int) * (w.toRat.2 : Int)) =
          21 * ((ax2.toRat.2 : Int) * (w.toRat.2 : Int)) * (2 ^ 54 : Nat) := by grind
      have hB : (2 ^ 54 : Nat) * (32 * ((ax2.toRat.2 : Int) - ax2.toRat.1) * (w.toRat.2 : Int)) =
          32 * ((2 ^ 54 : Nat) * (((ax2.toRat.2 : Int) - ax2.toRat.1) * (w.toRat.2 : Int))) := by grind
      have hC : 32 * ((2 ^ 54 : Nat) * (w.toRat.1 * (ax2.toRat.2 : Int))) =
          4 * (8 * w.toRat.1 * ((ax2.toRat.2 : Int) * (2 ^ 54 : Nat))) := by grind
      have hD : 4 * (5 * (w.toRat.2 : Int) * ((ax2.toRat.2 : Int) * (2 ^ 54 : Nat))) =
          20 * ((ax2.toRat.2 : Int) * (w.toRat.2 : Int)) * (2 ^ 54 : Nat) := by grind
      omega
    by_cases hw1 : w.toRat.1 = (w.toRat.2 : Int)
    · refine ⟨hw_err.1, hw_ge58, hw_le1, ?_, ?_⟩
      · rw [hw1, Int.sub_self, Int.zero_mul, Int.zero_sub]
        have := Int.mul_pos hax2_pos (Int.natCast_pos.mpr hw_d); omega
      · rw [hw1, Int.sub_self, Int.zero_mul, Int.zero_sub]
        have := Int.mul_pos hax2_pos (Int.natCast_pos.mpr hw_d); omega
    · obtain ⟨Kw, _, hKw_eq, _, _⟩ := sub_one_in_half_one .f64 w hw_err.1 (by omega) hw_le1
      change (2 ^ 53 : Nat) * ((w.toRat.2 : Int) - w.toRat.1) = (Kw : Int) * (w.toRat.2 : Int) at hKw_eq
      have hKw_pos : 1 ≤ Kw := by
        by_cases h0 : Kw = 0
        · rw [h0, Int.natCast_zero, Int.zero_mul] at hKw_eq
          have := (Int.mul_eq_zero.mp hKw_eq).resolve_left (by decide); omega
        · omega
      have h1mw_ge : (w.toRat.2 : Int) ≤ (2 ^ 53 : Nat) * ((w.toRat.2 : Int) - w.toRat.1) := by
        rw [hKw_eq]
        have := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hKw_pos) (Int.natCast_nonneg w.toRat.2)
        simpa only [Int.natCast_one, Int.one_mul] using this
      have herrI := Int.ofNat_le.mpr hw_err.2
      simp only [Int.natCast_mul] at herrI
      have hsym : w.toRat.1 * (ax2.toRat.2 : Int) - ((ax2.toRat.2 : Int) - ax2.toRat.1) * (w.toRat.2 : Int) =
          -(((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int)) := by grind
      rw [hsym, Int.natAbs_neg] at herrI
      let A : Int := ((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int)
      let B : Int := ax2.toRat.1 * (w.toRat.2 : Int)
      let W : Int := (ax2.toRat.2 : Int) * (w.toRat.2 : Int)
      have hA_ge : 2 * W ≤ (2 ^ 54 : Nat) * A := by
        have hmul := Int.mul_le_mul_of_nonneg_right
          (Int.mul_le_mul_of_nonneg_left h1mw_ge (by decide : (0 : Int) ≤ 2)) (Int.natCast_nonneg ax2.toRat.2)
        have hL : 2 * W = 2 * (w.toRat.2 : Int) * (ax2.toRat.2 : Int) := by dsimp only [W]; grind
        have hR : 2 * ((2 ^ 53 : Nat) * ((w.toRat.2 : Int) - w.toRat.1)) * (ax2.toRat.2 : Int) =
            (2 ^ 54 : Nat) * A := by dsimp only [A]; grind
        rw [hL, ← hR]; exact hmul
      have hE : (2 ^ 54 : Nat) * (A - B) ≤ W ∧ -W ≤ (2 ^ 54 : Nat) * (A - B) := by
        change ((2 ^ 54 : Nat) : Int) * ((A - B).natAbs : Int) ≤ W at herrI
        have h1 : A - B ≤ ((A - B).natAbs : Int) := by omega
        have h2 : -((A - B).natAbs : Int) ≤ A - B := by omega
        have h1' := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ (2 ^ 54 : Nat))
        have h2' := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ (2 ^ 54 : Nat))
        rw [Int.mul_neg] at h2'
        omega
      have hW_le : W ≤ (2 ^ 54 : Nat) * B := by
        have : (2 ^ 54 : Nat) * A - (2 ^ 54 : Nat) * B ≤ W := by rw [← Int.mul_sub]; exact hE.1
        omega
      have hAB_hi : A - B ≤ B := by
        have : (2 ^ 54 : Nat) * (A - B) ≤ (2 ^ 54 : Nat) * B := by omega
        exact Int.le_of_mul_le_mul_left this (by decide)
      have hAB_lo : -B ≤ A - B := by
        have : (2 ^ 54 : Nat) * (-B) ≤ (2 ^ 54 : Nat) * (A - B) := by rw [Int.mul_neg]; omega
        exact Int.le_of_mul_le_mul_left this (by decide)
      exact ⟨hw_err.1, hw_ge58, hw_le1, hAB_hi, hAB_lo⟩
  -- Step 5: `c0w = sub c0 w` (exact `K / 2^53`), `e1 = sub c0w ax2`, `e2 = sub e1 ax2lo` (single rounding each!)
  obtain ⟨K, hK_le, hK_eq, hc0w_f, hc0w_eq⟩ := sub_one_in_half_one .f64 w hw_bounds.1
    (by omega) hw_bounds.2.2.1
  let c0w := FP.sub c0 w
  change (2 ^ 53 : Nat) * ((w.toRat.2 : Int) - w.toRat.1) = (K : Int) * (w.toRat.2 : Int) at hK_eq
  change c0w.isfinite = true at hc0w_f
  change (2 ^ 53 : Nat) * c0w.toRat.1 = (K : Int) * (c0w.toRat.2 : Int) at hc0w_eq
  have hc0w_d := finite_denominator_positive c0w hc0w_f
  have hc0w_eq_1mw : c0w.toRat.1 * (w.toRat.2 : Int) = ((w.toRat.2 : Int) - w.toRat.1) * (c0w.toRat.2 : Int) := by
    apply Int.eq_of_mul_eq_mul_left (by decide : ((2 ^ 53 : Nat) : Int) ≠ 0)
    calc
      (2 ^ 53 : Nat) * (c0w.toRat.1 * (w.toRat.2 : Int)) = ((2 ^ 53 : Nat) * c0w.toRat.1) * (w.toRat.2 : Int) := by ac_rfl
      _ = ((K : Int) * (c0w.toRat.2 : Int)) * (w.toRat.2 : Int) := by rw [hc0w_eq]
      _ = ((K : Int) * (w.toRat.2 : Int)) * (c0w.toRat.2 : Int) := by ac_rfl
      _ = ((2 ^ 53 : Nat) * ((w.toRat.2 : Int) - w.toRat.1)) * (c0w.toRat.2 : Int) := by rw [← hK_eq]
      _ = (2 ^ 53 : Nat) * (((w.toRat.2 : Int) - w.toRat.1) * (c0w.toRat.2 : Int)) := by ac_rfl
  have hc0w_sub_ax2 : (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
      6 * x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2) := by
    have hEq : (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (w.toRat.2 : Int) =
        (((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int)) *
          (c0w.toRat.2 : Int) := by
      rw [Int.sub_mul, Int.sub_mul]
      have h1 : c0w.toRat.1 * (ax2.toRat.2 : Int) * (w.toRat.2 : Int) =
          (c0w.toRat.1 * (w.toRat.2 : Int)) * (ax2.toRat.2 : Int) := by ac_rfl
      rw [h1, hc0w_eq_1mw]
      congr 1 <;> ac_rfl
    have hwd := finite_denominator_positive w hw_bounds.1
    have hle1 : (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs ≤
        ax2.toRat.1.natAbs * c0w.toRat.2 := by
      have h1 : (((w.toRat.2 : Int) - w.toRat.1) * (ax2.toRat.2 : Int) - ax2.toRat.1 * (w.toRat.2 : Int)).natAbs ≤
          ax2.toRat.1.natAbs * w.toRat.2 := by
        have hA := hw_bounds.2.2.2.1; have hB := hw_bounds.2.2.2.2
        have ha : (ax2.toRat.1.natAbs : Int) = ax2.toRat.1 := Int.natAbs_of_nonneg (by omega)
        apply Int.ofNat_le.mp
        simp only [Int.natCast_mul, ha]
        omega
      have hAbs := congrArg Int.natAbs hEq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hAbs
      apply Nat.le_of_mul_le_mul_right _ hwd
      rw [hAbs]
      have := Nat.mul_le_mul_right c0w.toRat.2 h1
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
    have hax_le : 2 * ax2.toRat.1.natAbs * x2.toRat.2 ≤ 11 * x2.toRat.1.natAbs * ax2.toRat.2 := by
      have ha : (ax2.toRat.1.natAbs : Int) = ax2.toRat.1 := Int.natAbs_of_nonneg (by omega)
      have h := hax2.2.2.2
      apply Int.ofNat_le.mp; simp only [Int.natCast_mul, ha, hx2_nat]; exact h
    have hmul := Nat.mul_le_mul_right (2 * x2.toRat.2) hle1
    have hmul2 := Nat.mul_le_mul_left c0w.toRat.2 hax_le
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      2 * ((c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs * x2.toRat.2) =
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs * (2 * x2.toRat.2) := by ac_rfl
      _ ≤ (ax2.toRat.1.natAbs * c0w.toRat.2) * (2 * x2.toRat.2) := hmul
      _ = c0w.toRat.2 * (2 * ax2.toRat.1.natAbs * x2.toRat.2) := by ac_rfl
      _ ≤ c0w.toRat.2 * (11 * x2.toRat.1.natAbs * ax2.toRat.2) := hmul2
      _ = 11 * (x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2)) := by grind
      _ ≤ 12 * (x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2)) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 * (6 * x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2)) := by grind
  let e1 := FP.sub c0w ax2
  have he1_raw := f64_sub_raw c0w ax2 hc0w_f hax2.1
  have he1_err := raw64_roundRat_err_le_half_unit
    (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int))
    (c0w.toRat.2 * ax2.toRat.2) (c0w.signbit && !ax2.signbit)
    x2.toRat.1.natAbs x2.toRat.2 (Nat.mul_pos hc0w_d hax2_d) hx2_d
    (by
      have h16 : 16 * x2.toRat.1.natAbs ≤ x2.toRat.2 := by omega
      have h1 := Nat.mul_le_mul_left 16 hc0w_sub_ax2
      have h2 := Nat.mul_le_mul_right (6 * (c0w.toRat.2 * ax2.toRat.2)) h16
      have h3 : (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs *
          (16 * x2.toRat.2) < (c0w.toRat.2 * ax2.toRat.2 * 16) * (16 * x2.toRat.2) := by
        have hpos : 0 < c0w.toRat.2 * ax2.toRat.2 * x2.toRat.2 := Nat.mul_pos (Nat.mul_pos hc0w_d hax2_d) hx2_d
        calc
          _ = 16 * ((c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs * x2.toRat.2) := by ac_rfl
          _ ≤ 16 * (6 * x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2)) := h1
          _ = (16 * x2.toRat.1.natAbs) * (6 * (c0w.toRat.2 * ax2.toRat.2)) := by ac_rfl
          _ ≤ x2.toRat.2 * (6 * (c0w.toRat.2 * ax2.toRat.2)) := h2
          _ = 6 * (c0w.toRat.2 * ax2.toRat.2 * x2.toRat.2) := by ac_rfl
          _ < 256 * (c0w.toRat.2 * ax2.toRat.2 * x2.toRat.2) := by omega
          _ = (c0w.toRat.2 * ax2.toRat.2 * 16) * (16 * x2.toRat.2) := by grind
      exact Nat.lt_of_mul_lt_mul_right h3)
    hx2_min
    (Nat.le_trans hc0w_sub_ax2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 2 ^ 52))))
  rw [← he1_raw] at he1_err
  change e1.isfinite = true ∧
    2 * (e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
      (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
      x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2 * e1.toRat.2) at he1_err
  have he1_d := finite_denominator_positive e1 he1_err.1
  have he1_abs : e1.toRat.1.natAbs * x2.toRat.2 ≤ 7 * x2.toRat.1.natAbs * e1.toRat.2 := by
    have htri : (e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int)).natAbs ≤
        (e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs +
        ((c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs := by
      have h := Int.natAbs_add_le
        (e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int))
        ((c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int))
      simpa only [Int.sub_add_cancel] using h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hc0w_d hax2_d)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    have h1 := Nat.mul_le_mul_right (2 * x2.toRat.2) htri
    have h2 := Nat.mul_le_mul_left (2 * e1.toRat.2) hc0w_sub_ax2
    calc
      2 * (e1.toRat.1.natAbs * x2.toRat.2 * (c0w.toRat.2 * ax2.toRat.2)) =
          e1.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2) * (2 * x2.toRat.2) := by ac_rfl
      _ ≤ _ := h1
      _ = 2 * (e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
            (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs * x2.toRat.2 +
          2 * e1.toRat.2 * ((c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)).natAbs * x2.toRat.2) := by grind
      _ ≤ x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2 * e1.toRat.2) +
          2 * e1.toRat.2 * (6 * x2.toRat.1.natAbs * (c0w.toRat.2 * ax2.toRat.2)) := Nat.add_le_add he1_err.2 h2
      _ = 13 * (x2.toRat.1.natAbs * e1.toRat.2 * (c0w.toRat.2 * ax2.toRat.2)) := by grind
      _ ≤ 14 * (x2.toRat.1.natAbs * e1.toRat.2 * (c0w.toRat.2 * ax2.toRat.2)) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 * (7 * x2.toRat.1.natAbs * e1.toRat.2 * (c0w.toRat.2 * ax2.toRat.2)) := by grind
  have hax2lo_abs : ax2lo.toRat.1.natAbs * x2.toRat.2 ≤ x2.toRat.1.natAbs * ax2lo.toRat.2 := by
    rw [hax2lo_eq.2]
    have hnn := hax2lo_raw.2.2.1; have hle := hax2lo_raw.2.2.2
    have h1 : (ax2lo_raw.toRat.1.natAbs : Int) = ax2lo_raw.toRat.1 := Int.natAbs_of_nonneg hnn
    apply Int.ofNat_le.mp; simp only [Int.natCast_mul, h1, hx2_nat]; exact hle
  have he1_sub_lo : (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
      8 * x2.toRat.1.natAbs * (e1.toRat.2 * ax2lo.toRat.2) := by
    have htri := Int.natAbs_sub_le (e1.toRat.1 * (ax2lo.toRat.2 : Int)) (ax2lo.toRat.1 * (e1.toRat.2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right x2.toRat.2 htri
    have h2 := Nat.mul_le_mul_left ax2lo.toRat.2 he1_abs
    have h3 := Nat.mul_le_mul_left e1.toRat.2 hax2lo_abs
    calc
      (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
          (e1.toRat.1.natAbs * ax2lo.toRat.2 + ax2lo.toRat.1.natAbs * e1.toRat.2) * x2.toRat.2 := h1
      _ = ax2lo.toRat.2 * (e1.toRat.1.natAbs * x2.toRat.2) + e1.toRat.2 * (ax2lo.toRat.1.natAbs * x2.toRat.2) := by grind
      _ ≤ ax2lo.toRat.2 * (7 * x2.toRat.1.natAbs * e1.toRat.2) + e1.toRat.2 * (x2.toRat.1.natAbs * ax2lo.toRat.2) :=
        Nat.add_le_add h2 h3
      _ = 8 * x2.toRat.1.natAbs * (e1.toRat.2 * ax2lo.toRat.2) := by grind
  let e2 := FP.sub e1 ax2lo
  have hax2lo_d := finite_denominator_positive ax2lo hax2lo_eq.1
  have he2_raw := f64_sub_raw e1 ax2lo he1_err.1 hax2lo_eq.1
  have he2_err := raw64_roundRat_err_le_half_unit
    (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int))
    (e1.toRat.2 * ax2lo.toRat.2) (e1.signbit && !ax2lo.signbit)
    x2.toRat.1.natAbs x2.toRat.2 (Nat.mul_pos he1_d hax2lo_d) hx2_d
    (by
      have h16 : 16 * x2.toRat.1.natAbs ≤ x2.toRat.2 := by omega
      have h1 := Nat.mul_le_mul_left 16 he1_sub_lo
      have h2 := Nat.mul_le_mul_right (8 * (e1.toRat.2 * ax2lo.toRat.2)) h16
      have h3 : (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)).natAbs *
          (16 * x2.toRat.2) < (e1.toRat.2 * ax2lo.toRat.2 * 16) * (16 * x2.toRat.2) := by
        have hpos : 0 < e1.toRat.2 * ax2lo.toRat.2 * x2.toRat.2 := Nat.mul_pos (Nat.mul_pos he1_d hax2lo_d) hx2_d
        calc
          _ = 16 * ((e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)).natAbs * x2.toRat.2) := by ac_rfl
          _ ≤ 16 * (8 * x2.toRat.1.natAbs * (e1.toRat.2 * ax2lo.toRat.2)) := h1
          _ = (16 * x2.toRat.1.natAbs) * (8 * (e1.toRat.2 * ax2lo.toRat.2)) := by ac_rfl
          _ ≤ x2.toRat.2 * (8 * (e1.toRat.2 * ax2lo.toRat.2)) := h2
          _ = 8 * (e1.toRat.2 * ax2lo.toRat.2 * x2.toRat.2) := by ac_rfl
          _ < 256 * (e1.toRat.2 * ax2lo.toRat.2 * x2.toRat.2) := by omega
          _ = (e1.toRat.2 * ax2lo.toRat.2 * 16) * (16 * x2.toRat.2) := by grind
      exact Nat.lt_of_mul_lt_mul_right h3)
    hx2_min
    (Nat.le_trans he1_sub_lo (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 2 ^ 52))))
  rw [← he2_raw] at he2_err
  change e2.isfinite = true ∧
    2 * (e2.toRat.1 * ((e1.toRat.2 * ax2lo.toRat.2 : Nat) : Int) -
      (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)).natAbs * x2.toRat.2 ≤
      x2.toRat.1.natAbs * (e1.toRat.2 * ax2lo.toRat.2 * e2.toRat.2) at he2_err
  have he2_d := finite_denominator_positive e2 he2_err.1
  -- Step 6: `e2 ≤ c0w - 3 * x2` and `-(1/2) < e2`!
  have he1_upper : 2 * (e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
      (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)) *
      (x2.toRat.2 : Int) ≤ x2.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int) * (e1.toRat.2 : Int)) := by
    have hI := Int.ofNat_le.mpr he1_err.2
    simp only [Int.natCast_mul, hx2_nat] at hI
    have h1 : e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
        (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int) ≤
        ((e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs : Int) := by
      simp only [Int.natCast_mul]; omega
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 2)) (Int.natCast_nonneg x2.toRat.2)) hI
  have he1_lower : -(x2.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int) * (e1.toRat.2 : Int))) ≤
      2 * (e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
        (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)) *
        (x2.toRat.2 : Int) := by
    have hI := Int.ofNat_le.mpr he1_err.2
    simp only [Int.natCast_mul, hx2_nat] at hI
    have h1 : -((e1.toRat.1 * ((c0w.toRat.2 * ax2.toRat.2 : Nat) : Int) -
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)).natAbs : Int) ≤
        e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
        (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int) := by
      simp only [Int.natCast_mul]; omega
    have h2 := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 2)) (Int.natCast_nonneg x2.toRat.2)
    rw [Int.mul_neg, Int.neg_mul] at h2
    exact Int.le_trans (Int.neg_le_neg hI) h2
  have he2_upper : 2 * (e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
      (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)) *
      (x2.toRat.2 : Int) ≤ x2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)) := by
    have hI := Int.ofNat_le.mpr he2_err.2
    simp only [Int.natCast_mul, hx2_nat] at hI
    have h1 : e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
        (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int) ≤
        ((e2.toRat.1 * ((e1.toRat.2 * ax2lo.toRat.2 : Nat) : Int) -
          (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)).natAbs : Int) := by
      simp only [Int.natCast_mul]; omega
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 2)) (Int.natCast_nonneg x2.toRat.2)) hI
  have he2_lower : -(x2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int))) ≤
      2 * (e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
        (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)) *
        (x2.toRat.2 : Int) := by
    have hI := Int.ofNat_le.mpr he2_err.2
    simp only [Int.natCast_mul, hx2_nat] at hI
    have h1 : -((e2.toRat.1 * ((e1.toRat.2 * ax2lo.toRat.2 : Nat) : Int) -
          (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)).natAbs : Int) ≤
        e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
        (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int) := by
      simp only [Int.natCast_mul]; omega
    have h2 := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 2)) (Int.natCast_nonneg x2.toRat.2)
    rw [Int.mul_neg, Int.neg_mul] at h2
    exact Int.le_trans (Int.neg_le_neg hI) h2
  have he2_vs_c0w : (e2.toRat.1 * (c0w.toRat.2 : Int) - c0w.toRat.1 * (e2.toRat.2 : Int)) * (x2.toRat.2 : Int) ≤
      -(3 * x2.toRat.1 * ((c0w.toRat.2 : Int) * (e2.toRat.2 : Int))) := by
    let F : Int := 2 * ((ax2.toRat.2 : Int) * (e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int))
    have hF : 0 < F := Int.mul_pos (by decide)
      (Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr hax2_d) (Int.natCast_pos.mpr he1_d))
        (Int.natCast_pos.mpr hax2lo_d))
    apply Int.le_of_mul_le_mul_right _ hF
    have h1 := Int.mul_le_mul_of_nonneg_right he2_upper
      (Int.mul_nonneg (Int.natCast_nonneg c0w.toRat.2) (Int.natCast_nonneg ax2.toRat.2))
    have h2 := Int.mul_le_mul_of_nonneg_right he1_upper
      (Int.mul_nonneg (Int.natCast_nonneg e2.toRat.2) (Int.natCast_nonneg ax2lo.toRat.2))
    have hax_lo : 0 ≤ ax2lo.toRat.1 := by rw [hax2lo_eq.2]; exact hax2lo_raw.2.2.1
    have h3 : 0 ≤ 2 * ax2lo.toRat.1 * ((e1.toRat.2 : Int) * (e2.toRat.2 : Int) *
        (x2.toRat.2 : Int) * (c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) hax_lo)
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _)
          (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
    have h4 := Int.mul_le_mul_of_nonneg_right hax2.2.2.1
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 2)
        (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg c0w.toRat.2) (Int.natCast_nonneg e1.toRat.2))
          (Int.mul_nonneg (Int.natCast_nonneg ax2lo.toRat.2) (Int.natCast_nonneg e2.toRat.2))))
    have hlhs : (e2.toRat.1 * (c0w.toRat.2 : Int) - c0w.toRat.1 * (e2.toRat.2 : Int)) *
        (x2.toRat.2 : Int) * F =
        2 * (e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
          (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)) *
          (x2.toRat.2 : Int) * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) +
        2 * (e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
          (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)) *
          (x2.toRat.2 : Int) * ((e2.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
        2 * ax2lo.toRat.1 * ((e1.toRat.2 : Int) * (e2.toRat.2 : Int) *
          (x2.toRat.2 : Int) * (c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
        (ax2.toRat.1 * (x2.toRat.2 : Int)) * (2 * (((c0w.toRat.2 : Int) * (e1.toRat.2 : Int)) *
          ((ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)))) := by
      dsimp only [F]; grind
    have hrhs : -(3 * x2.toRat.1 * ((c0w.toRat.2 : Int) * (e2.toRat.2 : Int))) * F =
        x2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)) *
          ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) +
        x2.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int) * (e1.toRat.2 : Int)) *
          ((e2.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
        (4 * x2.toRat.1 * (ax2.toRat.2 : Int)) * (2 * (((c0w.toRat.2 : Int) * (e1.toRat.2 : Int)) *
          ((ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)))) := by
      dsimp only [F]; grind
    rw [hlhs, hrhs]; omega
  have he2_ge_neg_half : -(e2.toRat.2 : Int) < 2 * e2.toRat.1 := by
    let G : Int := 2 * ((x2.toRat.2 : Int) * (c0w.toRat.2 : Int) * (ax2.toRat.2 : Int) *
      (e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int))
    have hG : 0 < G := Int.mul_pos (by decide)
      (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr hx2_d)
        (Int.natCast_pos.mpr hc0w_d)) (Int.natCast_pos.mpr hax2_d)) (Int.natCast_pos.mpr he1_d))
        (Int.natCast_pos.mpr hax2lo_d))
    have hc0w_nn : 0 ≤ c0w.toRat.1 := by
      have := hc0w_eq
      have hKnn : (0 : Int) ≤ (K : Int) * (c0w.toRat.2 : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      omega
    have h1 := Int.mul_le_mul_of_nonneg_right he2_lower
      (Int.mul_nonneg (Int.natCast_nonneg c0w.toRat.2) (Int.natCast_nonneg ax2.toRat.2))
    have h2 := Int.mul_le_mul_of_nonneg_right he1_lower
      (Int.mul_nonneg (Int.natCast_nonneg e2.toRat.2) (Int.natCast_nonneg ax2lo.toRat.2))
    have hax2_bound := Int.mul_le_mul_of_nonneg_right hax2_11_32
      (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg x2.toRat.2) (Int.natCast_nonneg c0w.toRat.2))
        (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg e1.toRat.2) (Int.natCast_nonneg ax2lo.toRat.2))
          (Int.natCast_nonneg e2.toRat.2)))
    have hax2lo_bound : 16 * ax2lo.toRat.1 ≤ (ax2lo.toRat.2 : Int) := by
      rw [hax2lo_eq.2]
      apply Int.le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hx2_d)
      have hA := Int.mul_le_mul_of_nonneg_left hax2lo_raw.2.2.2 (by decide : (0 : Int) ≤ 16)
      have hB := Int.mul_le_mul_of_nonneg_right hx2_16 (Int.natCast_nonneg ax2lo_raw.toRat.2)
      calc
        16 * ax2lo_raw.toRat.1 * (x2.toRat.2 : Int) = 16 * (ax2lo_raw.toRat.1 * (x2.toRat.2 : Int)) := by ac_rfl
        _ ≤ 16 * (x2.toRat.1 * (ax2lo_raw.toRat.2 : Int)) := hA
        _ = (16 * x2.toRat.1) * (ax2lo_raw.toRat.2 : Int) := by ac_rfl
        _ ≤ (x2.toRat.2 : Int) * (ax2lo_raw.toRat.2 : Int) := hB
        _ = (ax2lo_raw.toRat.2 : Int) * (x2.toRat.2 : Int) := by ac_rfl
    have hlo_b := Int.mul_le_mul_of_nonneg_right hax2lo_bound
      (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg x2.toRat.2) (Int.natCast_nonneg c0w.toRat.2))
        (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg ax2.toRat.2) (Int.natCast_nonneg e1.toRat.2))
          (Int.natCast_nonneg e2.toRat.2)))
    have hx2_b := Int.mul_le_mul_of_nonneg_right hx2_16
      (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg c0w.toRat.2) (Int.natCast_nonneg ax2.toRat.2))
        (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg e1.toRat.2) (Int.natCast_nonneg ax2lo.toRat.2))
          (Int.natCast_nonneg e2.toRat.2)))
    have hc0w_b : 0 ≤ c0w.toRat.1 * ((x2.toRat.2 : Int) * (ax2.toRat.2 : Int) *
        (e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)) :=
      Int.mul_nonneg hc0w_nn
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _)
          (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
    have hGe2 : 0 < (e2.toRat.2 : Int) * G := Int.mul_pos (Int.natCast_pos.mpr he2_d) hG
    have hstrict : (-(e2.toRat.2 : Int)) * (8 * G) < (2 * e2.toRat.1) * (8 * G) := by
      let Q : Int := (x2.toRat.2 : Int) * (((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) *
        (((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) * (e2.toRat.2 : Int)))
      have hQpos : 0 < Q := by
        have hGeq : (e2.toRat.2 : Int) * G = 2 * Q := by dsimp only [G, Q]; grind
        omega
      have h1' := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 16)
      have h2' := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 16)
      simp only [Int.mul_neg, Int.neg_mul] at h1' h2'
      have hid : 2 * e2.toRat.1 * (8 * G) =
          16 * (2 * (e2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) -
            (e1.toRat.1 * (ax2lo.toRat.2 : Int) - ax2lo.toRat.1 * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)) *
            (x2.toRat.2 : Int) * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int))) +
          16 * (2 * (e1.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) -
            (c0w.toRat.1 * (ax2.toRat.2 : Int) - ax2.toRat.1 * (c0w.toRat.2 : Int)) * (e1.toRat.2 : Int)) *
            (x2.toRat.2 : Int) * ((e2.toRat.2 : Int) * (ax2lo.toRat.2 : Int))) +
          32 * (c0w.toRat.1 * ((x2.toRat.2 : Int) * (ax2.toRat.2 : Int) *
            (e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int))) -
          (32 * ax2.toRat.1) * (((x2.toRat.2 : Int) * (c0w.toRat.2 : Int)) *
            (((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) * (e2.toRat.2 : Int))) -
          2 * ((16 * ax2lo.toRat.1) * (((x2.toRat.2 : Int) * (c0w.toRat.2 : Int)) *
            (((ax2.toRat.2 : Int) * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int)))) := by
        dsimp only [G]; grind
      have htermX : 16 * (x2.toRat.1 * ((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int) * (e2.toRat.2 : Int)) *
            ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int))) +
          16 * (x2.toRat.1 * ((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int) * (e1.toRat.2 : Int)) *
            ((e2.toRat.2 : Int) * (ax2lo.toRat.2 : Int))) =
          2 * ((16 * x2.toRat.1) * (((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) *
            (((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) * (e2.toRat.2 : Int)))) := by grind
      have hA : (11 * (ax2.toRat.2 : Int)) * (((x2.toRat.2 : Int) * (c0w.toRat.2 : Int)) *
            (((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) * (e2.toRat.2 : Int))) = 11 * Q := by
        dsimp only [Q]; grind
      have hB : (ax2lo.toRat.2 : Int) * (((x2.toRat.2 : Int) * (c0w.toRat.2 : Int)) *
            (((ax2.toRat.2 : Int) * (e1.toRat.2 : Int)) * (e2.toRat.2 : Int))) = Q := by
        dsimp only [Q]; grind
      have hC : -(e2.toRat.2 : Int) * (8 * G) = -(16 * Q) := by dsimp only [G, Q]; grind
      have hx2_b' : (16 * x2.toRat.1) * (((c0w.toRat.2 : Int) * (ax2.toRat.2 : Int)) *
          (((e1.toRat.2 : Int) * (ax2lo.toRat.2 : Int)) * (e2.toRat.2 : Int))) ≤ Q := hx2_b
      rw [hid, hC]; rw [hA] at hax2_bound; rw [hB] at hlo_b
      omega
    by_cases hle : 2 * e2.toRat.1 ≤ -(e2.toRat.2 : Int)
    · have := Int.mul_le_mul_of_nonneg_right hle
        (Int.le_of_lt (Int.mul_pos (by decide : (0 : Int) < 8) hG)); omega
    · omega
  -- Step 7: `t = muladd x2 rk e2`
  let t := FP.muladd x2 rk e2
  have hst := f64_fma_raw x2 rk e2 hx2_fin hrk.1 he2_err.1
  let nt := x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) + e2.toRat.1 * ((x2.toRat.2 * rk.toRat.2 : Nat) : Int)
  let dt := x2.toRat.2 * rk.toRat.2 * e2.toRat.2
  have hdt : 0 < dt := Nat.mul_pos (Nat.mul_pos hx2_d (finite_denominator_positive rk hrk.1)) he2_d
  have hnt_le_K : (2 ^ 53 : Nat) * nt ≤ (K : Int) * (dt : Int) := by
    apply Int.le_of_mul_le_mul_right _ (Int.mul_pos (by decide : (0 : Int) < 16) (Int.natCast_pos.mpr hc0w_d))
    have h1 := Int.mul_le_mul_of_nonneg_right hrk.2.2
      (Int.mul_nonneg hx2_nn (Int.mul_nonneg (Int.natCast_nonneg e2.toRat.2) (Int.natCast_nonneg c0w.toRat.2)))
    have h2 := Int.mul_le_mul_of_nonneg_right hx2_16
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 5) hx2_nn)
        (Int.mul_nonneg (Int.natCast_nonneg rk.toRat.2)
          (Int.mul_nonneg (Int.natCast_nonneg e2.toRat.2) (Int.natCast_nonneg c0w.toRat.2))))
    have h3 := Int.mul_le_mul_of_nonneg_right he2_vs_c0w
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) (Int.natCast_nonneg rk.toRat.2))
    have hcomb : 16 * (nt * (c0w.toRat.2 : Int)) ≤ 16 * (c0w.toRat.1 * (dt : Int)) := by
      let P : Int := x2.toRat.1 * ((x2.toRat.2 : Int) * (rk.toRat.2 : Int) * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int))
      have hPnn : 0 ≤ P :=
        Int.mul_nonneg hx2_nn
          (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
            (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
      have hxr : 16 * (x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) * (x2.toRat.2 : Int) ≤
          5 * P := by
        have h1' : 16 * (x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) * (x2.toRat.2 : Int) ≤
            5 * (16 * x2.toRat.1) * x2.toRat.1 * ((rk.toRat.2 : Int) * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) := by
          have := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 16)
          have hL : 16 * (rk.toRat.1 * (x2.toRat.2 : Int) * (x2.toRat.1 * ((e2.toRat.2 : Int) * (c0w.toRat.2 : Int)))) =
              16 * (x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) * (x2.toRat.2 : Int) := by grind
          have hR : 16 * (5 * x2.toRat.1 * (rk.toRat.2 : Int) * (x2.toRat.1 * ((e2.toRat.2 : Int) * (c0w.toRat.2 : Int)))) =
              5 * (16 * x2.toRat.1) * x2.toRat.1 * ((rk.toRat.2 : Int) * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) := by grind
          rw [hL, hR] at this; exact this
        have h2' : 5 * (16 * x2.toRat.1) * x2.toRat.1 * ((rk.toRat.2 : Int) * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) ≤
            5 * P := by
          have hL : (16 * x2.toRat.1) * (5 * x2.toRat.1 * ((rk.toRat.2 : Int) * ((e2.toRat.2 : Int) * (c0w.toRat.2 : Int)))) =
              5 * (16 * x2.toRat.1) * x2.toRat.1 * ((rk.toRat.2 : Int) * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) := by grind
          have hR : (x2.toRat.2 : Int) * (5 * x2.toRat.1 * ((rk.toRat.2 : Int) * ((e2.toRat.2 : Int) * (c0w.toRat.2 : Int)))) =
              5 * P := by dsimp only [P]; grind
          rw [hL, hR] at h2; exact h2
        exact Int.le_trans h1' h2'
      apply Int.le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hx2_d)
      have hdiff : 16 * (nt * (c0w.toRat.2 : Int)) * (x2.toRat.2 : Int) -
          16 * (c0w.toRat.1 * (dt : Int)) * (x2.toRat.2 : Int) =
          16 * (x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) * (c0w.toRat.2 : Int)) * (x2.toRat.2 : Int) +
          ((e2.toRat.1 * (c0w.toRat.2 : Int) - c0w.toRat.1 * (e2.toRat.2 : Int)) * (x2.toRat.2 : Int)) *
            (16 * (rk.toRat.2 : Int)) * (x2.toRat.2 : Int) := by
        dsimp only [nt, dt]; simp only [Int.natCast_mul]; grind
      have h3' := Int.mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg x2.toRat.2)
      have hR3 : -(3 * x2.toRat.1 * ((c0w.toRat.2 : Int) * (e2.toRat.2 : Int))) * (16 * (rk.toRat.2 : Int)) *
          (x2.toRat.2 : Int) = -(48 * P) := by dsimp only [P]; grind
      rw [hR3] at h3'
      omega
    have h4 := Int.mul_le_mul_of_nonneg_left hcomb (by decide : (0 : Int) ≤ (2 ^ 53 : Nat))
    calc
      (2 ^ 53 : Nat) * nt * (16 * (c0w.toRat.2 : Int)) =
          (2 ^ 53 : Nat) * (16 * (nt * (c0w.toRat.2 : Int))) := by grind
      _ ≤ (2 ^ 53 : Nat) * (16 * (c0w.toRat.1 * (dt : Int))) := h4
      _ = 16 * (((2 ^ 53 : Nat) * c0w.toRat.1) * (dt : Int)) := by grind
      _ = 16 * (((K : Int) * (c0w.toRat.2 : Int)) * (dt : Int)) := by rw [hc0w_eq]
      _ = (K : Int) * (dt : Int) * (16 * (c0w.toRat.2 : Int)) := by grind
  have hnt_gt_neg_half : -(dt : Int) < 2 * nt := by
    have hprod_nn : 0 ≤ x2.toRat.1 * rk.toRat.1 * (e2.toRat.2 : Int) :=
      Int.mul_nonneg (Int.mul_nonneg hx2_nn hrk.2.1) (Int.natCast_nonneg _)
    have h1 := Int.mul_lt_mul_of_pos_right he2_ge_neg_half
      (Int.natCast_pos.mpr (Nat.mul_pos hx2_d (finite_denominator_positive rk hrk.1)))
    dsimp only [nt, dt]; simp only [Int.natCast_mul] at h1 ⊢
    have hL : -(e2.toRat.2 : Int) * ((x2.toRat.2 : Int) * (rk.toRat.2 : Int)) =
        -((x2.toRat.2 : Int) * (rk.toRat.2 : Int) * (e2.toRat.2 : Int)) := by grind
    have hR : 2 * e2.toRat.1 * ((x2.toRat.2 : Int) * (rk.toRat.2 : Int)) =
        2 * (e2.toRat.1 * ((x2.toRat.2 : Int) * (rk.toRat.2 : Int))) := by grind
    rw [hL, hR] at h1; omega
  have hnt_cap : nt.natAbs < dt * 16 := by
    have hK_half : (K : Int) ≤ (2 ^ 52 : Nat) := Int.ofNat_le.mpr hK_le
    have hU : 2 * nt ≤ (dt : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hK_half (Int.natCast_nonneg dt)
      have h53 : ((2 ^ 53 : Nat) : Int) = (2 ^ 52 : Nat) * 2 := by decide
      rw [h53, Int.mul_assoc] at hnt_le_K
      exact Int.le_of_mul_le_mul_left (Int.le_trans hnt_le_K h1) (by decide : (0 : Int) < (2 ^ 52 : Nat))
    omega
  have ht_le_K := raw64_roundRat_le_dyadic_half nt dt ((x2.signbit != rk.signbit) && e2.signbit)
    K hdt hK_le hnt_cap hnt_le_K
  rw [← hst] at ht_le_K
  change t.isfinite = true ∧ (2 ^ 53 : Nat) * t.toRat.1 ≤ (K : Int) * (t.toRat.2 : Int) at ht_le_K
  have ht_abs_half : 2 * t.toRat.1.natAbs ≤ t.toRat.2 := by
    have hK_half : (K : Int) ≤ (2 ^ 52 : Nat) := Int.ofNat_le.mpr hK_le
    have hU : 2 * nt ≤ (dt : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hK_half (Int.natCast_nonneg dt)
      have h53 : ((2 ^ 53 : Nat) : Int) = (2 ^ 52 : Nat) * 2 := by decide
      rw [h53, Int.mul_assoc] at hnt_le_K
      exact Int.le_of_mul_le_mul_left (Int.le_trans hnt_le_K h1) (by decide : (0 : Int) < (2 ^ 52 : Nat))
    have habs : 2 ^ 1 * nt.natAbs ≤ dt := by omega
    have h := (raw64_roundRat_abs_le_pow_neg nt dt ((x2.signbit != rk.signbit) && e2.signbit) 1
      hdt (by decide) habs).2
    rw [← hst] at h; simpa using h
  -- Step 8: `0 < w + t ≤ 1`
  have hwt_pos : 0 < w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int) := by
    have ht_lo : -(t.toRat.2 : Int) ≤ 2 * t.toRat.1 := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right hw_bounds.2.1 (Int.natCast_nonneg t.toRat.2)
    have h1' : 5 * ((w.toRat.2 : Int) * (t.toRat.2 : Int)) ≤ 8 * w.toRat.1 * (t.toRat.2 : Int) := by
      rw [← Int.mul_assoc]; exact h1
    have h2 := Int.mul_le_mul_of_nonneg_right ht_lo (Int.natCast_nonneg w.toRat.2)
    have hpos : (0 : Int) < (w.toRat.2 : Int) * (t.toRat.2 : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr (finite_denominator_positive w hw_bounds.1))
        (Int.natCast_pos.mpr (finite_denominator_positive t ht_le_K.1))
    have hmul : (w.toRat.2 : Int) * (t.toRat.2 : Int) ≤
        8 * (w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int)) := by
      have hA : 8 * (w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int)) =
          8 * w.toRat.1 * (t.toRat.2 : Int) + 4 * (2 * t.toRat.1 * (w.toRat.2 : Int)) := by grind
      have hB : 4 * (-(t.toRat.2 : Int) * (w.toRat.2 : Int)) = -(4 * ((w.toRat.2 : Int) * (t.toRat.2 : Int))) := by grind
      have h2' := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 4)
      rw [hB] at h2'; rw [hA]; omega
    omega
  have hwt_le1 : w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int) ≤
      ((w.toRat.2 * t.toRat.2 : Nat) : Int) := by
    apply Int.le_of_mul_le_mul_left _ (by decide : (0 : Int) < (2 ^ 53 : Nat))
    have h1 := Int.mul_le_mul_of_nonneg_right ht_le_K.2 (Int.natCast_nonneg w.toRat.2)
    have h2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_eq hK_eq.symm) (Int.natCast_nonneg t.toRat.2)
    simp only [Int.natCast_mul]
    have hL : (2 ^ 53 : Nat) * (w.toRat.1 * (t.toRat.2 : Int) + t.toRat.1 * (w.toRat.2 : Int)) =
        (2 ^ 53 : Nat) * w.toRat.1 * (t.toRat.2 : Int) + ((2 ^ 53 : Nat) * t.toRat.1) * (w.toRat.2 : Int) := by grind
    have hR : (2 ^ 53 : Nat) * ((w.toRat.2 : Int) * (t.toRat.2 : Int)) =
        (2 ^ 53 : Nat) * w.toRat.1 * (t.toRat.2 : Int) +
        ((2 ^ 53 : Nat) * ((w.toRat.2 : Int) - w.toRat.1)) * (t.toRat.2 : Int) := by grind
    have hM : (K : Int) * (t.toRat.2 : Int) * (w.toRat.2 : Int) =
        (K : Int) * (w.toRat.2 : Int) * (t.toRat.2 : Int) := by grind
    rw [hL, hR]; rw [hM] at h1; omega
  have hfinal := add_in_unit .f64 w t hw_bounds.1 ht_le_K.1 hwt_pos hwt_le1
  change (JuliaLean.base.special.trig.cospiKernelSch JuliaLean.MathCov.C.cospiPoly64 r).isfinite = true ∧
    (JuliaLean.base.special.trig.cospiKernelSch JuliaLean.MathCov.C.cospiPoly64 r).toRat.1.natAbs ≤
      (JuliaLean.base.special.trig.cospiKernelSch JuliaLean.MathCov.C.cospiPoly64 r).toRat.2
  unfold JuliaLean.base.special.trig.cospiKernelSch
  dsimp only
  rw [hc0_eq]
  exact hfinal

/-! ## Exported full-domain reduced-kernel certificate -/

theorem piKernels_reduced_unit (T : FTy) (x : FV T) (hf : x.isfinite = true)
    (hl : FP.le (Bits.maxintfloat T) (FP.abs x) = false) :
    let r := (JuliaLean.base.special.trig.piReduce (FP.abs x)).1
    let s := JuliaLean.base.special.trig.sinpiKernel T r
    let c := JuliaLean.base.special.trig.cospiKernel T r
    let z := FP.zero T
    let bound := (Promotion.one T).magnitude
    s.magnitude ≤ bound ∧ c.magnitude ≤ bound ∧
      (FP.sub z s).magnitude ≤ bound ∧ (FP.sub z c).magnitude ≤ bound := by
  have hr := piReduce_bound T x hf hl
  dsimp only at hr ⊢
  cases T with
  | f16 =>
    have hs := sinpi16_unit _ hr.1 hr.2
    have hc := cospi16_unit _ hr.1 hr.2
    exact ⟨magnitude_le_one_of_rat .f16 _ hs.1 hs.2,
      magnitude_le_one_of_rat .f16 _ hc.1 hc.2,
      sub_zero_mag_le_one .f16 _ hs.1 hs.2,
      sub_zero_mag_le_one .f16 _ hc.1 hc.2⟩
  | f32 =>
    have hs := sinpi32_unit _ hr.1 hr.2
    have hc := cospi32_unit _ hr.1 hr.2
    exact ⟨magnitude_le_one_of_rat .f32 _ hs.1 hs.2,
      magnitude_le_one_of_rat .f32 _ hc.1 hc.2,
      sub_zero_mag_le_one .f32 _ hs.1 hs.2,
      sub_zero_mag_le_one .f32 _ hc.1 hc.2⟩
  | f64 =>
    have hs := sinpi64_unit _ hr.1 hr.2
    have hc := cospi64_unit _ hr.1 hr.2
    exact ⟨magnitude_le_one_of_rat .f64 _ hs.1 hs.2,
      magnitude_le_one_of_rat .f64 _ hc.1 hc.2,
      sub_zero_mag_le_one .f64 _ hs.1 hs.2,
      sub_zero_mag_le_one .f64 _ hc.1 hc.2⟩

end JuliaLean.Proofs.base.special.trig.PiKernels
