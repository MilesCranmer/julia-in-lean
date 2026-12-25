import JuliaLean.Proofs.Search.roundints.IntrinsicExact
import JuliaLean.Proofs.RemainingGaps.Arithmetic.DecodedPacking
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Operations
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip

namespace JuliaLean.Proofs.Search.roundints.Rounding

open JuliaLean.FloatFuncs
open JuliaLean.FloatFuncs.ProofRound (exactRound_signed magnitude)

private theorem away_quotient_nat (a d : Nat) (hd : 0 < d) :
    (2 * a - a / d * d) / d = a / d + if d ≤ 2 * (a % d) then 1 else 0 := by
  let q := a / d
  let r := a % d
  have hr : r < d := Nat.mod_lt a hd
  have he : q * d + r = a := Nat.div_add_mod' a d
  have hnum : 2 * a - q * d = q * d + 2 * r := by omega
  change (2 * a - q * d) / d = q + if d ≤ 2 * r then 1 else 0
  rw [hnum]
  by_cases h : d ≤ 2 * r
  · rw [if_pos h]
    apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul, Nat.one_mul] <;> omega
  · rw [if_neg h, Nat.add_zero]
    apply Nat.div_eq_of_lt_le
    · exact Nat.le_add_right _ _
    · rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem away_magnitude_tdiv (a d : Nat) (sign : Bool) (hd : 0 < d) :
    (magnitude a d sign .NearestTiesAway : Int) =
      (2 * (a : Int) - (a : Int).tdiv (d : Int) * d).tdiv (d : Int) := by
  have hqd : a / d * d ≤ 2 * a := by
    have h := Nat.div_mul_le_self a d
    omega
  have h := congrArg (fun x : Nat => (x : Int)) (away_quotient_nat a d hd)
  rw [Int.natCast_ediv, Int.natCast_sub hqd, Int.natCast_mul, Int.natCast_mul,
    Int.natCast_ediv] at h
  have hv : 0 ≤ 2 * (a : Int) - (a : Int) / (d : Int) * d :=
    Int.sub_nonneg.mpr (by exact_mod_cast hqd)
  rw [Int.natCast_tdiv_eq_ediv, Int.tdiv_eq_ediv_of_nonneg hv]
  symm
  by_cases hround : d ≤ 2 * (a % d) <;>
    simpa [magnitude, hround] using h

/-- Exact evaluation of the rational expression used before the final truncation. -/
theorem exactRound_tiesAway_tdiv (n : Int) (d : Nat) (hd : 0 < d) :
    exactRound n d .NearestTiesAway = (2 * n - n.tdiv (d : Int) * d).tdiv (d : Int) := by
  cases n with
  | ofNat a =>
    have h := exactRound_signed a d false .NearestTiesAway hd
    exact h.trans (away_magnitude_tdiv a d false hd)
  | negSucc a =>
    change exactRound (-((a + 1 : Nat) : Int)) d .NearestTiesAway = _
    have e : 2 * (-((a + 1 : Nat) : Int)) - (-((a + 1 : Nat) : Int)).tdiv (d : Int) * d =
        -(2 * ((a + 1 : Nat) : Int) - (((a + 1 : Nat) : Int)).tdiv (d : Int) * d) := by
      rw [Int.neg_tdiv, Int.mul_neg, Int.neg_mul, Int.neg_sub]
      omega
    change _ = (2 * (-((a + 1 : Nat) : Int)) - (-((a + 1 : Nat) : Int)).tdiv (d : Int) * d).tdiv (d : Int)
    rw [e, Int.neg_tdiv]
    exact (exactRound_signed (a + 1) d true .NearestTiesAway hd).trans
      (congrArg Int.neg (away_magnitude_tdiv (a + 1) d true hd))

/-- Removing the exact integer part after doubling needs no extra significand bits. -/
theorem tiesAway_difference_significand (m j : Nat) (hj : 0 < j) :
    let q := m / 2 ^ j
    let r := m - q * 2 ^ (j - 1)
    r ≤ m ∧ 2 * r = 2 * m - q * 2 ^ j := by
  dsimp only
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    conv => lhs; rw [show j = (j - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  refine ⟨Nat.sub_le _ _, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  apply congrArg (2 * m - ·)
  calc
    _ = (m / 2 ^ j) * (2 * 2 ^ (j - 1)) := by ac_rfl
    _ = _ := by rw [← hpow]

open JuliaLean.Proofs.RemainingGaps.DecodedPacking (signedMantissa) in
theorem tiesAway_difference_signed (s : Bool) (m j : Nat) (hj : 0 < j) :
    let d := 2 ^ j
    let r := m - m / d * 2 ^ (j - 1)
    2 * signedMantissa s m - (signedMantissa s m).tdiv (d : Int) * (d : Int) =
      2 * signedMantissa s r := by
  dsimp only
  have hle := Nat.le_trans (Nat.div_mul_le_self m (2 ^ j))
    (Nat.le_mul_of_pos_left m (by decide : 0 < (2 : Nat)))
  have h := congrArg (fun x : Nat => (x : Int)) (tiesAway_difference_significand m j hj).2
  simp only [Int.natCast_sub hle, Int.natCast_mul, Int.natCast_ediv,
    show ((2 : Nat) : Int) = 2 from rfl] at h
  cases s
  · simp only [signedMantissa, Bool.false_eq_true, ite_false, Int.natCast_tdiv_eq_ediv,
      Int.natCast_ediv]
    exact h.symm
  · simp only [signedMantissa, ite_true, Int.neg_tdiv, Int.natCast_tdiv_eq_ediv,
      Int.natCast_ediv, Int.mul_neg, Int.neg_mul]
    omega

private theorem exactRound_towardZero_tdiv (n : Int) (d : Nat) (hd : 0 < d) :
    exactRound n d .ToZero = n.tdiv d := by
  cases n with
  | ofNat a =>
    change exactRound (a : Int) d .ToZero = (a : Int).tdiv (d : Int)
    simpa only [Bool.false_eq_true, ite_false, magnitude, Nat.add_zero, Int.natCast_ediv,
      Int.natCast_tdiv_eq_ediv] using exactRound_signed a d false .ToZero hd
  | negSucc a =>
    change exactRound (-((a + 1 : Nat) : Int)) d .ToZero = (-((a + 1 : Nat) : Int)).tdiv d
    rw [Int.neg_tdiv, Int.natCast_tdiv_eq_ediv]
    simpa only [ite_true, magnitude, Bool.false_eq_true, ite_false, Nat.add_zero,
      Int.natCast_ediv] using exactRound_signed (a + 1) d true .ToZero hd

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov.FP JuliaLean.MathCov.FloatFuncs
open SandwichPart2

open JuliaLean.Proofs.RemainingGaps.RoundTrip in
private theorem roundRat_cross {f : Fmt} (n m : Int) (d e : Nat) (s : Bool)
    (hd : 0 < d) (he : 0 < e) (h : n * (e : Int) = m * (d : Int)) :
    (Fl.roundRat n d s : Fl f) = Fl.roundRat m e s := by
  rw [← roundRat_common_factor n d e s hd he, h, Nat.mul_comm d e,
    roundRat_common_factor m e d s he hd]

open JuliaLean.Proofs.RemainingGaps.DecodedPacking in
open JuliaLean.Proofs.RemainingGaps.FloatPacking in
private theorem finite_dyadic (T : FTy) (s : Bool) (m j : Nat)
    (hm : m < 2 ^ (T.fmt.sb + 1))
    (hj : j + 1 ≤ T.fmt.bias + T.fmt.sb) :
    ∃ z : FV T, z.isfinite = true ∧
      z.toRat.1 * (2 : Int) ^ j = signedMantissa s m * (z.toRat.2 : Int) := by
  have hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ -(j : Int) := by omega
  have hfmt : (1 : Int) + T.fmt.bias + T.fmt.sb < T.fmt.emax := by cases T <;> decide
  by_cases hz : m = 0
  · refine ⟨Fl.zero s, ?_, ?_⟩
    · exact JuliaLean.Proofs.RemainingGaps.RationalRounding.zero_finite T s
    · rw [zero_numerator, hz]
      cases s <;> simp [signedMantissa]
  by_cases h : 2 ^ T.fmt.sb ≤ m ∨ j + 1 = T.fmt.bias + T.fmt.sb
  · refine ⟨Fl.packRounded s m (-(j : Int)), packRounded_finite T s m _ (by omega) hk (by omega), ?_⟩
    have he := packRounded_toRat_no_carry (f := T.fmt) s m (-(j : Int)) hz hm hk
      (by omega) (h.elim Or.inl (fun h => Or.inr (by omega)))
    rw [he]
    have hr := dyadicPair_value s m (-(j : Int))
    simpa only [Int.neg_neg, Int.toNat_natCast, show (-(j : Int)).toNat = 0 by omega,
      Nat.pow_zero, Int.natCast_one, Int.mul_one, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl] using hr
  · have hs : m < 2 ^ T.fmt.sb := by omega
    have hshift : 2 * m < 2 ^ (T.fmt.sb + 1) := by rw [Nat.pow_succ]; omega
    obtain ⟨z, hfinite, hvalue⟩ := finite_dyadic T s (2 * m) (j + 1) hshift (by omega)
    refine ⟨z, hfinite, ?_⟩
    have he : signedMantissa s (2 * m) = signedMantissa s m * 2 := by
      cases s <;> simp [signedMantissa, Int.mul_comm, Int.mul_neg, Int.neg_mul]
    apply Int.eq_of_mul_eq_mul_right (by decide : (2 : Int) ≠ 0)
    calc
      _ = z.toRat.1 * (2 : Int) ^ (j + 1) := by rw [Int.pow_succ, Int.mul_assoc]
      _ = signedMantissa s (2 * m) * (z.toRat.2 : Int) := hvalue
      _ = _ := by rw [he]; ac_rfl
termination_by T.fmt.bias + T.fmt.sb - (j + 1)
decreasing_by omega

open JuliaLean.Proofs.RemainingGaps.DecodedPacking in
open JuliaLean.Proofs.RemainingGaps.RoundTrip in
private theorem tiesAway_representable (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hi : x.toRat.1 % (x.toRat.2 : Int) ≠ 0) :
    ∃ y z : FV T, y.isfinite = true ∧ z.isfinite = true ∧
      y.toRat.1 * (x.toRat.2 : Int) = 2 * x.toRat.1 * (y.toRat.2 : Int) ∧
      z.toRat.1 * (x.toRat.2 : Int) =
        (2 * x.toRat.1 - x.toRat.1.tdiv (x.toRat.2 : Int) * (x.toRat.2 : Int)) *
          (z.toRat.2 : Int) := by
  let m := decodedSignificand x
  let k := decodedScale x
  have hrat := toRat_dyadic x hf
  have hk : k < 0 := by
    by_cases h : 0 ≤ k
    · have hd : x.toRat.2 = 1 := by
        rw [hrat]
        simp only [dyadicPair, show 0 ≤ decodedScale x from h, ite_true]
      rw [hd, Int.natCast_one, Int.emod_one] at hi
      exact False.elim (hi rfl)
    · omega
  let j := (-k).toNat
  have hj : 0 < j := by dsimp [j]; omega
  have hb : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k := (decodedScale_bounds T x hf).1
  have hjmax : j - 1 + 1 ≤ T.fmt.bias + T.fmt.sb := by dsimp [j]; omega
  have hn : x.toRat.1 = signedMantissa x.signbit m := by
    rw [hrat]
    simp only [dyadicPair, show ¬ 0 ≤ decodedScale x by exact Int.not_le.mpr hk, ite_false, m]
  have hd : x.toRat.2 = 2 ^ j := by
    rw [hrat]
    simp only [dyadicPair, show ¬ 0 ≤ decodedScale x by exact Int.not_le.mpr hk, ite_false, j, k]
  let r := m - m / 2 ^ j * 2 ^ (j - 1)
  have hm := (decodedSignificand_bounds x).1
  have hr : r ≤ m := (tiesAway_difference_significand m j hj).1
  obtain ⟨y, hy, hye⟩ := finite_dyadic T x.signbit m (j - 1) hm hjmax
  obtain ⟨z, hz, hze⟩ := finite_dyadic T x.signbit r (j - 1) (Nat.lt_of_le_of_lt hr hm) hjmax
  have hd' : (x.toRat.2 : Int) = (2 : Int) ^ (j - 1) * 2 := by
    rw [hd, Int.natCast_pow]
    change (2 : Int) ^ j = _
    calc
      _ = (2 : Int) ^ ((j - 1) + 1) := congrArg (fun e : Nat => (2 : Int) ^ e) (by omega)
      _ = _ := Int.pow_succ ..
  have he : 2 * x.toRat.1 - x.toRat.1.tdiv (x.toRat.2 : Int) * (x.toRat.2 : Int) =
      2 * signedMantissa x.signbit r := by
    rw [hn, hd]
    exact tiesAway_difference_signed x.signbit m j hj
  refine ⟨y, z, hy, hz, ?_, ?_⟩
  · rw [hd', ← Int.mul_assoc, hye, hn]
    ac_rfl
  · rw [he, hd', ← Int.mul_assoc, hze]
    ac_rfl

private theorem widen_ratio (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    let w : FV .f64 := Fl.convert x
    w.isfinite = true ∧ w.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (w.toRat.2 : Int) := by
  cases T with
  | f16 =>
    have h := Fl.convert_widen_key (sw_good .f16) (sw_good .f64) (by decide) (by decide) (by decide) x
    exact ⟨h.2.2.1.trans hx, (h.2.2.2.2 hx).2⟩
  | f32 =>
    have h := Fl.convert_widen_key (sw_good .f32) (sw_good .f64) (by decide) (by decide) (by decide) x
    exact ⟨h.2.2.1.trans hx, (h.2.2.2.2 hx).2⟩
  | f64 =>
    dsimp only
    rw [sw_convert_same]
    exact ⟨hx, rfl⟩

private theorem toD_ratio (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    Float.F64.isfinite (toD x) = true ∧
      (Float.F64.toRat (toD x)).1 * (x.toRat.2 : Int) =
        x.toRat.1 * ((Float.F64.toRat (toD x)).2 : Int) := by
  obtain ⟨hfinite, hvalue⟩ := widen_ratio T x hx
  let w : FV .f64 := Fl.convert x
  change Float.F64.isfinite (Fl.toF64 w) = true ∧
    (Float.F64.toRat (Fl.toF64 w)).1 * (x.toRat.2 : Int) =
      x.toRat.1 * ((Float.F64.toRat (Fl.toF64 w)).2 : Int)
  rw [sw_toF64_toRat]
  exact ⟨(sw_toF64_isfinite _).trans hfinite, hvalue⟩

open JuliaLean.Proofs.RemainingGaps.RoundTrip in
open JuliaLean.Proofs.RemainingGaps.FloatOperations in
open JuliaLean.Proofs.base.float (roundRat_zeroSign_irrel) in
private theorem ofD_roundRat_exact (T : FTy) (z : FV T) (hz : z.isfinite = true)
    (n : Int) (d : Nat) (s : Bool) (hn : n ≠ 0) (hd : 0 < d)
    (h : n * (z.toRat.2 : Int) = z.toRat.1 * (d : Int)) :
    (ofD (Float.F64.roundRat n d s) : FV T) = z := by
  let w : FV .f64 := Fl.convert z
  obtain ⟨hw, hratio⟩ := widen_ratio T z hz
  have hzd := (Fl.toRat_key (sw_good T) z hz).1
  have hwd := (Fl.toRat_key (sw_good .f64) w hw).1
  have he : n * (w.toRat.2 : Int) = w.toRat.1 * (d : Int) := by
    apply Int.eq_of_mul_eq_mul_right (show (z.toRat.2 : Int) ≠ 0 by omega)
    calc
      _ = (n * (z.toRat.2 : Int)) * (w.toRat.2 : Int) := by ac_rfl
      _ = (z.toRat.1 * (w.toRat.2 : Int)) * (d : Int) := by rw [h]; ac_rfl
      _ = _ := by rw [← hratio]; ac_rfl
  have hwn : w.toRat.1 ≠ 0 := by
    intro hzero
    exact Int.mul_ne_zero hn (show (w.toRat.2 : Int) ≠ 0 by omega)
      (by simpa only [hzero, Int.zero_mul] using he)
  have hzn : z.toRat.1 ≠ 0 := by
    intro hzero
    exact Int.mul_ne_zero hn (show (z.toRat.2 : Int) ≠ 0 by omega)
      (by simpa only [hzero, Int.zero_mul] using h)
  have habs : n.natAbs * w.toRat.2 = w.toRat.1.natAbs * d := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs he
  have hl : Fl.floorLog2Rat n.natAbs d = Fl.floorLog2Rat w.toRat.1.natAbs w.toRat.2 := by
    rw [← floorLog2Rat_common_factor n.natAbs d w.toRat.2 (by omega) hd hwd, habs,
      Nat.mul_comm d w.toRat.2, floorLog2Rat_common_factor _ _ _ (by omega) hwd hd]
  have hlimit : -1075 ≤ Float.F64.floorLog2Rat n.natAbs d := by
    have hlo := finite_nonzero_exponent_lower .f64 w hw hwn
    change (-1074 : Int) ≤ Fl.floorLog2Rat w.toRat.1.natAbs w.toRat.2 at hlo
    change (-1075 : Int) ≤ Fl.floorLog2Rat n.natAbs d
    omega
  unfold ofD
  rw [ofF64_roundRat_above_underflow _ _ _ hd hn hlimit,
    roundRat_cross n w.toRat.1 d w.toRat.2 s hd hwd he,
    roundRat_zeroSign_irrel _ _ _ w.signbit hwn, roundRat_toRat .f64 w hw]
  by_cases hs : T = .f64
  · subst T
    exact (sw_convert_same w).trans (sw_convert_same z)
  · have hfmt : (T.fmt == double) = false := by cases T <;> first | decide | contradiction
    change (Fl.convert (g := double) (f := T.fmt) w : FV T) = z
    have hnw : (@Fl.isnan double w) = false := Fl.isnan_of_finite hw
    have hiw : (@Fl.isinf double w) = false := Fl.isinf_of_finite hw
    simp only [Fl.convert, hfmt, ite_false, hnw, hiw, Bool.false_eq_true]
    change (Fl.roundRat w.toRat.1 w.toRat.2 w.signbit : FV T) = z
    rw [roundRat_cross w.toRat.1 z.toRat.1 w.toRat.2 z.toRat.2 w.signbit hwd hzd hratio,
      roundRat_zeroSign_irrel _ _ _ z.signbit hzn, roundRat_toRat T z hz]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
open JuliaLean.FloatFuncs.ProofMisc in
private theorem mul_two_exact (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hn : x.toRat.1 ≠ 0)
    (he : y.toRat.1 * (x.toRat.2 : Int) = 2 * x.toRat.1 * (y.toRat.2 : Int)) :
    mul (ofInt T 2) x = y := by
  let w := toD x
  let a := Float.F64.ofInt 2
  obtain ⟨hw, hwr⟩ := toD_ratio T x hx
  change Float.F64.isfinite w = true at hw
  change (Float.F64.toRat w).1 * (x.toRat.2 : Int) =
    x.toRat.1 * ((Float.F64.toRat w).2 : Int) at hwr
  have ha : Float.F64.isfinite a = true := by decide
  have htwo : (Float.F64.toRat a).1 = 2 * ((Float.F64.toRat a).2 : Int) := by decide
  have hd := (Fl.toRat_key (sw_good T) x hx).1
  have hwd := JuliaLean.Proofs.RemainingGaps.Binary64Zeros.finite_denominator w hw
  have had : 0 < (Float.F64.toRat a).2 := by decide
  have hwn : (Float.F64.toRat w).1 ≠ 0 := by
    intro hzero
    exact Int.mul_ne_zero hn (show ((Float.F64.toRat w).2 : Int) ≠ 0 by omega)
      (by simpa only [hzero, Int.zero_mul] using hwr.symm)
  unfold mul
  rw [show toD (ofInt T 2) = a by cases T <;> rfl]
  change (ofD (Float.F64.mul a w) : FV T) = y
  simp only [Float.F64.mul, finite_not_nan _ ha, finite_not_nan _ hw,
    finite_not_inf _ ha, finite_not_inf _ hw, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.false_or, ite_false]
  apply ofD_roundRat_exact T y hy _ _ _
    (Int.mul_ne_zero (by decide : (Float.F64.toRat a).1 ≠ 0) hwn) (Nat.mul_pos had hwd)
  rw [htwo, Int.natCast_mul]
  apply Int.eq_of_mul_eq_mul_right (show (x.toRat.2 : Int) ≠ 0 by omega)
  calc
    _ = (2 * ((Float.F64.toRat w).1 * (x.toRat.2 : Int))) *
        ((Float.F64.toRat a).2 : Int) * (y.toRat.2 : Int) := by ac_rfl
    _ = (2 * x.toRat.1 * (y.toRat.2 : Int)) *
        ((Float.F64.toRat a).2 : Int) * ((Float.F64.toRat w).2 : Int) := by rw [hwr]; ac_rfl
    _ = _ := by rw [← he]; ac_rfl

private theorem difference_nonzero (n : Int) (d : Nat) (hn : n ≠ 0) :
    2 * n - n.tdiv (d : Int) * (d : Int) ≠ 0 := by
  intro h
  have he : 2 * n = n.tdiv (d : Int) * (d : Int) := by omega
  have hh : 2 * n.natAbs = n.natAbs / d * d := by
    change 2 * n.natAbs = Nat.div n.natAbs d * d
    simpa only [Int.natAbs_mul, Int.natAbs_tdiv, Int.natAbs_natCast, show (2 : Int).natAbs = 2 from rfl]
      using congrArg Int.natAbs he
  have hle := Nat.div_mul_le_self n.natAbs d
  omega

open JuliaLean.FloatFuncs.ProofMisc in
open JuliaLean.Proofs.RemainingGaps.Binary64Zeros (finite_denominator) in
private theorem sub_trunc_exact (T : FTy) (x y z : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
    (hn : x.toRat.1 ≠ 0)
    (he : y.toRat.1 * (x.toRat.2 : Int) = 2 * x.toRat.1 * (y.toRat.2 : Int))
    (hf : z.toRat.1 * (x.toRat.2 : Int) =
      (2 * x.toRat.1 - x.toRat.1.tdiv (x.toRat.2 : Int) * (x.toRat.2 : Int)) *
        (z.toRat.2 : Int)) :
    sub y (trunc x) = z := by
  let t := trunc x
  let q := x.toRat.1.tdiv (x.toRat.2 : Int)
  let delta := 2 * x.toRat.1 - q * (x.toRat.2 : Int)
  let a := Float.F64.toRat (toD y)
  let b := Float.F64.toRat (toD t)
  let num := a.1 * (b.2 : Int) - b.1 * (a.2 : Int)
  let den := a.2 * b.2
  have hd := (Fl.toRat_key (sw_good T) x hx).1
  have ht := roundM_exact_intrinsic T x .ToZero hx (Or.inr (Or.inl rfl))
  rw [exactRound_towardZero_tdiv _ _ hd] at ht
  obtain ⟨hay, har⟩ := toD_ratio T y hy
  obtain ⟨hbt, hbr⟩ := toD_ratio T t ht.1
  have hapos : 0 < a.2 := finite_denominator _ hay
  have hbpos : 0 < b.2 := finite_denominator _ hbt
  have hden : 0 < den := Nat.mul_pos hapos hbpos
  have hdy := (Fl.toRat_key (sw_good T) y hy).1
  have hdt := (Fl.toRat_key (sw_good T) t ht.1).1
  have hae : a.1 * (x.toRat.2 : Int) = 2 * x.toRat.1 * (a.2 : Int) := by
    apply Int.eq_of_mul_eq_mul_right (show (y.toRat.2 : Int) ≠ 0 by omega)
    calc
      _ = (a.1 * (y.toRat.2 : Int)) * (x.toRat.2 : Int) := by ac_rfl
      _ = (y.toRat.1 * (x.toRat.2 : Int)) * (a.2 : Int) := by rw [har]; ac_rfl
      _ = _ := by rw [he]; ac_rfl
  have hbe : b.1 = q * (b.2 : Int) := by
    apply Int.eq_of_mul_eq_mul_right (show (t.toRat.2 : Int) ≠ 0 by omega)
    calc
      _ = t.toRat.1 * (b.2 : Int) := hbr
      _ = (q * (t.toRat.2 : Int)) * (b.2 : Int) := congrArg (· * (b.2 : Int)) ht.2
      _ = _ := by ac_rfl
  have hnratio : num * (x.toRat.2 : Int) = delta * (den : Int) := by
    dsimp only [num, den, delta]
    simp only [Int.sub_mul, Int.natCast_mul]
    calc
      _ = (a.1 * (x.toRat.2 : Int)) * (b.2 : Int) -
        b.1 * (a.2 : Int) * (x.toRat.2 : Int) := by rw [Int.mul_right_comm a.1]
      _ = _ := by rw [hae, hbe]; congr 1 <;> ac_rfl
  have hnz : num ≠ 0 := by
    intro hzero
    exact Int.mul_ne_zero (difference_nonzero x.toRat.1 x.toRat.2 hn)
      (show (den : Int) ≠ 0 by omega)
      (by simpa only [hzero, Int.zero_mul] using hnratio.symm)
  unfold sub
  change (ofD (Float.F64.sub (toD y) (toD t)) : FV T) = z
  simp only [Float.F64.sub, Float.F64.add, finite_not_nan _ hay, finite_not_nan _ hbt,
    finite_not_inf _ hay, finite_not_inf _ hbt, neg_isnan, neg_isinf, toRat_neg,
    Bool.false_eq_true, ite_false, Int.neg_mul, ← Int.sub_eq_add_neg]
  apply ofD_roundRat_exact T z hz num den _ hnz hden
  have hzratio : z.toRat.1 * (x.toRat.2 : Int) = delta * (z.toRat.2 : Int) := hf
  apply Int.eq_of_mul_eq_mul_right (show (x.toRat.2 : Int) ≠ 0 by omega)
  calc
    _ = (num * (x.toRat.2 : Int)) * (z.toRat.2 : Int) := by ac_rfl
    _ = (delta * (z.toRat.2 : Int)) * (den : Int) := by rw [hnratio]; ac_rfl
    _ = _ := by rw [← hzratio]; ac_rfl

/-- The two operations before truncation only need an exactness proof on nonintegral inputs. -/
theorem roundM_exact_tiesAway_of_difference (T : FTy) (x : FV T) (hx : x.isfinite = true)
    (difference : x.toRat.1 % (x.toRat.2 : Int) ≠ 0 →
      let z := sub (mul (ofInt T 2) x) (trunc x)
      z.isfinite = true ∧
        z.toRat.1 * (x.toRat.2 : Int) =
          (2 * x.toRat.1 - x.toRat.1.tdiv (x.toRat.2 : Int) * (x.toRat.2 : Int)) *
            (z.toRat.2 : Int)) :
    (roundM x .NearestTiesAway).isfinite = true ∧
      (roundM x .NearestTiesAway).toRat.1 =
        exactRound x.toRat.1 x.toRat.2 .NearestTiesAway *
          ((roundM x .NearestTiesAway).toRat.2 : Int) := by
  by_cases hi : x.toRat.1 % (x.toRat.2 : Int) = 0
  · exact roundM_exact_tiesAway_of_integral T x hx hi
  let y := trunc x
  let z := sub (mul (ofInt T 2) x) y
  let q := x.toRat.1.tdiv (x.toRat.2 : Int)
  let m := 2 * x.toRat.1 - q * (x.toRat.2 : Int)
  obtain ⟨hd, hkx⟩ := Fl.toRat_key (sw_good T) x hx
  have hy := roundM_exact_intrinsic T x .ToZero hx (Or.inr (Or.inl rfl))
  rw [exactRound_towardZero_tdiv _ _ hd] at hy
  change y.isfinite = true ∧ y.toRat.1 = q * (y.toRat.2 : Int) at hy
  have he : eq x y = false := by
    change Fl.eq x y = false
    rw [Fl.eq_key (Fl.isnan_of_finite hx) (Fl.isnan_of_finite hy.1)]
    apply decide_eq_false
    intro hh
    have hky := sw_key_of_integral y hy.1 q hy.2
    have hn : x.toRat.1 = q * (x.toRat.2 : Int) := by
      apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr T.fmt.den_pos))
      calc
        _ = x.key * (x.toRat.2 : Int) := hkx
        _ = _ := by rw [hh, hky, Int.mul_right_comm q]
    exact hi (by rw [hn, Int.mul_emod_left])
  have hz : z.isfinite = true := (difference hi).1
  have hcross : z.toRat.1 * (x.toRat.2 : Int) = m * (z.toRat.2 : Int) := (difference hi).2
  have hdz := (Fl.toRat_key (sw_good T) z hz).1
  have hval : exactRound z.toRat.1 z.toRat.2 .ToZero = exactRound m x.toRat.2 .ToZero :=
    Int.le_antisymm (sw_exactRound_cross_mono _ _ _ _ hdz hd (Int.le_of_eq hcross) .ToZero)
      (sw_exactRound_cross_mono _ _ _ _ hd hdz (Int.le_of_eq hcross.symm) .ToZero)
  rw [exactRound_towardZero_tdiv _ _ hd] at hval
  change _ = (2 * x.toRat.1 - x.toRat.1.tdiv (x.toRat.2 : Int) * (x.toRat.2 : Int)).tdiv
    (x.toRat.2 : Int) at hval
  rw [← exactRound_tiesAway_tdiv _ _ hd] at hval
  have hout := roundM_exact_intrinsic T z .ToZero hz (Or.inr (Or.inl rfl))
  rw [hval] at hout
  simpa only [roundM, show eq x (trunc x) = false from he, Bool.false_eq_true, ite_false] using hout

theorem roundM_exact_tiesAway (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    (roundM x .NearestTiesAway).isfinite = true ∧
      (roundM x .NearestTiesAway).toRat.1 =
        exactRound x.toRat.1 x.toRat.2 .NearestTiesAway *
          ((roundM x .NearestTiesAway).toRat.2 : Int) := by
  apply roundM_exact_tiesAway_of_difference T x hx
  intro hi
  obtain ⟨y, z, hy, hz, he, hf⟩ := tiesAway_representable T x hx hi
  have hn : x.toRat.1 ≠ 0 := by intro h; exact hi (by rw [h, Int.zero_emod])
  dsimp only
  rw [mul_two_exact T x y hx hy hn he, sub_trunc_exact T x y z hx hy hz hn he hf]
  exact ⟨hz, hf⟩

theorem roundM_exact_except_tiesUp (T : FTy) (x : FV T) (mode : Mode)
    (hx : x.isfinite = true) (hm : mode ≠ .NearestTiesUp) :
    (roundM x mode).isfinite = true ∧
      (roundM x mode).toRat.1 =
        exactRound x.toRat.1 x.toRat.2 mode * ((roundM x mode).toRat.2 : Int) := by
  cases mode with
  | Nearest => exact roundM_exact_intrinsic T x _ hx (Or.inl rfl)
  | ToZero => exact roundM_exact_intrinsic T x _ hx (Or.inr (Or.inl rfl))
  | Up => exact roundM_exact_intrinsic T x _ hx (Or.inr (Or.inr (Or.inl rfl)))
  | Down => exact roundM_exact_intrinsic T x _ hx (Or.inr (Or.inr (Or.inr rfl)))
  | FromZero => exact roundM_exact_fromZero T x hx
  | NearestTiesAway => exact roundM_exact_tiesAway T x hx
  | NearestTiesUp => exact (hm rfl).elim

private theorem copysign_finite_key (T : FTy) (y x : FV T) (hy : y.isfinite = true) :
    let z := MathCov.FP.copysign y x
    z.isfinite = true ∧
      z.key = if x.signbit then -(y.key.natAbs : Int) else (y.key.natAbs : Int) := by
  let p := 2 ^ (T.fmt.eb + T.fmt.sb)
  have hp : 0 < p := Nat.two_pow_pos _
  have hm : y.magnitude < p := (Fl.bits_split y).2
  let z := MathCov.FP.copysign y x
  have hbits : z.toBits = y.magnitude + if x.signbit then p else 0 := by
    unfold z MathCov.FP.copysign
    rw [Fl.toBits_ofBits, Fmt.width_pow]
    apply Nat.mod_eq_of_lt
    cases x.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hmag : z.magnitude = y.magnitude := by
    change z.toBits % p = _
    rw [hbits]
    cases x.signbit <;> simp [Nat.mod_eq_of_lt hm]
  have hsign : z.signbit = x.signbit := by
    change decide (p ≤ z.toBits) = x.signbit
    rw [hbits]
    cases x.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      first | exact decide_eq_false (by omega) | exact decide_eq_true (by omega)
  have habs : y.key.natAbs = JuliaLean.Proofs.base.float.magKey T.fmt y.magnitude := by
    unfold Fl.key
    cases y.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨?_, ?_⟩
  · change z.isfinite = true
    unfold Fl.isfinite
    rwa [Fl.expField_eq, hmag, ← Fl.expField_eq]
  · change (if z.signbit then -(JuliaLean.Proofs.base.float.magKey T.fmt z.magnitude : Int) else
      (JuliaLean.Proofs.base.float.magKey T.fmt z.magnitude : Int)) = _
    rw [hmag, hsign, habs]

private theorem exactRound_key (T : FTy) (x : FV T) (hx : x.isfinite = true) (m : Mode) :
    exactRound x.toRat.1 x.toRat.2 m = exactRound x.key T.fmt.den m := by
  obtain ⟨hd, hr⟩ := Fl.toRat_key (sw_good T) x hx
  exact Int.le_antisymm
    (sw_exactRound_cross_mono _ _ _ _ hd T.fmt.den_pos (Int.le_of_eq hr) m)
    (sw_exactRound_cross_mono _ _ _ _ T.fmt.den_pos hd (Int.le_of_eq hr.symm) m)

theorem roundM_exact_tiesUp_of_key_floor (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hmodel : roundM x .NearestTiesUp = MathCov.FP.copysign (MathCov.FP.floor y) x)
    (hfloor : y.key / (T.fmt.den : Int) = exactRound x.key T.fmt.den .NearestTiesUp) :
    (roundM x .NearestTiesUp).isfinite = true ∧
      (roundM x .NearestTiesUp).toRat.1 =
        exactRound x.toRat.1 x.toRat.2 .NearestTiesUp *
          ((roundM x .NearestTiesUp).toRat.2 : Int) := by
  let N := exactRound x.key T.fmt.den .NearestTiesUp
  let G := (T.fmt.den : Int)
  have hd : 0 < G := Int.natCast_pos.mpr T.fmt.den_pos
  have hdown (n : Int) : exactRound n T.fmt.den .Down = n / G := by
    simp only [exactRound]
    split <;> rfl
  have hf := roundM_exact_intrinsic T y .Down hy (.inr (.inr (.inr rfl)))
  change (MathCov.FP.floor y).isfinite = true ∧ (MathCov.FP.floor y).toRat.1 =
    exactRound y.toRat.1 y.toRat.2 .Down * ((MathCov.FP.floor y).toRat.2 : Int) at hf
  rw [exactRound_key T y hy, hdown, hfloor] at hf
  have hk := sw_key_of_integral _ hf.1 N hf.2
  obtain ⟨hfin, hkey⟩ := copysign_finite_key T (MathCov.FP.floor y) x hf.1
  change (MathCov.FP.copysign (MathCov.FP.floor y) x).key = _ at hkey
  rw [hk, Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul] at hkey
  have hs : N = if x.signbit then -(N.natAbs : Int) else (N.natAbs : Int) := by
    have hh := sw_exactRound_sandwich x.key T.fmt.den .NearestTiesUp
    cases hsign : x.signbit
    · have hx' : 0 ≤ x.key := by simp only [Fl.key, hsign, Bool.false_eq_true, ite_false]; omega
      rw [hdown] at hh
      have hn : 0 ≤ N := Int.le_trans (Int.ediv_nonneg hx' (Int.le_of_lt hd)) hh.1
      simp only [Bool.false_eq_true, ite_false, Int.natAbs_of_nonneg hn]
    · have hx' : x.key ≤ 0 := by simp only [Fl.key, hsign, ite_true]; omega
      have hn := sw_exactRound_mono x.key 0 T.fmt.den .NearestTiesUp T.fmt.den_pos hx'
      rw [show exactRound 0 T.fmt.den .NearestTiesUp = 0 by simp [exactRound]] at hn
      change N ≤ 0 at hn
      simp only [ite_true]
      omega
  have hresult : (MathCov.FP.copysign (MathCov.FP.floor y) x).key = N * G := by
    rw [hkey]
    change (if x.signbit then -((N.natAbs : Int) * G) else (N.natAbs : Int) * G) = N * G
    have hh := congrArg (fun v : Int => v * G) hs.symm
    cases h : x.signbit <;>
      simpa only [h, Bool.false_eq_true, ite_false, ite_true, Int.neg_mul] using hh
  rw [hmodel]
  refine ⟨hfin, ?_⟩
  rw [exactRound_key T x hx]
  obtain ⟨_, hr⟩ := Fl.toRat_key (sw_good T) _ hfin
  rw [hresult, Int.mul_right_comm] at hr
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hd) hr

end JuliaLean.Proofs.Search.roundints.Rounding
