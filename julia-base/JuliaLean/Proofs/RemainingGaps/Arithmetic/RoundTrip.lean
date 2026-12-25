import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatError
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatFinite

namespace JuliaLean.Proofs.RemainingGaps.RoundTrip

open JuliaLean JuliaLean.Promotion
open RationalRounding RationalError DecodedPacking

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

def decodedSignificand {f : Fmt} (x : Fl f) : Nat :=
  x.frac + if x.expField = 0 then 0 else 2 ^ f.sb

def decodedScale {f : Fmt} (x : Fl f) : Int :=
  (if x.expField = 0 then 1 else (x.expField : Int)) - f.bias - f.sb

/-- Every finite decoding is exactly its signed significand at its source
binary scale, including subnormals and either zero sign. -/
theorem toRat_dyadic {f : Fmt} (x : Fl f) (hf : x.isfinite = true) :
    x.toRat = dyadicPair x.signbit (decodedSignificand x) (decodedScale x) := by
  by_cases he : x.expField = 0
  all_goals simp only [Fl.toRat, hf, Bool.not_true, Bool.false_eq_true, ite_false,
    dyadicPair, signedMantissa, decodedSignificand, decodedScale, beq_iff_eq, he, ite_true]

/-- If scaling exposes an exact integer significand, nearest rounding returns
that integer for every sign of the binary scale. -/
theorem roundedPayload_exact (a d q : Nat) (k : Int) (hd : 0 < d)
    (he : a * 2 ^ (-k).toNat = q * (d * 2 ^ k.toNat)) :
    roundedPayload a d k = q := by
  by_cases hk : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [hz, Nat.pow_zero, Nat.mul_one] at he
    simp only [roundedPayload, hk, ite_true, he]
    exact roundQuotient_exact q (d * 2 ^ k.toNat)
      (Nat.mul_pos hd (Nat.pow_pos (by decide)))
  · have hz : k.toNat = 0 := by omega
    simp only [hz, Nat.pow_zero, Nat.mul_one] at he
    simp only [roundedPayload, hk, ite_false, he, roundQuotient_exact q d hd]

/-- Any finer binary scale preserves an exact dyadic value: it only appends
zero bits to the significand. This is uniform in the two scales. -/
theorem roundedPayload_dyadic (m : Nat) (sourceScale targetScale : Int)
    (hk : targetScale ≤ sourceScale) :
    roundedPayload (m * 2 ^ sourceScale.toNat) (2 ^ (-sourceScale).toNat) targetScale =
      m * 2 ^ (sourceScale - targetScale).toNat := by
  apply roundedPayload_exact
  · exact Nat.pow_pos (by decide)
  · have hs := Int.toNat_sub_toNat_neg sourceScale
    have ht := Int.toNat_sub_toNat_neg targetScale
    have he : sourceScale.toNat + (-targetScale).toNat =
        (sourceScale - targetScale).toNat + ((-sourceScale).toNat + targetScale.toNat) := by omega
    simp only [Nat.mul_assoc, ← Nat.pow_add, he]

theorem dyadicPair_parts (s : Bool) (m : Nat) (k : Int) :
    (dyadicPair s m k).1.natAbs = m * 2 ^ k.toNat ∧
      (dyadicPair s m k).2 = 2 ^ (-k).toNat := by
  by_cases hk : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    cases s <;> simp [dyadicPair, hk, signedMantissa, hz, Int.natAbs_mul]
  · have hz : k.toNat = 0 := by omega
    cases s <;> simp [dyadicPair, hk, signedMantissa, hz]

/-- Clearing a common positive binary scale turns an exact lower bound into
a lower bound on the source rational exponent. -/
theorem exponent_ge_of_scaled (a d p : Nat) (k : Int) (hd : 0 < d)
    (hb : (d * 2 ^ k.toNat) * 2 ^ p ≤ a * 2 ^ (-k).toNat) :
    k + p ≤ Fl.floorLog2Rat a d := by
  obtain ⟨he0, hu⟩ := RationalScale.floorLog2Rat_shifted_upper a d hd
  have hlu := Nat.mul_le_mul_right (2 ^ d.log2) hb
  have huu := Nat.mul_lt_mul_of_pos_right hu
    (Nat.pow_pos (n := (-k).toNat) (by decide : 0 < (2 : Nat)))
  have hmid : (a * 2 ^ (-k).toNat) * 2 ^ d.log2 =
      (a * 2 ^ d.log2) * 2 ^ (-k).toNat := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hmid] at hlu
  have hpow : d * 2 ^ (k.toNat + p + d.log2) <
      d * 2 ^ ((Fl.floorLog2Rat a d + d.log2 + 1).toNat + (-k).toNat) := by
    simpa only [Nat.pow_add, Nat.mul_assoc] using Nat.lt_of_le_of_lt hlu huu
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    (Nat.lt_of_mul_lt_mul_left hpow)
  have hparts := Int.toNat_sub_toNat_neg k
  omega

theorem dyadic_exponent_ge (m p : Nat) (k : Int) (hm : 2 ^ p ≤ m) :
    k + p ≤ Fl.floorLog2Rat (m * 2 ^ k.toNat) (2 ^ (-k).toNat) := by
  apply exponent_ge_of_scaled _ _ p k (Nat.pow_pos (by decide))
  have h := Nat.mul_le_mul_left (2 ^ (-k).toNat * 2 ^ k.toNat) hm
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

theorem dyadic_exponent_lt (m p : Nat) (k : Int) (hm0 : 0 < m) (hm : m < 2 ^ p) :
    Fl.floorLog2Rat (m * 2 ^ k.toNat) (2 ^ (-k).toNat) < k + p := by
  by_cases he : Fl.floorLog2Rat (m * 2 ^ k.toNat) (2 ^ (-k).toNat) < k + p
  · exact he
  · have hb := RationalScale.scaled_numerator_ge (m * 2 ^ k.toNat)
        (2 ^ (-k).toNat) p k (Nat.mul_pos hm0 (Nat.pow_pos (by decide)))
        (Nat.pow_pos (by decide)) (by omega)
    have hc : (2 ^ (-k).toNat * 2 ^ k.toNat) * 2 ^ p ≤
        (2 ^ (-k).toNat * 2 ^ k.toNat) * m := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hb
    have hle := Nat.le_of_mul_le_mul_left hc
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    omega

/-- A normalized or minimum-scale significand selects exactly its existing
binary scale in the full rational-rounding operation. -/
theorem selectedScale_dyadic (f : Fmt) (m : Nat) (k : Int) (hm0 : 0 < m)
    (hm : m < 2 ^ (f.sb + 1)) (hk : 1 - (f.bias : Int) - f.sb ≤ k)
    (hn : 2 ^ f.sb ≤ m ∨ k = 1 - (f.bias : Int) - f.sb) :
    max (Fl.floorLog2Rat (m * 2 ^ k.toNat) (2 ^ (-k).toNat) - f.sb)
      (1 - (f.bias : Int) - f.sb) = k := by
  have hhi := dyadic_exponent_lt m (f.sb + 1) k hm0 hm
  rcases hn with hn | hn
  · have hlo := dyadic_exponent_ge m f.sb k hn
    omega
  · omega

theorem bits_from_fields (T : FTy) (x : FV T) :
    x.toBits = (if x.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) +
      x.expField * 2 ^ T.fmt.sb + x.frac := by
  have hb : x.toBits < 2 ^ T.fmt.width := x.bits.isLt
  cases T <;> cases hs : x.signbit <;>
    simp [FTy.fmt, half, single, double, Fmt.width, Fl.signbit, Fl.expField, Fl.frac] at * <;>
    omega

theorem fields_reconstruct (T : FTy) (x : FV T) :
    (Fl.ofBits ((if x.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) +
      x.expField * 2 ^ T.fmt.sb + x.frac) : FV T) = x := by
  rw [← bits_from_fields T x]
  exact NaNEncoding.ofBits_toBits x

/-- Packing the original decoded significand at its original binary scale
recovers every bit of a finite value, including the sign of zero. -/
theorem pack_decoded (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    (Fl.packRounded x.signbit (decodedSignificand x) (decodedScale x) : FV T) = x := by
  have hfrac : x.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hemax : x.expField < T.fmt.emax := by
    have he : x.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hn : x.expField ≠ T.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hf
    unfold Fmt.emax at *
    omega
  have hformat : (1 : Nat) < T.fmt.emax := by cases T <;> decide
  calc
    (Fl.packRounded x.signbit (decodedSignificand x) (decodedScale x) : FV T) =
        Fl.ofBits ((if x.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) +
          x.expField * 2 ^ T.fmt.sb + x.frac) := by
      by_cases he : x.expField = 0
      · have hk : (1 - (T.fmt.bias : Int) - T.fmt.sb) + T.fmt.bias + T.fmt.sb = 1 := by omega
        have hcarry : ¬ x.frac ≥ 2 ^ (T.fmt.sb + 1) := by rw [Nat.pow_succ]; omega
        by_cases hz : x.frac = 0
        · simp only [decodedSignificand, decodedScale, he, ite_true, Nat.add_zero, hz,
            Fl.packRounded, beq_self_eq_true, Fl.zero, Nat.zero_mul]
        · simp only [decodedSignificand, decodedScale, he, ite_true, Nat.add_zero,
            Fl.packRounded, beq_iff_eq, hz, ite_false, hcarry, hk,
            show ¬ (1 : Int) ≥ T.fmt.emax by omega, hfrac, Nat.zero_mul]
      · have hm0 : x.frac + 2 ^ T.fmt.sb ≠ 0 := by
          have hp : 0 < 2 ^ T.fmt.sb := Nat.pow_pos (by decide)
          omega
        have hcarry : ¬ x.frac + 2 ^ T.fmt.sb ≥ 2 ^ (T.fmt.sb + 1) := by
          rw [Nat.pow_succ]
          omega
        have hsmall : ¬ x.frac + 2 ^ T.fmt.sb < 2 ^ T.fmt.sb := by omega
        have hk : ((x.expField : Int) - T.fmt.bias - T.fmt.sb) +
            T.fmt.bias + T.fmt.sb = (x.expField : Int) := by omega
        simp only [decodedSignificand, decodedScale, he, ite_false, Fl.packRounded,
          beq_iff_eq, hm0, hcarry, hk, show ¬ (x.expField : Int) ≥ T.fmt.emax by omega,
          hsmall, Int.toNat_natCast, Nat.add_sub_cancel]
        simp only [Nat.add_assoc]
    _ = x := fields_reconstruct T x

theorem decodedSignificand_bounds {f : Fmt} (x : Fl f) :
    decodedSignificand x < 2 ^ (f.sb + 1) ∧
      (2 ^ f.sb ≤ decodedSignificand x ∨
        decodedScale x = 1 - (f.bias : Int) - f.sb) := by
  have hfrac : x.frac < 2 ^ f.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  by_cases he : x.expField = 0
  · simp only [decodedSignificand, decodedScale, he, ite_true, Nat.add_zero]
    constructor
    · rw [Nat.pow_succ]
      omega
    · exact Or.inr True.intro
  · simp only [decodedSignificand, decodedScale, he, ite_false]
    constructor
    · rw [Nat.pow_succ]
      omega
    · exact Or.inl (Nat.le_add_left _ _)

theorem decodedScale_bounds (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    1 - (T.fmt.bias : Int) - T.fmt.sb ≤ decodedScale x ∧
      decodedScale x + T.fmt.bias + T.fmt.sb < T.fmt.emax := by
  have hemax : x.expField < T.fmt.emax := by
    have he : x.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hn : x.expField ≠ T.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hf
    unfold Fmt.emax at *
    omega
  have hformat : (1 : Nat) < T.fmt.emax := by cases T <;> decide
  by_cases he : x.expField = 0
  · simp only [decodedScale, he, ite_true]
    omega
  · simp only [decodedScale, he, ite_false]
    omega

/-- Decoding any finite float to an exact rational and rounding it back to its
own format recovers every bit. The requested zero sign is the original sign. -/
theorem roundRat_toRat (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    (Fl.roundRat x.toRat.1 x.toRat.2 x.signbit : FV T) = x := by
  have hd : 0 < x.toRat.2 := finite_denominator_positive x hf
  have hd0 : x.toRat.2 ≠ 0 := by omega
  have hparts := dyadicPair_parts x.signbit (decodedSignificand x) (decodedScale x)
  rw [← toRat_dyadic x hf] at hparts
  have hbounds := decodedSignificand_bounds x
  have hkbounds := decodedScale_bounds T x hf
  by_cases hm0 : decodedSignificand x = 0
  · have ha : x.toRat.1.natAbs = 0 := by simpa only [hm0, Nat.zero_mul] using hparts.1
    have hn : x.toRat.1 = 0 := by omega
    have hpack := pack_decoded T x hf
    rw [hm0] at hpack
    change (Fl.zero x.signbit : FV T) = x at hpack
    simpa only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, ite_true] using hpack
  have hmpos : 0 < decodedSignificand x := by omega
  have ha : 0 < x.toRat.1.natAbs := by
    rw [hparts.1]
    exact Nat.mul_pos hmpos (Nat.pow_pos (by decide))
  have hn : x.toRat.1 ≠ 0 := by omega
  have hsign : decide (x.toRat.1 < 0) = x.signbit := by
    have hs := finite_numerator_sign x hf
    cases hb : x.signbit with
    | false =>
      have hp := hs.1 hb
      simp only [decide_eq_false_iff_not]
      omega
    | true =>
      have hp := hs.2 hb
      simp only [decide_eq_true_eq]
      omega
  have hlo := dyadic_exponent_ge (decodedSignificand x) 0 (decodedScale x)
    (show 2 ^ 0 ≤ decodedSignificand x by simp only [Nat.pow_zero]; omega)
  have hhi := dyadic_exponent_lt (decodedSignificand x) (T.fmt.sb + 1)
    (decodedScale x) hmpos hbounds.1
  rw [← hparts.1, ← hparts.2] at hlo hhi
  have hscale : roundingScale T.fmt x.toRat.1 x.toRat.2 = decodedScale x := by
    unfold roundingScale
    rw [hparts.1, hparts.2]
    exact selectedScale_dyadic T.fmt _ _ hmpos hbounds.1 hkbounds.1 hbounds.2
  have hpayload : roundedPayload x.toRat.1.natAbs x.toRat.2 (decodedScale x) =
      decodedSignificand x := by
    rw [hparts.1, hparts.2]
    simpa only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] using
      roundedPayload_dyadic (decodedSignificand x) (decodedScale x) (decodedScale x) (Int.le_refl _)
  have hover : ¬ Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2 ≥
      (T.fmt.emax : Int) - T.fmt.bias := by omega
  have hunder : ¬ Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2 <
      -((T.fmt.bias : Int) + T.fmt.sb) - 1 := by omega
  simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, hover, hunder]
  change (Fl.packRounded (decide (x.toRat.1 < 0))
    (roundedPayload x.toRat.1.natAbs x.toRat.2 (roundingScale T.fmt x.toRat.1 x.toRat.2))
    (roundingScale T.fmt x.toRat.1 x.toRat.2) : FV T) = x
  rw [hsign, hscale, hpayload]
  exact pack_decoded T x hf

theorem roundRat_toRat_base (T : JuliaLean.base.float.FTy)
    (x : JuliaLean.base.float.FV T) (hf : x.isfinite = true) :
    (Fl.roundRat x.toRat.1 x.toRat.2 x.signbit : JuliaLean.base.float.FV T) = x := by
  cases T with
  | f16 => exact roundRat_toRat .f16 x hf
  | f32 => exact roundRat_toRat .f32 x hf
  | f64 => exact roundRat_toRat .f64 x hf

/-- Multiplying a positive rational's numerator and denominator by a common
positive factor leaves the source binary exponent unchanged. -/
theorem floorLog2Rat_common_factor (a d c : Nat)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) :
    Fl.floorLog2Rat (a * c) (d * c) = Fl.floorLog2Rat a d := by
  let e := Fl.floorLog2Rat a d
  have hlo := RationalScale.scaled_numerator_ge a d 0 e ha hd (by dsimp [e]; omega)
  have hu := RationalScale.scaled_numerator_lt a d 0 e hd (by dsimp [e]; omega)
  have hloC : ((d * c) * 2 ^ e.toNat) * 2 ^ 0 ≤ (a * c) * 2 ^ (-e).toNat := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right c hlo
  have helo : e ≤ Fl.floorLog2Rat (a * c) (d * c) := by
    have h := exponent_ge_of_scaled (a * c) (d * c) 0 e (Nat.mul_pos hd hc) hloC
    simpa only [Int.natCast_zero, Int.add_zero] using h
  have hehi : Fl.floorLog2Rat (a * c) (d * c) ≤ e := by
    by_cases he : Fl.floorLog2Rat (a * c) (d * c) ≤ e
    · exact he
    · have hb := RationalScale.scaled_numerator_ge (a * c) (d * c) 1 e
        (Nat.mul_pos ha hc) (Nat.mul_pos hd hc) (by omega)
      have huC : (a * c) * 2 ^ (-e).toNat < ((d * c) * 2 ^ e.toNat) * 2 ^ 1 := by
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          Nat.mul_lt_mul_of_pos_right hu hc
      exact False.elim (Nat.not_lt_of_ge hb huC)
  omega

theorem roundQuotient_common_factor (a d c : Nat) (hc : 0 < c) :
    Fl.roundQuotient (a * c) (d * c) = Fl.roundQuotient a d := by
  simp only [Fl.roundQuotient, Nat.mul_div_mul_right _ _ hc,
    Nat.mul_mod_mul_right, ← Nat.mul_assoc, Nat.mul_lt_mul_right hc,
    Bool.beq_eq_decide_eq, Nat.mul_right_cancel_iff hc]

theorem roundedPayload_common_factor (a d c : Nat) (k : Int) (hc : 0 < c) :
    roundedPayload (a * c) (d * c) k = roundedPayload a d k := by
  by_cases hk : k ≥ 0
  · have he : (d * c) * 2 ^ k.toNat = (d * 2 ^ k.toNat) * c := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    simp only [roundedPayload, hk, ite_true, he, roundQuotient_common_factor a _ c hc]
  · have he : (a * c) * 2 ^ (-k).toNat = (a * 2 ^ (-k).toNat) * c := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    simp only [roundedPayload, hk, ite_false, he, roundQuotient_common_factor _ d c hc]

/-- Rational rounding is invariant under every positive common factor, even
when the rounded result underflows or overflows. -/
theorem roundRat_common_factor {f : Fmt} (n : Int) (d c : Nat) (s : Bool)
    (hd : 0 < d) (hc : 0 < c) :
    (Fl.roundRat (n * (c : Int)) (d * c) s : Fl f) = Fl.roundRat n d s := by
  have hd0 : d ≠ 0 := by omega
  have hdc0 : d * c ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hd hc)
  by_cases hn : n = 0
  · subst n
    simp only [Int.zero_mul, Fl.roundRat, beq_iff_eq, hd0, hdc0, ite_false, ite_true]
  have hcpos : (0 : Int) < c := Int.natCast_pos.mpr hc
  have hnc : n * (c : Int) ≠ 0 := Int.mul_ne_zero hn (by omega)
  have ha : 0 < n.natAbs := by omega
  have habs : (n * (c : Int)).natAbs = n.natAbs * c := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
  have hlog := floorLog2Rat_common_factor n.natAbs d c ha hd hc
  have hneg : n * (c : Int) < 0 ↔ n < 0 := by
    simpa only [Int.zero_mul] using (Int.mul_lt_mul_right (b := n) (c := 0) hcpos)
  have hsign : decide (n * (c : Int) < 0) = decide (n < 0) := by simp only [hneg]
  simp only [Fl.roundRat, beq_iff_eq, hd0, hdc0, hn, hnc, ite_false, habs, hlog, hsign]
  split
  · rfl
  · split
    · rfl
    · change (Fl.packRounded (decide (n < 0))
        (roundedPayload (n.natAbs * c) (d * c) (roundingScale f n d))
        (roundingScale f n d) : Fl f) =
        Fl.packRounded (decide (n < 0)) (roundedPayload n.natAbs d (roundingScale f n d))
          (roundingScale f n d)
      rw [roundedPayload_common_factor n.natAbs d c _ hc]

theorem roundRat_toRat_common_factor (T : FTy) (x : FV T) (c : Nat)
    (hf : x.isfinite = true) (hc : 0 < c) :
    (Fl.roundRat (x.toRat.1 * (c : Int)) (x.toRat.2 * c) x.signbit : FV T) = x := by
  rw [roundRat_common_factor x.toRat.1 x.toRat.2 c x.signbit
    (finite_denominator_positive x hf) hc]
  exact roundRat_toRat T x hf

/-- A nonzero representable value is never below the minimum subnormal scale. -/
theorem finite_nonzero_exponent_lower (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hn : x.toRat.1 ≠ 0) :
    1 - (T.fmt.bias : Int) - T.fmt.sb ≤ Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2 := by
  have hparts := dyadicPair_parts x.signbit (decodedSignificand x) (decodedScale x)
  rw [← toRat_dyadic x hf] at hparts
  have hm : 0 < decodedSignificand x := by
    by_cases hz : decodedSignificand x = 0
    · have ha : x.toRat.1.natAbs = 0 := by simpa only [hz, Nat.zero_mul] using hparts.1
      omega
    · omega
  have hlo := dyadic_exponent_ge (decodedSignificand x) 0 (decodedScale x)
    (show 2 ^ 0 ≤ decodedSignificand x by simp only [Nat.pow_zero]; omega)
  rw [← hparts.1, ← hparts.2] at hlo
  have hk := (decodedScale_bounds T x hf).1
  omega

end JuliaLean.Proofs.RemainingGaps.RoundTrip
