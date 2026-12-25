import JuliaLean.Proofs.RemainingGaps.Arithmetic.DecodedPacking
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Scale

namespace JuliaLean.Proofs.RemainingGaps.RationalError

open JuliaLean JuliaLean.Promotion
open DecodedPacking RationalRounding RationalScale

/-- Both signed sides of the half-spacing error bound, after clearing positive
denominators. The spacing at scale `k` is `2^k`; no real-number oracle occurs. -/
def HalfSpacingError (n : Int) (d : Nat) (r : Int × Nat) (k : Int) : Prop :=
  2 * (r.1 * (d : Int) - n * r.2) * (2 ^ (-k).toNat : Nat) ≤
      (d : Int) * r.2 * (2 ^ k.toNat : Nat) ∧
  2 * (n * r.2 - r.1 * (d : Int)) * (2 ^ (-k).toNat : Nat) ≤
      (d : Int) * r.2 * (2 ^ k.toNat : Nat)

/-- Exactly the scale selected in the supplied `Fl.roundRat` body. -/
def roundingScale (f : Fmt) (n : Int) (d : Nat) : Int :=
  max (Fl.floorLog2Rat n.natAbs d - f.sb) (1 - (f.bias : Int) - f.sb)

/-- Exactly the significand selected by the supplied scaling and rounding code. -/
def roundedPayload (a d : Nat) (k : Int) : Nat :=
  let scaled := if k ≥ 0 then (a, d * 2 ^ k.toNat) else (a * 2 ^ (-k).toNat, d)
  Fl.roundQuotient scaled.1 scaled.2

theorem signedMantissa_natAbs (n : Int) :
    signedMantissa (decide (n < 0)) n.natAbs = n := by
  by_cases hn : n < 0
  · simp only [signedMantissa, hn, decide_true, ite_true]
    rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_neg]
  · simp only [signedMantissa, hn, decide_false, Bool.false_eq_true, ite_false]
    exact Int.ofNat_natAbs_of_nonneg (by omega)

theorem signedMantissa_mul (s : Bool) (a b : Nat) :
    signedMantissa s (a * b) = signedMantissa s a * (b : Int) := by
  cases s <;> simp [signedMantissa, Int.neg_mul]

theorem signed_half_error (s : Bool) (a d q : Nat)
    (h : 2 * a ≤ (2 * q + 1) * d ∧ 2 * q * d ≤ 2 * a + d) :
    2 * (signedMantissa s q * (d : Int) - signedMantissa s a) ≤ d ∧
      2 * (signedMantissa s a - signedMantissa s q * (d : Int)) ≤ d := by
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at h
  cases s <;> simp only [signedMantissa, Bool.false_eq_true, ite_false, ite_true,
    Int.neg_mul, Int.mul_sub, Int.mul_neg, ← Int.natCast_mul]
  all_goals constructor <;> omega

/-- An exact decoded dyadic payload transfers the integral rounding bound to
the floating-point rational value, regardless of the input sign. -/
theorem decoded_half_error (s : Bool) (a d q : Nat) (k : Int) (r : Int × Nat)
    (hv : r.1 * (2 ^ (-k).toNat : Nat) =
      signedMantissa s q * (2 ^ k.toNat : Nat) * r.2)
    (hr : 2 * (a * 2 ^ (-k).toNat) ≤
        (2 * q + 1) * (d * 2 ^ k.toNat) ∧
      2 * q * (d * 2 ^ k.toNat) ≤
        2 * (a * 2 ^ (-k).toNat) + d * 2 ^ k.toNat) :
    HalfSpacingError (signedMantissa s a) d r k := by
  have hh := signed_half_error s (a * 2 ^ (-k).toNat) (d * 2 ^ k.toNat) q hr
  rw [signedMantissa_mul] at hh
  have hden : (0 : Int) ≤ r.2 := Int.natCast_nonneg _
  have h₁ := Int.mul_le_mul_of_nonneg_right hh.1 hden
  have h₂ := Int.mul_le_mul_of_nonneg_right hh.2 hden
  have he : (r.1 * (d : Int) - signedMantissa s a * r.2) *
      (2 ^ (-k).toNat : Nat) =
      (signedMantissa s q * ((d * 2 ^ k.toNat : Nat) : Int) -
        signedMantissa s a * (2 ^ (-k).toNat : Nat)) * r.2 := by
    calc
      _ = (r.1 * (2 ^ (-k).toNat : Nat)) * d -
          (signedMantissa s a * (2 ^ (-k).toNat : Nat)) * r.2 := by
        simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = _ := by
        rw [hv]
        simp only [Int.mul_sub, Int.natCast_mul,
          Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have he' : (signedMantissa s a * r.2 - r.1 * (d : Int)) *
      (2 ^ (-k).toNat : Nat) =
      (signedMantissa s a * (2 ^ (-k).toNat : Nat) -
        signedMantissa s q * ((d * 2 ^ k.toNat : Nat) : Int)) * r.2 := by
    calc
      _ = -((r.1 * (d : Int) - signedMantissa s a * r.2) *
          (2 ^ (-k).toNat : Nat)) := by
        rw [Int.neg_mul_eq_neg_mul, Int.neg_sub]
      _ = _ := by rw [he, Int.neg_mul_eq_neg_mul, Int.neg_sub]
  unfold HalfSpacingError
  constructor
  · rw [Int.mul_assoc, he]
    simpa only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h₁
  · rw [Int.mul_assoc, he']
    simpa only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h₂

theorem scaled_roundQuotient_half_error (a d : Nat) (k : Int) (hd : 0 < d) :
    let scaled := if k ≥ 0 then (a, d * 2 ^ k.toNat) else (a * 2 ^ (-k).toNat, d)
    let q := Fl.roundQuotient scaled.1 scaled.2
    2 * (a * 2 ^ (-k).toNat) ≤ (2 * q + 1) * (d * 2 ^ k.toNat) ∧
      2 * q * (d * 2 ^ k.toNat) ≤ 2 * (a * 2 ^ (-k).toNat) + d * 2 ^ k.toNat := by
  by_cases hk : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [hk, ite_true, hz, Nat.pow_zero, Nat.mul_one]
    exact roundQuotient_half_error a (d * 2 ^ k.toNat)
      (Nat.mul_pos hd (Nat.pow_pos (by decide)))
  · have hz : k.toNat = 0 := by omega
    simp only [hk, ite_false, hz, Nat.pow_zero, Nat.mul_one]
    exact roundQuotient_half_error (a * 2 ^ (-k).toNat) d hd

/-- A clamped scale either stays at the minimum subnormal scale or supplies a
normalized rounded significand. -/
theorem roundedPayload_normalized (a d sb : Nat) (minscale : Int)
    (ha : 0 < a) (hd : 0 < d) :
    let k := max (Fl.floorLog2Rat a d - sb) minscale
    2 ^ sb ≤ roundedPayload a d k ∨ k = minscale := by
  dsimp only
  by_cases hk : max (Fl.floorLog2Rat a d - sb) minscale = minscale
  · exact Or.inr hk
  · exact Or.inl (scaled_roundQuotient_lower_bound a d sb _ ha hd (by omega))

/-- The rounded body obeys the complete half-spacing bound whenever its packed
result is finite, including subnormals and the top finite binade. -/
theorem rounded_body_half_error {f : Fmt} (n : Int) (d : Nat)
    (hd : 0 < d) (hn : n ≠ 0)
    (hf : (Fl.packRounded (decide (n < 0))
      (roundedPayload n.natAbs d (roundingScale f n d))
      (roundingScale f n d) : Fl f).isfinite = true) :
    HalfSpacingError n d
      (Fl.packRounded (decide (n < 0))
        (roundedPayload n.natAbs d (roundingScale f n d))
        (roundingScale f n d) : Fl f).toRat (roundingScale f n d) := by
  have hb : roundedPayload n.natAbs d (roundingScale f n d) ≤ 2 ^ (f.sb + 1) :=
    scaled_roundQuotient_bound n.natAbs d f.sb _ hd (by unfold roundingScale; omega)
  have hk : 1 - (f.bias : Int) - f.sb ≤ roundingScale f n d := by
    unfold roundingScale
    omega
  have hnorm := roundedPayload_normalized n.natAbs d f.sb
    (1 - (f.bias : Int) - f.sb) (Int.natAbs_pos.mpr hn) hd
  have hv := packRounded_value_of_finite (decide (n < 0))
    (roundedPayload n.natAbs d (roundingScale f n d)) (roundingScale f n d) hb hk hnorm hf
  have hh := decoded_half_error (decide (n < 0)) n.natAbs d
    (roundedPayload n.natAbs d (roundingScale f n d)) (roundingScale f n d) _ hv
    (scaled_roundQuotient_half_error n.natAbs d (roundingScale f n d) hd)
  simpa only [signedMantissa_natAbs] using hh

theorem zero_pair_half_error (d : Nat) (r : Int × Nat) (k : Int) (hr : r.1 = 0) :
    HalfSpacingError 0 d r k := by
  unfold HalfSpacingError
  rw [hr]
  simp only [Int.zero_mul, Int.mul_zero, Int.sub_self]
  have hp : (0 : Int) ≤ (d : Int) * r.2 * (2 ^ k.toNat : Nat) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (Int.natCast_nonneg _)
  exact ⟨hp, hp⟩

theorem underflow_scaled_bound (T : FTy) (a d : Nat) (hd : 0 < d)
    (hu : Fl.floorLog2Rat a d < -((T.fmt.bias : Int) + T.fmt.sb) - 1) :
    let k := max (Fl.floorLog2Rat a d - T.fmt.sb)
      (1 - (T.fmt.bias : Int) - T.fmt.sb)
    2 * (a * 2 ^ (-k).toNat) ≤ d * 2 ^ k.toNat := by
  have he : max (Fl.floorLog2Rat a d - T.fmt.sb)
      (1 - (T.fmt.bias : Int) - T.fmt.sb) = 1 - (T.fmt.bias : Int) - T.fmt.sb := by omega
  dsimp only
  rw [he]
  let k : Int := 1 - (T.fmt.bias : Int) - T.fmt.sb
  change 2 * (a * 2 ^ (-k).toNat) ≤ d * 2 ^ k.toNat
  have hk : k < 0 := by cases T <;> decide
  have hk0 : k.toNat = 0 := by omega
  have hk20 : (k - 2).toNat = 0 := by omega
  have hpow : (-(k - 2)).toNat = (-k).toNat + 2 := by omega
  have hlog : Fl.floorLog2Rat a d ≤ k - 2 + (0 : Nat) := by dsimp [k]; omega
  have hb := scaled_numerator_lt a d 0 (k - 2) hd hlog
  simp only [hk20, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one,
    hpow, Nat.pow_add, ← Nat.mul_assoc] at hb
  rw [hk0, Nat.pow_zero, Nat.mul_one]
  omega

/-- The source's early-underflow zero branch also meets the same spacing bound. -/
theorem underflow_zero_half_error (T : FTy) (n : Int) (d : Nat) (hd : 0 < d)
    (hu : Fl.floorLog2Rat n.natAbs d < -((T.fmt.bias : Int) + T.fmt.sb) - 1) :
    HalfSpacingError n d (Fl.zero (decide (n < 0)) : FV T).toRat
      (roundingScale T.fmt n d) := by
  have hb := underflow_scaled_bound T n.natAbs d hd hu
  have hv : (Fl.zero (decide (n < 0)) : FV T).toRat.1 *
      (2 ^ (-(roundingScale T.fmt n d)).toNat : Nat) =
      signedMantissa (decide (n < 0)) 0 * (2 ^ (roundingScale T.fmt n d).toNat : Nat) *
        (Fl.zero (decide (n < 0)) : FV T).toRat.2 := by
    rw [zero_numerator]
    simp [signedMantissa]
  have hr : 2 * (n.natAbs * 2 ^ (-(roundingScale T.fmt n d)).toNat) ≤
        (2 * 0 + 1) * (d * 2 ^ (roundingScale T.fmt n d).toNat) ∧
      2 * 0 * (d * 2 ^ (roundingScale T.fmt n d).toNat) ≤
        2 * (n.natAbs * 2 ^ (-(roundingScale T.fmt n d)).toNat) +
          d * 2 ^ (roundingScale T.fmt n d).toNat := by
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    exact ⟨hb, Nat.zero_le _⟩
  have hh := decoded_half_error (decide (n < 0)) n.natAbs d 0
    (roundingScale T.fmt n d) (Fl.zero (decide (n < 0)) : FV T).toRat hv hr
  simpa only [signedMantissa_natAbs] using hh

/-- Every finite result of the complete supplied rational-rounding function is
within half a spacing of the exact input. This includes exact zero, signed
underflow zero, subnormal results, carry normalization, and either sign. -/
theorem roundRat_half_spacing (T : FTy) (n : Int) (d : Nat) (zeroSign : Bool)
    (hd : 0 < d) (hf : (Fl.roundRat n d zeroSign : FV T).isfinite = true) :
    HalfSpacingError n d (Fl.roundRat n d zeroSign : FV T).toRat
      (roundingScale T.fmt n d) := by
  have hd0 : d ≠ 0 := by omega
  by_cases hn : n = 0
  · subst n
    have he : (Fl.roundRat 0 d zeroSign : FV T) = Fl.zero zeroSign := by
      simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true]
    rw [he]
    exact zero_pair_half_error d _ _ (zero_numerator zeroSign)
  · by_cases ho : Fl.floorLog2Rat n.natAbs d ≥ (T.fmt.emax : Int) - T.fmt.bias
    · have he : (Fl.roundRat n d zeroSign : FV T) = Fl.inf (decide (n < 0)) := by
        simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, ho, ite_true]
      rw [he, inf_nonfinite] at hf
      contradiction
    · by_cases hu : Fl.floorLog2Rat n.natAbs d < -((T.fmt.bias : Int) + T.fmt.sb) - 1
      · have he : (Fl.roundRat n d zeroSign : FV T) = Fl.zero (decide (n < 0)) := by
          simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, ho, hu, ite_true]
        rw [he]
        exact underflow_zero_half_error T n d hd hu
      · have he : (Fl.roundRat n d zeroSign : FV T) =
            Fl.packRounded (decide (n < 0))
              (roundedPayload n.natAbs d (roundingScale T.fmt n d))
              (roundingScale T.fmt n d) := by
          simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, ho, hu,
            roundedPayload, roundingScale]
          rfl
        rw [he] at hf ⊢
        exact rounded_body_half_error n d hd hn hf

/-- The two signed inequalities are equivalently an absolute rational error
bound; here the final statement uses natural absolute values only. -/
theorem halfSpacingError_abs (n : Int) (d : Nat) (r : Int × Nat) (k : Int)
    (h : HalfSpacingError n d r k) :
    2 * (r.1 * (d : Int) - n * r.2).natAbs * 2 ^ (-k).toNat ≤
      d * r.2 * 2 ^ k.toNat := by
  unfold HalfSpacingError at h
  by_cases he : 0 ≤ r.1 * (d : Int) - n * r.2
  · apply Int.ofNat_le.mp
    simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg he]
    exact h.1
  · have he' : r.1 * (d : Int) - n * r.2 ≤ 0 := by omega
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos he', Int.neg_sub]
    exact h.2

/-- Absolute-error form: clearing denominators gives twice the absolute
rational error at most one spacing at the source-selected scale. -/
theorem roundRat_half_spacing_abs (T : FTy) (n : Int) (d : Nat) (zeroSign : Bool)
    (hd : 0 < d) (hf : (Fl.roundRat n d zeroSign : FV T).isfinite = true) :
    let r := (Fl.roundRat n d zeroSign : FV T).toRat
    let k := roundingScale T.fmt n d
    2 * (r.1 * (d : Int) - n * r.2).natAbs * 2 ^ (-k).toNat ≤
      d * r.2 * 2 ^ k.toNat :=
  halfSpacingError_abs n d _ _ (roundRat_half_spacing T n d zeroSign hd hf)

end JuliaLean.Proofs.RemainingGaps.RationalError
