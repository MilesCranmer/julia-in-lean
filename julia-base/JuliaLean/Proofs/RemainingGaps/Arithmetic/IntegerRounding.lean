import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatError
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatOrder

namespace JuliaLean.Proofs.RemainingGaps.IntegerRounding

open JuliaLean JuliaLean.Promotion
open RationalError RationalRounding RationalScale RationalOrder DecodedPacking FloatPacking

/-- Cancelling a positive exact denominator preserves the signed significand. -/
theorem signed_integer_ratio (z : Int) (d : Nat) (hd : 0 < d) :
    signedMantissa (decide (z * (d : Int) < 0)) z.natAbs = z := by
  have h := signedMantissa_natAbs (z * (d : Int))
  rw [Int.natAbs_mul, Int.natAbs_natCast, signedMantissa_mul] at h
  exact Int.eq_of_mul_eq_mul_right (by omega : (d : Int) ≠ 0) h

/-- An integer ratio strictly below a power of two has a smaller binary
exponent, even when its numerator and denominator share an arbitrary factor. -/
theorem integer_ratio_exponent_lt (a d p : Nat) (ha : 0 < a) (hd : 0 < d)
    (hb : a < 2 ^ p) : Fl.floorLog2Rat (a * d) d < p := by
  by_cases he : Fl.floorLog2Rat (a * d) d < p
  · exact he
  · have hs := scaled_numerator_ge (a * d) d p 0 (Nat.mul_pos ha hd) hd (by omega)
    simp only [Int.toNat_zero, Int.neg_zero, Nat.pow_zero, Nat.mul_one] at hs
    have hh : 2 ^ p ≤ a := Nat.le_of_mul_le_mul_right
      (by simpa only [Nat.mul_comm] using hs) hd
    omega

theorem integer_ratio_exponent_le (a d p : Nat) (ha : 0 < a) (hd : 0 < d)
    (hb : a ≤ 2 ^ p) : Fl.floorLog2Rat (a * d) d ≤ p := by
  have hp : 0 < 2 ^ p := Nat.pow_pos (by decide)
  have hs := integer_ratio_exponent_lt a d (p + 1) ha hd (by rw [Nat.pow_succ]; omega)
  omega

/-- A nonpositive scale rounds an integer ratio without changing any bit of
the scaled integer significand. -/
theorem payload_integer_nonpositive (a d : Nat) (k : Int) (hd : 0 < d) (hk : k ≤ 0) :
    roundedPayload (a * d) d k = a * 2 ^ (-k).toNat := by
  by_cases hk0 : k = 0
  · subst k
    simpa only [roundedPayload, Int.le_refl, ite_true, Int.toNat_zero,
      Int.neg_zero, Nat.pow_zero, Nat.mul_one] using roundQuotient_exact a d hd
  · have hneg : ¬k ≥ 0 := by omega
    simp only [roundedPayload, hneg, ite_false]
    have he : (a * d) * 2 ^ (-k).toNat = (a * 2 ^ (-k).toNat) * d := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [he, roundQuotient_exact _ d hd]

theorem payload_integer_endpoint (p d : Nat) (hd : 0 < d) :
    roundedPayload (2 ^ (p + 1) * d) d 1 = 2 ^ p := by
  change Fl.roundQuotient (2 ^ (p + 1) * d) (d * 2) = 2 ^ p
  have he : 2 ^ (p + 1) * d = 2 ^ p * (d * 2) := by
    simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
  rw [he, roundQuotient_exact _ _ (Nat.mul_pos hd (by decide))]

/-- The complete supplied rational-rounding operation represents every integer
up to and including the exact-integer limit, with an arbitrary positive common
denominator. Both signs and the two exact-zero signs are included. -/
theorem roundRat_integer_exact (T : FTy) (z : Int) (d : Nat) (zeroSign : Bool)
    (hd : 0 < d) (hz : z.natAbs ≤ 2 ^ (T.fmt.sb + 1)) :
    let r : FV T := Fl.roundRat (z * (d : Int)) d zeroSign
    r.isfinite = true ∧ r.toRat.1 = z * r.toRat.2 := by
  have hd0 : d ≠ 0 := by omega
  by_cases hz0 : z = 0
  · subst z
    simp only [Int.zero_mul, Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true]
    constructor
    · cases T <;> cases zeroSign <;> decide
    · exact zero_numerator zeroSign
  · have ha : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
    have hn : z * (d : Int) ≠ 0 := Int.mul_ne_zero hz0 (by omega)
    have habs : (z * (d : Int)).natAbs = z.natAbs * d := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    let e := Fl.floorLog2Rat (z.natAbs * d) d
    let k := max (e - T.fmt.sb) (1 - (T.fmt.bias : Int) - T.fmt.sb)
    let q := roundedPayload (z.natAbs * d) d k
    let s := decide (z * (d : Int) < 0)
    let r : FV T := Fl.packRounded s q k
    have helo : 0 ≤ e := floorLog2Rat_nonnegative _ d
      (by simpa only [Nat.mul_comm] using Nat.le_mul_of_pos_left d ha)
    have hehi : e ≤ (T.fmt.sb : Int) + 1 := by
      have he := integer_ratio_exponent_le z.natAbs d (T.fmt.sb + 1) ha hd hz
      simpa only [Int.natCast_add, Int.natCast_one] using he
    have hfmt : (1 : Int) ≤ T.fmt.bias ∧
        (T.fmt.bias : Int) + T.fmt.sb + 2 < T.fmt.emax := by
      cases T <;> decide
    have hmin : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ 0 := by omega
    have hklo : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k := by dsimp [k]; omega
    have hkhi : k ≤ 1 := by dsimp [k]; omega
    have hi : k + 1 + T.fmt.bias + T.fmt.sb < T.fmt.emax := by omega
    have ho : ¬e ≥ (T.fmt.emax : Int) - T.fmt.bias := by omega
    have hu : ¬e < -((T.fmt.bias : Int) + T.fmt.sb) - 1 := by omega
    have hresult : (Fl.roundRat (z * (d : Int)) d zeroSign : FV T) = r := by
      simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, habs]
      change (if e ≥ (T.fmt.emax : Int) - T.fmt.bias then _ else
        if e < -((T.fmt.bias : Int) + T.fmt.sb) - 1 then _ else _) = r
      simp only [ho, hu, ite_false]
      rfl
    have hq : q ≤ 2 ^ (T.fmt.sb + 1) :=
      scaled_roundQuotient_bound (z.natAbs * d) d T.fmt.sb k hd (by dsimp [k]; omega)
    have hnorm : 2 ^ T.fmt.sb ≤ q ∨ k = 1 - (T.fmt.bias : Int) - T.fmt.sb :=
      roundedPayload_normalized (z.natAbs * d) d T.fmt.sb
        (1 - (T.fmt.bias : Int) - T.fmt.sb) (Nat.mul_pos ha hd) hd
    have hfinite : r.isfinite = true := packRounded_finite T s q k hq hklo hi
    have hv := packRounded_value (f := T.fmt) s q k hq hklo hi hnorm
    have hsign : signedMantissa s z.natAbs = z := signed_integer_ratio z d hd
    rw [hresult]
    refine ⟨hfinite, ?_⟩
    by_cases hk : k ≤ 0
    · have hk0 : k.toNat = 0 := by omega
      have hqeq : q = z.natAbs * 2 ^ (-k).toNat := payload_integer_nonpositive _ d k hd hk
      change r.toRat.1 * (2 ^ (-k).toNat : Nat) =
        signedMantissa s q * (2 ^ k.toNat : Nat) * r.toRat.2 at hv
      rw [hqeq, signedMantissa_mul, hsign, hk0, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hv
      apply Int.eq_of_mul_eq_mul_right
        (a := ((2 ^ (-k).toNat : Nat) : Int)) (by
          have hp : 0 < 2 ^ (-k).toNat := Nat.pow_pos (by decide)
          omega)
      simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hv
    · have hk1 : k = 1 := by omega
      have hzeq : z.natAbs = 2 ^ (T.fmt.sb + 1) := by
        by_cases heq : z.natAbs = 2 ^ (T.fmt.sb + 1)
        · exact heq
        · have hb := integer_ratio_exponent_lt z.natAbs d (T.fmt.sb + 1) ha hd (by omega)
          dsimp [k, e] at hk1
          omega
      have hqeq : q = 2 ^ T.fmt.sb := by
        dsimp [q]
        rw [hk1, hzeq]
        exact payload_integer_endpoint T.fmt.sb d hd
      change r.toRat.1 * (2 ^ (-k).toNat : Nat) =
        signedMantissa s q * (2 ^ k.toNat : Nat) * r.toRat.2 at hv
      rw [hk1, hqeq] at hv
      have hs : signedMantissa s (2 ^ T.fmt.sb) * 2 = z := by
        rw [hzeq, Nat.pow_succ, signedMantissa_mul] at hsign
        exact hsign
      have hneg : (-1 : Int).toNat = 0 := rfl
      have hpos : (1 : Int).toNat = 1 := rfl
      simp only [hneg, hpos, Nat.pow_zero, Nat.pow_one, Int.natCast_one, Int.mul_one] at hv
      change r.toRat.1 = signedMantissa s (2 ^ T.fmt.sb) * 2 * r.toRat.2 at hv
      rw [hs] at hv
      exact hv

theorem roundRat_integer (T : FTy) (z : Int) (zeroSign : Bool)
    (hz : z.natAbs ≤ 2 ^ (T.fmt.sb + 1)) :
    let r : FV T := Fl.roundRat z 1 zeroSign
    r.isfinite = true ∧ r.toRat.1 = z * r.toRat.2 := by
  simpa only [Int.natCast_one, Int.mul_one] using
    roundRat_integer_exact T z 1 zeroSign (by decide) hz

/-- The same exact conversion theorem over the source float module's own type
index, so source arithmetic proofs need no separate representation bridge. -/
theorem roundRat_integer_exact_base (T : JuliaLean.base.float.FTy)
    (z : Int) (d : Nat) (zeroSign : Bool) (hd : 0 < d)
    (hz : z.natAbs ≤ 2 ^ (T.fmt.sb + 1)) :
    let r : JuliaLean.base.float.FV T := Fl.roundRat (z * (d : Int)) d zeroSign
    r.isfinite = true ∧ r.toRat.1 = z * r.toRat.2 := by
  cases T with
  | f16 => exact roundRat_integer_exact .f16 z d zeroSign hd hz
  | f32 => exact roundRat_integer_exact .f32 z d zeroSign hd hz
  | f64 => exact roundRat_integer_exact .f64 z d zeroSign hd hz

theorem roundRat_integer_base (T : JuliaLean.base.float.FTy) (z : Int) (zeroSign : Bool)
    (hz : z.natAbs ≤ 2 ^ (T.fmt.sb + 1)) :
    let r : JuliaLean.base.float.FV T := Fl.roundRat z 1 zeroSign
    r.isfinite = true ∧ r.toRat.1 = z * r.toRat.2 := by
  simpa only [Int.natCast_one, Int.mul_one] using
    roundRat_integer_exact_base T z 1 zeroSign (by decide) hz

end JuliaLean.Proofs.RemainingGaps.IntegerRounding
