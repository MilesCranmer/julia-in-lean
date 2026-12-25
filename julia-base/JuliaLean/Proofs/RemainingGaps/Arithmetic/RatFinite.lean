import JuliaLean.Proofs.RemainingGaps.Arithmetic.Rat

namespace JuliaLean.Proofs.RemainingGaps.RationalFinite

open JuliaLean JuliaLean.Promotion
open RationalScale RationalRounding FloatPacking

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

/-- The exact integer magnitude of the largest finite value of a format. -/
def maxFiniteMagnitude (T : FTy) : Nat :=
  (2 ^ (T.fmt.sb + 1) - 1) *
    2 ^ ((T.fmt.emax : Int) - T.fmt.bias - T.fmt.sb - 1).toNat

theorem floorLog2Rat_lt_of_lt_pow (n d b : Nat) (hn : 0 < n) (_hd : 0 < d)
    (h : n < d * 2 ^ b) : Fl.floorLog2Rat n d < (b : Int) := by
  have hlo := floorLog2Rat_shifted_lower n d hn
  have hu := Nat.mul_lt_mul_of_pos_right h
    (Nat.pow_pos (n := d.log2 + 1) (by decide : 0 < (2 : Nat)))
  have hu' : n * 2 ^ (d.log2 + 1) < d * 2 ^ (b + (d.log2 + 1)) := by
    simpa only [Nat.pow_add, Nat.mul_assoc] using hu
  have hb := Nat.lt_of_le_of_lt hlo hu'
  have hp := Nat.lt_of_mul_lt_mul_left hb
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp hp
  omega

/-- Nearest rounding respects an inclusive integral upper bound. -/
theorem roundQuotient_le_of_le (n d b : Nat) (hd : 0 < d) (h : n ≤ d * b) :
    Fl.roundQuotient n d ≤ b := by
  by_cases he : n = d * b
  · rw [he, Nat.mul_comm d b, roundQuotient_exact b d hd]
    exact Nat.le_refl b
  · exact roundQuotient_le_of_lt n d b hd (by omega)

/-- In the absence of a significand carry, the final finite binade is safe. -/
theorem packRounded_finite_no_carry (T : FTy) (s : Bool) (q : Nat) (k : Int)
    (hq : q < 2 ^ (T.fmt.sb + 1))
    (hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k)
    (hi : k + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    (Fl.packRounded s q k : FV T).isfinite = true := by
  by_cases hz : q = 0
  · subst q
    exact zero_finite T s
  · have hc : ¬ q ≥ 2 ^ (T.fmt.sb + 1) := by omega
    have he : ¬ k + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax := by omega
    simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, he]
    exact magnitude_finite T s _
      (finite_magnitude_strict T q (k + T.fmt.bias + T.fmt.sb) hq (by omega) hi)

theorem maxFiniteMagnitude_lt_next_binade (T : FTy) :
    maxFiniteMagnitude T < 2 ^ ((T.fmt.emax : Int) - T.fmt.bias).toNat := by
  cases T <;> decide

/-- Every exact rational no larger in magnitude than the largest finite
representable value rounds finitely, including the entire final binade. -/
theorem roundRat_finite_of_maxFiniteBound (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hb : n.natAbs ≤ d * maxFiniteMagnitude T) :
    (Fl.roundRat n d s : FV T).isfinite = true := by
  have hd0 : d ≠ 0 := by omega
  by_cases hn : n = 0
  · subst n
    simpa only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true] using zero_finite T s
  have hna : 0 < n.natAbs := by omega
  have hb' := Nat.lt_of_le_of_lt hb
    (Nat.mul_lt_mul_of_pos_left (maxFiniteMagnitude_lt_next_binade T) hd)
  have he' := floorLog2Rat_lt_of_lt_pow n.natAbs d
    ((T.fmt.emax : Int) - T.fmt.bias).toNat hna hd hb'
  have hformat : 0 ≤ (T.fmt.emax : Int) - T.fmt.bias := by cases T <;> decide
  have he : Fl.floorLog2Rat n.natAbs d < (T.fmt.emax : Int) - T.fmt.bias := by omega
  by_cases hm : Fl.floorLog2Rat n.natAbs d + 1 < (T.fmt.emax : Int) - T.fmt.bias
  · exact roundRat_finite_of_exponent T n d s hd hm
  have hetop : Fl.floorLog2Rat n.natAbs d = (T.fmt.emax : Int) - T.fmt.bias - 1 := by omega
  let k : Int := (T.fmt.emax : Int) - T.fmt.bias - T.fmt.sb - 1
  have hk0 : 0 ≤ k := by cases T <;> decide
  have hkmin : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k := by cases T <;> decide
  have hk : max (Fl.floorLog2Rat n.natAbs d - T.fmt.sb)
      (1 - (T.fmt.bias : Int) - T.fmt.sb) = k := by omega
  have hki : k + T.fmt.bias + T.fmt.sb < T.fmt.emax := by dsimp [k]; omega
  have hqn : n.natAbs ≤ (d * 2 ^ k.toNat) * (2 ^ (T.fmt.sb + 1) - 1) := by
    simpa only [maxFiniteMagnitude, k, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hb
  have hqle := roundQuotient_le_of_le n.natAbs (d * 2 ^ k.toNat)
    (2 ^ (T.fmt.sb + 1) - 1) (Nat.mul_pos hd (Nat.pow_pos (by decide))) hqn
  have hp : 0 < 2 ^ (T.fmt.sb + 1) := Nat.pow_pos (by decide)
  have hq : Fl.roundQuotient n.natAbs (d * 2 ^ k.toNat) < 2 ^ (T.fmt.sb + 1) := by omega
  have hover : ¬ Fl.floorLog2Rat n.natAbs d ≥ (T.fmt.emax : Int) - T.fmt.bias := by omega
  have hunder : ¬ Fl.floorLog2Rat n.natAbs d < -((T.fmt.bias : Int) + T.fmt.sb) - 1 := by omega
  simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, hover, hunder, hk, hk0, ite_true]
  exact packRounded_finite_no_carry T _ _ k hq hkmin hki

end JuliaLean.Proofs.RemainingGaps.RationalFinite
