import JuliaLean.Proofs.RemainingGaps.Arithmetic.Rat
import JuliaLean.Proofs.RemainingGaps.Arithmetic.PackOrder

namespace JuliaLean.Proofs.RemainingGaps.RationalOrder

open JuliaLean JuliaLean.Promotion
open RationalRounding RationalScale FloatOrdering

theorem log2_monotone (a b : Nat) (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · subst a
    exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

theorem floorLog2Rat_self (d : Nat) : Fl.floorLog2Rat d d = 0 := by
  simp [Fl.floorLog2Rat]

/-- A positive rational below one has a strictly negative binary exponent. -/
theorem floorLog2Rat_negative (n d : Nat) (h : n < d) :
    Fl.floorLog2Rat n d < 0 := by
  have hl := log2_monotone n d (by omega)
  by_cases heq : n.log2 = d.log2
  · simp [Fl.floorLog2Rat, heq, h]
  · have hneg : (n.log2 : Int) - d.log2 < 0 := by omega
    have hnn : ¬ (n.log2 : Int) - d.log2 ≥ 0 := by omega
    simp only [Fl.floorLog2Rat, hnn, ite_false]
    split <;> omega

/-- A rational at least one has a nonnegative binary exponent. -/
theorem floorLog2Rat_nonnegative (n d : Nat) (h : d ≤ n) :
    0 ≤ Fl.floorLog2Rat n d := by
  have hl := log2_monotone d n h
  have he : (n.log2 : Int) - d.log2 ≥ 0 := by omega
  simp only [Fl.floorLog2Rat, he, ite_true]
  split
  · rename_i hb
    have hnz : (n.log2 : Int) - d.log2 ≠ 0 := by
      intro hz
      simp only [hz, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at hb
      omega
    omega
  · omega

/-- Equal positive numerator and denominator round to exactly one, regardless
of the common magnitude and the unused exact-zero sign. -/
theorem roundRat_self (T : FTy) (d : Nat) (zeroSign : Bool) (hd : 0 < d) :
    (Fl.roundRat (d : Int) d zeroSign : FV T) = Promotion.one T := by
  have hd0 : d ≠ 0 := by omega
  have hn0 : (d : Int) ≠ 0 := by omega
  have hsign : ¬ (d : Int) < 0 := by omega
  have hbias : (1 : Int) ≤ T.fmt.bias := by cases T <;> decide
  have hk : max (0 - (T.fmt.sb : Int)) (1 - (T.fmt.bias : Int) - T.fmt.sb) =
      -(T.fmt.sb : Int) := by omega
  have he : ¬ (0 : Int) ≥ (T.fmt.emax : Int) - T.fmt.bias := by cases T <;> decide
  have hu : ¬ (0 : Int) < -((T.fmt.bias : Int) + T.fmt.sb) - 1 := by cases T <;> decide
  have hkneg : ¬ -(T.fmt.sb : Int) ≥ 0 := by cases T <;> decide
  simp only [Fl.roundRat, beq_iff_eq, hd0, hn0, ite_false, hsign, decide_false,
    Int.natAbs_natCast, floorLog2Rat_self, he, hu, hk, hkneg, Int.neg_neg, Int.toNat_natCast]
  rw [Nat.mul_comm d (2 ^ T.fmt.sb), roundQuotient_exact _ d hd]
  cases T <;> decide

/-- Nearest rounding of any nonnegative rational at most one remains at most
one. This includes underflow and a carry at the boundary immediately below one. -/
theorem roundRat_at_most_one (T : FTy) (n : Int) (d : Nat)
    (hd : 0 < d) (hn : 0 ≤ n) (hnd : n ≤ d) :
    Fl.le (Fl.roundRat n d false : FV T) (Promotion.one T) = true := by
  by_cases hz : n = 0
  · subst n
    have hd0 : d ≠ 0 := by omega
    simpa only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true] using zero_le_one T
  · by_cases heq : n = (d : Int)
    · rw [heq, roundRat_self T d false hd]
      cases T <;> decide
    · have he := floorLog2Rat_negative n.natAbs d (by omega)
      have hd0 : d ≠ 0 := by omega
      have hsign : ¬ n < 0 := by omega
      have hlimit : (0 : Int) < (T.fmt.emax : Int) - T.fmt.bias := by cases T <;> decide
      have hover : ¬ Fl.floorLog2Rat n.natAbs d ≥ (T.fmt.emax : Int) - T.fmt.bias := by omega
      have hbias : (2 : Int) ≤ T.fmt.bias := by cases T <;> decide
      simp only [Fl.roundRat, beq_iff_eq, hd0, hz, ite_false, hsign, decide_false, hover]
      split
      · exact zero_le_one T
      · apply packRounded_at_most_one
        · apply scaled_roundQuotient_bound
          · exact hd
          · have := Int.le_max_left (Fl.floorLog2Rat n.natAbs d - T.fmt.sb)
              (1 - (T.fmt.bias : Int) - T.fmt.sb)
            omega
        · exact Int.le_max_right _ _
        · omega

/-- Rounding a positive rational at least one cannot move it below one,
including overflow to infinity. -/
theorem roundRat_at_least_one (T : FTy) (n : Int) (d : Nat) (zeroSign : Bool)
    (hd : 0 < d) (hnd : (d : Int) ≤ n) :
    Fl.le (Promotion.one T) (Fl.roundRat n d zeroSign : FV T) = true := by
  have hn : 0 < n := by omega
  have hnat : d ≤ n.natAbs := by omega
  have he := floorLog2Rat_nonnegative n.natAbs d hnat
  have hd0 : d ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hsign : ¬ n < 0 := by omega
  have hbias : (1 : Int) ≤ T.fmt.bias := by cases T <;> decide
  have huf : ¬ Fl.floorLog2Rat n.natAbs d < -((T.fmt.bias : Int) + T.fmt.sb) - 1 := by omega
  simp only [Fl.roundRat, beq_iff_eq, hd0, hn0, ite_false, hsign, decide_false]
  split
  · exact one_le_inf T
  · apply packRounded_at_least_one
    · apply scaled_roundQuotient_lower_bound
      · omega
      · exact hd
      · omega
    · apply scaled_roundQuotient_bound
      · exact hd
      · have := Int.le_max_left (Fl.floorLog2Rat n.natAbs d - T.fmt.sb)
          (1 - (T.fmt.bias : Int) - T.fmt.sb)
        omega
    · omega

end JuliaLean.Proofs.RemainingGaps.RationalOrder
