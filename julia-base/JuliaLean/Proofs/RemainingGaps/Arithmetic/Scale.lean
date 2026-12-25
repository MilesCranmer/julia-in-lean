import JuliaLean.Proofs.RemainingGaps.Arithmetic.Rounding

namespace JuliaLean.Proofs.RemainingGaps.RationalScale

open JuliaLean JuliaLean.Promotion
open RationalRounding

theorem floorLog2Rat_le (n d : Nat) :
    Fl.floorLog2Rat n d ≤ (n.log2 : Int) - d.log2 := by
  simp only [Fl.floorLog2Rat]
  split <;> omega

/-- The logarithm difference supplies an upper bound after clearing the
denominator's binary scale. This avoids rational arithmetic or real logs. -/
theorem log2_ratio_upper (n d : Nat) (hd : 0 < d) :
    n * 2 ^ d.log2 < d * 2 ^ (n.log2 + 1) := by
  have hn : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hdl : 2 ^ d.log2 ≤ d := Nat.log2_self_le (by omega)
  have hs := Nat.mul_lt_mul_of_pos_right hn
    (Nat.pow_pos (n := d.log2) (by decide : 0 < (2 : Nat)))
  have hm := Nat.mul_le_mul_left (2 ^ (n.log2 + 1)) hdl
  exact Nat.lt_of_lt_of_le hs (by simpa only [Nat.mul_comm] using hm)

/-- The adjusted rational exponent is a strict upper binary bound. The
nonnegative shift by `log2 d + 1` makes this a statement in natural numbers. -/
theorem floorLog2Rat_shifted_upper (n d : Nat) (hd : 0 < d) :
    0 ≤ Fl.floorLog2Rat n d + d.log2 + 1 ∧
      n * 2 ^ d.log2 < d * 2 ^ (Fl.floorLog2Rat n d + d.log2 + 1).toNat := by
  have hbase := log2_ratio_upper n d hd
  unfold Fl.floorLog2Rat
  dsimp only
  generalize hdef : (n.log2 : Int) - d.log2 = e
  by_cases he : e ≥ 0
  · by_cases hb : n < d * 2 ^ e.toNat
    · have hsum : e.toNat + d.log2 = n.log2 := by omega
      have heq : e - 1 + d.log2 + 1 = (n.log2 : Int) := by omega
      have hs := Nat.mul_lt_mul_of_pos_right hb
        (Nat.pow_pos (n := d.log2) (by decide : 0 < (2 : Nat)))
      simp only [he, ite_true, hb]
      rw [heq]
      constructor
      · omega
      · simpa only [Nat.mul_assoc, ← Nat.pow_add, hsum, Int.toNat_natCast] using hs
    · have heq : e + d.log2 + 1 = (n.log2 : Int) + 1 := by omega
      simp only [he, ite_true, hb, ite_false]
      rw [heq]
      exact ⟨by omega, hbase⟩
  · by_cases hb : n * 2 ^ (-e).toNat < d
    · have hsum : (-e).toNat + n.log2 = d.log2 := by omega
      have heq : e - 1 + d.log2 + 1 = (n.log2 : Int) := by omega
      have hs := Nat.mul_lt_mul_of_pos_right hb
        (Nat.pow_pos (n := n.log2) (by decide : 0 < (2 : Nat)))
      simp only [he, ite_false, hb, ite_true]
      rw [heq]
      constructor
      · omega
      · simpa only [Nat.mul_assoc, ← Nat.pow_add, hsum, Int.toNat_natCast] using hs
    · have heq : e + d.log2 + 1 = (n.log2 : Int) + 1 := by omega
      simp only [he, ite_false, hb]
      rw [heq]
      exact ⟨by omega, hbase⟩

/-- Any scale at least `floorLog2Rat n d - p` puts the scaled exact
significand below `2^(p+1)`, in either sign of the integer scale. -/
theorem scaled_numerator_lt (n d p : Nat) (k : Int) (hd : 0 < d)
    (hk : Fl.floorLog2Rat n d ≤ k + p) :
    n * 2 ^ (-k).toNat < (d * 2 ^ k.toNat) * 2 ^ (p + 1) := by
  obtain ⟨hpos, hupper⟩ := floorLog2Rat_shifted_upper n d hd
  have hparts := Int.toNat_sub_toNat_neg k
  have hexp : (Fl.floorLog2Rat n d + d.log2 + 1).toNat + (-k).toNat ≤
      d.log2 + k.toNat + (p + 1) := by omega
  have hs := Nat.mul_lt_mul_of_pos_right hupper
    (Nat.pow_pos (n := (-k).toNat) (by decide : 0 < (2 : Nat)))
  have hs' : n * 2 ^ (d.log2 + (-k).toNat) <
      d * 2 ^ ((Fl.floorLog2Rat n d + d.log2 + 1).toNat + (-k).toNat) := by
    simpa only [Nat.pow_add, Nat.mul_assoc] using hs
  have hm := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
  have hf := Nat.lt_of_lt_of_le hs' hm
  have hc : (n * 2 ^ (-k).toNat) * 2 ^ d.log2 <
      ((d * 2 ^ k.toNat) * 2 ^ (p + 1)) * 2 ^ d.log2 := by
    simpa only [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hf
  exact Nat.lt_of_mul_lt_mul_right hc

/-- Rounding to an adjacent integer cannot exceed an integral strict bound. -/
theorem roundQuotient_le_of_lt (n d b : Nat) (hd : 0 < d) (h : n < d * b) :
    Fl.roundQuotient n d ≤ b := by
  have hdiv : n / d < b := (Nat.div_lt_iff_lt_mul hd).mpr
    (by simpa only [Nat.mul_comm] using h)
  rcases roundQuotient_adjacent n d with hr | hr <;> omega

/-- The rounded significand stays within the carry bit for any precision and
any larger scale, including the clamped scale used for subnormal outputs. -/
theorem scaled_roundQuotient_bound (n d p : Nat) (k : Int) (hd : 0 < d)
    (hk : Fl.floorLog2Rat n d ≤ k + p) :
    let scaled := if k ≥ 0 then (n, d * 2 ^ k.toNat) else (n * 2 ^ (-k).toNat, d)
    Fl.roundQuotient scaled.1 scaled.2 ≤ 2 ^ (p + 1) := by
  have hb := scaled_numerator_lt n d p k hd hk
  by_cases he : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [he, ite_true]
    apply roundQuotient_le_of_lt
    · exact Nat.mul_pos hd (Nat.pow_pos (by decide))
    · simpa only [hz, Nat.pow_zero, Nat.mul_one] using hb
  · have hz : k.toNat = 0 := by omega
    simp only [he, ite_false]
    apply roundQuotient_le_of_lt
    · exact hd
    · simpa only [hz, Nat.pow_zero, Nat.mul_one] using hb

/-- The adjusted exponent also supplies a lower binary bound. A common shift
keeps every exponent natural even for arbitrarily small positive ratios. -/
theorem floorLog2Rat_shifted_lower (n d : Nat) (hn : 0 < n) :
    d * 2 ^ (Fl.floorLog2Rat n d + d.log2 + 1).toNat ≤
      n * 2 ^ (d.log2 + 1) := by
  have hbase := Nat.le_of_lt (log2_ratio_upper d n hn)
  unfold Fl.floorLog2Rat
  dsimp only
  generalize hdef : (n.log2 : Int) - d.log2 = e
  by_cases he : e ≥ 0
  · by_cases hb : n < d * 2 ^ e.toNat
    · have heq : e - 1 + d.log2 + 1 = (n.log2 : Int) := by omega
      simp only [he, ite_true, hb]
      rw [heq]
      exact hbase
    · have hsum : e.toNat + (d.log2 + 1) = n.log2 + 1 := by omega
      have heq : e + d.log2 + 1 = (n.log2 : Int) + 1 := by omega
      have hb' : d * 2 ^ e.toNat ≤ n := by omega
      have hs := Nat.mul_le_mul_right (2 ^ (d.log2 + 1)) hb'
      simp only [he, ite_true, hb, ite_false]
      rw [heq]
      simpa only [Nat.mul_assoc, ← Nat.pow_add, hsum, Int.toNat_natCast_add_one] using hs
  · by_cases hb : n * 2 ^ (-e).toNat < d
    · have heq : e - 1 + d.log2 + 1 = (n.log2 : Int) := by omega
      simp only [he, ite_false, hb, ite_true]
      rw [heq]
      exact hbase
    · have hsum : (-e).toNat + (n.log2 + 1) = d.log2 + 1 := by omega
      have heq : e + d.log2 + 1 = (n.log2 : Int) + 1 := by omega
      have hb' : d ≤ n * 2 ^ (-e).toNat := by omega
      have hs := Nat.mul_le_mul_right (2 ^ (n.log2 + 1)) hb'
      simp only [he, ite_false, hb]
      rw [heq]
      simpa only [Nat.mul_assoc, ← Nat.pow_add, hsum, Int.toNat_natCast_add_one] using hs

/-- Scaling at most `floorLog2Rat n d - p` leaves the exact significand at
least `2^p`; the statement is uniform in positive and negative scales. -/
theorem scaled_numerator_ge (n d p : Nat) (k : Int) (hn : 0 < n) (hd : 0 < d)
    (hk : k + p ≤ Fl.floorLog2Rat n d) :
    (d * 2 ^ k.toNat) * 2 ^ p ≤ n * 2 ^ (-k).toNat := by
  have hpos := (floorLog2Rat_shifted_upper n d hd).1
  have hlower := floorLog2Rat_shifted_lower n d hn
  have hparts := Int.toNat_sub_toNat_neg k
  have hexp : k.toNat + p + (d.log2 + 1) ≤
      (Fl.floorLog2Rat n d + d.log2 + 1).toNat + (-k).toNat := by omega
  have hs := Nat.mul_le_mul_right (2 ^ (-k).toNat) hlower
  have hs' : d * 2 ^ ((Fl.floorLog2Rat n d + d.log2 + 1).toNat + (-k).toNat) ≤
      n * 2 ^ (d.log2 + 1 + (-k).toNat) := by
    simpa only [Nat.pow_add, Nat.mul_assoc] using hs
  have hm := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
  have hf := Nat.le_trans hm hs'
  have hc : ((d * 2 ^ k.toNat) * 2 ^ p) * 2 ^ (d.log2 + 1) ≤
      (n * 2 ^ (-k).toNat) * 2 ^ (d.log2 + 1) := by
    simpa only [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hf
  exact Nat.le_of_mul_le_mul_right hc (Nat.pow_pos (by decide))

theorem roundQuotient_ge_of_le (n d b : Nat) (hd : 0 < d) (h : d * b ≤ n) :
    b ≤ Fl.roundQuotient n d := by
  have hdiv : b ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr
    (by simpa only [Nat.mul_comm] using h)
  rcases roundQuotient_adjacent n d with hr | hr <;> omega

/-- The lower significand bound survives nearest-integer rounding. -/
theorem scaled_roundQuotient_lower_bound (n d p : Nat) (k : Int)
    (hn : 0 < n) (hd : 0 < d) (hk : k + p ≤ Fl.floorLog2Rat n d) :
    let scaled := if k ≥ 0 then (n, d * 2 ^ k.toNat) else (n * 2 ^ (-k).toNat, d)
    2 ^ p ≤ Fl.roundQuotient scaled.1 scaled.2 := by
  have hb := scaled_numerator_ge n d p k hn hd hk
  by_cases he : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [he, ite_true]
    apply roundQuotient_ge_of_le
    · exact Nat.mul_pos hd (Nat.pow_pos (by decide))
    · simpa only [hz, Nat.pow_zero, Nat.mul_one] using hb
  · have hz : k.toNat = 0 := by omega
    simp only [he, ite_false]
    apply roundQuotient_ge_of_le
    · exact hd
    · simpa only [hz, Nat.pow_zero, Nat.mul_one] using hb

end JuliaLean.Proofs.RemainingGaps.RationalScale
