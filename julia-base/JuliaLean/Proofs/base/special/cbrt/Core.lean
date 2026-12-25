import JuliaLean.base.special.cbrt
import JuliaLean.base.floatfuncs

set_option maxRecDepth 16384

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean

theorem cbrtI_mulSign (n m : Int) (nonzeroN : n ≠ 0) (nonzeroM : m ≠ 0) :
    decide (n * m < 0) = (decide (n < 0) != decide (m < 0)) := by
  by_cases negativeN : n < 0
  · by_cases negativeM : m < 0
    · have positive := Int.mul_pos_of_neg_of_neg negativeN negativeM
      have nonnegative : ¬ n * m < 0 := by omega
      simp [negativeN, negativeM, nonnegative]
    · have positiveM : 0 < m := by omega
      have negative := Int.mul_neg_of_neg_of_pos negativeN positiveM
      simp [negativeN, negativeM, negative]
  · have positiveN : 0 < n := by omega
    by_cases negativeM : m < 0
    · have negative := Int.mul_neg_of_pos_of_neg positiveN negativeM
      simp [negativeN, negativeM, negative]
    · have positiveM : 0 < m := by omega
      have positive := Int.mul_pos positiveN positiveM
      have nonnegative : ¬ n * m < 0 := by omega
      simp [negativeN, negativeM, nonnegative]

theorem cbrtI_sameSignSum (n m : Int) (a b : Nat) (sign : Bool)
    (nonzeroN : n ≠ 0) (nonzeroM : m ≠ 0) (positiveA : 0 < a) (positiveB : 0 < b)
    (signN : decide (n < 0) = sign) (signM : decide (m < 0) = sign) :
    (n * (b : Int) + m * (a : Int)).natAbs = n.natAbs * b + m.natAbs * a ∧
      decide (n * (b : Int) + m * (a : Int) < 0) = sign := by
  have aPositive : (0 : Int) < (a : Int) := by omega
  have bPositive : (0 : Int) < (b : Int) := by omega
  cases sign with
  | false =>
    have nPositive : 0 < n := by
      simp only [decide_eq_false_iff_not] at signN
      omega
    have mPositive : 0 < m := by
      simp only [decide_eq_false_iff_not] at signM
      omega
    have leftPositive := Int.mul_pos nPositive bPositive
    have rightPositive := Int.mul_pos mPositive aPositive
    have sumPositive : 0 < n * (b : Int) + m * (a : Int) := by omega
    have absN := Int.natAbs_of_nonneg (show 0 ≤ n by omega)
    have absM := Int.natAbs_of_nonneg (show 0 ≤ m by omega)
    have absSum := Int.natAbs_of_nonneg
      (show 0 ≤ n * (b : Int) + m * (a : Int) by omega)
    have castEquality : ((n * (b : Int) + m * (a : Int)).natAbs : Int) =
        ((n.natAbs * b + m.natAbs * a : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, absN, absM, absSum]
    constructor
    · omega
    · simp only [decide_eq_false_iff_not]
      omega
  | true =>
    have nNegative : n < 0 := by simpa only [decide_eq_true_eq] using signN
    have mNegative : m < 0 := by simpa only [decide_eq_true_eq] using signM
    have leftNegative := Int.mul_neg_of_neg_of_pos nNegative bPositive
    have rightNegative := Int.mul_neg_of_neg_of_pos mNegative aPositive
    have sumNegative : n * (b : Int) + m * (a : Int) < 0 := by omega
    have absN := Int.ofNat_natAbs_of_nonpos (show n ≤ 0 by omega)
    have absM := Int.ofNat_natAbs_of_nonpos (show m ≤ 0 by omega)
    have absSum := Int.ofNat_natAbs_of_nonpos
      (show n * (b : Int) + m * (a : Int) ≤ 0 by omega)
    have castEquality : ((n * (b : Int) + m * (a : Int)).natAbs : Int) =
        ((n.natAbs * b + m.natAbs * a : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, absN, absM, absSum,
        Int.neg_add, Int.neg_mul]
    constructor
    · omega
    · simpa only [decide_eq_true_eq] using sumNegative

theorem cbrtI_divSign (n m : Int) (b : Nat)
    (nonzeroN : n ≠ 0) (nonzeroM : m ≠ 0) (positiveB : 0 < b) :
    decide ((if m < 0 then -(n * (b : Int)) else n * (b : Int)) < 0) =
      (decide (n < 0) != decide (m < 0)) := by
  have bPositive : (0 : Int) < (b : Int) := by omega
  by_cases negativeN : n < 0
  · have productNegative := Int.mul_neg_of_neg_of_pos negativeN bPositive
    by_cases negativeM : m < 0
    · simp [negativeN, negativeM]
      omega
    · simp [negativeN, negativeM, productNegative]
  · have positiveN : 0 < n := by omega
    have productPositive := Int.mul_pos positiveN bPositive
    by_cases negativeM : m < 0
    · simp [negativeN, negativeM]
      omega
    · have nonnegative : ¬ n * (b : Int) < 0 := by omega
      simp [negativeN, negativeM, nonnegative]

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean JuliaLean.Promotion JuliaLean.C JuliaLean.MathCov
open JuliaLean.base.int JuliaLean.base.floatfuncs

theorem cbrtSWidth (f : Fmt) : 2 ^ f.width = 2 * 2 ^ (f.eb + f.sb) := by
  rw [Fmt.width, show 1 + f.eb + f.sb = f.eb + f.sb + 1 by omega,
    Nat.pow_succ, Nat.mul_comm]

theorem cbrtSBitsOfBits {f : Fmt} (v : Nat) :
    (Fl.ofBits v : Fl f).toBits = v % 2 ^ f.width := rfl

theorem cbrtSSplit {f : Fmt} (x : Fl f) :
    x.toBits = (if x.signbit then 2 ^ (f.eb + f.sb) else 0) + x.magnitude ∧
    x.magnitude < 2 ^ (f.eb + f.sb) := by
  have h : x.toBits < 2 * 2 ^ (f.eb + f.sb) := by
    have h1 := x.bits.isLt
    have h2 := cbrtSWidth f
    have h3 : x.toBits = x.bits.val := rfl
    omega
  have hW := Nat.two_pow_pos (f.eb + f.sb)
  refine ⟨?_, Nat.mod_lt _ hW⟩
  unfold Fl.signbit Fl.magnitude
  by_cases hs : x.toBits ≥ 2 ^ (f.eb + f.sb)
  · rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)]
    simp only [hs, decide_true, ↓reduceIte]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem cbrtSExponent {f : Fmt} (x : Fl f) :
    x.expField = x.magnitude / 2 ^ f.sb := by
  unfold Fl.expField Fl.magnitude
  rw [Nat.add_comm f.eb f.sb, Nat.pow_add, Nat.mod_mul_right_div_self]

theorem cbrtSFraction {f : Fmt} (x : Fl f) :
    x.frac = x.magnitude % 2 ^ f.sb := by
  unfold Fl.frac Fl.magnitude
  rw [Nat.add_comm f.eb f.sb, Nat.pow_add, Nat.mod_mul_right_mod]

theorem cbrtSNegParts {T : FTy} (x : FV T) :
    (Fl.neg x).magnitude = x.magnitude ∧ (Fl.neg x).signbit = !x.signbit := by
  obtain ⟨hbx, hmx⟩ := cbrtSSplit x
  have h2 := cbrtSWidth T.fmt
  have hpos : 0 < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.two_pow_pos _
  unfold Fl.neg
  cases hs : x.signbit
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [hs] at hbx
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbx
    have hlt : x.toBits + 2 ^ (T.fmt.eb + T.fmt.sb) < 2 ^ T.fmt.width := by omega
    unfold Fl.magnitude Fl.signbit
    rw [cbrtSBitsOfBits, Nat.mod_eq_of_lt hlt]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mod_left]
    · rw [decide_eq_true_iff]
      omega
  · simp only [↓reduceIte, Bool.not_true]
    rw [hs] at hbx
    simp only [↓reduceIte] at hbx
    have hlt : x.toBits - 2 ^ (T.fmt.eb + T.fmt.sb) < 2 ^ T.fmt.width := by omega
    have hsub : x.toBits - 2 ^ (T.fmt.eb + T.fmt.sb) = x.magnitude := by omega
    unfold Fl.magnitude Fl.signbit
    rw [cbrtSBitsOfBits, Nat.mod_eq_of_lt hlt, hsub]
    refine ⟨Nat.mod_eq_of_lt hmx, ?_⟩
    rw [decide_eq_false_iff_not]
    omega

theorem cbrtSNegRat {T : FTy} (x : FV T) :
    (Fl.neg x).isfinite = x.isfinite ∧
    (Fl.neg x).toRat = (-x.toRat.1, x.toRat.2) := by
  obtain ⟨hm, hs⟩ := cbrtSNegParts x
  have he : (Fl.neg x).expField = x.expField := by
    rw [cbrtSExponent, hm, ← cbrtSExponent]
  have hfr : (Fl.neg x).frac = x.frac := by
    rw [cbrtSFraction, hm, ← cbrtSFraction]
  have hfn : (Fl.neg x).isfinite = x.isfinite := by
    simp only [Fl.isfinite, he]
  refine ⟨hfn, ?_⟩
  unfold Fl.toRat
  simp only [hfn, he, hfr, hs]
  cases hf : x.isfinite <;> cases hx : x.signbit <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals first | rfl | (split <;> split <;> simp only [Prod.fst, Prod.snd, Int.neg_mul, Int.neg_neg])

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA

namespace JuliaLean.Proofs.base.special.cbrtArchiveSectionA

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov

theorem cbrtR_roundQuotient_adjacent (n d : Nat) :
    Fl.roundQuotient n d = n / d ∨ Fl.roundQuotient n d = n / d + 1 := by
  simp only [Fl.roundQuotient]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem cbrtR_roundQuotient_exact (q d : Nat) (hd : 0 < d) :
    Fl.roundQuotient (q * d) d = q := by
  simp [Fl.roundQuotient, Nat.mul_div_cancel q hd, Nat.ne_of_lt hd]

theorem cbrtR_log2_ratio_upper (n d : Nat) (hd : 0 < d) :
    n * 2 ^ d.log2 < d * 2 ^ (n.log2 + 1) := by
  have hn : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hdl : 2 ^ d.log2 ≤ d := Nat.log2_self_le (by omega)
  have hs := Nat.mul_lt_mul_of_pos_right hn
    (Nat.pow_pos (n := d.log2) (by decide : 0 < (2 : Nat)))
  have hm := Nat.mul_le_mul_left (2 ^ (n.log2 + 1)) hdl
  exact Nat.lt_of_lt_of_le hs (by simpa only [Nat.mul_comm] using hm)

theorem cbrtR_floorLog2Rat_shifted_upper (n d : Nat) (hd : 0 < d) :
    0 ≤ Fl.floorLog2Rat n d + d.log2 + 1 ∧
      n * 2 ^ d.log2 < d * 2 ^ (Fl.floorLog2Rat n d + d.log2 + 1).toNat := by
  have hbase := cbrtR_log2_ratio_upper n d hd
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

theorem cbrtR_scaled_numerator_lt (n d p : Nat) (k : Int) (hd : 0 < d)
    (hk : Fl.floorLog2Rat n d ≤ k + p) :
    n * 2 ^ (-k).toNat < (d * 2 ^ k.toNat) * 2 ^ (p + 1) := by
  obtain ⟨hpos, hupper⟩ := cbrtR_floorLog2Rat_shifted_upper n d hd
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

theorem cbrtR_roundQuotient_le_of_lt (n d b : Nat) (hd : 0 < d) (h : n < d * b) :
    Fl.roundQuotient n d ≤ b := by
  have hdiv : n / d < b := (Nat.div_lt_iff_lt_mul hd).mpr
    (by simpa only [Nat.mul_comm] using h)
  rcases cbrtR_roundQuotient_adjacent n d with hr | hr <;> omega

theorem cbrtR_scaled_roundQuotient_bound (n d p : Nat) (k : Int) (hd : 0 < d)
    (hk : Fl.floorLog2Rat n d ≤ k + p) :
    let scaled := if k ≥ 0 then (n, d * 2 ^ k.toNat) else (n * 2 ^ (-k).toNat, d)
    Fl.roundQuotient scaled.1 scaled.2 ≤ 2 ^ (p + 1) := by
  have hb := cbrtR_scaled_numerator_lt n d p k hd hk
  by_cases he : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [he, ite_true]
    apply cbrtR_roundQuotient_le_of_lt
    · exact Nat.mul_pos hd (Nat.pow_pos (by decide))
    · simpa only [hz, Nat.pow_zero, Nat.mul_one] using hb
  · have hz : k.toNat = 0 := by omega
    simp only [he, ite_false]
    apply cbrtR_roundQuotient_le_of_lt
    · exact hd
    · simpa only [hz, Nat.pow_zero, Nat.mul_one] using hb

theorem cbrtR_floorLog2Rat_shifted_lower (n d : Nat) (hn : 0 < n) :
    d * 2 ^ (Fl.floorLog2Rat n d + d.log2 + 1).toNat ≤
      n * 2 ^ (d.log2 + 1) := by
  have hbase := Nat.le_of_lt (cbrtR_log2_ratio_upper d n hn)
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

theorem cbrtR_scaled_numerator_ge (n d p : Nat) (k : Int) (hn : 0 < n) (hd : 0 < d)
    (hk : k + p ≤ Fl.floorLog2Rat n d) :
    (d * 2 ^ k.toNat) * 2 ^ p ≤ n * 2 ^ (-k).toNat := by
  have hpos := (cbrtR_floorLog2Rat_shifted_upper n d hd).1
  have hlower := cbrtR_floorLog2Rat_shifted_lower n d hn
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

theorem cbrtR_roundQuotient_ge_of_le (n d b : Nat) (hd : 0 < d) (h : d * b ≤ n) :
    b ≤ Fl.roundQuotient n d := by
  have hdiv : b ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr
    (by simpa only [Nat.mul_comm] using h)
  rcases cbrtR_roundQuotient_adjacent n d with hr | hr <;> omega

theorem cbrtR_scaled_roundQuotient_lower_bound (n d p : Nat) (k : Int)
    (hn : 0 < n) (hd : 0 < d) (hk : k + p ≤ Fl.floorLog2Rat n d) :
    let scaled := if k ≥ 0 then (n, d * 2 ^ k.toNat) else (n * 2 ^ (-k).toNat, d)
    2 ^ p ≤ Fl.roundQuotient scaled.1 scaled.2 := by
  have hb := cbrtR_scaled_numerator_ge n d p k hn hd hk
  by_cases he : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [he, ite_true]
    apply cbrtR_roundQuotient_ge_of_le
    · exact Nat.mul_pos hd (Nat.pow_pos (by decide))
    · simpa only [hz, Nat.pow_zero, Nat.mul_one] using hb
  · have hz : k.toNat = 0 := by omega
    simp only [he, ite_false]
    apply cbrtR_roundQuotient_ge_of_le
    · exact hd
    · simpa only [hz, Nat.pow_zero, Nat.mul_one] using hb

theorem cbrtR_encodingFields {f : Fmt} (s : Bool) (e r : Nat)
    (he : e < 2 ^ f.eb) (hr : r < 2 ^ f.sb) :
    let x : Fl f := Fl.ofBits
      ((if s then 2 ^ (f.eb + f.sb) else 0) + e * 2 ^ f.sb + r)
    x.expField = e ∧ x.frac = r ∧ x.signbit = s ∧
      x.magnitude = e * 2 ^ f.sb + r := by
  have hb : 0 < 2 ^ f.sb := Nat.pow_pos (by decide)
  have hmag : e * 2 ^ f.sb + r < 2 ^ f.eb * 2 ^ f.sb := by
    have h₁ := Nat.add_lt_add_left hr (e * 2 ^ f.sb)
    have h₂ := Nat.mul_le_mul_right (2 ^ f.sb) (Nat.succ_le_of_lt he)
    simp only [Nat.succ_mul] at h₂
    omega
  have hw : 2 ^ f.width = 2 * (2 ^ f.eb * 2 ^ f.sb) := by
    simp only [Fmt.width, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
  have hbits :
      (Fl.ofBits ((if s then 2 ^ (f.eb + f.sb) else 0) +
        e * 2 ^ f.sb + r) : Fl f).toBits =
      ((if s then 2 ^ f.eb else 0) + e) * 2 ^ f.sb + r := by
    unfold Fl.toBits Fl.ofBits
    dsimp only
    rw [Nat.mod_eq_of_lt]
    · cases s <;> simp [Nat.pow_add, Nat.add_mul]
    · rw [hw]
      cases s <;> simp only [Bool.false_eq_true, ite_false, Nat.zero_add,
        ite_true, Nat.pow_add]
      all_goals omega
  have hdiv : (((if s then 2 ^ f.eb else 0) + e) * 2 ^ f.sb + r) / 2 ^ f.sb =
      (if s then 2 ^ f.eb else 0) + e := by
    rw [Nat.add_comm (_ * _) r, Nat.add_mul_div_right _ _ hb,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  dsimp only
  constructor
  · simp only [Fl.expField, hbits, hdiv]
    cases s <;> simp [Nat.mod_eq_of_lt he]
  constructor
  · simp only [Fl.frac, hbits, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  constructor
  · unfold Fl.signbit
    rw [hbits, Nat.pow_add]
    cases s <;> simp only [Bool.false_eq_true, ite_false, Nat.zero_add, ite_true,
      Nat.add_mul, Nat.add_assoc, decide_eq_false_iff_not, decide_eq_true_eq]
    all_goals omega
  · unfold Fl.magnitude
    rw [hbits, Nat.pow_add]
    cases s <;>
      simp [Nat.add_mul, Nat.add_assoc, Nat.mod_eq_of_lt hmag]

theorem cbrtR_normalEncodingClass {f : Fmt} (s : Bool) (e r : Nat)
    (positive : 0 < e) (finite : e < f.emax) (fraction : r < 2 ^ f.sb) :
    let x : Fl f := Fl.ofBits
      ((if s then 2 ^ (f.eb + f.sb) else 0) + e * 2 ^ f.sb + r)
    x.isfinite = true ∧ x.iszero = false ∧ x.signbit = s ∧ 0 < x.expField := by
  have he : e < 2 ^ f.eb := by
    have hp : 0 < 2 ^ f.eb := Nat.pow_pos (by decide)
    unfold Fmt.emax at finite
    omega
  have fields := cbrtR_encodingFields (f := f) s e r he fraction
  have hmag : 0 < e * 2 ^ f.sb + r := by
    have hp : 0 < e * 2 ^ f.sb := Nat.mul_pos positive (Nat.pow_pos (by decide))
    omega
  dsimp only at fields ⊢
  refine ⟨?_, ?_, fields.2.2.1, ?_⟩
  · simp only [Fl.isfinite, fields.1, bne_iff_ne]
    omega
  · simp only [Fl.iszero, fields.2.2.2, beq_eq_false_iff_ne]
    omega
  · rw [fields.1]
    exact positive

theorem cbrtR_packNormalClass {f : Fmt} (s : Bool) (q : Nat) (k : Int)
    (mantissaLow : 2 ^ f.sb ≤ q) (mantissaHigh : q ≤ 2 ^ (f.sb + 1))
    (exponentLow : 1 ≤ k + f.bias + f.sb)
    (exponentHigh : k + 1 + f.bias + f.sb < f.emax) :
    (Fl.packRounded s q k : Fl f).isfinite = true ∧
      (Fl.packRounded s q k : Fl f).iszero = false ∧
      (Fl.packRounded s q k : Fl f).signbit = s ∧
      0 < (Fl.packRounded s q k : Fl f).expField := by
  have basePositive : 0 < 2 ^ f.sb := Nat.pow_pos (by decide)
  have nonzero : q ≠ 0 := by omega
  by_cases carry : q ≥ 2 ^ (f.sb + 1)
  · have equal : q = 2 ^ (f.sb + 1) := by omega
    have half : q / 2 = 2 ^ f.sb := by
      rw [equal, Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have noOverflow : ¬ k + 1 + f.bias + f.sb ≥ f.emax := by omega
    have notSmall : ¬ 2 ^ f.sb < 2 ^ f.sb := by omega
    have fractionZero : 2 ^ f.sb - 2 ^ f.sb = 0 := Nat.sub_self _
    simp only [Fl.packRounded, beq_iff_eq, nonzero, ite_false, carry, ite_true,
      half, noOverflow, notSmall, fractionZero]
    simpa only [Nat.add_assoc] using
      (cbrtR_normalEncodingClass s (k + 1 + f.bias + f.sb).toNat 0
        (by omega) (by omega) basePositive)
  · have noOverflow : ¬ k + f.bias + f.sb ≥ f.emax := by omega
    have notSmall : ¬ q < 2 ^ f.sb := by omega
    have fraction : q - 2 ^ f.sb < 2 ^ f.sb := by
      rw [Nat.pow_succ] at carry
      omega
    simp only [Fl.packRounded, beq_iff_eq, nonzero, ite_false, carry,
      noOverflow, notSmall]
    simpa only [Nat.add_assoc] using
      (cbrtR_normalEncodingClass s (k + f.bias + f.sb).toNat (q - 2 ^ f.sb)
        (by omega) (by omega) fraction)

theorem cbrtR_roundRatNormal {f : Fmt} (n : Int) (d : Nat) (zeroSign : Bool)
    (numerator : n ≠ 0) (denominator : 0 < d)
    (exponentLow : 1 - (f.bias : Int) ≤ Fl.floorLog2Rat n.natAbs d)
    (exponentHigh : Fl.floorLog2Rat n.natAbs d + 1 < (f.emax : Int) - f.bias) :
    (Fl.roundRat n d zeroSign : Fl f).isfinite = true ∧
      (Fl.roundRat n d zeroSign : Fl f).iszero = false ∧
      (Fl.roundRat n d zeroSign : Fl f).signbit = decide (n < 0) ∧
      0 < (Fl.roundRat n d zeroSign : Fl f).expField := by
  let e := Fl.floorLog2Rat n.natAbs d
  let k := e - f.sb
  have nonzeroDenominator : d ≠ 0 := by omega
  have magnitudePositive : 0 < n.natAbs := Int.natAbs_pos.mpr numerator
  have noOverflow : ¬ Fl.floorLog2Rat n.natAbs d ≥ (f.emax : Int) - f.bias := by
    omega
  have noUnderflow : ¬ Fl.floorLog2Rat n.natAbs d < -((f.bias : Int) + f.sb) - 1 := by
    omega
  have selected : max (Fl.floorLog2Rat n.natAbs d - f.sb) (1 - (f.bias : Int) - f.sb) = k := by
    dsimp only [k, e]
    omega
  have mantissaLow := cbrtR_scaled_roundQuotient_lower_bound n.natAbs d f.sb k
    magnitudePositive denominator (by dsimp only [k, e]; omega)
  have mantissaHigh := cbrtR_scaled_roundQuotient_bound n.natAbs d f.sb k
    denominator (by dsimp only [k, e]; omega)
  simp only [Fl.roundRat, beq_iff_eq, nonzeroDenominator, numerator, ite_false,
    noOverflow, noUnderflow, selected]
  change (Fl.packRounded (decide (n < 0))
    (Fl.roundQuotient
      (if k ≥ 0 then (n.natAbs, d * 2 ^ k.toNat) else (n.natAbs * 2 ^ (-k).toNat, d)).1
      (if k ≥ 0 then (n.natAbs, d * 2 ^ k.toNat) else (n.natAbs * 2 ^ (-k).toNat, d)).2)
    k : Fl f).isfinite = true ∧ _
  apply cbrtR_packNormalClass _ _ k mantissaLow mantissaHigh
  · dsimp only [k, e]
    omega
  · dsimp only [k, e]
    omega

theorem cbrtR_roundQuotientHalfError (n d : Nat) (positive : 0 < d) :
    2 * n ≤ (2 * Fl.roundQuotient n d + 1) * d ∧
      2 * Fl.roundQuotient n d * d ≤ 2 * n + d := by
  have remainder : n % d < d := Nat.mod_lt n positive
  have equation : n = n / d * d + n % d := (Nat.div_add_mod' n d).symm
  simp only [Fl.roundQuotient]
  split
  · rename_i roundedUp
    have half : d ≤ 2 * (n % d) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        beq_iff_eq] at roundedUp
      omega
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul]
    have twice : 2 * n = 2 * (n / d * d) + 2 * (n % d) :=
      (congrArg (Nat.mul 2) equation).trans (Nat.mul_add 2 _ _)
    omega
  · rename_i roundedDown
    have half : 2 * (n % d) ≤ d := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        beq_iff_eq] at roundedDown
      omega
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    have twice : 2 * n = 2 * (n / d * d) + 2 * (n % d) :=
      (congrArg (Nat.mul 2) equation).trans (Nat.mul_add 2 _ _)
    omega

theorem cbrtR_roundQuotientRelative (n d : Nat)
    (positive : 0 < d) (large : 8 * d ≤ n) :
    15 * n ≤ 16 * Fl.roundQuotient n d * d ∧
      16 * Fl.roundQuotient n d * d ≤ 17 * n := by
  obtain ⟨lower, upper⟩ := cbrtR_roundQuotientHalfError n d positive
  have low := Nat.mul_le_mul_left 8 lower
  have high := Nat.mul_le_mul_left 8 upper
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at low high
  simp only [Nat.mul_assoc]
  omega

theorem cbrtR_normalEncodingParts {f : Fmt} (s : Bool) (m e : Nat)
    (mantissaLow : 2 ^ f.sb ≤ m) (mantissaHigh : m < 2 ^ (f.sb + 1))
    (positive : 0 < e) (finite : e < f.emax) :
    let k : Int := (e : Int) - f.bias - f.sb
    let x : Fl f := Fl.ofBits
      ((if s then 2 ^ (f.eb + f.sb) else 0) + e * 2 ^ f.sb + (m - 2 ^ f.sb))
    x.toRat.1.natAbs = m * 2 ^ k.toNat ∧ x.toRat.2 = 2 ^ (-k).toNat := by
  have he : e < 2 ^ f.eb := by
    have hp : 0 < 2 ^ f.eb := Nat.pow_pos (by decide)
    unfold Fmt.emax at finite
    omega
  have fraction : m - 2 ^ f.sb < 2 ^ f.sb := by
    rw [Nat.pow_succ] at mantissaHigh
    omega
  have fields := cbrtR_encodingFields (f := f) s e (m - 2 ^ f.sb) he fraction
  have klass := cbrtR_normalEncodingClass (f := f) s e (m - 2 ^ f.sb)
    positive finite fraction
  dsimp only at fields klass ⊢
  have nonzero : e ≠ 0 := by omega
  have mantissa : m - 2 ^ f.sb + 2 ^ f.sb = m := Nat.sub_add_cancel mantissaLow
  simp only [Fl.toRat, klass.1, Bool.not_true, Bool.false_eq_true, ite_false,
    fields.1, fields.2.1, fields.2.2.1, beq_iff_eq, nonzero, mantissa]
  by_cases scale : (e : Int) - f.bias - f.sb ≥ 0
  · have negativeZero : (-((e : Int) - f.bias - f.sb)).toNat = 0 := by omega
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, scale, negativeZero,
      Nat.pow_zero, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, and_self]
  · have positiveZero : ((e : Int) - f.bias - f.sb).toNat = 0 := by omega
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, scale, positiveZero,
      Nat.pow_zero, Nat.mul_one, Int.natAbs_neg, Int.natAbs_natCast, and_self]

theorem cbrtR_carryMagnitude (m : Nat) (k : Int) :
    (m * 2 ^ (k + 1).toNat) * 2 ^ (-k).toNat =
      (2 * m) * 2 ^ k.toNat * 2 ^ (-(k + 1)).toNat := by
  have parts := Int.toNat_sub_toNat_neg k
  have nextParts := Int.toNat_sub_toNat_neg (k + 1)
  have exponents : (k + 1).toNat + (-k).toNat =
      1 + k.toNat + (-(k + 1)).toNat := by omega
  calc
    _ = m * 2 ^ ((k + 1).toNat + (-k).toNat) := by
      simp only [Nat.pow_add, Nat.mul_assoc]
    _ = m * 2 ^ (1 + k.toNat + (-(k + 1)).toNat) := by rw [exponents]
    _ = _ := by
      simp only [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem cbrtR_packMagnitude {f : Fmt} (s : Bool) (q : Nat) (k : Int)
    (mantissaLow : 2 ^ f.sb ≤ q) (mantissaHigh : q ≤ 2 ^ (f.sb + 1))
    (exponentLow : 1 ≤ k + f.bias + f.sb)
    (exponentHigh : k + 1 + f.bias + f.sb < f.emax) :
    let x := (Fl.packRounded s q k : Fl f)
    x.toRat.1.natAbs * 2 ^ (-k).toNat =
      q * 2 ^ k.toNat * x.toRat.2 := by
  have basePositive : 0 < 2 ^ f.sb := Nat.pow_pos (by decide)
  have nonzero : q ≠ 0 := by omega
  by_cases carry : q ≥ 2 ^ (f.sb + 1)
  · have equal : q = 2 ^ (f.sb + 1) := by omega
    have half : q / 2 = 2 ^ f.sb := by
      rw [equal, Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have twice : q = 2 * 2 ^ f.sb := by rw [equal, Nat.pow_succ, Nat.mul_comm]
    have noOverflow : ¬ k + 1 + f.bias + f.sb ≥ f.emax := by omega
    have notSmall : ¬ 2 ^ f.sb < 2 ^ f.sb := by omega
    have mhigh : 2 ^ f.sb < 2 ^ (f.sb + 1) := by rw [Nat.pow_succ]; omega
    have parts := cbrtR_normalEncodingParts (f := f) s (2 ^ f.sb)
      (k + 1 + f.bias + f.sb).toNat (Nat.le_refl _) mhigh
      (by omega) (by omega)
    have scale : (((k + 1 + f.bias + f.sb).toNat : Nat) : Int) - f.bias - f.sb =
        k + 1 := by omega
    dsimp only at parts ⊢
    simp only [Fl.packRounded, beq_iff_eq, nonzero, ite_false, carry, ite_true,
      half, noOverflow, notSmall]
    simp only [scale] at parts
    have numerator := parts.1
    have denominator := parts.2
    simp only [Nat.add_assoc] at numerator denominator
    rw [numerator, denominator, twice]
    exact cbrtR_carryMagnitude (2 ^ f.sb) k
  · have noOverflow : ¬ k + f.bias + f.sb ≥ f.emax := by omega
    have notSmall : ¬ q < 2 ^ f.sb := by omega
    have parts := cbrtR_normalEncodingParts (f := f) s q
      (k + f.bias + f.sb).toNat mantissaLow (by omega)
      (by omega) (by omega)
    have scale : (((k + f.bias + f.sb).toNat : Nat) : Int) - f.bias - f.sb = k := by omega
    dsimp only at parts ⊢
    simp only [Fl.packRounded, beq_iff_eq, nonzero, ite_false, carry,
      noOverflow, notSmall]
    simp only [scale] at parts
    have numerator := parts.1
    have denominator := parts.2
    simp only [Nat.add_assoc] at numerator denominator
    rw [numerator, denominator]

theorem cbrtR_roundRatRelative {f : Fmt} (n : Int) (d : Nat) (zeroSign : Bool)
    (precision : 3 ≤ f.sb) (numerator : n ≠ 0) (denominator : 0 < d)
    (exponentLow : 1 - (f.bias : Int) ≤ Fl.floorLog2Rat n.natAbs d)
    (exponentHigh : Fl.floorLog2Rat n.natAbs d + 1 < (f.emax : Int) - f.bias) :
    let r := (Fl.roundRat n d zeroSign : Fl f)
    15 * n.natAbs * r.toRat.2 ≤ 16 * r.toRat.1.natAbs * d ∧
      16 * r.toRat.1.natAbs * d ≤ 17 * n.natAbs * r.toRat.2 := by
  let e := Fl.floorLog2Rat n.natAbs d
  let k := e - f.sb
  let up := 2 ^ k.toNat
  let down := 2 ^ (-k).toNat
  let scaledN := n.natAbs * down
  let scaledD := d * up
  let q := Fl.roundQuotient scaledN scaledD
  let r := (Fl.roundRat n d zeroSign : Fl f)
  have magnitudePositive : 0 < n.natAbs := Int.natAbs_pos.mpr numerator
  have nonzeroDenominator : d ≠ 0 := by omega
  have noOverflow : ¬ Fl.floorLog2Rat n.natAbs d ≥ (f.emax : Int) - f.bias := by omega
  have noUnderflow : ¬ Fl.floorLog2Rat n.natAbs d < -((f.bias : Int) + f.sb) - 1 := by omega
  have selected : max (Fl.floorLog2Rat n.natAbs d - f.sb) (1 - (f.bias : Int) - f.sb) = k := by
    dsimp only [e, k]
    omega
  have scaledPair :
      (if k ≥ 0 then (n.natAbs, d * 2 ^ k.toNat)
        else (n.natAbs * 2 ^ (-k).toNat, d)) = (scaledN, scaledD) := by
    by_cases nonnegative : k ≥ 0
    · have negativeZero : (-k).toNat = 0 := by omega
      simp only [nonnegative, ite_true, scaledN, scaledD, down, up,
        negativeZero, Nat.pow_zero, Nat.mul_one]
    · have positiveZero : k.toNat = 0 := by omega
      simp only [nonnegative, ite_false, scaledN, scaledD, down, up,
        positiveZero, Nat.pow_zero, Nat.mul_one]
  have formula : r = Fl.packRounded (decide (n < 0)) q k := by
    simp only [r, Fl.roundRat, beq_iff_eq, nonzeroDenominator, numerator, ite_false,
      noOverflow, noUnderflow, selected, scaledPair]
    rfl
  have mantissaLow : 2 ^ f.sb ≤ q := by
    have lower := cbrtR_scaled_roundQuotient_lower_bound n.natAbs d f.sb k
      magnitudePositive denominator (by dsimp only [k, e]; omega)
    simpa only [scaledPair] using lower
  have mantissaHigh : q ≤ 2 ^ (f.sb + 1) := by
    have upper := cbrtR_scaled_roundQuotient_bound n.natAbs d f.sb k
      denominator (by dsimp only [k, e]; omega)
    simpa only [scaledPair] using upper
  have magnitude := cbrtR_packMagnitude (f := f) (decide (n < 0)) q k
    mantissaLow mantissaHigh (by dsimp only [k, e]; omega)
    (by dsimp only [k, e]; omega)
  rw [← formula] at magnitude
  change r.toRat.1.natAbs * down = q * up * r.toRat.2 at magnitude
  have scaledDPositive : 0 < scaledD := Nat.mul_pos denominator (Nat.pow_pos (by decide))
  have downPositive : 0 < down := Nat.pow_pos (by decide)
  have scaledLower : scaledD * 2 ^ f.sb ≤ scaledN := by
    exact cbrtR_scaled_numerator_ge n.natAbs d f.sb k magnitudePositive denominator
      (by dsimp only [k, e]; omega)
  have precisionBound : 8 ≤ 2 ^ f.sb :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) precision
  have large : 8 * scaledD ≤ scaledN := by
    have mul := Nat.mul_le_mul_left scaledD precisionBound
    exact Nat.le_trans (by simpa only [Nat.mul_comm] using mul) scaledLower
  obtain ⟨low, high⟩ := cbrtR_roundQuotientRelative scaledN scaledD scaledDPositive large
  change 15 * scaledN ≤ 16 * q * scaledD at low
  change 16 * q * scaledD ≤ 17 * scaledN at high
  have low' := Nat.mul_le_mul_right r.toRat.2 low
  have high' := Nat.mul_le_mul_right r.toRat.2 high
  have regroup : 16 * q * scaledD * r.toRat.2 =
      16 * d * (q * up * r.toRat.2) := by
    dsimp only [scaledD]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [regroup, ← magnitude] at low' high'
  dsimp only
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := down)
    · simpa only [scaledN, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using low'
    · exact downPositive
  · apply Nat.le_of_mul_le_mul_right (c := down)
    · simpa only [scaledN, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using high'
    · exact downPositive

theorem cbrtR_exponentGeOfScaled (a d p : Nat) (k : Int) (positive : 0 < d)
    (lower : (d * 2 ^ k.toNat) * 2 ^ p ≤ a * 2 ^ (-k).toNat) :
    k + p ≤ Fl.floorLog2Rat a d := by
  obtain ⟨nonnegative, upper⟩ := cbrtR_floorLog2Rat_shifted_upper a d positive
  have left := Nat.mul_le_mul_right (2 ^ d.log2) lower
  have right := Nat.mul_lt_mul_of_pos_right upper
    (Nat.pow_pos (n := (-k).toNat) (by decide : 0 < (2 : Nat)))
  have middle : (a * 2 ^ (-k).toNat) * 2 ^ d.log2 =
      (a * 2 ^ d.log2) * 2 ^ (-k).toNat := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [middle] at left
  have powers : d * 2 ^ (k.toNat + p + d.log2) <
      d * 2 ^ ((Fl.floorLog2Rat a d + d.log2 + 1).toNat + (-k).toNat) := by
    simpa only [Nat.pow_add, Nat.mul_assoc] using Nat.lt_of_le_of_lt left right
  have compare := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    (Nat.lt_of_mul_lt_mul_left powers)
  have parts := Int.toNat_sub_toNat_neg k
  omega

theorem cbrtR_exponentLtOfScaled (a d : Nat) (k : Int)
    (numerator : 0 < a) (denominator : 0 < d)
    (upper : a * 2 ^ (-k).toNat < d * 2 ^ k.toNat) :
    Fl.floorLog2Rat a d < k := by
  apply Classical.byContradiction
  intro outside
  have lower := cbrtR_scaled_numerator_ge a d 0 k numerator denominator (by omega)
  simp only [Nat.pow_zero, Nat.mul_one] at lower
  omega

theorem cbrtR_roundRatWindow {f : Fmt} (n : Int) (d : Nat) (zeroSign : Bool)
    (low high : Int) (precision : 3 ≤ f.sb)
    (numerator : n ≠ 0) (denominator : 0 < d)
    (normalLow : 1 - (f.bias : Int) ≤ low)
    (normalHigh : high ≤ (f.emax : Int) - f.bias - 1)
    (lower : d * 2 ^ low.toNat ≤ n.natAbs * 2 ^ (-low).toNat)
    (upper : n.natAbs * 2 ^ (-high).toNat < d * 2 ^ high.toNat) :
    let r := (Fl.roundRat n d zeroSign : Fl f)
    (r.isfinite = true ∧ r.iszero = false ∧ r.signbit = decide (n < 0) ∧
      0 < r.expField) ∧
      (15 * n.natAbs * r.toRat.2 ≤ 16 * r.toRat.1.natAbs * d ∧
       16 * r.toRat.1.natAbs * d ≤ 17 * n.natAbs * r.toRat.2) := by
  have magnitudePositive : 0 < n.natAbs := Int.natAbs_pos.mpr numerator
  have exponentLow : low ≤ Fl.floorLog2Rat n.natAbs d := by
    have h := cbrtR_exponentGeOfScaled n.natAbs d 0 low denominator
      (by simpa only [Nat.pow_zero, Nat.mul_one] using lower)
    simpa only [Int.natCast_zero, Int.add_zero] using h
  have exponentHigh := cbrtR_exponentLtOfScaled n.natAbs d high
    magnitudePositive denominator upper
  exact ⟨cbrtR_roundRatNormal n d zeroSign numerator denominator (by omega) (by omega),
    cbrtR_roundRatRelative n d zeroSign precision numerator denominator (by omega) (by omega)⟩

theorem cbrtR_ofF64Bits (x : Float.F64) :
    (Fl.ofF64 x).toBits = Float.F64.toBits x := by
  simp [Fl.ofF64, Fl.ofBits, Fl.toBits, Float.F64.toBits,
    double, Fmt.width, Nat.mod_eq_of_lt x.isLt]

theorem cbrtR_ofF64OfBits (n : Nat) :
    Fl.ofF64 (Float.F64.ofBits n) = (Fl.ofBits n : FV .f64) := by
  simp [Fl.ofF64, Float.F64.ofBits, Float.F64.toBits, Fl.ofBits,
    FTy.fmt, double, Fmt.width]

theorem cbrtR_ofF64Signbit (x : Float.F64) :
    (Fl.ofF64 x).signbit = Float.F64.signbit x := by
  simp only [Fl.signbit, cbrtR_ofF64Bits] <;> rfl

theorem cbrtR_ofF64Finite (x : Float.F64) :
    (Fl.ofF64 x).isfinite = Float.F64.isfinite x := by
  simp only [Fl.isfinite, Fl.expField, cbrtR_ofF64Bits] <;> rfl

theorem cbrtR_ofF64Zero (x : Float.F64) :
    (Fl.ofF64 x).iszero = Float.F64.iszero x := by
  have bound : Float.F64.toBits x % 2 ^ 63 < 2 ^ 64 := by
    have h := Nat.mod_lt (Float.F64.toBits x) (by decide : 0 < 2 ^ 63)
    omega
  simp only [Fl.iszero, Fl.magnitude, cbrtR_ofF64Bits]
  change (Float.F64.toBits x % 2 ^ 63 == 0) =
    ((Float.F64.toBits x % 2 ^ 63) % 2 ^ 64 == 0)
  rw [Nat.mod_eq_of_lt bound]

theorem cbrtR_ofF64Exponent (x : Float.F64) :
    (Fl.ofF64 x).expField = Float.F64.exponentField x := by
  simp only [Fl.expField, cbrtR_ofF64Bits] <;> rfl

theorem cbrtR_ofF64ToRat (x : Float.F64) :
    (Fl.ofF64 x).toRat = Float.F64.toRat x := by
  have exponent : (Fl.ofF64 x).expField = Float.F64.exponentField x := by
    simp only [Fl.expField, cbrtR_ofF64Bits] <;> rfl
  have fraction : (Fl.ofF64 x).frac = Float.F64.fraction x := by
    simp only [Fl.frac, cbrtR_ofF64Bits] <;> rfl
  simp only [Fl.toRat, cbrtR_ofF64Finite, exponent, fraction, cbrtR_ofF64Signbit]
  simp [Float.F64.toRat, double, Fmt.bias, Int.sub_sub]

theorem cbrtR_ofF64SignedZero (s : Bool) :
    Fl.ofF64 (Float.F64.zero s) = (Fl.zero s : FV .f64) := by
  cases s <;> rfl

theorem cbrtR_ofF64SignedInf (s : Bool) :
    Fl.ofF64 (Float.F64.inf s) = (Fl.inf s : FV .f64) := by
  cases s <;> rfl

theorem cbrtR_ofF64PackRounded (s : Bool) (q : Nat) (k : Int) :
    Fl.ofF64 (Float.F64.packRounded s q k) = (Fl.packRounded s q k : FV .f64) := by
  by_cases zero : q = 0
  · simpa only [Float.F64.packRounded, Fl.packRounded, beq_iff_eq, zero, ite_true]
      using cbrtR_ofF64SignedZero s
  · by_cases carry : q ≥ 2 ^ 53
    · by_cases overflow : k + 1076 ≥ 2047
      · simp [Float.F64.packRounded, Fl.packRounded, zero, carry, overflow,
          cbrtR_ofF64SignedInf, cbrtR_ofF64OfBits,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
      · simp [Float.F64.packRounded, Fl.packRounded, zero, carry, overflow,
          cbrtR_ofF64SignedInf, cbrtR_ofF64OfBits,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
    · by_cases overflow : k + 1075 ≥ 2047
      · simp [Float.F64.packRounded, Fl.packRounded, zero, carry, overflow,
          cbrtR_ofF64SignedInf, cbrtR_ofF64OfBits,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
      · simp [Float.F64.packRounded, Fl.packRounded, zero, carry, overflow,
          cbrtR_ofF64SignedInf, cbrtR_ofF64OfBits,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]

theorem cbrtR_ofF64RoundRat (n : Int) (d : Nat) (s : Bool)
    (numerator : n ≠ 0) (denominator : 0 < d)
    (low : -1022 ≤ Fl.floorLog2Rat n.natAbs d)
    (high : Fl.floorLog2Rat n.natAbs d < 1024) :
    Fl.ofF64 (Float.F64.roundRat n d s) = (Fl.roundRat n d s : FV .f64) := by
  have nonzeroDenominator : d ≠ 0 := by omega
  have noUnderflow : ¬ Fl.floorLog2Rat n.natAbs d < -1075 := by omega
  have noUnderflow' : ¬ Fl.floorLog2Rat n.natAbs d < -1076 := by omega
  have noOverflow : ¬ Fl.floorLog2Rat n.natAbs d ≥ 1024 := by omega
  have log : Float.F64.floorLog2Rat n.natAbs d = Fl.floorLog2Rat n.natAbs d := rfl
  have hrq : Float.F64.roundQuotient = Fl.roundQuotient := rfl
  have hemax : (double.emax : Int) - double.bias = 1024 := by decide
  have hmin : -((double.bias : Int) + 52) - 1 = -1076 := by decide
  have hbias : 1 - (double.bias : Int) - 52 = -1074 := by decide
  have hsb : (double.sb : Int) = 52 := rfl
  simpa only [Float.F64.roundRat, Fl.roundRat, log, hrq, beq_iff_eq,
    nonzeroDenominator, numerator, ite_false, FTy.fmt, hemax, hmin, hbias, hsb,
    noUnderflow, noUnderflow', noOverflow]
    using cbrtR_ofF64PackRounded (decide (n < 0))
      (Fl.roundQuotient
        (if max (Fl.floorLog2Rat n.natAbs d - 52) (-1074) ≥ 0 then
          (n.natAbs, d * 2 ^ (max (Fl.floorLog2Rat n.natAbs d - 52) (-1074)).toNat)
        else (n.natAbs * 2 ^ (-(max (Fl.floorLog2Rat n.natAbs d - 52) (-1074))).toNat, d)).1
        (if max (Fl.floorLog2Rat n.natAbs d - 52) (-1074) ≥ 0 then
          (n.natAbs, d * 2 ^ (max (Fl.floorLog2Rat n.natAbs d - 52) (-1074)).toNat)
        else (n.natAbs * 2 ^ (-(max (Fl.floorLog2Rat n.natAbs d - 52) (-1074))).toNat, d)).2)
      (max (Fl.floorLog2Rat n.natAbs d - 52) (-1074))

theorem cbrtR_f64RoundRatWindow (n : Int) (d : Nat) (s : Bool)
    (low high : Int) (numerator : n ≠ 0) (denominator : 0 < d)
    (normalLow : -1022 ≤ low) (normalHigh : high ≤ 1023)
    (lower : d * 2 ^ low.toNat ≤ n.natAbs * 2 ^ (-low).toNat)
    (upper : n.natAbs * 2 ^ (-high).toNat < d * 2 ^ high.toNat) :
    let r := Float.F64.roundRat n d s
    (Float.F64.isfinite r = true ∧ Float.F64.iszero r = false ∧
      Float.F64.signbit r = decide (n < 0) ∧ 0 < Float.F64.exponentField r) ∧
      (15 * n.natAbs * (Float.F64.toRat r).2 ≤
        16 * (Float.F64.toRat r).1.natAbs * d ∧
       16 * (Float.F64.toRat r).1.natAbs * d ≤
        17 * n.natAbs * (Float.F64.toRat r).2) := by
  have exponentLow : low ≤ Fl.floorLog2Rat n.natAbs d := by
    have h := cbrtR_exponentGeOfScaled n.natAbs d 0 low denominator
      (by simpa only [Nat.pow_zero, Nat.mul_one] using lower)
    simpa only [Int.natCast_zero, Int.add_zero] using h
  have exponentHigh := cbrtR_exponentLtOfScaled n.natAbs d high
    (Int.natAbs_pos.mpr numerator) denominator upper
  have bridge := cbrtR_ofF64RoundRat n d s numerator denominator (by omega) (by omega)
  have hlow : 1 - (double.bias : Int) ≤ low := by
    have : 1 - (double.bias : Int) = -1022 := by decide
    omega
  have hhigh : high ≤ (double.emax : Int) - double.bias - 1 := by
    have : (double.emax : Int) - double.bias - 1 = 1023 := by decide
    omega
  have rounded := cbrtR_roundRatWindow (f := double) n d s low high (by decide)
    numerator denominator hlow hhigh lower upper
  change Fl.ofF64 (Float.F64.roundRat n d s) = (Fl.roundRat n d s : Fl double) at bridge
  rw [← bridge] at rounded
  simpa only [cbrtR_ofF64Finite, cbrtR_ofF64Zero, cbrtR_ofF64Signbit, cbrtR_ofF64ToRat,
    cbrtR_ofF64Exponent]
    using rounded

theorem cbrtR_f64FiniteNotNaN (x : Float.F64)
    (finite : Float.F64.isfinite x = true) : Float.F64.isnan x = false := by
  have exponent : Float.F64.exponentField x ≠ 2047 := by
    simpa only [Float.F64.isfinite, bne_iff_ne] using finite
  simp [Float.F64.isnan, exponent]

theorem cbrtR_f64FiniteNotInf (x : Float.F64)
    (finite : Float.F64.isfinite x = true) : Float.F64.isinf x = false := by
  have bits := x.isLt
  simp [Float.F64.isfinite, Float.F64.exponentField, Float.F64.isinf,
    Float.F64.abs, Float.F64.ofBits, Float.F64.toBits] at *
  omega

theorem cbrtR_f64AddEquation (x y : Float.F64)
    (finiteX : Float.F64.isfinite x = true) (finiteY : Float.F64.isfinite y = true) :
    Float.F64.add x y =
      Float.F64.roundRat
        ((Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int) +
         (Float.F64.toRat y).1 * ((Float.F64.toRat x).2 : Int))
        ((Float.F64.toRat x).2 * (Float.F64.toRat y).2)
        (Float.F64.signbit x && Float.F64.signbit y) := by
  simp only [Float.F64.add, cbrtR_f64FiniteNotNaN x finiteX,
    cbrtR_f64FiniteNotNaN y finiteY, cbrtR_f64FiniteNotInf x finiteX,
    cbrtR_f64FiniteNotInf y finiteY, Bool.false_eq_true, ite_false]

theorem cbrtR_f64MulEquation (x y : Float.F64)
    (finiteX : Float.F64.isfinite x = true) (finiteY : Float.F64.isfinite y = true) :
    Float.F64.mul x y =
      Float.F64.roundRat ((Float.F64.toRat x).1 * (Float.F64.toRat y).1)
        ((Float.F64.toRat x).2 * (Float.F64.toRat y).2)
        (Float.F64.signbit x != Float.F64.signbit y) := by
  simp only [Float.F64.mul, cbrtR_f64FiniteNotNaN x finiteX,
    cbrtR_f64FiniteNotNaN y finiteY, cbrtR_f64FiniteNotInf x finiteX,
    cbrtR_f64FiniteNotInf y finiteY, Bool.false_eq_true, ite_false,
    Bool.false_and, Bool.and_false, Bool.false_or]

theorem cbrtR_f64DivEquation (x y : Float.F64)
    (finiteX : Float.F64.isfinite x = true) (finiteY : Float.F64.isfinite y = true)
    (nonzeroY : Float.F64.iszero y = false) :
    Float.F64.div x y =
      Float.F64.roundRat
        (if (Float.F64.toRat y).1 < 0 then
          -((Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int))
         else (Float.F64.toRat x).1 * ((Float.F64.toRat y).2 : Int))
        ((Float.F64.toRat x).2 * (Float.F64.toRat y).1.natAbs)
        (Float.F64.signbit x != Float.F64.signbit y) := by
  simp only [Float.F64.div, cbrtR_f64FiniteNotNaN x finiteX,
    cbrtR_f64FiniteNotNaN y finiteY, cbrtR_f64FiniteNotInf x finiteX,
    cbrtR_f64FiniteNotInf y finiteY, nonzeroY,
    Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_false, Bool.false_or]

theorem cbrtW_dyadicFloor (mantissa precision : Nat) (power : Int)
    (low : 2 ^ precision ≤ mantissa) (high : mantissa < 2 ^ (precision + 1)) :
    Fl.floorLog2Rat (mantissa * 2 ^ power.toNat) (2 ^ (-power).toNat) =
      power + precision := by
  let exponent : Int := power + precision
  have mantissaPositive : 0 < mantissa :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) low
  have numeratorPositive : 0 < mantissa * 2 ^ power.toNat :=
    Nat.mul_pos mantissaPositive (Nat.pow_pos (by decide))
  have denominatorPositive : 0 < 2 ^ (-power).toNat := Nat.pow_pos (by decide)
  have powerParts := Int.toNat_sub_toNat_neg power
  have exponentParts := Int.toNat_sub_toNat_neg exponent
  have nextParts := Int.toNat_sub_toNat_neg (exponent + 1)
  have lowerPowers : (-power).toNat + exponent.toNat =
      precision + (power.toNat + (-exponent).toNat) := by
    dsimp only [exponent] at *
    omega
  have upperPowers : (-power).toNat + (exponent + 1).toNat =
      (precision + 1) + (power.toNat + (-(exponent + 1)).toNat) := by
    dsimp only [exponent] at *
    omega
  have lower : 2 ^ (-power).toNat * 2 ^ exponent.toNat ≤
      (mantissa * 2 ^ power.toNat) * 2 ^ (-exponent).toNat := by
    calc
      _ = 2 ^ precision * (2 ^ power.toNat * 2 ^ (-exponent).toNat) := by
        simp only [← Nat.pow_add]
        rw [lowerPowers]
      _ ≤ mantissa * (2 ^ power.toNat * 2 ^ (-exponent).toNat) :=
        Nat.mul_le_mul_right _ low
      _ = _ := by rw [Nat.mul_assoc]
  have upper : (mantissa * 2 ^ power.toNat) * 2 ^ (-(exponent + 1)).toNat <
      2 ^ (-power).toNat * 2 ^ (exponent + 1).toNat := by
    calc
      _ = mantissa * (2 ^ power.toNat * 2 ^ (-(exponent + 1)).toNat) :=
        Nat.mul_assoc _ _ _
      _ < 2 ^ (precision + 1) * (2 ^ power.toNat * 2 ^ (-(exponent + 1)).toNat) :=
        Nat.mul_lt_mul_of_pos_right high (Nat.mul_pos (Nat.pow_pos (by decide))
          (Nat.pow_pos (by decide)))
      _ = _ := by
        simp only [← Nat.pow_add]
        rw [upperPowers]
  have atLeast := cbrtR_exponentGeOfScaled (mantissa * 2 ^ power.toNat)
    (2 ^ (-power).toNat) 0 exponent denominatorPositive
    (by simpa only [Nat.pow_zero, Nat.mul_one] using lower)
  have below := cbrtR_exponentLtOfScaled (mantissa * 2 ^ power.toNat)
    (2 ^ (-power).toNat) (exponent + 1) numeratorPositive denominatorPositive upper
  dsimp only [exponent] at atLeast below
  omega

theorem cbrtW_dyadicScale (mantissa shift : Nat) (power : Int) :
    let targetPower : Int := power - shift
    (mantissa * 2 ^ power.toNat) * 2 ^ (-targetPower).toNat =
      (mantissa * 2 ^ shift) * ((2 ^ (-power).toNat) * 2 ^ targetPower.toNat) := by
  dsimp only
  have sourceParts := Int.toNat_sub_toNat_neg power
  have targetParts := Int.toNat_sub_toNat_neg (power - shift)
  have exponents : power.toNat + (-(power - shift)).toNat =
      shift + ((-power).toNat + (power - shift).toNat) := by omega
  simp only [Nat.mul_assoc, ← Nat.pow_add]
  rw [exponents]

theorem cbrtW_exactDyadicRound {f : Fmt}
    (numerator : Int) (denominator mantissa precision : Nat) (power : Int) (zeroSign : Bool)
    (numeratorMagnitude : numerator.natAbs = mantissa * 2 ^ power.toNat)
    (denominatorPower : denominator = 2 ^ (-power).toNat)
    (mantissaLow : 2 ^ precision ≤ mantissa)
    (mantissaHigh : mantissa < 2 ^ (precision + 1))
    (precisionFits : precision ≤ f.sb)
    (normalLow : 1 ≤ power + precision + f.bias)
    (normalHigh : power + precision + f.bias < f.emax) :
    (Fl.roundRat numerator denominator zeroSign : Fl f) =
      Fl.ofBits ((if decide (numerator < 0) then 2 ^ (f.eb + f.sb) else 0) +
        (power + precision + f.bias).toNat * 2 ^ f.sb +
        (mantissa * 2 ^ (f.sb - precision) - 2 ^ f.sb)) := by
  let shift := f.sb - precision
  let exponent : Int := power + precision
  let targetPower : Int := power - shift
  let significand := mantissa * 2 ^ shift
  have mantissaPositive : 0 < mantissa :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) mantissaLow
  have magnitudePositive : 0 < numerator.natAbs := by
    rw [numeratorMagnitude]
    exact Nat.mul_pos mantissaPositive (Nat.pow_pos (by decide))
  have numeratorNonzero : numerator ≠ 0 := Int.natAbs_pos.mp magnitudePositive
  have denominatorPositive : 0 < denominator := by
    rw [denominatorPower]
    exact Nat.pow_pos (by decide)
  have denominatorNonzero : denominator ≠ 0 := Nat.ne_of_gt denominatorPositive
  have floorValue : Fl.floorLog2Rat numerator.natAbs denominator = exponent := by
    rw [numeratorMagnitude, denominatorPower]
    exact cbrtW_dyadicFloor mantissa precision power mantissaLow mantissaHigh
  have sourceWidth : precision + shift = f.sb := by
    dsimp only [shift]
    omega
  have lowerSignificand : 2 ^ f.sb ≤ significand := by
    have h := Nat.mul_le_mul_right (2 ^ shift) mantissaLow
    simpa only [significand, ← Nat.pow_add, sourceWidth] using h
  have upperSignificand : significand < 2 ^ (f.sb + 1) := by
    have h := Nat.mul_lt_mul_of_pos_right mantissaHigh
      (Nat.pow_pos (n := shift) (by decide : 0 < (2 : Nat)))
    have hwidth : precision + 1 + shift = f.sb + 1 := by omega
    simpa only [significand, ← Nat.pow_add, hwidth] using h
  have significandNonzero : significand ≠ 0 := by
    have positive := Nat.pow_pos (n := f.sb) (by decide : 0 < (2 : Nat))
    omega
  have noCarry : ¬ significand ≥ 2 ^ (f.sb + 1) := by omega
  have notSubnormal : ¬ significand < 2 ^ f.sb := by omega
  have choosePower : max (exponent - f.sb) (1 - (f.bias : Int) - f.sb) = targetPower := by
    dsimp only [exponent, targetPower, shift] at *
    omega
  have targetExponent : targetPower + f.bias + f.sb = exponent + f.bias := by
    dsimp only [targetPower, exponent]
    omega
  have noOverflow : ¬ exponent ≥ (f.emax : Int) - f.bias := by
    dsimp only [exponent]
    omega
  have noUnderflow : ¬ exponent < -((f.bias : Int) + f.sb) - 1 := by
    dsimp only [exponent]
    omega
  have noPackOverflow : ¬ targetPower + f.bias + f.sb ≥ f.emax := by
    rw [targetExponent]
    dsimp only [exponent]
    omega
  have noPackOverflowAfterRewrite : ¬ exponent + f.bias ≥ f.emax := by
    dsimp only [exponent]
    omega
  have scaled := cbrtW_dyadicScale mantissa shift power
  change (mantissa * 2 ^ power.toNat) * 2 ^ (-targetPower).toNat =
    significand * ((2 ^ (-power).toNat) * 2 ^ targetPower.toNat) at scaled
  have rounded :
      Fl.roundQuotient
        (if targetPower ≥ 0 then (numerator.natAbs, denominator * 2 ^ targetPower.toNat)
          else (numerator.natAbs * 2 ^ (-targetPower).toNat, denominator)).1
        (if targetPower ≥ 0 then (numerator.natAbs, denominator * 2 ^ targetPower.toNat)
          else (numerator.natAbs * 2 ^ (-targetPower).toNat, denominator)).2 = significand := by
    by_cases nonnegative : targetPower ≥ 0
    · have negativePart : (-targetPower).toNat = 0 := by omega
      simp only [negativePart, Nat.pow_zero, Nat.mul_one] at scaled
      have exactNumerator : numerator.natAbs = significand *
          (denominator * 2 ^ targetPower.toNat) := by
        rw [numeratorMagnitude, denominatorPower]
        exact scaled
      simp only [nonnegative, ite_true, exactNumerator]
      exact cbrtR_roundQuotient_exact significand _
        (Nat.mul_pos denominatorPositive (Nat.pow_pos (by decide)))
    · have positivePart : targetPower.toNat = 0 := by omega
      simp only [positivePart, Nat.pow_zero, Nat.mul_one] at scaled
      have exactNumerator : numerator.natAbs * 2 ^ (-targetPower).toNat =
          significand * denominator := by
        rw [numeratorMagnitude, denominatorPower]
        exact scaled
      simp only [nonnegative, ite_false, exactNumerator]
      exact cbrtR_roundQuotient_exact significand denominator denominatorPositive
  simp only [Fl.roundRat, beq_iff_eq, denominatorNonzero, numeratorNonzero, ite_false,
    floorValue, noOverflow, noUnderflow, choosePower, rounded,
    Fl.packRounded, significandNonzero, noCarry, notSubnormal, noPackOverflow,
    targetExponent, noPackOverflowAfterRewrite, Nat.add_assoc]
  rfl

theorem cbrtW_normalParts {f : Fmt} (x : Fl f)
    (normal : 0 < x.expField) (finite : x.isfinite = true) :
    let mantissa := x.frac + 2 ^ f.sb
    let power : Int := (x.expField : Int) - f.bias - f.sb
    x.toRat.1.natAbs = mantissa * 2 ^ power.toNat ∧
      x.toRat.2 = 2 ^ (-power).toNat ∧
      decide (x.toRat.1 < 0) = x.signbit ∧
      x.toRat.1 = (if x.signbit then -(mantissa : Int) else (mantissa : Int)) *
        (2 ^ power.toNat : Nat) := by
  let mantissa := x.frac + 2 ^ f.sb
  let power : Int := (x.expField : Int) - f.bias - f.sb
  have exponentNonzero : x.expField ≠ 0 := by omega
  have mantissaPositive : 0 < mantissa := by
    have hp := Nat.pow_pos (n := f.sb) (by decide : 0 < (2 : Nat))
    dsimp only [mantissa]
    omega
  have positivePower : (0 : Int) < (2 ^ power.toNat : Nat) := by
    have h := Nat.pow_pos (n := power.toNat) (by decide : 0 < (2 : Nat))
    omega
  have positiveMantissa : (0 : Int) < (mantissa : Int) := by omega
  have positiveProduct := Int.mul_pos positiveMantissa positivePower
  have numeratorValue : x.toRat.1 =
      (if x.signbit then -(mantissa : Int) else (mantissa : Int)) *
        (2 ^ power.toNat : Nat) := by
    simp only [Fl.toRat, finite, Bool.not_true, Bool.false_eq_true, ite_false,
      beq_iff_eq, exponentNonzero]
    change (if power ≥ 0 then
      ((if x.signbit then -(mantissa : Int) else (mantissa : Int)) *
        (2 ^ power.toNat : Nat), 1)
      else ((if x.signbit then -(mantissa : Int) else (mantissa : Int)),
        2 ^ (-power).toNat)).1 = _
    by_cases nonnegative : power ≥ 0
    · simp only [nonnegative, ite_true]
    · have zero : power.toNat = 0 := by omega
      simp only [nonnegative, ite_false, zero, Nat.pow_zero, Int.natCast_one, Int.mul_one]
  have denominatorValue : x.toRat.2 = 2 ^ (-power).toNat := by
    simp only [Fl.toRat, finite, Bool.not_true, Bool.false_eq_true, ite_false,
      beq_iff_eq, exponentNonzero]
    change (if power ≥ 0 then
      ((if x.signbit then -(mantissa : Int) else (mantissa : Int)) *
        (2 ^ power.toNat : Nat), 1)
      else ((if x.signbit then -(mantissa : Int) else (mantissa : Int)),
        2 ^ (-power).toNat)).2 = _
    by_cases nonnegative : power ≥ 0
    · have zero : (-power).toNat = 0 := by omega
      simp only [nonnegative, ite_true, zero, Nat.pow_zero]
    · simp only [nonnegative, ite_false]
  dsimp only
  refine ⟨?_, denominatorValue, ?_, numeratorValue⟩
  · rw [numeratorValue]
    cases x.signbit <;> (simp only [Bool.false_eq_true, ite_false, ite_true,
      Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]; rfl)
  · rw [numeratorValue]
    cases x.signbit <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Int.neg_mul,
        decide_eq_false_iff_not, decide_eq_true_eq]
    all_goals omega

theorem cbrtW_normalExponentBound {f : Fmt} (x : Fl f)
    (finite : x.isfinite = true) : x.expField < f.emax := by
  have bound : x.expField < 2 ^ f.eb :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  have different : x.expField ≠ f.emax := by
    simpa only [Fl.isfinite, bne_iff_ne] using finite
  unfold Fmt.emax at *
  omega

theorem cbrtW_widenEncoding {source target : Fmt} (x : Fl source)
    (different : target ≠ source)
    (precision : source.sb ≤ target.sb)
    (bias : source.bias ≤ target.bias)
    (exponents : source.emax + (target.bias - source.bias) ≤ target.emax)
    (normal : 0 < x.expField) (finite : x.isfinite = true) :
    (Fl.convert x : Fl target) =
      Fl.ofBits ((if x.signbit then 2 ^ (target.eb + target.sb) else 0) +
        (x.expField + (target.bias - source.bias)) * 2 ^ target.sb +
        x.frac * 2 ^ (target.sb - source.sb)) := by
  have sourceBound := cbrtW_normalExponentBound x finite
  have exponentDifferent : x.expField ≠ source.emax := by omega
  have noNaN : x.isnan = false := by simp [Fl.isnan, exponentDifferent]
  have noInf : x.isinf = false := by simp [Fl.isinf, exponentDifferent]
  have parts := cbrtW_normalParts x normal finite
  dsimp only at parts
  have fractionBound : x.frac < 2 ^ source.sb :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  have high : x.frac + 2 ^ source.sb < 2 ^ (source.sb + 1) := by
    rw [Nat.pow_succ]
    omega
  have rounded := cbrtW_exactDyadicRound (f := target)
    x.toRat.1 x.toRat.2 (x.frac + 2 ^ source.sb) source.sb
    ((x.expField : Int) - source.bias - source.sb) x.signbit
    parts.1 parts.2.1 (by omega) high precision (by omega) (by omega)
  have exponentValue :
      ((x.expField : Int) - source.bias - source.sb + source.sb + target.bias).toNat =
        x.expField + (target.bias - source.bias) := by omega
  have widths : source.sb + (target.sb - source.sb) = target.sb := by omega
  have base : 2 ^ source.sb * 2 ^ (target.sb - source.sb) = 2 ^ target.sb := by
    rw [← Nat.pow_add, widths]
  have fractionValue :
      (x.frac + 2 ^ source.sb) * 2 ^ (target.sb - source.sb) - 2 ^ target.sb =
        x.frac * 2 ^ (target.sb - source.sb) := by
    rw [Nat.add_mul, base, Nat.add_sub_cancel]
  have conversion : (Fl.convert x : Fl target) =
      Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
    simp [Fl.convert, different, noNaN, noInf]
  rw [conversion, rounded, exponentValue, fractionValue, parts.2.2.1]

theorem cbrtW_widenFields {source target : Fmt} (x : Fl source)
    (different : target ≠ source)
    (precision : source.sb ≤ target.sb)
    (bias : source.bias ≤ target.bias)
    (exponents : source.emax + (target.bias - source.bias) ≤ target.emax)
    (normal : 0 < x.expField) (finite : x.isfinite = true) :
    let output := (Fl.convert x : Fl target)
    output.expField = x.expField + (target.bias - source.bias) ∧
      output.frac = x.frac * 2 ^ (target.sb - source.sb) ∧
      output.signbit = x.signbit ∧ output.isfinite = true ∧
      output.iszero = false ∧ 0 < output.expField := by
  have sourceBound := cbrtW_normalExponentBound x finite
  have exponentBound : x.expField + (target.bias - source.bias) < target.emax := by omega
  have exponentPositive : 0 < x.expField + (target.bias - source.bias) := by omega
  have rawExponentBound : x.expField + (target.bias - source.bias) < 2 ^ target.eb := by
    unfold Fmt.emax at exponentBound
    omega
  have oldFractionBound : x.frac < 2 ^ source.sb :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  have widths : source.sb + (target.sb - source.sb) = target.sb := by omega
  have fractionBound : x.frac * 2 ^ (target.sb - source.sb) < 2 ^ target.sb := by
    have bound := Nat.mul_lt_mul_of_pos_right oldFractionBound
      (Nat.pow_pos (n := target.sb - source.sb) (by decide : 0 < (2 : Nat)))
    simpa only [← Nat.pow_add, widths] using bound
  have fields := cbrtR_encodingFields (f := target) x.signbit
    (x.expField + (target.bias - source.bias)) (x.frac * 2 ^ (target.sb - source.sb))
    rawExponentBound fractionBound
  dsimp only at fields ⊢
  rw [cbrtW_widenEncoding x different precision bias exponents normal finite]
  refine ⟨fields.1, fields.2.1, fields.2.2.1, ?_, ?_, ?_⟩
  · simp only [Fl.isfinite, fields.1, bne_iff_ne]
    omega
  · have positive : 0 < (x.expField + (target.bias - source.bias)) * 2 ^ target.sb :=
      Nat.mul_pos exponentPositive (Nat.pow_pos (by decide))
    simp only [Fl.iszero, fields.2.2.2, beq_eq_false_iff_ne]
    omega
  · rw [fields.1]
    exact exponentPositive

theorem cbrtW_widenRational {source target : Fmt} (x : Fl source)
    (different : target ≠ source)
    (precision : source.sb ≤ target.sb)
    (bias : source.bias ≤ target.bias)
    (exponents : source.emax + (target.bias - source.bias) ≤ target.emax)
    (normal : 0 < x.expField) (finite : x.isfinite = true) :
    let output := (Fl.convert x : Fl target)
    output.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (output.toRat.2 : Int) := by
  let output := (Fl.convert x : Fl target)
  let mantissa := x.frac + 2 ^ source.sb
  let power : Int := (x.expField : Int) - source.bias - source.sb
  let shift := target.sb - source.sb
  let targetPower : Int := power - shift
  let targetMantissa := mantissa * 2 ^ shift
  have fields := cbrtW_widenFields x different precision bias exponents normal finite
  change output.expField = x.expField + (target.bias - source.bias) ∧
    output.frac = x.frac * 2 ^ shift ∧ output.signbit = x.signbit ∧
    output.isfinite = true ∧ output.iszero = false ∧ 0 < output.expField at fields
  have oldParts := cbrtW_normalParts x normal finite
  have newParts := cbrtW_normalParts output fields.2.2.2.2.2 fields.2.2.2.1
  dsimp only at oldParts newParts
  have widths : source.sb + shift = target.sb := by dsimp only [shift]; omega
  have mantissaValue : output.frac + 2 ^ target.sb = targetMantissa := by
    rw [fields.2.1]
    dsimp only [targetMantissa, mantissa]
    rw [Nat.add_mul, ← Nat.pow_add, widths]
  have powerValue : (output.expField : Int) - target.bias - target.sb = targetPower := by
    rw [fields.1]
    dsimp only [targetPower, power, shift]
    omega
  have oldNumerator : x.toRat.1 =
      (if x.signbit then -(mantissa : Int) else (mantissa : Int)) * (2 ^ power.toNat : Nat) :=
    oldParts.2.2.2
  have oldDenominator : x.toRat.2 = 2 ^ (-power).toNat := oldParts.2.1
  have newNumerator : output.toRat.1 =
      (if x.signbit then -(targetMantissa : Int) else (targetMantissa : Int)) *
        (2 ^ targetPower.toNat : Nat) := by
    simpa only [fields.2.2.1, mantissaValue, powerValue] using newParts.2.2.2
  have newDenominator : output.toRat.2 = 2 ^ (-targetPower).toNat := by
    simpa only [powerValue] using newParts.2.1
  have scaled := cbrtW_dyadicScale mantissa shift power
  change (mantissa * 2 ^ power.toNat) * 2 ^ (-targetPower).toNat =
    targetMantissa * ((2 ^ (-power).toNat) * 2 ^ targetPower.toNat) at scaled
  have naturalEquality : (targetMantissa * 2 ^ targetPower.toNat) * 2 ^ (-power).toNat =
      (mantissa * 2 ^ power.toNat) * 2 ^ (-targetPower).toNat := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using scaled.symm
  have integerEquality := congrArg (fun value : Nat => (value : Int)) naturalEquality
  simp only [Int.natCast_mul] at integerEquality
  change output.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (output.toRat.2 : Int)
  rw [oldNumerator, oldDenominator, newNumerator, newDenominator]
  cases sign : x.signbit with
  | false =>
    simpa only [sign, Bool.false_eq_true, ite_false] using integerEquality
  | true =>
    simpa only [sign, ite_true, Int.neg_mul] using congrArg (fun z : Int => -z) integerEquality

theorem cbrtW_singleToDouble (x : FV .f32)
    (normal : 0 < x.expField) (finite : x.isfinite = true) :
    let output := (Fl.convert x : FV .f64)
    output.expField = x.expField + 896 ∧
      output.frac = x.frac * 2 ^ 29 ∧ output.signbit = x.signbit ∧
      output.isfinite = true ∧ output.iszero = false ∧ 0 < output.expField ∧
      output.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (output.toRat.2 : Int) := by
  have fields := cbrtW_widenFields (source := single) (target := double) x
    (by decide) (by decide) (by decide) (by decide) normal finite
  have rational := cbrtW_widenRational (source := single) (target := double) x
    (by decide) (by decide) (by decide) (by decide) normal finite
  dsimp only [single, double, Fmt.bias, Fmt.emax] at fields rational
  exact ⟨fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1,
    fields.2.2.2.2.1, fields.2.2.2.2.2, rational⟩

theorem cbrtW_convertWindow {source target : Fmt} (x : Fl source)
    (different : target ≠ source) (precision : 3 ≤ target.sb)
    (normal : 0 < x.expField) (finite : x.isfinite = true)
    (low high : Int)
    (normalLow : 1 - (target.bias : Int) ≤ low)
    (normalHigh : high ≤ (target.emax : Int) - target.bias - 1)
    (lower : x.toRat.2 * 2 ^ low.toNat ≤ x.toRat.1.natAbs * 2 ^ (-low).toNat)
    (upper : x.toRat.1.natAbs * 2 ^ (-high).toNat < x.toRat.2 * 2 ^ high.toNat) :
    let output := (Fl.convert x : Fl target)
    (output.isfinite = true ∧ output.iszero = false ∧ output.signbit = x.signbit ∧
      0 < output.expField) ∧
      (15 * x.toRat.1.natAbs * output.toRat.2 ≤ 16 * output.toRat.1.natAbs * x.toRat.2 ∧
       16 * output.toRat.1.natAbs * x.toRat.2 ≤ 17 * x.toRat.1.natAbs * output.toRat.2) := by
  have parts := cbrtW_normalParts x normal finite
  dsimp only at parts
  have mantissaPositive : 0 < x.frac + 2 ^ source.sb := by
    have hp := Nat.pow_pos (n := source.sb) (by decide : 0 < (2 : Nat))
    omega
  have magnitudePositive : 0 < x.toRat.1.natAbs := by
    rw [parts.1]
    exact Nat.mul_pos mantissaPositive (Nat.pow_pos (by decide))
  have numeratorNonzero : x.toRat.1 ≠ 0 := Int.natAbs_pos.mp magnitudePositive
  have denominatorPositive : 0 < x.toRat.2 := by
    rw [parts.2.1]
    exact Nat.pow_pos (by decide)
  have sourceBound := cbrtW_normalExponentBound x finite
  have exponentDifferent : x.expField ≠ source.emax := by omega
  have noNaN : x.isnan = false := by simp [Fl.isnan, exponentDifferent]
  have noInf : x.isinf = false := by simp [Fl.isinf, exponentDifferent]
  have conversion : (Fl.convert x : Fl target) =
      Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
    simp [Fl.convert, different, noNaN, noInf]
  have rounded := cbrtR_roundRatWindow (f := target) x.toRat.1 x.toRat.2 x.signbit
    low high precision numeratorNonzero denominatorPositive normalLow normalHigh lower upper
  dsimp only
  rw [conversion]
  simpa only [parts.2.2.1] using rounded

theorem cbrtW_ofToF64 (x : Fl double) : Fl.ofF64 (Fl.toF64 x) = x := by
  cases x with
  | mk bits =>
    have bound : bits.val < 2 ^ 64 := bits.isLt
    apply congrArg Fl.mk
    apply Fin.ext
    change (bits.val % 2 ^ 64) % 2 ^ 64 = bits.val
    simp only [Nat.mod_eq_of_lt bound]

theorem cbrtW_toD32 (x : FV .f32)
    (normal : 0 < x.expField) (finite : x.isfinite = true) :
    let output := FP.toD x
    Float.F64.isfinite output = true ∧ Float.F64.iszero output = false ∧
      Float.F64.signbit output = x.signbit ∧ 0 < Float.F64.exponentField output ∧
      (Float.F64.toRat output).1 * (x.toRat.2 : Int) =
        x.toRat.1 * ((Float.F64.toRat output).2 : Int) ∧
      (Float.F64.toRat output).1.natAbs * x.toRat.2 =
        x.toRat.1.natAbs * (Float.F64.toRat output).2 := by
  have converted := cbrtW_singleToDouble x normal finite
  dsimp only at converted ⊢
  have view : Fl.ofF64 (FP.toD x) = (Fl.convert x : FV .f64) :=
    cbrtW_ofToF64 (Fl.convert x : Fl double)
  have finiteOutput : Float.F64.isfinite (FP.toD x) = true := by
    rw [← cbrtR_ofF64Finite, view]
    exact converted.2.2.2.1
  have nonzeroOutput : Float.F64.iszero (FP.toD x) = false := by
    rw [← cbrtR_ofF64Zero, view]
    exact converted.2.2.2.2.1
  have signOutput : Float.F64.signbit (FP.toD x) = x.signbit := by
    rw [← cbrtR_ofF64Signbit, view]
    exact converted.2.2.1
  have normalOutput : 0 < Float.F64.exponentField (FP.toD x) := by
    rw [← cbrtR_ofF64Exponent, view]
    exact converted.2.2.2.2.2.1
  have rational : (Float.F64.toRat (FP.toD x)).1 * (x.toRat.2 : Int) =
      x.toRat.1 * ((Float.F64.toRat (FP.toD x)).2 : Int) := by
    rw [← cbrtR_ofF64ToRat, view]
    exact converted.2.2.2.2.2.2
  have magnitude : (Float.F64.toRat (FP.toD x)).1.natAbs * x.toRat.2 =
      x.toRat.1.natAbs * (Float.F64.toRat (FP.toD x)).2 := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs rational
  exact ⟨finiteOutput, nonzeroOutput, signOutput, normalOutput, rational, magnitude⟩

theorem cbrtW_ofD32Window (x : Float.F64)
    (normal : 0 < Float.F64.exponentField x) (finite : Float.F64.isfinite x = true)
    (low high : Int) (normalLow : -126 ≤ low) (normalHigh : high ≤ 127)
    (lower : (Float.F64.toRat x).2 * 2 ^ low.toNat ≤
      (Float.F64.toRat x).1.natAbs * 2 ^ (-low).toNat)
    (upper : (Float.F64.toRat x).1.natAbs * 2 ^ (-high).toNat <
      (Float.F64.toRat x).2 * 2 ^ high.toNat) :
    let output := (FP.ofD x : FV .f32)
    (output.isfinite = true ∧ output.iszero = false ∧
      output.signbit = Float.F64.signbit x ∧ 0 < output.expField) ∧
      (15 * (Float.F64.toRat x).1.natAbs * output.toRat.2 ≤
        16 * output.toRat.1.natAbs * (Float.F64.toRat x).2 ∧
       16 * output.toRat.1.natAbs * (Float.F64.toRat x).2 ≤
        17 * (Float.F64.toRat x).1.natAbs * output.toRat.2) := by
  have sourceNormal : 0 < (Fl.ofF64 x).expField := by
    rw [cbrtR_ofF64Exponent]
    exact normal
  have sourceFinite : (Fl.ofF64 x).isfinite = true := by
    rw [cbrtR_ofF64Finite]
    exact finite
  have h := cbrtW_convertWindow (source := double) (target := single) (Fl.ofF64 x)
    (by decide) (by decide) sourceNormal sourceFinite low high
    normalLow normalHigh
    (by simpa only [cbrtR_ofF64ToRat] using lower)
    (by simpa only [cbrtR_ofF64ToRat] using upper)
  simp only [FP.ofD, cbrtR_ofF64ToRat, cbrtR_ofF64Signbit] at h ⊢
  exact h

theorem cbrtW_ofBitsToBits {f : Fmt} (x : Fl f) :
    Fl.ofBits x.toBits = x := by
  cases x with
  | mk bits =>
    apply congrArg Fl.mk
    apply Fin.ext
    change bits.val % 2 ^ f.width = bits.val
    exact Nat.mod_eq_of_lt bits.isLt

theorem cbrtW_convertSame {f : Fmt} (x : Fl f) :
    (Fl.convert x : Fl f) = x := by
  simpa only [Fl.convert, beq_self_eq_true, ite_true] using cbrtW_ofBitsToBits x

theorem tailCbrtRoundNatural (n d e m : Nat)
    (numerator : 0 < n) (denominator : 0 < d) (smallExponent : e ≤ 51)
    (lower : d * 2 ^ e ≤ n) (upper : n < d * 2 ^ (e + 1))
    (mantissaLow : 2 ^ 52 ≤ m) (mantissaHigh : m < 2 ^ 53)
    (rounded : Float.F64.roundQuotient (n * 2 ^ (52 - e)) d = m) :
    Float.F64.roundRat (n : Int) d false =
      Float.F64.ofBits ((e + 1023) * 2 ^ 52 + (m - 2 ^ 52)) := by
  have low := cbrtR_exponentGeOfScaled n d 0 (e : Int) denominator
    (by simpa using lower)
  have high := cbrtR_exponentLtOfScaled n d (e + 1 : Nat)
    numerator denominator (by
      have h0 : (-((e + 1 : Nat) : Int)).toNat = 0 := by omega
      simpa only [h0, Nat.pow_zero, Nat.mul_one, Int.toNat_natCast] using upper)
  have log : Float.F64.floorLog2Rat n d = (e : Int) := by
    change Fl.floorLog2Rat n d = (e : Int)
    omega
  have nNonzero : n ≠ 0 := by omega
  have dNonzero : d ≠ 0 := by omega
  have nIntNonzero : (n : Int) ≠ 0 := by omega
  have nNotNegative : ¬ (n : Int) < 0 := by omega
  have sign : decide ((n : Int) < 0) = false := by simp [nNotNegative]
  have noOverflow : ¬ (e : Int) ≥ 1024 := by omega
  have noUnderflow : ¬ (e : Int) < -1075 := by omega
  have scale : max ((e : Int) - 52) (-1074) = (e : Int) - 52 := by omega
  have negativeScale : ¬ (e : Int) - 52 ≥ 0 := by omega
  have scaleNat : (-((e : Int) - 52)).toNat = 52 - e := by omega
  have mNonzero : m ≠ 0 := by omega
  have noCarry : ¬ m ≥ 2 ^ 53 := by omega
  have notSubnormal : ¬ m < 2 ^ 52 := by omega
  have packedExponent : (e : Int) - 52 + 1075 = e + 1023 := by omega
  have noPackOverflow : ¬ (e : Int) + 1023 ≥ 2047 := by omega
  have packedNat : ((e : Int) + 1023).toNat = e + 1023 := by omega
  simp only [Float.F64.roundRat, beq_iff_eq, dNonzero, nIntNonzero,
    ite_false, Int.natAbs_natCast, log, noOverflow, noUnderflow, scale,
    negativeScale, scaleNat, rounded, sign, Bool.false_eq_true,
    Float.F64.packRounded, mNonzero, noCarry, packedExponent,
    noPackOverflow, notSubnormal, packedNat, Nat.zero_add]

theorem tailCbrtFP64OfInt3 :
    FP.ofInt .f64 3 = FP.lit .f64 0x4008000000000000 := by
  change (Fl.roundRat 3 1 false : Fl double) = _
  exact cbrtW_exactDyadicRound 3 1 3 1 0 false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem cbrtI_normalFacts {f : Fmt} (x : Fl f)
    (normal : 0 < x.expField) (finite : x.isfinite = true) :
    0 < x.toRat.2 ∧ 0 < x.toRat.1.natAbs ∧
      decide (x.toRat.1 < 0) = x.signbit := by
  have parts := cbrtW_normalParts x normal finite
  dsimp only at parts
  have mantissa : 0 < x.frac + 2 ^ f.sb := by
    have hp := Nat.pow_pos (n := f.sb) (by decide : 0 < (2 : Nat))
    omega
  refine ⟨?_, ?_, parts.2.2.1⟩
  · rw [parts.2.1]
    exact Nat.pow_pos (by decide)
  · rw [parts.1]
    exact Nat.mul_pos mantissa (Nat.pow_pos (by decide))

theorem cbrtW_zeroFractionZeroMagnitude {f : Fmt} (x : Fl f)
    (exponent : x.expField = 0) (fraction : x.frac = 0) : x.magnitude = 0 := by
  let b := 2 ^ f.sb
  let e := 2 ^ f.eb
  have quotient : (x.toBits / b / e) * e = x.toBits / b := by
    have divided := Nat.div_add_mod' (x.toBits / b) e
    have remainder : (x.toBits / b) % e = 0 := exponent
    simpa only [remainder, Nat.add_zero] using divided
  have bits : (x.toBits / b) * b = x.toBits := by
    have divided := Nat.div_add_mod' x.toBits b
    have remainder : x.toBits % b = 0 := fraction
    simpa only [remainder, Nat.add_zero] using divided
  have factor : (x.toBits / b / e) * (e * b) = x.toBits := by
    rw [← Nat.mul_assoc, quotient]
    exact bits
  change x.toBits % 2 ^ (f.eb + f.sb) = 0
  rw [Nat.pow_add]
  change x.toBits % (e * b) = 0
  rw [← factor]
  simp only [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]

theorem cbrtW_subnormalParts {f : Fmt} (x : Fl f)
    (exponent : x.expField = 0) (finite : x.isfinite = true) (nonzero : x.iszero = false) :
    let power : Int := 1 - (f.bias : Int) - f.sb
    0 < x.frac ∧
      x.toRat.1.natAbs = x.frac * 2 ^ power.toNat ∧
      x.toRat.2 = 2 ^ (-power).toNat ∧
      decide (x.toRat.1 < 0) = x.signbit ∧
      x.toRat.1 = (if x.signbit then -(x.frac : Int) else (x.frac : Int)) *
        (2 ^ power.toNat : Nat) := by
  let power : Int := 1 - (f.bias : Int) - f.sb
  have fractionPositive : 0 < x.frac := by
    have magnitudeNonzero : x.magnitude ≠ 0 := by
      simpa only [Fl.iszero, beq_eq_false_iff_ne] using nonzero
    by_cases fraction : x.frac = 0
    · exact False.elim (magnitudeNonzero (cbrtW_zeroFractionZeroMagnitude x exponent fraction))
    · omega
  have positivePower : (0 : Int) < (2 ^ power.toNat : Nat) := by
    have h := Nat.pow_pos (n := power.toNat) (by decide : 0 < (2 : Nat))
    omega
  have positiveFraction : (0 : Int) < (x.frac : Int) := by omega
  have positiveProduct := Int.mul_pos positiveFraction positivePower
  have numeratorValue : x.toRat.1 =
      (if x.signbit then -(x.frac : Int) else (x.frac : Int)) *
        (2 ^ power.toNat : Nat) := by
    simp only [Fl.toRat, finite, Bool.not_true, Bool.false_eq_true, ite_false,
      exponent, beq_self_eq_true, ite_true, Nat.add_zero]
    change (if power ≥ 0 then
      ((if x.signbit then -(x.frac : Int) else (x.frac : Int)) *
        (2 ^ power.toNat : Nat), 1)
      else ((if x.signbit then -(x.frac : Int) else (x.frac : Int)),
        2 ^ (-power).toNat)).1 = _
    by_cases nonnegative : power ≥ 0
    · simp only [nonnegative, ite_true]
    · have zero : power.toNat = 0 := by omega
      simp only [nonnegative, ite_false, zero, Nat.pow_zero, Int.natCast_one, Int.mul_one]
  have denominatorValue : x.toRat.2 = 2 ^ (-power).toNat := by
    simp only [Fl.toRat, finite, Bool.not_true, Bool.false_eq_true, ite_false,
      exponent, beq_self_eq_true, ite_true, Nat.add_zero]
    change (if power ≥ 0 then
      ((if x.signbit then -(x.frac : Int) else (x.frac : Int)) *
        (2 ^ power.toNat : Nat), 1)
      else ((if x.signbit then -(x.frac : Int) else (x.frac : Int)),
        2 ^ (-power).toNat)).2 = _
    by_cases nonnegative : power ≥ 0
    · have zero : (-power).toNat = 0 := by omega
      simp only [nonnegative, ite_true, zero, Nat.pow_zero]
    · simp only [nonnegative, ite_false]
  dsimp only
  refine ⟨fractionPositive, ?_, denominatorValue, ?_, numeratorValue⟩
  · rw [numeratorValue]
    cases x.signbit <;> (simp only [Bool.false_eq_true, ite_false, ite_true,
      Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]; rfl)
  · rw [numeratorValue]
    cases x.signbit <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Int.neg_mul,
        decide_eq_false_iff_not, decide_eq_true_eq]
    all_goals omega

theorem cbrtW_finiteNonzeroFacts {f : Fmt} (x : Fl f)
    (finite : x.isfinite = true) (nonzero : x.iszero = false) :
    0 < x.toRat.2 ∧ 0 < x.toRat.1.natAbs ∧
      decide (x.toRat.1 < 0) = x.signbit := by
  by_cases exponent : x.expField = 0
  · have parts := cbrtW_subnormalParts x exponent finite nonzero
    dsimp only at parts
    refine ⟨?_, ?_, parts.2.2.2.1⟩
    · rw [parts.2.2.1]
      exact Nat.pow_pos (by decide)
    · rw [parts.2.1]
      exact Nat.mul_pos parts.1 (Nat.pow_pos (by decide))
  · exact cbrtI_normalFacts x (by omega) finite

theorem cbrtW_convertFiniteWindow {source target : Fmt} (x : Fl source)
    (different : target ≠ source) (precision : 3 ≤ target.sb)
    (finite : x.isfinite = true) (nonzero : x.iszero = false)
    (low high : Int)
    (normalLow : 1 - (target.bias : Int) ≤ low)
    (normalHigh : high ≤ (target.emax : Int) - target.bias - 1)
    (lower : x.toRat.2 * 2 ^ low.toNat ≤ x.toRat.1.natAbs * 2 ^ (-low).toNat)
    (upper : x.toRat.1.natAbs * 2 ^ (-high).toNat < x.toRat.2 * 2 ^ high.toNat) :
    let output := (Fl.convert x : Fl target)
    (output.isfinite = true ∧ output.iszero = false ∧ output.signbit = x.signbit ∧
      0 < output.expField) ∧
      (15 * x.toRat.1.natAbs * output.toRat.2 ≤ 16 * output.toRat.1.natAbs * x.toRat.2 ∧
       16 * output.toRat.1.natAbs * x.toRat.2 ≤ 17 * x.toRat.1.natAbs * output.toRat.2) := by
  have facts := cbrtW_finiteNonzeroFacts x finite nonzero
  have exponentBound := cbrtW_normalExponentBound x finite
  have exponentDifferent : x.expField ≠ source.emax := by omega
  have noNaN : x.isnan = false := by simp [Fl.isnan, exponentDifferent]
  have noInf : x.isinf = false := by simp [Fl.isinf, exponentDifferent]
  have conversion : (Fl.convert x : Fl target) =
      Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
    simp [Fl.convert, different, noNaN, noInf]
  have rounded := cbrtR_roundRatWindow (f := target) x.toRat.1 x.toRat.2 x.signbit
    low high precision (Int.natAbs_pos.mp facts.2.1) facts.1 normalLow normalHigh lower upper
  dsimp only
  rw [conversion]
  simpa only [facts.2.2] using rounded

theorem cbrtF32_recipeFields (x : FV .f32) (magic : Nat)
    (magicLow : 642849266 ≤ magic) (magicHigh : magic ≤ 709958130) :
    let u := Bits.poshighword32 x
    let v := (u / 3 + magic) % 2 ^ 32
    let t := FP.copysign (Bits.fromhighword32 v) x
    t.isfinite = true ∧ t.iszero = false ∧ t.signbit = x.signbit ∧
      t.expField = v / 2 ^ 23 ∧ 76 ≤ t.expField ∧ t.expField ≤ 169 := by
  let u := Bits.poshighword32 x
  let v := (u / 3 + magic) % 2 ^ 32
  let e := v / 2 ^ 23
  let r := v % 2 ^ 23
  let t := FP.copysign (Bits.fromhighword32 v) x
  let encoded : FV .f32 :=
    Fl.ofBits ((if x.signbit then 2 ^ 31 else 0) + e * 2 ^ 23 + r)
  have unsigned : u < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have rawLow : 76 * 2 ^ 23 ≤ u / 3 + magic := by omega
  have rawHigh : u / 3 + magic < 170 * 2 ^ 23 := by omega
  have rawFits : u / 3 + magic < 2 ^ 32 := by omega
  have rawEquation : v = u / 3 + magic := Nat.mod_eq_of_lt rawFits
  have valueLow : 76 * 2 ^ 23 ≤ v := by rw [rawEquation]; exact rawLow
  have valueHigh : v < 170 * 2 ^ 23 := by rw [rawEquation]; exact rawHigh
  have value31 : v < 2 ^ 31 := by omega
  have value32 : v < 2 ^ 32 := by omega
  have exponent : 76 ≤ e ∧ e ≤ 169 := by dsimp only [e]; omega
  have fraction : r < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have decomposition : e * 2 ^ 23 + r = v := Nat.div_add_mod' v _
  have ht : t = encoded := by
    change (Fl.ofBits ((v % 2 ^ 32 % 2 ^ 32 % 2 ^ 31) +
      (if x.signbit then 2 ^ 31 else 0)) : FV .f32) = encoded
    simp only [Nat.mod_eq_of_lt value32, Nat.mod_eq_of_lt value31]
    apply congrArg Fl.ofBits
    change v + (if x.signbit then 2 ^ 31 else 0) =
      (if x.signbit then 2 ^ 31 else 0) + e * 2 ^ 23 + r
    omega
  have fields := cbrtR_encodingFields (f := single) x.signbit e r
    (by change e < 256; omega) fraction
  have klass := cbrtR_normalEncodingClass (f := single) x.signbit e r
    (by omega) (by change e < 255; omega) fraction
  change t.isfinite = true ∧ t.iszero = false ∧ t.signbit = x.signbit ∧
    t.expField = e ∧ 76 ≤ t.expField ∧ t.expField ≤ 169
  rw [ht]
  have hexp : encoded.expField = e := fields.1
  exact ⟨klass.1, klass.2.1, klass.2.2.1, hexp,
    by rw [hexp]; exact exponent.1,
    by rw [hexp]; exact exponent.2⟩

end JuliaLean.Proofs.base.special.cbrtArchiveSectionA
