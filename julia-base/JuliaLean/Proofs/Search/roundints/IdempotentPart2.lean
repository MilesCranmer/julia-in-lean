import JuliaLean.base.floatfuncs

namespace JuliaLean.Proofs.Search.roundints.Rounding.IntegerStructure

open JuliaLean JuliaLean.Float JuliaLean.Promotion

private theorem ofBits_toBits {f : Fmt} (x : Fl f) : Fl.ofBits x.toBits = x := by
  cases x with
  | mk b =>
    apply congrArg Fl.mk
    apply Fin.ext
    exact Nat.mod_eq_of_lt b.isLt

private theorem finite_denominator_positive {f : Fmt} (x : Fl f)
    (h : x.isfinite = true) : 0 < x.toRat.2 := by
  simp only [Fl.toRat, h, Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> split <;> dsimp
  all_goals first | exact Nat.zero_lt_succ _ | exact Nat.pow_pos (by decide)

private theorem finite_numerator_sign {f : Fmt} (x : Fl f)
    (h : x.isfinite = true) :
    (x.signbit = false → 0 ≤ x.toRat.1) ∧
    (x.signbit = true → x.toRat.1 ≤ 0) := by
  constructor
  · intro hs
    simp only [Fl.toRat, h, Bool.not_true, Bool.false_eq_true, ite_false,
      hs]
    split <;> split <;> dsimp
    all_goals first
      | exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      | exact Int.natCast_nonneg _
  · intro hs
    simp only [Fl.toRat, h, Bool.not_true, Bool.false_eq_true, ite_false,
      hs, ite_true]
    split <;> split <;> dsimp
    all_goals first
      | exact Int.mul_nonpos_of_nonpos_of_nonneg
          (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
      | exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)

private theorem roundQuotient_adjacent (n d : Nat) :
    Fl.roundQuotient n d = n / d ∨ Fl.roundQuotient n d = n / d + 1 := by
  simp only [Fl.roundQuotient]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem roundQuotient_exact (q d : Nat) (hd : 0 < d) :
    Fl.roundQuotient (q * d) d = q := by
  simp [Fl.roundQuotient, Nat.mul_div_cancel q hd, Nat.ne_of_lt hd]

private theorem log2_ratio_upper (n d : Nat) (hd : 0 < d) :
    n * 2 ^ d.log2 < d * 2 ^ (n.log2 + 1) := by
  have hn : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hdl : 2 ^ d.log2 ≤ d := Nat.log2_self_le (by omega)
  have hs := Nat.mul_lt_mul_of_pos_right hn
    (Nat.pow_pos (n := d.log2) (by decide : 0 < (2 : Nat)))
  have hm := Nat.mul_le_mul_left (2 ^ (n.log2 + 1)) hdl
  exact Nat.lt_of_lt_of_le hs (by simpa only [Nat.mul_comm] using hm)

private theorem floorLog2Rat_shifted_upper (n d : Nat) (hd : 0 < d) :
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

private theorem scaled_numerator_lt (n d p : Nat) (k : Int) (hd : 0 < d)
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

private theorem roundQuotient_le_of_lt (n d b : Nat) (hd : 0 < d) (h : n < d * b) :
    Fl.roundQuotient n d ≤ b := by
  have hdiv : n / d < b := (Nat.div_lt_iff_lt_mul hd).mpr
    (by simpa only [Nat.mul_comm] using h)
  rcases roundQuotient_adjacent n d with hr | hr <;> omega

private theorem scaled_roundQuotient_bound (n d p : Nat) (k : Int) (hd : 0 < d)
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

private theorem floorLog2Rat_shifted_lower (n d : Nat) (hn : 0 < n) :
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

private theorem scaled_numerator_ge (n d p : Nat) (k : Int) (hn : 0 < n) (hd : 0 < d)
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

private theorem roundQuotient_ge_of_le (n d b : Nat) (hd : 0 < d) (h : d * b ≤ n) :
    b ≤ Fl.roundQuotient n d := by
  have hdiv : b ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr
    (by simpa only [Nat.mul_comm] using h)
  rcases roundQuotient_adjacent n d with hr | hr <;> omega

private theorem scaled_roundQuotient_lower_bound (n d p : Nat) (k : Int)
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

private def signedMantissa (negative : Bool) (q : Nat) : Int :=
  if negative then -(q : Int) else (q : Int)

private def dyadicPair (negative : Bool) (q : Nat) (k : Int) : Int × Nat :=
  if k ≥ 0 then (signedMantissa negative q * (2 ^ k.toNat : Nat), 1)
  else (signedMantissa negative q, 2 ^ (-k).toNat)

private theorem encoding_fields {f : Fmt} (s : Bool) (e r : Nat)
    (he : e < 2 ^ f.eb) (hr : r < 2 ^ f.sb) :
    let x : Fl f := Fl.ofBits
      ((if s then 2 ^ (f.eb + f.sb) else 0) + e * 2 ^ f.sb + r)
    x.expField = e ∧ x.frac = r ∧ x.signbit = s := by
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
  · unfold Fl.signbit
    rw [hbits, Nat.pow_add]
    cases s <;> simp only [Bool.false_eq_true, ite_false, Nat.zero_add, ite_true,
      Nat.add_mul, Nat.add_assoc, decide_eq_false_iff_not, decide_eq_true_eq]
    all_goals omega

private theorem normal_bits_decode {f : Fmt} (s : Bool) (m e : Nat)
    (hmlo : 2 ^ f.sb ≤ m) (hmhi : m < 2 ^ (f.sb + 1))
    (hepos : 0 < e) (he : e < f.emax) :
    let x : Fl f := Fl.ofBits
      ((if s then 2 ^ (f.eb + f.sb) else 0) + e * 2 ^ f.sb + (m - 2 ^ f.sb))
    x.isfinite = true ∧ x.signbit = s ∧
      x.toRat = dyadicPair s m ((e : Int) - f.bias - f.sb) := by
  have heraw : e < 2 ^ f.eb := by
    have hp : 0 < 2 ^ f.eb := Nat.pow_pos (by decide)
    unfold Fmt.emax at he
    omega
  have hr : m - 2 ^ f.sb < 2 ^ f.sb := by
    rw [Nat.pow_succ] at hmhi
    omega
  have fields := encoding_fields (f := f) s e (m - 2 ^ f.sb) heraw hr
  dsimp only at fields ⊢
  have hf : (Fl.ofBits ((if s then 2 ^ (f.eb + f.sb) else 0) +
      e * 2 ^ f.sb + (m - 2 ^ f.sb)) : Fl f).isfinite = true := by
    simp only [Fl.isfinite, fields.1, bne_iff_ne]
    omega
  refine ⟨hf, fields.2.2, ?_⟩
  have he0 : e ≠ 0 := by omega
  have hm : m - 2 ^ f.sb + 2 ^ f.sb = m := Nat.sub_add_cancel hmlo
  simp only [Fl.toRat, hf, Bool.not_true, Bool.false_eq_true, ite_false,
    fields.1, fields.2.1, fields.2.2, beq_iff_eq, he0, hm, dyadicPair, signedMantissa]

private theorem subnormal_bits_decode {f : Fmt} (s : Bool) (q : Nat)
    (hq : q < 2 ^ f.sb) (he : 0 < f.emax) :
    let x : Fl f := Fl.ofBits ((if s then 2 ^ (f.eb + f.sb) else 0) + q)
    x.isfinite = true ∧ x.signbit = s ∧
      x.toRat = dyadicPair s q (1 - (f.bias : Int) - f.sb) := by
  have fields := encoding_fields (f := f) s 0 q (Nat.pow_pos (by decide)) hq
  simp only [Nat.zero_mul, Nat.add_zero] at fields
  dsimp only
  have hf : (Fl.ofBits ((if s then 2 ^ (f.eb + f.sb) else 0) + q) : Fl f).isfinite = true := by
    simp only [Fl.isfinite, fields.1, bne_iff_ne]
    omega
  refine ⟨hf, fields.2.2, ?_⟩
  simp only [Fl.toRat, hf, Bool.not_true, Bool.false_eq_true, ite_false,
    fields.1, fields.2.1, fields.2.2, beq_self_eq_true, ite_true, Nat.add_zero,
    dyadicPair, signedMantissa]

private theorem dyadicPair_value (s : Bool) (q : Nat) (k : Int) :
    (dyadicPair s q k).1 * (2 ^ (-k).toNat : Nat) =
      signedMantissa s q * (2 ^ k.toNat : Nat) * (dyadicPair s q k).2 := by
  by_cases hk : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [dyadicPair, hk, ite_true, hz, Nat.pow_zero, Int.natCast_one, Int.mul_one]
  · have hz : k.toNat = 0 := by omega
    simp only [dyadicPair, hk, ite_false, hz, Nat.pow_zero, Int.natCast_one, Int.mul_one]

private theorem packRounded_toRat_no_carry {f : Fmt} (s : Bool) (q : Nat) (k : Int)
    (hq0 : q ≠ 0) (hq : q < 2 ^ (f.sb + 1))
    (hk : 1 - (f.bias : Int) - f.sb ≤ k)
    (hi : k + f.bias + f.sb < f.emax)
    (hn : 2 ^ f.sb ≤ q ∨ k = 1 - (f.bias : Int) - f.sb) :
    (Fl.packRounded s q k : Fl f).toRat = dyadicPair s q k := by
  have hc : ¬q ≥ 2 ^ (f.sb + 1) := by omega
  have hie : ¬k + f.bias + f.sb ≥ f.emax := by omega
  simp only [Fl.packRounded, beq_iff_eq, hq0, ite_false, hc, hie]
  by_cases hsmall : q < 2 ^ f.sb
  · rw [ite_eq_left hsmall]
    have hemax : 0 < f.emax := by omega
    have hkeq : k = 1 - (f.bias : Int) - f.sb := by omega
    exact (subnormal_bits_decode s q hsmall hemax).2.2.trans (congrArg (dyadicPair s q) hkeq.symm)
  · rw [ite_eq_right hsmall]
    have he0 : 0 ≤ k + f.bias + f.sb := by omega
    have hepos : 0 < (k + f.bias + f.sb).toNat := by omega
    have he : (k + f.bias + f.sb).toNat < f.emax := by omega
    have hp : (((k + f.bias + f.sb).toNat : Nat) : Int) - f.bias - f.sb = k := by omega
    have hd := (normal_bits_decode s q (k + f.bias + f.sb).toNat
      (by omega) hq hepos he).2.2
    simpa only [hp, Nat.add_assoc] using hd

private theorem dyadicPair_carry_value (s : Bool) (m : Nat) (k : Int) :
    (dyadicPair s m (k + 1)).1 * (2 ^ (-k).toNat : Nat) =
      signedMantissa s (2 * m) * (2 ^ k.toNat : Nat) *
        (dyadicPair s m (k + 1)).2 := by
  by_cases hk : 0 ≤ k
  · have hp : k + 1 ≥ 0 := by omega
    have hz : (-k).toNat = 0 := by omega
    have he : (k + 1).toNat = k.toNat + 1 := by omega
    cases s <;> simp only [dyadicPair, hp, ite_true, hz, he, Nat.pow_zero,
      Nat.pow_succ, signedMantissa, Bool.false_eq_true, ite_false,
      Int.natCast_mul, Int.natCast_one, Int.one_mul,
      Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  · by_cases hp : k + 1 ≥ 0
    · have he : k = -1 := by omega
      subst k
      cases s <;> simp [dyadicPair, signedMantissa, Int.mul_comm, Int.neg_mul]
    · have hz : k.toNat = 0 := by omega
      have he : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      cases s <;> simp only [dyadicPair, hp, ite_false, hz, he, Nat.pow_zero,
        Nat.pow_succ, signedMantissa, Bool.false_eq_true, ite_true,
        Int.natCast_mul, Int.natCast_one, Int.one_mul,
        Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private theorem zero_numerator {f : Fmt} (s : Bool) : (Fl.zero s : Fl f).toRat.1 = 0 := by
  have fields := encoding_fields (f := f) s 0 0
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have he : (Fl.zero s : Fl f).expField = 0 := by
    simpa only [Fl.zero, Nat.zero_mul, Nat.add_zero] using fields.1
  have hr : (Fl.zero s : Fl f).frac = 0 := by
    simpa only [Fl.zero, Nat.zero_mul, Nat.add_zero] using fields.2.1
  simp only [Fl.toRat]
  split
  · rfl
  · simp only [he, hr, beq_self_eq_true, ite_true, Nat.add_zero, Int.natCast_zero,
      Int.neg_zero, ite_self]
    split <;> simp

private theorem inf_nonfinite {f : Fmt} (s : Bool) : (Fl.inf s : Fl f).isfinite = false := by
  have hraw : f.emax < 2 ^ f.eb := by
    have hp : 0 < 2 ^ f.eb := Nat.pow_pos (by decide)
    unfold Fmt.emax
    omega
  have fields := encoding_fields (f := f) s f.emax 0 hraw (Nat.pow_pos (by decide))
  have he : (Fl.inf s : Fl f).expField = f.emax := by
    simpa only [Fl.inf, Nat.add_zero] using fields.1
  simp only [Fl.isfinite, he, bne_self_eq_false]

private theorem packRounded_value {f : Fmt} (s : Bool) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ (f.sb + 1))
    (hk : 1 - (f.bias : Int) - f.sb ≤ k)
    (hi : k + 1 + f.bias + f.sb < f.emax)
    (hn : 2 ^ f.sb ≤ q ∨ k = 1 - (f.bias : Int) - f.sb) :
    let r : Fl f := Fl.packRounded s q k
    r.toRat.1 * (2 ^ (-k).toNat : Nat) =
      signedMantissa s q * (2 ^ k.toNat : Nat) * r.toRat.2 := by
  dsimp only
  have hb : 0 < 2 ^ f.sb := Nat.pow_pos (by decide)
  have hemax : 0 < f.emax := by omega
  by_cases hz : q = 0
  · subst q
    change (Fl.zero s : Fl f).toRat.1 * (2 ^ (-k).toNat : Nat) = _
    rw [zero_numerator]
    simp [signedMantissa]
  · by_cases hc : q ≥ 2 ^ (f.sb + 1)
    · have hqeq : q = 2 ^ (f.sb + 1) := by omega
      have hm : 2 ^ f.sb < 2 ^ (f.sb + 1) := by rw [Nat.pow_succ]; omega
      have hmzero : 2 ^ f.sb ≠ 0 := by omega
      have hmcarry : ¬2 ^ f.sb ≥ 2 ^ (f.sb + 1) := by omega
      have hdiv : q / 2 = 2 ^ f.sb := by
        rw [hqeq, Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hpack : (Fl.packRounded s q k : Fl f) =
          Fl.packRounded s (2 ^ f.sb) (k + 1) := by
        simp only [Fl.packRounded, beq_iff_eq, hz, hmzero, ite_false,
          hc, ite_true, hmcarry, hdiv]
      have hd := packRounded_toRat_no_carry (f := f) s (2 ^ f.sb) (k + 1)
        hmzero hm (by omega) hi (Or.inl (Nat.le_refl _))
      rw [hpack, hd]
      have hqmul : q = 2 * 2 ^ f.sb := by rw [hqeq, Nat.pow_succ, Nat.mul_comm]
      rw [hqmul]
      exact dyadicPair_carry_value s (2 ^ f.sb) k
    · have hd := packRounded_toRat_no_carry (f := f) s q k hz (by omega) hk
        (by omega) hn
      rw [hd]
      exact dyadicPair_value s q k

private theorem packRounded_value_of_finite {f : Fmt} (s : Bool) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ (f.sb + 1))
    (hk : 1 - (f.bias : Int) - f.sb ≤ k)
    (hn : 2 ^ f.sb ≤ q ∨ k = 1 - (f.bias : Int) - f.sb)
    (hf : (Fl.packRounded s q k : Fl f).isfinite = true) :
    let r : Fl f := Fl.packRounded s q k
    r.toRat.1 * (2 ^ (-k).toNat : Nat) =
      signedMantissa s q * (2 ^ k.toNat : Nat) * r.toRat.2 := by
  dsimp only
  by_cases hz : q = 0
  · subst q
    change (Fl.zero s : Fl f).toRat.1 * (2 ^ (-k).toNat : Nat) = _
    rw [zero_numerator]
    simp [signedMantissa]
  · by_cases hc : q ≥ 2 ^ (f.sb + 1)
    · have hi : k + 1 + f.bias + f.sb < f.emax := by
        by_cases hh : k + 1 + f.bias + f.sb < f.emax
        · exact hh
        · have hie : k + 1 + f.bias + f.sb ≥ f.emax := by omega
          simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, hie,
            inf_nonfinite, Bool.false_eq_true] at hf
      exact packRounded_value s q k hq hk hi hn
    · have hi : k + f.bias + f.sb < f.emax := by
        by_cases hh : k + f.bias + f.sb < f.emax
        · exact hh
        · have hie : k + f.bias + f.sb ≥ f.emax := by omega
          simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, hie,
            inf_nonfinite, Bool.false_eq_true] at hf
      rw [packRounded_toRat_no_carry s q k hz (by omega) hk hi hn]
      exact dyadicPair_value s q k

private def roundingScale (f : Fmt) (n : Int) (d : Nat) : Int :=
  max (Fl.floorLog2Rat n.natAbs d - f.sb) (1 - (f.bias : Int) - f.sb)

private def roundedPayload (a d : Nat) (k : Int) : Nat :=
  let scaled := if k ≥ 0 then (a, d * 2 ^ k.toNat) else (a * 2 ^ (-k).toNat, d)
  Fl.roundQuotient scaled.1 scaled.2

private theorem signedMantissa_natAbs (n : Int) :
    signedMantissa (decide (n < 0)) n.natAbs = n := by
  by_cases hn : n < 0
  · simp only [signedMantissa, hn, decide_true, ite_true]
    rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_neg]
  · simp only [signedMantissa, hn, decide_false, Bool.false_eq_true, ite_false]
    exact Int.ofNat_natAbs_of_nonneg (by omega)

private theorem signedMantissa_mul (s : Bool) (a b : Nat) :
    signedMantissa s (a * b) = signedMantissa s a * (b : Int) := by
  cases s <;> simp [signedMantissa, Int.neg_mul]

private theorem roundedPayload_normalized (a d sb : Nat) (minscale : Int)
    (ha : 0 < a) (hd : 0 < d) :
    let k := max (Fl.floorLog2Rat a d - sb) minscale
    2 ^ sb ≤ roundedPayload a d k ∨ k = minscale := by
  dsimp only
  by_cases hk : max (Fl.floorLog2Rat a d - sb) minscale = minscale
  · exact Or.inr hk
  · exact Or.inl (scaled_roundQuotient_lower_bound a d sb _ ha hd (by omega))

private def decodedSignificand {f : Fmt} (x : Fl f) : Nat :=
  x.frac + if x.expField = 0 then 0 else 2 ^ f.sb

private def decodedScale {f : Fmt} (x : Fl f) : Int :=
  (if x.expField = 0 then 1 else (x.expField : Int)) - f.bias - f.sb

private theorem toRat_dyadic {f : Fmt} (x : Fl f) (hf : x.isfinite = true) :
    x.toRat = dyadicPair x.signbit (decodedSignificand x) (decodedScale x) := by
  by_cases he : x.expField = 0
  all_goals simp only [Fl.toRat, hf, Bool.not_true, Bool.false_eq_true, ite_false,
    dyadicPair, signedMantissa, decodedSignificand, decodedScale, beq_iff_eq, he, ite_true]

private theorem roundedPayload_exact (a d q : Nat) (k : Int) (hd : 0 < d)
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

private theorem roundedPayload_dyadic (m : Nat) (sourceScale targetScale : Int)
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

private theorem dyadicPair_parts (s : Bool) (m : Nat) (k : Int) :
    (dyadicPair s m k).1.natAbs = m * 2 ^ k.toNat ∧
      (dyadicPair s m k).2 = 2 ^ (-k).toNat := by
  by_cases hk : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    cases s <;> simp [dyadicPair, hk, signedMantissa, hz, Int.natAbs_mul]
  · have hz : k.toNat = 0 := by omega
    cases s <;> simp [dyadicPair, hk, signedMantissa, hz]

private theorem exponent_ge_of_scaled (a d p : Nat) (k : Int) (hd : 0 < d)
    (hb : (d * 2 ^ k.toNat) * 2 ^ p ≤ a * 2 ^ (-k).toNat) :
    k + p ≤ Fl.floorLog2Rat a d := by
  obtain ⟨he0, hu⟩ := floorLog2Rat_shifted_upper a d hd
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

private theorem dyadic_exponent_ge (m p : Nat) (k : Int) (hm : 2 ^ p ≤ m) :
    k + p ≤ Fl.floorLog2Rat (m * 2 ^ k.toNat) (2 ^ (-k).toNat) := by
  apply exponent_ge_of_scaled _ _ p k (Nat.pow_pos (by decide))
  have h := Nat.mul_le_mul_left (2 ^ (-k).toNat * 2 ^ k.toNat) hm
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

private theorem dyadic_exponent_lt (m p : Nat) (k : Int) (hm0 : 0 < m) (hm : m < 2 ^ p) :
    Fl.floorLog2Rat (m * 2 ^ k.toNat) (2 ^ (-k).toNat) < k + p := by
  by_cases he : Fl.floorLog2Rat (m * 2 ^ k.toNat) (2 ^ (-k).toNat) < k + p
  · exact he
  · have hb := scaled_numerator_ge (m * 2 ^ k.toNat)
        (2 ^ (-k).toNat) p k (Nat.mul_pos hm0 (Nat.pow_pos (by decide)))
        (Nat.pow_pos (by decide)) (by omega)
    have hc : (2 ^ (-k).toNat * 2 ^ k.toNat) * 2 ^ p ≤
        (2 ^ (-k).toNat * 2 ^ k.toNat) * m := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hb
    have hle := Nat.le_of_mul_le_mul_left hc
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    omega

private theorem selectedScale_dyadic (f : Fmt) (m : Nat) (k : Int) (hm0 : 0 < m)
    (hm : m < 2 ^ (f.sb + 1)) (hk : 1 - (f.bias : Int) - f.sb ≤ k)
    (hn : 2 ^ f.sb ≤ m ∨ k = 1 - (f.bias : Int) - f.sb) :
    max (Fl.floorLog2Rat (m * 2 ^ k.toNat) (2 ^ (-k).toNat) - f.sb)
      (1 - (f.bias : Int) - f.sb) = k := by
  have hhi := dyadic_exponent_lt m (f.sb + 1) k hm0 hm
  rcases hn with hn | hn
  · have hlo := dyadic_exponent_ge m f.sb k hn
    omega
  · omega

private theorem bits_from_fields (T : FTy) (x : FV T) :
    x.toBits = (if x.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) +
      x.expField * 2 ^ T.fmt.sb + x.frac := by
  have hb : x.toBits < 2 ^ T.fmt.width := x.bits.isLt
  cases T <;> cases hs : x.signbit <;>
    simp [FTy.fmt, half, single, double, Fmt.width, Fl.signbit, Fl.expField, Fl.frac] at * <;>
    omega

private theorem fields_reconstruct (T : FTy) (x : FV T) :
    (Fl.ofBits ((if x.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) +
      x.expField * 2 ^ T.fmt.sb + x.frac) : FV T) = x := by
  rw [← bits_from_fields T x]
  exact ofBits_toBits x

private theorem pack_decoded (T : FTy) (x : FV T) (hf : x.isfinite = true) :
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

private theorem decodedSignificand_bounds {f : Fmt} (x : Fl f) :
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

private theorem decodedScale_bounds (T : FTy) (x : FV T) (hf : x.isfinite = true) :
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

private theorem roundRat_toRat (T : FTy) (x : FV T) (hf : x.isfinite = true) :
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

private theorem floorLog2Rat_common_factor (a d c : Nat)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) :
    Fl.floorLog2Rat (a * c) (d * c) = Fl.floorLog2Rat a d := by
  let e := Fl.floorLog2Rat a d
  have hlo := scaled_numerator_ge a d 0 e ha hd (by dsimp [e]; omega)
  have hu := scaled_numerator_lt a d 0 e hd (by dsimp [e]; omega)
  have hloC : ((d * c) * 2 ^ e.toNat) * 2 ^ 0 ≤ (a * c) * 2 ^ (-e).toNat := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right c hlo
  have helo : e ≤ Fl.floorLog2Rat (a * c) (d * c) := by
    have h := exponent_ge_of_scaled (a * c) (d * c) 0 e (Nat.mul_pos hd hc) hloC
    simpa only [Int.natCast_zero, Int.add_zero] using h
  have hehi : Fl.floorLog2Rat (a * c) (d * c) ≤ e := by
    by_cases he : Fl.floorLog2Rat (a * c) (d * c) ≤ e
    · exact he
    · have hb := scaled_numerator_ge (a * c) (d * c) 1 e
        (Nat.mul_pos ha hc) (Nat.mul_pos hd hc) (by omega)
      have huC : (a * c) * 2 ^ (-e).toNat < ((d * c) * 2 ^ e.toNat) * 2 ^ 1 := by
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          Nat.mul_lt_mul_of_pos_right hu hc
      exact False.elim (Nat.not_lt_of_ge hb huC)
  omega

private theorem roundQuotient_common_factor (a d c : Nat) (hc : 0 < c) :
    Fl.roundQuotient (a * c) (d * c) = Fl.roundQuotient a d := by
  simp only [Fl.roundQuotient, Nat.mul_div_mul_right _ _ hc,
    Nat.mul_mod_mul_right, ← Nat.mul_assoc, Nat.mul_lt_mul_right hc,
    Bool.beq_eq_decide_eq, Nat.mul_right_cancel_iff hc]

private theorem roundedPayload_common_factor (a d c : Nat) (k : Int) (hc : 0 < c) :
    roundedPayload (a * c) (d * c) k = roundedPayload a d k := by
  by_cases hk : k ≥ 0
  · have he : (d * c) * 2 ^ k.toNat = (d * 2 ^ k.toNat) * c := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    simp only [roundedPayload, hk, ite_true, he, roundQuotient_common_factor a _ c hc]
  · have he : (a * c) * 2 ^ (-k).toNat = (a * 2 ^ (-k).toNat) * c := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    simp only [roundedPayload, hk, ite_false, he, roundQuotient_common_factor _ d c hc]

private theorem roundRat_common_factor {f : Fmt} (n : Int) (d c : Nat) (s : Bool)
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


private theorem finite_nonzero_exponent_lower (T : FTy) (x : FV T)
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

private theorem ofF64_bits (x : Float.F64) : (Fl.ofF64 x).toBits = Float.F64.toBits x := by
  simp [Fl.ofF64, Fl.ofBits, Fl.toBits, Float.F64.toBits,
    double, Fmt.width, Nat.mod_eq_of_lt x.isLt]

private theorem ofF64_ofBits (n : Nat) :
    Fl.ofF64 (Float.F64.ofBits n) = (Fl.ofBits n : FV .f64) := by
  simp [Fl.ofF64, Float.F64.ofBits, Float.F64.toBits, Fl.ofBits,
    FTy.fmt, double, Fmt.width]

private theorem ofF64_isnan (x : Float.F64) :
    (Fl.ofF64 x).isnan = Float.F64.isnan x := by
  simp [Fl.ofF64, Fl.isnan, Fl.expField, Fl.frac, Fl.ofBits, Fl.toBits,
    Float.F64.isnan, Float.F64.exponentField, Float.F64.fraction, Float.F64.toBits,
    double, Fmt.width, Fmt.emax, Nat.mod_eq_of_lt x.isLt]

private theorem ofF64_signbit (x : Float.F64) :
    (Fl.ofF64 x).signbit = Float.F64.signbit x := by
  simp [Fl.ofF64, Fl.signbit, Fl.ofBits, Fl.toBits, Float.F64.signbit,
    Float.F64.toBits, double, Fmt.width, Nat.mod_eq_of_lt x.isLt]

private theorem ofF64_isfinite (x : Float.F64) :
    (Fl.ofF64 x).isfinite = Float.F64.isfinite x := by
  simp [Fl.ofF64, Fl.isfinite, Fl.expField, Fl.ofBits, Fl.toBits,
    Float.F64.isfinite, Float.F64.exponentField, Float.F64.toBits,
    double, Fmt.width, Fmt.emax, Nat.mod_eq_of_lt x.isLt]

private theorem ofF64_expField (x : Float.F64) :
    (Fl.ofF64 x).expField = Float.F64.exponentField x := by
  simp only [Fl.expField, ofF64_bits]
  rfl

private theorem ofF64_frac (x : Float.F64) :
    (Fl.ofF64 x).frac = Float.F64.fraction x := by
  simp only [Fl.frac, ofF64_bits]
  rfl

private theorem ofF64_toRat (x : Float.F64) : (Fl.ofF64 x).toRat = Float.F64.toRat x := by
  simp only [Fl.toRat, ofF64_isfinite, ofF64_expField, ofF64_frac, ofF64_signbit]
  simp [Float.F64.toRat, double, Fmt.bias, Int.sub_sub]

private theorem ofF64_toF64 (x : FV .f64) : Fl.ofF64 (Fl.toF64 x) = x := by
  change Fl.ofF64 (Float.F64.ofBits x.toBits) = x
  exact (ofF64_ofBits x.toBits).trans (ofBits_toBits x)

private theorem toF64_isnan (x : FV .f64) : Float.F64.isnan (Fl.toF64 x) = x.isnan := by
  rw [← ofF64_isnan, ofF64_toF64]
  rfl

private theorem toF64_signbit (x : FV .f64) : Float.F64.signbit (Fl.toF64 x) = x.signbit := by
  rw [← ofF64_signbit, ofF64_toF64]
  rfl

private theorem toF64_isfinite (x : FV .f64) : Float.F64.isfinite (Fl.toF64 x) = x.isfinite := by
  rw [← ofF64_isfinite, ofF64_toF64]
  rfl

private theorem ofF64_zero (s : Bool) :
    Fl.ofF64 (Float.F64.zero s) = (Fl.zero s : FV .f64) := by
  cases s <;> rfl

private theorem ofF64_inf (s : Bool) :
    Fl.ofF64 (Float.F64.inf s) = (Fl.inf s : FV .f64) := by
  cases s <;> rfl

private theorem ofF64_packRounded (s : Bool) (q : Nat) (k : Int) :
    Fl.ofF64 (Float.F64.packRounded s q k) = (Fl.packRounded s q k : FV .f64) := by
  by_cases hz : q = 0
  · simp [Float.F64.packRounded, Fl.packRounded, hz, ofF64_zero]
    rfl
  · by_cases hc : q ≥ 2 ^ 53
    · by_cases he : k + 1076 ≥ 2047
      · simp [Float.F64.packRounded, Fl.packRounded, hz, hc, he, ofF64_inf,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
      · simp [Float.F64.packRounded, Fl.packRounded, hz, hc, he,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
        split <;> exact ofF64_ofBits _
    · by_cases he : k + 1075 ≥ 2047
      · simp [Float.F64.packRounded, Fl.packRounded, hz, hc, he, ofF64_inf,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
      · simp [Float.F64.packRounded, Fl.packRounded, hz, hc, he,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
        split <;> exact ofF64_ofBits _

private theorem ofF64_roundRat_above_underflow (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hn : n ≠ 0)
    (he : -1075 ≤ Float.F64.floorLog2Rat n.natAbs d) :
    Fl.ofF64 (Float.F64.roundRat n d s) = (Fl.roundRat n d s : FV .f64) := by
  have hd0 : d ≠ 0 := by omega
  have hu : ¬ Float.F64.floorLog2Rat n.natAbs d < -1075 := by omega
  have hu' : ¬ Fl.floorLog2Rat n.natAbs d < -1076 := by
    change ¬ Float.F64.floorLog2Rat n.natAbs d < -1076
    omega
  have hlog : Float.F64.floorLog2Rat n.natAbs d = Fl.floorLog2Rat n.natAbs d := rfl
  have huF : ¬ Fl.floorLog2Rat n.natAbs d < -1075 := hu
  by_cases hover : Fl.floorLog2Rat n.natAbs d ≥ 1024
  · simp [Float.F64.roundRat, Fl.roundRat, hlog, hd0, hn, hover,
      FTy.fmt, double, Fmt.emax, Fmt.bias, ofF64_inf]
  · simp [Float.F64.roundRat, Fl.roundRat, hlog, hd0, hn, huF, hu', hover,
      FTy.fmt, double, Fmt.emax, Fmt.bias]
    exact ofF64_packRounded _ _ _

private theorem ofF64_injective {x y : F64} (h : Fl.ofF64 x = Fl.ofF64 y) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have hb := congrArg Fl.toBits h
  simpa only [ofF64_bits, F64.toBits] using hb

private theorem finite_not_nan {f : Fmt} (x : Fl f) (h : x.isfinite = true) :
    x.isnan = false := by
  have he : x.expField ≠ f.emax := by simpa [Fl.isfinite] using h
  simp [Fl.isnan, he]

private theorem finite_not_inf {f : Fmt} (x : Fl f) (h : x.isfinite = true) :
    x.isinf = false := by
  have he : x.expField ≠ f.emax := by simpa [Fl.isfinite] using h
  simp [Fl.isinf, he]

private theorem f64_finite_not_nan (x : F64) (h : F64.isfinite x = true) :
    F64.isnan x = false := by
  have he : F64.exponentField x ≠ 2047 := by simpa [F64.isfinite] using h
  simp [F64.isnan, he]

private theorem f64_finite_not_inf (x : F64) (h : F64.isfinite x = true) :
    F64.isinf x = false := by
  have hb := x.isLt
  simp [F64.isfinite, F64.exponentField, F64.isinf, F64.abs, F64.ofBits,
    F64.toBits] at *
  omega


/-- A finite integral encoding is the format's rounded encoding of its exact
integer, with the original sign retained when that integer is zero. -/
private theorem integral_encoding (T : FTy) (x : FV T) (z : Int)
    (hf : x.isfinite = true) (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    (Fl.roundRat z 1 x.signbit : FV T) = x := by
  have hd := finite_denominator_positive x hf
  have hc := roundRat_common_factor (f := T.fmt) z 1 x.toRat.2 x.signbit
    (by decide) hd
  simp only [Nat.one_mul] at hc
  rw [← hv] at hc
  exact hc.symm.trans (roundRat_toRat T x hf)

private theorem roundRat_zeroSign_irrelevant {f : Fmt}
    (n : Int) (d : Nat) (first second : Bool) (hn : n ≠ 0) :
    (Fl.roundRat n d first : Fl f) = Fl.roundRat n d second := by
  simp only [Fl.roundRat, beq_iff_eq, hn, ite_false]

private theorem floorLog2Rat_integer (a : Nat) (ha : 0 < a) :
    Fl.floorLog2Rat a 1 = (a.log2 : Int) := by
  have hl : ¬ a < 2 ^ a.log2 := Nat.not_lt.mpr (Nat.log2_self_le (by omega))
  simp only [Fl.floorLog2Rat, show Nat.log2 1 = 0 from rfl,
    Int.natCast_zero, Int.sub_zero, show (a.log2 : Int) ≥ 0 by omega,
    ite_true, Int.toNat_natCast, Nat.one_mul, hl, ite_false]

private theorem ofF64_ofInt (n : Int) :
    Fl.ofF64 (F64.ofInt n) = (Fl.ofInt n : FV .f64) := by
  by_cases hn : n = 0
  · subst n
    exact ofF64_zero false
  · apply ofF64_roundRat_above_underflow n 1 false (by decide) hn
    change -1075 ≤ Fl.floorLog2Rat n.natAbs 1
    rw [floorLog2Rat_integer n.natAbs (Int.natAbs_pos.mpr hn)]
    omega

private theorem finite_signed_numerator {f : Fmt} (x : Fl f)
    (hf : x.isfinite = true) :
    signedMantissa x.signbit x.toRat.1.natAbs = x.toRat.1 := by
  have hs := finite_numerator_sign x hf
  cases hb : x.signbit with
  | false =>
      simpa only [signedMantissa, hb, Bool.false_eq_true, ite_false] using
        Int.ofNat_natAbs_of_nonneg (hs.1 hb)
  | true =>
      simp only [signedMantissa, hb, ite_true]
      rw [Int.ofNat_natAbs_of_nonpos (hs.2 hb), Int.neg_neg]

/-- Expanded only to expose the private backend body; agreement with the actual
F64.round wrapper is proved by definitional equality below. -/
private def roundFormula (x : F64) (mode : Rounding) : F64 :=
  if F64.isnan x then F64.ofBits (Nat.lor (F64.toBits x) 0x0008000000000000)
  else if F64.isinf x then x
  else
    let (num, den) := F64.toRat x
    let q := num.natAbs / den
    let r := num.natAbs % den
    let increment := match mode with
      | .RoundToZero => false
      | .RoundDown => F64.signbit x && r != 0
      | .RoundUp => !F64.signbit x && r != 0
      | .RoundNearest => 2*r > den || (2*r == den && q % 2 == 1)
      | .RoundNearestTiesAway => decide (2*r ≥ den)
    let magnitude := q + if increment then 1 else 0
    if magnitude == 0 then F64.zero (F64.signbit x)
    else F64.ofInt (if F64.signbit x then -Int.ofNat magnitude else Int.ofNat magnitude)

private theorem round_formula (x : F64) (mode : Rounding)
    (hm : mode ≠ .RoundNearestTiesAway) :
    F64.round x mode = roundFormula x mode := by
  cases mode <;> first | rfl | exact False.elim (hm rfl)

private def integerImage (negative : Bool) (magnitude : Nat) : F64 :=
  if magnitude == 0 then F64.zero negative
  else F64.ofInt (signedMantissa negative magnitude)

private theorem roundFormula_integral_selection (x : F64) (mode : Rounding)
    (hf : F64.isfinite x = true)
    (hr : (F64.toRat x).1.natAbs % (F64.toRat x).2 = 0) :
    roundFormula x mode =
      integerImage (F64.signbit x) ((F64.toRat x).1.natAbs / (F64.toRat x).2) := by
  have hfl : (Fl.ofF64 x).isfinite = true := (ofF64_isfinite x).trans hf
  have hd : 0 < (F64.toRat x).2 := by
    simpa only [ofF64_toRat] using finite_denominator_positive (Fl.ofF64 x) hfl
  have hd0 : (F64.toRat x).2 ≠ 0 := by omega
  have hdn : ¬ 0 ≥ (F64.toRat x).2 := by omega
  cases mode <;>
    simp [roundFormula, integerImage, signedMantissa,
      f64_finite_not_nan x hf, f64_finite_not_inf x hf, hr, hd0, Ne.symm hd0, hdn]

/-- Actual backend integer rounding fixes any finite exactly integral binary64
encoding. No bound on its magnitude, exponent or denominator is required. -/
private theorem roundFormula_fixed_integral (x : F64) (z : Int) (mode : Rounding)
    (hf : F64.isfinite x = true)
    (hv : (F64.toRat x).1 = z * ((F64.toRat x).2 : Int)) :
    roundFormula x mode = x := by
  have hfl : (Fl.ofF64 x).isfinite = true := (ofF64_isfinite x).trans hf
  have hd : 0 < (F64.toRat x).2 := by
    simpa only [ofF64_toRat] using finite_denominator_positive (Fl.ofF64 x) hfl
  have hr : (F64.toRat x).1.natAbs % (F64.toRat x).2 = 0 := by
    rw [hv, Int.natAbs_mul, Int.natAbs_natCast]
    simp
  have hq : (F64.toRat x).1.natAbs / (F64.toRat x).2 = z.natAbs := by
    rw [hv, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel _ hd]
  have hs := finite_signed_numerator (Fl.ofF64 x) hfl
  rw [ofF64_signbit, ofF64_toRat, hv, Int.natAbs_mul,
    Int.natAbs_natCast, signedMantissa_mul] at hs
  have hsign : signedMantissa (F64.signbit x) z.natAbs = z :=
    Int.eq_of_mul_eq_mul_right (by omega : ((F64.toRat x).2 : Int) ≠ 0) hs
  have hvfl : (Fl.ofF64 x).toRat.1 = z * ((Fl.ofF64 x).toRat.2 : Int) := by
    simpa only [ofF64_toRat] using hv
  have hencoded := integral_encoding .f64 (Fl.ofF64 x) z hfl hvfl
  have hsignbit := ofF64_signbit x
  change Fl.signbit (f := FTy.f64.fmt) (Fl.ofF64 x) = F64.signbit x at hsignbit
  rw [hsignbit] at hencoded
  rw [roundFormula_integral_selection x mode hf hr, hq]
  by_cases hz : z = 0
  · subst z
    change F64.zero (F64.signbit x) = x
    apply ofF64_injective
    rw [ofF64_zero]
    exact hencoded
  · have hza : z.natAbs ≠ 0 := by omega
    simp only [integerImage, beq_iff_eq, hza, ite_false, hsign]
    apply ofF64_injective
    rw [ofF64_ofInt]
    exact (roundRat_zeroSign_irrelevant z 1 false (F64.signbit x) hz).trans hencoded

private theorem f64_round_fixed_integral (x : F64) (z : Int) (mode : Rounding)
    (hf : F64.isfinite x = true)
    (hv : (F64.toRat x).1 = z * ((F64.toRat x).2 : Int)) :
    F64.round x mode = x := by
  by_cases hm : mode = .RoundNearestTiesAway
  · subst mode
    change (if F64.eq x (roundFormula x .RoundToZero) then
      roundFormula x .RoundToZero else
      roundFormula (F64.sub (F64.mul (F64.ofInt 2) x)
        (roundFormula x .RoundToZero)) .RoundToZero) = x
    rw [roundFormula_fixed_integral x z .RoundToZero hf hv]
    simp [F64.eq, f64_finite_not_nan x hf]
  · rw [round_formula x mode hm]
    exact roundFormula_fixed_integral x z mode hf hv


private theorem payload_integer_nonpositive (a d : Nat) (k : Int)
    (hd : 0 < d) (hk : k ≤ 0) :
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

/-- Converting any mathematical integer to a supported floating format cannot
introduce a fractional finite result. This includes integers beyond the range
of consecutive exactly representable integers. -/
private theorem roundRat_integer_output (T : FTy) (n : Int) (s : Bool)
    (hf : (Fl.roundRat n 1 s : FV T).isfinite = true) :
    ∃ z : Int, (Fl.roundRat n 1 s : FV T).toRat.1 =
      z * ((Fl.roundRat n 1 s : FV T).toRat.2 : Int) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨0, ?_⟩
    change (Fl.zero s : FV T).toRat.1 = 0 * ((Fl.zero s : FV T).toRat.2 : Int)
    rw [zero_numerator, Int.zero_mul]
  · have he : 0 ≤ Fl.floorLog2Rat n.natAbs 1 := by
      rw [floorLog2Rat_integer n.natAbs (Int.natAbs_pos.mpr hn)]
      omega
    have hover : ¬ Fl.floorLog2Rat n.natAbs 1 ≥
        (T.fmt.emax : Int) - T.fmt.bias := by
      intro ho
      have hr : (Fl.roundRat n 1 s : FV T) = Fl.inf (decide (n < 0)) := by
        simp only [Fl.roundRat, beq_iff_eq, show ¬(1 : Nat) = 0 by decide,
          hn, ite_false, ho, ite_true]
      rw [hr, inf_nonfinite] at hf
      cases hf
    have hunder : ¬ Fl.floorLog2Rat n.natAbs 1 <
        -((T.fmt.bias : Int) + T.fmt.sb) - 1 := by omega
    let k := roundingScale T.fmt n 1
    let q := roundedPayload n.natAbs 1 k
    let r : FV T := Fl.packRounded (decide (n < 0)) q k
    have hresult : (Fl.roundRat n 1 s : FV T) = r := by
      simp only [Fl.roundRat, beq_iff_eq, show ¬(1 : Nat) = 0 by decide,
        hn, ite_false, hover, hunder]
      rfl
    have hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k := by
      dsimp [k, roundingScale]
      omega
    have hq : q ≤ 2 ^ (T.fmt.sb + 1) :=
      scaled_roundQuotient_bound n.natAbs 1 T.fmt.sb k (by decide)
        (by dsimp [k, roundingScale]; omega)
    have hnorm : 2 ^ T.fmt.sb ≤ q ∨
        k = 1 - (T.fmt.bias : Int) - T.fmt.sb :=
      roundedPayload_normalized n.natAbs 1 T.fmt.sb
        (1 - (T.fmt.bias : Int) - T.fmt.sb) (Int.natAbs_pos.mpr hn) (by decide)
    have hfr : r.isfinite = true := by rw [← hresult]; exact hf
    have hv := packRounded_value_of_finite (decide (n < 0)) q k hq hk hnorm hfr
    change r.toRat.1 * (2 ^ (-k).toNat : Nat) =
      signedMantissa (decide (n < 0)) q * (2 ^ k.toNat : Nat) * r.toRat.2 at hv
    rw [hresult]
    by_cases hnonpos : k ≤ 0
    · have hqeq : q = n.natAbs * 2 ^ (-k).toNat := by
        simpa only [Nat.mul_one] using
          payload_integer_nonpositive n.natAbs 1 k (by decide) hnonpos
      have hk0 : k.toNat = 0 := by omega
      rw [hqeq, signedMantissa_mul, signedMantissa_natAbs, hk0,
        Nat.pow_zero, Int.natCast_one, Int.mul_one] at hv
      refine ⟨n, ?_⟩
      apply Int.eq_of_mul_eq_mul_right
        (a := ((2 ^ (-k).toNat : Nat) : Int)) (by
          have hp : 0 < 2 ^ (-k).toNat := Nat.pow_pos (by decide)
          omega)
      simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hv
    · have hk0 : (-k).toNat = 0 := by omega
      rw [hk0, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hv
      exact ⟨signedMantissa (decide (n < 0)) q * (2 ^ k.toNat : Nat), hv⟩

private theorem f64_ofInt_integer_output (n : Int)
    (hf : F64.isfinite (F64.ofInt n) = true) :
    ∃ z : Int, (F64.toRat (F64.ofInt n)).1 =
      z * ((F64.toRat (F64.ofInt n)).2 : Int) := by
  have hf' : (Fl.ofInt n : FV .f64).isfinite = true := by
    have h := (ofF64_isfinite (F64.ofInt n)).trans hf
    erw [ofF64_ofInt n] at h
    exact h
  have h := roundRat_integer_output .f64 n false hf'
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  change (Fl.ofInt n : FV .f64).toRat.1 = z * ((Fl.ofInt n : FV .f64).toRat.2 : Int) at hz
  erw [← ofF64_ofInt n, ofF64_toRat] at hz
  exact hz

private theorem magnitude_class (T : FTy) (negative : Bool) (m : Nat)
    (hm : m ≤ T.fmt.emax * 2 ^ T.fmt.sb) :
    (Fl.ofBits ((if negative then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + m) : FV T).isnan = false ∧
      (Fl.ofBits ((if negative then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + m) : FV T).signbit = negative := by
  cases T <;> cases negative <;>
    simp [Fl.isnan, Fl.signbit, Fl.expField, Fl.frac, Fl.ofBits, Fl.toBits,
      FTy.fmt, Fmt.width, Fmt.emax, half, single, double] at * <;> omega

private theorem finite_magnitude_bound (T : FTy) (m : Nat) (e : Int)
    (hm : m < 2 ^ (T.fmt.sb + 1)) (he0 : 0 ≤ e) (he : e < T.fmt.emax) :
    (if m < 2 ^ T.fmt.sb then m
      else e.toNat * 2 ^ T.fmt.sb + (m - 2 ^ T.fmt.sb)) ≤ T.fmt.emax * 2 ^ T.fmt.sb := by
  by_cases hs : m < 2 ^ T.fmt.sb
  · rw [ite_eq_left hs]
    cases T <;> simp_all [FTy.fmt, Fmt.emax, half, single, double] <;> omega
  · rw [ite_eq_right hs]
    cases T <;> simp_all [FTy.fmt, Fmt.emax, half, single, double] <;> omega

private theorem zero_class (T : FTy) (s : Bool) :
    (Fl.zero s : FV T).isnan = false ∧ (Fl.zero s : FV T).signbit = s := by
  exact magnitude_class T s 0 (Nat.zero_le _)

private theorem inf_class (T : FTy) (s : Bool) :
    (Fl.inf s : FV T).isnan = false ∧ (Fl.inf s : FV T).signbit = s := by
  exact magnitude_class T s _ (Nat.le_refl _)

private theorem packRounded_class (T : FTy) (negative : Bool) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ (T.fmt.sb + 1))
    (hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k) :
    (Fl.packRounded negative q k : FV T).isnan = false ∧
      (Fl.packRounded negative q k : FV T).signbit = negative := by
  by_cases hz : q = 0
  · subst q
    exact zero_class T negative
  · by_cases hc : q ≥ 2 ^ (T.fmt.sb + 1)
    · have hqeq : q = 2 ^ (T.fmt.sb + 1) := by omega
      have hm : q / 2 < 2 ^ (T.fmt.sb + 1) := by
        cases T <;> simp [FTy.fmt, half, single, double] at * <;> omega
      by_cases he : k + 1 + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax
      · simpa only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, he]
          using inf_class T negative
      · simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, he]
        exact magnitude_class T negative _
          (finite_magnitude_bound T (q / 2) (k + 1 + T.fmt.bias + T.fmt.sb) hm (by omega) (by omega))
    · have hm : q < 2 ^ (T.fmt.sb + 1) := by omega
      by_cases he : k + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax
      · simpa only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, he, ite_true]
          using inf_class T negative
      · simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, he]
        exact magnitude_class T negative _
          (finite_magnitude_bound T q (k + T.fmt.bias + T.fmt.sb) hm (by omega) (by omega))

private theorem roundRat_class (T : FTy) (n : Int) (d : Nat) (zeroSign : Bool)
    (hd : 0 < d) :
    (Fl.roundRat n d zeroSign : FV T).isnan = false ∧
      (Fl.roundRat n d zeroSign : FV T).signbit =
        (if n = 0 then zeroSign else decide (n < 0)) := by
  have hd0 : d ≠ 0 := by omega
  simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false]
  by_cases hn : n = 0
  · subst n
    exact zero_class T zeroSign
  · simp only [hn, ite_false]
    split
    · exact inf_class T _
    · split
      · exact zero_class T _
      · apply packRounded_class
        · apply scaled_roundQuotient_bound
          · exact hd
          · have hk := Int.le_max_left (Fl.floorLog2Rat n.natAbs d - T.fmt.sb)
              (1 - (T.fmt.bias : Int) - T.fmt.sb)
            omega
        · exact Int.le_max_right _ _

private theorem f64_ofInt_not_nan (n : Int) : F64.isnan (F64.ofInt n) = false := by
  rw [← ofF64_isnan, ofF64_ofInt]
  exact (roundRat_class .f64 n 1 false (by decide)).1

private theorem f64_nonfinite_not_nan_inf (x : F64)
    (hf : F64.isfinite x = false) (hn : F64.isnan x = false) :
    F64.isinf x = true := by
  have hb := x.isLt
  simp [F64.isfinite, F64.isnan, F64.exponentField, F64.fraction,
    F64.isinf, F64.abs, F64.ofBits, F64.toBits] at *
  omega

private theorem roundFormula_inf (x : F64) (mode : Rounding)
    (hn : F64.isnan x = false) (hi : F64.isinf x = true) :
    roundFormula x mode = x := by
  simp only [roundFormula, hn, hi, Bool.false_eq_true, ite_false, ite_true]

private theorem f64_round_inf (x : F64) (mode : Rounding)
    (hn : F64.isnan x = false) (hi : F64.isinf x = true) :
    F64.round x mode = x := by
  by_cases hm : mode = .RoundNearestTiesAway
  · subst mode
    change (if F64.eq x (roundFormula x .RoundToZero) then
      roundFormula x .RoundToZero else
      roundFormula (F64.sub (F64.mul (F64.ofInt 2) x)
        (roundFormula x .RoundToZero)) .RoundToZero) = x
    rw [roundFormula_inf x .RoundToZero hn hi]
    simp [F64.eq, hn]
  · rw [round_formula x mode hm]
    exact roundFormula_inf x mode hn hi

private theorem f64_zero_numerator (s : Bool) : (F64.toRat (F64.zero s)).1 = 0 := by
  rw [← ofF64_toRat, ofF64_zero]
  exact zero_numerator s

private theorem f64_zero_fixed (s : Bool) (mode : Rounding) :
    F64.round (F64.zero s) mode = F64.zero s := by
  apply f64_round_fixed_integral (F64.zero s) 0 mode
  · cases s <;> rfl
  · rw [f64_zero_numerator, Int.zero_mul]

private theorem roundFormula_integer_image (x : F64) (mode : Rounding)
    (hf : F64.isfinite x = true) :
    ∃ magnitude, roundFormula x mode = integerImage (F64.signbit x) magnitude := by
  simp only [roundFormula, f64_finite_not_nan x hf, f64_finite_not_inf x hf,
    Bool.false_eq_true, ite_false]
  exact ⟨_, rfl⟩

/-- The actual four LLVM-mode backend results are stable under every backend
integer rounding mode, including both signed zeros and potential infinity. -/
private theorem dyadicPair_numerator (s : Bool) (m : Nat) (k : Int) :
    (dyadicPair s m k).1 = signedMantissa s m * (2 ^ k.toNat : Nat) := by
  by_cases hk : k ≥ 0
  · simp only [dyadicPair, hk, ite_true]
  · have hk0 : k.toNat = 0 := by omega
    simp only [dyadicPair, hk, ite_false, hk0, Nat.pow_zero,
      Int.natCast_one, Int.mul_one]

private theorem dyadicPair_denominator (s : Bool) (m : Nat) (k : Int) :
    (dyadicPair s m k).2 = 2 ^ (-k).toNat := (dyadicPair_parts s m k).2

/-- Appending low zero bits to a significand changes no rational value. -/
private theorem dyadicPair_shift_cross (s : Bool) (m shift : Nat) (k : Int) :
    (dyadicPair s (m * 2 ^ shift) (k - shift)).1 * (dyadicPair s m k).2 =
      (dyadicPair s m k).1 * (dyadicPair s (m * 2 ^ shift) (k - shift)).2 := by
  have hk := Int.toNat_sub_toNat_neg k
  have ht := Int.toNat_sub_toNat_neg (k - shift)
  have he : shift + (k - shift).toNat + (-k).toNat =
      k.toNat + (-(k - shift)).toNat := by omega
  simp only [dyadicPair_numerator, dyadicPair_denominator, signedMantissa_mul]
  calc
    _ = signedMantissa s m *
        ((2 ^ (shift + (k - shift).toNat + (-k).toNat) : Nat) : Int) := by
      simp only [Nat.pow_add, Int.natCast_mul, Int.mul_assoc]
    _ = signedMantissa s m *
        ((2 ^ (k.toNat + (-(k - shift)).toNat) : Nat) : Int) := by rw [he]
    _ = _ := by simp only [Nat.pow_add, Int.natCast_mul, Int.mul_assoc]

private theorem roundRat_same_value {f : Fmt} (n₁ n₂ : Int) (d₁ d₂ : Nat) (s : Bool)
    (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hcross : n₁ * (d₂ : Int) = n₂ * (d₁ : Int)) :
    (Fl.roundRat n₁ d₁ s : Fl f) = Fl.roundRat n₂ d₂ s := by
  have first := roundRat_common_factor (f := f) n₁ d₁ d₂ s h₁ h₂
  have second := roundRat_common_factor (f := f) n₂ d₂ d₁ s h₂ h₁
  rw [hcross, Nat.mul_comm d₁ d₂] at first
  exact first.symm.trans second

private theorem roundRat_dyadic_shift {f : Fmt} (s : Bool) (m shift : Nat) (k : Int) :
    (Fl.roundRat (dyadicPair s (m * 2 ^ shift) (k - shift)).1
      (dyadicPair s (m * 2 ^ shift) (k - shift)).2 s : Fl f) =
      Fl.roundRat (dyadicPair s m k).1 (dyadicPair s m k).2 s := by
  apply roundRat_same_value
  · rw [dyadicPair_denominator]
    exact Nat.pow_pos (by decide)
  · rw [dyadicPair_denominator]
    exact Nat.pow_pos (by decide)
  · exact dyadicPair_shift_cross s m shift k

private theorem normal_pack_properties (T : FTy) (s : Bool) (m : Nat) (k : Int)
    (hmlo : 2 ^ T.fmt.sb ≤ m) (hmhi : m < 2 ^ (T.fmt.sb + 1))
    (hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k)
    (hi : k + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    (Fl.packRounded s m k : FV T).isfinite = true ∧
    (Fl.packRounded s m k : FV T).signbit = s ∧
    (Fl.packRounded s m k : FV T).toRat = dyadicPair s m k := by
  have hm0 : m ≠ 0 := by
    have hp : 0 < 2 ^ T.fmt.sb := Nat.pow_pos (by decide)
    omega
  have hc : ¬m ≥ 2 ^ (T.fmt.sb + 1) := by omega
  have he : ¬k + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax := by omega
  have hs : ¬m < 2 ^ T.fmt.sb := by omega
  have hp : 0 < (k + T.fmt.bias + T.fmt.sb).toNat := by omega
  have he' : (k + T.fmt.bias + T.fmt.sb).toNat < T.fmt.emax := by omega
  have hk' : (((k + T.fmt.bias + T.fmt.sb).toNat : Nat) : Int) -
      T.fmt.bias - T.fmt.sb = k := by omega
  have h := normal_bits_decode (f := T.fmt) s m (k + T.fmt.bias + T.fmt.sb).toNat
    hmlo hmhi hp he'
  simp only [Fl.packRounded, beq_iff_eq, hm0, ite_false, hc, he, hs]
  simpa only [hk', Nat.add_assoc] using h

private theorem roundRat_normal_dyadic (T : FTy) (s : Bool) (m : Nat) (k : Int)
    (hmlo : 2 ^ T.fmt.sb ≤ m) (hmhi : m < 2 ^ (T.fmt.sb + 1))
    (hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k)
    (hi : k + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    (Fl.roundRat (dyadicPair s m k).1 (dyadicPair s m k).2 s : FV T) =
      Fl.packRounded s m k := by
  have hp := normal_pack_properties T s m k hmlo hmhi hk hi
  have hr := roundRat_toRat T (Fl.packRounded s m k) hp.1
  rw [hp.2.1, hp.2.2] at hr
  exact hr

/-- A normal narrow-format encoding widens by appending zero significand bits.
The proof is symbolic in both the original mantissa and exponent. -/
private theorem convert_finite_formula (S T : FTy) (x : FV S)
    (hf : x.isfinite = true) (hfmt : T.fmt ≠ S.fmt) :
    (Fl.convert x : FV T) = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
  simp only [Fl.convert, beq_iff_eq, hfmt, ite_false,
    finite_not_nan x hf, finite_not_inf x hf, Bool.false_eq_true]

private theorem convert_normal_to_double (T : FTy) (x : FV T)
    (hne : T ≠ .f64) (hf : x.isfinite = true) (hnormal : x.expField ≠ 0) :
    (Fl.convert x : FV .f64) =
      Fl.packRounded x.signbit
        (decodedSignificand x * 2 ^ (52 - T.fmt.sb))
        (decodedScale x - (52 - T.fmt.sb : Nat)) := by
  let shift := 52 - T.fmt.sb
  let m := decodedSignificand x
  let k := decodedScale x
  have hsb : T.fmt.sb ≤ 52 := by cases T <;> decide
  have hlo : 2 ^ T.fmt.sb ≤ m := by
    simp only [m, decodedSignificand, hnormal, ite_false]
    exact Nat.le_add_left _ _
  have hhi : m < 2 ^ (T.fmt.sb + 1) := (decodedSignificand_bounds x).1
  have hshift : T.fmt.sb + shift = 52 := by dsimp [shift]; omega
  have hshift' : T.fmt.sb + 1 + shift = 53 := by omega
  have hmlo : 2 ^ 52 ≤ m * 2 ^ shift := by
    have h := Nat.mul_le_mul_right (2 ^ shift) hlo
    simpa only [← Nat.pow_add, hshift] using h
  have hmhi : m * 2 ^ shift < 2 ^ 53 := by
    have h := Nat.mul_lt_mul_of_pos_right hhi
      (Nat.pow_pos (n := shift) (by decide : 0 < (2 : Nat)))
    simpa only [← Nat.pow_add, hshift'] using h
  have hemax : x.expField < T.fmt.emax := by
    have he : x.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have heq : x.expField ≠ T.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hf
    unfold Fmt.emax at *
    omega
  have hk : -1074 ≤ k - shift := by
    dsimp [k, decodedScale, shift]
    rw [if_neg hnormal]
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] at * <;> omega
  have hi : k - shift + 1023 + 52 < 2047 := by
    dsimp [k, decodedScale, shift]
    rw [if_neg hnormal]
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias, Fmt.emax] at * <;> omega
  have hfmt : double ≠ T.fmt := by
    cases T <;> simp_all [FTy.fmt, half, single, double]
  rw [convert_finite_formula T .f64 x hf hfmt, toRat_dyadic x hf]
  exact (roundRat_dyadic_shift (f := double) x.signbit m shift k).symm.trans
    (roundRat_normal_dyadic .f64 x.signbit (m * 2 ^ shift) (k - shift)
      hmlo hmhi hk hi)

private theorem convert_normal_to_double_properties (T : FTy) (x : FV T)
    (hne : T ≠ .f64) (hf : x.isfinite = true) (hnormal : x.expField ≠ 0) :
    (Fl.convert x : FV .f64).isfinite = true ∧
    (Fl.convert x : FV .f64).signbit = x.signbit ∧
    (Fl.convert x : FV .f64).toRat =
      dyadicPair x.signbit (decodedSignificand x * 2 ^ (52 - T.fmt.sb))
        (decodedScale x - (52 - T.fmt.sb : Nat)) := by
  let shift := 52 - T.fmt.sb
  let m := decodedSignificand x
  let k := decodedScale x
  have hsb : T.fmt.sb ≤ 52 := by cases T <;> decide
  have hlo : 2 ^ T.fmt.sb ≤ m := by
    simp only [m, decodedSignificand, hnormal, ite_false]
    exact Nat.le_add_left _ _
  have hhi : m < 2 ^ (T.fmt.sb + 1) := (decodedSignificand_bounds x).1
  have hshift : T.fmt.sb + shift = 52 := by dsimp [shift]; omega
  have hshift' : T.fmt.sb + 1 + shift = 53 := by omega
  have hmlo : 2 ^ 52 ≤ m * 2 ^ shift := by
    have h := Nat.mul_le_mul_right (2 ^ shift) hlo
    simpa only [← Nat.pow_add, hshift] using h
  have hmhi : m * 2 ^ shift < 2 ^ 53 := by
    have h := Nat.mul_lt_mul_of_pos_right hhi
      (Nat.pow_pos (n := shift) (by decide : 0 < (2 : Nat)))
    simpa only [← Nat.pow_add, hshift'] using h
  have hemax : x.expField < T.fmt.emax := by
    have he : x.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have heq : x.expField ≠ T.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hf
    unfold Fmt.emax at *
    omega
  have hk : -1074 ≤ k - shift := by
    dsimp [k, decodedScale, shift]
    rw [if_neg hnormal]
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] at * <;> omega
  have hi : k - shift + 1023 + 52 < 2047 := by
    dsimp [k, decodedScale, shift]
    rw [if_neg hnormal]
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias, Fmt.emax] at * <;> omega
  rw [convert_normal_to_double T x hne hf hnormal]
  exact normal_pack_properties .f64 x.signbit (m * 2 ^ shift) (k - shift)
    hmlo hmhi hk hi

private theorem convert_normal_double_roundtrip (T : FTy) (x : FV T)
    (hne : T ≠ .f64) (hf : x.isfinite = true) (hnormal : x.expField ≠ 0) :
    (Fl.convert (Fl.convert x : FV .f64) : FV T) = x := by
  have hw := convert_normal_to_double_properties T x hne hf hnormal
  have hfmt : T.fmt ≠ double := by
    cases T <;> simp_all [FTy.fmt, half, single, double]
  rw [convert_finite_formula .f64 T (Fl.convert x) hw.1 hfmt,
    hw.2.1, hw.2.2, roundRat_dyadic_shift]
  have h := roundRat_toRat T x hf
  rw [toRat_dyadic x hf] at h
  exact h

private theorem convert_normal_double_integral (T : FTy) (x : FV T) (z : Int)
    (hne : T ≠ .f64) (hf : x.isfinite = true) (hnormal : x.expField ≠ 0)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    (Fl.convert x : FV .f64).toRat.1 =
      z * ((Fl.convert x : FV .f64).toRat.2 : Int) := by
  have hp := convert_normal_to_double_properties T x hne hf hnormal
  have hc := dyadicPair_shift_cross x.signbit (decodedSignificand x)
    (52 - T.fmt.sb) (decodedScale x)
  rw [← hp.2.2, ← toRat_dyadic x hf, hv] at hc
  apply Int.eq_of_mul_eq_mul_right
    (a := (x.toRat.2 : Int)) (by
      have hd := finite_denominator_positive x hf
      omega)
  simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hc


private theorem zero_isfinite (T : FTy) (s : Bool) :
    (Fl.zero s : FV T).isfinite = true := by
  have h := encoding_fields (f := T.fmt) s 0 0
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have he : (Fl.zero s : FV T).expField = 0 := by
    simpa only [Fl.zero, Nat.zero_mul, Nat.add_zero] using h.1
  simp only [Fl.isfinite, he, bne_iff_ne]
  cases T <;> decide

private theorem convert_same {f : Fmt} (x : Fl f) : (Fl.convert x : Fl f) = x := by
  simp only [Fl.convert, BEq.rfl, ite_true, ofBits_toBits]

private theorem convert_zero (S T : FTy) (s : Bool) :
    (Fl.convert (Fl.zero s : FV S) : FV T) = Fl.zero s := by
  by_cases heq : S = T
  · subst T
    exact convert_same _
  · have hfmt : T.fmt ≠ S.fmt := by
      cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
    have hf := zero_isfinite S s
    have hd := finite_denominator_positive (Fl.zero s : FV S) hf
    have hd0 : (Fl.zero s : FV S).toRat.2 ≠ 0 := by omega
    rw [convert_finite_formula S T (Fl.zero s) hf hfmt]
    simp only [zero_numerator, Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true,
      (zero_class S s).2]

private theorem finite_zero_encoding (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hn : x.toRat.1 = 0) : x = Fl.zero x.signbit := by
  have hd := finite_denominator_positive x hf
  have hd0 : x.toRat.2 ≠ 0 := by omega
  have hr := roundRat_toRat T x hf
  simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, ite_true] at hr
  exact hr.symm

private theorem finite_nonzero_integral_normal (T : FTy) (x : FV T) (z : Int)
    (hf : x.isfinite = true) (hz : z ≠ 0)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) : x.expField ≠ 0 := by
  have hd := finite_denominator_positive x hf
  have hn : x.toRat.1 ≠ 0 := by
    rw [hv]
    exact Int.mul_ne_zero hz (by omega)
  have ha := Int.natAbs_pos.mpr hz
  have he : 0 ≤ Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2 := by
    rw [hv, Int.natAbs_mul, Int.natAbs_natCast]
    have hc := floorLog2Rat_common_factor z.natAbs 1 x.toRat.2 ha (by decide) hd
    simp only [Nat.one_mul, floorLog2Rat_integer z.natAbs ha] at hc
    rw [hc]
    omega
  have hparts := dyadicPair_parts x.signbit (decodedSignificand x) (decodedScale x)
  rw [← toRat_dyadic x hf] at hparts
  have hm : 0 < decodedSignificand x := by
    by_cases hz : decodedSignificand x = 0
    · have ha : x.toRat.1.natAbs = 0 := by
        simpa only [hz, Nat.zero_mul] using hparts.1
      omega
    · omega
  intro hzero
  have hmhi : decodedSignificand x < 2 ^ T.fmt.sb := by
    simpa only [decodedSignificand, hzero, ite_true, Nat.add_zero, Fl.frac] using
      Nat.mod_lt x.toBits (Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < (2 : Nat)))
  have hu := dyadic_exponent_lt (decodedSignificand x) T.fmt.sb
    (decodedScale x) hm hmhi
  rw [← hparts.1, ← hparts.2] at hu
  simp only [decodedScale, hzero, ite_true] at hu
  have hb : (1 : Int) < T.fmt.bias := by cases T <;> decide
  omega

private theorem toF64_toRat (x : FV .f64) : F64.toRat (Fl.toF64 x) = x.toRat := by
  rw [← ofF64_toRat, ofF64_toF64] <;> rfl

private theorem toF64_zero (s : Bool) :
    Fl.toF64 (Fl.zero s : FV .f64) = F64.zero s := by
  cases s <;> rfl

private theorem roundI_zero_fixed (T : FTy) (s : Bool) (mode : Rounding) :
    MathCov.FP.roundI (Fl.zero s : FV T) mode = Fl.zero s := by
  unfold MathCov.FP.roundI MathCov.FP.toD MathCov.FP.ofD
  erw [convert_zero T .f64 s, toF64_zero, f64_zero_fixed,
    ofF64_zero, convert_zero .f64 T s]

/-- Exact integral fixed points of the actual widening/backend/narrowing
composition, simultaneously for Float16, Float32 and Float64. -/
private theorem roundI_fixed_integral (T : FTy) (x : FV T) (z : Int) (mode : Rounding)
    (hf : x.isfinite = true) (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FP.roundI x mode = x := by
  by_cases hz : z = 0
  · have hn : x.toRat.1 = 0 := by simpa only [hz, Int.zero_mul] using hv
    have hx := finite_zero_encoding T x hf hn
    calc
      MathCov.FP.roundI x mode = MathCov.FP.roundI (Fl.zero x.signbit) mode :=
        congrArg (fun value : FV T => MathCov.FP.roundI value mode) hx
      _ = Fl.zero x.signbit := roundI_zero_fixed T x.signbit mode
      _ = x := hx.symm
  · have hnormal := finite_nonzero_integral_normal T x z hf hz hv
    by_cases hT : T = .f64
    · subst T
      have hw : F64.isfinite (Fl.toF64 x) = true := (toF64_isfinite x).trans hf
      have hvw : (F64.toRat (Fl.toF64 x)).1 =
          z * ((F64.toRat (Fl.toF64 x)).2 : Int) := by
        simpa only [toF64_toRat] using hv
      unfold MathCov.FP.roundI MathCov.FP.toD MathCov.FP.ofD
      erw [convert_same x, f64_round_fixed_integral _ z mode hw hvw, ofF64_toF64,
        convert_same x]
    · have hp := convert_normal_to_double_properties T x hT hf hnormal
      have hwi := convert_normal_double_integral T x z hT hf hnormal hv
      have hw : F64.isfinite (Fl.toF64 (Fl.convert x : FV .f64)) = true :=
        (toF64_isfinite _).trans hp.1
      have hvw : (F64.toRat (Fl.toF64 (Fl.convert x : FV .f64))).1 =
          z * ((F64.toRat (Fl.toF64 (Fl.convert x : FV .f64))).2 : Int) := by
        simpa only [toF64_toRat] using hwi
      unfold MathCov.FP.roundI MathCov.FP.toD MathCov.FP.ofD
      erw [f64_round_fixed_integral _ z mode hw hvw, ofF64_toF64]
      exact convert_normal_double_roundtrip T x hT hf hnormal

private theorem finite_of_not_nan_not_inf {f : Fmt} (x : Fl f)
    (hn : x.isnan = false) (hi : x.isinf = false) : x.isfinite = true := by
  by_cases he : x.expField = f.emax
  · simp [Fl.isnan, Fl.isinf, he] at hn hi
    exact False.elim (hi hn)
  · simp [Fl.isfinite, he]

private theorem convert_class (S T : FTy) (x : FV S) (h : x.isnan = false) :
    (Fl.convert x : FV T).isnan = false ∧
      (Fl.convert x : FV T).signbit = x.signbit := by
  by_cases heq : T = S
  · subst T
    simpa only [Fl.convert, BEq.rfl, ite_true, ofBits_toBits] using
      (show x.isnan = false ∧ x.signbit = x.signbit from ⟨h, rfl⟩)
  · have hfmt : T.fmt ≠ S.fmt := by
      cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
    simp only [Fl.convert, beq_iff_eq, hfmt, ite_false, h, Bool.false_eq_true]
    cases hi : x.isinf with
    | true =>
      simp only [ite_true]
      exact inf_class T x.signbit
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hf := finite_of_not_nan_not_inf x h hi
      have hc := roundRat_class T x.toRat.1 x.toRat.2 x.signbit
        (finite_denominator_positive x hf)
      have hs : (if x.toRat.1 = 0 then x.signbit else decide (x.toRat.1 < 0)) =
          x.signbit := by
        by_cases hz : x.toRat.1 = 0
        · simp [hz]
        · obtain ⟨hp, hn⟩ := finite_numerator_sign x hf
          cases hsign : x.signbit with
          | false =>
            have hb := hp hsign
            simp [hz, show ¬ x.toRat.1 < 0 by omega]
          | true =>
            have hb := hn hsign
            simp [hz, show x.toRat.1 < 0 by omega]
      exact ⟨hc.1, hc.2.trans hs⟩


private theorem inf_isinf (T : FTy) (s : Bool) : (Fl.inf s : FV T).isinf = true := by
  have hp : 0 < 2 ^ T.fmt.eb := Nat.pow_pos (by decide)
  have he : T.fmt.emax < 2 ^ T.fmt.eb := by unfold Fmt.emax; omega
  have hf := encoding_fields (f := T.fmt) s T.fmt.emax 0 he
    (Nat.pow_pos (by decide))
  have hexp : (Fl.inf s : FV T).expField = T.fmt.emax := by
    simpa only [Fl.inf, Nat.add_zero] using hf.1
  have hfrac : (Fl.inf s : FV T).frac = 0 := by
    simpa only [Fl.inf, Nat.add_zero] using hf.2.1
  simp only [Fl.isinf, hexp, hfrac, beq_self_eq_true, Bool.true_and]

private theorem convert_inf (S T : FTy) (s : Bool) :
    (Fl.convert (Fl.inf s : FV S) : FV T) = Fl.inf s := by
  by_cases heq : S = T
  · subst T
    exact convert_same _
  · have hfmt : T.fmt ≠ S.fmt := by
      cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
    simp only [Fl.convert, beq_iff_eq, hfmt, ite_false, (inf_class S s).1,
      Bool.false_eq_true, inf_isinf, ite_true, (inf_class S s).2]

private theorem nonfinite_not_nan_encoding (T : FTy) (x : FV T)
    (hf : x.isfinite = false) (hn : x.isnan = false) : x = Fl.inf x.signbit := by
  have he : x.expField = T.fmt.emax := by
    by_cases he : x.expField = T.fmt.emax
    · exact he
    · have htrue : x.isfinite = true := by
        simpa only [Fl.isfinite, bne_iff_ne] using he
      rw [htrue] at hf
      cases hf
  have hr : x.frac = 0 := by
    by_cases hr : x.frac = 0
    · exact hr
    · have htrue : x.isnan = true := by
        simpa only [Fl.isnan, he, beq_self_eq_true, Bool.true_and, bne_iff_ne] using hr
      rw [htrue] at hn
      cases hn
  have h := fields_reconstruct T x
  simp only [he, hr, Nat.add_zero] at h
  exact h.symm

private theorem toF64_inf (s : Bool) :
    Fl.toF64 (Fl.inf s : FV .f64) = F64.inf s := by
  cases s <;> rfl

private theorem roundI_inf_fixed (T : FTy) (s : Bool) (mode : Rounding) :
    MathCov.FP.roundI (Fl.inf s : FV T) mode = Fl.inf s := by
  have hn : F64.isnan (F64.inf s) = false := by cases s <;> rfl
  have hi : F64.isinf (F64.inf s) = true := by cases s <;> rfl
  unfold MathCov.FP.roundI MathCov.FP.toD MathCov.FP.ofD
  erw [convert_inf T .f64 s, toF64_inf, f64_round_inf _ mode hn hi,
    ofF64_inf, convert_inf .f64 T s]

/-- A useful output class: every finite member is integral, and no member is
NaN. Infinity is retained because output values are not input-restricted. -/
private def IntegralResult (T : FTy) (x : FV T) : Prop :=
  x.isnan = false ∧
  (x.isfinite = true → ∃ z : Int, x.toRat.1 = z * (x.toRat.2 : Int))

private def IntegralResult64 (x : F64) : Prop :=
  F64.isnan x = false ∧
  (F64.isfinite x = true →
    ∃ z : Int, (F64.toRat x).1 = z * ((F64.toRat x).2 : Int))

private theorem roundRat_integral_result (T : FTy) (n : Int) (s : Bool) :
    IntegralResult T (Fl.roundRat n 1 s) :=
  ⟨(roundRat_class T n 1 s (by decide)).1, roundRat_integer_output T n s⟩

private theorem inf_integral_result (T : FTy) (s : Bool) :
    IntegralResult T (Fl.inf s) := by
  refine ⟨(inf_class T s).1, ?_⟩
  intro hf
  rw [inf_nonfinite] at hf
  cases hf

private theorem convert_integral_result (S T : FTy) (x : FV S)
    (hx : IntegralResult S x) : IntegralResult T (Fl.convert x) := by
  by_cases heq : S = T
  · subst T
    simpa only [convert_same] using hx
  · have hfmt : T.fmt ≠ S.fmt := by
      cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
    cases hi : x.isinf with
    | true =>
        have hconvert : (Fl.convert x : FV T) = Fl.inf x.signbit := by
          simp only [Fl.convert, beq_iff_eq, hfmt, ite_false, hx.1,
            Bool.false_eq_true, hi, ite_true]
        rw [hconvert]
        exact inf_integral_result T x.signbit
    | false =>
        have hf := finite_of_not_nan_not_inf x hx.1 hi
        obtain ⟨z, hv⟩ := hx.2 hf
        have hd := finite_denominator_positive x hf
        rw [convert_finite_formula S T x hf hfmt, hv]
        have hc := roundRat_common_factor (f := T.fmt) z 1 x.toRat.2 x.signbit
          (by decide) hd
        simp only [Nat.one_mul] at hc
        rw [hc]
        exact roundRat_integral_result T z x.signbit

private theorem ofF64_integral_result (x : F64) (hx : IntegralResult64 x) :
    IntegralResult .f64 (Fl.ofF64 x) := by
  refine ⟨(ofF64_isnan x).trans hx.1, ?_⟩
  intro hf
  obtain ⟨z, hz⟩ := hx.2 ((ofF64_isfinite x).symm.trans hf)
  refine ⟨z, ?_⟩
  change (Fl.ofF64 x).toRat.1 = z * ((Fl.ofF64 x).toRat.2 : Int)
  rw [ofF64_toRat]
  exact hz

private theorem ofD_integral_result (T : FTy) (x : F64) (hx : IntegralResult64 x) :
    IntegralResult T (MathCov.FP.ofD x) :=
  convert_integral_result .f64 T (Fl.ofF64 x) (ofF64_integral_result x hx)

private theorem ofInt_integral_result64 (n : Int) : IntegralResult64 (F64.ofInt n) :=
  ⟨f64_ofInt_not_nan n, f64_ofInt_integer_output n⟩

private theorem zero_integral_result64 (s : Bool) : IntegralResult64 (F64.zero s) := by
  refine ⟨?_, ?_⟩
  · cases s <;> rfl
  · intro _
    exact ⟨0, by rw [f64_zero_numerator, Int.zero_mul]⟩

private theorem integerImage_integral_result (s : Bool) (n : Nat) :
    IntegralResult64 (integerImage s n) := by
  unfold integerImage
  split
  · exact zero_integral_result64 s
  · exact ofInt_integral_result64 _

private theorem roundFormula_integral_result (x : F64) (mode : Rounding)
    (hn : F64.isnan x = false) : IntegralResult64 (roundFormula x mode) := by
  cases hf : F64.isfinite x with
  | true =>
      obtain ⟨n, hr⟩ := roundFormula_integer_image x mode hf
      rw [hr]
      exact integerImage_integral_result _ n
  | false =>
      have hi := f64_nonfinite_not_nan_inf x hf hn
      rw [roundFormula_inf x mode hn hi]
      refine ⟨hn, ?_⟩
      intro h
      rw [hf] at h
      cases h

private theorem f64_intrinsic_integral_result (x : F64) (mode : Rounding)
    (hn : F64.isnan x = false) (hm : mode ≠ .RoundNearestTiesAway) :
    IntegralResult64 (F64.round x mode) := by
  rw [round_formula x mode hm]
  exact roundFormula_integral_result x mode hn

private theorem toD_not_nan (T : FTy) (x : FV T) (hn : x.isnan = false) :
    F64.isnan (MathCov.FP.toD x) = false :=
  (toF64_isnan (Fl.convert x)).trans (convert_class T .f64 x hn).1

private theorem roundI_integral_result (T : FTy) (x : FV T) (mode : Rounding)
    (hn : x.isnan = false) (hm : mode ≠ .RoundNearestTiesAway) :
    IntegralResult T (MathCov.FP.roundI x mode) :=
  ofD_integral_result T _
    (f64_intrinsic_integral_result (MathCov.FP.toD x) mode (toD_not_nan T x hn) hm)

private theorem roundI_fixed_integral_result (T : FTy) (x : FV T) (mode : Rounding)
    (hx : IntegralResult T x) : MathCov.FP.roundI x mode = x := by
  cases hf : x.isfinite with
  | true =>
      obtain ⟨z, hv⟩ := hx.2 hf
      exact roundI_fixed_integral T x z mode hf hv
  | false =>
      have he := nonfinite_not_nan_encoding T x hf hx.1
      calc
        MathCov.FP.roundI x mode = MathCov.FP.roundI (Fl.inf x.signbit) mode :=
          congrArg (fun value : FV T => MathCov.FP.roundI value mode) he
        _ = Fl.inf x.signbit := roundI_inf_fixed T x.signbit mode
        _ = x := he.symm

/-- Cross-mode idempotence for the actual four LLVM-mode operators in every
format, without enumerating any significand or exponent. -/
private theorem zero_finite (T : FTy) (s : Bool) : (Fl.zero s : FV T).isfinite = true :=
  zero_isfinite T s

private theorem magnitude_finite (T : FTy) (negative : Bool) (m : Nat)
    (hm : m < T.fmt.emax * 2 ^ T.fmt.sb) :
    (Fl.ofBits ((if negative then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + m) : FV T).isfinite = true := by
  cases T <;> cases negative <;>
    simp [Fl.isfinite, Fl.expField, Fl.ofBits, Fl.toBits,
      FTy.fmt, Fmt.width, Fmt.emax, half, single, double] at * <;> omega

private theorem finite_magnitude_strict (T : FTy) (m : Nat) (e : Int)
    (hm : m < 2 ^ (T.fmt.sb + 1)) (he0 : 0 ≤ e) (he : e < T.fmt.emax) :
    (if m < 2 ^ T.fmt.sb then m
      else e.toNat * 2 ^ T.fmt.sb + (m - 2 ^ T.fmt.sb)) < T.fmt.emax * 2 ^ T.fmt.sb := by
  by_cases hs : m < 2 ^ T.fmt.sb
  · rw [ite_eq_left hs]
    cases T <;> simp_all [FTy.fmt, Fmt.emax, half, single, double] <;> omega
  · rw [ite_eq_right hs]
    cases T <;> simp_all [FTy.fmt, Fmt.emax, half, single, double] <;> omega

private theorem packRounded_finite (T : FTy) (negative : Bool) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ (T.fmt.sb + 1))
    (hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k)
    (hi : k + 1 + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    (Fl.packRounded negative q k : FV T).isfinite = true := by
  by_cases hz : q = 0
  · subst q
    change (Fl.zero negative : FV T).isfinite = true
    exact magnitude_finite T negative 0 (by cases T <;> decide)
  · by_cases hc : q ≥ 2 ^ (T.fmt.sb + 1)
    · have hqeq : q = 2 ^ (T.fmt.sb + 1) := by omega
      have hm : q / 2 < 2 ^ (T.fmt.sb + 1) := by
        cases T <;> simp [FTy.fmt, half, single, double] at * <;> omega
      have he : ¬ k + 1 + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax := by omega
      simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, he]
      exact magnitude_finite T negative _
        (finite_magnitude_strict T (q / 2) (k + 1 + T.fmt.bias + T.fmt.sb) hm (by omega) hi)
    · have hm : q < 2 ^ (T.fmt.sb + 1) := by omega
      have he : ¬ k + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax := by omega
      simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, he]
      exact magnitude_finite T negative _
        (finite_magnitude_strict T q (k + T.fmt.bias + T.fmt.sb) hm (by omega) (by omega))

private theorem log2_monotone (a b : Nat) (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · subst a
    exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

private theorem floorLog2Rat_nonnegative (n d : Nat) (h : d ≤ n) :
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

private theorem signed_integer_ratio (z : Int) (d : Nat) (hd : 0 < d) :
    signedMantissa (decide (z * (d : Int) < 0)) z.natAbs = z := by
  have h := signedMantissa_natAbs (z * (d : Int))
  rw [Int.natAbs_mul, Int.natAbs_natCast, signedMantissa_mul] at h
  exact Int.eq_of_mul_eq_mul_right (by omega : (d : Int) ≠ 0) h

private theorem integer_ratio_exponent_lt (a d p : Nat) (ha : 0 < a) (hd : 0 < d)
    (hb : a < 2 ^ p) : Fl.floorLog2Rat (a * d) d < p := by
  by_cases he : Fl.floorLog2Rat (a * d) d < p
  · exact he
  · have hs := scaled_numerator_ge (a * d) d p 0 (Nat.mul_pos ha hd) hd (by omega)
    simp only [Int.toNat_zero, Int.neg_zero, Nat.pow_zero, Nat.mul_one] at hs
    have hh : 2 ^ p ≤ a := Nat.le_of_mul_le_mul_right
      (by simpa only [Nat.mul_comm] using hs) hd
    omega

private theorem integer_ratio_exponent_le (a d p : Nat) (ha : 0 < a) (hd : 0 < d)
    (hb : a ≤ 2 ^ p) : Fl.floorLog2Rat (a * d) d ≤ p := by
  have hp : 0 < 2 ^ p := Nat.pow_pos (by decide)
  have hs := integer_ratio_exponent_lt a d (p + 1) ha hd (by rw [Nat.pow_succ]; omega)
  omega

private theorem payload_integer_endpoint (p d : Nat) (hd : 0 < d) :
    roundedPayload (2 ^ (p + 1) * d) d 1 = 2 ^ p := by
  change Fl.roundQuotient (2 ^ (p + 1) * d) (d * 2) = 2 ^ p
  have he : 2 ^ (p + 1) * d = 2 ^ p * (d * 2) := by
    simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
  rw [he, roundQuotient_exact _ _ (Nat.mul_pos hd (by decide))]

private theorem roundRat_integer_exact (T : FTy) (z : Int) (d : Nat) (zeroSign : Bool)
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

private theorem roundRat_integer (T : FTy) (z : Int) (zeroSign : Bool)
    (hz : z.natAbs ≤ 2 ^ (T.fmt.sb + 1)) :
    let r : FV T := Fl.roundRat z 1 zeroSign
    r.isfinite = true ∧ r.toRat.1 = z * r.toRat.2 := by
  simpa only [Int.natCast_one, Int.mul_one] using
    roundRat_integer_exact T z 1 zeroSign (by decide) hz


private theorem not_nan_eq_self (T : FTy) (x : FV T) (hn : x.isnan = false) :
    MathCov.FP.eq x x = true := by
  simp [MathCov.FP.eq, Fl.eq, hn]

private theorem roundM_fixed_integral_result_except_tiesUp (T : FTy) (x : FV T)
    (mode : FloatFuncs.Mode) (hx : IntegralResult T x) (hm : mode ≠ .NearestTiesUp) :
    MathCov.FloatFuncs.roundM x mode = x := by
  cases mode with
  | Nearest => exact roundI_fixed_integral_result T x .RoundNearest hx
  | ToZero => exact roundI_fixed_integral_result T x .RoundToZero hx
  | Up => exact roundI_fixed_integral_result T x .RoundUp hx
  | Down => exact roundI_fixed_integral_result T x .RoundDown hx
  | FromZero =>
      simp only [MathCov.FloatFuncs.roundM]
      split
      · exact roundI_fixed_integral_result T x .RoundDown hx
      · exact roundI_fixed_integral_result T x .RoundUp hx
  | NearestTiesAway =>
      have ht : MathCov.FP.trunc x = x := roundI_fixed_integral_result T x .RoundToZero hx
      simp only [MathCov.FloatFuncs.roundM, ht, not_nan_eq_self T x hx.1, ite_true]
  | NearestTiesUp => exact False.elim (hm rfl)

private theorem roundM_five_integral_result (T : FTy) (x : FV T) (mode : FloatFuncs.Mode)
    (hn : x.isnan = false) (ha : mode ≠ .NearestTiesAway) (hu : mode ≠ .NearestTiesUp) :
    IntegralResult T (MathCov.FloatFuncs.roundM x mode) := by
  cases mode with
  | Nearest => exact roundI_integral_result T x .RoundNearest hn (by decide)
  | ToZero => exact roundI_integral_result T x .RoundToZero hn (by decide)
  | Up => exact roundI_integral_result T x .RoundUp hn (by decide)
  | Down => exact roundI_integral_result T x .RoundDown hn (by decide)
  | FromZero =>
      simp only [MathCov.FloatFuncs.roundM]
      split
      · exact roundI_integral_result T x .RoundDown hn (by decide)
      · exact roundI_integral_result T x .RoundUp hn (by decide)
  | NearestTiesAway => exact False.elim (ha rfl)
  | NearestTiesUp => exact False.elim (hu rfl)

private theorem roundM_five_idempotent (T : FTy) (x : FV T) (mode : FloatFuncs.Mode)
    (hn : x.isnan = false) (ha : mode ≠ .NearestTiesAway) (hu : mode ≠ .NearestTiesUp) :
    MathCov.FloatFuncs.roundM (MathCov.FloatFuncs.roundM x mode) mode =
      MathCov.FloatFuncs.roundM x mode :=
  roundM_fixed_integral_result_except_tiesUp T _ mode
    (roundM_five_integral_result T x mode hn ha hu) hu


private theorem convert_normal_double_properties_all (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hnormal : x.expField ≠ 0) :
    (Fl.convert x : FV .f64).isfinite = true ∧
    (Fl.convert x : FV .f64).signbit = x.signbit ∧
    (Fl.convert x : FV .f64).toRat =
      dyadicPair x.signbit (decodedSignificand x * 2 ^ (52 - T.fmt.sb))
        (decodedScale x - (52 - T.fmt.sb : Nat)) := by
  by_cases hT : T = .f64
  · subst T
    erw [convert_same x]
    simp only [FTy.fmt, double, Nat.sub_self, Nat.pow_zero, Nat.mul_one,
      Int.natCast_zero, Int.sub_zero]
    exact ⟨hf, trivial, toRat_dyadic x hf⟩
  · exact convert_normal_to_double_properties T x hT hf hnormal

private theorem toD_normal_properties (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hnormal : x.expField ≠ 0) :
    F64.isfinite (MathCov.FP.toD x) = true ∧
    F64.signbit (MathCov.FP.toD x) = x.signbit ∧
    F64.toRat (MathCov.FP.toD x) =
      dyadicPair x.signbit (decodedSignificand x * 2 ^ (52 - T.fmt.sb))
        (decodedScale x - (52 - T.fmt.sb : Nat)) := by
  have hw := convert_normal_double_properties_all T x hf hnormal
  exact ⟨(toF64_isfinite _).trans hw.1,
    (toF64_signbit _).trans hw.2.1, (toF64_toRat _).trans hw.2.2⟩

private theorem ofD_ofInt_finite_small (T : FTy) (n : Int)
    (hn : n.natAbs ≤ 2 ^ (T.fmt.sb + 1)) :
    (MathCov.FP.ofD (F64.ofInt n) : FV T).isfinite = true := by
  have hp : T.fmt.sb + 1 ≤ 53 := by cases T <;> decide
  have hbound : n.natAbs ≤ 2 ^ 53 :=
    Nat.le_trans hn (Nat.pow_le_pow_right (by decide) hp)
  have hw := roundRat_integer .f64 n false hbound
  unfold MathCov.FP.ofD
  rw [ofF64_ofInt]
  by_cases hT : T = .f64
  · subst T
    erw [convert_same (Fl.ofInt n : FV .f64)]
    exact hw.1
  · have hfmt : T.fmt ≠ double := by
      cases T <;> simp_all [FTy.fmt, half, single, double]
    erw [convert_finite_formula .f64 T (Fl.ofInt n) hw.1 hfmt, hw.2]
    have hd := finite_denominator_positive (Fl.ofInt n : FV .f64) hw.1
    have hc := roundRat_common_factor (f := T.fmt) n 1 (Fl.ofInt n : FV .f64).toRat.2
      (Fl.ofInt n : FV .f64).signbit (by decide) hd
    simp only [Nat.one_mul] at hc
    change (Fl.roundRat (n * ↑(Fl.ofInt n : FV .f64).toRat.2)
      (Fl.ofInt n : FV .f64).toRat.2 (Fl.ofInt n : FV .f64).signbit : FV T).isfinite = true
    rw [hc]
    exact (roundRat_integer T n (Fl.ofInt n : FV .f64).signbit hn).1

private theorem ofD_zero (T : FTy) (s : Bool) :
    (MathCov.FP.ofD (F64.zero s) : FV T) = Fl.zero s := by
  unfold MathCov.FP.ofD
  erw [ofF64_zero, convert_zero .f64 T s]

private theorem ofD_integerImage_finite_small (T : FTy) (s : Bool) (m : Nat)
    (hm : m ≤ 2 ^ (T.fmt.sb + 1)) :
    (MathCov.FP.ofD (integerImage s m) : FV T).isfinite = true := by
  unfold integerImage
  split
  · rw [ofD_zero]
    exact zero_finite T s
  · apply ofD_ofInt_finite_small
    cases s <;> simpa only [signedMantissa, Bool.false_eq_true, ite_false,
      ite_true, Int.natAbs_neg, Int.natAbs_natCast] using hm

private theorem roundFormula_toZero_image (x : F64) (hf : F64.isfinite x = true) :
    roundFormula x .RoundToZero =
      integerImage (F64.signbit x) ((F64.toRat x).1.natAbs / (F64.toRat x).2) := by
  simp [roundFormula, integerImage, signedMantissa,
    f64_finite_not_nan x hf, f64_finite_not_inf x hf]

private theorem trunc_finite_normal (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hnormal : x.expField ≠ 0) :
    (MathCov.FP.trunc x).isfinite = true := by
  let m := decodedSignificand x
  let k := decodedScale x
  by_cases hk : k ≥ 0
  · have hd : x.toRat.2 = 1 := by
      rw [toRat_dyadic x hf]
      simp only [dyadicPair, show decodedScale x ≥ 0 from hk, ite_true]
    have hv : x.toRat.1 = x.toRat.1 * (x.toRat.2 : Int) := by
      rw [hd, Int.natCast_one, Int.mul_one]
    have hfix : MathCov.FP.trunc x = x :=
      roundI_fixed_integral T x x.toRat.1 .RoundToZero hf hv
    rw [hfix]
    exact hf
  · let shift := 52 - T.fmt.sb
    have hw := toD_normal_properties T x hf hnormal
    have hkn : ¬k - (shift : Int) ≥ 0 := by omega
    have hk0 : (k - (shift : Int)).toNat = 0 := by omega
    have hshift : (-(k - (shift : Int))).toNat = (-k).toNat + shift := by omega
    have hq : (F64.toRat (MathCov.FP.toD x)).1.natAbs /
        (F64.toRat (MathCov.FP.toD x)).2 = m / 2 ^ (-k).toNat := by
      rw [hw.2.2]
      rw [(dyadicPair_parts x.signbit (m * 2 ^ shift) (k - shift)).1,
        dyadicPair_denominator, hk0, Nat.pow_zero, Nat.mul_one, hshift, Nat.pow_add]
      exact Nat.mul_div_mul_right _ _ (Nat.pow_pos (n := shift) (by decide : 0 < (2 : Nat)))
    have hm : m < 2 ^ (T.fmt.sb + 1) := (decodedSignificand_bounds x).1
    have hbound : (F64.toRat (MathCov.FP.toD x)).1.natAbs /
        (F64.toRat (MathCov.FP.toD x)).2 ≤ 2 ^ (T.fmt.sb + 1) := by
      rw [hq]
      exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt hm)
    unfold MathCov.FP.trunc MathCov.FP.roundI
    rw [round_formula _ .RoundToZero (by decide), roundFormula_toZero_image _ hw.1]
    exact ofD_integerImage_finite_small T _ _ hbound

private theorem f64_zero_class (s : Bool) :
    Float.F64.isnan (Float.F64.zero s) = false ∧
      Float.F64.signbit (Float.F64.zero s) = s := by
  rw [← ofF64_isnan, ← ofF64_signbit, ofF64_zero]
  exact zero_class .f64 s

private theorem f64_inf_class (s : Bool) :
    Float.F64.isnan (Float.F64.inf s) = false ∧
      Float.F64.signbit (Float.F64.inf s) = s := by
  rw [← ofF64_isnan, ← ofF64_signbit, ofF64_inf]
  exact inf_class .f64 s

private theorem f64_packRounded_class (s : Bool) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ 53) (hk : -1074 ≤ k) :
    Float.F64.isnan (Float.F64.packRounded s q k) = false ∧
      Float.F64.signbit (Float.F64.packRounded s q k) = s := by
  rw [← ofF64_isnan, ← ofF64_signbit, ofF64_packRounded]
  exact packRounded_class .f64 s q k hq hk

private theorem f64_roundRat_class (n : Int) (d : Nat) (zeroSign : Bool) (hd : 0 < d) :
    Float.F64.isnan (Float.F64.roundRat n d zeroSign) = false ∧
      Float.F64.signbit (Float.F64.roundRat n d zeroSign) =
        (if n = 0 then zeroSign else decide (n < 0)) := by
  have hd0 : d ≠ 0 := by omega
  simp only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false]
  by_cases hn : n = 0
  · subst n
    exact f64_zero_class zeroSign
  · simp only [hn, ite_false]
    split
    · exact f64_inf_class _
    · split
      · exact f64_zero_class _
      · apply f64_packRounded_class
        · apply scaled_roundQuotient_bound
          · exact hd
          · have hk := Int.le_max_left (Float.F64.floorLog2Rat n.natAbs d - 52) (-1074)
            exact by change Float.F64.floorLog2Rat n.natAbs d ≤ _; omega
        · exact Int.le_max_right _ _


private theorem f64_finite_denominator_positive (x : F64)
    (hf : F64.isfinite x = true) : 0 < (F64.toRat x).2 := by
  have h := finite_denominator_positive (Fl.ofF64 x) ((ofF64_isfinite x).trans hf)
  simpa only [ofF64_toRat] using h

private theorem f64_finite_of_not_nan_not_inf (x : F64)
    (hn : F64.isnan x = false) (hi : F64.isinf x = false) : F64.isfinite x = true := by
  cases hf : F64.isfinite x with
  | true => rfl
  | false =>
      have hc := f64_nonfinite_not_nan_inf x hf hn
      rw [hi] at hc
      cases hc

private theorem f64_neg_finite (x : F64) (hf : F64.isfinite x = true) :
    F64.isfinite (F64.neg x) = true := by
  have hb := x.isLt
  unfold F64.neg
  split <;>
    simp [F64.isfinite, F64.exponentField, F64.ofBits, F64.toBits, F64.signbit] at * <;>
    omega

private theorem f64_add_finite_right_not_nan (x y : F64)
    (hx : F64.isnan x = false) (hy : F64.isfinite y = true) :
    F64.isnan (F64.add x y) = false := by
  have hyn := f64_finite_not_nan y hy
  have hyi := f64_finite_not_inf y hy
  unfold F64.add
  simp only [hx, hyn, hyi, Bool.false_eq_true, ite_false, Bool.false_and]
  cases hi : F64.isinf x with
  | true => simpa only [hi, ite_true] using hx
  | false =>
      simp only [hi, Bool.false_eq_true, ite_false]
      have hxf := f64_finite_of_not_nan_not_inf x hx hi
      exact (f64_roundRat_class _ _ _
        (Nat.mul_pos (f64_finite_denominator_positive x hxf)
          (f64_finite_denominator_positive y hy))).1

private theorem f64_sub_finite_right_not_nan (x y : F64)
    (hx : F64.isnan x = false) (hy : F64.isfinite y = true) :
    F64.isnan (F64.sub x y) = false := by
  simp only [F64.sub, hx, f64_finite_not_nan y hy, Bool.false_eq_true, ite_false]
  exact f64_add_finite_right_not_nan x (F64.neg y) hx (f64_neg_finite y hy)

private theorem f64_mul_two_not_nan (x : F64) (hx : F64.isnan x = false) :
    F64.isnan (F64.mul (F64.ofInt 2) x) = false := by
  have hn : F64.isnan (F64.ofInt 2) = false := by rfl
  have hi : F64.isinf (F64.ofInt 2) = false := by rfl
  have hz : F64.iszero (F64.ofInt 2) = false := by rfl
  have hf : F64.isfinite (F64.ofInt 2) = true := by rfl
  unfold F64.mul
  simp only [hn, hi, hz, hx, Bool.false_eq_true, ite_false,
    Bool.false_and, Bool.false_or]
  cases hxi : F64.isinf x with
  | true =>
      simp only [hxi, ite_true]
      exact (f64_inf_class _).1
  | false =>
      simp only [hxi, Bool.false_eq_true, ite_false]
      have hxf := f64_finite_of_not_nan_not_inf x hx hxi
      exact (f64_roundRat_class _ _ _
        (Nat.mul_pos (f64_finite_denominator_positive _ hf)
          (f64_finite_denominator_positive x hxf))).1

private theorem ofD_not_nan (T : FTy) (x : F64) (hn : F64.isnan x = false) :
    (MathCov.FP.ofD x : FV T).isnan = false :=
  (convert_class .f64 T (Fl.ofF64 x) ((ofF64_isnan x).trans hn)).1

private theorem toD_two (T : FTy) :
    MathCov.FP.toD (MathCov.FP.ofInt T 2) = F64.ofInt 2 := by
  cases T <;> rfl

private theorem fp_mul_two_not_nan (T : FTy) (x : FV T) (hn : x.isnan = false) :
    (MathCov.FP.mul (MathCov.FP.ofInt T 2) x).isnan = false := by
  unfold MathCov.FP.mul
  rw [toD_two]
  exact ofD_not_nan T _ (f64_mul_two_not_nan _ (toD_not_nan T x hn))

private theorem toD_zero (T : FTy) (s : Bool) :
    MathCov.FP.toD (Fl.zero s : FV T) = F64.zero s := by
  unfold MathCov.FP.toD
  erw [convert_zero T .f64 s, toF64_zero]

private theorem toD_finite_integral (T : FTy) (x : FV T) (z : Int)
    (hf : x.isfinite = true) (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    F64.isfinite (MathCov.FP.toD x) = true := by
  by_cases hz : z = 0
  · have hn : x.toRat.1 = 0 := by simpa only [hz, Int.zero_mul] using hv
    have he := finite_zero_encoding T x hf hn
    rw [he, toD_zero]
    cases x.signbit <;> rfl
  · exact (toD_normal_properties T x hf
      (finite_nonzero_integral_normal T x z hf hz hv)).1

private theorem fp_sub_integral_finite_right_not_nan (T : FTy) (x y : FV T)
    (hx : x.isnan = false) (hy : y.isfinite = true) (hyi : IntegralResult T y) :
    (MathCov.FP.sub x y).isnan = false := by
  obtain ⟨z, hv⟩ := hyi.2 hy
  unfold MathCov.FP.sub
  exact ofD_not_nan T _ (f64_sub_finite_right_not_nan _ _ (toD_not_nan T x hx)
    (toD_finite_integral T y z hy hv))

private theorem roundQuotient_half_error (n d : Nat) (hd : 0 < d) :
    2 * n ≤ (2 * Fl.roundQuotient n d + 1) * d ∧
    2 * Fl.roundQuotient n d * d ≤ 2 * n + d := by
  have hr : n % d < d := Nat.mod_lt n hd
  have he : n = n / d * d + n % d := (Nat.div_add_mod' n d).symm
  simp only [Fl.roundQuotient]
  split
  · rename_i h
    have hhalf : d ≤ 2 * (n % d) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        beq_iff_eq] at h
      omega
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul]
    have he2 : 2 * n = 2 * (n / d * d) + 2 * (n % d) := by
      exact (congrArg (Nat.mul 2) he).trans (Nat.mul_add 2 _ _)
    omega
  · rename_i h
    have hhalf : 2 * (n % d) ≤ d := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        beq_iff_eq] at h
      omega
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    have he2 : 2 * n = 2 * (n / d * d) + 2 * (n % d) := by
      exact (congrArg (Nat.mul 2) he).trans (Nat.mul_add 2 _ _)
    omega


private theorem roundQuotient_strict_cell (a d q : Nat) (hd : 0 < d)
    (hlo : 2 * q * d < 2 * a + d)
    (hhi : 2 * a < (2 * q + 1) * d) : Fl.roundQuotient a d = q := by
  have h := roundQuotient_half_error a d hd
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at h hlo hhi
  by_cases hq : q < Fl.roundQuotient a d
  · have hm := Nat.mul_le_mul_right d
      (show q + 1 ≤ Fl.roundQuotient a d by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hm
    omega
  · by_cases hq' : Fl.roundQuotient a d < q
    · have hm := Nat.mul_le_mul_right d
        (show Fl.roundQuotient a d + 1 ≤ q by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hm
      omega
    · omega


private theorem roundQuotient_even_cell (a d q : Nat) (hd : 0 < d)
    (hqeven : q % 2 = 0)
    (hlo : 2 * q * d ≤ 2 * a + d)
    (hhi : 2 * a ≤ (2 * q + 1) * d) : Fl.roundQuotient a d = q := by
  have hr : a % d < d := Nat.mod_lt a hd
  have ha : a = a / d * d + a % d := (Nat.div_add_mod' a d).symm
  have ha2 : 2 * a = 2 * (a / d * d) + 2 * (a % d) :=
    (congrArg (Nat.mul 2) ha).trans (Nat.mul_add 2 _ _)
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hlo hhi
  have hqlo : a / d ≤ q := by
    by_cases h : a / d ≤ q
    · exact h
    · have hm := Nat.mul_le_mul_right d (show q + 1 ≤ a / d by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hm hhi
      omega
  have hqhi : q ≤ a / d + 1 := by
    by_cases h : q ≤ a / d + 1
    · exact h
    · have hm := Nat.mul_le_mul_right d (show a / d + 2 ≤ q by omega)
      simp only [Nat.add_mul] at hm
      omega
  have hcases : q = a / d ∨ q = a / d + 1 := by omega
  rcases hcases with hq | hq
  · have hh : 2 * (a % d) ≤ d := by
      rw [hq] at hhi
      omega
    have heven : a / d % 2 = 0 := by simpa only [hq] using hqeven
    have htest : ¬(2 * (a % d) > d ∨ 2 * (a % d) = d ∧ a / d % 2 = 1) := by omega
    simp only [Fl.roundQuotient, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq, htest, ite_false]
    exact hq.symm
  · have hh : d ≤ 2 * (a % d) := by
      rw [hq] at hlo
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul] at hlo
      omega
    have hodd : a / d % 2 = 1 := by
      rw [hq] at hqeven
      have hb := Nat.mod_lt (a / d) (by decide : 0 < 2)
      have hc := Nat.add_mod (a / d) 1 2
      change (a / d + 1) % 2 = (a / d % 2 + 1) % 2 at hc
      rw [hc] at hqeven
      omega
    have htest : 2 * (a % d) > d ∨ 2 * (a % d) = d ∧ a / d % 2 = 1 := by omega
    simp only [Fl.roundQuotient, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq, htest, ite_true]
    exact hq.symm

private theorem exponent_eq_of_scaled_binade (a d p : Nat) (k : Int)
    (hd : 0 < d)
    (hlo : (d * 2 ^ k.toNat) * 2 ^ p ≤ a * 2 ^ (-k).toNat)
    (hhi : a * 2 ^ (-k).toNat < (d * 2 ^ k.toNat) * 2 ^ (p + 1)) :
    Fl.floorLog2Rat a d = k + p := by
  have helo := exponent_ge_of_scaled a d p k hd hlo
  have ha : 0 < a := by
    have hp : 0 < (d * 2 ^ k.toNat) * 2 ^ p :=
      Nat.mul_pos (Nat.mul_pos hd (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    have hpos : 0 < a * 2 ^ (-k).toNat := Nat.lt_of_lt_of_le hp hlo
    by_cases hz : a = 0
    · simp only [hz, Nat.zero_mul] at hpos
      omega
    · omega
  have hehi : Fl.floorLog2Rat a d < k + (p + 1 : Nat) := by
    by_cases h : Fl.floorLog2Rat a d < k + (p + 1 : Nat)
    · exact h
    · have hb := scaled_numerator_ge a d (p + 1) k ha hd (by omega)
      omega
  omega

private theorem roundedPayload_strict_cell (a d q : Nat) (k : Int) (hd : 0 < d)
    (hlo : 2 * q * (d * 2 ^ k.toNat) <
      2 * (a * 2 ^ (-k).toNat) + d * 2 ^ k.toNat)
    (hhi : 2 * (a * 2 ^ (-k).toNat) <
      (2 * q + 1) * (d * 2 ^ k.toNat)) :
    roundedPayload a d k = q := by
  by_cases hk : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [hz, Nat.pow_zero, Nat.mul_one] at hlo hhi
    simpa only [roundedPayload, hk, ite_true] using
      roundQuotient_strict_cell a (d * 2 ^ k.toNat) q
        (Nat.mul_pos hd (Nat.pow_pos (by decide))) hlo hhi
  · have hz : k.toNat = 0 := by omega
    simp only [hz, Nat.pow_zero, Nat.mul_one] at hlo hhi
    simpa only [roundedPayload, hk, ite_false] using
      roundQuotient_strict_cell (a * 2 ^ (-k).toNat) d q hd hlo hhi

private theorem roundedPayload_even_cell (a d q : Nat) (k : Int) (hd : 0 < d)
    (hqeven : q % 2 = 0)
    (hlo : 2 * q * (d * 2 ^ k.toNat) ≤
      2 * (a * 2 ^ (-k).toNat) + d * 2 ^ k.toNat)
    (hhi : 2 * (a * 2 ^ (-k).toNat) ≤
      (2 * q + 1) * (d * 2 ^ k.toNat)) :
    roundedPayload a d k = q := by
  by_cases hk : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [hz, Nat.pow_zero, Nat.mul_one] at hlo hhi
    simpa only [roundedPayload, hk, ite_true] using
      roundQuotient_even_cell a (d * 2 ^ k.toNat) q
        (Nat.mul_pos hd (Nat.pow_pos (by decide))) hqeven hlo hhi
  · have hz : k.toNat = 0 := by omega
    simp only [hz, Nat.pow_zero, Nat.mul_one] at hlo hhi
    simpa only [roundedPayload, hk, ite_false] using
      roundQuotient_even_cell (a * 2 ^ (-k).toNat) d q hd hqeven hlo hhi

/-- A normal-binade rational has exactly the payload selected by the explicit
integer cell test. This keeps all scales symbolic. -/
private theorem roundRat_normal_cell (T : FTy) (n : Int) (d q : Nat) (k : Int)
    (zeroSign : Bool) (hd : 0 < d)
    (hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k)
    (hi : k + T.fmt.bias + T.fmt.sb < T.fmt.emax)
    (hlo : (d * 2 ^ k.toNat) * 2 ^ T.fmt.sb ≤ n.natAbs * 2 ^ (-k).toNat)
    (hhi : n.natAbs * 2 ^ (-k).toNat < (d * 2 ^ k.toNat) * 2 ^ (T.fmt.sb + 1))
    (hq : roundedPayload n.natAbs d k = q) :
    (Fl.roundRat n d zeroSign : FV T) = Fl.packRounded (decide (n < 0)) q k := by
  have he := exponent_eq_of_scaled_binade n.natAbs d T.fmt.sb k hd hlo hhi
  have hn : n ≠ 0 := by
    intro h
    have hp : 0 < (d * 2 ^ k.toNat) * 2 ^ T.fmt.sb :=
      Nat.mul_pos (Nat.mul_pos hd (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    simp only [h, Int.natAbs_zero, Nat.zero_mul] at hlo
    omega
  have hd0 : d ≠ 0 := by omega
  have hehi : ¬Fl.floorLog2Rat n.natAbs d ≥ (T.fmt.emax : Int) - T.fmt.bias := by omega
  have helo : ¬Fl.floorLog2Rat n.natAbs d < -((T.fmt.bias : Int) + T.fmt.sb) - 1 := by omega
  have hscale : max (Fl.floorLog2Rat n.natAbs d - T.fmt.sb)
      (1 - (T.fmt.bias : Int) - T.fmt.sb) = k := by omega
  simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, hehi, helo, hscale]
  change Fl.packRounded (decide (n < 0)) (roundedPayload n.natAbs d k) k = _
  rw [hq]

private theorem floor_interval_unique (a d z w : Int) (hd : 0 < d)
    (hz : z * d ≤ a ∧ a < (z + 1) * d)
    (hw : w * d ≤ a ∧ a < (w + 1) * d) : z = w := by
  by_cases hzw : z < w
  · have hmul := Int.mul_le_mul_of_nonneg_right (show z + 1 ≤ w by omega)
      (Int.le_of_lt hd)
    omega
  · by_cases hwz : w < z
    · have hmul := Int.mul_le_mul_of_nonneg_right (show w + 1 ≤ z by omega)
        (Int.le_of_lt hd)
      omega
    · omega

private theorem floor_selected_interval (s : Bool) (a d : Nat) (hd : 0 < d) :
    let n := signedMantissa s a
    let q := a / d + if s && a % d != 0 then 1 else 0
    signedMantissa s q * (d : Int) ≤ n ∧
      n < (signedMantissa s q + 1) * (d : Int) := by
  have hr : a % d < d := Nat.mod_lt a hd
  have ha : a = a / d * d + a % d := (Nat.div_add_mod' a d).symm
  have hai : (a : Int) = (a / d : Nat) * (d : Int) + (a % d : Nat) := by
    have h := congrArg (fun n : Nat => (n : Int)) ha
    simpa only [Int.natCast_add, Int.natCast_mul] using h
  dsimp only
  cases s with
  | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero,
        signedMantissa, Int.add_mul, Int.one_mul]
      constructor <;> omega
  | true =>
      by_cases hz : a % d = 0
      · simp only [Bool.true_and, bne_iff_ne, hz, ne_self_iff_false,
          ite_false, Nat.add_zero, signedMantissa, ite_true, Int.add_mul,
          Int.one_mul, Int.neg_mul]
        constructor <;> omega
      · simp only [Bool.true_and, bne_iff_ne, if_pos (show a % d ≠ 0 from hz),
          signedMantissa, if_true, Int.natCast_add, Int.natCast_one,
          Int.add_mul, Int.one_mul, Int.neg_mul]
        constructor <;> omega

private theorem f64_floor_selects (x : F64) (z : Int)
    (hf : F64.isfinite x = true)
    (hz : z * ((F64.toRat x).2 : Int) ≤ (F64.toRat x).1 ∧
      (F64.toRat x).1 < (z + 1) * ((F64.toRat x).2 : Int)) :
    F64.round x .RoundDown =
      if z = 0 then F64.zero (F64.signbit x) else F64.ofInt z := by
  let a := (F64.toRat x).1.natAbs
  let d := (F64.toRat x).2
  let q := a / d + if F64.signbit x && a % d != 0 then 1 else 0
  have hd : 0 < d := f64_finite_denominator_positive x hf
  have hn : signedMantissa (F64.signbit x) a = (F64.toRat x).1 := by
    have h := finite_signed_numerator (Fl.ofF64 x) ((ofF64_isfinite x).trans hf)
    simpa only [ofF64_signbit, ofF64_toRat] using h
  have hs := floor_selected_interval (F64.signbit x) a d hd
  dsimp only at hs
  rw [hn] at hs
  have hq : signedMantissa (F64.signbit x) q = z :=
    floor_interval_unique _ _ _ _ (by omega) hs hz
  have hq0 : q = 0 ↔ z = 0 := by
    rw [← hq]
    cases F64.signbit x <;> simp [signedMantissa]
  rw [round_formula x .RoundDown (by decide)]
  change roundFormula x .RoundDown = _
  simp only [roundFormula, f64_finite_not_nan x hf, f64_finite_not_inf x hf,
    Bool.false_eq_true, ite_false]
  change (if q == 0 then F64.zero (F64.signbit x)
    else F64.ofInt (signedMantissa (F64.signbit x) q)) = _
  simp only [beq_iff_eq, hq0, hq]

private theorem ofD_ofInt_encodes_integral (T : FTy) (x : FV T) (z : Int)
    (hf : x.isfinite = true) (hz : z ≠ 0)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    (MathCov.FP.ofD (F64.ofInt z) : FV T) = x := by
  have hnormal := finite_nonzero_integral_normal T x z hf hz hv
  have hw := toD_normal_properties T x hf hnormal
  have hvw : (F64.toRat (MathCov.FP.toD x)).1 =
      z * ((F64.toRat (MathCov.FP.toD x)).2 : Int) := by
    by_cases hT : T = .f64
    · subst T
      unfold MathCov.FP.toD
      erw [convert_same x, toF64_toRat]
      exact hv
    · have h := convert_normal_double_integral T x z hT hf hnormal hv
      unfold MathCov.FP.toD
      erw [toF64_toRat]
      exact h
  have henc := integral_encoding .f64 (Fl.ofF64 (MathCov.FP.toD x)) z
    ((ofF64_isfinite _).trans hw.1) (by
      change (Fl.ofF64 (MathCov.FP.toD x)).toRat.1 =
        z * ((Fl.ofF64 (MathCov.FP.toD x)).toRat.2 : Int)
      rw [ofF64_toRat]
      exact hvw)
  have hzero := roundRat_zeroSign_irrelevant (f := double) z 1 false
    (Fl.ofF64 (MathCov.FP.toD x)).signbit hz
  have hof : F64.ofInt z = MathCov.FP.toD x := by
    apply ofF64_injective
    rw [ofF64_ofInt]
    exact hzero.trans henc
  rw [hof]
  unfold MathCov.FP.ofD MathCov.FP.toD
  erw [ofF64_toF64]
  by_cases hT : T = .f64
  · subst T
    erw [convert_same x, convert_same x]
  · exact convert_normal_double_roundtrip T x hT hf hnormal

/-- The remaining arithmetic obligation can be stated entirely as an interval
for the widened final sum; the floor and sign restoration then follow. -/
private theorem floor_selects_integral_encoding (T : FTy) (y x : FV T) (z : Int)
    (hx : x.isfinite = true) (hz : z ≠ 0)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int))
    (hy : F64.isfinite (MathCov.FP.toD y) = true)
    (hcell : z * ((F64.toRat (MathCov.FP.toD y)).2 : Int) ≤
        (F64.toRat (MathCov.FP.toD y)).1 ∧
      (F64.toRat (MathCov.FP.toD y)).1 <
        (z + 1) * ((F64.toRat (MathCov.FP.toD y)).2 : Int)) :
    MathCov.FP.floor y = x := by
  unfold MathCov.FP.floor MathCov.FP.roundI
  rw [f64_floor_selects _ z hy hcell, if_neg hz]
  exact ofD_ofInt_encodes_integral T x z hx hz hv

private theorem magnitude_from_fields (T : FTy) (x : FV T) :
    x.magnitude = x.expField * 2 ^ T.fmt.sb + x.frac := by
  have hb := bits_from_fields T x
  have hr : x.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have he : x.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  unfold Fl.magnitude
  rw [hb]
  cases T <;> cases hs : x.signbit <;>
    simp only [hs, Bool.false_eq_true, ite_false, ite_true, FTy.fmt,
      half, single, double] at hr he ⊢ <;> omega

private theorem copysign_fields (T : FTy) (x y : FV T) :
    (MathCov.FP.copysign x y).expField = x.expField ∧
    (MathCov.FP.copysign x y).frac = x.frac ∧
    (MathCov.FP.copysign x y).signbit = y.signbit := by
  have he : x.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hr : x.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have h := encoding_fields (f := T.fmt) y.signbit x.expField x.frac he hr
  simpa only [MathCov.FP.copysign, magnitude_from_fields T x,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem copysign_isfinite (T : FTy) (x y : FV T) :
    (MathCov.FP.copysign x y).isfinite = x.isfinite := by
  simp only [Fl.isfinite, (copysign_fields T x y).1]

private theorem copysign_isnan (T : FTy) (x y : FV T) :
    (MathCov.FP.copysign x y).isnan = x.isnan := by
  simp only [Fl.isnan, (copysign_fields T x y).1,
    (copysign_fields T x y).2.1]

private theorem copysign_same_sign (T : FTy) (x y : FV T)
    (hs : x.signbit = y.signbit) : MathCov.FP.copysign x y = x := by
  have h := fields_reconstruct T x
  simpa only [MathCov.FP.copysign, magnitude_from_fields T x, hs,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem copysign_self (T : FTy) (x : FV T) :
    MathCov.FP.copysign x x = x :=
  copysign_same_sign T x x rfl

private theorem copysign_toRat (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) :
    (MathCov.FP.copysign x y).toRat.2 = x.toRat.2 ∧
    (MathCov.FP.copysign x y).toRat.1 =
      if x.signbit = y.signbit then x.toRat.1 else -x.toRat.1 := by
  have hf : (MathCov.FP.copysign x y).isfinite = true :=
    (copysign_isfinite T x y).trans hx
  have hp := copysign_fields T x y
  have hm : decodedSignificand (MathCov.FP.copysign x y) = decodedSignificand x := by
    simp only [decodedSignificand, hp.1, hp.2.1]
  have hk : decodedScale (MathCov.FP.copysign x y) = decodedScale x := by
    simp only [decodedScale, hp.1]
  rw [toRat_dyadic _ hf, toRat_dyadic x hx, hm, hk, hp.2.2]
  constructor
  · simp only [dyadicPair_denominator]
  · cases hsx : x.signbit <;> cases hsy : y.signbit <;>
      simp [dyadicPair_numerator, signedMantissa, hsx, hsy, Int.neg_mul]

private theorem copysign_integral_result (T : FTy) (x y : FV T)
    (hx : IntegralResult T x) : IntegralResult T (MathCov.FP.copysign x y) := by
  refine ⟨(copysign_isnan T x y).trans hx.1, ?_⟩
  intro hf
  have hxf : x.isfinite = true := (copysign_isfinite T x y).symm.trans hf
  obtain ⟨z, hz⟩ := hx.2 hxf
  have hp := copysign_toRat T x y hxf
  by_cases hs : x.signbit = y.signbit
  · refine ⟨z, ?_⟩
    rw [hp.2, if_pos hs, hp.1]
    exact hz
  · refine ⟨-z, ?_⟩
    rw [hp.2, if_neg hs, hp.1, hz, Int.neg_mul]


private def tiesUpQuarter : (T : FTy) → FV T
  | .f16 => Fl.ofBits 0x3400
  | .f32 => Fl.ofBits 0x3e800000
  | .f64 => Fl.ofBits 0x3fd0000000000000

private def tiesUpHalf : (T : FTy) → FV T
  | .f16 => Fl.ofBits 0x3800
  | .f32 => Fl.ofBits 0x3f000000
  | .f64 => Fl.ofBits 0x3fe0000000000000

private def tiesUpHalfEpsilon : (T : FTy) → FV T
  | .f16 => Fl.ofBits 0x1000
  | .f32 => Fl.ofBits 0x33800000
  | .f64 => Fl.ofBits 0x3ca0000000000000

private def tiesUpFirstQuarter : (T : FTy) → FV T
  | .f16 => Fl.ofBits 0x33fc
  | .f32 => Fl.ofBits 0x3e7ffffc
  | .f64 => Fl.ofBits 0x3fcffffffffffffc

private def tiesUpSecondQuarter : (T : FTy) → FV T
  | .f16 => Fl.ofBits 0x3402
  | .f32 => Fl.ofBits 0x3e800002
  | .f64 => Fl.ofBits 0x3fd0000000000002

private theorem tiesUpQuarter_eq (T : FTy) :
    MathCov.FP.div (one T) (MathCov.FP.ofInt T 4) = tiesUpQuarter T := by
  cases T <;> rfl

private theorem tiesUpHalf_eq (T : FTy) :
    MathCov.FP.div (one T) (MathCov.FP.ofInt T 2) = tiesUpHalf T := by
  cases T <;> rfl

private theorem tiesUpHalfEpsilon_eq (T : FTy) :
    MathCov.FP.epsOf (tiesUpHalf T) = tiesUpHalfEpsilon T := by
  cases T <;> rfl

private theorem tiesUpFirstQuarter_eq (T : FTy) :
    MathCov.FP.sub (tiesUpQuarter T) (tiesUpHalfEpsilon T) = tiesUpFirstQuarter T := by
  cases T <;> rfl

private theorem tiesUpSecondQuarter_eq (T : FTy) :
    MathCov.FP.add (tiesUpQuarter T) (tiesUpHalfEpsilon T) = tiesUpSecondQuarter T := by
  cases T <;> rfl

private theorem tiesUp_formula (T : FTy) (x : FV T) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp =
      MathCov.FP.copysign
        (MathCov.FP.floor
          (MathCov.FP.add (MathCov.FP.add x (tiesUpFirstQuarter T)) (tiesUpSecondQuarter T))) x := by
  simp only [MathCov.FloatFuncs.roundM, tiesUpQuarter_eq, tiesUpHalf_eq,
    tiesUpHalfEpsilon_eq, tiesUpFirstQuarter_eq, tiesUpSecondQuarter_eq]

private theorem tiesUpFirstQuarter_finite (T : FTy) :
    (tiesUpFirstQuarter T).isfinite = true := by
  cases T <;> rfl

private theorem tiesUpSecondQuarter_finite (T : FTy) :
    (tiesUpSecondQuarter T).isfinite = true := by
  cases T <;> rfl

private theorem tiesUpFirstQuarter_normal (T : FTy) :
    (tiesUpFirstQuarter T).expField ≠ 0 := by
  cases T <;> decide

private theorem tiesUpSecondQuarter_normal (T : FTy) :
    (tiesUpSecondQuarter T).expField ≠ 0 := by
  cases T <;> decide

private theorem fp_add_normal_right_not_nan (T : FTy) (x y : FV T)
    (hx : x.isnan = false) (hy : y.isfinite = true) (hnormal : y.expField ≠ 0) :
    (MathCov.FP.add x y).isnan = false := by
  unfold MathCov.FP.add
  exact ofD_not_nan T _ (f64_add_finite_right_not_nan _ _ (toD_not_nan T x hx)
    (toD_normal_properties T y hy hnormal).1)

private theorem shifted_floor_integral_result (T : FTy) (x a b : FV T)
    (hx : x.isnan = false)
    (ha : a.isfinite = true) (han : a.expField ≠ 0)
    (hb : b.isfinite = true) (hbn : b.expField ≠ 0) :
    IntegralResult T
      (MathCov.FP.copysign (MathCov.FP.floor (MathCov.FP.add (MathCov.FP.add x a) b)) x) := by
  have hfirst := fp_add_normal_right_not_nan T x a hx ha han
  have hsecond := fp_add_normal_right_not_nan T (MathCov.FP.add x a) b hfirst hb hbn
  exact copysign_integral_result T _ x
    (roundI_integral_result T (MathCov.FP.add (MathCov.FP.add x a) b)
      .RoundDown hsecond (by decide))

private theorem roundTiesUp_integral_result (T : FTy) (x : FV T)
    (hx : x.isnan = false) : IntegralResult T (MathCov.FloatFuncs.roundM x .NearestTiesUp) := by
  rw [tiesUp_formula]
  exact shifted_floor_integral_result T x (tiesUpFirstQuarter T) (tiesUpSecondQuarter T) hx
    (tiesUpFirstQuarter_finite T) (tiesUpFirstQuarter_normal T)
    (tiesUpSecondQuarter_finite T) (tiesUpSecondQuarter_normal T)

private theorem fp_inf_add_normal_right (T : FTy) (s : Bool) (y : FV T)
    (hy : y.isfinite = true) (hnormal : y.expField ≠ 0) :
    MathCov.FP.add (Fl.inf s : FV T) y = Fl.inf s := by
  have hwide := (toD_normal_properties T y hy hnormal).1
  have hyn := f64_finite_not_nan _ hwide
  have hyi := f64_finite_not_inf _ hwide
  have hin : F64.isnan (F64.inf s) = false := by cases s <;> rfl
  have hii : F64.isinf (F64.inf s) = true := by cases s <;> rfl
  have hw : MathCov.FP.toD (Fl.inf s : FV T) = F64.inf s := by
    unfold MathCov.FP.toD
    erw [convert_inf T .f64 s, toF64_inf]
  unfold MathCov.FP.add
  rw [hw]
  simp only [F64.add, hin, hyn, hii, hyi, Bool.false_eq_true, ite_false,
    ite_true, Bool.false_and]
  unfold MathCov.FP.ofD
  erw [ofF64_inf, convert_inf .f64 T s]

private theorem roundTiesUp_inf_fixed (T : FTy) (s : Bool) :
    MathCov.FloatFuncs.roundM (Fl.inf s : FV T) .NearestTiesUp = Fl.inf s := by
  rw [tiesUp_formula,
    fp_inf_add_normal_right T s (tiesUpFirstQuarter T)
      (tiesUpFirstQuarter_finite T) (tiesUpFirstQuarter_normal T),
    fp_inf_add_normal_right T s (tiesUpSecondQuarter T)
      (tiesUpSecondQuarter_finite T) (tiesUpSecondQuarter_normal T)]
  simp only [MathCov.FP.floor, roundI_inf_fixed, copysign_self]



/-- Exactness for a dyadic rational whose integer numerator already fits the
significand. The normalization shift is proved symbolically, including the
negative numerator case. -/
private theorem roundRat_small_dyadic (T : FTy) (z : Int) (r : Nat) (zeroSign : Bool)
    (hz : z ≠ 0) (hbits : z.natAbs < 2 ^ (T.fmt.sb + 1))
    (hlo : 1 - (T.fmt.bias : Int) ≤ (z.natAbs.log2 : Int) - r)
    (hhi : (z.natAbs.log2 : Int) - r < (T.fmt.emax : Int) - T.fmt.bias) :
    (Fl.roundRat z (2 ^ r) zeroSign : FV T).isfinite = true ∧
      (Fl.roundRat z (2 ^ r) zeroSign : FV T).toRat.1 * (2 ^ r : Nat) =
        z * ((Fl.roundRat z (2 ^ r) zeroSign : FV T).toRat.2 : Int) := by
  let a := z.natAbs
  let shift := T.fmt.sb - a.log2
  let m := a * 2 ^ shift
  let k : Int := -(r : Int) - shift
  let sign := decide (z < 0)
  have ha : 0 < a := Int.natAbs_pos.mpr hz
  have halow : 2 ^ a.log2 ≤ a := Nat.log2_self_le (by omega)
  have hahigh : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
  have hlog : a.log2 ≤ T.fmt.sb := by
    have hpow : 2 ^ a.log2 < 2 ^ (T.fmt.sb + 1) := Nat.lt_of_le_of_lt halow hbits
    have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp hpow
    omega
  have hshift : a.log2 + shift = T.fmt.sb := by dsimp only [shift]; omega
  have hmlo : 2 ^ T.fmt.sb ≤ m := by
    have h := Nat.mul_le_mul_right (2 ^ shift) halow
    simpa only [m, ← Nat.pow_add, hshift] using h
  have hmhi : m < 2 ^ (T.fmt.sb + 1) := by
    have h := Nat.mul_lt_mul_of_pos_right hahigh (Nat.pow_pos (n := shift) (by decide : 0 < 2))
    have he : a.log2 + 1 + shift = T.fmt.sb + 1 := by omega
    simpa only [m, ← Nat.pow_add, he] using h
  have hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k := by
    dsimp only [k]
    change 1 - (T.fmt.bias : Int) ≤ (a.log2 : Int) - r at hlo
    omega
  have hi : k + T.fmt.bias + T.fmt.sb < T.fmt.emax := by
    dsimp only [k]
    change (a.log2 : Int) - r < (T.fmt.emax : Int) - T.fmt.bias at hhi
    omega
  have hp := normal_pack_properties T sign m k hmlo hmhi hk hi
  have hk0 : k.toNat = 0 := by dsimp only [k]; omega
  have hkr : (-k).toNat = r + shift := by dsimp only [k]; omega
  have hmant : signedMantissa sign m = z * (2 ^ shift : Nat) := by
    dsimp only [m, sign, a]
    rw [signedMantissa_mul, signedMantissa_natAbs]
  have hcross : z * ((dyadicPair sign m k).2 : Int) =
      (dyadicPair sign m k).1 * (2 ^ r : Nat) := by
    rw [dyadicPair_denominator, dyadicPair_numerator, hk0, hkr,
      Nat.pow_zero, Int.natCast_one, Int.mul_one, hmant, Nat.pow_add]
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hr : (Fl.roundRat z (2 ^ r) zeroSign : FV T) = Fl.packRounded sign m k := by
    rw [roundRat_zeroSign_irrelevant z (2 ^ r) zeroSign sign hz]
    rw [roundRat_same_value z (dyadicPair sign m k).1 (2 ^ r)
      (dyadicPair sign m k).2 sign (Nat.pow_pos (by decide))
      (by rw [dyadicPair_denominator]; exact Nat.pow_pos (by decide)) hcross]
    exact roundRat_normal_dyadic T sign m k hmlo hmhi hk hi
  rw [hr]
  refine ⟨hp.1, ?_⟩
  rw [hp.2.2]
  exact hcross.symm

private theorem roundRat_add_small_coarse_positive (T : FTy) (m k a d : Nat)
    (hd : 0 < d) (ha : 2 * a < d)
    (hmlo : 2 ^ T.fmt.sb ≤ m) (hmhi : m < 2 ^ (T.fmt.sb + 1))
    (hi : (k : Int) + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    (Fl.roundRat ((m * 2 ^ k * d + a : Nat) : Int) d false : FV T) =
      Fl.packRounded false m (k : Int) := by
  have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hpd : d ≤ d * 2 ^ k := by
    have h := Nat.mul_le_mul_left d (show 1 ≤ 2 ^ k by omega)
    simpa only [Nat.mul_one] using h
  have hlo : (d * 2 ^ k) * 2 ^ T.fmt.sb ≤ m * 2 ^ k * d + a := by
    have h := Nat.mul_le_mul_right (2 ^ k * d) hmlo
    have h' : (d * 2 ^ k) * 2 ^ T.fmt.sb ≤ m * 2 ^ k * d := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    omega
  have hhi : m * 2 ^ k * d + a < (d * 2 ^ k) * 2 ^ (T.fmt.sb + 1) := by
    have h := Nat.mul_le_mul_right (2 ^ k * d) (Nat.succ_le_of_lt hmhi)
    have h' : m * 2 ^ k * d + d * 2 ^ k ≤ (d * 2 ^ k) * 2 ^ (T.fmt.sb + 1) := by
      simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    omega
  have hcelllo : 2 * m * (d * 2 ^ k) < 2 * (m * 2 ^ k * d + a) + d * 2 ^ k := by
    have hp : 0 < d * 2 ^ k := Nat.mul_pos hd hpow
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have hcellhi : 2 * (m * 2 ^ k * d + a) < (2 * m + 1) * (d * 2 ^ k) := by
    have had : 2 * a < d * 2 ^ k := Nat.lt_of_lt_of_le ha hpd
    simpa only [Nat.mul_add, Nat.add_mul, Nat.one_mul,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.add_lt_add_left had (2 * (m * 2 ^ k * d))
  have hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ (k : Int) := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] <;> omega
  have h := roundRat_normal_cell T ((m * 2 ^ k * d + a : Nat) : Int) d m k false hd hk hi
  have hpayload : roundedPayload (m * 2 ^ k * d + a) d (k : Int) = m := by
    apply roundedPayload_strict_cell _ _ _ _ hd
    · simpa using hcelllo
    · simpa using hcellhi
  have hn := Int.ofNat_zero_le (m * 2 ^ k * d + a)
  have hzero : decide (((m * 2 ^ k * d + a : Nat) : Int) < 0) = false :=
    decide_eq_false (Int.not_lt.mpr hn)
  have heq := h
    (by simpa only [Int.natAbs_natCast, Int.toNat_natCast, Int.toNat_neg_natCast,
      Nat.pow_zero, Nat.mul_one] using hlo)
    (by simpa only [Int.natAbs_natCast, Int.toNat_natCast, Int.toNat_neg_natCast,
      Nat.pow_zero, Nat.mul_one] using hhi)
    (by simpa only [Int.natAbs_natCast] using hpayload)
  simpa only [hzero] using heq


private theorem fp_add_f64_coarse_positive (x y : FV .f64) (a d : Nat)
    (hx : x.isfinite = true) (hs : x.signbit = false) (hn : x.expField ≠ 0)
    (hk : 0 ≤ decodedScale x)
    (hy : y.isfinite = true) (hyv : y.toRat = ((a : Int), d))
    (hd : 0 < d) (ha : 2 * a < d) : MathCov.FP.add x y = x := by
  let m := decodedSignificand x
  let k := (decodedScale x).toNat
  have hmk : (k : Int) = decodedScale x := Int.toNat_of_nonneg hk
  have hmlo : 2 ^ (FTy.fmt .f64).sb ≤ m := by
    simp only [m, decodedSignificand, hn, ite_false]
    exact Nat.le_add_left _ _
  have hmhi : m < 2 ^ ((FTy.fmt .f64).sb + 1) := (decodedSignificand_bounds x).1
  have hemax : x.expField < (FTy.fmt .f64).emax := by
    have he : x.expField < 2 ^ (FTy.fmt .f64).eb := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hne : x.expField ≠ (FTy.fmt .f64).emax := by
      simpa only [Fl.isfinite, bne_iff_ne] using hx
    change x.expField < 2048 at he
    change x.expField < 2047
    change x.expField ≠ 2047 at hne
    omega
  have hi : (k : Int) + (FTy.fmt .f64).bias + (FTy.fmt .f64).sb <
      (FTy.fmt .f64).emax := by
    rw [hmk]
    simp only [decodedScale, hn, ite_false]
    omega
  have hxrat : x.toRat = (((m * 2 ^ k : Nat) : Int), 1) := by
    rw [toRat_dyadic x hx, hs]
    simp only [dyadicPair, hk, ite_true, signedMantissa,
      Bool.false_eq_true, ite_false]
    change ((m : Int) * (2 ^ k : Nat), 1) = _
    simp only [Int.natCast_mul]
  have hxf := (toF64_isfinite x).trans hx
  have hyf := (toF64_isfinite y).trans hy
  have hmx : 1 ≤ m * 2 ^ k := by
    have hmp : 0 < m := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hmlo
    exact Nat.succ_le_of_lt (Nat.mul_pos hmp (Nat.pow_pos (by decide)))
  have hnd : d ≤ m * 2 ^ k * d + a := by
    have h := Nat.mul_le_mul_right d hmx
    simp only [Nat.one_mul] at h
    omega
  have hnum : ((m * 2 ^ k * d + a : Nat) : Int) ≠ 0 := by omega
  have hlog : -1075 ≤ Fl.floorLog2Rat (m * 2 ^ k * d + a) d := by
    have h := floorLog2Rat_nonnegative _ _ hnd
    omega
  unfold MathCov.FP.add MathCov.FP.ofD MathCov.FP.toD
  erw [convert_same x, convert_same y]
  simp only [F64.add, f64_finite_not_nan _ hxf, f64_finite_not_nan _ hyf,
    f64_finite_not_inf _ hxf, f64_finite_not_inf _ hyf,
    Bool.false_eq_true, ite_false, toF64_toRat, hxrat, hyv,
    toF64_signbit, hs, Bool.false_and]
  simp only [Nat.one_mul, Int.mul_one, Int.natCast_one, ← Int.natCast_mul,
    ← Int.natCast_add]
  rw [ofF64_roundRat_above_underflow _ d false hd hnum
    (by change -1075 ≤ Fl.floorLog2Rat _ _; simpa only [Int.natAbs_natCast] using hlog)]
  erw [roundRat_add_small_coarse_positive .f64 m k a d hd ha hmlo hmhi hi]
  erw [convert_same (Fl.packRounded false m (k : Int) : FV .f64)]
  rw [hmk, ← hs]
  exact pack_decoded .f64 x hx

private theorem roundTiesUp_f64_positive_coarse_fixed (x : FV .f64)
    (hx : x.isfinite = true) (hs : x.signbit = false) (hn : x.expField ≠ 0)
    (hk : 0 ≤ decodedScale x) : MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  have ha : MathCov.FP.add x (tiesUpFirstQuarter .f64) = x := by
    apply fp_add_f64_coarse_positive x _ (2 ^ 53 - 4) (2 ^ 55) hx hs hn hk
      (tiesUpFirstQuarter_finite .f64)
    · rfl
    · exact Nat.pow_pos (by decide)
    · decide
  have hb : MathCov.FP.add x (tiesUpSecondQuarter .f64) = x := by
    apply fp_add_f64_coarse_positive x _ (2 ^ 52 + 2) (2 ^ 54) hx hs hn hk
      (tiesUpSecondQuarter_finite .f64)
    · rfl
    · exact Nat.pow_pos (by decide)
    · decide
  have hv : x.toRat.1 =
      (signedMantissa x.signbit (decodedSignificand x) *
        (2 ^ (decodedScale x).toNat : Nat)) * (x.toRat.2 : Int) := by
    rw [toRat_dyadic x hx]
    simp only [dyadicPair, hk, ite_true, Int.natCast_one, Int.mul_one]
  rw [tiesUp_formula, ha, hb]
  have hfloor := roundI_fixed_integral .f64 x _ .RoundDown hx hv
  change MathCov.FP.copysign (MathCov.FP.roundI x .RoundDown) x = x
  rw [hfloor, copysign_self]


private theorem roundRat_add_small_coarse_negative (T : FTy) (m k a d : Nat)
    (hd : 0 < d) (ha : 2 * a < d)
    (hmlo : 2 ^ T.fmt.sb < m) (hmhi : m < 2 ^ (T.fmt.sb + 1))
    (hi : (k : Int) + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    (Fl.roundRat (-((m * 2 ^ k * d - a : Nat) : Int)) d false : FV T) =
      Fl.packRounded true m (k : Int) := by
  let n := m * 2 ^ k * d - a
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hpd : d ≤ d * 2 ^ k := by
    have h := Nat.mul_le_mul_left d (show 1 ≤ 2 ^ k by omega)
    simpa only [Nat.mul_one] using h
  have hm : 1 ≤ m := by
    have h := Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < 2)
    omega
  have hbase : d * 2 ^ k ≤ m * 2 ^ k * d := by
    have h := Nat.mul_le_mul_right (2 ^ k * d) hm
    simpa only [Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hna : n + a = m * 2 ^ k * d := Nat.sub_add_cancel (by omega)
  have hnpos : 0 < n := by omega
  have hlo : (d * 2 ^ k) * 2 ^ T.fmt.sb ≤ n := by
    have h := Nat.mul_le_mul_right (2 ^ k * d) (show 2 ^ T.fmt.sb + 1 ≤ m by omega)
    have h' : (d * 2 ^ k) * 2 ^ T.fmt.sb + d * 2 ^ k ≤ m * 2 ^ k * d := by
      simpa only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    omega
  have hhi : n < (d * 2 ^ k) * 2 ^ (T.fmt.sb + 1) := by
    have h := Nat.mul_lt_mul_of_pos_right hmhi (Nat.mul_pos hp hd)
    have h' : m * 2 ^ k * d < (d * 2 ^ k) * 2 ^ (T.fmt.sb + 1) := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    omega
  have hcelllo : 2 * m * (d * 2 ^ k) < 2 * n + d * 2 ^ k := by
    have hprod : 2 * m * (d * 2 ^ k) = 2 * (m * 2 ^ k * d) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hprod]
    omega
  have hcellhi : 2 * n < (2 * m + 1) * (d * 2 ^ k) := by
    have hprod : (2 * m + 1) * (d * 2 ^ k) =
        2 * (m * 2 ^ k * d) + d * 2 ^ k := by
      rw [Nat.add_mul, Nat.one_mul]
      congr 1
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hprod]
    have hpdpos := Nat.mul_pos hd hp
    omega
  have hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ (k : Int) := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] <;> omega
  have hpayload : roundedPayload n d (k : Int) = m := by
    apply roundedPayload_strict_cell _ _ _ _ hd
    · simpa using hcelllo
    · simpa using hcellhi
  have hsign : decide (-((n : Nat) : Int) < 0) = true := by simp; omega
  have h := roundRat_normal_cell T (-((n : Nat) : Int)) d m k false hd hk hi
  simpa only [Int.natAbs_neg, Int.natAbs_natCast, Int.toNat_natCast,
    Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one, hsign] using
    h (by simpa using hlo) (by simpa using hhi)
      (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hpayload)

private theorem fp_add_f64_coarse_negative (x y : FV .f64) (a d : Nat)
    (hx : x.isfinite = true) (hs : x.signbit = true) (hn : x.expField ≠ 0)
    (hk : 0 ≤ decodedScale x) (hm : 2 ^ 52 < decodedSignificand x)
    (hy : y.isfinite = true) (hyv : y.toRat = ((a : Int), d))
    (hd : 0 < d) (ha : 2 * a < d) : MathCov.FP.add x y = x := by
  let m := decodedSignificand x
  let k := (decodedScale x).toNat
  have hmk : (k : Int) = decodedScale x := Int.toNat_of_nonneg hk
  have hmhi : m < 2 ^ 53 := (decodedSignificand_bounds x).1
  have hemax : x.expField < (FTy.fmt .f64).emax := by
    have he : x.expField < 2 ^ (FTy.fmt .f64).eb := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hne : x.expField ≠ (FTy.fmt .f64).emax := by
      simpa only [Fl.isfinite, bne_iff_ne] using hx
    change x.expField < 2048 at he
    change x.expField < 2047
    change x.expField ≠ 2047 at hne
    omega
  have hi : (k : Int) + (FTy.fmt .f64).bias + (FTy.fmt .f64).sb <
      (FTy.fmt .f64).emax := by
    rw [hmk]
    simp only [decodedScale, hn, ite_false]
    omega
  have hxrat : x.toRat = (-((m * 2 ^ k : Nat) : Int), 1) := by
    rw [toRat_dyadic x hx, hs]
    simp only [dyadicPair, hk, ite_true, signedMantissa, Int.neg_mul]
    change (-((m : Int) * (2 ^ k : Nat)), 1) = _
    simp only [Int.natCast_mul]
  have hxf := (toF64_isfinite x).trans hx
  have hyf := (toF64_isfinite y).trans hy
  have hmx : 2 ≤ m * 2 ^ k := by
    have hm2 : 2 ≤ m := by change 2 ^ 52 < m at hm; omega
    have h := Nat.mul_le_mul_left m (show 1 ≤ 2 ^ k from Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    simp only [Nat.mul_one] at h
    omega
  have hbase : 2 * d ≤ m * 2 ^ k * d := Nat.mul_le_mul_right d hmx
  have hsub : a ≤ m * 2 ^ k * d := by omega
  have hnd : d ≤ m * 2 ^ k * d - a := by omega
  have hnum : -((m * 2 ^ k * d - a : Nat) : Int) ≠ 0 := by omega
  have hlog : -1075 ≤ Fl.floorLog2Rat (m * 2 ^ k * d - a) d := by
    have h := floorLog2Rat_nonnegative _ _ hnd
    omega
  have hsum : -((m * 2 ^ k : Nat) : Int) * (d : Int) + a =
      -((m * 2 ^ k * d - a : Nat) : Int) := by
    rw [Int.ofNat_sub hsub]
    simp only [Int.natCast_mul, Int.neg_mul]
    omega
  unfold MathCov.FP.add MathCov.FP.ofD MathCov.FP.toD
  erw [convert_same x, convert_same y]
  simp only [F64.add, f64_finite_not_nan _ hxf, f64_finite_not_nan _ hyf,
    f64_finite_not_inf _ hxf, f64_finite_not_inf _ hyf,
    Bool.false_eq_true, ite_false, toF64_toRat, hxrat, hyv,
    Nat.one_mul, Int.natCast_one, Int.mul_one, hsum]
  have hbridge := ofF64_roundRat_above_underflow
    (-((m * 2 ^ k * d - a : Nat) : Int)) d
    (F64.signbit (Fl.toF64 x) && F64.signbit (Fl.toF64 y)) hd hnum
    (by change -1075 ≤ Fl.floorLog2Rat _ _; simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hlog)
  rw [hbridge, roundRat_zeroSign_irrelevant _ d _ false hnum]
  erw [roundRat_add_small_coarse_negative .f64 m k a d hd ha hm hmhi hi]
  erw [convert_same (Fl.packRounded true m (k : Int) : FV .f64)]
  rw [hmk, ← hs]
  exact pack_decoded .f64 x hx

private theorem roundTiesUp_f64_negative_coarse_fixed (x : FV .f64)
    (hx : x.isfinite = true) (hs : x.signbit = true) (hn : x.expField ≠ 0)
    (hk : 0 ≤ decodedScale x) (hm : 2 ^ 52 < decodedSignificand x) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  have ha : MathCov.FP.add x (tiesUpFirstQuarter .f64) = x := by
    apply fp_add_f64_coarse_negative x _ (2 ^ 53 - 4) (2 ^ 55) hx hs hn hk hm
      (tiesUpFirstQuarter_finite .f64)
    · rfl
    · exact Nat.pow_pos (by decide)
    · decide
  have hb : MathCov.FP.add x (tiesUpSecondQuarter .f64) = x := by
    apply fp_add_f64_coarse_negative x _ (2 ^ 52 + 2) (2 ^ 54) hx hs hn hk hm
      (tiesUpSecondQuarter_finite .f64)
    · rfl
    · exact Nat.pow_pos (by decide)
    · decide
  have hv : x.toRat.1 =
      (signedMantissa x.signbit (decodedSignificand x) *
        (2 ^ (decodedScale x).toNat : Nat)) * (x.toRat.2 : Int) := by
    rw [toRat_dyadic x hx]
    simp only [dyadicPair, hk, ite_true, Int.natCast_one, Int.mul_one]
  rw [tiesUp_formula, ha, hb]
  have hfloor := roundI_fixed_integral .f64 x _ .RoundDown hx hv
  change MathCov.FP.copysign (MathCov.FP.roundI x .RoundDown) x = x
  rw [hfloor, copysign_self]

private theorem floorLog2Rat_ratio_eq (a b d e : Nat)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hcross : a * e = b * d) :
    Fl.floorLog2Rat a d = Fl.floorLog2Rat b e := by
  have hleft := floorLog2Rat_common_factor a d e ha hd he
  have hright := floorLog2Rat_common_factor b e d hb he hd
  rw [hcross, Nat.mul_comm d e] at hleft
  exact hleft.symm.trans hright

private theorem f64_roundRat_exact_nonzero (n : Int) (d : Nat) (s : Bool) (z : F64)
    (hd : 0 < d) (hz : F64.isfinite z = true)
    (hzn : (F64.toRat z).1 ≠ 0)
    (hcross : n * ((F64.toRat z).2 : Int) = (F64.toRat z).1 * (d : Int)) :
    F64.roundRat n d s = z := by
  have hzd : 0 < (F64.toRat z).2 := f64_finite_denominator_positive z hz
  have hn : n ≠ 0 := by
    intro hzero
    have hprod : (F64.toRat z).1 * (d : Int) ≠ 0 :=
      Int.mul_ne_zero hzn (by omega)
    apply hprod
    simpa only [hzero, Int.zero_mul] using hcross.symm
  have habs : n.natAbs * (F64.toRat z).2 = (F64.toRat z).1.natAbs * d := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hcross
  have hlog := floorLog2Rat_ratio_eq n.natAbs (F64.toRat z).1.natAbs d (F64.toRat z).2
    (Int.natAbs_pos.mpr hn) (Int.natAbs_pos.mpr hzn) hd hzd habs
  have hfinite : (Fl.ofF64 z).isfinite = true := (ofF64_isfinite z).trans hz
  have hlower := finite_nonzero_exponent_lower .f64 (Fl.ofF64 z) hfinite
    (by
      change (Fl.ofF64 z).toRat.1 ≠ 0
      rw [ofF64_toRat]
      exact hzn)
  erw [ofF64_toRat] at hlower
  change (-1074 : Int) ≤ Fl.floorLog2Rat (F64.toRat z).1.natAbs (F64.toRat z).2 at hlower
  have hsource : -1075 ≤ F64.floorLog2Rat n.natAbs d := by
    change -1075 ≤ Fl.floorLog2Rat n.natAbs d
    rw [hlog]
    omega
  apply ofF64_injective
  rw [ofF64_roundRat_above_underflow n d s hd hn hsource]
  rw [roundRat_same_value n (F64.toRat z).1 d (F64.toRat z).2 s hd hzd hcross]
  rw [roundRat_zeroSign_irrelevant (F64.toRat z).1 (F64.toRat z).2
    s (F64.signbit z) hzn]
  have hh := roundRat_toRat .f64 (Fl.ofF64 z) hfinite
  erw [ofF64_toRat, ofF64_signbit] at hh
  exact hh

private theorem f64_add_exact_nonzero (x y z : F64)
    (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (hz : F64.isfinite z = true) (hzn : (F64.toRat z).1 ≠ 0)
    (hcross :
      ((F64.toRat x).1 * ((F64.toRat y).2 : Int) +
          (F64.toRat y).1 * ((F64.toRat x).2 : Int)) * ((F64.toRat z).2 : Int) =
        (F64.toRat z).1 * (((F64.toRat x).2 * (F64.toRat y).2 : Nat) : Int)) :
    F64.add x y = z := by
  simp only [F64.add, f64_finite_not_nan x hx, f64_finite_not_nan y hy,
    f64_finite_not_inf x hx, f64_finite_not_inf y hy, Bool.false_eq_true, ite_false]
  apply f64_roundRat_exact_nonzero _ _ _ z
    (Nat.mul_pos (f64_finite_denominator_positive x hx)
      (f64_finite_denominator_positive y hy)) hz hzn
  exact hcross

private theorem fp_add_exact_wide_nonzero (T : FTy) (x y : FV T) (z : F64)
    (hx : F64.isfinite (MathCov.FP.toD x) = true)
    (hy : F64.isfinite (MathCov.FP.toD y) = true)
    (hz : F64.isfinite z = true) (hzn : (F64.toRat z).1 ≠ 0)
    (hcross :
      ((F64.toRat (MathCov.FP.toD x)).1 * ((F64.toRat (MathCov.FP.toD y)).2 : Int) +
          (F64.toRat (MathCov.FP.toD y)).1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int)) *
            ((F64.toRat z).2 : Int) =
        (F64.toRat z).1 *
          (((F64.toRat (MathCov.FP.toD x)).2 * (F64.toRat (MathCov.FP.toD y)).2 : Nat) : Int)) :
    MathCov.FP.add x y = (MathCov.FP.ofD z : FV T) := by
  unfold MathCov.FP.add
  rw [f64_add_exact_nonzero _ _ z hx hy hz hzn hcross]

private theorem toD_normal_same_value (T : FTy) (x : FV T)
    (hx : x.isfinite = true) (hn : x.expField ≠ 0) :
    (F64.toRat (MathCov.FP.toD x)).1 * (x.toRat.2 : Int) =
      x.toRat.1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int) := by
  rw [(toD_normal_properties T x hx hn).2.2, toRat_dyadic x hx]
  exact dyadicPair_shift_cross x.signbit (decodedSignificand x)
    (52 - T.fmt.sb) (decodedScale x)

private theorem fp_add_roundRat_of_exact_wide (T : FTy) (x y : FV T) (n : Int) (d : Nat)
    (hd : 0 < d) (hn : n ≠ 0)
    (hx : F64.isfinite (MathCov.FP.toD x) = true)
    (hy : F64.isfinite (MathCov.FP.toD y) = true)
    (hwide : (Fl.roundRat n d false : FV .f64).isfinite = true ∧
      (Fl.roundRat n d false : FV .f64).toRat.1 * (d : Int) =
        n * ((Fl.roundRat n d false : FV .f64).toRat.2 : Int))
    (hsum :
      ((F64.toRat (MathCov.FP.toD x)).1 * ((F64.toRat (MathCov.FP.toD y)).2 : Int) +
          (F64.toRat (MathCov.FP.toD y)).1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int)) * (d : Int) =
        n * (((F64.toRat (MathCov.FP.toD x)).2 *
          (F64.toRat (MathCov.FP.toD y)).2 : Nat) : Int)) :
    MathCov.FP.add x y = (Fl.roundRat n d false : FV T) := by
  let w : FV .f64 := Fl.roundRat n d false
  have hwf : w.isfinite = true := hwide.1
  have hwd : 0 < w.toRat.2 := finite_denominator_positive w hwf
  have hwn : w.toRat.1 ≠ 0 := by
    intro hz
    have he := hwide.2
    change w.toRat.1 * (d : Int) = n * (w.toRat.2 : Int) at he
    have hprod := Int.mul_ne_zero hn (show (w.toRat.2 : Int) ≠ 0 by omega)
    apply hprod
    simpa only [hz, Int.zero_mul] using he.symm
  have hcross :
      ((F64.toRat (MathCov.FP.toD x)).1 * ((F64.toRat (MathCov.FP.toD y)).2 : Int) +
          (F64.toRat (MathCov.FP.toD y)).1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int)) *
        (w.toRat.2 : Int) = w.toRat.1 *
          (((F64.toRat (MathCov.FP.toD x)).2 * (F64.toRat (MathCov.FP.toD y)).2 : Nat) : Int) := by
    apply Int.eq_of_mul_eq_mul_right (a := (d : Int)) (by omega)
    calc
      _ = (((F64.toRat (MathCov.FP.toD x)).1 * ((F64.toRat (MathCov.FP.toD y)).2 : Int) +
            (F64.toRat (MathCov.FP.toD y)).1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int)) *
              (d : Int)) * (w.toRat.2 : Int) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = _ := by
        rw [hsum]
        have he := hwide.2
        change w.toRat.1 * (d : Int) = n * (w.toRat.2 : Int) at he
        rw [show n * (((F64.toRat (MathCov.FP.toD x)).2 *
            (F64.toRat (MathCov.FP.toD y)).2 : Nat) : Int) * (w.toRat.2 : Int) =
          (n * (w.toRat.2 : Int)) * (((F64.toRat (MathCov.FP.toD x)).2 *
            (F64.toRat (MathCov.FP.toD y)).2 : Nat) : Int) by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]]
        rw [← he]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [fp_add_exact_wide_nonzero T x y (Fl.toF64 w) hx hy
    ((toF64_isfinite w).trans hwf)
    (by simpa only [toF64_toRat] using hwn)
    (by simpa only [toF64_toRat] using hcross)]
  unfold MathCov.FP.ofD
  rw [ofF64_toF64]
  by_cases hT : T = .f64
  · subst T
    exact convert_same w
  · have hfmt : T.fmt ≠ double := by
      cases T <;> simp_all [FTy.fmt, half, single, double]
    erw [convert_finite_formula .f64 T w hwf hfmt]
    rw [roundRat_zeroSign_irrelevant w.toRat.1 w.toRat.2 w.signbit false hwn]
    exact roundRat_same_value w.toRat.1 n w.toRat.2 d false hwd hd hwide.2

private theorem fp_add_f64_roundRat_formula (x y : FV .f64) (n : Int) (d : Nat)
    (hd : 0 < d) (hn : n ≠ 0) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (he : -1075 ≤ Fl.floorLog2Rat n.natAbs d)
    (hsum : (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)) * (d : Int) =
      n * ((x.toRat.2 * y.toRat.2 : Nat) : Int)) :
    MathCov.FP.add x y = (Fl.roundRat n d false : FV .f64) := by
  let a := x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)
  let b := x.toRat.2 * y.toRat.2
  have hb : 0 < b := Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)
  have ha : a ≠ 0 := by
    intro hz
    have hprod := Int.mul_ne_zero hn (show (b : Int) ≠ 0 by omega)
    apply hprod
    simpa only [a, b, hz, Int.zero_mul] using hsum.symm
  have habs : a.natAbs * d = n.natAbs * b := by
    simpa only [a, b, Int.natAbs_mul, Int.natAbs_natCast] using
      congrArg Int.natAbs hsum
  have hlog := floorLog2Rat_ratio_eq a.natAbs n.natAbs b d
    (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hn) hb hd habs
  have hxf := (toF64_isfinite x).trans hx
  have hyf := (toF64_isfinite y).trans hy
  unfold MathCov.FP.add MathCov.FP.ofD MathCov.FP.toD
  erw [convert_same x, convert_same y]
  simp only [F64.add, f64_finite_not_nan _ hxf, f64_finite_not_nan _ hyf,
    f64_finite_not_inf _ hxf, f64_finite_not_inf _ hyf,
    Bool.false_eq_true, ite_false, toF64_toRat]
  change (Fl.convert (Fl.ofF64 (F64.roundRat a b (F64.signbit (Fl.toF64 x) &&
    F64.signbit (Fl.toF64 y)))) : FV .f64) = _
  rw [ofF64_roundRat_above_underflow a b _ hb ha (by change -1075 ≤ Fl.floorLog2Rat a.natAbs b; omega)]
  rw [roundRat_zeroSign_irrelevant a b _ false ha]
  rw [roundRat_same_value a n b d false hb hd hsum]
  exact convert_same _


private theorem toD_normal_rational_value (T : FTy) (x : FV T) (n : Int) (d : Nat)
    (hx : x.isfinite = true) (hn : x.expField ≠ 0)
    (hv : x.toRat.1 * (d : Int) = n * (x.toRat.2 : Int)) :
    (F64.toRat (MathCov.FP.toD x)).1 * (d : Int) =
      n * ((F64.toRat (MathCov.FP.toD x)).2 : Int) := by
  have hd := finite_denominator_positive x hx
  have hc := toD_normal_same_value T x hx hn
  apply Int.eq_of_mul_eq_mul_right (a := (x.toRat.2 : Int)) (by omega)
  calc
    _ = ((F64.toRat (MathCov.FP.toD x)).1 * (x.toRat.2 : Int)) * (d : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (x.toRat.1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int)) * (d : Int) := by rw [hc]
    _ = (x.toRat.1 * (d : Int)) * ((F64.toRat (MathCov.FP.toD x)).2 : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = _ := by
      rw [hv]
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private theorem floorLog2Rat_power_denominator (a r : Nat) (ha : 0 < a) :
    Fl.floorLog2Rat a (2 ^ r) = (a.log2 : Int) - r := by
  have halow : 2 ^ a.log2 ≤ a := Nat.log2_self_le (by omega)
  unfold Fl.floorLog2Rat
  rw [Nat.log2_two_pow]
  by_cases he : (a.log2 : Int) - r ≥ 0
  · have heq : r + ((a.log2 : Int) - r).toNat = a.log2 := by omega
    have hn : ¬ a < 2 ^ r * 2 ^ ((a.log2 : Int) - r).toNat := by
      rw [← Nat.pow_add, heq]
      omega
    simp only [he, ite_true, hn, ite_false]
  · have heq : a.log2 + (-((a.log2 : Int) - r)).toNat = r := by omega
    have h := Nat.mul_le_mul_right (2 ^ (-((a.log2 : Int) - r)).toNat) halow
    rw [← Nat.pow_add, heq] at h
    have hn : ¬ a * 2 ^ (-((a.log2 : Int) - r)).toNat < 2 ^ r := by omega
    simp only [he, ite_false, hn]

private theorem finite_exponent_normal (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hn : x.toRat.1 ≠ 0)
    (he : 1 - (T.fmt.bias : Int) ≤ Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2) :
    x.expField ≠ 0 := by
  have hparts := dyadicPair_parts x.signbit (decodedSignificand x) (decodedScale x)
  rw [← toRat_dyadic x hf] at hparts
  have hm : 0 < decodedSignificand x := by
    by_cases hz : decodedSignificand x = 0
    · have ha : x.toRat.1.natAbs = 0 := by
        simpa only [hz, Nat.zero_mul] using hparts.1
      have hpos := Int.natAbs_pos.mpr hn
      omega
    · omega
  intro hzero
  have hmhi : decodedSignificand x < 2 ^ T.fmt.sb := by
    simpa only [decodedSignificand, hzero, ite_true, Nat.add_zero, Fl.frac] using
      Nat.mod_lt x.toBits (Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < (2 : Nat)))
  have hu := dyadic_exponent_lt (decodedSignificand x) T.fmt.sb
    (decodedScale x) hm hmhi
  rw [← hparts.1, ← hparts.2] at hu
  simp only [decodedScale, hzero, ite_true] at hu
  omega

private theorem finite_dyadic_value_normal (T : FTy) (x : FV T) (n : Int) (r : Nat)
    (hx : x.isfinite = true) (hn : n ≠ 0)
    (hv : x.toRat.1 * (2 ^ r : Nat) = n * (x.toRat.2 : Int))
    (hlo : 1 - (T.fmt.bias : Int) ≤ (n.natAbs.log2 : Int) - r) :
    x.expField ≠ 0 := by
  have hd := finite_denominator_positive x hx
  have hnnum : x.toRat.1 ≠ 0 := by
    intro hz
    have hprod := Int.mul_ne_zero hn (show (x.toRat.2 : Int) ≠ 0 by omega)
    apply hprod
    simpa only [hz, Int.zero_mul] using hv.symm
  have habs : x.toRat.1.natAbs * 2 ^ r = n.natAbs * x.toRat.2 := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hv
  have he := floorLog2Rat_ratio_eq x.toRat.1.natAbs n.natAbs x.toRat.2 (2 ^ r)
    (Int.natAbs_pos.mpr hnnum) (Int.natAbs_pos.mpr hn) hd (Nat.pow_pos (by decide)) habs
  apply finite_exponent_normal T x hx hnnum
  rw [he, floorLog2Rat_power_denominator n.natAbs r (Int.natAbs_pos.mpr hn)]
  exact hlo

private theorem tiesUpFirstQuarter_value (T : FTy) :
    (tiesUpFirstQuarter T).toRat.1 * (2 ^ (T.fmt.sb + 1) : Nat) =
      (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1) *
        ((tiesUpFirstQuarter T).toRat.2 : Int) := by
  cases T <;> rfl

private theorem tiesUpSecondQuarter_value (T : FTy) :
    (tiesUpSecondQuarter T).toRat.1 * (2 ^ (T.fmt.sb + 1) : Nat) =
      (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1) *
        ((tiesUpSecondQuarter T).toRat.2 : Int) := by
  cases T <;> rfl

private theorem sum_rational_values (a b : Int × Nat) (n m : Int) (d e : Nat)
    (ha : a.1 * (d : Int) = n * (a.2 : Int))
    (hb : b.1 * (e : Int) = m * (b.2 : Int)) :
    (a.1 * (b.2 : Int) + b.1 * (a.2 : Int)) * ((d * e : Nat) : Int) =
      (n * (e : Int) + m * (d : Int)) * ((a.2 * b.2 : Nat) : Int) := by
  calc
    _ = (a.1 * (d : Int)) * (e : Int) * (b.2 : Int) +
        (b.1 * (e : Int)) * (d : Int) * (a.2 : Int) := by
      simp only [Int.add_mul, Int.mul_add, Int.natCast_mul,
        Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = _ := by
      rw [ha, hb]
      simp only [Int.add_mul, Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private theorem firstQuarter_sum_value (T : FTy) (x : FV T) (z : Int)
    (hx : x.isfinite = true) (hz : z ≠ 0)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    ((F64.toRat (MathCov.FP.toD x)).1 *
        ((F64.toRat (MathCov.FP.toD (tiesUpFirstQuarter T))).2 : Int) +
      (F64.toRat (MathCov.FP.toD (tiesUpFirstQuarter T))).1 *
        ((F64.toRat (MathCov.FP.toD x)).2 : Int)) * (2 ^ (T.fmt.sb + 1) : Nat) =
      (z * (2 ^ (T.fmt.sb + 1) : Nat) +
        (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1)) *
      (((F64.toRat (MathCov.FP.toD x)).2 *
        (F64.toRat (MathCov.FP.toD (tiesUpFirstQuarter T))).2 : Nat) : Int) := by
  have hnormal := finite_nonzero_integral_normal T x z hx hz hv
  have hxv := toD_normal_rational_value T x z 1 hx hnormal
    (by simpa only [Int.natCast_one, Int.mul_one] using hv)
  have hyv := toD_normal_rational_value T (tiesUpFirstQuarter T)
    (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1) (2 ^ (T.fmt.sb + 1))
    (tiesUpFirstQuarter_finite T) (tiesUpFirstQuarter_normal T) (tiesUpFirstQuarter_value T)
  have h := sum_rational_values (F64.toRat (MathCov.FP.toD x))
    (F64.toRat (MathCov.FP.toD (tiesUpFirstQuarter T))) z
    (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1) 1 (2 ^ (T.fmt.sb + 1)) hxv hyv
  simpa only [Nat.one_mul, Int.natCast_one, Int.mul_one] using h


private theorem integer_small_shift_bounds (T : FTy) (z A : Int)
    (hz : z ≠ 0) (hzbound : z.natAbs < 2 ^ (T.fmt.sb - 1))
    (hA : 0 ≤ A ∧ 4 * A ≤ 3 * (2 ^ (T.fmt.sb + 1) : Nat)) :
    let n := z * (2 ^ (T.fmt.sb + 1) : Nat) + A
    n ≠ 0 ∧ T.fmt.sb - 1 ≤ n.natAbs.log2 ∧ n.natAbs < 2 ^ (2 * T.fmt.sb + 1) := by
  let D := 2 ^ (T.fmt.sb + 1)
  let n := z * (D : Int) + A
  change n ≠ 0 ∧ T.fmt.sb - 1 ≤ n.natAbs.log2 ∧
    n.natAbs < 2 ^ (2 * T.fmt.sb + 1)
  have hzpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hAn : (A.natAbs : Int) = A := Int.natAbs_of_nonneg hA.1
  have hback := Int.natAbs_add_le n (-A)
  have hbackeq : n + -A = z * (D : Int) := by dsimp only [n]; omega
  rw [hbackeq, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at hback
  have hforward := Int.natAbs_add_le (z * (D : Int)) A
  change n.natAbs ≤ (z * (D : Int)).natAbs + A.natAbs at hforward
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hforward
  have hnlo : 2 ^ (T.fmt.sb - 1) ≤ n.natAbs := by
    cases T <;> simp only [D, FTy.fmt, half, single, double] at * <;> omega
  have hnhi : n.natAbs < 2 ^ (2 * T.fmt.sb + 1) := by
    cases T <;> simp only [D, FTy.fmt, half, single, double] at * <;> omega
  have hnpos : 0 < n.natAbs := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hnlo
  have hnz : n ≠ 0 := Int.natAbs_pos.mp hnpos
  exact ⟨hnz, (Nat.le_log2 (by omega : n.natAbs ≠ 0)).mpr hnlo, hnhi⟩

private theorem fp_add_small_shift_formula (T : FTy) (x y : FV T) (z A : Int)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxn : x.expField ≠ 0) (hyn : y.expField ≠ 0)
    (hz : z ≠ 0) (hzbound : z.natAbs < 2 ^ (T.fmt.sb - 1))
    (hA : 0 ≤ A ∧ 4 * A ≤ 3 * (2 ^ (T.fmt.sb + 1) : Nat))
    (hsum :
      ((F64.toRat (MathCov.FP.toD x)).1 * ((F64.toRat (MathCov.FP.toD y)).2 : Int) +
          (F64.toRat (MathCov.FP.toD y)).1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int)) *
        (2 ^ (T.fmt.sb + 1) : Nat) =
        (z * (2 ^ (T.fmt.sb + 1) : Nat) + A) *
          (((F64.toRat (MathCov.FP.toD x)).2 * (F64.toRat (MathCov.FP.toD y)).2 : Nat) : Int)) :
    MathCov.FP.add x y =
      (Fl.roundRat (z * (2 ^ (T.fmt.sb + 1) : Nat) + A)
        (2 ^ (T.fmt.sb + 1)) false : FV T) := by
  let n := z * (2 ^ (T.fmt.sb + 1) : Nat) + A
  have hb := integer_small_shift_bounds T z A hz hzbound hA
  change n ≠ 0 ∧ T.fmt.sb - 1 ≤ n.natAbs.log2 ∧ n.natAbs < 2 ^ (2 * T.fmt.sb + 1) at hb
  have hloghi : n.natAbs.log2 < 2 * T.fmt.sb + 1 :=
    (Nat.log2_lt (Int.natAbs_ne_zero.mpr hb.1)).mpr hb.2.2
  have hsb : 2 ≤ T.fmt.sb ∧ T.fmt.sb ≤ 52 := by cases T <;> decide
  have hlo : 1 - ((FTy.fmt .f64).bias : Int) ≤
      (n.natAbs.log2 : Int) - (T.fmt.sb + 1) := by
    change (-1022 : Int) ≤ (n.natAbs.log2 : Int) - (T.fmt.sb + 1)
    omega
  have hhi : (n.natAbs.log2 : Int) - (T.fmt.sb + 1) <
      ((FTy.fmt .f64).emax : Int) - (FTy.fmt .f64).bias := by
    change (n.natAbs.log2 : Int) - (T.fmt.sb + 1) < 1024
    omega
  by_cases hT : T = .f64
  · subst T
    apply fp_add_f64_roundRat_formula x y n (2 ^ ((FTy.fmt .f64).sb + 1))
      (Nat.pow_pos (by decide)) hb.1 hx hy
    · rw [floorLog2Rat_power_denominator n.natAbs _ (Int.natAbs_pos.mpr hb.1)]
      omega
    · unfold MathCov.FP.toD at hsum
      erw [convert_same x, convert_same y, toF64_toRat, toF64_toRat] at hsum
      exact hsum
  · have hbits : n.natAbs < 2 ^ ((FTy.fmt .f64).sb + 1) := by
      have hp : 2 * T.fmt.sb + 1 ≤ (FTy.fmt .f64).sb + 1 := by
        cases T <;> simp_all [FTy.fmt, half, single, double]
      exact Nat.lt_of_lt_of_le hb.2.2 (Nat.pow_le_pow_right (by decide) hp)
    have hwide := roundRat_small_dyadic .f64 n (T.fmt.sb + 1) false hb.1 hbits hlo hhi
    exact fp_add_roundRat_of_exact_wide T x y n (2 ^ (T.fmt.sb + 1))
      (Nat.pow_pos (by decide)) hb.1
      (toD_normal_properties T x hx hxn).1 (toD_normal_properties T y hy hyn).1 hwide hsum

private theorem firstQuarter_add_formula (T : FTy) (x : FV T) (z : Int)
    (hx : x.isfinite = true) (hz : z ≠ 0)
    (hzbound : z.natAbs < 2 ^ (T.fmt.sb - 1))
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FP.add x (tiesUpFirstQuarter T) =
      (Fl.roundRat (z * (2 ^ (T.fmt.sb + 1) : Nat) +
        (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1))
        (2 ^ (T.fmt.sb + 1)) false : FV T) := by
  apply fp_add_small_shift_formula T x (tiesUpFirstQuarter T) z
    (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1) hx (tiesUpFirstQuarter_finite T)
    (finite_nonzero_integral_normal T x z hx hz hv) (tiesUpFirstQuarter_normal T)
    hz hzbound
  · cases T <;> decide
  · exact firstQuarter_sum_value T x z hx hz hv


private theorem quarterTarget_properties (T : FTy) (z : Int)
    (hzbound : z.natAbs < 2 ^ (T.fmt.sb - 1)) :
    let q : FV T := Fl.roundRat (4 * z + 1) 4 false
    q.isfinite = true ∧ q.expField ≠ 0 ∧
      q.toRat.1 * 4 = (4 * z + 1) * (q.toRat.2 : Int) := by
  let n := 4 * z + 1
  have hn : n ≠ 0 := by dsimp only [n]; omega
  have htri := Int.natAbs_add_le (4 * z) 1
  simp only [Int.natAbs_mul, show Int.natAbs 4 = 4 from rfl,
    show Int.natAbs 1 = 1 from rfl] at htri
  have hbits : n.natAbs < 2 ^ (T.fmt.sb + 1) := by
    change n.natAbs ≤ 4 * z.natAbs + 1 at htri
    cases T <;> simp only [FTy.fmt, half, single, double] at * <;> omega
  have hlog : n.natAbs.log2 < T.fmt.sb + 1 :=
    (Nat.log2_lt (Int.natAbs_ne_zero.mpr hn)).mpr hbits
  have hlo : 1 - (T.fmt.bias : Int) ≤ (n.natAbs.log2 : Int) - 2 := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] <;> omega
  have hhi : (n.natAbs.log2 : Int) - 2 < (T.fmt.emax : Int) - T.fmt.bias := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias, Fmt.emax] at * <;> omega
  have hp := roundRat_small_dyadic T n 2 false hn hbits hlo hhi
  have hnormal := finite_dyadic_value_normal T (Fl.roundRat n (2 ^ 2) false)
    n 2 hp.1 hn hp.2 hlo
  exact ⟨hp.1, hnormal, hp.2⟩

private theorem halfTarget_properties (T : FTy) (z : Int)
    (hzbound : z.natAbs < 2 ^ (T.fmt.sb - 1)) :
    let q : FV T := Fl.roundRat (2 * z + 1) 2 false
    q.isfinite = true ∧ q.expField ≠ 0 ∧
      q.toRat.1 * 2 = (2 * z + 1) * (q.toRat.2 : Int) := by
  let n := 2 * z + 1
  have hn : n ≠ 0 := by dsimp only [n]; omega
  have htri := Int.natAbs_add_le (2 * z) 1
  simp only [Int.natAbs_mul, show Int.natAbs 2 = 2 from rfl,
    show Int.natAbs 1 = 1 from rfl] at htri
  have hbits : n.natAbs < 2 ^ (T.fmt.sb + 1) := by
    change n.natAbs ≤ 2 * z.natAbs + 1 at htri
    cases T <;> simp only [FTy.fmt, half, single, double] at * <;> omega
  have hlog : n.natAbs.log2 < T.fmt.sb + 1 :=
    (Nat.log2_lt (Int.natAbs_ne_zero.mpr hn)).mpr hbits
  have hlo : 1 - (T.fmt.bias : Int) ≤ (n.natAbs.log2 : Int) - 1 := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] <;> omega
  have hhi : (n.natAbs.log2 : Int) - 1 < (T.fmt.emax : Int) - T.fmt.bias := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias, Fmt.emax] at * <;> omega
  have hp := roundRat_small_dyadic T n 1 false hn hbits hlo hhi
  have hnormal := finite_dyadic_value_normal T (Fl.roundRat n (2 ^ 1) false)
    n 1 hp.1 hn hp.2 hlo
  exact ⟨hp.1, hnormal, hp.2⟩

private theorem secondQuarter_sum_value (T : FTy) (z : Int)
    (hzbound : z.natAbs < 2 ^ (T.fmt.sb - 1)) :
    let q : FV T := Fl.roundRat (4 * z + 1) 4 false
    ((F64.toRat (MathCov.FP.toD q)).1 *
        ((F64.toRat (MathCov.FP.toD (tiesUpSecondQuarter T))).2 : Int) +
      (F64.toRat (MathCov.FP.toD (tiesUpSecondQuarter T))).1 *
        ((F64.toRat (MathCov.FP.toD q)).2 : Int)) * (2 ^ (T.fmt.sb + 1) : Nat) =
      (z * (2 ^ (T.fmt.sb + 1) : Nat) +
        (((2 ^ T.fmt.sb : Nat) : Int) + 1)) *
      (((F64.toRat (MathCov.FP.toD q)).2 *
        (F64.toRat (MathCov.FP.toD (tiesUpSecondQuarter T))).2 : Nat) : Int) := by
  dsimp only
  let q : FV T := Fl.roundRat (4 * z + 1) 4 false
  have hq := quarterTarget_properties T z hzbound
  have hxv := toD_normal_rational_value T q (4 * z + 1) 4 hq.1 hq.2.1 hq.2.2
  have hyv := toD_normal_rational_value T (tiesUpSecondQuarter T)
    (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1) (2 ^ (T.fmt.sb + 1))
    (tiesUpSecondQuarter_finite T) (tiesUpSecondQuarter_normal T) (tiesUpSecondQuarter_value T)
  have h := sum_rational_values (F64.toRat (MathCov.FP.toD q))
    (F64.toRat (MathCov.FP.toD (tiesUpSecondQuarter T))) (4 * z + 1)
    (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1) 4 (2 ^ (T.fmt.sb + 1)) hxv hyv
  have hnum : (4 * z + 1) * (2 ^ (T.fmt.sb + 1) : Nat) +
      (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1) * 4 =
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (((2 ^ T.fmt.sb : Nat) : Int) + 1)) * 4 := by
    cases T <;> simp only [FTy.fmt, half, single, double] <;> omega
  erw [hnum] at h
  apply Int.eq_of_mul_eq_mul_right (a := 4) (by decide)
  simpa only [q, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h

private theorem secondQuarter_add_formula (T : FTy) (z : Int) (hz : z ≠ 0)
    (hzbound : z.natAbs < 2 ^ (T.fmt.sb - 1)) :
    MathCov.FP.add (Fl.roundRat (4 * z + 1) 4 false : FV T) (tiesUpSecondQuarter T) =
      Fl.roundRat (z * (2 ^ (T.fmt.sb + 1) : Nat) +
        (((2 ^ T.fmt.sb : Nat) : Int) + 1)) (2 ^ (T.fmt.sb + 1)) false := by
  have hq := quarterTarget_properties T z hzbound
  apply fp_add_small_shift_formula T _ (tiesUpSecondQuarter T) z
    (((2 ^ T.fmt.sb : Nat) : Int) + 1) hq.1 (tiesUpSecondQuarter_finite T)
    hq.2.1 (tiesUpSecondQuarter_normal T) hz hzbound
  · cases T <;> decide
  · exact secondQuarter_sum_value T z hzbound

private theorem floor_halfTarget (T : FTy) (x : FV T) (z : Int)
    (hx : x.isfinite = true) (hz : z ≠ 0)
    (hzbound : z.natAbs < 2 ^ (T.fmt.sb - 1))
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FP.floor (Fl.roundRat (2 * z + 1) 2 false : FV T) = x := by
  let y : FV T := Fl.roundRat (2 * z + 1) 2 false
  have hp := halfTarget_properties T z hzbound
  have hwf := (toD_normal_properties T y hp.1 hp.2.1).1
  have hwv := toD_normal_rational_value T y (2 * z + 1) 2 hp.1 hp.2.1 hp.2.2
  have hd := f64_finite_denominator_positive (MathCov.FP.toD y) hwf
  have hcell : z * ((F64.toRat (MathCov.FP.toD y)).2 : Int) ≤
        (F64.toRat (MathCov.FP.toD y)).1 ∧
      (F64.toRat (MathCov.FP.toD y)).1 <
        (z + 1) * ((F64.toRat (MathCov.FP.toD y)).2 : Int) := by
    simp only [Int.add_mul, Int.one_mul, Int.mul_assoc] at hwv ⊢
    constructor <;> omega
  exact floor_selects_integral_encoding T y x z hx hz hv hwf hcell


private theorem integer_shift_bounds (T : FTy) (z A : Int) (b : Nat)
    (hz : z ≠ 0) (hzbound : z.natAbs < 2 ^ b)
    (hA : 0 ≤ A ∧ 4 * A ≤ 3 * (2 ^ (T.fmt.sb + 1) : Nat)) :
    let n := z * (2 ^ (T.fmt.sb + 1) : Nat) + A
    n ≠ 0 ∧ T.fmt.sb - 1 ≤ n.natAbs.log2 ∧ n.natAbs < 2 ^ (b + T.fmt.sb + 1) := by
  let D := 2 ^ (T.fmt.sb + 1)
  let n := z * (D : Int) + A
  change n ≠ 0 ∧ T.fmt.sb - 1 ≤ n.natAbs.log2 ∧
    n.natAbs < 2 ^ (b + T.fmt.sb + 1)
  have hzpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hAn : (A.natAbs : Int) = A := Int.natAbs_of_nonneg hA.1
  have hback := Int.natAbs_add_le n (-A)
  have hbackeq : n + -A = z * (D : Int) := by dsimp only [n]; omega
  rw [hbackeq, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at hback
  have hforward := Int.natAbs_add_le (z * (D : Int)) A
  change n.natAbs ≤ (z * (D : Int)).natAbs + A.natAbs at hforward
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hforward
  have hnlo : 2 ^ (T.fmt.sb - 1) ≤ n.natAbs := by
    cases T <;> simp only [D, FTy.fmt, half, single, double] at * <;> omega
  have hnhi : n.natAbs < 2 ^ (b + T.fmt.sb + 1) := by
    rw [Nat.add_assoc b T.fmt.sb 1, Nat.pow_add]
    cases T <;> simp only [D, FTy.fmt, half, single, double] at * <;> omega
  have hnpos : 0 < n.natAbs := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hnlo
  have hnz : n ≠ 0 := Int.natAbs_pos.mp hnpos
  exact ⟨hnz, (Nat.le_log2 (by omega : n.natAbs ≠ 0)).mpr hnlo, hnhi⟩

/-- In the narrow formats the sum is exact in the binary64 working format
under the explicit numerator-bit bound. In binary64 the direct source rounding
formula is used instead. -/
private theorem fp_add_critical_shift_formula (T : FTy) (x y : FV T) (z A : Int) (b : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxn : x.expField ≠ 0) (hyn : y.expField ≠ 0)
    (hz : z ≠ 0) (hzbound : z.natAbs < 2 ^ b) (hb : b ≤ 53)
    (hfit : T ≠ .f64 → b + T.fmt.sb + 1 ≤ 53)
    (hA : 0 ≤ A ∧ 4 * A ≤ 3 * (2 ^ (T.fmt.sb + 1) : Nat))
    (hsum :
      ((F64.toRat (MathCov.FP.toD x)).1 * ((F64.toRat (MathCov.FP.toD y)).2 : Int) +
          (F64.toRat (MathCov.FP.toD y)).1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int)) *
        (2 ^ (T.fmt.sb + 1) : Nat) =
        (z * (2 ^ (T.fmt.sb + 1) : Nat) + A) *
          (((F64.toRat (MathCov.FP.toD x)).2 * (F64.toRat (MathCov.FP.toD y)).2 : Nat) : Int)) :
    MathCov.FP.add x y =
      (Fl.roundRat (z * (2 ^ (T.fmt.sb + 1) : Nat) + A)
        (2 ^ (T.fmt.sb + 1)) false : FV T) := by
  let n := z * (2 ^ (T.fmt.sb + 1) : Nat) + A
  have hc := integer_shift_bounds T z A b hz hzbound hA
  change n ≠ 0 ∧ T.fmt.sb - 1 ≤ n.natAbs.log2 ∧ n.natAbs < 2 ^ (b + T.fmt.sb + 1) at hc
  have hloghi : n.natAbs.log2 < b + T.fmt.sb + 1 :=
    (Nat.log2_lt (Int.natAbs_ne_zero.mpr hc.1)).mpr hc.2.2
  have hsb : 2 ≤ T.fmt.sb ∧ T.fmt.sb ≤ 52 := by cases T <;> decide
  have hlo : 1 - ((FTy.fmt .f64).bias : Int) ≤
      (n.natAbs.log2 : Int) - (T.fmt.sb + 1) := by
    change (-1022 : Int) ≤ (n.natAbs.log2 : Int) - (T.fmt.sb + 1)
    omega
  have hhi : (n.natAbs.log2 : Int) - (T.fmt.sb + 1) <
      ((FTy.fmt .f64).emax : Int) - (FTy.fmt .f64).bias := by
    change (n.natAbs.log2 : Int) - (T.fmt.sb + 1) < 1024
    omega
  by_cases hT : T = .f64
  · subst T
    apply fp_add_f64_roundRat_formula x y n (2 ^ ((FTy.fmt .f64).sb + 1))
      (Nat.pow_pos (by decide)) hc.1 hx hy
    · rw [floorLog2Rat_power_denominator n.natAbs _ (Int.natAbs_pos.mpr hc.1)]
      omega
    · unfold MathCov.FP.toD at hsum
      erw [convert_same x, convert_same y, toF64_toRat, toF64_toRat] at hsum
      exact hsum
  · have hbits : n.natAbs < 2 ^ ((FTy.fmt .f64).sb + 1) :=
      Nat.lt_of_lt_of_le hc.2.2 (Nat.pow_le_pow_right (by decide) (hfit hT))
    have hwide := roundRat_small_dyadic .f64 n (T.fmt.sb + 1) false hc.1 hbits hlo hhi
    exact fp_add_roundRat_of_exact_wide T x y n (2 ^ (T.fmt.sb + 1))
      (Nat.pow_pos (by decide)) hc.1
      (toD_normal_properties T x hx hxn).1 (toD_normal_properties T y hy hyn).1 hwide hsum

private theorem roundRat_signed_dyadic_unit_cell_pack
    (T : FTy) (s : Bool) (a e r n : Nat) (zeroSign : Bool)
    (hr : r < T.fmt.sb) (hre : r ≤ e) (hep : e ≤ T.fmt.sb)
    (halo : 2 ^ e < a) (hahi : a < 2 ^ (e + 1))
    (hnlo : a * 2 ^ (T.fmt.sb + 1 - r) ≤ n + 1)
    (hnhi : n ≤ a * 2 ^ (T.fmt.sb + 1 - r) + 1) :
    (Fl.roundRat (signedMantissa s n) (2 ^ (T.fmt.sb + 1)) zeroSign : FV T) =
      Fl.packRounded s (a * 2 ^ (T.fmt.sb - e))
        ((e : Int) - T.fmt.sb - r) := by
  let p := T.fmt.sb
  let F := 2 ^ (p + 1 - r)
  let S := 2 ^ (p + r - e)
  let D := 2 ^ (p + 1)
  let Q := 2 ^ (p - e)
  let m := a * Q
  let k : Int := (e : Int) - p - r
  change r < p at hr
  change e ≤ p at hep
  change a * F ≤ n + 1 at hnlo
  change n ≤ a * F + 1 at hnhi
  have hF : 2 ≤ F := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (show 1 ≤ p + 1 - r by omega)
    simpa only [Nat.pow_one] using hpow
  have hS : 0 < S := Nat.pow_pos (by decide)
  have hD : 0 < D := Nat.pow_pos (by decide)
  have hFS : F * S = D * Q := by
    dsimp only [F, S, D, Q]
    simp only [← Nat.pow_add]
    congr 1
    omega
  have hscaleLo : (2 ^ e * F) * S = D * 2 ^ p := by
    dsimp only [F, S, D]
    simp only [← Nat.pow_add]
    congr 1
    omega
  have hscaleHi : (2 ^ (e + 1) * F) * S = D * 2 ^ (p + 1) := by
    dsimp only [F, S, D]
    simp only [← Nat.pow_add]
    congr 1
    omega
  have hmD : a * F * S = m * D := by
    rw [Nat.mul_assoc, hFS]
    dsimp only [m]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hl := Nat.mul_le_mul_right F (Nat.succ_le_of_lt halo)
  have hu := Nat.mul_le_mul_right F (Nat.succ_le_of_lt hahi)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hl hu
  have hnLower : 2 ^ e * F ≤ n := by omega
  have hnUpper : n < 2 ^ (e + 1) * F := by omega
  have hnPos : 0 < n := by
    have hbase : 0 < 2 ^ e * F := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    omega
  have hbinlo : D * 2 ^ p ≤ n * S := by
    have h := Nat.mul_le_mul_right S hnLower
    simpa only [hscaleLo] using h
  have hbinhi : n * S < D * 2 ^ (p + 1) := by
    have h := Nat.mul_lt_mul_of_pos_right hnUpper hS
    simpa only [hscaleHi] using h
  have hnearLo : m * D ≤ n * S + S := by
    have h := Nat.mul_le_mul_right S hnlo
    simpa only [hmD, Nat.add_mul, Nat.one_mul] using h
  have hnearHi : n * S ≤ m * D + S := by
    have h := Nat.mul_le_mul_right S hnhi
    simpa only [hmD, Nat.add_mul, Nat.one_mul] using h
  have htwiceS : 2 * S = 2 ^ (p + r - e + 1) := by
    dsimp only [S]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hhalf : 2 * S ≤ D := by
    rw [htwiceS]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk0 : k.toNat = 0 := by dsimp only [k]; omega
  have hkn : (-k).toNat = p + r - e := by dsimp only [k]; omega
  have hpayload : roundedPayload n D k = m := by
    by_cases hstrict : r < e
    · have hless : 2 * S < D := by
        rw [htwiceS]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      apply roundedPayload_strict_cell n D m k hD
      · simp only [hk0, hkn, Nat.pow_zero, Nat.mul_one]
        change 2 * m * D < 2 * (n * S) + D
        simp only [Nat.mul_assoc]
        omega
      · simp only [hk0, hkn, Nat.pow_zero, Nat.mul_one]
        change 2 * (n * S) < (2 * m + 1) * D
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
    · have heq : e = r := by omega
      have hshift : p - e = (p - e - 1) + 1 := by omega
      have hQ : Q = 2 * 2 ^ (p - e - 1) := by
        dsimp only [Q]
        exact (congrArg (fun i => 2 ^ i) hshift).trans
          ((Nat.pow_succ 2 (p - e - 1)).trans (Nat.mul_comm _ _))
      have hmeven : m % 2 = 0 := by
        dsimp only [m]
        rw [hQ]
        simp [Nat.mul_mod]
      apply roundedPayload_even_cell n D m k hD hmeven
      · simp only [hk0, hkn, Nat.pow_zero, Nat.mul_one]
        change 2 * m * D ≤ 2 * (n * S) + D
        simp only [Nat.mul_assoc]
        omega
      · simp only [hk0, hkn, Nat.pow_zero, Nat.mul_one]
        change 2 * (n * S) ≤ (2 * m + 1) * D
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
  have hb : 1 ≤ T.fmt.bias := by cases T <;> decide
  have hmargin : T.fmt.sb + T.fmt.bias < T.fmt.emax := by cases T <;> decide
  have hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k := by
    dsimp only [k, p]
    omega
  have hi : k + T.fmt.bias + T.fmt.sb < T.fmt.emax := by
    dsimp only [k, p]
    omega
  have hna : (signedMantissa s n).natAbs = n := by
    cases s <;> simp [signedMantissa]
  have hns : decide (signedMantissa s n < 0) = s := by
    cases s <;> simp [signedMantissa, hnPos]
  have h := roundRat_normal_cell T (signedMantissa s n) D m k zeroSign hD hk hi
    (by simpa only [hna, hk0, hkn, Nat.pow_zero, Nat.mul_one] using hbinlo)
    (by simpa only [hna, hk0, hkn, Nat.pow_zero, Nat.mul_one] using hbinhi)
    (by simpa only [hna] using hpayload)
  simpa only [hns] using h

private theorem roundRat_signed_dyadic_unit_cell
    (T : FTy) (s : Bool) (a e r n : Nat) (zeroSign : Bool)
    (hr : r < T.fmt.sb) (hre : r ≤ e) (hep : e ≤ T.fmt.sb)
    (halo : 2 ^ e < a) (hahi : a < 2 ^ (e + 1))
    (hnlo : a * 2 ^ (T.fmt.sb + 1 - r) ≤ n + 1)
    (hnhi : n ≤ a * 2 ^ (T.fmt.sb + 1 - r) + 1) :
    (Fl.roundRat (signedMantissa s n) (2 ^ (T.fmt.sb + 1)) zeroSign : FV T) =
      Fl.roundRat (signedMantissa s a) (2 ^ r) zeroSign := by
  have h := roundRat_signed_dyadic_unit_cell_pack T s a e r n zeroSign
    hr hre hep halo hahi hnlo hnhi
  have hcenter := roundRat_signed_dyadic_unit_cell_pack T s a e r
    (a * 2 ^ (T.fmt.sb + 1 - r)) zeroSign hr hre hep halo hahi
    (by omega) (by omega)
  apply h.trans
  apply hcenter.symm.trans
  apply roundRat_same_value
  · exact Nat.pow_pos (by decide)
  · exact Nat.pow_pos (by decide)
  · have hD : 2 ^ (T.fmt.sb + 1 - r) * 2 ^ r = 2 ^ (T.fmt.sb + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [signedMantissa_mul, Int.mul_assoc, ← Int.natCast_mul, hD]

private theorem roundRat_dyadic_unit_error
    (T : FTy) (z w : Int) (e r : Nat) (zeroSign : Bool)
    (hr : r < T.fmt.sb) (hre : r ≤ e) (hep : e ≤ T.fmt.sb)
    (halo : 2 ^ e < z.natAbs) (hahi : z.natAbs < 2 ^ (e + 1))
    (hwlo : z * (2 ^ (T.fmt.sb + 1 - r) : Nat) - 1 ≤ w)
    (hwhi : w ≤ z * (2 ^ (T.fmt.sb + 1 - r) : Nat) + 1) :
    (Fl.roundRat w (2 ^ (T.fmt.sb + 1)) zeroSign : FV T) =
      Fl.roundRat z (2 ^ r) zeroSign := by
  let F := 2 ^ (T.fmt.sb + 1 - r)
  have hF : 2 ≤ F := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (show 1 ≤ T.fmt.sb + 1 - r by omega)
    simpa only [Nat.pow_one] using h
  have ha : 0 < z.natAbs := by
    have hp : 0 < 2 ^ e := Nat.pow_pos (by decide)
    omega
  have hprod : 1 < z.natAbs * F := by
    have h := Nat.mul_le_mul_right F (show 1 ≤ z.natAbs by omega)
    simp only [Nat.one_mul] at h
    omega
  change z * (F : Int) - 1 ≤ w at hwlo
  change w ≤ z * (F : Int) + 1 at hwhi
  have hnear : z.natAbs * F ≤ w.natAbs + 1 ∧
      w.natAbs ≤ z.natAbs * F + 1 ∧ decide (w < 0) = decide (z < 0) := by
    by_cases hz : z < 0
    · have hzabs := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
      have hprodInt : (1 : Int) < ((z.natAbs * F : Nat) : Int) := by omega
      rw [Int.natCast_mul, hzabs, Int.neg_mul] at hprodInt
      have hw : w < 0 := by omega
      have hwabs := Int.ofNat_natAbs_of_nonpos (show w ≤ 0 by omega)
      have hmul : ((z.natAbs * F : Nat) : Int) = -(z * (F : Int)) := by
        rw [Int.natCast_mul, hzabs, Int.neg_mul]
      refine ⟨?_, ?_, by simp only [hz, hw, decide_true]⟩ <;> omega
    · have hzabs := Int.ofNat_natAbs_of_nonneg (show 0 ≤ z by omega)
      have hprodInt : (1 : Int) < ((z.natAbs * F : Nat) : Int) := by omega
      rw [Int.natCast_mul, hzabs] at hprodInt
      have hw : ¬w < 0 := by omega
      have hwabs := Int.ofNat_natAbs_of_nonneg (show 0 ≤ w by omega)
      have hmul : ((z.natAbs * F : Nat) : Int) = z * (F : Int) := by
        rw [Int.natCast_mul, hzabs]
      refine ⟨?_, ?_, by simp only [hz, hw, decide_false]⟩ <;> omega
  have h := roundRat_signed_dyadic_unit_cell T (decide (z < 0))
    z.natAbs e r w.natAbs zeroSign hr hre hep halo hahi hnear.1 hnear.2.1
  rw [← hnear.2.2, signedMantissa_natAbs] at h
  rw [hnear.2.2, signedMantissa_natAbs] at h
  exact h

private theorem roundRat_odd_dyadic_unit_error
    (T : FTy) (z w : Int) (r : Nat) (zeroSign : Bool)
    (hr0 : 0 < r) (hr : r < T.fmt.sb)
    (hodd : z.natAbs % 2 = 1)
    (hlo : 2 ^ r < z.natAbs) (hhi : z.natAbs < 2 ^ (T.fmt.sb + 1))
    (hwlo : z * (2 ^ (T.fmt.sb + 1 - r) : Nat) - 1 ≤ w)
    (hwhi : w ≤ z * (2 ^ (T.fmt.sb + 1 - r) : Nat) + 1) :
    (Fl.roundRat w (2 ^ (T.fmt.sb + 1)) zeroSign : FV T) =
      Fl.roundRat z (2 ^ r) zeroSign := by
  let e := z.natAbs.log2
  have hlow : 2 ^ e ≤ z.natAbs := Nat.log2_self_le (by
    have hp : 0 < 2 ^ r := Nat.pow_pos (by decide)
    omega)
  have hhigh : z.natAbs < 2 ^ (e + 1) := Nat.lt_log2_self
  have hre : r ≤ e := by
    have hpow := Nat.lt_trans hlo hhigh
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp hpow
    omega
  have hep : e ≤ T.fmt.sb := by
    have hpow := Nat.lt_of_le_of_lt hlow hhi
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp hpow
    omega
  have he : 0 < e := by omega
  have hpowEven : (2 ^ e) % 2 = 0 := by
    have heq : e = (e - 1) + 1 := by omega
    rw [heq, Nat.pow_succ]
    simp [Nat.mul_mod]
  have hstrict : 2 ^ e < z.natAbs := by omega
  exact roundRat_dyadic_unit_error T z w e r zeroSign hr hre hep
    hstrict hhigh hwlo hwhi

private theorem roundRat_integer_first_quarter
    (T : FTy) (z : Int) (zeroSign : Bool)
    (hz0 : z ≠ 0) (hzm1 : z ≠ -1)
    (hsize : z.natAbs < 2 ^ (T.fmt.sb - 1)) :
    (Fl.roundRat
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) - 1)
      (2 ^ (T.fmt.sb + 1)) zeroSign : FV T) =
      Fl.roundRat (4 * z + 1) 4 zeroSign := by
  let p := T.fmt.sb
  let F := 2 ^ (p - 1)
  have hp : 2 < p := by cases T <;> decide
  have hpow : 2 ^ (p + 1) = 4 * F := by
    have he : p + 1 = (p - 1) + 2 := by omega
    dsimp only [F]
    rw [he, Nat.pow_add]
    change 2 ^ (p - 1) * 4 = 4 * 2 ^ (p - 1)
    exact Nat.mul_comm _ _
  have hshift : p + 1 - 2 = p - 1 := by omega
  have hodd : (4 * z + 1).natAbs % 2 = 1 := by
    by_cases h : 0 ≤ 4 * z + 1
    · have hv := Int.ofNat_natAbs_of_nonneg h
      omega
    · have hv := Int.ofNat_natAbs_of_nonpos (show 4 * z + 1 ≤ 0 by omega)
      omega
  have hlo : 2 ^ 2 < (4 * z + 1).natAbs := by
    change 4 < (4 * z + 1).natAbs
    by_cases h : 0 ≤ 4 * z + 1
    · have hv := Int.ofNat_natAbs_of_nonneg h
      omega
    · have hv := Int.ofNat_natAbs_of_nonpos (show 4 * z + 1 ≤ 0 by omega)
      omega
  have hhi : (4 * z + 1).natAbs < 2 ^ (T.fmt.sb + 1) := by
    change z.natAbs < F at hsize
    change (4 * z + 1).natAbs < 2 ^ (p + 1)
    rw [hpow]
    by_cases hz : 0 ≤ z
    · have hza := Int.ofNat_natAbs_of_nonneg hz
      have hua := Int.ofNat_natAbs_of_nonneg (show 0 ≤ 4 * z + 1 by omega)
      omega
    · have hza := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
      have hua := Int.ofNat_natAbs_of_nonpos (show 4 * z + 1 ≤ 0 by omega)
      omega
  have hcenter : (4 * z + 1) * (2 ^ (T.fmt.sb + 1 - 2) : Nat) =
      z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) := by
    change (4 * z + 1) * (2 ^ (p + 1 - 2) : Nat) =
      z * (2 ^ (p + 1) : Nat) + (F : Int)
    rw [hshift, hpow]
    change (4 * z + 1) * (F : Int) = z * ((4 * F : Nat) : Int) + F
    simp only [Int.add_mul, Int.one_mul, Int.natCast_mul,
      show ((4 : Nat) : Int) = 4 from rfl, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  apply roundRat_odd_dyadic_unit_error T (4 * z + 1)
    (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) - 1)
    2 zeroSign (by decide) hp hodd hlo hhi
  · simpa only [hcenter] using Int.le_refl
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) - 1)
  · rw [hcenter]
    omega

private theorem roundRat_integer_second_quarter
    (T : FTy) (z : Int) (zeroSign : Bool)
    (hz0 : z ≠ 0) (hzm1 : z ≠ -1)
    (hsize : z.natAbs < 2 ^ (T.fmt.sb - 1)) :
    (Fl.roundRat
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ T.fmt.sb : Nat) + 1)
      (2 ^ (T.fmt.sb + 1)) zeroSign : FV T) =
      Fl.roundRat (2 * z + 1) 2 zeroSign := by
  let p := T.fmt.sb
  have hp : 1 < p := by cases T <;> decide
  have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hshift : p + 1 - 1 = p := by omega
  have hbound : z.natAbs < 2 ^ p :=
    Nat.lt_of_lt_of_le hsize (Nat.pow_le_pow_right (by decide) (by omega))
  have hodd : (2 * z + 1).natAbs % 2 = 1 := by
    by_cases h : 0 ≤ 2 * z + 1
    · have hv := Int.ofNat_natAbs_of_nonneg h
      omega
    · have hv := Int.ofNat_natAbs_of_nonpos (show 2 * z + 1 ≤ 0 by omega)
      omega
  have hlo : 2 ^ 1 < (2 * z + 1).natAbs := by
    change 2 < (2 * z + 1).natAbs
    by_cases h : 0 ≤ 2 * z + 1
    · have hv := Int.ofNat_natAbs_of_nonneg h
      omega
    · have hv := Int.ofNat_natAbs_of_nonpos (show 2 * z + 1 ≤ 0 by omega)
      omega
  have hhi : (2 * z + 1).natAbs < 2 ^ (T.fmt.sb + 1) := by
    change (2 * z + 1).natAbs < 2 ^ (p + 1)
    rw [hpow]
    by_cases hz : 0 ≤ z
    · have hza := Int.ofNat_natAbs_of_nonneg hz
      have hua := Int.ofNat_natAbs_of_nonneg (show 0 ≤ 2 * z + 1 by omega)
      omega
    · have hza := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
      have hua := Int.ofNat_natAbs_of_nonpos (show 2 * z + 1 ≤ 0 by omega)
      omega
  have hcenter : (2 * z + 1) * (2 ^ (T.fmt.sb + 1 - 1) : Nat) =
      z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ T.fmt.sb : Nat) := by
    change (2 * z + 1) * (2 ^ (p + 1 - 1) : Nat) =
      z * (2 ^ (p + 1) : Nat) + (2 ^ p : Nat)
    rw [hshift, hpow]
    simp only [Int.add_mul, Int.one_mul, Int.natCast_mul,
      show ((2 : Nat) : Int) = 2 from rfl, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  apply roundRat_odd_dyadic_unit_error T (2 * z + 1)
    (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ T.fmt.sb : Nat) + 1)
    1 zeroSign (by decide) hp hodd hlo hhi
  · rw [hcenter]
    omega
  · simpa only [hcenter] using Int.le_refl
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ T.fmt.sb : Nat) + 1)


private theorem roundTiesUp_fine_integral_fixed_nonexceptional (T : FTy) (x : FV T) (z : Int)
    (hx : x.isfinite = true) (hz : z ≠ 0) (hm1 : z ≠ -1)
    (hzbound : z.natAbs < 2 ^ (T.fmt.sb - 1))
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  have ha : MathCov.FP.add x (tiesUpFirstQuarter T) =
      (Fl.roundRat (4 * z + 1) 4 false : FV T) := by
    rw [firstQuarter_add_formula T x z hx hz hzbound hv]
    simpa only [Int.add_sub_assoc] using roundRat_integer_first_quarter T z false hz hm1 hzbound
  have hb : MathCov.FP.add (Fl.roundRat (4 * z + 1) 4 false : FV T) (tiesUpSecondQuarter T) =
      (Fl.roundRat (2 * z + 1) 2 false : FV T) := by
    rw [secondQuarter_add_formula T z hz hzbound]
    simpa only [Int.add_assoc] using roundRat_integer_second_quarter T z false hz hm1 hzbound
  rw [tiesUp_formula, ha, hb, floor_halfTarget T x z hx hz hzbound hv, copysign_self]

private def minusOneFirstQuarter : (T : FTy) → FV T
  | .f16 => Fl.ofBits 0xba01
  | .f32 => Fl.ofBits 0xbf400001
  | .f64 => Fl.ofBits 0xbfe8000000000001

private def minusHalf : (T : FTy) → FV T
  | .f16 => Fl.ofBits 0xb800
  | .f32 => Fl.ofBits 0xbf000000
  | .f64 => Fl.ofBits 0xbfe0000000000000

private theorem minusOne_first_add (T : FTy) :
    MathCov.FP.add (MathCov.FP.ofInt T (-1)) (tiesUpFirstQuarter T) = minusOneFirstQuarter T := by
  cases T <;> rfl

private theorem minusOne_second_add (T : FTy) :
    MathCov.FP.add (minusOneFirstQuarter T) (tiesUpSecondQuarter T) = minusHalf T := by
  cases T <;> rfl

private theorem minusHalf_floor (T : FTy) :
    MathCov.FP.floor (minusHalf T) = MathCov.FP.ofInt T (-1) := by
  cases T <;> rfl

private theorem roundTiesUp_minusOne_fixed (T : FTy) :
    MathCov.FloatFuncs.roundM (MathCov.FP.ofInt T (-1)) .NearestTiesUp = MathCov.FP.ofInt T (-1) := by
  rw [tiesUp_formula, minusOne_first_add, minusOne_second_add, minusHalf_floor, copysign_self]

private theorem integral_eq_ofInt (T : FTy) (x : FV T) (z : Int)
    (hx : x.isfinite = true) (hz : z ≠ 0)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) : x = MathCov.FP.ofInt T z := by
  have he := integral_encoding T x z hx hv
  rw [roundRat_zeroSign_irrelevant z 1 x.signbit false hz] at he
  exact he.symm

private theorem roundTiesUp_fine_integral_fixed (T : FTy) (x : FV T) (z : Int)
    (hzero : ∀ (T : FTy) (s : Bool),
      MathCov.FloatFuncs.roundM (Fl.zero s : FV T) .NearestTiesUp = Fl.zero s)
    (hx : x.isfinite = true)
    (hzbound : z.natAbs < 2 ^ (T.fmt.sb - 1))
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  by_cases hz : z = 0
  · have hn : x.toRat.1 = 0 := by simpa only [hz, Int.zero_mul] using hv
    have he := finite_zero_encoding T x hx hn
    rw [he]
    exact hzero T x.signbit
  · by_cases hm1 : z = -1
    · have he := integral_eq_ofInt T x z hx hz hv
      rw [he, hm1]
      exact roundTiesUp_minusOne_fixed T
    · exact roundTiesUp_fine_integral_fixed_nonexceptional T x z hx hz hm1 hzbound hv


private theorem packRounded_carry_power (T : FTy) (s : Bool) (k : Int) :
    (Fl.packRounded s (2 ^ (T.fmt.sb + 1)) k : FV T) =
      Fl.packRounded s (2 ^ T.fmt.sb) (k + 1) := by
  have hp : 0 < 2 ^ T.fmt.sb := Nat.pow_pos (by decide)
  have hp' : 0 < 2 ^ (T.fmt.sb + 1) := Nat.pow_pos (by decide)
  have hsmall : 2 ^ T.fmt.sb < 2 ^ (T.fmt.sb + 1) := by rw [Nat.pow_succ]; omega
  have hdiv : 2 ^ (T.fmt.sb + 1) / 2 = 2 ^ T.fmt.sb := by
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  simp only [Fl.packRounded, beq_iff_eq, show 2 ^ T.fmt.sb ≠ 0 by omega,
    show 2 ^ (T.fmt.sb + 1) ≠ 0 by omega, ite_false, Nat.le_refl,
    ite_true, show ¬2 ^ T.fmt.sb ≥ 2 ^ (T.fmt.sb + 1) by omega, hdiv]

private theorem roundRat_add_small_negative_power (T : FTy) (j a d : Nat)
    (hd : 0 < d) (ha0 : 0 < a) (ha : 2 * a < d)
    (hi : (j : Int) + 1 + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    (Fl.roundRat (-((2 ^ T.fmt.sb * 2 ^ (j + 1) * d - a : Nat) : Int)) d false : FV T) =
      Fl.packRounded true (2 ^ T.fmt.sb) ((j : Int) + 1) := by
  let m := 2 ^ T.fmt.sb
  let q := 2 ^ (T.fmt.sb + 1)
  let D := d * 2 ^ j
  let n := m * 2 ^ (j + 1) * d - a
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hD : 0 < D := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have hDd : d ≤ D := by
    have h := Nat.mul_le_mul_left d (show 1 ≤ 2 ^ j from Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    simpa only [Nat.mul_one] using h
  have hq : q = 2 * m := by dsimp only [q, m]; rw [Nat.pow_succ, Nat.mul_comm]
  have hbase : m * 2 ^ (j + 1) * d = q * D := by
    dsimp only [D]
    rw [Nat.pow_succ, hq]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hmbase : D ≤ m * D := by
    have h := Nat.mul_le_mul_right D hm
    simpa only [Nat.one_mul] using h
  have hna : n + a = q * D := by
    dsimp only [n]
    rw [hbase]
    apply Nat.sub_add_cancel
    have hdouble : q * D = 2 * (m * D) := by rw [hq, Nat.mul_assoc]
    rw [hdouble]
    omega
  have hnpos : 0 < n := by
    have hdouble : q * D = 2 * (m * D) := by rw [hq, Nat.mul_assoc]
    rw [hdouble] at hna
    omega
  have hbinlo : D * m ≤ n := by
    have hdouble : q * D = 2 * (m * D) := by rw [hq]; simp only [Nat.mul_assoc]
    rw [hdouble] at hna
    rw [Nat.mul_comm D m]
    omega
  have hbinhi : n < D * q := by rw [Nat.mul_comm D q]; omega
  have hcelllo : 2 * q * D < 2 * n + D := by
    simp only [Nat.mul_assoc]
    omega
  have hcellhi : 2 * n < (2 * q + 1) * D := by
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ (j : Int) := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] <;> omega
  have hpayload : roundedPayload n d (j : Int) = q := by
    apply roundedPayload_strict_cell _ _ _ _ hd
    · simpa only [Int.toNat_natCast, Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one] using hcelllo
    · simpa only [Int.toNat_natCast, Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one] using hcellhi
  have hsign : decide (-((n : Nat) : Int) < 0) = true := by simp; omega
  have h := roundRat_normal_cell T (-((n : Nat) : Int)) d q j false hd hk (by omega)
  have hnormal : (Fl.roundRat (-((n : Nat) : Int)) d false : FV T) =
      Fl.packRounded true q (j : Int) := by
    simpa only [Int.natAbs_neg, Int.natAbs_natCast, Int.toNat_natCast,
      Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one, hsign] using
      h (by simpa only [D, m, Int.natAbs_neg, Int.natAbs_natCast,
          Int.toNat_natCast, Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one] using hbinlo)
        (by simpa only [D, q, Int.natAbs_neg, Int.natAbs_natCast,
          Int.toNat_natCast, Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one] using hbinhi)
        (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hpayload)
  exact hnormal.trans (packRounded_carry_power T true j)

private theorem fp_add_f64_negative_power (x y : FV .f64) (a d : Nat)
    (hx : x.isfinite = true) (hs : x.signbit = true) (hn : x.expField ≠ 0)
    (hkpos : 0 < decodedScale x) (hm : decodedSignificand x = 2 ^ 52)
    (hy : y.isfinite = true) (hyv : y.toRat = ((a : Int), d))
    (hd : 0 < d) (ha0 : 0 < a) (ha : 2 * a < d) : MathCov.FP.add x y = x := by
  let m := decodedSignificand x
  let k := (decodedScale x).toNat
  have hk : 0 ≤ decodedScale x := by omega
  have hkpositive : 0 < k := by dsimp only [k]; omega
  have hmk : (k : Int) = decodedScale x := Int.toNat_of_nonneg hk
  have hmhi : m < 2 ^ 53 := (decodedSignificand_bounds x).1
  have hemax : x.expField < (FTy.fmt .f64).emax := by
    have he : x.expField < 2 ^ (FTy.fmt .f64).eb := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hne : x.expField ≠ (FTy.fmt .f64).emax := by
      simpa only [Fl.isfinite, bne_iff_ne] using hx
    change x.expField < 2048 at he
    change x.expField < 2047
    change x.expField ≠ 2047 at hne
    omega
  have hi : (k : Int) + (FTy.fmt .f64).bias + (FTy.fmt .f64).sb <
      (FTy.fmt .f64).emax := by
    rw [hmk]
    simp only [decodedScale, hn, ite_false]
    omega
  have hxrat : x.toRat = (-((m * 2 ^ k : Nat) : Int), 1) := by
    rw [toRat_dyadic x hx, hs]
    simp only [dyadicPair, hk, ite_true, signedMantissa, Int.neg_mul]
    change (-((m : Int) * (2 ^ k : Nat)), 1) = _
    simp only [Int.natCast_mul]
  have hxf := (toF64_isfinite x).trans hx
  have hyf := (toF64_isfinite y).trans hy
  have hmx : 2 ≤ m * 2 ^ k := by
    have hm2 : 2 ≤ m := by change m = 2 ^ 52 at hm; omega
    have h := Nat.mul_le_mul_left m (show 1 ≤ 2 ^ k from Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    simp only [Nat.mul_one] at h
    omega
  have hbase : 2 * d ≤ m * 2 ^ k * d := Nat.mul_le_mul_right d hmx
  have hsub : a ≤ m * 2 ^ k * d := by omega
  have hnd : d ≤ m * 2 ^ k * d - a := by omega
  have hnum : -((m * 2 ^ k * d - a : Nat) : Int) ≠ 0 := by omega
  have hlog : -1075 ≤ Fl.floorLog2Rat (m * 2 ^ k * d - a) d := by
    have h := floorLog2Rat_nonnegative _ _ hnd
    omega
  have hsum : -((m * 2 ^ k : Nat) : Int) * (d : Int) + a =
      -((m * 2 ^ k * d - a : Nat) : Int) := by
    rw [Int.ofNat_sub hsub]
    simp only [Int.natCast_mul, Int.neg_mul]
    omega
  unfold MathCov.FP.add MathCov.FP.ofD MathCov.FP.toD
  erw [convert_same x, convert_same y]
  simp only [F64.add, f64_finite_not_nan _ hxf, f64_finite_not_nan _ hyf,
    f64_finite_not_inf _ hxf, f64_finite_not_inf _ hyf,
    Bool.false_eq_true, ite_false, toF64_toRat, hxrat, hyv,
    Nat.one_mul, Int.natCast_one, Int.mul_one, hsum]
  have hbridge := ofF64_roundRat_above_underflow
    (-((m * 2 ^ k * d - a : Nat) : Int)) d
    (F64.signbit (Fl.toF64 x) && F64.signbit (Fl.toF64 y)) hd hnum
    (by change -1075 ≤ Fl.floorLog2Rat _ _; simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hlog)
  rw [hbridge, roundRat_zeroSign_irrelevant _ d _ false hnum]
  have hround : (Fl.roundRat (-((m * 2 ^ k * d - a : Nat) : Int)) d false : FV .f64) =
      Fl.packRounded true m (k : Int) := by
    have hcast : ((k - 1 : Nat) : Int) + 1 = (k : Int) := by omega
    have h := roundRat_add_small_negative_power .f64 (k - 1) a d hd ha0 ha
      (by rw [hcast]; exact hi)
    have hmval : m = 2 ^ 52 := hm
    simpa only [hmval, FTy.fmt, double,
      Nat.sub_add_cancel (Nat.succ_le_of_lt hkpositive), hcast] using h
  rw [hround]
  erw [convert_same (Fl.packRounded true m (k : Int) : FV .f64)]
  rw [hmk, ← hs]
  exact pack_decoded .f64 x hx


private theorem roundTiesUp_f64_negative_power_fixed (x : FV .f64)
    (hx : x.isfinite = true) (hs : x.signbit = true) (hn : x.expField ≠ 0)
    (hk : 0 < decodedScale x) (hm : decodedSignificand x = 2 ^ 52) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  have ha : MathCov.FP.add x (tiesUpFirstQuarter .f64) = x := by
    apply fp_add_f64_negative_power x _ (2 ^ 53 - 4) (2 ^ 55) hx hs hn hk hm
      (tiesUpFirstQuarter_finite .f64)
    · rfl
    · exact Nat.pow_pos (by decide)
    · decide
    · decide
  have hb : MathCov.FP.add x (tiesUpSecondQuarter .f64) = x := by
    apply fp_add_f64_negative_power x _ (2 ^ 52 + 2) (2 ^ 54) hx hs hn hk hm
      (tiesUpSecondQuarter_finite .f64)
    · rfl
    · exact Nat.pow_pos (by decide)
    · decide
    · decide
  have hv : x.toRat.1 =
      (signedMantissa x.signbit (decodedSignificand x) *
        (2 ^ (decodedScale x).toNat : Nat)) * (x.toRat.2 : Int) := by
    rw [toRat_dyadic x hx]
    simp only [dyadicPair, show 0 ≤ decodedScale x by omega, ite_true,
      Int.natCast_one, Int.mul_one]
  rw [tiesUp_formula, ha, hb]
  have hfloor := roundI_fixed_integral .f64 x _ .RoundDown hx hv
  change MathCov.FP.copysign (MathCov.FP.roundI x .RoundDown) x = x
  rw [hfloor, copysign_self]


private theorem floor_half_value (T : FTy) (x y : FV T) (z : Int)
    (hx : x.isfinite = true) (hz : z ≠ 0)
    (hvx : x.toRat.1 = z * (x.toRat.2 : Int))
    (hy : y.isfinite = true) (hyn : y.expField ≠ 0)
    (hvy : y.toRat.1 * 2 = (2 * z + 1) * (y.toRat.2 : Int)) :
    MathCov.FP.floor y = x := by
  have hwf := (toD_normal_properties T y hy hyn).1
  have hwv := toD_normal_rational_value T y (2 * z + 1) 2 hy hyn hvy
  have hd := f64_finite_denominator_positive (MathCov.FP.toD y) hwf
  apply floor_selects_integral_encoding T y x z hx hz hvx hwf
  simp only [Int.add_mul, Int.one_mul, Int.mul_assoc] at hwv ⊢
  constructor <;> omega

private theorem negative_power_zero_round_cell (T : FTy) (a d q : Nat)
    (hd : 0 < d) (ha0 : 0 < a) (ha : 4 * a < 3 * d)
    (hq : q = 2 ^ (T.fmt.sb + 1) ∨ q = 2 ^ (T.fmt.sb + 1) - 1)
    (hcelllo : 2 * q * d < 4 * (2 ^ T.fmt.sb * d - a) + d)
    (hcellhi : 4 * (2 ^ T.fmt.sb * d - a) < (2 * q + 1) * d) :
    (Fl.roundRat (-((2 ^ T.fmt.sb * d - a : Nat) : Int)) d false : FV T) =
      Fl.packRounded true q (-1) := by
  let m := 2 ^ T.fmt.sb
  let n := m * d - a
  have hm : 4 ≤ m := by cases T <;> decide
  have hmd : 4 * d ≤ m * d := Nat.mul_le_mul_right d hm
  have hna : n + a = m * d := Nat.sub_add_cancel (by omega)
  have hnpos : 0 < n := by omega
  have hlo : d * 2 ^ T.fmt.sb ≤ n * 2 := by
    change d * m ≤ n * 2
    rw [Nat.mul_comm d m]
    omega
  have hhi : n * 2 < d * 2 ^ (T.fmt.sb + 1) := by
    rw [Nat.pow_succ]
    change n * 2 < d * (m * 2)
    have he : d * (m * 2) = 2 * (m * d) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [he]
    omega
  have hscale : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ -1 := by
    cases T <;> decide
  have hexp : (-1 : Int) + T.fmt.bias + T.fmt.sb < T.fmt.emax := by
    cases T <;> decide
  have hpayload : roundedPayload n d (-1) = q := by
    apply roundedPayload_strict_cell _ _ _ _ hd
    · simp only [show (-1 : Int).toNat = 0 from rfl,
        show (-(-1 : Int)).toNat = 1 from rfl, Nat.pow_zero, Nat.mul_one, Nat.pow_one]
      change 2 * q * d < 4 * n + d at hcelllo
      omega
    · simp only [show (-1 : Int).toNat = 0 from rfl,
        show (-(-1 : Int)).toNat = 1 from rfl, Nat.pow_zero, Nat.mul_one, Nat.pow_one]
      change 4 * n < (2 * q + 1) * d at hcellhi
      omega
  have hsign : decide (-((n : Nat) : Int) < 0) = true := by simp; omega
  have h := roundRat_normal_cell T (-((n : Nat) : Int)) d q (-1) false hd hscale hexp
  simpa only [Int.natAbs_neg, Int.natAbs_natCast, hsign] using
    h (by simpa using hlo) (by simpa using hhi)
      (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hpayload)

private theorem negative_power_zero_first_cell (T : FTy) (a d : Nat)
    (hd : 0 < d) (ha0 : 0 < a) (ha : 4 * a < d) :
    (Fl.roundRat (-((2 ^ T.fmt.sb * d - a : Nat) : Int)) d false : FV T) =
      Fl.packRounded true (2 ^ T.fmt.sb) 0 := by
  let m := 2 ^ T.fmt.sb
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hmd : d ≤ m * d := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right d hm
  have hna : (m * d - a) + a = m * d := Nat.sub_add_cancel (by omega)
  have hq : 2 ^ (T.fmt.sb + 1) = 2 * m := by dsimp only [m]; rw [Nat.pow_succ, Nat.mul_comm]
  have h := negative_power_zero_round_cell T a d (2 ^ (T.fmt.sb + 1)) hd ha0 (by omega)
    (Or.inl rfl)
    (by rw [hq]; change 2 * (2 * m) * d < 4 * (m * d - a) + d; simp only [Nat.mul_assoc]; omega)
    (by rw [hq]; change 4 * (m * d - a) < (2 * (2 * m) + 1) * d
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega)
  exact h.trans (by simpa using packRounded_carry_power T true (-1))

private theorem negative_power_zero_second_cell (T : FTy) (a d : Nat)
    (hd : 0 < d) (ha0 : 0 < a) (halo : d < 4 * a) (hahi : 4 * a < 3 * d) :
    (Fl.roundRat (-((2 ^ T.fmt.sb * d - a : Nat) : Int)) d false : FV T) =
      Fl.packRounded true (2 ^ (T.fmt.sb + 1) - 1) (-1) := by
  let m := 2 ^ T.fmt.sb
  let q := 2 ^ (T.fmt.sb + 1) - 1
  have hm : 4 ≤ m := by cases T <;> decide
  have hmd : 4 * d ≤ m * d := Nat.mul_le_mul_right d hm
  have hna : (m * d - a) + a = m * d := Nat.sub_add_cancel (by omega)
  have hq : q + 1 = 2 * m := by
    dsimp only [q, m]
    rw [Nat.pow_succ, Nat.sub_add_cancel (by have h := Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < 2); omega)]
    exact Nat.mul_comm _ _
  have hqd : q * d + d = 2 * (m * d) := by
    have h := congrArg (fun t : Nat => t * d) hq
    simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] using h
  apply negative_power_zero_round_cell T a d q hd ha0 hahi (Or.inr rfl)
  · change 2 * q * d < 4 * (m * d - a) + d
    simp only [Nat.mul_assoc]
    omega
  · change 4 * (m * d - a) < (2 * q + 1) * d
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega


private theorem integer_constant_sum_value (T : FTy) (x y : FV T) (z A : Int) (d : Nat)
    (hx : x.isfinite = true) (hxn : x.expField ≠ 0)
    (hvx : x.toRat.1 = z * (x.toRat.2 : Int))
    (hy : y.isfinite = true) (hyn : y.expField ≠ 0)
    (hvy : y.toRat.1 * (d : Int) = A * (y.toRat.2 : Int)) :
    ((F64.toRat (MathCov.FP.toD x)).1 * ((F64.toRat (MathCov.FP.toD y)).2 : Int) +
      (F64.toRat (MathCov.FP.toD y)).1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int)) * (d : Int) =
      (z * (d : Int) + A) *
      (((F64.toRat (MathCov.FP.toD x)).2 * (F64.toRat (MathCov.FP.toD y)).2 : Nat) : Int) := by
  have hxv := toD_normal_rational_value T x z 1 hx hxn
    (by simpa only [Int.natCast_one, Int.mul_one] using hvx)
  have hyv := toD_normal_rational_value T y A d hy hyn hvy
  simpa only [Nat.one_mul, Int.natCast_one, Int.mul_one] using
    sum_rational_values (F64.toRat (MathCov.FP.toD x))
      (F64.toRat (MathCov.FP.toD y)) z A 1 d hxv hyv

private theorem integer_quarter_add_formula (T : FTy) (x : FV T) (z : Int) (b : Nat)
    (hx : x.isfinite = true) (hz : z ≠ 0)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int))
    (hzbound : z.natAbs < 2 ^ b) (hb : b ≤ 53)
    (hfit : T ≠ .f64 → b + T.fmt.sb + 1 ≤ 53) :
    MathCov.FP.add x (tiesUpFirstQuarter T) =
      (Fl.roundRat (z * (2 ^ (T.fmt.sb + 1) : Nat) +
        (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1))
        (2 ^ (T.fmt.sb + 1)) false : FV T) ∧
    MathCov.FP.add x (tiesUpSecondQuarter T) =
      (Fl.roundRat (z * (2 ^ (T.fmt.sb + 1) : Nat) +
        (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1))
        (2 ^ (T.fmt.sb + 1)) false : FV T) := by
  have hxn := finite_nonzero_integral_normal T x z hx hz hv
  constructor
  · apply fp_add_critical_shift_formula T x (tiesUpFirstQuarter T) z
      (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1) b hx (tiesUpFirstQuarter_finite T)
      hxn (tiesUpFirstQuarter_normal T) hz hzbound hb hfit
    · cases T <;> decide
    · exact integer_constant_sum_value T x (tiesUpFirstQuarter T) z _ _ hx hxn hv
        (tiesUpFirstQuarter_finite T) (tiesUpFirstQuarter_normal T) (tiesUpFirstQuarter_value T)
  · apply fp_add_critical_shift_formula T x (tiesUpSecondQuarter T) z
      (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1) b hx (tiesUpSecondQuarter_finite T)
      hxn (tiesUpSecondQuarter_normal T) hz hzbound hb hfit
    · cases T <;> decide
    · exact integer_constant_sum_value T x (tiesUpSecondQuarter T) z _ _ hx hxn hv
        (tiesUpSecondQuarter_finite T) (tiesUpSecondQuarter_normal T) (tiesUpSecondQuarter_value T)

private theorem negative_power_zero_encoding (T : FTy) (x : FV T)
    (hx : x.isfinite = true)
    (hv : x.toRat.1 = -((2 ^ T.fmt.sb : Nat) : Int) * (x.toRat.2 : Int)) :
    (Fl.packRounded true (2 ^ T.fmt.sb) 0 : FV T) = x := by
  have hz : -((2 ^ T.fmt.sb : Nat) : Int) ≠ 0 := by
    have h := Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < 2)
    omega
  have hp := roundRat_normal_dyadic T true (2 ^ T.fmt.sb) 0 (Nat.le_refl _)
    (by have h := Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < 2); rw [Nat.pow_succ]; omega)
    (by cases T <;> decide) (by cases T <;> decide)
  simp only [dyadicPair, show (0 : Int) ≥ 0 by decide, ite_true,
    signedMantissa, show (0 : Int).toNat = 0 from rfl,
    Nat.pow_zero, Int.natCast_one, Int.mul_one] at hp
  have he := integral_encoding T x (-((2 ^ T.fmt.sb : Nat) : Int)) hx hv
  rw [roundRat_zeroSign_irrelevant _ 1 x.signbit true hz] at he
  exact hp.symm.trans he

private theorem roundTiesUp_negative_upper_boundary_fixed (T : FTy) (x : FV T)
    (hx : x.isfinite = true)
    (hv : x.toRat.1 = -((2 ^ T.fmt.sb : Nat) : Int) * (x.toRat.2 : Int)) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  let m := 2 ^ T.fmt.sb
  let z : Int := -(m : Int)
  let d := 2 ^ (T.fmt.sb + 1)
  let a := 2 ^ (T.fmt.sb - 1) - 1
  let b := 2 ^ (T.fmt.sb - 1) + 1
  have hz : z ≠ 0 := by have h := Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < 2); dsimp only [z, m]; omega
  have hsize : z.natAbs < 2 ^ (T.fmt.sb + 1) := by
    simp only [z, Int.natAbs_neg, Int.natAbs_natCast, m]
    have h := Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < 2)
    rw [Nat.pow_succ]
    omega
  have hform := integer_quarter_add_formula T x z (T.fmt.sb + 1) hx hz hv hsize
    (by cases T <;> decide) (by intro h; cases T <;> simp_all [FTy.fmt, half, single, double])
  have hd : 0 < d := Nat.pow_pos (by decide)
  have ha0 : 0 < a := by cases T <;> decide
  have ha : 4 * a < d := by cases T <;> decide
  have hb0 : 0 < b := by cases T <;> decide
  have hb : d < 4 * b ∧ 4 * b < 3 * d := by cases T <;> decide
  have hm : 4 ≤ m := by cases T <;> decide
  have hmd : 4 * d ≤ m * d := Nat.mul_le_mul_right d hm
  have haA : (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1) = (a : Int) := by
    dsimp only [a]
    rw [Int.ofNat_sub (by have h := Nat.pow_pos (n := T.fmt.sb - 1) (by decide : 0 < 2); omega)]
    rfl
  have hbB : (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1) = (b : Int) := by
    dsimp only [b]
    simp only [Int.natCast_add, Int.natCast_one]
  have hnuma : z * (d : Int) + (a : Int) = -((m * d - a : Nat) : Int) := by
    rw [Int.ofNat_sub (by omega : a ≤ m * d)]
    dsimp only [z]
    simp only [Int.natCast_mul, Int.neg_mul]
    omega
  have hnumb : z * (d : Int) + (b : Int) = -((m * d - b : Nat) : Int) := by
    rw [Int.ofNat_sub (by omega : b ≤ m * d)]
    dsimp only [z]
    simp only [Int.natCast_mul, Int.neg_mul]
    omega
  have hfirst : MathCov.FP.add x (tiesUpFirstQuarter T) = x := by
    rw [hform.1, haA]
    change (Fl.roundRat (z * (d : Int) + (a : Int)) d false : FV T) = x
    rw [hnuma, negative_power_zero_first_cell T a d hd ha0 ha]
    exact negative_power_zero_encoding T x hx hv
  let q := 2 ^ (T.fmt.sb + 1) - 1
  let y : FV T := Fl.packRounded true q (-1)
  have hsecond : MathCov.FP.add x (tiesUpSecondQuarter T) = y := by
    rw [hform.2, hbB]
    change (Fl.roundRat (z * (d : Int) + (b : Int)) d false : FV T) = y
    rw [hnumb, negative_power_zero_second_cell T b d hd hb0 hb.1 hb.2]
  have hqlo : 2 ^ T.fmt.sb ≤ q := by
    dsimp only [q]
    have h := Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < 2)
    rw [Nat.pow_succ]
    omega
  have hqhi : q < 2 ^ (T.fmt.sb + 1) := by
    dsimp only [q]
    have h := Nat.pow_pos (n := T.fmt.sb + 1) (by decide : 0 < 2)
    omega
  have hy := normal_pack_properties T true q (-1) hqlo hqhi
    (by cases T <;> decide) (by cases T <;> decide)
  have hqz : -((q : Nat) : Int) = 2 * z + 1 := by
    have he : q + 1 = 2 * m := by
      dsimp only [q, m]
      rw [Nat.pow_succ, Nat.sub_add_cancel (by have h := Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < 2); omega)]
      exact Nat.mul_comm _ _
    dsimp only [z]
    omega
  have hyv : y.toRat.1 * 2 = (2 * z + 1) * (y.toRat.2 : Int) := by
    rw [hy.2.2]
    change -((q : Nat) : Int) * 2 = (2 * z + 1) * 2
    rw [hqz]
  have hn : 2 * z + 1 ≠ 0 := by omega
  have hyn : y.expField ≠ 0 := finite_dyadic_value_normal T y (2 * z + 1) 1 hy.1 hn hyv
    (by cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] <;> omega)
  have hfloor := floor_half_value T x y z hx hz hv hy.1 hyn hyv
  rw [tiesUp_formula, hfirst, hsecond, hfloor, copysign_self]


private theorem integral_encoding_scale (T : FTy) (x : FV T) (z : Int)
    (hx : x.isfinite = true) (hz : z ≠ 0)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    x.expField ≠ 0 ∧ decodedScale x + T.fmt.sb = (z.natAbs.log2 : Int) := by
  have hnormal := finite_nonzero_integral_normal T x z hx hz hv
  have hd := finite_denominator_positive x hx
  have ha := Int.natAbs_pos.mpr hz
  have hlog : Fl.floorLog2Rat x.toRat.1.natAbs x.toRat.2 = (z.natAbs.log2 : Int) := by
    rw [hv, Int.natAbs_mul, Int.natAbs_natCast]
    have h := floorLog2Rat_common_factor z.natAbs 1 x.toRat.2 ha (by decide) hd
    simp only [Nat.one_mul, floorLog2Rat_integer z.natAbs ha] at h
    exact h
  have hmlo : 2 ^ T.fmt.sb ≤ decodedSignificand x := by
    simp only [decodedSignificand, hnormal, ite_false]
    exact Nat.le_add_left _ _
  have hmhi := (decodedSignificand_bounds x).1
  have hmpos : 0 < decodedSignificand x := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hmlo
  have hparts := dyadicPair_parts x.signbit (decodedSignificand x) (decodedScale x)
  rw [← toRat_dyadic x hx] at hparts
  have hlo := dyadic_exponent_ge (decodedSignificand x) T.fmt.sb (decodedScale x) hmlo
  have hhi := dyadic_exponent_lt (decodedSignificand x) (T.fmt.sb + 1) (decodedScale x) hmpos hmhi
  rw [← hparts.1, ← hparts.2, hlog] at hlo hhi
  exact ⟨hnormal, by omega⟩

private theorem integral_encoding_scale_split (T : FTy) (x : FV T) (z : Int)
    (hx : x.isfinite = true) (hz : z ≠ 0)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    z.natAbs < 2 ^ (T.fmt.sb - 1) ∨
      (2 ^ (T.fmt.sb - 1) ≤ z.natAbs ∧ z.natAbs < 2 ^ T.fmt.sb) ∨
      0 ≤ decodedScale x := by
  by_cases hsmall : z.natAbs < 2 ^ (T.fmt.sb - 1)
  · exact Or.inl hsmall
  · by_cases hcritical : z.natAbs < 2 ^ T.fmt.sb
    · exact Or.inr (Or.inl ⟨by omega, hcritical⟩)
    · have hlog : T.fmt.sb ≤ z.natAbs.log2 :=
        (Nat.le_log2 (Int.natAbs_ne_zero.mpr hz)).mpr (by omega)
      have hscale := (integral_encoding_scale T x z hx hz hv).2
      exact Or.inr (Or.inr (by omega))

private theorem roundTiesUp_f64_coarse_fixed (x : FV .f64)
    (hx : x.isfinite = true) (hk : 0 ≤ decodedScale x) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  have hn : x.expField ≠ 0 := by
    intro hz
    change decodedScale (f := FTy.f64.fmt) x ≥ 0 at hk
    rw [decodedScale, if_pos hz] at hk
    change 1 - (1023 : Int) - 52 ≥ 0 at hk
    omega
  cases hs : x.signbit with
  | false => exact roundTiesUp_f64_positive_coarse_fixed x hx hs hn hk
  | true =>
      have hmlo : 2 ^ 52 ≤ decodedSignificand x := by
        simp only [decodedSignificand, hn, ite_false]
        exact Nat.le_add_left _ _
      by_cases hm : decodedSignificand x = 2 ^ 52
      · by_cases hkpos : 0 < decodedScale x
        · exact roundTiesUp_f64_negative_power_fixed x hx hs hn hkpos hm
        · have hkzero : decodedScale x = 0 := by omega
          apply roundTiesUp_negative_upper_boundary_fixed .f64 x hx
          rw [toRat_dyadic x hx, hs, hm, hkzero]
          rfl
      · exact roundTiesUp_f64_negative_coarse_fixed x hx hs hn hk (by omega)

private theorem fp_add_roundRat_wide_formula (T : FTy) (x y : FV T) (n : Int) (d : Nat)
    (hd : 0 < d) (hn : n ≠ 0)
    (hx : F64.isfinite (MathCov.FP.toD x) = true)
    (hy : F64.isfinite (MathCov.FP.toD y) = true)
    (he : -1075 ≤ Fl.floorLog2Rat n.natAbs d)
    (hsum :
      ((F64.toRat (MathCov.FP.toD x)).1 * ((F64.toRat (MathCov.FP.toD y)).2 : Int) +
          (F64.toRat (MathCov.FP.toD y)).1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int)) * (d : Int) =
        n * (((F64.toRat (MathCov.FP.toD x)).2 * (F64.toRat (MathCov.FP.toD y)).2 : Nat) : Int)) :
    MathCov.FP.add x y = (Fl.convert (Fl.roundRat n d false : FV .f64) : FV T) := by
  let a := (F64.toRat (MathCov.FP.toD x)).1 * ((F64.toRat (MathCov.FP.toD y)).2 : Int) +
    (F64.toRat (MathCov.FP.toD y)).1 * ((F64.toRat (MathCov.FP.toD x)).2 : Int)
  let b := (F64.toRat (MathCov.FP.toD x)).2 * (F64.toRat (MathCov.FP.toD y)).2
  have hb : 0 < b := Nat.mul_pos (f64_finite_denominator_positive _ hx)
    (f64_finite_denominator_positive _ hy)
  have ha : a ≠ 0 := by
    intro hz
    have hprod := Int.mul_ne_zero hn (show (b : Int) ≠ 0 by omega)
    apply hprod
    simpa only [a, b, hz, Int.zero_mul] using hsum.symm
  have habs : a.natAbs * d = n.natAbs * b := by
    simpa only [a, b, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hsum
  have hlog := floorLog2Rat_ratio_eq a.natAbs n.natAbs b d
    (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hn) hb hd habs
  unfold MathCov.FP.add MathCov.FP.ofD
  simp only [F64.add, f64_finite_not_nan _ hx, f64_finite_not_nan _ hy,
    f64_finite_not_inf _ hx, f64_finite_not_inf _ hy, Bool.false_eq_true, ite_false]
  change Fl.convert (Fl.ofF64 (F64.roundRat a b
    (F64.signbit (MathCov.FP.toD x) && F64.signbit (MathCov.FP.toD y)))) = _
  rw [ofF64_roundRat_above_underflow a b _ hb ha (by change -1075 ≤ Fl.floorLog2Rat a.natAbs b; omega)]
  rw [roundRat_zeroSign_irrelevant a b _ false ha,
    roundRat_same_value a n b d false hb hd hsum]
  rfl

private theorem roundRat_half_grid_cell (T : FTy) (s : Bool) (n q : Nat)
    (zeroSign : Bool)
    (hqlo : 2 ^ T.fmt.sb ≤ q) (hqhi : q < 2 ^ (T.fmt.sb + 1))
    (hbinlo : 2 ^ (T.fmt.sb + 1) * 2 ^ T.fmt.sb ≤ n * 2)
    (hbinhi : n * 2 < 2 ^ (T.fmt.sb + 1) * 2 ^ (T.fmt.sb + 1))
    (hcelllo : 2 * q * 2 ^ (T.fmt.sb + 1) < 2 * (n * 2) + 2 ^ (T.fmt.sb + 1))
    (hcellhi : 2 * (n * 2) < (2 * q + 1) * 2 ^ (T.fmt.sb + 1)) :
    (Fl.roundRat (signedMantissa s n) (2 ^ (T.fmt.sb + 1)) zeroSign : FV T) =
      Fl.roundRat (signedMantissa s q) 2 zeroSign := by
  have hnpos : 0 < n := by
    have h := Nat.mul_pos (Nat.pow_pos (n := T.fmt.sb + 1) (by decide : 0 < 2))
      (Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < 2))
    omega
  have hqpos : 0 < q := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hqlo
  have hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ -1 := by cases T <;> decide
  have hi : (-1 : Int) + T.fmt.bias + T.fmt.sb < T.fmt.emax := by cases T <;> decide
  have hna : (signedMantissa s n).natAbs = n := by cases s <;> simp [signedMantissa]
  have hns : decide (signedMantissa s n < 0) = s := by
    cases s <;> simp [signedMantissa, hnpos]
  have hpayload : roundedPayload n (2 ^ (T.fmt.sb + 1)) (-1) = q := by
    apply roundedPayload_strict_cell _ _ _ _ (Nat.pow_pos (by decide))
    · simpa using hcelllo
    · simpa using hcellhi
  have hleft := roundRat_normal_cell T (signedMantissa s n) (2 ^ (T.fmt.sb + 1))
    q (-1) zeroSign (Nat.pow_pos (by decide)) hk hi
    (by simpa [hna] using hbinlo) (by simpa [hna] using hbinhi)
    (by simpa only [hna] using hpayload)
  rw [hns] at hleft
  have hq0 : q ≠ 0 := by omega
  have hqnonzero : signedMantissa s q ≠ 0 := by cases s <;> simp [signedMantissa, hq0]
  have hright : (Fl.roundRat (signedMantissa s q) 2 zeroSign : FV T) =
      Fl.packRounded s q (-1) := by
    rw [roundRat_zeroSign_irrelevant _ 2 zeroSign s hqnonzero]
    exact roundRat_normal_dyadic T s q (-1) hqlo hqhi hk hi
  exact hleft.trans hright.symm

private theorem roundRat_critical_first_quarter (T : FTy) (z : Int)
    (hzlo : 2 ^ (T.fmt.sb - 1) ≤ z.natAbs)
    (hzhi : z.natAbs < 2 ^ T.fmt.sb)
    (hboundary : z ≠ -((2 ^ (T.fmt.sb - 1) : Nat) : Int)) :
    (Fl.roundRat
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) - 1)
      (2 ^ (T.fmt.sb + 1)) false : FV T) = Fl.roundRat z 1 false := by
  let w := z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) - 1
  let q := 2 * z
  have hsigns : decide (w < 0) = decide (z < 0) ∧
      decide (q < 0) = decide (z < 0) := by
    by_cases hz : z < 0
    · have hza := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
      have hw : w < 0 := by
        cases T <;> simp only [w, FTy.fmt, half, single, double] at * <;> omega
      have hq : q < 0 := by dsimp only [q]; omega
      simp only [hz, hw, hq, decide_true, and_self]
    · have hza := Int.ofNat_natAbs_of_nonneg (show 0 ≤ z by omega)
      have hw : ¬w < 0 := by
        cases T <;> simp only [w, FTy.fmt, half, single, double] at * <;> omega
      have hq : ¬q < 0 := by dsimp only [q]; omega
      simp only [hz, hw, hq, decide_false, and_self]
  have hb :
      2 ^ T.fmt.sb ≤ q.natAbs ∧ q.natAbs < 2 ^ (T.fmt.sb + 1) ∧
      2 ^ (T.fmt.sb + 1) * 2 ^ T.fmt.sb ≤ w.natAbs * 2 ∧
      w.natAbs * 2 < 2 ^ (T.fmt.sb + 1) * 2 ^ (T.fmt.sb + 1) ∧
      2 * q.natAbs * 2 ^ (T.fmt.sb + 1) <
        2 * (w.natAbs * 2) + 2 ^ (T.fmt.sb + 1) ∧
      2 * (w.natAbs * 2) < (2 * q.natAbs + 1) * 2 ^ (T.fmt.sb + 1) := by
    by_cases hz : z < 0
    · have hza := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
      have hw : w < 0 := by
        cases T <;> simp only [w, FTy.fmt, half, single, double] at * <;> omega
      have hq : q < 0 := by dsimp only [q]; omega
      have hwa := Int.ofNat_natAbs_of_nonpos (show w ≤ 0 by omega)
      have hqa := Int.ofNat_natAbs_of_nonpos (show q ≤ 0 by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        cases T <;> simp only [w, q, FTy.fmt, half, single, double] at * <;> omega
    · have hza := Int.ofNat_natAbs_of_nonneg (show 0 ≤ z by omega)
      have hw : 0 ≤ w := by
        cases T <;> simp only [w, FTy.fmt, half, single, double] at * <;> omega
      have hq : 0 ≤ q := by dsimp only [q]; omega
      have hwa := Int.ofNat_natAbs_of_nonneg hw
      have hqa := Int.ofNat_natAbs_of_nonneg hq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        cases T <;> simp only [w, q, FTy.fmt, half, single, double] at * <;> omega
  have hwrepr : signedMantissa (decide (z < 0)) w.natAbs = w := by
    rw [← hsigns.1]
    exact signedMantissa_natAbs w
  have hqrepr : signedMantissa (decide (z < 0)) q.natAbs = q := by
    rw [← hsigns.2]
    exact signedMantissa_natAbs q
  have h := roundRat_half_grid_cell T (decide (z < 0)) w.natAbs q.natAbs false
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  rw [hwrepr, hqrepr] at h
  apply h.trans
  apply roundRat_same_value
  · decide
  · decide
  · dsimp only [q]
    simp only [Int.natCast_one, show ((2 : Nat) : Int) = 2 from rfl,
      Int.mul_one, Int.one_mul, Int.mul_comm]

private theorem roundRat_critical_second_quarter (T : FTy) (z : Int)
    (hzlo : 2 ^ (T.fmt.sb - 1) ≤ z.natAbs)
    (hzhi : z.natAbs < 2 ^ T.fmt.sb)
    (hboundary : z ≠ -((2 ^ (T.fmt.sb - 1) : Nat) : Int)) :
    (Fl.roundRat
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) + 1)
      (2 ^ (T.fmt.sb + 1)) false : FV T) =
      Fl.roundRat (2 * z + 1) 2 false := by
  let w := z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) + 1
  let q := 2 * z + 1
  have hsigns : decide (w < 0) = decide (z < 0) ∧
      decide (q < 0) = decide (z < 0) := by
    by_cases hz : z < 0
    · have hza := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
      have hw : w < 0 := by
        cases T <;> simp only [w, FTy.fmt, half, single, double] at * <;> omega
      have hq : q < 0 := by dsimp only [q]; omega
      simp only [hz, hw, hq, decide_true, and_self]
    · have hza := Int.ofNat_natAbs_of_nonneg (show 0 ≤ z by omega)
      have hzpos : 0 < z := by
        have hpow := Nat.pow_pos (n := T.fmt.sb - 1) (by decide : 0 < 2)
        omega
      have hw : ¬w < 0 := by
        cases T <;> simp only [w, FTy.fmt, half, single, double] at * <;> omega
      have hq : ¬q < 0 := by dsimp only [q]; omega
      simp only [hz, hw, hq, decide_false, and_self]
  have hb :
      2 ^ T.fmt.sb ≤ q.natAbs ∧ q.natAbs < 2 ^ (T.fmt.sb + 1) ∧
      2 ^ (T.fmt.sb + 1) * 2 ^ T.fmt.sb ≤ w.natAbs * 2 ∧
      w.natAbs * 2 < 2 ^ (T.fmt.sb + 1) * 2 ^ (T.fmt.sb + 1) ∧
      2 * q.natAbs * 2 ^ (T.fmt.sb + 1) <
        2 * (w.natAbs * 2) + 2 ^ (T.fmt.sb + 1) ∧
      2 * (w.natAbs * 2) < (2 * q.natAbs + 1) * 2 ^ (T.fmt.sb + 1) := by
    by_cases hz : z < 0
    · have hza := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
      have hw : w < 0 := by
        cases T <;> simp only [w, FTy.fmt, half, single, double] at * <;> omega
      have hq : q < 0 := by dsimp only [q]; omega
      have hwa := Int.ofNat_natAbs_of_nonpos (show w ≤ 0 by omega)
      have hqa := Int.ofNat_natAbs_of_nonpos (show q ≤ 0 by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        cases T <;> simp only [w, q, FTy.fmt, half, single, double] at * <;> omega
    · have hza := Int.ofNat_natAbs_of_nonneg (show 0 ≤ z by omega)
      have hw : 0 ≤ w := by
        cases T <;> simp only [w, FTy.fmt, half, single, double] at * <;> omega
      have hq : 0 ≤ q := by dsimp only [q]; omega
      have hwa := Int.ofNat_natAbs_of_nonneg hw
      have hqa := Int.ofNat_natAbs_of_nonneg hq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        cases T <;> simp only [w, q, FTy.fmt, half, single, double] at * <;> omega
  have hwrepr : signedMantissa (decide (z < 0)) w.natAbs = w := by
    rw [← hsigns.1]
    exact signedMantissa_natAbs w
  have hqrepr : signedMantissa (decide (z < 0)) q.natAbs = q := by
    rw [← hsigns.2]
    exact signedMantissa_natAbs q
  have h := roundRat_half_grid_cell T (decide (z < 0)) w.natAbs q.natAbs false
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  simpa only [hwrepr, hqrepr] using h

private theorem fp_add_integer_critical_formula (T : FTy) (x y : FV T) (z A : Int)
    (hx : x.isfinite = true) (hz : z ≠ 0) (hzbound : z.natAbs < 2 ^ T.fmt.sb)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int))
    (hy : y.isfinite = true) (hyn : y.expField ≠ 0)
    (hyv : y.toRat.1 * (2 ^ (T.fmt.sb + 1) : Nat) = A * (y.toRat.2 : Int))
    (hA : 0 ≤ A ∧ 4 * A ≤ 3 * (2 ^ (T.fmt.sb + 1) : Nat)) :
    MathCov.FP.add x y =
      (Fl.roundRat (z * (2 ^ (T.fmt.sb + 1) : Nat) + A)
        (2 ^ (T.fmt.sb + 1)) false : FV T) := by
  have hxn := finite_nonzero_integral_normal T x z hx hz hv
  apply fp_add_critical_shift_formula T x y z A T.fmt.sb hx hy hxn hyn hz hzbound
  · cases T <;> decide
  · intro hT
    cases T <;> simp_all [FTy.fmt, half, single, double]
  · exact hA
  · have hxv := toD_normal_rational_value T x z 1 hx hxn
      (by simpa only [Int.natCast_one, Int.mul_one] using hv)
    have hyv' := toD_normal_rational_value T y A (2 ^ (T.fmt.sb + 1)) hy hyn hyv
    have h := sum_rational_values (F64.toRat (MathCov.FP.toD x))
      (F64.toRat (MathCov.FP.toD y)) z A 1 (2 ^ (T.fmt.sb + 1)) hxv hyv'
    simpa only [Nat.one_mul, Int.natCast_one, Int.mul_one] using h

private theorem critical_halfTarget_properties (T : FTy) (z : Int)
    (hzbound : z.natAbs < 2 ^ T.fmt.sb) :
    let q : FV T := Fl.roundRat (2 * z + 1) 2 false
    q.isfinite = true ∧ q.expField ≠ 0 ∧
      q.toRat.1 * 2 = (2 * z + 1) * (q.toRat.2 : Int) := by
  let n := 2 * z + 1
  have hn : n ≠ 0 := by dsimp only [n]; omega
  have htri := Int.natAbs_add_le (2 * z) 1
  simp only [Int.natAbs_mul, show Int.natAbs 2 = 2 from rfl,
    show Int.natAbs 1 = 1 from rfl] at htri
  have hbits : n.natAbs < 2 ^ (T.fmt.sb + 1) := by
    change n.natAbs ≤ 2 * z.natAbs + 1 at htri
    rw [Nat.pow_succ]
    omega
  have hlog : n.natAbs.log2 < T.fmt.sb + 1 :=
    (Nat.log2_lt (Int.natAbs_ne_zero.mpr hn)).mpr hbits
  have hlo : 1 - (T.fmt.bias : Int) ≤ (n.natAbs.log2 : Int) - 1 := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] <;> omega
  have hhi : (n.natAbs.log2 : Int) - 1 < (T.fmt.emax : Int) - T.fmt.bias := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias, Fmt.emax] at * <;> omega
  have hp := roundRat_small_dyadic T n 1 false hn hbits hlo hhi
  have hnormal := finite_dyadic_value_normal T (Fl.roundRat n (2 ^ 1) false)
    n 1 hp.1 hn hp.2 hlo
  exact ⟨hp.1, hnormal, hp.2⟩

private theorem roundTiesUp_critical_integral_fixed_nonboundary
    (T : FTy) (x : FV T) (z : Int)
    (hx : x.isfinite = true)
    (hzlo : 2 ^ (T.fmt.sb - 1) ≤ z.natAbs)
    (hzhi : z.natAbs < 2 ^ T.fmt.sb)
    (hboundary : z ≠ -((2 ^ (T.fmt.sb - 1) : Nat) : Int))
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  have hz : z ≠ 0 := by
    have hp := Nat.pow_pos (n := T.fmt.sb - 1) (by decide : 0 < 2)
    intro hzero
    simp only [hzero, Int.natAbs_zero] at hzlo
    omega
  have ha : MathCov.FP.add x (tiesUpFirstQuarter T) = x := by
    rw [fp_add_integer_critical_formula T x (tiesUpFirstQuarter T) z
      (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1) hx hz hzhi hv
      (tiesUpFirstQuarter_finite T) (tiesUpFirstQuarter_normal T)
      (tiesUpFirstQuarter_value T) (by cases T <;> decide)]
    have hc := roundRat_critical_first_quarter T z hzlo hzhi hboundary
    have he := integral_encoding T x z hx hv
    rw [roundRat_zeroSign_irrelevant z 1 x.signbit false hz] at he
    simpa only [Int.add_sub_assoc] using hc.trans he
  have hb : MathCov.FP.add x (tiesUpSecondQuarter T) =
      (Fl.roundRat (2 * z + 1) 2 false : FV T) := by
    rw [fp_add_integer_critical_formula T x (tiesUpSecondQuarter T) z
      (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1) hx hz hzhi hv
      (tiesUpSecondQuarter_finite T) (tiesUpSecondQuarter_normal T)
      (tiesUpSecondQuarter_value T) (by cases T <;> decide)]
    simpa only [Int.add_assoc] using roundRat_critical_second_quarter T z hzlo hzhi hboundary
  have hp := critical_halfTarget_properties T z hzhi
  have hfloor := floor_half_value T x (Fl.roundRat (2 * z + 1) 2 false) z
    hx hz hv hp.1 hp.2.1 hp.2.2
  rw [tiesUp_formula, ha, hb, hfloor, copysign_self]

private theorem lowerBoundary_dyadic_bounds (T : FTy) (z : Int)
    (hz : z = -((2 ^ (T.fmt.sb - 1) : Nat) : Int)) :
    z ≠ 0 ∧ z.natAbs < 2 ^ T.fmt.sb ∧
      (4 * z + 1).natAbs % 2 = 1 ∧ 4 < (4 * z + 1).natAbs ∧
      (4 * z + 1).natAbs < 2 ^ (T.fmt.sb + 1) ∧
      (2 * z + 1).natAbs % 2 = 1 ∧ 2 < (2 * z + 1).natAbs ∧
      (2 * z + 1).natAbs < 2 ^ (T.fmt.sb + 1) := by
  have hneg : z < 0 := by
    have hp := Nat.pow_pos (n := T.fmt.sb - 1) (by decide : 0 < 2)
    omega
  have hu : 4 * z + 1 ≤ 0 := by omega
  have hv : 2 * z + 1 ≤ 0 := by omega
  have hza := Int.ofNat_natAbs_of_nonpos (show z ≤ 0 by omega)
  have hua := Int.ofNat_natAbs_of_nonpos hu
  have hva := Int.ofNat_natAbs_of_nonpos hv
  refine ⟨by omega, ?_, by omega, ?_, ?_, by omega, ?_, ?_⟩ <;>
    cases T <;> simp only [FTy.fmt, half, single, double] at * <;> omega

private theorem roundRat_lowerBoundary_first_quarter (T : FTy) (z : Int)
    (hz : z = -((2 ^ (T.fmt.sb - 1) : Nat) : Int)) :
    (Fl.roundRat
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) - 1)
      (2 ^ (T.fmt.sb + 1)) false : FV T) =
      Fl.roundRat (4 * z + 1) 4 false := by
  have h := lowerBoundary_dyadic_bounds T z hz
  have hcenter : (4 * z + 1) * (2 ^ (T.fmt.sb + 1 - 2) : Nat) =
      z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) := by
    cases T <;> simp only [FTy.fmt, half, single, double] <;> omega
  apply roundRat_odd_dyadic_unit_error T (4 * z + 1)
    (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) - 1)
    2 false (by decide) (by cases T <;> decide) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  · simpa only [hcenter] using Int.le_refl
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ (T.fmt.sb - 1) : Nat) - 1)
  · rw [hcenter]
    omega

private theorem roundRat_lowerBoundary_second_quarter (T : FTy) (z : Int)
    (hz : z = -((2 ^ (T.fmt.sb - 1) : Nat) : Int)) :
    (Fl.roundRat
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ T.fmt.sb : Nat) + 1)
      (2 ^ (T.fmt.sb + 1)) false : FV T) =
      Fl.roundRat (2 * z + 1) 2 false := by
  have h := lowerBoundary_dyadic_bounds T z hz
  have hcenter : (2 * z + 1) * (2 ^ (T.fmt.sb + 1 - 1) : Nat) =
      z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ T.fmt.sb : Nat) := by
    cases T <;> simp only [FTy.fmt, half, single, double] <;> omega
  apply roundRat_odd_dyadic_unit_error T (2 * z + 1)
    (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ T.fmt.sb : Nat) + 1)
    1 false (by decide) (by cases T <;> decide)
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  · rw [hcenter]
    omega
  · simpa only [hcenter] using Int.le_refl
      (z * (2 ^ (T.fmt.sb + 1) : Nat) + (2 ^ T.fmt.sb : Nat) + 1)

private theorem lowerBoundary_quarterTarget_properties (T : FTy) (z : Int)
    (hz : z = -((2 ^ (T.fmt.sb - 1) : Nat) : Int)) :
    let q : FV T := Fl.roundRat (4 * z + 1) 4 false
    q.isfinite = true ∧ q.expField ≠ 0 ∧
      q.toRat.1 * 4 = (4 * z + 1) * (q.toRat.2 : Int) := by
  let n := 4 * z + 1
  have hb := lowerBoundary_dyadic_bounds T z hz
  have hn : n ≠ 0 := by dsimp only [n]; omega
  have hbits : n.natAbs < 2 ^ (T.fmt.sb + 1) := hb.2.2.2.2.1
  have hlog : n.natAbs.log2 < T.fmt.sb + 1 :=
    (Nat.log2_lt (Int.natAbs_ne_zero.mpr hn)).mpr hbits
  have hlo : 1 - (T.fmt.bias : Int) ≤ (n.natAbs.log2 : Int) - 2 := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] <;> omega
  have hhi : (n.natAbs.log2 : Int) - 2 < (T.fmt.emax : Int) - T.fmt.bias := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias, Fmt.emax] at * <;> omega
  have hp := roundRat_small_dyadic T n 2 false hn hbits hlo hhi
  have hnormal := finite_dyadic_value_normal T (Fl.roundRat n (2 ^ 2) false)
    n 2 hp.1 hn hp.2 hlo
  exact ⟨hp.1, hnormal, hp.2⟩

private theorem roundTiesUp_critical_lower_boundary_fixed
    (T : FTy) (x : FV T) (z : Int) (hx : x.isfinite = true)
    (hz : z = -((2 ^ (T.fmt.sb - 1) : Nat) : Int))
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  have hb := lowerBoundary_dyadic_bounds T z hz
  have ha : MathCov.FP.add x (tiesUpFirstQuarter T) =
      (Fl.roundRat (4 * z + 1) 4 false : FV T) := by
    rw [fp_add_integer_critical_formula T x (tiesUpFirstQuarter T) z
      (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1) hx hb.1 hb.2.1 hv
      (tiesUpFirstQuarter_finite T) (tiesUpFirstQuarter_normal T)
      (tiesUpFirstQuarter_value T) (by cases T <;> decide)]
    simpa only [Int.add_sub_assoc] using roundRat_lowerBoundary_first_quarter T z hz
  let q : FV T := Fl.roundRat (4 * z + 1) 4 false
  have hq := lowerBoundary_quarterTarget_properties T z hz
  have hsecond : MathCov.FP.add q (tiesUpSecondQuarter T) =
      (Fl.roundRat (2 * z + 1) 2 false : FV T) := by
    have hsum :
        ((F64.toRat (MathCov.FP.toD q)).1 *
            ((F64.toRat (MathCov.FP.toD (tiesUpSecondQuarter T))).2 : Int) +
          (F64.toRat (MathCov.FP.toD (tiesUpSecondQuarter T))).1 *
            ((F64.toRat (MathCov.FP.toD q)).2 : Int)) * (2 ^ (T.fmt.sb + 1) : Nat) =
          (z * (2 ^ (T.fmt.sb + 1) : Nat) + (((2 ^ T.fmt.sb : Nat) : Int) + 1)) *
            (((F64.toRat (MathCov.FP.toD q)).2 *
              (F64.toRat (MathCov.FP.toD (tiesUpSecondQuarter T))).2 : Nat) : Int) := by
      have hxv := toD_normal_rational_value T q (4 * z + 1) 4 hq.1 hq.2.1 hq.2.2
      have hyv := toD_normal_rational_value T (tiesUpSecondQuarter T)
        (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1) (2 ^ (T.fmt.sb + 1))
        (tiesUpSecondQuarter_finite T) (tiesUpSecondQuarter_normal T) (tiesUpSecondQuarter_value T)
      have h := sum_rational_values (F64.toRat (MathCov.FP.toD q))
        (F64.toRat (MathCov.FP.toD (tiesUpSecondQuarter T))) (4 * z + 1)
        (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1) 4 (2 ^ (T.fmt.sb + 1)) hxv hyv
      have hnum : (4 * z + 1) * (2 ^ (T.fmt.sb + 1) : Nat) +
          (((2 ^ (T.fmt.sb - 1) : Nat) : Int) + 1) * 4 =
          (z * (2 ^ (T.fmt.sb + 1) : Nat) + (((2 ^ T.fmt.sb : Nat) : Int) + 1)) * 4 := by
        cases T <;> simp only [FTy.fmt, half, single, double] <;> omega
      erw [hnum] at h
      apply Int.eq_of_mul_eq_mul_right (a := 4) (by decide)
      simpa only [Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
        Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
    rw [fp_add_critical_shift_formula T q (tiesUpSecondQuarter T) z
      (((2 ^ T.fmt.sb : Nat) : Int) + 1) T.fmt.sb hq.1 (tiesUpSecondQuarter_finite T)
      hq.2.1 (tiesUpSecondQuarter_normal T) hb.1 hb.2.1
      (by cases T <;> decide)
      (by intro hT; cases T <;> simp_all [FTy.fmt, half, single, double])
      (by cases T <;> decide) hsum]
    simpa only [Int.add_assoc] using roundRat_lowerBoundary_second_quarter T z hz
  have hp := critical_halfTarget_properties T z hb.2.1
  have hfloor := floor_half_value T x (Fl.roundRat (2 * z + 1) 2 false) z
    hx hb.1 hv hp.1 hp.2.1 hp.2.2
  rw [tiesUp_formula, ha, hsecond, hfloor, copysign_self]

private theorem roundTiesUp_critical_integral_fixed
    (T : FTy) (x : FV T) (z : Int) (hx : x.isfinite = true)
    (hzlo : 2 ^ (T.fmt.sb - 1) ≤ z.natAbs)
    (hzhi : z.natAbs < 2 ^ T.fmt.sb)
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  by_cases hboundary : z = -((2 ^ (T.fmt.sb - 1) : Nat) : Int)
  · exact roundTiesUp_critical_lower_boundary_fixed T x z hx hboundary hv
  · exact roundTiesUp_critical_integral_fixed_nonboundary T x z hx hzlo hzhi hboundary hv


private theorem roundTiesUp_f64_integral_fixed (x : FV .f64) (z : Int)
    (hzero : ∀ (T : FTy) (s : Bool),
      MathCov.FloatFuncs.roundM (Fl.zero s : FV T) .NearestTiesUp = Fl.zero s)
    (hx : x.isfinite = true) (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  by_cases hz : z = 0
  · apply roundTiesUp_fine_integral_fixed .f64 x z hzero hx
    · simp only [hz, Int.natAbs_zero]
      exact Nat.pow_pos (by decide)
    · exact hv
  · rcases integral_encoding_scale_split .f64 x z hx hz hv with hsmall | hcritical | hcoarse
    · exact roundTiesUp_fine_integral_fixed .f64 x z hzero hx hsmall hv
    · exact roundTiesUp_critical_integral_fixed .f64 x z hx hcritical.1 hcritical.2 hv
    · exact roundTiesUp_f64_coarse_fixed x hx hcoarse

private theorem coarse_exact_add_fixed (T : FTy) (x y : FV T) (a : Nat)
    (hx : x.isfinite = true) (hk : 0 ≤ decodedScale x)
    (hfit : (decodedScale x).toNat + 2 * T.fmt.sb + 2 ≤ 53)
    (hboundary : x.signbit = true → decodedSignificand x = 2 ^ T.fmt.sb → 0 < decodedScale x)
    (hy : y.isfinite = true) (hyn : y.expField ≠ 0)
    (hyv : y.toRat.1 * (2 ^ (T.fmt.sb + 1) : Nat) = (a : Int) * (y.toRat.2 : Int))
    (ha0 : 0 < a) (ha : 2 * a < 2 ^ (T.fmt.sb + 1)) :
    MathCov.FP.add x y = x := by
  let m := decodedSignificand x
  let k := (decodedScale x).toNat
  let d := 2 ^ (T.fmt.sb + 1)
  let z := signedMantissa x.signbit m * (2 ^ k : Nat)
  let b := T.fmt.sb + k + 1
  have hkn : (k : Int) = decodedScale x := Int.toNat_of_nonneg hk
  have hxn : x.expField ≠ 0 := by
    intro hz
    simp only [decodedScale, hz, ite_true] at hk
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] at hk <;> omega
  have hmlo : 2 ^ T.fmt.sb ≤ m := by
    simp only [m, decodedSignificand, hxn, ite_false]
    exact Nat.le_add_left _ _
  have hmhi : m < 2 ^ (T.fmt.sb + 1) := (decodedSignificand_bounds x).1
  have hmpos : 0 < m := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hmlo
  have hzabs : z.natAbs = m * 2 ^ k := by
    dsimp only [z]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    cases x.signbit <;> simp [signedMantissa]
  have hz : z ≠ 0 := by
    have h : 0 < z.natAbs := by rw [hzabs]; exact Nat.mul_pos hmpos (Nat.pow_pos (by decide))
    exact Int.natAbs_pos.mp h
  have hzbound : z.natAbs < 2 ^ b := by
    rw [hzabs]
    have h := Nat.mul_lt_mul_of_pos_right hmhi (Nat.pow_pos (n := k) (by decide : 0 < 2))
    have he : T.fmt.sb + 1 + k = b := by dsimp only [b]; omega
    simpa only [← Nat.pow_add, he] using h
  have hv : x.toRat.1 = z * (x.toRat.2 : Int) := by
    rw [toRat_dyadic x hx]
    simp only [dyadicPair, hk, ite_true, Int.natCast_one, Int.mul_one]
    rfl
  have hb : b ≤ 53 := by dsimp only [b, k] at *; omega
  have hfit' : T ≠ .f64 → b + T.fmt.sb + 1 ≤ 53 := by
    intro _
    dsimp only [b, k] at *
    omega
  have hA : 0 ≤ (a : Int) ∧ 4 * (a : Int) ≤ 3 * (d : Int) := by
    have hpow : d = 2 * 2 ^ T.fmt.sb := by dsimp only [d]; rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hsum := integer_constant_sum_value T x y z a d hx hxn hv hy hyn hyv
  have hformula := fp_add_critical_shift_formula T x y z a b hx hy hxn hyn hz hzbound hb hfit' hA hsum
  have hd : 0 < d := Nat.pow_pos (by decide)
  have hemax : x.expField < T.fmt.emax := by
    have he : x.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hne : x.expField ≠ T.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hx
    have hp : 0 < 2 ^ T.fmt.eb := Nat.pow_pos (by decide)
    unfold Fmt.emax at *
    omega
  have hi : (k : Int) + T.fmt.bias + T.fmt.sb < T.fmt.emax := by
    rw [hkn]
    simp only [decodedScale, hxn, ite_false]
    omega
  rw [hformula]
  cases hs : x.signbit with
  | false =>
      have hzval : z = ((m * 2 ^ k : Nat) : Int) := by
        simp only [z, hs, signedMantissa, Bool.false_eq_true, ite_false, Int.natCast_mul]
      rw [hzval]
      simp only [← Int.natCast_mul, ← Int.natCast_add]
      rw [roundRat_add_small_coarse_positive T m k a d hd ha hmlo hmhi hi]
      rw [hkn, ← hs]
      exact pack_decoded T x hx
  | true =>
      have hzval : z = -((m * 2 ^ k : Nat) : Int) := by
        simp only [z, hs, signedMantissa, ite_true, Int.neg_mul, Int.natCast_mul]
      have hmd : d ≤ m * 2 ^ k * d := by
        have hmp : 1 ≤ m * 2 ^ k := Nat.succ_le_of_lt (Nat.mul_pos hmpos (Nat.pow_pos (by decide)))
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right d hmp
      have hnum : z * (d : Int) + (a : Int) = -((m * 2 ^ k * d - a : Nat) : Int) := by
        rw [hzval, Int.ofNat_sub (by omega : a ≤ m * 2 ^ k * d)]
        simp only [Int.natCast_mul, Int.neg_mul]
        omega
      change (Fl.roundRat (z * (d : Int) + (a : Int)) d false : FV T) = x
      rw [hnum]
      by_cases hm : m = 2 ^ T.fmt.sb
      · have hkpositive : 0 < k := by
          have h := hboundary hs hm
          dsimp only [k]
          omega
        have hcast : ((k - 1 : Nat) : Int) + 1 = (k : Int) := by omega
        have hr := roundRat_add_small_negative_power T (k - 1) a d hd ha0 ha
          (by rw [hcast]; exact hi)
        have hround : (Fl.roundRat (-((m * 2 ^ k * d - a : Nat) : Int)) d false : FV T) =
            Fl.packRounded true m (k : Int) := by
          simpa only [hm, Nat.sub_add_cancel (Nat.succ_le_of_lt hkpositive), hcast] using hr
        rw [hround, hkn, ← hs]
        exact pack_decoded T x hx
      · rw [roundRat_add_small_coarse_negative T m k a d hd ha (by omega) hmhi hi,
          hkn, ← hs]
        exact pack_decoded T x hx

private theorem roundTiesUp_coarse_exact_fixed (T : FTy) (x : FV T)
    (hx : x.isfinite = true) (hk : 0 ≤ decodedScale x)
    (hfit : (decodedScale x).toNat + 2 * T.fmt.sb + 2 ≤ 53) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  by_cases hboundary : x.signbit = true ∧ decodedSignificand x = 2 ^ T.fmt.sb ∧ decodedScale x = 0
  · apply roundTiesUp_negative_upper_boundary_fixed T x hx
    rw [toRat_dyadic x hx, hboundary.1, hboundary.2.1, hboundary.2.2]
    rfl
  · have haway : x.signbit = true → decodedSignificand x = 2 ^ T.fmt.sb → 0 < decodedScale x := by
      intro hs hm
      by_cases hz : decodedScale x = 0
      · exact False.elim (hboundary ⟨hs, hm, hz⟩)
      · omega
    have haA : (((2 ^ (T.fmt.sb - 1) : Nat) : Int) - 1) =
        ((2 ^ (T.fmt.sb - 1) - 1 : Nat) : Int) := by
      rw [Int.ofNat_sub (by have h := Nat.pow_pos (n := T.fmt.sb - 1) (by decide : 0 < 2); omega)]
      rfl
    have hfirst := coarse_exact_add_fixed T x (tiesUpFirstQuarter T) (2 ^ (T.fmt.sb - 1) - 1)
      hx hk hfit haway (tiesUpFirstQuarter_finite T) (tiesUpFirstQuarter_normal T)
      (by rw [← haA]; exact tiesUpFirstQuarter_value T)
      (by cases T <;> decide) (by cases T <;> decide)
    have hsecond := coarse_exact_add_fixed T x (tiesUpSecondQuarter T) (2 ^ (T.fmt.sb - 1) + 1)
      hx hk hfit haway (tiesUpSecondQuarter_finite T) (tiesUpSecondQuarter_normal T)
      (by simpa only [Int.natCast_add, Int.natCast_one] using tiesUpSecondQuarter_value T)
      (by cases T <;> decide) (by cases T <;> decide)
    have hv : x.toRat.1 =
        (signedMantissa x.signbit (decodedSignificand x) *
          (2 ^ (decodedScale x).toNat : Nat)) * (x.toRat.2 : Int) := by
      rw [toRat_dyadic x hx]
      simp only [dyadicPair, hk, ite_true, Int.natCast_one, Int.mul_one]
    rw [tiesUp_formula, hfirst, hsecond]
    have hfloor := roundI_fixed_integral T x _ .RoundDown hx hv
    change MathCov.FP.copysign (MathCov.FP.roundI x .RoundDown) x = x
    rw [hfloor, copysign_self]


private theorem roundTiesUp_f16_coarse_fixed (x : FV .f16)
    (hx : x.isfinite = true) (hk : 0 ≤ decodedScale x) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  have hscale := (decodedScale_bounds .f16 x hx).2
  change decodedScale x + 15 + 10 < 31 at hscale
  apply roundTiesUp_coarse_exact_fixed .f16 x hx hk
  change (decodedScale x).toNat + 2 * 10 + 2 ≤ 53
  omega

private theorem roundTiesUp_f16_integral_fixed (x : FV .f16) (z : Int)
    (hzero : ∀ (T : FTy) (s : Bool),
      MathCov.FloatFuncs.roundM (Fl.zero s : FV T) .NearestTiesUp = Fl.zero s)
    (hx : x.isfinite = true) (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  by_cases hz : z = 0
  · apply roundTiesUp_fine_integral_fixed .f16 x z hzero hx
    · simp only [hz, Int.natAbs_zero]
      exact Nat.pow_pos (by decide)
    · exact hv
  · rcases integral_encoding_scale_split .f16 x z hx hz hv with hsmall | hcritical | hcoarse
    · exact roundTiesUp_fine_integral_fixed .f16 x z hzero hx hsmall hv
    · exact roundTiesUp_critical_integral_fixed .f16 x z hx hcritical.1 hcritical.2 hv
    · exact roundTiesUp_f16_coarse_fixed x hx hcoarse

private theorem roundTiesUp_f32_low_coarse_fixed (x : FV .f32)
    (hx : x.isfinite = true) (hk : 0 ≤ decodedScale x) (hhi : decodedScale x ≤ 5) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  apply roundTiesUp_coarse_exact_fixed .f32 x hx hk
  change (decodedScale x).toNat + 2 * 23 + 2 ≤ 53
  omega

private theorem roundTiesUp_idempotent_of_integral_fixed (T : FTy)
    (hfixed : ∀ (y : FV T) (z : Int), y.isfinite = true →
      y.toRat.1 = z * (y.toRat.2 : Int) → MathCov.FloatFuncs.roundM y .NearestTiesUp = y)
    (x : FV T) (hx : x.isfinite = true) :
    MathCov.FloatFuncs.roundM (MathCov.FloatFuncs.roundM x .NearestTiesUp) .NearestTiesUp =
      MathCov.FloatFuncs.roundM x .NearestTiesUp := by
  have hp := roundTiesUp_integral_result T x (finite_not_nan x hx)
  cases hf : (MathCov.FloatFuncs.roundM x .NearestTiesUp).isfinite with
  | true =>
      obtain ⟨z, hv⟩ := hp.2 hf
      exact hfixed _ z hf hv
  | false =>
      have he := nonfinite_not_nan_encoding T _ hf hp.1
      rw [he]
      exact roundTiesUp_inf_fixed T _

private theorem toD_subnormal_finite_small (T : FTy) (x : FV T)
    (hx : x.isfinite = true) (he : x.expField = 0) :
    F64.isfinite (MathCov.FP.toD x) = true ∧
      (F64.toRat (MathCov.FP.toD x)).1.natAbs < (F64.toRat (MathCov.FP.toD x)).2 := by
  let m := x.frac
  let k := 1 - (T.fmt.bias : Int) - T.fmt.sb
  let r := (-k).toNat
  let n := signedMantissa x.signbit m
  have hk : k < 0 := by cases T <;> decide
  have hr : r = T.fmt.bias + T.fmt.sb - 1 := by
    dsimp only [r, k]
    have hb : 1 ≤ T.fmt.bias := by cases T <;> decide
    omega
  have hm : m < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hrepr : x.toRat = (n, 2 ^ r) := by
    rw [toRat_dyadic x hx]
    simp only [decodedSignificand, decodedScale, he, ite_true, Nat.add_zero]
    change dyadicPair x.signbit m k = (n, 2 ^ r)
    simp only [dyadicPair, show ¬k ≥ 0 by omega, ite_false]
    rfl
  have hnabs : n.natAbs = m := by
    unfold n signedMantissa
    split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hpr : T.fmt.sb ≤ r := by
    have hb : 1 ≤ T.fmt.bias := by cases T <;> decide
    omega
  have hmd : m < 2 ^ r := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hpr)
  by_cases hmzero : m = 0
  · have hnzero : x.toRat.1 = 0 := by rw [hrepr]; cases x.signbit <;> simp [n, signedMantissa, hmzero]
    have hzero := finite_zero_encoding T x hx hnzero
    rw [hzero, toD_zero]
    have hf : F64.isfinite (F64.zero x.signbit) = true := by cases x.signbit <;> rfl
    refine ⟨hf, ?_⟩
    rw [f64_zero_numerator, Int.natAbs_zero]
    exact f64_finite_denominator_positive _ hf
  · have hn : n ≠ 0 := by
      have hpos : 0 < n.natAbs := by rw [hnabs]; omega
      exact Int.natAbs_pos.mp hpos
    by_cases hT : T = .f64
    · subst T
      have hf := (toF64_isfinite x).trans hx
      unfold MathCov.FP.toD
      erw [convert_same x]
      refine ⟨hf, ?_⟩
      erw [toF64_toRat, hrepr]
      change n.natAbs < 2 ^ r
      rw [hnabs]
      exact hmd
    · have hfmt : (FTy.fmt .f64) ≠ T.fmt := by
        cases T <;> simp_all [FTy.fmt, half, single, double]
      have hbits : n.natAbs < 2 ^ ((FTy.fmt .f64).sb + 1) := by
        rw [hnabs]
        have hsb : T.fmt.sb ≤ 52 := by cases T <;> decide
        exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by change T.fmt.sb ≤ 53; omega))
      have hlog : n.natAbs.log2 < T.fmt.sb := (Nat.log2_lt (Int.natAbs_ne_zero.mpr hn)).mpr (by simpa only [hnabs] using hm)
      have hlo : 1 - ((FTy.fmt .f64).bias : Int) ≤ (n.natAbs.log2 : Int) - r := by
        change (-1022 : Int) ≤ (n.natAbs.log2 : Int) - r
        have hrsmall : r ≤ 149 := by
          rw [hr]
          cases T <;> simp_all [FTy.fmt, half, single, double, Fmt.bias]
        omega
      have hhi : (n.natAbs.log2 : Int) - r < ((FTy.fmt .f64).emax : Int) - (FTy.fmt .f64).bias := by
        change (n.natAbs.log2 : Int) - r < 1024
        have hsb : T.fmt.sb ≤ 52 := by cases T <;> decide
        omega
      have hw := roundRat_small_dyadic .f64 n r x.signbit hn hbits hlo hhi
      have hconvert : (Fl.convert x : FV .f64) = Fl.roundRat n (2 ^ r) x.signbit := by
        rw [convert_finite_formula T .f64 x hx hfmt, hrepr]
      have hwd := finite_denominator_positive (Fl.roundRat n (2 ^ r) x.signbit : FV .f64) hw.1
      have habs : (Fl.roundRat n (2 ^ r) x.signbit : FV .f64).toRat.1.natAbs * 2 ^ r =
          m * (Fl.roundRat n (2 ^ r) x.signbit : FV .f64).toRat.2 := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast, hnabs] using congrArg Int.natAbs hw.2
      have hsmall : (Fl.roundRat n (2 ^ r) x.signbit : FV .f64).toRat.1.natAbs <
          (Fl.roundRat n (2 ^ r) x.signbit : FV .f64).toRat.2 := by
        have h := Nat.mul_lt_mul_of_pos_right hmd hwd
        rw [← habs] at h
        have h' : (Fl.roundRat n (2 ^ r) x.signbit : FV .f64).toRat.1.natAbs * 2 ^ r <
            (Fl.roundRat n (2 ^ r) x.signbit : FV .f64).toRat.2 * 2 ^ r := by
          simpa only [Nat.mul_comm] using h
        exact Nat.lt_of_mul_lt_mul_right h'
      unfold MathCov.FP.toD
      erw [hconvert]
      refine ⟨(toF64_isfinite _).trans hw.1, ?_⟩
      erw [toF64_toRat]
      exact hsmall

private theorem trunc_finite_subnormal (T : FTy) (x : FV T)
    (hx : x.isfinite = true) (he : x.expField = 0) :
    (MathCov.FP.trunc x).isfinite = true := by
  have hw := toD_subnormal_finite_small T x hx he
  unfold MathCov.FP.trunc MathCov.FP.roundI
  rw [round_formula _ .RoundToZero (by decide), roundFormula_toZero_image _ hw.1,
    Nat.div_eq_of_lt hw.2]
  change (MathCov.FP.ofD (F64.zero (F64.signbit (MathCov.FP.toD x))) : FV T).isfinite = true
  rw [ofD_zero]
  exact zero_finite T _

private theorem trunc_finite (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    (MathCov.FP.trunc x).isfinite = true := by
  by_cases he : x.expField = 0
  · exact trunc_finite_subnormal T x hx he
  · exact trunc_finite_normal T x hx he

private theorem roundTiesAway_integral_result_all_finite (T : FTy) (x : FV T)
    (hf : x.isfinite = true) :
    IntegralResult T (MathCov.FloatFuncs.roundM x .NearestTiesAway) := by
  have hn := finite_not_nan x hf
  have hy : IntegralResult T (MathCov.FP.trunc x) :=
    roundI_integral_result T x .RoundToZero hn (by decide)
  have hyf := trunc_finite T x hf
  simp only [MathCov.FloatFuncs.roundM]
  split
  · exact hy
  · apply roundI_integral_result T _ .RoundToZero
    · exact fp_sub_integral_finite_right_not_nan T _ _ (fp_mul_two_not_nan T x hn) hyf hy
    · decide

private theorem roundTiesAway_idempotent_all_finite (T : FTy) (x : FV T)
    (hf : x.isfinite = true) :
    MathCov.FloatFuncs.roundM (MathCov.FloatFuncs.roundM x .NearestTiesAway)
      .NearestTiesAway = MathCov.FloatFuncs.roundM x .NearestTiesAway :=
  roundM_fixed_integral_result_except_tiesUp T _ .NearestTiesAway
    (roundTiesAway_integral_result_all_finite T x hf) (by decide)

private theorem roundM_idempotent_finite_of_tiesUp_fixed (T : FTy)
    (hfixed : ∀ (y : FV T) (z : Int), y.isfinite = true →
      y.toRat.1 = z * (y.toRat.2 : Int) → MathCov.FloatFuncs.roundM y .NearestTiesUp = y)
    (x : FV T) (mode : FloatFuncs.Mode) (hx : x.isfinite = true) :
    MathCov.FloatFuncs.roundM (MathCov.FloatFuncs.roundM x mode) mode = MathCov.FloatFuncs.roundM x mode := by
  cases mode with
  | Nearest => exact roundM_five_idempotent T x .Nearest (finite_not_nan x hx) (by decide) (by decide)
  | ToZero => exact roundM_five_idempotent T x .ToZero (finite_not_nan x hx) (by decide) (by decide)
  | Down => exact roundM_five_idempotent T x .Down (finite_not_nan x hx) (by decide) (by decide)
  | Up => exact roundM_five_idempotent T x .Up (finite_not_nan x hx) (by decide) (by decide)
  | FromZero => exact roundM_five_idempotent T x .FromZero (finite_not_nan x hx) (by decide) (by decide)
  | NearestTiesAway => exact roundTiesAway_idempotent_all_finite T x hx
  | NearestTiesUp => exact roundTiesUp_idempotent_of_integral_fixed T hfixed x hx

private theorem roundQuotient_nested_strict_cell
    (a d scale target : Nat) (hd : 0 < d) (hscale : 0 < scale)
    (hlo : 2 * target * scale * d + d < 2 * a + scale * d)
    (hhi : 2 * a + d < (2 * target + 1) * scale * d) :
    Fl.roundQuotient (Fl.roundQuotient a d) scale = target := by
  have hinner := roundQuotient_half_error a d hd
  apply roundQuotient_strict_cell (Fl.roundQuotient a d) scale target hscale
  · by_cases h : 2 * target * scale < 2 * Fl.roundQuotient a d + scale
    · exact h
    · have hle : 2 * Fl.roundQuotient a d + scale ≤ 2 * target * scale := by omega
      have hm := Nat.mul_le_mul_right d hle
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul] at hinner hlo hm
      omega
  · by_cases h : 2 * Fl.roundQuotient a d < (2 * target + 1) * scale
    · exact h
    · have hle : (2 * target + 1) * scale ≤ 2 * Fl.roundQuotient a d := by omega
      have hm := Nat.mul_le_mul_right d hle
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul] at hinner hhi hm
      omega

/-- A positive perturbation of a coarse-grid centre needs only the upper
margin test. No particular power of two is evaluated. -/
private theorem roundQuotient_nested_positive_offset
    (target scale d offset : Nat) (hd : 0 < d) (hscale : 1 < scale)
    (hoffset : 2 * offset + d < scale * d) :
    Fl.roundQuotient
      (Fl.roundQuotient (target * scale * d + offset) d) scale = target := by
  have hgap : d < scale * d := by
    have h := Nat.mul_lt_mul_of_pos_right hscale hd
    simpa only [Nat.one_mul] using h
  apply roundQuotient_nested_strict_cell _ d scale target hd (by omega)
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega

/-- The corresponding inward perturbation is expressed as an exact natural
subtraction equation, preventing truncated subtraction from changing the cell. -/
private theorem roundQuotient_nested_negative_offset
    (target scale d offset numerator : Nat) (hd : 0 < d) (hscale : 1 < scale)
    (hnumerator : numerator + offset = target * scale * d)
    (hoffset : 2 * offset + d < scale * d) :
    Fl.roundQuotient (Fl.roundQuotient numerator d) scale = target := by
  have hgap : d < scale * d := by
    have h := Nat.mul_lt_mul_of_pos_right hscale hd
    simpa only [Nat.one_mul] using h
  have htwice : 2 * numerator + 2 * offset = 2 * target * scale * d := by
    have h := congrArg (fun n : Nat => 2 * n) hnumerator
    simpa only [Nat.mul_add, Nat.mul_assoc] using h
  apply roundQuotient_nested_strict_cell numerator d scale target hd (by omega)
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at htwice ⊢
    omega
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at htwice ⊢
    omega

/-- Normal binary64 payloads with a fractional binary64 spacing can be
narrowed to an integral-spacing format by one explicit quotient. The exponent
alignment is a symbolic equality; no significand is enumerated. -/
private theorem convert_f64_fractional_pack_to_coarse
    (T : FTy) (s : Bool) (q u k : Nat) (hT : T ≠ .f64)
    (hu : 0 < u) (hscale : u + k + T.fmt.sb = 52)
    (hqlo : 2 ^ 52 ≤ q) (hqhi : q < 2 ^ 53)
    (hi : (k : Int) + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    (Fl.convert (Fl.packRounded s q (-(u : Int)) : FV .f64) : FV T) =
      Fl.packRounded s (Fl.roundQuotient q (2 ^ (u + k))) (k : Int) := by
  have hfmt : T.fmt ≠ (FTy.fmt .f64) := by
    cases T with
    | f16 => decide
    | f32 => decide
    | f64 => exact False.elim (hT rfl)
  have hwide := normal_pack_properties .f64 s q (-(u : Int)) hqlo hqhi
    (by change (-1074 : Int) ≤ -(u : Int); omega)
    (by change -(u : Int) + 1023 + 52 < 2047; omega)
  rw [convert_finite_formula .f64 T _ hwide.1 hfmt, hwide.2.1, hwide.2.2]
  have huneg : ¬ -(u : Int) ≥ 0 := by omega
  simp only [dyadicPair, huneg, ite_false, Int.neg_neg, Int.toNat_natCast]
  have habs : (signedMantissa s q).natAbs = q := by
    cases s <;> simp [signedMantissa]
  have hqpos : 0 < q := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hqlo
  have hsign : decide (signedMantissa s q < 0) = s := by
    cases s <;> simp [signedMantissa] <;> omega
  have hlowpower : (2 ^ u * 2 ^ k) * 2 ^ T.fmt.sb = (2 ^ 52 : Nat) := by
    rw [← Nat.pow_add, ← Nat.pow_add, hscale]
  have hhighpower : (2 ^ u * 2 ^ k) * 2 ^ (T.fmt.sb + 1) = (2 ^ 53 : Nat) := by
    have he : u + k + (T.fmt.sb + 1) = 53 := by omega
    rw [← Nat.pow_add, ← Nat.pow_add, he]
  have hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ (k : Int) := by
    cases T <;> simp only [FTy.fmt, half, single, double, Fmt.bias] <;> omega
  have hresult := roundRat_normal_cell T (signedMantissa s q) (2 ^ u)
    (Fl.roundQuotient q (2 ^ (u + k))) (k : Int) s
    (Nat.pow_pos (by decide)) hk hi
    (by simpa only [habs, Int.toNat_natCast, Int.toNat_neg_natCast,
      Nat.pow_zero, Nat.mul_one, hlowpower] using hqlo)
    (by simpa only [habs, Int.toNat_natCast, Int.toNat_neg_natCast,
      Nat.pow_zero, Nat.mul_one, hhighpower] using hqhi)
    (by simp only [roundedPayload, Int.natCast_nonneg, ite_true,
      Int.toNat_natCast, habs, ← Nat.pow_add])
  simpa only [hsign] using hresult

/-- A positive perturbation below one half cannot disturb a normal coarse
target value through binary64 and then the target format. This is the region
where the target spacing is at least two and the binary64 spacing is fractional. -/
private theorem convert_roundRat_positive_coarse
    (T : FTy) (m k u a d : Nat) (hT : T ≠ .f64)
    (hk : 1 ≤ k) (hu : 0 < u) (hscale : u + k + T.fmt.sb = 52)
    (hmlo : 2 ^ T.fmt.sb ≤ m) (hmhi : m < 2 ^ (T.fmt.sb + 1))
    (hi : (k : Int) + T.fmt.bias + T.fmt.sb < T.fmt.emax)
    (hd : 0 < d) (ha : 2 * a < d) :
    (Fl.convert
      (Fl.roundRat ((m * 2 ^ k * d + a : Nat) : Int) d false : FV .f64) : FV T) =
      Fl.packRounded false m (k : Int) := by
  let scale := 2 ^ (u + k)
  let center := m * scale
  let offset := a * 2 ^ u
  let n := m * 2 ^ k * d + a
  let q := Fl.roundQuotient (n * 2 ^ u) d
  have hscalegt : 1 < scale := by
    have h : (2 : Nat) ^ 1 ≤ 2 ^ (u + k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    change (2 : Nat) ≤ scale at h
    omega
  have hP : 0 < 2 ^ u := Nat.pow_pos (by decide)
  have hkpow : 2 ≤ (2 ^ k : Nat) := by
    have h : (2 : Nat) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact h
  have hoffset : 2 * offset + d < scale * d := by
    have ha' := Nat.mul_lt_mul_of_pos_right ha hP
    have hd' := Nat.mul_le_mul_left d (show 1 ≤ 2 ^ u by omega)
    have hs' := Nat.mul_le_mul_left (d * 2 ^ u) hkpow
    have hs : 2 * (d * 2 ^ u) ≤ scale * d := by
      simpa only [scale, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using hs'
    simp only [Nat.mul_one, Nat.mul_assoc] at ha' hd'
    dsimp only [offset]
    omega
  have hn : n * 2 ^ u = center * d + offset := by
    simp only [n, center, scale, offset, Nat.pow_add, Nat.add_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hlowpower : 2 ^ T.fmt.sb * scale = (2 ^ 52 : Nat) := by
    have he : T.fmt.sb + (u + k) = 52 := by omega
    dsimp only [scale]
    rw [← Nat.pow_add, he]
  have hhighpower : 2 ^ (T.fmt.sb + 1) * scale = (2 ^ 53 : Nat) := by
    have he : T.fmt.sb + 1 + (u + k) = 53 := by omega
    dsimp only [scale]
    rw [← Nat.pow_add, he]
  have hcenterlo : 2 ^ 52 ≤ center := by
    have h := Nat.mul_le_mul_right scale hmlo
    simpa only [hlowpower, center] using h
  have hcenterhi : center + scale ≤ 2 ^ 53 := by
    have h := Nat.mul_le_mul_right scale (Nat.succ_le_of_lt hmhi)
    simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, hhighpower, center] using h
  have hlownum : d * 2 ^ 52 ≤ n * 2 ^ u := by
    have h := Nat.mul_le_mul_right d hcenterlo
    rw [hn]
    have hc : d * 2 ^ 52 ≤ center * d := by simpa only [Nat.mul_comm] using h
    omega
  have hhighnum : n * 2 ^ u < d * 2 ^ 53 := by
    have h := Nat.mul_le_mul_right d hcenterhi
    have h' : center * d + scale * d ≤ d * 2 ^ 53 := by
      simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_comm] using h
    rw [hn]
    omega
  have herror := roundQuotient_half_error (n * 2 ^ u) d hd
  change 2 * (n * 2 ^ u) ≤ (2 * q + 1) * d ∧
    2 * q * d ≤ 2 * (n * 2 ^ u) + d at herror
  rw [hn] at herror
  have hqcenter : center ≤ q := by
    by_cases h : center ≤ q
    · exact h
    · have hm := Nat.mul_le_mul_right d (show q + 1 ≤ center by omega)
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul] at herror hm
      omega
  have hqupper : q < center + scale := by
    by_cases h : q < center + scale
    · exact h
    · have hm := Nat.mul_le_mul_right d (show center + scale ≤ q by omega)
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul] at herror hm
      omega
  have hqlo : 2 ^ 52 ≤ q := Nat.le_trans hcenterlo hqcenter
  have hqhi : q < 2 ^ 53 := Nat.lt_of_lt_of_le hqupper hcenterhi
  have huneg : ¬ -(u : Int) ≥ 0 := by omega
  have hwiden := roundRat_normal_cell .f64 (n : Int) d q (-(u : Int)) false hd
    (by change (-1074 : Int) ≤ -(u : Int); omega)
    (by change -(u : Int) + 1023 + 52 < 2047; omega)
    (by change d * 2 ^ (-(u : Int)).toNat * 2 ^ 52 ≤ (n : Int).natAbs * 2 ^ (- -(u : Int)).toNat
        simpa only [Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one,
          Int.natAbs_natCast, Int.neg_neg, Int.toNat_natCast] using hlownum)
    (by change (n : Int).natAbs * 2 ^ (- -(u : Int)).toNat < d * 2 ^ (-(u : Int)).toNat * 2 ^ 53
        simpa only [Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one,
          Int.natAbs_natCast, Int.neg_neg, Int.toNat_natCast] using hhighnum)
    (by simp only [roundedPayload, huneg, ite_false, Int.neg_neg,
      Int.toNat_natCast, Int.natAbs_natCast]; rfl)
  have hwiden' : (Fl.roundRat (n : Int) d false : FV .f64) =
      Fl.packRounded false q (-(u : Int)) := by
    have hsign : decide ((n : Int) < 0) = false := decide_eq_false (Int.not_lt.mpr (Int.ofNat_zero_le n))
    simpa only [hsign] using hwiden
  change (Fl.convert (Fl.roundRat (n : Int) d false : FV .f64) : FV T) = _
  rw [hwiden', convert_f64_fractional_pack_to_coarse T false q u k hT hu hscale hqlo hqhi hi]
  have hquotient : Fl.roundQuotient q scale = m := by
    dsimp only [q]
    rw [hn]
    exact roundQuotient_nested_positive_offset m scale d offset hd hscalegt hoffset
  change Fl.packRounded false (Fl.roundQuotient q scale) (k : Int) = _
  rw [hquotient]

/-- Inward quarter-sized perturbations of a negative value, including the
top payload of the lower binade. That top payload is allowed to carry when the
target is packed. The binary64 half-unit boundary is handled separately. -/
private theorem convert_roundRat_negative_coarse
    (T : FTy) (m k u a d n : Nat) (hT : T ≠ .f64)
    (hk : 1 ≤ k) (hu : 0 < u) (hscale : u + k + T.fmt.sb = 52)
    (hmlo : 2 ^ T.fmt.sb < m) (hmhi : m ≤ 2 ^ (T.fmt.sb + 1))
    (hboundary : m < 2 ^ (T.fmt.sb + 1) ∨ 2 ≤ u)
    (hi : (k : Int) + T.fmt.bias + T.fmt.sb < T.fmt.emax)
    (hd : 0 < d) (halow : d < 8 * a) (ha : 2 * a < d)
    (hnumerator : n + a = m * 2 ^ k * d) :
    (Fl.convert (Fl.roundRat (-(n : Int)) d false : FV .f64) : FV T) =
      Fl.packRounded true m (k : Int) := by
  let scale := 2 ^ (u + k)
  let center := m * scale
  let offset := a * 2 ^ u
  let q := Fl.roundQuotient (n * 2 ^ u) d
  have hscalegt : 1 < scale := by
    have h : (2 : Nat) ^ 1 ≤ 2 ^ (u + k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    change (2 : Nat) ≤ scale at h
    omega
  have hP : 0 < 2 ^ u := Nat.pow_pos (by decide)
  have hkpow : 2 ≤ (2 ^ k : Nat) := by
    have h : (2 : Nat) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact h
  have hoffset : 2 * offset + d < scale * d := by
    have ha' := Nat.mul_lt_mul_of_pos_right ha hP
    have hd' := Nat.mul_le_mul_left d (show 1 ≤ 2 ^ u by omega)
    have hs' := Nat.mul_le_mul_left (d * 2 ^ u) hkpow
    have hs : 2 * (d * 2 ^ u) ≤ scale * d := by
      simpa only [scale, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using hs'
    simp only [Nat.mul_one, Nat.mul_assoc] at ha' hd'
    dsimp only [offset]
    omega
  have hoffsetpos : 0 < offset := Nat.mul_pos (by omega : 0 < a) hP
  have hn : n * 2 ^ u + offset = center * d := by
    have h := congrArg (fun t : Nat => t * 2 ^ u) hnumerator
    simpa only [center, scale, offset, Nat.pow_add, Nat.add_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hlowpower : 2 ^ T.fmt.sb * scale = (2 ^ 52 : Nat) := by
    have he : T.fmt.sb + (u + k) = 52 := by omega
    dsimp only [scale]
    rw [← Nat.pow_add, he]
  have hhighpower : 2 ^ (T.fmt.sb + 1) * scale = (2 ^ 53 : Nat) := by
    have he : T.fmt.sb + 1 + (u + k) = 53 := by omega
    dsimp only [scale]
    rw [← Nat.pow_add, he]
  have hcenterlo : 2 ^ 52 + scale ≤ center := by
    have h := Nat.mul_le_mul_right scale (Nat.succ_le_of_lt hmlo)
    simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, hlowpower, center] using h
  have hcenterhi : center ≤ 2 ^ 53 := by
    have h := Nat.mul_le_mul_right scale hmhi
    simpa only [hhighpower, center] using h
  have hlownum : d * 2 ^ 52 ≤ n * 2 ^ u := by
    have h := Nat.mul_le_mul_right d hcenterlo
    have h' : d * 2 ^ 52 + scale * d ≤ center * d := by
      simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_comm] using h
    have hoffsetle : offset ≤ scale * d :=
      Nat.le_trans (by omega : offset ≤ 2 * offset + d) (Nat.le_of_lt hoffset)
    apply Nat.le_of_add_le_add_right (b := offset)
    rw [hn]
    exact Nat.le_trans (Nat.add_le_add_left hoffsetle _) h'
  have hhighnum : n * 2 ^ u < d * 2 ^ 53 := by
    have h := Nat.mul_le_mul_right d hcenterhi
    have h' : center * d ≤ d * 2 ^ 53 := by
      simpa only [Nat.mul_comm] using h
    omega
  have hnpos : 0 < n := by
    have hprod : 0 < d * 2 ^ 52 := Nat.mul_pos hd (Nat.pow_pos (by decide))
    by_cases h : n = 0
    · simp only [h, Nat.zero_mul] at hlownum
      omega
    · omega
  have herror := roundQuotient_half_error (n * 2 ^ u) d hd
  change 2 * (n * 2 ^ u) ≤ (2 * q + 1) * d ∧
    2 * q * d ≤ 2 * (n * 2 ^ u) + d at herror
  have hqlo : 2 ^ 52 ≤ q := by
    by_cases h : 2 ^ 52 ≤ q
    · exact h
    · have hm := Nat.mul_le_mul_right d (show q + 1 ≤ 2 ^ 52 by omega)
      have hc := Nat.mul_le_mul_right d hcenterlo
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul] at herror hm hc
      omega
  have hqcenter : q ≤ center := by
    by_cases h : q ≤ center
    · exact h
    · have hm := Nat.mul_le_mul_right d (show center + 1 ≤ q by omega)
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul] at herror hm
      omega
  have hqhi : q < 2 ^ 53 := by
    rcases hboundary with hmstrict | hutwo
    · have h := Nat.mul_le_mul_right scale (Nat.succ_le_of_lt hmstrict)
      have h' : center + scale ≤ 2 ^ 53 := by
        simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, hhighpower, center] using h
      omega
    · have hPfour : 4 ≤ (2 ^ u : Nat) := by
        have h : (2 : Nat) ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hutwo
        exact h
      have hoffsetlow : d < 2 * offset := by
        have h := Nat.mul_le_mul_left (2 * a) hPfour
        have h' : 8 * a ≤ 2 * offset := by
          simp only [Nat.mul_assoc] at h
          dsimp only [offset]
          omega
        omega
      have hqstrict : q < center := by
        by_cases h : q < center
        · exact h
        · have hm := Nat.mul_le_mul_right d (show center ≤ q by omega)
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.one_mul] at herror hm
          omega
      exact Nat.lt_of_lt_of_le hqstrict hcenterhi
  have huneg : ¬ -(u : Int) ≥ 0 := by omega
  have hwiden := roundRat_normal_cell .f64 (-(n : Int)) d q (-(u : Int)) false hd
    (by change (-1074 : Int) ≤ -(u : Int); omega)
    (by change -(u : Int) + 1023 + 52 < 2047; omega)
    (by change d * 2 ^ (-(u : Int)).toNat * 2 ^ 52 ≤ (-(n : Int)).natAbs * 2 ^ (- -(u : Int)).toNat
        simpa only [Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one,
          Int.natAbs_neg, Int.natAbs_natCast, Int.neg_neg, Int.toNat_natCast] using hlownum)
    (by change (-(n : Int)).natAbs * 2 ^ (- -(u : Int)).toNat < d * 2 ^ (-(u : Int)).toNat * 2 ^ 53
        simpa only [Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one,
          Int.natAbs_neg, Int.natAbs_natCast, Int.neg_neg, Int.toNat_natCast] using hhighnum)
    (by simp only [roundedPayload, huneg, ite_false, Int.neg_neg,
      Int.toNat_natCast, Int.natAbs_neg, Int.natAbs_natCast]; rfl)
  have hsign : decide (-(n : Int) < 0) = true := by
    simp only [decide_eq_true_eq]
    omega
  have hwiden' : (Fl.roundRat (-(n : Int)) d false : FV .f64) =
      Fl.packRounded true q (-(u : Int)) := by
    simpa only [hsign] using hwiden
  rw [hwiden', convert_f64_fractional_pack_to_coarse T true q u k hT
    (by omega) hscale hqlo hqhi hi]
  have hquotient : Fl.roundQuotient q scale = m := by
    exact roundQuotient_nested_negative_offset m scale d offset (n * 2 ^ u)
      hd hscalegt hn hoffset
  change Fl.packRounded true (Fl.roundQuotient q scale) (k : Int) = _
  rw [hquotient]


private theorem fp_add_f32_coarse_low_fixed (x y : FV .f32) (a d : Nat)
    (hx : x.isfinite = true) (hxn : x.expField ≠ 0)
    (hklo : 6 ≤ decodedScale x) (hkhi : decodedScale x ≤ 28)
    (hy : y.isfinite = true) (hyn : y.expField ≠ 0)
    (hyvalue : y.toRat.1 * (d : Int) = (a : Int) * (y.toRat.2 : Int))
    (hd : 0 < d) (halow : d < 8 * a) (ha : 2 * a < d) :
    MathCov.FP.add x y = x := by
  let m := decodedSignificand x
  let k := (decodedScale x).toNat
  let u := 29 - k
  let M := m * 2 ^ k
  let z := signedMantissa x.signbit m * (2 ^ k : Nat)
  have hknonneg : 0 ≤ decodedScale x := by omega
  have hmk : (k : Int) = decodedScale x := Int.toNat_of_nonneg hknonneg
  have hk : 6 ≤ k ∧ k ≤ 28 := by dsimp only [k]; omega
  have hu : 0 < u := by dsimp only [u]; omega
  have hscale : u + k + (FTy.fmt .f32).sb = 52 := by
    change u + k + 23 = 52
    dsimp only [u]
    omega
  have hmlo : 2 ^ (FTy.fmt .f32).sb ≤ m := by
    simp only [m, decodedSignificand, hxn, ite_false]
    exact Nat.le_add_left _ _
  have hmhi : m < 2 ^ ((FTy.fmt .f32).sb + 1) := (decodedSignificand_bounds x).1
  have hi : (k : Int) + (FTy.fmt .f32).bias + (FTy.fmt .f32).sb <
      (FTy.fmt .f32).emax := by
    change (k : Int) + 127 + 23 < 255
    omega
  have hM : 2 ≤ M := by
    have hm : 2 ≤ m := by change 2 ^ 23 ≤ m at hmlo; omega
    have h := Nat.mul_le_mul_left m
      (show 1 ≤ 2 ^ k from Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    simp only [Nat.mul_one] at h
    exact Nat.le_trans hm h
  have hMd : 2 * d ≤ M * d := Nat.mul_le_mul_right d hM
  have hxrat : x.toRat = (z, 1) := by
    rw [toRat_dyadic x hx]
    simp only [dyadicPair, hknonneg, ite_true]
    rfl
  have hxvalue : x.toRat.1 = z * (x.toRat.2 : Int) := by
    rw [hxrat]
    simp only [Int.natCast_one, Int.mul_one]
  have hsum := integer_constant_sum_value .f32 x y z (a : Int) d
    hx hxn hxvalue hy hyn hyvalue
  have hwideX := (toD_normal_properties .f32 x hx hxn).1
  have hwideY := (toD_normal_properties .f32 y hy hyn).1
  cases hs : x.signbit with
  | false =>
    let n := M * d + a
    have hnd : d ≤ n := by dsimp only [n]; omega
    have hz : z = (M : Int) := by
      simp [z, hs, signedMantissa, M, Int.natCast_mul]
    have hnum : z * (d : Int) + (a : Int) = (n : Int) := by
      simp only [hz, n, Int.natCast_add, Int.natCast_mul]
    have hlog := floorLog2Rat_nonnegative n d hnd
    have hadd := fp_add_roundRat_wide_formula .f32 x y (n : Int) d hd
      (by omega) hwideX hwideY
      (by simpa only [Int.natAbs_natCast] using (show (-1075 : Int) ≤ Fl.floorLog2Rat n d by omega))
      (by simpa only [hnum] using hsum)
    rw [hadd]
    have hresult := convert_roundRat_positive_coarse .f32 m k u a d
      (by decide) (by omega) hu hscale hmlo hmhi hi hd ha
    change (Fl.convert (Fl.roundRat (n : Int) d false : FV .f64) : FV .f32) = _
    rw [hresult]
    rw [hmk, ← hs]
    exact pack_decoded .f32 x hx
  | true =>
    let n := M * d - a
    have hna : n + a = M * d := Nat.sub_add_cancel (by omega)
    have hnd : d ≤ n := by omega
    have hz : z = -(M : Int) := by
      simp [z, hs, signedMantissa, M, Int.natCast_mul, Int.neg_mul]
    have hnum : z * (d : Int) + (a : Int) = -(n : Int) := by
      have hc : (n : Int) + (a : Int) = ((M * d : Nat) : Int) := by
        simpa only [Int.natCast_add] using congrArg (fun t : Nat => (t : Int)) hna
      rw [hz, Int.neg_mul, ← Int.natCast_mul]
      omega
    have hlog := floorLog2Rat_nonnegative n d hnd
    have hadd := fp_add_roundRat_wide_formula .f32 x y (-(n : Int)) d hd
      (by omega) hwideX hwideY
      (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        (show (-1075 : Int) ≤ Fl.floorLog2Rat n d by omega))
      (by simpa only [hnum] using hsum)
    rw [hadd]
    by_cases hpower : m = 2 ^ (FTy.fmt .f32).sb
    · let j := k - 1
      let v := 29 - j
      have hj : j + 1 = k := by dsimp only [j]; omega
      have hjpos : 1 ≤ j := by dsimp only [j]; omega
      have hv : 2 ≤ v := by dsimp only [v, j]; omega
      have hvscale : v + j + (FTy.fmt .f32).sb = 52 := by
        change v + j + 23 = 52
        dsimp only [v]
        omega
      have hbase : M * d = 2 ^ ((FTy.fmt .f32).sb + 1) * 2 ^ j * d := by
        dsimp only [M]
        rw [hpower, ← hj]
        simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hjhi : (j : Int) + (FTy.fmt .f32).bias + (FTy.fmt .f32).sb <
          (FTy.fmt .f32).emax := by
        change (j : Int) + 127 + 23 < 255
        omega
      have hresult := convert_roundRat_negative_coarse .f32
        (2 ^ ((FTy.fmt .f32).sb + 1)) j v a d n (by decide)
        hjpos (by omega) hvscale (by decide) (Nat.le_refl _)
        (Or.inr hv) hjhi hd halow ha (hna.trans hbase)
      rw [hresult, packRounded_carry_power]
      have hjcast : (j : Int) + 1 = (k : Int) := by omega
      rw [hjcast, ← hpower, hmk, ← hs]
      exact pack_decoded .f32 x hx
    · have hmstrict : 2 ^ (FTy.fmt .f32).sb < m := by omega
      have hresult := convert_roundRat_negative_coarse .f32 m k u a d n
        (by decide) (by omega) hu hscale hmstrict (Nat.le_of_lt hmhi)
        (Or.inl hmhi) hi hd halow ha hna
      rw [hresult, hmk, ← hs]
      exact pack_decoded .f32 x hx

private theorem roundTiesUp_f32_coarse_low_fixed (x : FV .f32)
    (hx : x.isfinite = true) (hxn : x.expField ≠ 0)
    (hklo : 6 ≤ decodedScale x) (hkhi : decodedScale x ≤ 28) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  have ha : MathCov.FP.add x (tiesUpFirstQuarter .f32) = x := by
    apply fp_add_f32_coarse_low_fixed x _ (2 ^ 22 - 1) (2 ^ 24) hx hxn hklo hkhi
      (tiesUpFirstQuarter_finite .f32) (tiesUpFirstQuarter_normal .f32)
    · exact tiesUpFirstQuarter_value .f32
    · exact Nat.pow_pos (by decide)
    · decide
    · decide
  have hb : MathCov.FP.add x (tiesUpSecondQuarter .f32) = x := by
    apply fp_add_f32_coarse_low_fixed x _ (2 ^ 22 + 1) (2 ^ 24) hx hxn hklo hkhi
      (tiesUpSecondQuarter_finite .f32) (tiesUpSecondQuarter_normal .f32)
    · exact tiesUpSecondQuarter_value .f32
    · exact Nat.pow_pos (by decide)
    · decide
    · decide
  have hk : 0 ≤ decodedScale x := by omega
  have hv : x.toRat.1 =
      (signedMantissa x.signbit (decodedSignificand x) *
        (2 ^ (decodedScale x).toNat : Nat)) * (x.toRat.2 : Int) := by
    rw [toRat_dyadic x hx]
    simp only [dyadicPair, hk, ite_true, Int.natCast_one, Int.mul_one]
  rw [tiesUp_formula, ha, hb]
  have hfloor := roundI_fixed_integral .f32 x _ .RoundDown hx hv
  change MathCov.FP.copysign (MathCov.FP.roundI x .RoundDown) x = x
  rw [hfloor, copysign_self]


private theorem f32_narrow_negative_wide_boundary :
    (Fl.convert (Fl.packRounded true (2 ^ 53 - 1) (-1) : FV .f64) : FV .f32) =
      Fl.packRounded true (2 ^ 23) 29 := by
  erw [convert_f64_fractional_pack_to_coarse .f32 true (2 ^ 53 - 1) 1 28
    (by decide) (by decide) (by decide) (by omega) (by omega) (by decide)]
  have hq : Fl.roundQuotient (2 ^ 53 - 1) (2 ^ 29) = 2 ^ 24 := by
    apply roundQuotient_strict_cell _ _ _ (Nat.pow_pos (by decide)) <;> omega
  rw [hq]
  exact packRounded_carry_power .f32 true 28

private theorem fp_add_f32_coarse_high_fixed (x y : FV .f32) (a : Nat)
    (hx : x.isfinite = true) (hxn : x.expField ≠ 0)
    (hkhigh : 29 ≤ decodedScale x)
    (hy : y.isfinite = true) (hyn : y.expField ≠ 0)
    (hyv : y.toRat.1 * (2 ^ 24 : Nat) = (a : Int) * (y.toRat.2 : Int))
    (ha0 : 0 < a) (ha : 2 * a < 2 ^ 24) (hne : 4 * a ≠ 2 ^ 24) :
    MathCov.FP.add x y = x := by
  let m := decodedSignificand x
  let k := (decodedScale x).toNat
  let M := m * 2 ^ 29
  let K := k - 29
  let d := 2 ^ 24
  let z := signedMantissa x.signbit m * (2 ^ k : Nat)
  let n := z * (d : Int) + (a : Int)
  have hk : 0 ≤ decodedScale x := by omega
  have hkn : (k : Int) = decodedScale x := Int.toNat_of_nonneg hk
  have hk29 : 29 ≤ k := by omega
  have hmlo : 2 ^ 23 ≤ m := by
    simp only [m, decodedSignificand, hxn, ite_false]
    exact Nat.le_add_left _ _
  have hmhi : m < 2 ^ 24 := (decodedSignificand_bounds x).1
  have hmpos : 0 < m := by omega
  have hMlo : 2 ^ 52 ≤ M := by
    have h := Nat.mul_le_mul_right (2 ^ 29) hmlo
    simpa only [M, ← Nat.pow_add] using h
  have hMhi : M < 2 ^ 53 := by
    have h := Nat.mul_lt_mul_of_pos_right hmhi (Nat.pow_pos (n := 29) (by decide : 0 < 2))
    simpa only [M, ← Nat.pow_add] using h
  have hK : 29 + K = k := by dsimp only [K]; omega
  have hmag : M * 2 ^ K = m * 2 ^ k := by
    simp only [M, Nat.mul_assoc, ← Nat.pow_add, hK]
  have hmag2 : 2 ≤ m * 2 ^ k := by
    have h := Nat.mul_le_mul_left m (show 1 ≤ 2 ^ k from Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    simp only [Nat.mul_one] at h
    omega
  have hd : 0 < d := Nat.pow_pos (by decide)
  have hmd : 2 * d ≤ m * 2 ^ k * d := Nat.mul_le_mul_right d hmag2
  have hnumBound : d ≤ n.natAbs := by
    cases hs : x.signbit with
    | false =>
        have hv : n = ((m * 2 ^ k * d + a : Nat) : Int) := by
          simp only [n, z, hs, signedMantissa, Bool.false_eq_true, ite_false,
            Int.natCast_add, Int.natCast_mul]
        rw [hv, Int.natAbs_natCast]
        omega
    | true =>
        have hv : n = -((m * 2 ^ k * d - a : Nat) : Int) := by
          rw [Int.ofNat_sub (by omega : a ≤ m * 2 ^ k * d)]
          simp only [n, z, hs, signedMantissa, ite_true, Int.natCast_mul, Int.neg_mul]
          omega
        rw [hv, Int.natAbs_neg, Int.natAbs_natCast]
        omega
  have hn : n ≠ 0 := by
    intro hn0
    simp only [hn0, Int.natAbs_zero] at hnumBound
    omega
  have he : -1075 ≤ Fl.floorLog2Rat n.natAbs d := by
    have h := floorLog2Rat_nonnegative _ _ hnumBound
    omega
  have hv : x.toRat.1 = z * (x.toRat.2 : Int) := by
    rw [toRat_dyadic x hx]
    simp only [dyadicPair, hk, ite_true, Int.natCast_one, Int.mul_one]
    rfl
  have hsum := integer_constant_sum_value .f32 x y z a d hx hxn hv hy hyn hyv
  have hform := fp_add_roundRat_wide_formula .f32 x y n d hd hn
    (toD_normal_properties .f32 x hx hxn).1
    (toD_normal_properties .f32 y hy hyn).1 he hsum
  have hefield : x.expField < 255 := by
    have hlt : x.expField < 256 := Nat.mod_lt _ (by decide)
    have hneq : x.expField ≠ 255 := by
      exact (bne_iff_ne.mp hx)
    omega
  have hkmax : k ≤ 104 := by
    have hscale : decodedScale x = (x.expField : Int) - 127 - 23 := by
      change ((if x.expField = 0 then 1 else (x.expField : Int)) - 127 - 23) = _
      rw [if_neg hxn]
    omega
  have hi : (K : Int) + (FTy.fmt .f64).bias + (FTy.fmt .f64).sb <
      (FTy.fmt .f64).emax := by
    change (K : Int) + 1023 + 52 < 2047
    dsimp only [K]
    omega
  have hwiden : (Fl.convert x : FV .f64) = Fl.packRounded x.signbit M (K : Int) := by
    rw [convert_normal_to_double .f32 x (by decide) hx hxn]
    change Fl.packRounded x.signbit (m * 2 ^ 29) (decodedScale x - 29) = _
    have hscale : decodedScale x - 29 = (K : Int) := by dsimp only [K]; omega
    rw [hscale]
  have hback : (Fl.convert (Fl.packRounded x.signbit M (K : Int) : FV .f64) : FV .f32) = x := by
    rw [← hwiden]
    exact convert_normal_double_roundtrip .f32 x (by decide) hx hxn
  rw [hform]
  cases hs : x.signbit with
  | false =>
      have hnval : n = ((M * 2 ^ K * d + a : Nat) : Int) := by
        rw [hmag]
        simp only [n, z, hs, signedMantissa, Bool.false_eq_true, ite_false,
          Int.natCast_add, Int.natCast_mul]
      rw [hnval, roundRat_add_small_coarse_positive .f64 M K a d hd ha hMlo hMhi hi]
      simpa only [hs] using hback
  | true =>
      have hsub : a ≤ M * 2 ^ K * d := by rw [hmag]; omega
      have hnval : n = -((M * 2 ^ K * d - a : Nat) : Int) := by
        rw [Int.ofNat_sub hsub, hmag]
        simp only [n, z, hs, signedMantissa, ite_true, Int.natCast_mul, Int.neg_mul]
        omega
      rw [hnval]
      by_cases hM : M = 2 ^ 52
      · by_cases hK0 : K = 0
        · have hkexact : k = 29 := by omega
          have hmexact : m = 2 ^ 23 := by
            have hc : m * 2 ^ 29 = 2 ^ 23 * 2 ^ 29 := by
              rw [← Nat.pow_add]
              exact hM
            exact Nat.mul_right_cancel (Nat.pow_pos (by decide)) hc
          rw [hM, hK0, Nat.pow_zero, Nat.mul_one]
          by_cases hquarter : 4 * a < d
          · erw [negative_power_zero_first_cell .f64 a d hd ha0 hquarter]
            change (Fl.convert (Fl.packRounded true (2 ^ 52) 0 : FV .f64) : FV .f32) = x
            simpa only [hs, hM, hK0, Int.natCast_zero] using hback
          · have hquarter' : d < 4 * a := by omega
            have hthree : 4 * a < 3 * d := by omega
            erw [negative_power_zero_second_cell .f64 a d hd ha0 hquarter' hthree,
              f32_narrow_negative_wide_boundary]
            have hp := pack_decoded .f32 x hx
            have hmexact' : decodedSignificand x = 2 ^ 23 := hmexact
            have hkexact' : decodedScale x = 29 := by omega
            simpa only [hs, hmexact', hkexact'] using hp
        · have hKpos : 0 < K := by omega
          have hcast : ((K - 1 : Nat) : Int) + 1 = (K : Int) := by omega
          have hr := roundRat_add_small_negative_power .f64 (K - 1) a d hd ha0 ha
            (by rw [hcast]; exact hi)
          have hround : (Fl.roundRat (-((M * 2 ^ K * d - a : Nat) : Int)) d false : FV .f64) =
              Fl.packRounded true M (K : Int) := by
            simpa only [hM, Nat.sub_add_cancel (Nat.succ_le_of_lt hKpos), hcast, FTy.fmt, double] using hr
          rw [hround]
          simpa only [hs] using hback
      · have hlt : 2 ^ 52 < M := by omega
        rw [roundRat_add_small_coarse_negative .f64 M K a d hd ha hlt hMhi hi]
        simpa only [hs] using hback

private theorem roundTiesUp_f32_coarse_high_fixed (x : FV .f32)
    (hx : x.isfinite = true) (hk : 29 ≤ decodedScale x) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  have hxn : x.expField ≠ 0 := by
    intro hz
    change (29 : Int) ≤ (if x.expField = 0 then 1 else (x.expField : Int)) - 127 - 23 at hk
    rw [if_pos hz] at hk
    omega
  have haA : (((2 ^ 22 : Nat) : Int) - 1) = ((2 ^ 22 - 1 : Nat) : Int) := by
    rw [Int.ofNat_sub (by omega : 1 ≤ (2 ^ 22 : Nat))]
    rfl
  have hfirst := fp_add_f32_coarse_high_fixed x (tiesUpFirstQuarter .f32) (2 ^ 22 - 1)
    hx hxn hk (tiesUpFirstQuarter_finite .f32) (tiesUpFirstQuarter_normal .f32)
    (by rw [← haA]; exact tiesUpFirstQuarter_value .f32)
    (by omega) (by omega) (by omega)
  have hsecond := fp_add_f32_coarse_high_fixed x (tiesUpSecondQuarter .f32) (2 ^ 22 + 1)
    hx hxn hk (tiesUpSecondQuarter_finite .f32) (tiesUpSecondQuarter_normal .f32)
    (by simpa only [Int.natCast_add, Int.natCast_one, FTy.fmt, single] using tiesUpSecondQuarter_value .f32)
    (by omega) (by omega) (by omega)
  have hv : x.toRat.1 =
      (signedMantissa x.signbit (decodedSignificand x) *
        (2 ^ (decodedScale x).toNat : Nat)) * (x.toRat.2 : Int) := by
    rw [toRat_dyadic x hx]
    simp only [dyadicPair, show 0 ≤ decodedScale x by omega, ite_true, Int.natCast_one, Int.mul_one]
  rw [tiesUp_formula, hfirst, hsecond]
  have hfloor := roundI_fixed_integral .f32 x _ .RoundDown hx hv
  change MathCov.FP.copysign (MathCov.FP.roundI x .RoundDown) x = x
  rw [hfloor, copysign_self]


private theorem roundTiesUp_f32_coarse_fixed (x : FV .f32)
    (hx : x.isfinite = true) (hk : 0 ≤ decodedScale x) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  by_cases hlow : decodedScale x ≤ 5
  · exact roundTiesUp_f32_low_coarse_fixed x hx hk hlow
  · have hmid : 6 ≤ decodedScale x := by omega
    by_cases hhi : decodedScale x ≤ 28
    · have hxn : x.expField ≠ 0 := by
        intro he
        change (0 : Int) ≤ (if x.expField = 0 then 1 else (x.expField : Int)) - 127 - 23 at hk
        rw [if_pos he] at hk
        omega
      exact roundTiesUp_f32_coarse_low_fixed x hx hxn hmid hhi
    · exact roundTiesUp_f32_coarse_high_fixed x hx (by omega)

private theorem roundTiesUp_f32_integral_fixed (x : FV .f32) (z : Int)
    (hzero : ∀ (T : FTy) (s : Bool),
      MathCov.FloatFuncs.roundM (Fl.zero s : FV T) .NearestTiesUp = Fl.zero s)
    (hx : x.isfinite = true) (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  by_cases hz : z = 0
  · apply roundTiesUp_fine_integral_fixed .f32 x z hzero hx
    · simp only [hz, Int.natAbs_zero]
      exact Nat.pow_pos (by decide)
    · exact hv
  · rcases integral_encoding_scale_split .f32 x z hx hz hv with hsmall | hcritical | hcoarse
    · exact roundTiesUp_fine_integral_fixed .f32 x z hzero hx hsmall hv
    · exact roundTiesUp_critical_integral_fixed .f32 x z hx hcritical.1 hcritical.2 hv
    · exact roundTiesUp_f32_coarse_fixed x hx hcoarse

theorem roundTiesUp_integral_fixed (T : FTy) (x : FV T) (z : Int)
    (hzero : ∀ (T : FTy) (s : Bool),
      MathCov.FloatFuncs.roundM (Fl.zero s : FV T) .NearestTiesUp = Fl.zero s)
    (hx : x.isfinite = true) (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    MathCov.FloatFuncs.roundM x .NearestTiesUp = x := by
  cases T with
  | f16 => exact roundTiesUp_f16_integral_fixed x z hzero hx hv
  | f32 => exact roundTiesUp_f32_integral_fixed x z hzero hx hv
  | f64 => exact roundTiesUp_f64_integral_fixed x z hzero hx hv

theorem integer_round_idempotent_finite (T : FTy) (x : FV T)
    (hzero : ∀ (T : FTy) (s : Bool),
      MathCov.FloatFuncs.roundM (Fl.zero s : FV T) .NearestTiesUp = Fl.zero s)
    (mode : FloatFuncs.Mode) (hx : x.isfinite = true) :
    MathCov.FloatFuncs.roundM (MathCov.FloatFuncs.roundM x mode) mode =
      MathCov.FloatFuncs.roundM x mode :=
  roundM_idempotent_finite_of_tiesUp_fixed T (fun y z => roundTiesUp_integral_fixed T y z hzero) x mode hx

end JuliaLean.Proofs.Search.roundints.Rounding.IntegerStructure
