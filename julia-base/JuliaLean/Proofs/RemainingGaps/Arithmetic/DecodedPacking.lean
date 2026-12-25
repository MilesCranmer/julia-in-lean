import JuliaLean.Proofs.RemainingGaps.Arithmetic.Packing

namespace JuliaLean.Proofs.RemainingGaps.DecodedPacking

open JuliaLean JuliaLean.Promotion
open FloatPacking

/-- The signed integer significand used by the source rational decoder. -/
def signedMantissa (negative : Bool) (q : Nat) : Int :=
  if negative then -(q : Int) else (q : Int)

/-- The exact numerator/denominator pair for a signed dyadic value. -/
def dyadicPair (negative : Bool) (q : Nat) (k : Int) : Int × Nat :=
  if k ≥ 0 then (signedMantissa negative q * (2 ^ k.toNat : Nat), 1)
  else (signedMantissa negative q, 2 ^ (-k).toNat)

/-- Decode the three fields of any in-range IEEE encoding. This lemma is
independent of the three concrete formats and includes either sign. -/
theorem encoding_fields {f : Fmt} (s : Bool) (e r : Nat)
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

/-- A normalized significand and finite positive raw exponent decode to their
advertised signed dyadic value, without any rounding. -/
theorem normal_bits_decode {f : Fmt} (s : Bool) (m e : Nat)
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

/-- A subnormal payload decodes at the minimum scale, in either sign. -/
theorem subnormal_bits_decode {f : Fmt} (s : Bool) (q : Nat)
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

/-- A cross-product form of the dyadic representation, avoiding division. -/
theorem dyadicPair_value (s : Bool) (q : Nat) (k : Int) :
    (dyadicPair s q k).1 * (2 ^ (-k).toNat : Nat) =
      signedMantissa s q * (2 ^ k.toNat : Nat) * (dyadicPair s q k).2 := by
  by_cases hk : k ≥ 0
  · have hz : (-k).toNat = 0 := by omega
    simp only [dyadicPair, hk, ite_true, hz, Nat.pow_zero, Int.natCast_one, Int.mul_one]
  · have hz : k.toNat = 0 := by omega
    simp only [dyadicPair, hk, ite_false, hz, Nat.pow_zero, Int.natCast_one, Int.mul_one]

/-- Before a significand carry, packing and decoding preserve the exact dyadic
pair. A small significand must use the minimum scale, as in the source caller. -/
theorem packRounded_toRat_no_carry {f : Fmt} (s : Bool) (q : Nat) (k : Int)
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

/-- Shifting one exact binary digit from the significand to the scale leaves
the represented rational unchanged. -/
theorem dyadicPair_carry_value (s : Bool) (m : Nat) (k : Int) :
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

theorem zero_numerator {f : Fmt} (s : Bool) : (Fl.zero s : Fl f).toRat.1 = 0 := by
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

theorem inf_nonfinite {f : Fmt} (s : Bool) : (Fl.inf s : Fl f).isfinite = false := by
  have hraw : f.emax < 2 ^ f.eb := by
    have hp : 0 < 2 ^ f.eb := Nat.pow_pos (by decide)
    unfold Fmt.emax
    omega
  have fields := encoding_fields (f := f) s f.emax 0 hraw (Nat.pow_pos (by decide))
  have he : (Fl.inf s : Fl f).expField = f.emax := by
    simpa only [Fl.inf, Nat.add_zero] using fields.1
  simp only [Fl.isfinite, he, bne_self_eq_false]

/-- Exact rational value of the source packing operation, including zero,
subnormals, either sign, and the single-bit carry. The normalization premise is
necessary: the source interprets every small significand as subnormal. -/
theorem packRounded_value {f : Fmt} (s : Bool) (q : Nat) (k : Int)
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

/-- Finiteness of the actual packed result is enough for exact decoding. In
particular, this permits the top finite binade when no carry occurs. -/
theorem packRounded_value_of_finite {f : Fmt} (s : Bool) (q : Nat) (k : Int)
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

end JuliaLean.Proofs.RemainingGaps.DecodedPacking
