import JuliaLean.Reasonable
import JuliaLean.Proofs.base.ryu.shortest.claims
import JuliaLean.Proofs.base.floatfuncs.round_digits

/-!
Reasonable-input tier helpers for the four inline `ParsePrint` refuted entries in
`JuliaLean/Registry.lean`:
- `parseprint-ryu-compact-lost-digit` (`rstatus := .refuted`)
- `parseprint-ryu-compact-tie-even` (`rstatus := .refuted`)
- `parseprint-ryu-precision-pow10-overflow` (`rstatus := .refuted`)
- `parseprint-round-digits-overflow-zero` (`rstatus := .proven`)
-/

namespace JuliaLean.ParsePrint.Ryu

open JuliaLean JuliaLean.Float JuliaLean.Reasonable

/-- Reasonable-input tier for `CompactSixDigits`. -/
def CompactSixDigitsReasonable : Prop := ∀ x : F64,
  ReasonableF64 x →
  F64.isfinite x = true → F64.iszero x = false → compactClose x = true

theorem compactSixDigitsReasonable_weaken :
    CompactSixDigits → CompactSixDigitsReasonable :=
  fun h x _ => h x

set_option maxRecDepth 8192 in
theorem compactSixDigitsReasonable_refuted : ¬ CompactSixDigitsReasonable := by
  intro h
  have bad := h compactLostDigit (by decide) (by decide) (by decide)
  have : compactClose compactLostDigit = false := by decide
  rw [this] at bad
  exact absurd bad (by decide)

/-- Reasonable-input tier for `CompactTiesToEven`. -/
def CompactTiesToEvenReasonable : Prop := ∀ (x : F64) (k e : Nat),
  ReasonableF64 x → ReasonableInt (k : Int) → ReasonableInt (e : Int) →
  F64.toRat x = (((k * 10 ^ e : Nat) : Int), 1) →
  10 ^ 6 ≤ k → k < 10 ^ 7 → k % 10 = 5 →
  decimalRat (showFloat true x) = some (((tieEven k * 10 ^ (e + 1) : Nat) : Int), 1)

theorem compactTiesToEvenReasonable_weaken :
    CompactTiesToEven → CompactTiesToEvenReasonable :=
  fun h x k e _ _ _ => h x k e

set_option maxRecDepth 8192 in
theorem compactTiesToEvenReasonable_refuted : ¬ CompactTiesToEvenReasonable := by
  intro h
  have bad := h compactTie 1234565 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have : decimalRat (showFloat true compactTie) ≠
      some (((tieEven 1234565 * 10 ^ (11 + 1) : Nat) : Int), 1) := by decide
  exact this bad

/-- Reasonable-input tier for `PrecisionFixedPowersOfTen`. -/
def PrecisionFixedPowersOfTenReasonable : Prop := ∀ (x : F64) (k : Nat) (p : Int),
  ReasonableF64 x → ReasonableInt (k : Int) → ReasonableInt p →
  F64.toRat x = (((10 ^ k : Nat) : Int), 1) → (k : Int) < p →
  (writeshortest x false false true p chE false chDot false).contains chE = false

theorem precisionFixedPowersOfTenReasonable_weaken :
    PrecisionFixedPowersOfTen → PrecisionFixedPowersOfTenReasonable :=
  fun h x k p _ _ _ => h x k p

set_option maxRecDepth 8192 in
theorem precisionFixedPowersOfTenReasonable_refuted : ¬ PrecisionFixedPowersOfTenReasonable := by
  intro h
  have bad := h tenPow20 20 30 (by decide) (by decide) (by decide) (by decide) (by decide)
  have : (writeshortest tenPow20 false false true 30 chE false chDot false).contains chE = true := by
    decide
  rw [this] at bad
  exact absurd bad (by decide)

end JuliaLean.ParsePrint.Ryu

namespace JuliaLean.ParsePrint.RoundDigits

open JuliaLean JuliaLean.Float JuliaLean.Reasonable

/-- Reasonable-input tier for `RoundDigitsNonzero`: on reasonable inputs (`|e| ≤ 510`),
`round(x; digits=-k)` cannot overflow to infinity and therefore never takes the buggy
overflow-to-zero branch. -/
def RoundDigitsNonzeroReasonable : Prop := ∀ (x : F64) (k : Nat),
  ReasonableF64 x → ReasonableInt (k : Int) →
  1 ≤ k → F64.isfinite (F64.ofInt (10 ^ k)) = true → F64.isfinite x = true →
  F64.le (F64.ofInt (10 ^ k)) x = true →
  F64.iszero (roundDigitsNeg x (F64.ofInt (10 ^ k)) .RoundNearest) = false

theorem roundDigitsNonzeroReasonable_weaken :
    RoundDigitsNonzero → RoundDigitsNonzeroReasonable :=
  fun h x k _ _ => h x k

private theorem toBits_ofBits_lt (n : Nat) (h : n < 2 ^ 64) :
    F64.toBits (F64.ofBits n) = n := by
  unfold F64.toBits F64.ofBits
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem two_pow_lt_iff {a b : Nat} : 2 ^ a < 2 ^ b ↔ a < b :=
  Nat.pow_lt_pow_iff_right (by decide : 1 < 2)

private theorem two_pow_le_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b :=
  Nat.pow_le_pow_iff_right (by decide : 1 < 2)

private theorem floorLog2Rat_ge {a d lo : Nat} (hd : 0 < d) (hlo : d * 2 ^ lo ≤ a) :
    let e := F64.floorLog2Rat a d
    (lo : Int) ≤ e ∧ d * 2 ^ e.toNat ≤ a ∧ a < d * 2 ^ (e.toNat + 1) := by
  have ha0 : 0 < a := Nat.lt_of_lt_of_le (Nat.mul_pos hd (Nat.two_pow_pos lo)) hlo
  have ha1 : 2 ^ a.log2 ≤ a := Nat.log2_self_le (by omega)
  have ha2 : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
  have hd1 : 2 ^ d.log2 ≤ d := Nat.log2_self_le (by omega)
  have hd2 : d < 2 ^ (d.log2 + 1) := Nat.lt_log2_self
  have hlog : d.log2 + lo ≤ a.log2 := by
    have hpow : 2 ^ (d.log2 + lo) < 2 ^ (a.log2 + 1) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ hd1) hlo) ha2
    have := two_pow_lt_iff.mp hpow
    omega
  unfold F64.floorLog2Rat
  have he0_ge : ((a.log2 : Int) - (d.log2 : Int)) ≥ 0 := by omega
  have he0_toNat : ((a.log2 : Int) - (d.log2 : Int)).toNat = a.log2 - d.log2 := by omega
  simp only [he0_ge, ↓reduceIte, he0_toNat]
  by_cases hlt : a < d * 2 ^ (a.log2 - d.log2)
  · simp only [hlt, ↓reduceIte]
    have hlo_lt : lo < a.log2 - d.log2 := by
      have hmul : d * 2 ^ lo < d * 2 ^ (a.log2 - d.log2) := Nat.lt_of_le_of_lt hlo hlt
      exact two_pow_lt_iff.mp (Nat.lt_of_mul_lt_mul_left hmul)
    have htoNat : (((a.log2 : Int) - (d.log2 : Int)) - 1).toNat = a.log2 - d.log2 - 1 := by omega
    rw [htoNat]
    refine ⟨by omega, ?_, ?_⟩
    · have hadd : d.log2 + 1 + (a.log2 - d.log2 - 1) = a.log2 := by omega
      have h1 : d * 2 ^ (a.log2 - d.log2 - 1) < 2 ^ (d.log2 + 1) * 2 ^ (a.log2 - d.log2 - 1) :=
        Nat.mul_lt_mul_of_pos_right hd2 (Nat.two_pow_pos _)
      rw [← Nat.pow_add, hadd] at h1
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le h1 ha1)
    · have hsucc : a.log2 - d.log2 - 1 + 1 = a.log2 - d.log2 := by omega
      rw [hsucc]
      exact hlt
  · simp only [hlt, ↓reduceIte, he0_toNat]
    refine ⟨by omega, Nat.le_of_not_lt hlt, ?_⟩
    have hadd : d.log2 + (a.log2 - d.log2 + 1) = a.log2 + 1 := by omega
    have h1 : 2 ^ (a.log2 + 1) ≤ d * 2 ^ (a.log2 - d.log2 + 1) := by
      rw [← hadd, Nat.pow_add]
      exact Nat.mul_le_mul_right _ hd1
    exact Nat.lt_of_lt_of_le ha2 h1

private theorem roundQuotient_normal_bounds {sn sd : Nat} (hsd : 0 < sd)
    (hlo : sd * 2 ^ 52 ≤ sn) (hhi : sn < sd * 2 ^ 53) :
    2 ^ 52 ≤ F64.roundQuotient sn sd ∧ F64.roundQuotient sn sd ≤ 2 ^ 53 := by
  have hdiv_lo : 2 ^ 52 ≤ sn / sd :=
    (Nat.le_div_iff_mul_le hsd).mpr (by simpa [Nat.mul_comm] using hlo)
  have hdiv_hi : sn / sd < 2 ^ 53 :=
    (Nat.div_lt_iff_lt_mul hsd).mpr (by simpa [Nat.mul_comm] using hhi)
  unfold F64.roundQuotient
  dsimp only
  split
  · exact ⟨Nat.le_trans hdiv_lo (Nat.le_succ _), Nat.succ_le_of_lt hdiv_hi⟩
  · exact ⟨hdiv_lo, Nat.le_of_lt hdiv_hi⟩

private theorem normal_ofBits_props {exp frac : Nat}
    (hexp_lo : 1 ≤ exp) (hexp_hi : exp < 2047) (hfrac : frac < 2 ^ 52) :
    let y := F64.ofBits (exp * 2 ^ 52 + frac)
    F64.signbit y = false ∧ F64.isfinite y = true ∧ F64.iszero y = false ∧
      F64.exponentField y = exp := by
  have hmag_lt63 : exp * 2 ^ 52 + frac < 2 ^ 63 := by
    have h1 : exp * 2 ^ 52 + frac < (exp + 1) * 2 ^ 52 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hfrac _
    have h2 : (exp + 1) * 2 ^ 52 ≤ 2048 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (by decide))
  have hmag_lt64 : exp * 2 ^ 52 + frac < 2 ^ 64 :=
    Nat.lt_trans hmag_lt63 (by decide)
  have hmag_pos : 0 < exp * 2 ^ 52 + frac :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hexp_lo (by decide)) (Nat.le_add_right _ _)
  have hbits : F64.toBits (F64.ofBits (exp * 2 ^ 52 + frac)) = exp * 2 ^ 52 + frac :=
    toBits_ofBits_lt _ hmag_lt64
  have hexpF : F64.exponentField (F64.ofBits (exp * 2 ^ 52 + frac)) = exp := by
    unfold F64.exponentField
    rw [hbits]
    have hdiv : (exp * 2 ^ 52 + frac) / 2 ^ 52 = exp := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 52),
        Nat.div_eq_of_lt hfrac, Nat.zero_add]
    rw [hdiv, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, hexpF⟩
  · unfold F64.signbit; rw [hbits]; exact decide_eq_false (Nat.not_le.mpr hmag_lt63)
  · unfold F64.isfinite; rw [hexpF]; simp; omega
  · unfold F64.iszero F64.abs
    rw [hbits, Nat.mod_eq_of_lt hmag_lt63, hbits]
    exact beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hmag_pos)

private theorem packRounded_pos_props {q en : Nat}
    (hq_lo : 2 ^ 52 ≤ q) (hq_hi : q ≤ 2 ^ 53)
    (hfin : F64.isfinite (F64.packRounded false q ((en : Int) - 52)) = true) :
    let y := F64.packRounded false q ((en : Int) - 52)
    F64.signbit y = false ∧ F64.isfinite y = true ∧ F64.iszero y = false ∧
      1023 + en ≤ F64.exponentField y ∧ F64.exponentField y ≤ 1024 + en := by
  unfold F64.packRounded at hfin ⊢
  have hq0 : (q == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hq_lo))
  simp only [hq0, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
  by_cases hcarry : q ≥ 2 ^ 53
  · have hqeq : q = 2 ^ 53 := Nat.le_antisymm hq_hi hcarry
    have hm : q / 2 = 2 ^ 52 := by rw [hqeq]
    have hexp_eq : ((en : Int) - 52 + 1 + 1075) = ((1024 + en : Nat) : Int) := by omega
    simp only [hcarry, ↓reduceIte, hm, hexp_eq] at hfin ⊢
    by_cases hovf : ((1024 + en : Nat) : Int) ≥ 2047
    · simp only [hovf, ↓reduceIte] at hfin
      exact absurd hfin (by decide)
    · simp only [hovf, ↓reduceIte, Int.toNat_natCast] at hfin ⊢
      have hmlt : ¬ (2 ^ 52 < 2 ^ 52) := Nat.lt_irrefl _
      simp only [hmlt, ↓reduceIte, Nat.sub_self, Nat.zero_add]
      have hp := normal_ofBits_props (exp := 1024 + en) (frac := 0) (by omega) (by omega) (by decide)
      exact ⟨hp.1, hp.2.1, hp.2.2.1, by rw [hp.2.2.2]; omega, by rw [hp.2.2.2]; omega⟩
  · have hmlt : ¬ (q < 2 ^ 52) := Nat.not_lt.mpr hq_lo
    have hexp_eq : ((en : Int) - 52 + 1075) = ((1023 + en : Nat) : Int) := by omega
    simp only [hcarry, ↓reduceIte, hexp_eq] at hfin ⊢
    by_cases hovf : ((1023 + en : Nat) : Int) ≥ 2047
    · simp only [hovf, ↓reduceIte] at hfin
      exact absurd hfin (by decide)
    · simp only [hovf, ↓reduceIte, Int.toNat_natCast, hmlt, Nat.zero_add] at hfin ⊢
      have hfrac_lt : q - 2 ^ 52 < 2 ^ 52 := by
        have hqlt : q < 2 ^ 52 + 2 ^ 52 := by
          have : 2 ^ 52 + 2 ^ 52 = 2 ^ 53 := by decide
          rw [this]; exact Nat.lt_of_not_ge hcarry
        exact Nat.sub_lt_left_of_lt_add hq_lo hqlt
      have hp := normal_ofBits_props (exp := 1023 + en) (frac := q - 2 ^ 52)
        (by omega) (by omega) hfrac_lt
      exact ⟨hp.1, hp.2.1, hp.2.2.1, by rw [hp.2.2.2]; omega, by rw [hp.2.2.2]; omega⟩

private theorem packRounded_pos_finite {q en : Nat}
    (hq_lo : 2 ^ 52 ≤ q) (hq_hi : q ≤ 2 ^ 53) (hen : en < 1023) :
    F64.isfinite (F64.packRounded false q ((en : Int) - 52)) = true := by
  unfold F64.packRounded
  have hq0 : (q == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hq_lo))
  simp only [hq0, Bool.false_eq_true, ↓reduceIte]
  by_cases hcarry : q ≥ 2 ^ 53
  · have hqeq : q = 2 ^ 53 := Nat.le_antisymm hq_hi hcarry
    have hm : q / 2 = 2 ^ 52 := by rw [hqeq]
    have hexp_eq : ((en : Int) - 52 + 1 + 1075) = ((1024 + en : Nat) : Int) := by omega
    have hovf : ¬ (((1024 + en : Nat) : Int) ≥ 2047) := by omega
    have hmlt : ¬ (2 ^ 52 < 2 ^ 52) := Nat.lt_irrefl _
    simp only [hcarry, ↓reduceIte, hm, hexp_eq, hovf, Int.toNat_natCast, hmlt, Nat.sub_self,
      Nat.zero_add]
    exact (normal_ofBits_props (exp := 1024 + en) (frac := 0) (by omega) (by omega) (by decide)).2.1
  · have hexp_eq : ((en : Int) - 52 + 1075) = ((1023 + en : Nat) : Int) := by omega
    have hovf : ¬ (((1023 + en : Nat) : Int) ≥ 2047) := by omega
    have hmlt : ¬ (q < 2 ^ 52) := Nat.not_lt.mpr hq_lo
    have hfrac_lt : q - 2 ^ 52 < 2 ^ 52 := by
      have hqlt : q < 2 ^ 52 + 2 ^ 52 := by
        have : 2 ^ 52 + 2 ^ 52 = 2 ^ 53 := by decide
        rw [this]; exact Nat.lt_of_not_ge hcarry
      exact Nat.sub_lt_left_of_lt_add hq_lo hqlt
    simp only [hcarry, ↓reduceIte, hexp_eq, hovf, Int.toNat_natCast, hmlt, Nat.zero_add]
    exact (normal_ofBits_props (exp := 1023 + en) (frac := q - 2 ^ 52) (by omega) (by omega) hfrac_lt).2.1

private theorem scaled_roundQuotient_bounds {a d en : Nat}
    (hd : 0 < d) (hlo : d * 2 ^ en ≤ a) (hhi : a < d * 2 ^ (en + 1)) :
    let scaled :=
      if ((en : Int) - 52) ≥ 0 then (a, d * 2 ^ ((en : Int) - 52).toNat)
      else (a * 2 ^ (-((en : Int) - 52)).toNat, d)
    2 ^ 52 ≤ F64.roundQuotient scaled.1 scaled.2 ∧
      F64.roundQuotient scaled.1 scaled.2 ≤ 2 ^ 53 := by
  dsimp only
  by_cases hkge : ((en : Int) - 52) ≥ 0
  · have htoNat : ((en : Int) - 52).toNat = en - 52 := by omega
    simp only [hkge, ↓reduceIte, htoNat]
    apply roundQuotient_normal_bounds (Nat.mul_pos hd (Nat.two_pow_pos _))
    · rw [Nat.mul_assoc, ← Nat.pow_add, show en - 52 + 52 = en by omega]
      exact hlo
    · rw [Nat.mul_assoc, ← Nat.pow_add, show en - 52 + 53 = en + 1 by omega]
      exact hhi
  · have htoNat : (-((en : Int) - 52)).toNat = 52 - en := by omega
    simp only [hkge, ↓reduceIte, htoNat]
    apply roundQuotient_normal_bounds hd
    · have h1 : d * 2 ^ en * 2 ^ (52 - en) ≤ a * 2 ^ (52 - en) :=
        Nat.mul_le_mul_right _ hlo
      rw [Nat.mul_assoc, ← Nat.pow_add, show en + (52 - en) = 52 by omega] at h1
      exact h1
    · have h1 : a * 2 ^ (52 - en) < d * 2 ^ (en + 1) * 2 ^ (52 - en) :=
        Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
      rw [Nat.mul_assoc, ← Nat.pow_add, show en + 1 + (52 - en) = 53 by omega] at h1
      exact h1

private theorem roundRat_pos_of_finite {n : Int} {d lo : Nat}
    (hd : 0 < d) (hn : 0 < n) (hlo : d * 2 ^ lo ≤ n.natAbs)
    (hfin : F64.isfinite (F64.roundRat n d false) = true) :
    let y := F64.roundRat n d false
    F64.signbit y = false ∧ F64.isfinite y = true ∧ F64.iszero y = false ∧
      1023 + lo ≤ F64.exponentField y := by
  have hfl := floorLog2Rat_ge hd hlo
  dsimp only at hfl
  have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hd)
  have hn0 : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hneg : decide (n < 0) = false := decide_eq_false (by omega)
  by_cases hovf : F64.floorLog2Rat n.natAbs d ≥ 1024
  · exfalso
    unfold F64.roundRat at hfin
    simp only [hd0, hn0, hneg, Bool.false_eq_true, ↓reduceIte, hovf] at hfin
    exact absurd hfin (by decide)
  · have hunder : ¬ (F64.floorLog2Rat n.natAbs d < -1075) := by omega
    have hk : max (F64.floorLog2Rat n.natAbs d - 52) (-1074) =
        ((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52 := by omega
    have hq_bounds := scaled_roundQuotient_bounds hd hfl.2.1 hfl.2.2
    have hgoal_eq : F64.roundRat n d false =
        F64.packRounded false
          (F64.roundQuotient
            (if (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52) ≥ 0
             then (n.natAbs, d * 2 ^ (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52).toNat)
             else (n.natAbs * 2 ^ (-(((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52)).toNat, d)).1
            (if (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52) ≥ 0
             then (n.natAbs, d * 2 ^ (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52).toNat)
             else (n.natAbs * 2 ^ (-(((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52)).toNat, d)).2)
          (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52) := by
      unfold F64.roundRat
      simp only [hd0, hn0, hneg, Bool.false_eq_true, ↓reduceIte, hovf, hunder, hk]
    have hfin' : F64.isfinite (F64.packRounded false
        (F64.roundQuotient
          (if (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52) ≥ 0
           then (n.natAbs, d * 2 ^ (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52).toNat)
           else (n.natAbs * 2 ^ (-(((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52)).toNat, d)).1
          (if (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52) ≥ 0
           then (n.natAbs, d * 2 ^ (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52).toNat)
           else (n.natAbs * 2 ^ (-(((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52)).toNat, d)).2)
        (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52)) = true := by
      rwa [← hgoal_eq]
    have hp := packRounded_pos_props (en := (F64.floorLog2Rat n.natAbs d).toNat)
      hq_bounds.1 hq_bounds.2 hfin'
    show (F64.roundRat n d false).signbit = false ∧ (F64.roundRat n d false).isfinite = true ∧
      (F64.roundRat n d false).iszero = false ∧ 1023 + lo ≤ (F64.roundRat n d false).exponentField
    rw [hgoal_eq]
    exact ⟨hp.1, hp.2.1, hp.2.2.1, by omega⟩

private theorem roundRat_pos_bounds {n : Int} {d lo hi : Nat}
    (hd : 0 < d) (hn : 0 < n) (hlo : d * 2 ^ lo ≤ n.natAbs)
    (hhi : n.natAbs < d * 2 ^ hi) (hhi_max : hi ≤ 1023) :
    let y := F64.roundRat n d false
    F64.signbit y = false ∧ F64.isfinite y = true ∧ F64.iszero y = false ∧
      1023 + lo ≤ F64.exponentField y ∧ F64.exponentField y ≤ 1023 + hi := by
  have hfl := floorLog2Rat_ge hd hlo
  dsimp only at hfl
  have hen_lt : (F64.floorLog2Rat n.natAbs d).toNat < hi := by
    have hmul : d * 2 ^ (F64.floorLog2Rat n.natAbs d).toNat < d * 2 ^ hi :=
      Nat.lt_of_le_of_lt hfl.2.1 hhi
    exact two_pow_lt_iff.mp (Nat.lt_of_mul_lt_mul_left hmul)
  have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hd)
  have hn0 : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hneg : decide (n < 0) = false := decide_eq_false (by omega)
  have hovf : ¬ (F64.floorLog2Rat n.natAbs d ≥ 1024) := by omega
  have hunder : ¬ (F64.floorLog2Rat n.natAbs d < -1075) := by omega
  have hk : max (F64.floorLog2Rat n.natAbs d - 52) (-1074) =
      ((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52 := by omega
  have hq_bounds := scaled_roundQuotient_bounds hd hfl.2.1 hfl.2.2
  have hfin := packRounded_pos_finite (en := (F64.floorLog2Rat n.natAbs d).toNat)
    hq_bounds.1 hq_bounds.2 (by omega)
  have hp := packRounded_pos_props (en := (F64.floorLog2Rat n.natAbs d).toNat)
    hq_bounds.1 hq_bounds.2 hfin
  have hgoal_eq : F64.roundRat n d false =
      F64.packRounded false
        (F64.roundQuotient
          (if (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52) ≥ 0
           then (n.natAbs, d * 2 ^ (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52).toNat)
           else (n.natAbs * 2 ^ (-(((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52)).toNat, d)).1
          (if (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52) ≥ 0
           then (n.natAbs, d * 2 ^ (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52).toNat)
           else (n.natAbs * 2 ^ (-(((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52)).toNat, d)).2)
        (((F64.floorLog2Rat n.natAbs d).toNat : Int) - 52) := by
    unfold F64.roundRat
    simp only [hd0, hn0, hneg, Bool.false_eq_true, ↓reduceIte, hovf, hunder, hk]
  show (F64.roundRat n d false).signbit = false ∧ (F64.roundRat n d false).isfinite = true ∧
    (F64.roundRat n d false).iszero = false ∧ 1023 + lo ≤ (F64.roundRat n d false).exponentField ∧
    (F64.roundRat n d false).exponentField ≤ 1023 + hi
  rw [hgoal_eq]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, by omega, by omega⟩

private theorem toRat_pos_bounds {x : F64}
    (hs : F64.signbit x = false) (hfin : F64.isfinite x = true)
    (he : 1023 ≤ F64.exponentField x) :
    let r := F64.toRat x
    let ex := F64.exponentField x - 1023
    0 < r.2 ∧ 0 < r.1 ∧ r.2 * 2 ^ ex ≤ r.1.natAbs ∧ r.1.natAbs < r.2 * 2 ^ (ex + 1) := by
  unfold F64.toRat
  have he0 : (F64.exponentField x == 0) = false := by simp; omega
  have hfrac : F64.fraction x < 2 ^ 52 := Nat.mod_lt _ (by decide)
  simp only [hfin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he0, hs]
  have hm_lo : 2 ^ 52 ≤ F64.fraction x + 2 ^ 52 := Nat.le_add_left _ _
  have hm_hi : F64.fraction x + 2 ^ 52 < 2 ^ 53 := by
    have hsum : 2 ^ 52 + 2 ^ 52 = 2 ^ 53 := by decide
    rw [← hsum]
    exact Nat.add_lt_add_right hfrac (2 ^ 52)
  have hm_pos : 0 < F64.fraction x + 2 ^ 52 := Nat.lt_of_lt_of_le (by decide) hm_lo
  by_cases hp : ((F64.exponentField x : Int) - 1075) ≥ 0
  · have htoNat : ((F64.exponentField x : Int) - 1075).toNat = F64.exponentField x - 1075 := by omega
    simp only [hp, ↓reduceIte, htoNat, Int.natAbs_mul, Int.natAbs_natCast, Nat.one_mul]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · exact Int.natCast_pos.mpr (Nat.mul_pos hm_pos (Nat.two_pow_pos _))
    · have hadd : 52 + (F64.exponentField x - 1075) = F64.exponentField x - 1023 := by omega
      rw [← hadd, Nat.pow_add]
      exact Nat.mul_le_mul_right _ hm_lo
    · have hadd : 53 + (F64.exponentField x - 1075) = F64.exponentField x - 1023 + 1 := by omega
      rw [← hadd, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hm_hi (Nat.two_pow_pos _)
  · have htoNat : (-((F64.exponentField x : Int) - 1075)).toNat = 1075 - F64.exponentField x := by omega
    simp only [hp, ↓reduceIte, htoNat, Int.natAbs_natCast]
    refine ⟨Nat.two_pow_pos _, Int.natCast_pos.mpr hm_pos, ?_, ?_⟩
    · rw [← Nat.pow_add, show 1075 - F64.exponentField x + (F64.exponentField x - 1023) = 52 by omega]
      exact hm_lo
    · rw [← Nat.pow_add, show 1075 - F64.exponentField x + (F64.exponentField x - 1023 + 1) = 53 by omega]
      exact hm_hi

private theorem toBits_eq_exp_frac {x : F64} (hs : F64.signbit x = false) :
    F64.toBits x = F64.exponentField x * 2 ^ 52 + F64.fraction x := by
  have hlt63 : F64.toBits x < 2 ^ 63 := by
    unfold F64.signbit at hs
    exact Nat.lt_of_not_ge (of_decide_eq_false hs)
  have hdiv_lt : F64.toBits x / 2 ^ 52 < 2048 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 52)).mpr
    have h63 : 2048 * 2 ^ 52 = 2 ^ 63 := by decide
    rw [h63]
    exact hlt63
  unfold F64.exponentField F64.fraction
  rw [Nat.mod_eq_of_lt hdiv_lt, Nat.mul_comm]
  exact (Nat.div_add_mod (F64.toBits x) (2 ^ 52)).symm

private theorem le_pos_toRat {p x : F64}
    (hps : F64.signbit p = false) (hpfin : F64.isfinite p = true) (hpe : 1023 ≤ F64.exponentField p)
    (hxs : F64.signbit x = false) (hxfin : F64.isfinite x = true)
    (hbits : F64.toBits p ≤ F64.toBits x) :
    F64.exponentField p ≤ F64.exponentField x ∧
      (F64.toRat p).1.natAbs * (F64.toRat x).2 ≤ (F64.toRat x).1.natAbs * (F64.toRat p).2 := by
  have hpb := toBits_eq_exp_frac hps
  have hxb := toBits_eq_exp_frac hxs
  have hxf : F64.fraction x < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hexp_le : F64.exponentField p ≤ F64.exponentField x := by
    by_cases h : F64.exponentField p ≤ F64.exponentField x
    · exact h
    · exfalso
      have h1 : F64.toBits x < (F64.exponentField x + 1) * 2 ^ 52 := by
        rw [hxb, Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hxf _
      have h2 : (F64.exponentField x + 1) * 2 ^ 52 ≤ F64.exponentField p * 2 ^ 52 :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : F64.exponentField p * 2 ^ 52 ≤ F64.toBits p := by
        rw [hpb]; exact Nat.le_add_right _ _
      exact Nat.not_lt.mpr hbits (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3))
  refine ⟨hexp_le, ?_⟩
  by_cases hlt : F64.exponentField p < F64.exponentField x
  · have hpr := toRat_pos_bounds hps hpfin hpe
    have hxr := toRat_pos_bounds hxs hxfin (by omega)
    have hpow_le : 2 ^ (F64.exponentField p - 1023 + 1) ≤ 2 ^ (F64.exponentField x - 1023) :=
      two_pow_le_iff.mpr (by omega)
    have h1 : (F64.toRat p).1.natAbs * (F64.toRat x).2 ≤
        ((F64.toRat p).2 * 2 ^ (F64.exponentField p - 1023 + 1)) * (F64.toRat x).2 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hpr.2.2.2)
    have h2 : ((F64.toRat p).2 * 2 ^ (F64.exponentField p - 1023 + 1)) * (F64.toRat x).2 ≤
        ((F64.toRat p).2 * 2 ^ (F64.exponentField x - 1023)) * (F64.toRat x).2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
    have h3 : ((F64.toRat p).2 * 2 ^ (F64.exponentField x - 1023)) * (F64.toRat x).2 =
        ((F64.toRat x).2 * 2 ^ (F64.exponentField x - 1023)) * (F64.toRat p).2 := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h4 : ((F64.toRat x).2 * 2 ^ (F64.exponentField x - 1023)) * (F64.toRat p).2 ≤
        (F64.toRat x).1.natAbs * (F64.toRat p).2 :=
      Nat.mul_le_mul_right _ hxr.2.2.1
    exact Nat.le_trans h1 (Nat.le_trans h2 (by rw [h3]; exact h4))
  · have heq : F64.exponentField p = F64.exponentField x := by omega
    have hfrac_le : F64.fraction p ≤ F64.fraction x := by
      rw [hpb, hxb, heq] at hbits
      exact Nat.le_of_add_le_add_left hbits
    unfold F64.toRat
    have hxe0 : (F64.exponentField x == 0) = false := by simp; omega
    simp only [hpfin, hxfin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hxe0, hps, hxs, heq]
    by_cases hp : ((F64.exponentField x : Int) - 1075) ≥ 0
    · simp only [hp, ↓reduceIte, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_one]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hfrac_le _)
    · simp only [hp, ↓reduceIte, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hfrac_le _)

private theorem isfinite_not_isnan {x : F64} (h : F64.isfinite x = true) : F64.isnan x = false := by
  unfold F64.isfinite at h
  unfold F64.isnan
  have : (F64.exponentField x == 2047) = false := by simpa using h
  simp [this]

private theorem isfinite_not_isinf {x : F64} (h : F64.isfinite x = true) : F64.isinf x = false := by
  unfold F64.isfinite F64.exponentField at h
  unfold F64.isinf F64.abs
  have hlt : F64.toBits x % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have hbits : F64.toBits (F64.ofBits (F64.toBits x % 2 ^ 63)) = F64.toBits x % 2 ^ 63 :=
    toBits_ofBits_lt _ (Nat.lt_trans hlt (by decide))
  rw [hbits]
  simp only [bne_iff_ne, ne_eq] at h
  rw [beq_eq_false_iff_ne]
  intro heq
  apply h
  have hmod : F64.toBits x / 2 ^ 52 % 2048 = (F64.toBits x % 2 ^ 63) / 2 ^ 52 := by
    have h63 : 2 ^ 63 = 2048 * 2 ^ 52 := by decide
    have hdiv : F64.toBits x = (F64.toBits x / 2 ^ 63) * (2048 * 2 ^ 52) + F64.toBits x % 2 ^ 63 := by
      rw [← h63, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have hq : F64.toBits x / 2 ^ 52 = (F64.toBits x / 2 ^ 63) * 2048 + (F64.toBits x % 2 ^ 63) / 2 ^ 52 := by
      calc F64.toBits x / 2 ^ 52
          = ((F64.toBits x / 2 ^ 63) * (2048 * 2 ^ 52) + F64.toBits x % 2 ^ 63) / 2 ^ 52 := by rw [← hdiv]
        _ = (F64.toBits x % 2 ^ 63 + ((F64.toBits x / 2 ^ 63) * 2048) * 2 ^ 52) / 2 ^ 52 := by
              rw [Nat.add_comm, Nat.mul_assoc]
        _ = (F64.toBits x % 2 ^ 63) / 2 ^ 52 + (F64.toBits x / 2 ^ 63) * 2048 :=
              Nat.add_mul_div_right _ _ (by decide)
        _ = (F64.toBits x / 2 ^ 63) * 2048 + (F64.toBits x % 2 ^ 63) / 2 ^ 52 := Nat.add_comm _ _
    have hlt2048 : (F64.toBits x % 2 ^ 63) / 2 ^ 52 < 2048 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 52)).mpr
      rw [← h63]
      exact hlt
    rw [hq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2048]
  rw [hmod, heq]

private theorem le_pos_toBits {p x : F64}
    (hps : F64.signbit p = false) (hpfin : F64.isfinite p = true) (hpz : F64.iszero p = false)
    (hxfin : F64.isfinite x = true) (hle : F64.le p x = true) :
    F64.signbit x = false ∧ F64.iszero x = false ∧ F64.toBits p ≤ F64.toBits x := by
  have hpnan := isfinite_not_isnan hpfin
  have hxnan := isfinite_not_isnan hxfin
  have hplt : F64.toBits p < 2 ^ 63 := by
    unfold F64.signbit at hps
    exact Nat.lt_of_not_ge (of_decide_eq_false hps)
  cases hxs : F64.signbit x
  · simp [F64.le, F64.lt, F64.eq, hpnan, hxnan, hpz, hps, hxs] at hle
    have hbits : F64.toBits p ≤ F64.toBits x := by omega
    have hxz : F64.iszero x = false := by
      unfold F64.iszero F64.abs at hpz ⊢
      have hxlt : F64.toBits x < 2 ^ 63 := by
        unfold F64.signbit at hxs
        exact Nat.lt_of_not_ge (of_decide_eq_false hxs)
      rw [Nat.mod_eq_of_lt hplt, toBits_ofBits_lt _ (Nat.lt_trans hplt (by decide))] at hpz
      rw [Nat.mod_eq_of_lt hxlt, toBits_ofBits_lt _ (Nat.lt_trans hxlt (by decide))]
      simp only [beq_eq_false_iff_ne, ne_eq] at hpz ⊢
      omega
    exact ⟨rfl, hxz, hbits⟩
  · simp [F64.le, F64.lt, F64.eq, hpnan, hxnan, hpz, hps, hxs] at hle
    have hxge : 2 ^ 63 ≤ F64.toBits x := by
      unfold F64.signbit at hxs
      exact of_decide_eq_true hxs
    exact False.elim (Nat.not_lt.mpr (hle ▸ hxge) hplt)

theorem roundDigitsNonzeroReasonable_proven : RoundDigitsNonzeroReasonable := by
  intro x k hxR _hkR hk1 hpFin hxFin hle
  let p : F64 := F64.ofInt (10 ^ k)
  -- Step 1: p = F64.ofInt (10^k) is positive, finite, nonzero, with exponentField ≥ 1026.
  have h10k : 1 * 2 ^ 3 ≤ ((10 ^ k : Nat) : Int).natAbs := by
    rw [Int.natAbs_natCast]
    have hk_pow : 10 ^ 1 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk1
    omega
  have hp_pos : F64.signbit p = false ∧ F64.isfinite p = true ∧ F64.iszero p = false ∧
      1026 ≤ F64.exponentField p := by
    have h := roundRat_pos_of_finite (n := ((10 ^ k : Nat) : Int)) (d := 1) (lo := 3)
      (by decide) (Int.natCast_pos.mpr (Nat.pow_pos (by decide))) h10k hpFin
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  -- Step 2: x is positive, finite, nonzero, and p ≤ x in bits.
  have hx_pos := le_pos_toBits hp_pos.1 hp_pos.2.1 hp_pos.2.2.1 hxFin hle
  -- Step 3: ReasonableF64 x bounds exponentField x ≤ 1533, hence also exponentField p ≤ 1533.
  have hx_exp_hi : F64.exponentField x ≤ 1533 := by
    rcases hxR with hnf | hz | hrexp
    · rw [hxFin] at hnf; exact absurd hnf (by decide)
    · rw [hx_pos.2.1] at hz; exact absurd hz (by decide)
    · unfold ReasonableExp at hrexp
      omega
  -- Step 4: Compare rationals of p and x.
  have hpx := le_pos_toRat hp_pos.1 hp_pos.2.1 (by omega) hx_pos.1 hxFin hx_pos.2.2
  have hpr := toRat_pos_bounds hp_pos.1 hp_pos.2.1 (by omega)
  have hxr := toRat_pos_bounds hx_pos.1 hxFin (by omega)
  -- Step 5: q := F64.div x p satisfies 1023 ≤ exponentField q ≤ 1531.
  let q : F64 := F64.div x p
  have hq_eq : q = F64.roundRat ((F64.toRat x).1 * ((F64.toRat p).2 : Int))
      ((F64.toRat x).2 * (F64.toRat p).1.natAbs) false := by
    change F64.div x p = _
    unfold F64.div
    have hxnan := isfinite_not_isnan hxFin
    have hpnan := isfinite_not_isnan hp_pos.2.1
    have hxinf := isfinite_not_isinf hxFin
    have hpinf := isfinite_not_isinf hp_pos.2.1
    have hpneg : ¬ ((F64.toRat p).1 < 0) := by omega
    simp only [hx_pos.1, hp_pos.1, bne_self_eq_false, hxnan, hpnan, hxinf, hpinf,
      hx_pos.2.1, hp_pos.2.2.1, Bool.false_and, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, hpneg]
  have hq_props : F64.signbit q = false ∧ F64.isfinite q = true ∧ F64.iszero q = false ∧
      1023 ≤ F64.exponentField q ∧ F64.exponentField q ≤ 1531 := by
    rw [hq_eq]
    have hd_pos : 0 < (F64.toRat x).2 * (F64.toRat p).1.natAbs :=
      Nat.mul_pos hxr.1 (by omega)
    have hn_pos : 0 < (F64.toRat x).1 * ((F64.toRat p).2 : Int) :=
      Int.mul_pos hxr.2.1 (Int.natCast_pos.mpr hpr.1)
    have habs : ((F64.toRat x).1 * ((F64.toRat p).2 : Int)).natAbs =
        (F64.toRat x).1.natAbs * (F64.toRat p).2 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hlo_q : (F64.toRat x).2 * (F64.toRat p).1.natAbs * 2 ^ 0 ≤
        ((F64.toRat x).1 * ((F64.toRat p).2 : Int)).natAbs := by
      rw [habs, Nat.pow_zero, Nat.mul_one, Nat.mul_comm (F64.toRat x).2]
      exact hpx.2
    have hhi_q : ((F64.toRat x).1 * ((F64.toRat p).2 : Int)).natAbs <
        ((F64.toRat x).2 * (F64.toRat p).1.natAbs) * 2 ^ 508 := by
      rw [habs]
      have h1 : (F64.toRat x).1.natAbs * (F64.toRat p).2 <
          ((F64.toRat x).2 * 2 ^ (F64.exponentField x - 1023 + 1)) * (F64.toRat p).2 :=
        Nat.mul_lt_mul_of_pos_right hxr.2.2.2 hpr.1
      have h2 : 2 ^ (F64.exponentField x - 1023 + 1) ≤ 2 ^ 511 :=
        two_pow_le_iff.mpr (by omega)
      have h3 : ((F64.toRat x).2 * 2 ^ (F64.exponentField x - 1023 + 1)) * (F64.toRat p).2 ≤
          ((F64.toRat x).2 * 2 ^ 511) * (F64.toRat p).2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      have h4 : (F64.toRat p).2 * 2 ^ 3 ≤ (F64.toRat p).1.natAbs :=
        Nat.le_trans (Nat.mul_le_mul_left _ (two_pow_le_iff.mpr (by omega))) hpr.2.2.1
      have h5 : ((F64.toRat x).2 * 2 ^ 511) * (F64.toRat p).2 =
          (F64.toRat x).2 * ((F64.toRat p).2 * 2 ^ 3) * 2 ^ 508 := by
        have hpow511 : 2 ^ 511 = 2 ^ 3 * 2 ^ 508 := by rw [← Nat.pow_add]
        calc
          ((F64.toRat x).2 * 2 ^ 511) * (F64.toRat p).2
              = ((F64.toRat x).2 * (2 ^ 3 * 2 ^ 508)) * (F64.toRat p).2 := by rw [hpow511]
          _ = (((F64.toRat x).2 * 2 ^ 3) * 2 ^ 508) * (F64.toRat p).2 := by rw [← Nat.mul_assoc (F64.toRat x).2]
          _ = (((F64.toRat x).2 * 2 ^ 3) * (F64.toRat p).2) * 2 ^ 508 := by rw [Nat.mul_right_comm]
          _ = ((F64.toRat x).2 * (2 ^ 3 * (F64.toRat p).2)) * 2 ^ 508 := by
                rw [Nat.mul_assoc (F64.toRat x).2 (2 ^ 3) (F64.toRat p).2]
          _ = (F64.toRat x).2 * ((F64.toRat p).2 * 2 ^ 3) * 2 ^ 508 := by rw [Nat.mul_comm (2 ^ 3)]
      have h6 : (F64.toRat x).2 * ((F64.toRat p).2 * 2 ^ 3) * 2 ^ 508 ≤
          (F64.toRat x).2 * (F64.toRat p).1.natAbs * 2 ^ 508 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h3 (by rw [h5]; exact h6))
    exact roundRat_pos_bounds hd_pos hn_pos hlo_q hhi_q (by omega)
  -- Step 6: r := F64.round q .RoundNearest satisfies 1023 ≤ exponentField r ≤ 1533.
  let r : F64 := F64.round q .RoundNearest
  have hqr := toRat_pos_bounds hq_props.1 hq_props.2.1 hq_props.2.2.2.1
  let qdiv := (F64.toRat q).1.natAbs / (F64.toRat q).2
  let qrem := (F64.toRat q).1.natAbs % (F64.toRat q).2
  let qinc : Bool := 2 * qrem > (F64.toRat q).2 || (2 * qrem == (F64.toRat q).2 && qdiv % 2 == 1)
  let mag : Nat := qdiv + if qinc then 1 else 0
  have hqdiv_lo : 1 ≤ qdiv := by
    apply (Nat.le_div_iff_mul_le hqr.1).mpr
    have h1 : (F64.toRat q).2 * 1 ≤ (F64.toRat q).2 * 2 ^ (F64.exponentField q - 1023) :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by decide))
    rw [Nat.mul_one] at h1
    rw [Nat.one_mul]
    exact Nat.le_trans h1 hqr.2.2.1
  have hqdiv_hi : qdiv < 2 ^ 509 := by
    apply (Nat.div_lt_iff_lt_mul hqr.1).mpr
    have hpow : 2 ^ (F64.exponentField q - 1023 + 1) ≤ 2 ^ 509 :=
      two_pow_le_iff.mpr (by omega)
    have h1 : (F64.toRat q).1.natAbs < (F64.toRat q).2 * 2 ^ 509 :=
      Nat.lt_of_lt_of_le hqr.2.2.2 (Nat.mul_le_mul_left _ hpow)
    simpa [Nat.mul_comm] using h1
  have hmag_lo : 1 ≤ mag := Nat.le_trans hqdiv_lo (Nat.le_add_right _ _)
  have hmag_hi : mag < 2 ^ 510 := by
    have hstep : mag ≤ qdiv + 1 := by
      dsimp only [mag]
      cases qinc <;> simp
    have hle509 : qdiv + 1 ≤ 2 ^ 509 := Nat.succ_le_of_lt hqdiv_hi
    have hlt510 : 2 ^ 509 < 2 ^ 510 := two_pow_lt_iff.mpr (by decide)
    exact Nat.lt_of_le_of_lt (Nat.le_trans hstep hle509) hlt510
  have hr_eq : r = F64.roundRat (Int.ofNat mag) 1 false := by
    have hqnan := isfinite_not_isnan hq_props.2.1
    have hqinf := isfinite_not_isinf hq_props.2.1
    have hmag0 : (mag == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hmag_lo)
    have h1 : r = (if F64.isnan q then F64.ofBits (Nat.lor (F64.toBits q) 0x0008000000000000)
        else if F64.isinf q then q
        else if mag == 0 then F64.zero (F64.signbit q)
        else F64.ofInt (if F64.signbit q then -Int.ofNat mag else Int.ofNat mag)) := rfl
    rw [h1]
    simp only [hqnan, hqinf, hmag0, hq_props.1, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hr_props : F64.signbit r = false ∧ F64.isfinite r = true ∧ F64.iszero r = false ∧
      1023 ≤ F64.exponentField r ∧ F64.exponentField r ≤ 1533 := by
    rw [hr_eq]
    have hlo_r : 1 * 2 ^ 0 ≤ (Int.ofNat mag).natAbs := by simpa using hmag_lo
    have hhi_r : (Int.ofNat mag).natAbs < 1 * 2 ^ 510 := by simpa using hmag_hi
    exact roundRat_pos_bounds (by decide) (Int.natCast_pos.mpr hmag_lo) hlo_r hhi_r (by omega)
  -- Step 7: y := F64.mul r p is finite and nonzero (exponentField y ≤ 2045 < 2047).
  let y : F64 := F64.mul r p
  have hrr := toRat_pos_bounds hr_props.1 hr_props.2.1 hr_props.2.2.2.1
  have hy_eq : y = F64.roundRat ((F64.toRat r).1 * (F64.toRat p).1)
      ((F64.toRat r).2 * (F64.toRat p).2) false := by
    change F64.mul r p = _
    unfold F64.mul
    have hrnan := isfinite_not_isnan hr_props.2.1
    have hpnan := isfinite_not_isnan hp_pos.2.1
    have hrinf := isfinite_not_isinf hr_props.2.1
    have hpinf := isfinite_not_isinf hp_pos.2.1
    simp only [hr_props.1, hp_pos.1, bne_self_eq_false, hrnan, hpnan, hrinf, hpinf,
      hr_props.2.2.1, hp_pos.2.2.1, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hy_props : F64.signbit y = false ∧ F64.isfinite y = true ∧ F64.iszero y = false ∧
      1023 + 0 ≤ F64.exponentField y ∧ F64.exponentField y ≤ 1023 + 1022 := by
    rw [hy_eq]
    have hd_pos : 0 < (F64.toRat r).2 * (F64.toRat p).2 := Nat.mul_pos hrr.1 hpr.1
    have hn_pos : 0 < (F64.toRat r).1 * (F64.toRat p).1 := Int.mul_pos hrr.2.1 hpr.2.1
    have habs : ((F64.toRat r).1 * (F64.toRat p).1).natAbs =
        (F64.toRat r).1.natAbs * (F64.toRat p).1.natAbs := Int.natAbs_mul _ _
    have hlo_y : ((F64.toRat r).2 * (F64.toRat p).2) * 2 ^ 0 ≤
        ((F64.toRat r).1 * (F64.toRat p).1).natAbs := by
      rw [habs, Nat.pow_zero, Nat.mul_one]
      have h1 : (F64.toRat r).2 ≤ (F64.toRat r).1.natAbs := by
        have hm := Nat.mul_le_mul_left (F64.toRat r).2 (Nat.pow_pos (a := 2) (n := F64.exponentField r - 1023) (by decide))
        rw [Nat.mul_one] at hm
        exact Nat.le_trans hm hrr.2.2.1
      have h2 : (F64.toRat p).2 ≤ (F64.toRat p).1.natAbs := by
        have hm := Nat.mul_le_mul_left (F64.toRat p).2 (Nat.pow_pos (a := 2) (n := F64.exponentField p - 1023) (by decide))
        rw [Nat.mul_one] at hm
        exact Nat.le_trans hm hpr.2.2.1
      exact Nat.mul_le_mul h1 h2
    have hhi_y : ((F64.toRat r).1 * (F64.toRat p).1).natAbs <
        ((F64.toRat r).2 * (F64.toRat p).2) * 2 ^ 1022 := by
      rw [habs]
      have h1 : (F64.toRat r).1.natAbs < (F64.toRat r).2 * 2 ^ 511 :=
        Nat.lt_of_lt_of_le hrr.2.2.2 (Nat.mul_le_mul_left _ (two_pow_le_iff.mpr (by omega)))
      have h2 : (F64.toRat p).1.natAbs < (F64.toRat p).2 * 2 ^ 511 :=
        Nat.lt_of_lt_of_le hpr.2.2.2 (Nat.mul_le_mul_left _ (two_pow_le_iff.mpr (by omega)))
      have hp_nat_pos : 0 < (F64.toRat p).1.natAbs := by omega
      have h3a : (F64.toRat r).1.natAbs * (F64.toRat p).1.natAbs <
          ((F64.toRat r).2 * 2 ^ 511) * (F64.toRat p).1.natAbs :=
        Nat.mul_lt_mul_of_pos_right h1 hp_nat_pos
      have h3b : ((F64.toRat r).2 * 2 ^ 511) * (F64.toRat p).1.natAbs <
          ((F64.toRat r).2 * 2 ^ 511) * ((F64.toRat p).2 * 2 ^ 511) :=
        Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos hrr.1 (Nat.two_pow_pos 511))
      have h3 := Nat.lt_trans h3a h3b
      have h4 : ((F64.toRat r).2 * 2 ^ 511) * ((F64.toRat p).2 * 2 ^ 511) =
          ((F64.toRat r).2 * (F64.toRat p).2) * 2 ^ 1022 := by
        have : 2 ^ 511 * 2 ^ 511 = 2 ^ 1022 := by rw [← Nat.pow_add]
        calc
          ((F64.toRat r).2 * 2 ^ 511) * ((F64.toRat p).2 * 2 ^ 511)
              = ((F64.toRat r).2 * (F64.toRat p).2) * (2 ^ 511 * 2 ^ 511) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = ((F64.toRat r).2 * (F64.toRat p).2) * 2 ^ 1022 := by rw [this]
      rw [h4] at h3
      exact h3
    exact roundRat_pos_bounds hd_pos hn_pos hlo_y hhi_y (by omega)
  -- Step 8: Conclude roundDigitsNeg x p .RoundNearest = y and F64.iszero y = false.
  unfold roundDigitsNeg roundStep
  simp only [hxFin, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change F64.iszero (if !F64.isfinite y then _ else y) = false
  simp only [hy_props.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact hy_props.2.2.1

end JuliaLean.ParsePrint.RoundDigits
