import JuliaLean.Proofs.base.math.MathCovRows
import JuliaLean.Proofs.base.special.trig
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.complex.ieee.binary64_reciprocal

namespace JuliaLean.MathCov

open JuliaLean.Registry
open JuliaLean.Promotion JuliaLean.MathCov.FP
open JuliaLean.Derived.Topic4.Group21 (trigAbsIsFinite)
open JuliaLean.Float JuliaLean.Reasonable
open JuliaLean.Derived.Topic10.Group1
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofMisc
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits
open JuliaLean.Derived.Topic10.Group1.Scalar.RoundMono

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- For finite IEEE inputs, cosc's generic branch receives values from both
trigonometric callees. The remaining reasonable-tier obligation is numerical. -/
theorem coscFiniteInputReturns (T : FTy) (x : FV T)
    (hT : T = .f32 ∨ T = .f64) (hx : x.isfinite = true) :
    ∃ y, TrigMisc.cosc T x = .ok y := by
  have ha : (abs x).isfinite = true := (trigAbsIsFinite x).trans hx
  have hc : ∃ c, TrigPi.cospi T x = .ok c := by
    simp only [TrigPi.cospi, ha, Bool.not_true, Bool.false_eq_true, ite_false]
    split <;> exact ⟨_, rfl⟩
  have hs : ∃ s, TrigPi.sinpi T x = .ok s := by
    simp only [TrigPi.sinpi, ha, Bool.not_true, Bool.false_eq_true, ite_false]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := hc
  obtain ⟨s, hs⟩ := hs
  have hgeneric : ∃ y, TrigMisc.coscGeneric T x = .ok y := by
    simp only [TrigMisc.coscGeneric, hc, hs]
    exact ⟨_, rfl⟩
  have hpoly (polys : List (FV T × List (FV T))) :
      ∃ y, TrigMisc.cosCardinalEval T x polys = .ok y := by
    unfold TrigMisc.cosCardinalEval
    dsimp only
    split
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · exact hgeneric
    · split
      · exact ⟨_, rfl⟩
      · exact hgeneric
  rcases hT with rfl | rfl <;> exact hpoly _

section CoscReasonableProof

open scoped Rat

private def MagLeDyadic {f : Fmt} (c p : Nat) (x : Fl f) : Prop :=
  x.isfinite = true ∧ x.toRat.1.natAbs ≤ x.toRat.2 * (c * 2 ^ p)

private instance {f : Fmt} (c p : Nat) (x : Fl f) : Decidable (MagLeDyadic c p x) :=
  inferInstanceAs (Decidable (_ ∧ _))

private abbrev MagLe {f : Fmt} (p : Nat) (x : Fl f) : Prop :=
  MagLeDyadic 1 p x

private abbrev exactValFl {f : Fmt} (x : Fl f) : Rat :=
  x.toRat.1 /. (x.toRat.2 : Int)

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by grind
private theorem rat_zero_sub (a : Rat) : 0 - a = -a := by grind
private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind

private theorem rat_natCast_eq_divInt (B : Nat) : (B : Rat) = (B : Int) /. 1 := by
  rw [← Rat.intCast_natCast]
  exact Rat.mk_eq_divInt (num := (B : Int)) (den := 1) (nz := by decide) (c := Nat.coprime_one_right _)

private theorem rat_unitError64_nonneg : (0 : Rat) ≤ unitError64 :=
  Rat.divInt_nonneg (by decide) (by decide)

private theorem rat_unit_underflow_le_one (B : Nat) (hB : B ≤ 2 ^ 51) :
    (B : Rat) * unitError64 + underflowError64 ≤ (1 : Rat) := by
  rw [rat_natCast_eq_divInt B]
  unfold unitError64 underflowError64
  have hp52 : (0 : Int) < ((2 ^ 52 : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos 52)
  have hp1074 : (0 : Int) < ((2 ^ 1074 : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos 1074)
  rw [Rat.divInt_mul_divInt, Int.mul_one, Int.one_mul,
    Rat.divInt_add_divInt _ _ (by omega) (by omega),
    show (1 : Rat) = (1 : Int) /. 1 by decide,
    divInt_le_divInt_of_pos (Int.mul_pos hp52 hp1074) (by decide), Int.mul_one, Int.one_mul]
  have hB' : (B : Int) ≤ ((2 ^ 51 : Nat) : Int) := Int.ofNat_le.mpr hB
  have hmul : (B : Int) * ((2 ^ 1074 : Nat) : Int) ≤ ((2 ^ 51 : Nat) : Int) * ((2 ^ 1074 : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right hB' (Int.le_of_lt hp1074)
  have h52 : ((2 ^ 52 : Nat) : Int) = 2 * ((2 ^ 51 : Nat) : Int) := by decide
  have h2le : (2 : Int) ≤ ((2 ^ 1074 : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 1074))
  have hsmall : ((2 ^ 52 : Nat) : Int) ≤ ((2 ^ 51 : Nat) : Int) * ((2 ^ 1074 : Nat) : Int) := by
    have h' := Int.mul_le_mul_of_nonneg_left h2le (by decide : (0 : Int) ≤ ((2 ^ 51 : Nat) : Int))
    omega
  rw [h52]
  have hmul2 : 2 * ((2 ^ 51 : Nat) : Int) * ((2 ^ 1074 : Nat) : Int) =
      ((2 ^ 51 : Nat) : Int) * ((2 ^ 1074 : Nat) : Int) + ((2 ^ 51 : Nat) : Int) * ((2 ^ 1074 : Nat) : Int) := by
    omega
  omega

private theorem rat_unit_underflow_le_nine :
    ((2 ^ 55 : Nat) : Rat) * unitError64 + underflowError64 ≤ (9 : Rat) := by
  rw [rat_natCast_eq_divInt (2 ^ 55)]
  unfold unitError64 underflowError64
  have hp52 : (0 : Int) < ((2 ^ 52 : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos 52)
  have hp1074 : (0 : Int) < ((2 ^ 1074 : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos 1074)
  rw [Rat.divInt_mul_divInt, Int.mul_one, Int.one_mul,
    Rat.divInt_add_divInt _ _ (by omega) (by omega),
    show (9 : Rat) = (9 : Int) /. 1 by decide,
    divInt_le_divInt_of_pos (Int.mul_pos hp52 hp1074) (by decide), Int.mul_one, Int.one_mul]
  have h55 : ((2 ^ 55 : Nat) : Int) = 8 * ((2 ^ 52 : Nat) : Int) := by decide
  have h1le : (1 : Int) ≤ ((2 ^ 1074 : Nat) : Int) := Int.ofNat_le.mpr (Nat.two_pow_pos 1074)
  have hle : ((2 ^ 52 : Nat) : Int) ≤ ((2 ^ 52 : Nat) : Int) * ((2 ^ 1074 : Nat) : Int) := by
    have := Int.mul_le_mul_of_nonneg_left h1le (Int.le_of_lt hp52)
    simpa only [Int.mul_one] using this
  rw [h55]
  have h8 : 8 * ((2 ^ 52 : Nat) : Int) * ((2 ^ 1074 : Nat) : Int) =
      8 * (((2 ^ 52 : Nat) : Int) * ((2 ^ 1074 : Nat) : Int)) := by rw [Int.mul_assoc]
  omega

private theorem fl_neg_magnitude {f : Fmt} (x : Fl f) : x.neg.magnitude = x.magnitude := by
  have hd : 2 ^ (f.eb + f.sb) ∣ 2 ^ f.width := by
    refine ⟨2, ?_⟩
    simp [Fmt.width, Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
  simp only [Fl.neg]
  split
  · rename_i hs
    have hle : 2 ^ (f.eb + f.sb) ≤ x.toBits := of_decide_eq_true hs
    simp only [Fl.magnitude, Fl.ofBits, Fl.toBits, Nat.mod_mod_of_dvd _ hd]
    calc
      (x.toBits - 2 ^ (f.eb + f.sb)) % 2 ^ (f.eb + f.sb) =
          (x.toBits - 2 ^ (f.eb + f.sb) + 2 ^ (f.eb + f.sb)) %
            2 ^ (f.eb + f.sb) := by simp
      _ = x.toBits % 2 ^ (f.eb + f.sb) := by rw [Nat.sub_add_cancel hle]
  · simp only [Fl.magnitude, Fl.ofBits, Fl.toBits, Nat.mod_mod_of_dvd _ hd]
    simp

private theorem roundQuotient_le_of_le (a b Q : Nat) (hb : 0 < b) (h : a ≤ b * Q) :
    Fl.roundQuotient a b ≤ Q := by
  unfold Fl.roundQuotient
  dsimp only
  have hdiv : a / b ≤ Q := (Nat.div_le_iff_le_mul_add_pred hb).mpr (by omega)
  by_cases hlt : a / b < Q
  · split <;> omega
  · have heq : a / b = Q := by omega
    have hrem_eq := Nat.div_add_mod a b
    rw [heq] at hrem_eq
    have hrem : a % b = 0 := by omega
    simp only [hrem, Nat.mul_zero, Nat.not_lt_zero, decide_false, Bool.false_or]
    have hzero : (0 == b) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hzero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, heq, Nat.le_refl]

private theorem fl_zero_magLeDyadic (f : Fmt) (hf : f = single ∨ f = double)
    (c p : Nat) (s : Bool) : MagLeDyadic c p (Fl.zero s : Fl f) := by
  have hz : (Fl.zero s : Fl f).isfinite = true ∧ (Fl.zero s : Fl f).toRat.1 = 0 := by
    rcases hf with rfl | rfl <;> cases s <;> decide
  exact ⟨hz.1, by rw [hz.2]; simp⟩

private theorem fl_packRounded_dyadic (f : Fmt) (hf : f = single ∨ f = double)
    (neg : Bool) (q : Nat) (k : Int) (c p : Nat)
    (hq : q ≤ 2 ^ (f.sb + 1))
    (hlo : 1 - (f.bias : Int) - f.sb ≤ k)
    (hexp : (if q ≥ 2 ^ (f.sb + 1) then k + 1 else k) + f.bias + f.sb < f.emax)
    (hsub : q < 2 ^ f.sb → k = 1 - (f.bias : Int) - f.sb)
    (hval : if k ≥ 0 then q * 2 ^ k.toNat ≤ c * 2 ^ p else q ≤ 2 ^ (-k).toNat * (c * 2 ^ p)) :
    MagLeDyadic c p (Fl.packRounded neg q k : Fl f) := by
  unfold Fl.packRounded
  by_cases hq0 : q = 0
  · simp only [hq0, beq_self_eq_true, ↓reduceIte]
    exact fl_zero_magLeDyadic f hf c p neg
  · simp only [beq_eq_false_iff_ne.mpr hq0, Bool.false_eq_true, ↓reduceIte]
    have hnotov : ¬ ((if q ≥ 2 ^ (f.sb + 1) then k + 1 else k) + f.bias + f.sb ≥ f.emax) := by
      omega
    rw [if_neg hnotov]
    let carry := q ≥ 2 ^ (f.sb + 1)
    let m := if carry then q / 2 else q
    let kp := if carry then k + 1 else k
    let e := kp + f.bias + f.sb
    have hm_lt : m < 2 ^ (f.sb + 1) := by
      dsimp only [m, carry]
      by_cases hc : q ≥ 2 ^ (f.sb + 1)
      · rw [if_pos hc]
        have heq : q = 2 ^ (f.sb + 1) := by omega
        rw [heq, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      · rw [if_neg hc]; omega
    have hmkp_val : if kp ≥ 0 then m * 2 ^ kp.toNat ≤ c * 2 ^ p
        else m ≤ 2 ^ (-kp).toNat * (c * 2 ^ p) := by
      dsimp only [m, kp, carry]
      by_cases hc : q ≥ 2 ^ (f.sb + 1)
      · simp only [hc, ↓reduceIte]
        have heq : q = 2 ^ (f.sb + 1) := by omega
        have hq2 : q / 2 = 2 ^ f.sb := by
          rw [heq, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        rw [hq2]
        by_cases hk : k ≥ 0
        · simp only [hk, ↓reduceIte] at hval
          have hk1 : k + 1 ≥ 0 := by omega
          simp only [hk1, ↓reduceIte]
          rw [show (k + 1).toNat = k.toNat + 1 by omega,
            Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm, ← Nat.pow_succ, ← heq]
          exact hval
        · simp only [hk, ↓reduceIte] at hval
          by_cases hk1 : k + 1 ≥ 0
          · simp only [hk1, ↓reduceIte]
            have hkn : k = -1 := by omega
            subst hkn
            simp only [Int.add_left_neg, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
            simp only [show (-(-1 : Int)).toNat = 1 by decide, Nat.pow_one] at hval
            rw [heq, Nat.pow_succ] at hval
            omega
          · simp only [hk1, ↓reduceIte]
            have hpow : 2 ^ (-k).toNat = 2 ^ (-(k + 1)).toNat * 2 := by
              rw [← Nat.pow_succ]; congr 1; omega
            rw [hpow, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc, heq, Nat.pow_succ] at hval
            omega
      · simp only [hc, ↓reduceIte]; exact hval
    have heb : 2 ^ f.eb = f.emax + 1 := by rcases hf with rfl | rfl <;> decide
    by_cases hms : m < 2 ^ f.sb
    · have hnotc : ¬ q ≥ 2 ^ (f.sb + 1) := by
        intro hc
        have : m = 2 ^ f.sb := by
          dsimp only [m, carry]; simp only [hc, ↓reduceIte]
          have : q = 2 ^ (f.sb + 1) := by omega
          rw [this, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        omega
      have hkeq : kp = 1 - (f.bias : Int) - f.sb := by
        dsimp only [kp, carry]; simp only [hnotc, ↓reduceIte]
        exact hsub (by simpa only [m, carry, hnotc, ↓reduceIte] using hms)
      have hpack : Fl.ofBits ((if neg then 2 ^ (f.eb + f.sb) else 0) +
          (if m < 2 ^ f.sb then m else e.toNat * 2 ^ f.sb + (m - 2 ^ f.sb))) =
          (floatCheckFlPack neg 0 m : Fl f) := by
        simp only [hms, ↓reduceIte]; unfold floatCheckFlPack; simp only [Nat.zero_mul, Nat.zero_add]
      change MagLeDyadic c p (Fl.ofBits ((if neg then 2 ^ (f.eb + f.sb) else 0) +
          (if m < 2 ^ f.sb then m else e.toNat * 2 ^ f.sb + (m - 2 ^ f.sb))))
      rw [hpack]
      obtain ⟨_, he0, hfr⟩ := floatCheckFlPackParts (f := f) neg 0 m (by omega) hms
      have hfin : (floatCheckFlPack neg 0 m : Fl f).isfinite = true := by
        simp only [Fl.isfinite, he0, bne_iff_ne]
        rcases hf with rfl | rfl <;> decide
      have hrat := floatCheckFlRatAbs f (floatCheckFlPack neg 0 m) hfin
      simp only [he0, hfr, beq_self_eq_true, ↓reduceIte, Nat.add_zero] at hrat
      have hnegkp : ¬ (1 - (f.bias : Int) - f.sb ≥ 0) := by rcases hf with rfl | rfl <;> decide
      simp only [hnegkp, ↓reduceIte] at hrat
      rw [hkeq] at hmkp_val
      simp only [hnegkp, ↓reduceIte] at hmkp_val
      refine ⟨hfin, ?_⟩
      have h1 := congrArg Prod.fst hrat
      have h2 := congrArg Prod.snd hrat
      dsimp only at h1 h2
      rw [h1, h2]
      exact hmkp_val
    · have hmge : 2 ^ f.sb ≤ m := by omega
      have hepos : 1 ≤ e := by
        dsimp only [e, kp, carry]; split <;> omega
      have helt : e.toNat < f.emax := by dsimp only [e, kp, carry] at *; omega
      have hpack : Fl.ofBits ((if neg then 2 ^ (f.eb + f.sb) else 0) +
          (if m < 2 ^ f.sb then m else e.toNat * 2 ^ f.sb + (m - 2 ^ f.sb))) =
          (floatCheckFlPack neg e.toNat (m - 2 ^ f.sb) : Fl f) := by
        rw [if_neg hms]; rfl
      change MagLeDyadic c p (Fl.ofBits ((if neg then 2 ^ (f.eb + f.sb) else 0) +
          (if m < 2 ^ f.sb then m else e.toNat * 2 ^ f.sb + (m - 2 ^ f.sb))))
      rw [hpack]
      obtain ⟨_, hef, hfr⟩ := floatCheckFlPackParts (f := f) neg e.toNat (m - 2 ^ f.sb)
        (by omega) (by rw [Nat.pow_succ] at hm_lt; omega)
      have hfin : (floatCheckFlPack neg e.toNat (m - 2 ^ f.sb) : Fl f).isfinite = true := by
        simp only [Fl.isfinite, hef, bne_iff_ne]; omega
      have hrat := floatCheckFlRatAbs f (floatCheckFlPack neg e.toNat (m - 2 ^ f.sb)) hfin
      have hene : (e.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hpeq : (e.toNat : Int) - f.bias - f.sb = kp := by dsimp only [e]; omega
      have hmeq : m - 2 ^ f.sb + 2 ^ f.sb = m := Nat.sub_add_cancel hmge
      simp only [hef, hfr, hene, Bool.false_eq_true, ↓reduceIte, hpeq, hmeq] at hrat
      refine ⟨hfin, ?_⟩
      by_cases hkp : kp ≥ 0
      · rw [if_pos hkp] at hrat hmkp_val
        have h1 := congrArg Prod.fst hrat
        have h2 := congrArg Prod.snd hrat
        dsimp only at h1 h2
        rw [h1, h2, Nat.one_mul]
        exact hmkp_val
      · rw [if_neg hkp] at hrat hmkp_val
        have h1 := congrArg Prod.fst hrat
        have h2 := congrArg Prod.snd hrat
        dsimp only at h1 h2
        rw [h1, h2]
        exact hmkp_val

private theorem fl_roundRat_le_dyadic (f : Fmt) (hf : f = single ∨ f = double)
    (n : Int) (d c p : Nat) (s : Bool)
    (hd : 0 < d) (hc : 0 < c) (hcsb : c.log2 ≤ f.sb) (hcp : c.log2 + p ≤ f.bias)
    (h : n.natAbs ≤ d * (c * 2 ^ p)) :
    MagLeDyadic c p (Fl.roundRat n d s : Fl f) := by
  unfold Fl.roundRat
  rw [if_neg (by simp only [beq_iff_eq]; omega)]
  by_cases hn : n = 0
  · rw [if_pos (by simp [hn])]
    exact fl_zero_magLeDyadic f hf c p s
  · rw [if_neg (by simp [hn])]
    dsimp only
    let e := Fl.floorLog2Rat n.natAbs d
    have hclt : c < 2 ^ (c.log2 + 1) := Nat.lt_log2_self
    have hcle : 2 ^ c.log2 ≤ c := Nat.log2_self_le (by omega)
    have hele : e ≤ (c.log2 + p : Int) := by
      have hnorm := floatCheckFloorLog2NormalizedNat n.natAbs d (by omega) (by omega)
      change (if e ≥ 0 then d * 2 ^ e.toNat ≤ n.natAbs ∧ n.natAbs < 2 * (d * 2 ^ e.toNat)
        else d ≤ n.natAbs * 2 ^ (-e).toNat ∧ n.natAbs * 2 ^ (-e).toNat < 2 * d) at hnorm
      by_cases hgt : e ≥ (c.log2 + p + 1 : Int)
      · rw [if_pos (by omega)] at hnorm
        have hpow : 2 ^ (c.log2 + p + 1) ≤ 2 ^ e.toNat :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hlt1 : c * 2 ^ p < 2 ^ (c.log2 + p + 1) := by
          calc c * 2 ^ p < 2 ^ (c.log2 + 1) * 2 ^ p := Nat.mul_lt_mul_of_pos_right hclt (Nat.two_pow_pos _)
            _ = 2 ^ (c.log2 + p + 1) := by rw [← Nat.pow_add]; congr 1; omega
        have h1 : d * 2 ^ (c.log2 + p + 1) ≤ d * 2 ^ e.toNat := Nat.mul_le_mul_left d hpow
        have h2 : d * (c * 2 ^ p) < d * 2 ^ (c.log2 + p + 1) := Nat.mul_lt_mul_of_pos_left hlt1 hd
        omega
      · omega
    have hbias_emax : (f.bias : Int) < (f.emax : Int) - f.bias := by
      rcases hf with rfl | rfl <;> decide
    have hnotov : ¬ (e ≥ (f.emax : Int) - f.bias) := by omega
    rw [if_neg hnotov]
    by_cases htiny : e < -((f.bias : Int) + f.sb) - 1
    · rw [if_pos htiny]
      exact fl_zero_magLeDyadic f hf c p (decide (n < 0))
    · rw [if_neg htiny]
      let k := max (e - f.sb) (1 - (f.bias : Int) - f.sb)
      let scaled := if k ≥ 0 then (n.natAbs, d * 2 ^ k.toNat) else (n.natAbs * 2 ^ (-k).toNat, d)
      let q := Fl.roundQuotient scaled.1 scaled.2
      have hqbound : q ≤ 2 ^ (f.sb + 1) :=
        floatCheckFlScaledRoundedBound n.natAbs d f.sb (by omega) (by omega) k (Int.le_max_left _ _)
      have hsub : q < 2 ^ f.sb → k = 1 - (f.bias : Int) - f.sb := by
        intro hqsmall
        apply Classical.byContradiction
        intro hne
        have hkeq : k = e - f.sb := by dsimp only [k] at hne ⊢; omega
        have hqlo := floatCheckFlScaledRoundedLower n.natAbs d f.sb (by omega) (by omega)
        change 2 ^ f.sb ≤ Fl.roundQuotient
          (if e - f.sb ≥ 0 then (n.natAbs, d * 2 ^ (e - f.sb).toNat)
            else (n.natAbs * 2 ^ (-(e - f.sb)).toNat, d)).1
          (if e - f.sb ≥ 0 then (n.natAbs, d * 2 ^ (e - f.sb).toNat)
            else (n.natAbs * 2 ^ (-(e - f.sb)).toNat, d)).2 at hqlo
        have hqq : q = Fl.roundQuotient
          (if e - f.sb ≥ 0 then (n.natAbs, d * 2 ^ (e - f.sb).toNat)
            else (n.natAbs * 2 ^ (-(e - f.sb)).toNat, d)).1
          (if e - f.sb ≥ 0 then (n.natAbs, d * 2 ^ (e - f.sb).toNat)
            else (n.natAbs * 2 ^ (-(e - f.sb)).toNat, d)).2 := by
          dsimp only [q, scaled]; rw [hkeq]
        omega
      by_cases heeq : e = (c.log2 + p : Int)
      · have hkeq : k = (c.log2 + p : Int) - f.sb := by
          dsimp only [k]; rw [heeq]
          have : (1 : Int) - f.bias ≤ 0 := by rcases hf with rfl | rfl <;> decide
          omega
        let Q := c * 2 ^ (f.sb - c.log2)
        have hQlt : Q < 2 ^ (f.sb + 1) := by
          dsimp only [Q]
          calc c * 2 ^ (f.sb - c.log2) < 2 ^ (c.log2 + 1) * 2 ^ (f.sb - c.log2) :=
                Nat.mul_lt_mul_of_pos_right hclt (Nat.two_pow_pos _)
            _ = 2 ^ (f.sb + 1) := by rw [← Nat.pow_add]; congr 1; omega
        have hqQ : q ≤ Q := by
          dsimp only [q, scaled]
          by_cases hk : k ≥ 0
          · rw [if_pos hk]
            apply roundQuotient_le_of_le _ _ _ (Nat.mul_pos hd (Nat.two_pow_pos _))
            have hpow : 2 ^ k.toNat * 2 ^ (f.sb - c.log2) = 2 ^ p := by
              rw [← Nat.pow_add]; congr 1; omega
            calc n.natAbs ≤ d * (c * 2 ^ p) := h
              _ = d * (c * (2 ^ k.toNat * 2 ^ (f.sb - c.log2))) := by rw [hpow]
              _ = d * 2 ^ k.toNat * Q := by dsimp only [Q]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          · rw [if_neg hk]
            apply roundQuotient_le_of_le _ _ _ hd
            have hpow : 2 ^ p * 2 ^ (-k).toNat = 2 ^ (f.sb - c.log2) := by
              rw [← Nat.pow_add]; congr 1; omega
            calc n.natAbs * 2 ^ (-k).toNat ≤ d * (c * 2 ^ p) * 2 ^ (-k).toNat :=
                  Nat.mul_le_mul_right _ h
              _ = d * (c * (2 ^ p * 2 ^ (-k).toNat)) := by simp only [Nat.mul_assoc]
              _ = d * Q := by rw [hpow]
        apply fl_packRounded_dyadic f hf (decide (n < 0)) q k c p hqbound (Int.le_max_right _ _)
        · rw [if_neg (by omega)]; omega
        · exact hsub
        · by_cases hk : k ≥ 0
          · rw [if_pos hk]
            have hpow : 2 ^ (f.sb - c.log2) * 2 ^ k.toNat = 2 ^ p := by
              rw [← Nat.pow_add]; congr 1; omega
            calc q * 2 ^ k.toNat ≤ Q * 2 ^ k.toNat := Nat.mul_le_mul_right _ hqQ
              _ = c * (2 ^ (f.sb - c.log2) * 2 ^ k.toNat) := by dsimp only [Q]; rw [Nat.mul_assoc]
              _ = c * 2 ^ p := by rw [hpow]
          · rw [if_neg hk]
            have hpow : 2 ^ (f.sb - c.log2) = 2 ^ (-k).toNat * 2 ^ p := by
              rw [← Nat.pow_add]; congr 1; omega
            calc q ≤ Q := hqQ
              _ = 2 ^ (-k).toNat * (c * 2 ^ p) := by
                dsimp only [Q]; rw [hpow]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      · have hlt : e ≤ (c.log2 + p : Int) - 1 := by omega
        have hkle : k ≤ (c.log2 + p : Int) - 1 - f.sb := by
          dsimp only [k]
          have : (1 : Int) - f.bias ≤ -1 := by rcases hf with rfl | rfl <;> decide
          omega
        apply fl_packRounded_dyadic f hf (decide (n < 0)) q k c p hqbound (Int.le_max_right _ _)
        · split <;> omega
        · exact hsub
        · have h2le : 2 ^ (c.log2 + p) ≤ c * 2 ^ p := by
            rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hcle
          by_cases hk : k ≥ 0
          · rw [if_pos hk]
            calc q * 2 ^ k.toNat ≤ 2 ^ (f.sb + 1) * 2 ^ k.toNat := Nat.mul_le_mul_right _ hqbound
              _ = 2 ^ (f.sb + 1 + k.toNat) := (Nat.pow_add _ _ _).symm
              _ ≤ 2 ^ (c.log2 + p) := Nat.pow_le_pow_right (by decide) (by omega)
              _ ≤ c * 2 ^ p := h2le
          · rw [if_neg hk]
            calc q ≤ 2 ^ (f.sb + 1) := hqbound
              _ ≤ 2 ^ ((-k).toNat + (c.log2 + p)) := Nat.pow_le_pow_right (by decide) (by omega)
              _ = 2 ^ (-k).toNat * 2 ^ (c.log2 + p) := Nat.pow_add _ _ _
              _ ≤ 2 ^ (-k).toNat * (c * 2 ^ p) := Nat.mul_le_mul_left _ h2le

private theorem f64_roundRat_eq_toF64 (n : Int) (d : Nat) (s : Bool) (hd : 0 < d) :
    F64.roundRat n d s = Fl.toF64 (Fl.roundRat n d s : Fl double) := by
  by_cases hn : n = 0
  · subst hn
    have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [F64.roundRat, Fl.roundRat, hd0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact (floatCheckFlToF64Zero s).symm
  · by_cases htiny : Fl.floorLog2Rat n.natAbs d < -1075
    · have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hn0 : (n == 0) = false := beq_eq_false_iff_ne.mpr hn
      have hfl : F64.floorLog2Rat n.natAbs d = Fl.floorLog2Rat n.natAbs d := rfl
      have h1 : (double.emax : Int) - double.bias = 1024 := by decide
      have h2 : -((double.bias : Int) + double.sb) - 1 = -1076 := by decide
      have hnotov1 : ¬ (Fl.floorLog2Rat n.natAbs d ≥ 1024) := by omega
      have hnotov2 : ¬ (Fl.floorLog2Rat n.natAbs d ≥ (double.emax : Int) - double.bias) := by omega
      unfold F64.roundRat Fl.roundRat
      simp only [hd0, hn0, hfl, hnotov1, htiny, hnotov2, Bool.false_eq_true, ↓reduceIte]
      by_cases htiny2 : Fl.floorLog2Rat n.natAbs d < -((double.bias : Int) + double.sb) - 1
      · simp only [htiny2, ↓reduceIte]
        exact (floatCheckFlToF64Zero (decide (n < 0))).symm
      · simp only [htiny2, ↓reduceIte]
        have heeq : Fl.floorLog2Rat n.natAbs d = -1076 := by omega
        have hkeq : max (Fl.floorLog2Rat n.natAbs d - double.sb) (1 - (double.bias : Int) - double.sb) = -1074 := by
          rw [heeq]; decide
        have hnorm := floatCheckFloorLog2NormalizedNat n.natAbs d (by omega) (by omega)
        change (if Fl.floorLog2Rat n.natAbs d ≥ 0 then
            d * 2 ^ (Fl.floorLog2Rat n.natAbs d).toNat ≤ n.natAbs ∧
              n.natAbs < 2 * (d * 2 ^ (Fl.floorLog2Rat n.natAbs d).toNat)
          else
            d ≤ n.natAbs * 2 ^ (-(Fl.floorLog2Rat n.natAbs d)).toNat ∧
              n.natAbs * 2 ^ (-(Fl.floorLog2Rat n.natAbs d)).toNat < 2 * d) at hnorm
        rw [heeq] at hnorm
        simp only [show ¬ ((-1076 : Int) ≥ 0) by decide, ↓reduceIte,
          show (-(-1076 : Int)).toNat = 1076 by decide] at hnorm
        have hlt2 : 2 * (n.natAbs * 2 ^ 1074) < d := by
          have hpow : 2 ^ 1076 = 2 ^ 1074 * 4 := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
          rw [hpow, ← Nat.mul_assoc] at hnorm
          omega
        have hrq : Fl.roundQuotient (n.natAbs * 2 ^ 1074) d = 0 := by
          unfold Fl.roundQuotient
          have hq0 : n.natAbs * 2 ^ 1074 / d = 0 := Nat.div_eq_of_lt (by omega)
          have hr0 : n.natAbs * 2 ^ 1074 % d = n.natAbs * 2 ^ 1074 := Nat.mod_eq_of_lt (by omega)
          simp only [hq0, hr0]
          have h1' : ¬ (2 * (n.natAbs * 2 ^ 1074) > d) := by omega
          have h2' : (2 * (n.natAbs * 2 ^ 1074) == d) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [h1', h2', decide_false, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        simp only [hkeq, show ¬ ((-1074 : Int) ≥ 0) by decide, ↓reduceIte,
          show (-(-1074 : Int)).toNat = 1074 by decide, hrq]
        unfold Fl.packRounded
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (floatCheckFlToF64Zero (decide (n < 0))).symm
    · exact (floatCheckFlToF64RoundRat n d s (by omega)).symm

private theorem f64_roundRat_le_dyadic (n : Int) (d c p : Nat) (s : Bool)
    (hd : 0 < d) (hc : 0 < c) (hcsb : c.log2 ≤ 52) (hcp : c.log2 + p ≤ 1023)
    (h : n.natAbs ≤ d * (c * 2 ^ p)) :
    F64.isfinite (F64.roundRat n d s) = true ∧
      (F64.toRat (F64.roundRat n d s)).1.natAbs ≤ (F64.toRat (F64.roundRat n d s)).2 * (c * 2 ^ p) := by
  rw [f64_roundRat_eq_toF64 n d s hd, (floatCheckFlToF64Classes _).1, floatCheckFlToF64Rat]
  exact fl_roundRat_le_dyadic double (Or.inr rfl) n d c p s hd hc hcsb hcp h

private theorem fl_roundRat_magLe (f : Fmt) (hf : f = single ∨ f = double)
    (n : Int) (d p : Nat) (s : Bool) (hd : 0 < d) (hp : p ≤ f.bias)
    (h : n.natAbs ≤ d * 2 ^ p) : MagLe p (Fl.roundRat n d s : Fl f) := by
  have hlog : Nat.log2 1 = 0 := rfl
  exact fl_roundRat_le_dyadic f hf n d 1 p s hd (by decide)
    (by rw [hlog]; exact Nat.zero_le _) (by rw [hlog, Nat.zero_add]; exact hp)
    (by simpa only [Nat.one_mul] using h)

private theorem f64_roundRat_magLe (n : Int) (d p : Nat) (s : Bool)
    (hd : 0 < d) (hp : p ≤ 1023) (h : n.natAbs ≤ d * 2 ^ p) :
    F64.isfinite (F64.roundRat n d s) = true ∧
      (F64.toRat (F64.roundRat n d s)).1.natAbs ≤ (F64.toRat (F64.roundRat n d s)).2 * 2 ^ p := by
  have hlog : Nat.log2 1 = 0 := rfl
  have hr := f64_roundRat_le_dyadic n d 1 p s hd (by decide)
    (by rw [hlog]; decide) (by rw [hlog, Nat.zero_add]; exact hp)
    (by simpa only [Nat.one_mul] using h)
  exact ⟨hr.1, by simpa only [Nat.one_mul] using hr.2⟩

private theorem fl_roundRat_ge_pow2 (f : Fmt) (hf : f = single ∨ f = double)
    (n : Int) (d lo : Nat) (s : Bool)
    (hd : 0 < d) (hlo : lo + 1 ≤ f.bias)
    (h : d ≤ n.natAbs * 2 ^ lo)
    (hfin : (Fl.roundRat n d s : Fl f).isfinite = true) :
    (Fl.roundRat n d s : Fl f).iszero = false ∧
      (Fl.roundRat n d s : Fl f).toRat.2 ≤ (Fl.roundRat n d s : Fl f).toRat.1.natAbs * 2 ^ lo := by
  have hn : n ≠ 0 := by intro hz; subst hz; simp at h; omega
  have hlog : -(lo : Int) ≤ Fl.floorLog2Rat n.natAbs d :=
    Reciprocal.log_lower n.natAbs d lo (by omega) (by omega) h
  have hlt : Fl.floorLog2Rat n.natAbs d < (f.emax : Int) - f.bias := by
    apply Classical.byContradiction
    intro hge
    have hov : Fl.floorLog2Rat n.natAbs d ≥ (f.emax : Int) - f.bias := by omega
    have hinf : (Fl.roundRat n d s : Fl f) = Fl.inf (decide (n < 0)) := by
      unfold Fl.roundRat
      rw [if_neg (by simp only [beq_iff_eq]; omega), if_neg (by simp [hn]), if_pos hov]
    rw [hinf] at hfin
    rcases hf with rfl | rfl <;> by_cases hnl : n < 0 <;>
      simp only [hnl, decide_true, decide_false] at hfin <;> revert hfin <;> decide
  have h1 : 1 ≤ Fl.floorLog2Rat n.natAbs d + f.bias := by omega
  by_cases htop : Fl.floorLog2Rat n.natAbs d + f.bias + 1 < f.emax
  · obtain ⟨hfin', hnz, hle, _⟩ := floatCheckFlRoundRatNormal f n d s hn (by omega) h1 htop
    have hexp_pos : 0 < (Fl.roundRat n d s : Fl f).expField := by omega
    obtain ⟨_, hrat_lo, _⟩ := floatCheckFlNormalRatBounds f (Fl.roundRat n d s) hfin' hexp_pos
      lo f.emax (by omega) (by
        have := floatCheckFlFiniteExponent f (Fl.roundRat n d s) hfin'
        rcases hf with rfl | rfl <;> simp [single, double, Fmt.bias, Fmt.emax] at * <;> omega)
    exact ⟨hnz, hrat_lo⟩
  · -- e = f.emax - f.bias - 1 = f.bias; still finite so expField = f.emax - 1 ≥ f.bias - lo
    have heeq : Fl.floorLog2Rat n.natAbs d = (f.bias : Int) := by
      rcases hf with rfl | rfl <;> simp [single, double, Fmt.bias, Fmt.emax] at * <;> omega
    have hkeq : max (Fl.floorLog2Rat n.natAbs d - f.sb) (1 - (f.bias : Int) - f.sb) =
        Fl.floorLog2Rat n.natAbs d - f.sb := by
      rcases hf with rfl | rfl <;> simp [single, double, Fmt.bias, Fmt.sb] at * <;> omega
    have hqlo := floatCheckFlScaledRoundedLower n.natAbs d f.sb (by omega) (by omega)
    let q := Fl.roundQuotient
      (if Fl.floorLog2Rat n.natAbs d - f.sb ≥ 0 then (n.natAbs, d * 2 ^ (Fl.floorLog2Rat n.natAbs d - f.sb).toNat)
        else (n.natAbs * 2 ^ (-(Fl.floorLog2Rat n.natAbs d - f.sb)).toNat, d)).1
      (if Fl.floorLog2Rat n.natAbs d - f.sb ≥ 0 then (n.natAbs, d * 2 ^ (Fl.floorLog2Rat n.natAbs d - f.sb).toNat)
        else (n.natAbs * 2 ^ (-(Fl.floorLog2Rat n.natAbs d - f.sb)).toNat, d)).2
    have hround : (Fl.roundRat n d s : Fl f) =
        Fl.packRounded (decide (n < 0)) q (Fl.floorLog2Rat n.natAbs d - f.sb) := by
      unfold Fl.roundRat
      have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hn0 : (n == 0) = false := beq_eq_false_iff_ne.mpr hn
      have hnov : ¬ (Fl.floorLog2Rat n.natAbs d ≥ (f.emax : Int) - f.bias) := by omega
      have hntiny : ¬ (Fl.floorLog2Rat n.natAbs d < -((f.bias : Int) + f.sb) - 1) := by
        rcases hf with rfl | rfl <;> simp [single, double, Fmt.bias, Fmt.sb] at * <;> omega
      simp only [hd0, hn0, hnov, hntiny, hkeq, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hq_ge : 2 ^ f.sb ≤ q := hqlo
    have hq_lt : q < 2 ^ (f.sb + 1) := by
      apply Classical.byContradiction
      intro hge
      have hcarry : q ≥ 2 ^ (f.sb + 1) := by omega
      have hinf : (Fl.roundRat n d s : Fl f) = Fl.inf (decide (n < 0)) := by
        rw [hround]; unfold Fl.packRounded
        have hq0 : (q == 0) = false := beq_eq_false_iff_ne.mpr (by have := Nat.two_pow_pos f.sb; omega)
        have hov2 : (Fl.floorLog2Rat n.natAbs d - f.sb + 1) + f.bias + f.sb ≥ f.emax := by
          rcases hf with rfl | rfl <;> simp [single, double, Fmt.bias, Fmt.emax] at * <;> omega
        simp only [hq0, hcarry, hov2, Bool.false_eq_true, ↓reduceIte]
      rw [hinf] at hfin
      rcases hf with rfl | rfl <;> by_cases hnl : n < 0 <;>
        simp only [hnl, decide_true, decide_false] at hfin <;> revert hfin <;> decide
    have hexp_val : (Fl.roundRat n d s : Fl f).expField = f.emax - 1 := by
      rw [hround]; unfold Fl.packRounded
      have hq0 : (q == 0) = false := beq_eq_false_iff_ne.mpr (by have := Nat.two_pow_pos f.sb; omega)
      have hnc : ¬ (q ≥ 2 ^ (f.sb + 1)) := by omega
      have hns : ¬ (q < 2 ^ f.sb) := by omega
      have he_eq : Fl.floorLog2Rat n.natAbs d - f.sb + f.bias + f.sb = f.emax - 1 := by
        rcases hf with rfl | rfl <;> simp [single, double, Fmt.bias, Fmt.emax] at * <;> omega
      have hnov : ¬ (Fl.floorLog2Rat n.natAbs d - f.sb + f.bias + f.sb ≥ f.emax) := by omega
      simp only [hq0, hnc, hns, hnov, Bool.false_eq_true, ↓reduceIte]
      have hpack : Fl.ofBits ((if decide (n < 0) then 2 ^ (f.eb + f.sb) else 0) +
          ((Fl.floorLog2Rat n.natAbs d - f.sb + f.bias + f.sb).toNat * 2 ^ f.sb + (q - 2 ^ f.sb))) =
          (floatCheckFlPack (decide (n < 0)) (f.emax - 1) (q - 2 ^ f.sb) : Fl f) := by
        have htn : (Fl.floorLog2Rat n.natAbs d - f.sb + f.bias + f.sb).toNat = f.emax - 1 := by omega
        rw [htn]; rfl
      rw [hpack]
      exact (floatCheckFlPackParts (f := f) (decide (n < 0)) (f.emax - 1) (q - 2 ^ f.sb)
        (by rcases hf with rfl | rfl <;> decide)
        (by rw [Nat.pow_succ] at hq_lt; omega)).2.1
    have hexp_pos : 0 < (Fl.roundRat n d s : Fl f).expField := by
      rw [hexp_val]; rcases hf with rfl | rfl <;> decide
    have hnz : (Fl.roundRat n d s : Fl f).iszero = false := by
      rw [Fl.iszero, beq_eq_false_iff_ne]
      intro hz
      have hdiv := floatCheckFlExpMagnitude (Fl.roundRat n d s : Fl f)
      rw [hz, Nat.zero_div] at hdiv
      omega
    obtain ⟨_, hrat_lo, _⟩ := floatCheckFlNormalRatBounds f (Fl.roundRat n d s) hfin hexp_pos
      lo f.emax (by rw [hexp_val]; rcases hf with rfl | rfl <;> simp [single, double, Fmt.bias, Fmt.emax] at * <;> omega)
      (by rw [hexp_val]; rcases hf with rfl | rfl <;> simp [single, double, Fmt.bias, Fmt.emax] at * <;> omega)
    exact ⟨hnz, hrat_lo⟩

private theorem toD_f32_finite (x : FV .f32) (hx : x.isfinite = true) :
    toD x = F64.roundRat x.toRat.1 x.toRat.2 x.signbit := by
  unfold toD Fl.convert
  have hne : (double == FTy.f32.fmt) = false := by decide
  have hcl := floatCheckFlFiniteClasses FTy.f32.fmt x hx
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hcl.1, hcl.2]
  exact (f64_roundRat_eq_toF64 x.toRat.1 x.toRat.2 x.signbit (floatCheckFlRatDenPos FTy.f32.fmt x hx)).symm

private theorem toD_f64_eq (x : FV .f64) : toD x = Fl.toF64 (x : Fl double) := by
  unfold toD Fl.convert
  have heq : (double == FTy.f64.fmt) = true := by decide
  simp only [heq, ↓reduceIte]
  exact congrArg Fl.toF64 (floatCheckFlOfBitsRoundtrip (f := double) x)

private theorem ofD_f32_finite (y : F64) (hy : F64.isfinite y = true) :
    (ofD y : FV .f32) = (Fl.roundRat (F64.toRat y).1 (F64.toRat y).2 (Fl.ofF64 y).signbit : Fl single) := by
  unfold ofD Fl.convert
  have hne : (FTy.f32.fmt == double) = false := by decide
  have hfin : (Fl.ofF64 y).isfinite = true := (floatCheckFlOfF64Classes y).1.trans hy
  have hcl := floatCheckFlFiniteClasses double (Fl.ofF64 y) hfin
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hcl.1, hcl.2, floatCheckFlOfF64Rat]
  rfl

private theorem ofD_f64_eq (y : F64) : (ofD y : FV .f64) = (Fl.ofF64 y : FV .f64) := by
  unfold ofD Fl.convert
  have heq : (FTy.f64.fmt == double) = true := by decide
  simp only [heq, ↓reduceIte]
  exact floatCheckFlOfBitsRoundtrip (f := double) (Fl.ofF64 y)

private theorem fv64_ofD_toRat (y : F64) : (ofD y : FV .f64).toRat = F64.toRat y := by
  change (Fl.toRat (f := double) (ofD y : FV .f64)) = F64.toRat y
  rw [ofD_f64_eq]; exact floatCheckFlOfF64Rat y

private theorem fv64_ofD_iszero (y : F64) : (ofD y : FV .f64).iszero = F64.iszero y := by
  change (Fl.iszero (f := double) (ofD y : FV .f64)) = F64.iszero y
  rw [ofD_f64_eq]; exact (floatCheckFlOfF64Classes y).2.2.1

private theorem fv64_ofD_isfinite (y : F64) : (ofD y : FV .f64).isfinite = F64.isfinite y := by
  change (Fl.isfinite (f := double) (ofD y : FV .f64)) = F64.isfinite y
  rw [ofD_f64_eq]; exact (floatCheckFlOfF64Classes y).1

private theorem fv64_toD_ofD (y : F64) : toD (ofD y : FV .f64) = y := by
  rw [toD_f64_eq]; change Fl.toF64 (ofD y : FV .f64) = y
  rw [ofD_f64_eq]; exact floatCheckFlToOfF64 y

private theorem fv64_ofF64_toRat (y : F64) : (Fl.ofF64 y : FV .f64).toRat = F64.toRat y :=
  floatCheckFlOfF64Rat y

private theorem fv64_ofF64_iszero (y : F64) : (Fl.ofF64 y : FV .f64).iszero = F64.iszero y :=
  (floatCheckFlOfF64Classes y).2.2.1

private theorem fv64_ofF64_isfinite (y : F64) : (Fl.ofF64 y : FV .f64).isfinite = F64.isfinite y :=
  (floatCheckFlOfF64Classes y).1

private theorem fv64_toD_toRat (x : FV .f64) : F64.toRat (toD x) = x.toRat := by
  rw [toD_f64_eq]; exact floatCheckFlToF64Rat (x : Fl double)

private theorem fv64_toD_isfinite (x : FV .f64) : F64.isfinite (toD x) = x.isfinite := by
  rw [toD_f64_eq]; exact (floatCheckFlToF64Classes (x : Fl double)).1

private theorem fv64_toD_iszero (x : FV .f64) : F64.iszero (toD x) = x.iszero := by
  rw [toD_f64_eq]; exact (floatCheckFlToF64Classes (x : Fl double)).2.2.1

private theorem fv_toD_le_dyadic {T : FTy} (hT : T = .f32 ∨ T = .f64) {c p : Nat} {x : FV T}
    (hx : MagLeDyadic c p x) (hc : 0 < c) (hcsb : c.log2 ≤ 52) (hcp : c.log2 + p ≤ 1023) :
    F64.isfinite (toD x) = true ∧
      (F64.toRat (toD x)).1.natAbs ≤ (F64.toRat (toD x)).2 * (c * 2 ^ p) := by
  rcases hT with rfl | rfl
  · rw [toD_f32_finite x hx.1]
    exact f64_roundRat_le_dyadic x.toRat.1 x.toRat.2 c p x.signbit
      (floatCheckFlRatDenPos FTy.f32.fmt x hx.1) hc hcsb hcp hx.2
  · rw [fv64_toD_isfinite, fv64_toD_toRat]
    exact hx

private theorem fv_toD_magLe {T : FTy} (hT : T = .f32 ∨ T = .f64) {p : Nat} {x : FV T}
    (hx : MagLe p x) (hp : p ≤ 1023) :
    F64.isfinite (toD x) = true ∧
      (F64.toRat (toD x)).1.natAbs ≤ (F64.toRat (toD x)).2 * 2 ^ p := by
  have hlog : Nat.log2 1 = 0 := rfl
  have hr := fv_toD_le_dyadic hT hx (by decide) (by rw [hlog]; decide) (by rw [hlog, Nat.zero_add]; exact hp)
  exact ⟨hr.1, by simpa only [Nat.one_mul] using hr.2⟩

private theorem fv_ofD_le_dyadic {T : FTy} (hT : T = .f32 ∨ T = .f64) {c p : Nat} {y : F64}
    (hyf : F64.isfinite y = true) (hyb : (F64.toRat y).1.natAbs ≤ (F64.toRat y).2 * (c * 2 ^ p))
    (hc : 0 < c) (hcsb : c.log2 ≤ T.fmt.sb) (hcp : c.log2 + p ≤ T.fmt.bias) :
    MagLeDyadic c p (ofD y : FV T) := by
  rcases hT with rfl | rfl
  · rw [ofD_f32_finite y hyf]
    exact fl_roundRat_le_dyadic single (Or.inl rfl) (F64.toRat y).1 (F64.toRat y).2 c p
      (Fl.ofF64 y).signbit (toRat_den_pos y hyf) hc hcsb hcp hyb
  · exact ⟨(fv64_ofD_isfinite y).trans hyf, by rw [fv64_ofD_toRat]; exact hyb⟩

private theorem fv_ofD_magLe {T : FTy} (hT : T = .f32 ∨ T = .f64) {p : Nat} {y : F64}
    (hyf : F64.isfinite y = true) (hyb : (F64.toRat y).1.natAbs ≤ (F64.toRat y).2 * 2 ^ p)
    (hp : p ≤ T.fmt.bias) : MagLe p (ofD y : FV T) := by
  have hlog : Nat.log2 1 = 0 := rfl
  exact fv_ofD_le_dyadic hT hyf (by simpa only [Nat.one_mul] using hyb) (by decide)
    (by rw [hlog]; exact Nat.zero_le _) (by rw [hlog, Nat.zero_add]; exact hp)

private theorem fv_magLe_weaken {T : FTy} {a b : Nat} {x : FV T} (hx : MagLe a x) (hab : a ≤ b) :
    MagLe b x := by
  refine ⟨hx.1, Nat.le_trans hx.2 ?_⟩
  simp only [Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hab)

private theorem fv_magLe_of_dyadic {T : FTy} {c p q : Nat} {x : FV T}
    (hx : MagLeDyadic c p x) (h : c * 2 ^ p ≤ 2 ^ q) : MagLe q x :=
  ⟨hx.1, Nat.le_trans hx.2 (by simpa only [Nat.one_mul] using Nat.mul_le_mul_left _ h)⟩

private theorem fv_neg_magLe {T : FTy} {p : Nat} {x : FV T} (hx : MagLe p x) : MagLe p (neg x) := by
  have hneg_mag : (Fl.neg x).magnitude = x.magnitude := fl_neg_magnitude x
  have hexp : (Fl.neg x).expField = x.expField := by
    rw [floatCheckFlExpMagnitude, floatCheckFlExpMagnitude, hneg_mag]
  have hfrac : (Fl.neg x).frac = x.frac := by
    rw [floatCheckFlFracMagnitude, floatCheckFlFracMagnitude, hneg_mag]
  have hfin : (Fl.neg x).isfinite = true := by simp only [Fl.isfinite, hexp]; exact hx.1
  have hr1 := floatCheckFlRatAbs T.fmt (Fl.neg x) hfin
  have hr2 := floatCheckFlRatAbs T.fmt x hx.1
  rw [hexp, hfrac] at hr1
  have hr := hr1.trans hr2.symm
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  dsimp only at h1 h2
  refine ⟨hfin, ?_⟩
  change (Fl.neg x).toRat.1.natAbs ≤ (Fl.neg x).toRat.2 * (1 * 2 ^ p)
  rw [h1, h2]
  exact hx.2

private theorem fv_abs_magLe {T : FTy} {p : Nat} {x : FV T} (hx : MagLe p x) : MagLe p (abs x) := by
  have hfin : (abs x).isfinite = true := (trigAbsIsFinite x).trans hx.1
  have hf := JuliaLean.Derived.Topic4.Group21.trigAbsFields x
  have hr1 := floatCheckFlRatAbs T.fmt (abs x) hfin
  have hr2 := floatCheckFlRatAbs T.fmt x hx.1
  rw [hf.1, hf.2] at hr1
  have hr := hr1.trans hr2.symm
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  dsimp only at h1 h2
  refine ⟨hfin, ?_⟩
  rw [h1, h2]
  exact hx.2

private theorem fv_mul_magLe {T : FTy} (hT : T = .f32 ∨ T = .f64) {a b : Nat} {x y : FV T}
    (hx : MagLe a x) (hy : MagLe b y) (hab : a + b ≤ T.fmt.bias) :
    MagLe (a + b) (mul x y) := by
  have hbias : T.fmt.bias ≤ 1023 := by rcases hT with rfl | rfl <;> decide
  obtain ⟨hxf, hxb⟩ := fv_toD_magLe hT hx (by omega)
  obtain ⟨hyf, hyb⟩ := fv_toD_magLe hT hy (by omega)
  have hm : F64.mul (toD x) (toD y) = F64.roundRat ((F64.toRat (toD x)).1 * (F64.toRat (toD y)).1)
      ((F64.toRat (toD x)).2 * (F64.toRat (toD y)).2) (F64.signbit (toD x) != F64.signbit (toD y)) :=
    mul_fin _ _ (finite_not_nan _ hxf) (finite_not_nan _ hyf) (finite_not_inf _ hxf) (finite_not_inf _ hyf)
  obtain ⟨hmf, hmb⟩ : F64.isfinite (F64.mul (toD x) (toD y)) = true ∧
      (F64.toRat (F64.mul (toD x) (toD y))).1.natAbs ≤
        (F64.toRat (F64.mul (toD x) (toD y))).2 * 2 ^ (a + b) := by
    rw [hm]
    apply f64_roundRat_magLe _ _ (a + b) _ (Nat.mul_pos (toRat_den_pos _ hxf) (toRat_den_pos _ hyf))
      (by omega)
    rw [Int.natAbs_mul, Nat.pow_add]
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul hxb hyb
  exact fv_ofD_magLe hT hmf hmb hab

private theorem fv_add_magLe {T : FTy} (hT : T = .f32 ∨ T = .f64) {a : Nat} {x y : FV T}
    (hx : MagLe a x) (hy : MagLe a y) (ha : a + 1 ≤ T.fmt.bias) :
    MagLe (a + 1) (add x y) := by
  have hbias : T.fmt.bias ≤ 1023 := by rcases hT with rfl | rfl <;> decide
  obtain ⟨hxf, hxb⟩ := fv_toD_magLe hT hx (by omega)
  obtain ⟨hyf, hyb⟩ := fv_toD_magLe hT hy (by omega)
  obtain ⟨haf, hab⟩ : F64.isfinite (F64.add (toD x) (toD y)) = true ∧
      (F64.toRat (F64.add (toD x) (toD y))).1.natAbs ≤
        (F64.toRat (F64.add (toD x) (toD y))).2 * 2 ^ (a + 1) := by
    rw [floatUpperAddForm _ _ hxf hyf]
    apply f64_roundRat_magLe _ _ (a + 1) _ (Nat.mul_pos (toRat_den_pos _ hxf) (toRat_den_pos _ hyf))
      (by omega)
    have htri := Int.natAbs_add_le ((F64.toRat (toD x)).1 * ((F64.toRat (toD y)).2 : Int))
      ((F64.toRat (toD y)).1 * ((F64.toRat (toD x)).2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 : (F64.toRat (toD x)).1.natAbs * (F64.toRat (toD y)).2 ≤
        (F64.toRat (toD x)).2 * (F64.toRat (toD y)).2 * 2 ^ a := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_right (F64.toRat (toD y)).2 hxb
    have h2 : (F64.toRat (toD y)).1.natAbs * (F64.toRat (toD x)).2 ≤
        (F64.toRat (toD x)).2 * (F64.toRat (toD y)).2 * 2 ^ a := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_right (F64.toRat (toD x)).2 hyb
    rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
  exact fv_ofD_magLe hT haf hab ha

private theorem fv_sub_magLe {T : FTy} (hT : T = .f32 ∨ T = .f64) {a : Nat} {x y : FV T}
    (hx : MagLe a x) (hy : MagLe a y) (ha : a + 1 ≤ T.fmt.bias) :
    MagLe (a + 1) (sub x y) := by
  have hbias : T.fmt.bias ≤ 1023 := by rcases hT with rfl | rfl <;> decide
  obtain ⟨hxf, hxb⟩ := fv_toD_magLe hT hx (by omega)
  obtain ⟨hyf, hyb⟩ := fv_toD_magLe hT hy (by omega)
  have hnyf : F64.isfinite (F64.neg (toD y)) = true :=
    (JuliaLean.Proofs.base.complex.isfinite_neg _).trans hyf
  have hnyb : (F64.toRat (F64.neg (toD y))).1.natAbs ≤ (F64.toRat (F64.neg (toD y))).2 * 2 ^ a := by
    rw [JuliaLean.Proofs.base.complex.toRat_neg]; simpa only [Int.natAbs_neg] using hyb
  have hsub : F64.sub (toD x) (toD y) = F64.add (toD x) (F64.neg (toD y)) := by
    unfold F64.sub
    simp only [finite_not_nan _ hxf, finite_not_nan _ hyf, Bool.false_eq_true, ↓reduceIte]
  unfold sub; rw [hsub]
  obtain ⟨haf, hab⟩ : F64.isfinite (F64.add (toD x) (F64.neg (toD y))) = true ∧
      (F64.toRat (F64.add (toD x) (F64.neg (toD y)))).1.natAbs ≤
        (F64.toRat (F64.add (toD x) (F64.neg (toD y)))).2 * 2 ^ (a + 1) := by
    rw [floatUpperAddForm _ _ hxf hnyf]
    apply f64_roundRat_magLe _ _ (a + 1) _ (Nat.mul_pos (toRat_den_pos _ hxf) (toRat_den_pos _ hnyf))
      (by omega)
    have htri := Int.natAbs_add_le ((F64.toRat (toD x)).1 * ((F64.toRat (F64.neg (toD y))).2 : Int))
      ((F64.toRat (F64.neg (toD y))).1 * ((F64.toRat (toD x)).2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 : (F64.toRat (toD x)).1.natAbs * (F64.toRat (F64.neg (toD y))).2 ≤
        (F64.toRat (toD x)).2 * (F64.toRat (F64.neg (toD y))).2 * 2 ^ a := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_right (F64.toRat (F64.neg (toD y))).2 hxb
    have h2 : (F64.toRat (F64.neg (toD y))).1.natAbs * (F64.toRat (toD x)).2 ≤
        (F64.toRat (toD x)).2 * (F64.toRat (F64.neg (toD y))).2 * 2 ^ a := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_right (F64.toRat (toD x)).2 hnyb
    rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
  exact fv_ofD_magLe hT haf hab ha

private theorem fv_fma_magLe {T : FTy} (hT : T = .f32 ∨ T = .f64) {a b c : Nat} {x y z : FV T}
    (hx : MagLe a x) (hy : MagLe b y) (hz : MagLe c z)
    (hm : max (a + b) c + 1 ≤ T.fmt.bias) :
    MagLe (max (a + b) c + 1) (muladd x y z) := by
  let M := max (a + b) c
  have hbias : T.fmt.bias ≤ 1023 := by rcases hT with rfl | rfl <;> decide
  have hwide : MagLe (M + 1) (ofD (F64.fma (toD x) (toD y) (toD z)) : FV T) := by
    obtain ⟨hxf, hxb⟩ := fv_toD_magLe hT hx (by omega)
    obtain ⟨hyf, hyb⟩ := fv_toD_magLe hT hy (by omega)
    obtain ⟨hzf, hzb⟩ := fv_toD_magLe hT hz (by omega)
    have hfma : F64.fma (toD x) (toD y) (toD z) = F64.roundRat
        ((F64.toRat (toD x)).1 * (F64.toRat (toD y)).1 * ((F64.toRat (toD z)).2 : Int) +
          (F64.toRat (toD z)).1 * (((F64.toRat (toD x)).2 * (F64.toRat (toD y)).2 : Nat) : Int))
        ((F64.toRat (toD x)).2 * (F64.toRat (toD y)).2 * (F64.toRat (toD z)).2)
        ((F64.signbit (toD x) != F64.signbit (toD y)) && F64.signbit (toD z)) := by
      unfold F64.fma
      simp only [finite_not_nan _ hxf, finite_not_nan _ hyf, finite_not_nan _ hzf,
        finite_not_inf _ hxf, finite_not_inf _ hyf, finite_not_inf _ hzf,
        Bool.false_and, Bool.and_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hff, hfb⟩ : F64.isfinite (F64.fma (toD x) (toD y) (toD z)) = true ∧
        (F64.toRat (F64.fma (toD x) (toD y) (toD z))).1.natAbs ≤
          (F64.toRat (F64.fma (toD x) (toD y) (toD z))).2 * 2 ^ (M + 1) := by
      rw [hfma]
      apply f64_roundRat_magLe _ _ (M + 1) _
        (Nat.mul_pos (Nat.mul_pos (toRat_den_pos _ hxf) (toRat_den_pos _ hyf)) (toRat_den_pos _ hzf))
        (by omega)
      have htri := Int.natAbs_add_le
        ((F64.toRat (toD x)).1 * (F64.toRat (toD y)).1 * ((F64.toRat (toD z)).2 : Int))
        ((F64.toRat (toD z)).1 * (((F64.toRat (toD x)).2 * (F64.toRat (toD y)).2 : Nat) : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 : (F64.toRat (toD x)).1.natAbs * (F64.toRat (toD y)).1.natAbs * (F64.toRat (toD z)).2 ≤
          (F64.toRat (toD x)).2 * (F64.toRat (toD y)).2 * (F64.toRat (toD z)).2 * 2 ^ M := by
        have hxy := Nat.mul_le_mul hxb hyb
        have hp : 2 ^ (a + b) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
        rw [Nat.pow_add] at hp
        calc (F64.toRat (toD x)).1.natAbs * (F64.toRat (toD y)).1.natAbs * (F64.toRat (toD z)).2
            ≤ (F64.toRat (toD x)).2 * 2 ^ a * ((F64.toRat (toD y)).2 * 2 ^ b) * (F64.toRat (toD z)).2 :=
              Nat.mul_le_mul_right _ hxy
          _ = (F64.toRat (toD x)).2 * (F64.toRat (toD y)).2 * (F64.toRat (toD z)).2 * (2 ^ a * 2 ^ b) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ hp
      have h2 : (F64.toRat (toD z)).1.natAbs * ((F64.toRat (toD x)).2 * (F64.toRat (toD y)).2) ≤
          (F64.toRat (toD x)).2 * (F64.toRat (toD y)).2 * (F64.toRat (toD z)).2 * 2 ^ M := by
        have hp : 2 ^ c ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
        calc (F64.toRat (toD z)).1.natAbs * ((F64.toRat (toD x)).2 * (F64.toRat (toD y)).2)
            ≤ (F64.toRat (toD z)).2 * 2 ^ c * ((F64.toRat (toD x)).2 * (F64.toRat (toD y)).2) :=
              Nat.mul_le_mul_right _ hzb
          _ = (F64.toRat (toD x)).2 * (F64.toRat (toD y)).2 * (F64.toRat (toD z)).2 * 2 ^ c := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ hp
      rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
    exact fv_ofD_magLe hT hff hfb hm
  unfold muladd fma
  rcases hT with rfl | rfl
  · simp only [show (FTy.f32 = FTy.f64) = false by decide, hx.1, hy.1, hz.1, Bool.and_self,
      ↓reduceIte, Bool.false_eq_true]
    split
    · exact hwide
    · apply fl_roundRat_magLe single (Or.inl rfl) _ _ (M + 1) false
        (Nat.mul_pos (Nat.mul_pos (floatCheckFlRatDenPos _ x hx.1) (floatCheckFlRatDenPos _ y hy.1))
          (floatCheckFlRatDenPos _ z hz.1)) hm
      have htri := Int.natAbs_add_le
        (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int))
        (z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hxb := hx.2; have hyb := hy.2; have hzb := hz.2
      simp only [Nat.one_mul] at hxb hyb hzb
      have h1 : x.toRat.1.natAbs * y.toRat.1.natAbs * z.toRat.2 ≤
          x.toRat.2 * y.toRat.2 * z.toRat.2 * 2 ^ M := by
        have hp : 2 ^ (a + b) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
        rw [Nat.pow_add] at hp
        calc x.toRat.1.natAbs * y.toRat.1.natAbs * z.toRat.2
            ≤ x.toRat.2 * 2 ^ a * (y.toRat.2 * 2 ^ b) * z.toRat.2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hxb hyb)
          _ = x.toRat.2 * y.toRat.2 * z.toRat.2 * (2 ^ a * 2 ^ b) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ hp
      have h2 : z.toRat.1.natAbs * (x.toRat.2 * y.toRat.2) ≤
          x.toRat.2 * y.toRat.2 * z.toRat.2 * 2 ^ M := by
        have hp : 2 ^ c ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
        calc z.toRat.1.natAbs * (x.toRat.2 * y.toRat.2)
            ≤ z.toRat.2 * 2 ^ c * (x.toRat.2 * y.toRat.2) := Nat.mul_le_mul_right _ hzb
          _ = x.toRat.2 * y.toRat.2 * z.toRat.2 * 2 ^ c := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ hp
      rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
  · simp only [↓reduceIte]
    exact hwide

private theorem fv_horner_magLe {T : FTy} (hT : T = .f32 ∨ T = .f64) (bx bc : Nat) (x : FV T)
    (hx : MagLe bx x) :
    ∀ cs : List (FV T), (∀ c ∈ cs, MagLe bc c) →
      bc + (bx + 1) * cs.length ≤ T.fmt.bias →
      MagLe (bc + (bx + 1) * cs.length) (Trig.horner x cs)
  | [], _, _ => by
      have hz := fl_zero_magLeDyadic T.fmt (by rcases hT with rfl | rfl <;> simp [FTy.fmt]) 1 bc false
      simpa only [Exp.horner, zero, List.length_nil, Nat.mul_zero, Nat.add_zero] using hz
  | [c], hcs, _ => by
      have hc := hcs c (by simp)
      change MagLe (bc + (bx + 1) * [c].length) c
      exact fv_magLe_weaken hc (by simp only [List.length_singleton]; omega)
  | c :: d :: rest, hcs, hlim => by
      have hmul : (bx + 1) * (c :: d :: rest).length = (bx + 1) * (d :: rest).length + (bx + 1) := by
        simp only [List.length_cons, Nat.mul_succ]
      have hc := hcs c (by simp)
      have htail := fv_horner_magLe hT bx bc x hx (d :: rest)
        (fun e he => hcs e (List.mem_cons_of_mem _ he)) (by omega)
      have hstep := fv_fma_magLe hT hx htail hc (by omega)
      have heq : max (bx + (bc + (bx + 1) * (d :: rest).length)) bc + 1 =
          bc + (bx + 1) * (c :: d :: rest).length := by omega
      simpa only [Exp.horner, heq] using hstep

private theorem fv_div_finite {T : FTy} (hT : T = .f32 ∨ T = .f64) {hi lo : Nat} {x y : FV T}
    (hx : MagLe hi x) (hyf : y.isfinite = true) (hyz : y.iszero = false)
    (hylo : y.toRat.2 ≤ y.toRat.1.natAbs * 2 ^ lo)
    (hlo : lo + 1 ≤ T.fmt.bias) (hsum : hi + lo ≤ T.fmt.bias) :
    (div x y).isfinite = true := by
  have hbias : T.fmt.bias ≤ 1023 := by rcases hT with rfl | rfl <;> decide
  obtain ⟨hxf, hxb⟩ := fv_toD_magLe hT hx (by omega)
  have hyd : F64.isfinite (toD y) = true ∧ F64.iszero (toD y) = false ∧
      (F64.toRat (toD y)).2 ≤ (F64.toRat (toD y)).1.natAbs * 2 ^ lo := by
    rcases hT with rfl | rfl
    · rw [toD_f32_finite y hyf]
      have hdp := floatCheckFlRatDenPos FTy.f32.fmt y hyf
      have hfinD : (Fl.roundRat y.toRat.1 y.toRat.2 y.signbit : Fl double).isfinite = true := by
        have hbd := (floatCheckFlInputRatBounds FTy.f32.fmt y hyf).2.1
        exact (fl_roundRat_magLe double (Or.inr rfl) y.toRat.1 y.toRat.2 single.emax y.signbit
          hdp (by decide) hbd).1
      obtain ⟨hnzD, hloD⟩ := fl_roundRat_ge_pow2 double (Or.inr rfl) y.toRat.1 y.toRat.2 lo
        y.signbit hdp (by simp [double, Fmt.bias]; omega) hylo hfinD
      rw [f64_roundRat_eq_toF64 y.toRat.1 y.toRat.2 y.signbit hdp,
        (floatCheckFlToF64Classes _).1, (floatCheckFlToF64Classes _).2.2.1, floatCheckFlToF64Rat]
      exact ⟨hfinD, hnzD, hloD⟩
    · rw [fv64_toD_isfinite, fv64_toD_iszero, fv64_toD_toRat]
      exact ⟨hyf, hyz, hylo⟩
  obtain ⟨hydf, hydz, hydlo⟩ := hyd
  have hdiv : F64.div (toD x) (toD y) = F64.roundRat
      (if (F64.toRat (toD y)).1 < 0 then -((F64.toRat (toD x)).1 * ((F64.toRat (toD y)).2 : Int))
        else (F64.toRat (toD x)).1 * ((F64.toRat (toD y)).2 : Int))
      ((F64.toRat (toD x)).2 * (F64.toRat (toD y)).1.natAbs)
      (F64.signbit (toD x) != F64.signbit (toD y)) := Reciprocal.div_raw _ _ hxf hydf hydz
  obtain ⟨hdf, hdb⟩ : F64.isfinite (F64.div (toD x) (toD y)) = true ∧
      (F64.toRat (F64.div (toD x) (toD y))).1.natAbs ≤
        (F64.toRat (F64.div (toD x) (toD y))).2 * 2 ^ (hi + lo) := by
    rw [hdiv]
    apply f64_roundRat_magLe _ _ (hi + lo) _
      (Nat.mul_pos (toRat_den_pos _ hxf) (by
        have := JuliaLean.Proofs.base.complex.toRat_fst_ne_zero _ hydf hydz; omega))
      (by omega)
    have hnum : (if (F64.toRat (toD y)).1 < 0 then -((F64.toRat (toD x)).1 * ((F64.toRat (toD y)).2 : Int))
        else (F64.toRat (toD x)).1 * ((F64.toRat (toD y)).2 : Int)).natAbs =
        (F64.toRat (toD x)).1.natAbs * (F64.toRat (toD y)).2 := by
      split <;> simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hnum, Nat.pow_add]
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul hxb hydlo
  exact (fv_ofD_magLe hT hdf hdb hsum).1

private theorem single_roundRat_abs_err (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hb : n.natAbs ≤ d * 2 ^ 26) :
    (exactValFl (Fl.roundRat n d s : Fl single) - n /. (d : Int)).abs ≤ (4 : Rat) := by
  have hfin := (fl_roundRat_le_dyadic single (Or.inl rfl) n d 1 26 s hd (by decide) (by decide)
    (by decide) (by simpa only [Nat.one_mul] using hb)).1
  have hdi : (0 : Int) < (d : Int) := by omega
  by_cases hn : n = 0
  · subst hn
    have hz : (Fl.roundRat 0 d s : Fl single) = Fl.zero s := by
      unfold Fl.roundRat
      have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h0 : ((0 : Int) == 0) = true := rfl
      simp only [hd0, h0, Bool.false_eq_true, ↓reduceIte]
    rw [hz, Rat.zero_divInt]
    have hz0 : exactValFl (Fl.zero s : Fl single) = 0 := by cases s <;> decide
    rw [hz0, rat_sub_zero, Rat.abs_of_nonneg (by grind)]
    grind
  · let e := Fl.floorLog2Rat n.natAbs d
    have he_le : e ≤ 26 := by
      have h := floatUpperLogBound n.natAbs d 26 (by omega) hb
      exact h
    by_cases htiny : e < -((single.bias : Int) + single.sb) - 1
    · have hz : (Fl.roundRat n d s : Fl single) = Fl.zero (decide (n < 0)) := by
        unfold Fl.roundRat
        have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hn0 : (n == 0) = false := beq_eq_false_iff_ne.mpr hn
        have hnov : ¬ (e ≥ (single.emax : Int) - single.bias) := by
          have : (single.emax : Int) - single.bias = 128 := by decide
          omega
        simp only [hd0, hn0, Bool.false_eq_true, ↓reduceIte]
        change (if e ≥ (single.emax : Int) - single.bias then _ else if e < -((single.bias : Int) + single.sb) - 1 then _ else _) = _
        simp only [hnov, htiny, ↓reduceIte]
      rw [hz]
      have hz0 : exactValFl (Fl.zero (decide (n < 0)) : Fl single) = 0 := by
        cases decide (n < 0) <;> decide
      rw [hz0]
      have hnorm := floatCheckFloorLog2NormalizedNat n.natAbs d (by omega) (by omega)
      change (if e ≥ 0 then _ else d ≤ n.natAbs * 2 ^ (-e).toNat ∧ n.natAbs * 2 ^ (-e).toNat < 2 * d) at hnorm
      have hneg : ¬ (e ≥ 0) := by
        have : -((single.bias : Int) + single.sb) - 1 = -151 := by decide
        omega
      simp only [hneg, ↓reduceIte] at hnorm
      have hle4 : (n.natAbs : Int) ≤ 4 * (d : Int) := by
        have hp : 1 ≤ 2 ^ (-e).toNat := Nat.two_pow_pos _
        have : n.natAbs ≤ n.natAbs * 2 ^ (-e).toNat := Nat.le_mul_of_pos_right _ hp
        omega
      have hsub : (0 : Rat) - n /. (d : Int) = (-n) /. (d : Int) := by
        rw [rat_zero_sub, Rat.neg_divInt]
      rw [hsub, abs_divInt_of_pos _ _ hdi, Int.natAbs_neg]
      have h4 : (4 : Rat) = (4 : Int) /. 1 := by decide
      rw [h4, divInt_le_divInt_of_pos hdi (by decide)]
      omega
    · let k := max (e - single.sb) (1 - (single.bias : Int) - single.sb)
      have hkle : k ≤ 3 := by dsimp only [k, single, Fmt.bias, Fmt.sb]; omega
      let scaled := if k ≥ 0 then (n.natAbs, d * 2 ^ k.toNat) else (n.natAbs * 2 ^ (-k).toNat, d)
      let q := Fl.roundQuotient scaled.1 scaled.2
      have hround : (Fl.roundRat n d s : Fl single) = Fl.packRounded (decide (n < 0)) q k := by
        unfold Fl.roundRat
        have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hn0 : (n == 0) = false := beq_eq_false_iff_ne.mpr hn
        have hnov : ¬ (e ≥ (single.emax : Int) - single.bias) := by
          have : (single.emax : Int) - single.bias = 128 := by decide
          omega
        simp only [hd0, hn0, Bool.false_eq_true, ↓reduceIte]
        change (if e ≥ (single.emax : Int) - single.bias then _ else if e < -((single.bias : Int) + single.sb) - 1 then _ else _) = _
        simp only [hnov, htiny, ↓reduceIte]
        rfl
      have hqbound : q ≤ 2 ^ (single.sb + 1) :=
        floatCheckFlScaledRoundedBound n.natAbs d single.sb (by omega) (by omega) k (Int.le_max_left _ _)
      have hsd_pos : 0 < scaled.2 := by
        dsimp only [scaled]; split
        · exact Nat.mul_pos hd (Nat.two_pow_pos _)
        · exact hd
      have hqerr : ((q : Int) * (scaled.2 : Int) - (scaled.1 : Int)).natAbs ≤ scaled.2 := by
        have hm := Nat.mod_lt scaled.1 hsd_pos
        have he := Nat.mod_add_div scaled.1 scaled.2
        have hprod : ((scaled.1 / scaled.2 : Nat) : Int) * (scaled.2 : Int) =
            ((scaled.1 / scaled.2) * scaled.2 : Nat) := Int.natCast_mul _ _
        rw [Nat.mul_comm scaled.2] at he
        dsimp only [q]; unfold Fl.roundQuotient; dsimp only
        split
        · simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, hprod]
          rcases Int.natAbs_eq (((scaled.1 / scaled.2) * scaled.2 : Nat) + (scaled.2 : Int) - (scaled.1 : Int))
            with h | h <;> omega
        · rw [hprod]
          rcases Int.natAbs_eq (((scaled.1 / scaled.2) * scaled.2 : Nat) - (scaled.1 : Int))
            with h | h <;> omega
      -- Compute exactValFl (packRounded (decide (n < 0)) q k) = ± q * 2^k
      have hpack_val : exactValFl (Fl.packRounded (decide (n < 0)) q k : Fl single) =
          let sq : Int := if n < 0 then -(q : Int) else (q : Int)
          if k ≥ 0 then (sq * ((2 ^ k.toNat : Nat) : Int)) /. 1
          else sq /. ((2 ^ (-k).toNat : Nat) : Int) := by
        unfold Fl.packRounded
        by_cases hq0 : q = 0
        · simp only [hq0, beq_self_eq_true, ↓reduceIte]
          have hz0 : exactValFl (Fl.zero (decide (n < 0)) : Fl single) = 0 := by
            cases decide (n < 0) <;> decide
          rw [hz0]
          split <;> simp [Rat.zero_divInt]
        · simp only [beq_eq_false_iff_ne.mpr hq0, Bool.false_eq_true, ↓reduceIte]
          have hnotov : ¬ ((if q ≥ 2 ^ (single.sb + 1) then k + 1 else k) + single.bias + single.sb ≥ single.emax) := by
            by_cases hc : q ≥ 2 ^ (single.sb + 1) <;>
              simp only [hc, ↓reduceIte, single, Fmt.bias, Fmt.emax] <;> omega
          simp only [hnotov, ↓reduceIte]
          let carry := q ≥ 2 ^ (single.sb + 1)
          let m := if carry then q / 2 else q
          let kp := if carry then k + 1 else k
          let exp := kp + single.bias + single.sb
          have hm_lt : m < 2 ^ (single.sb + 1) := by
            dsimp only [m, carry]
            by_cases hc : q ≥ 2 ^ (single.sb + 1)
            · simp only [hc, ↓reduceIte]
              have heq : q = 2 ^ (single.sb + 1) := by omega
              rw [heq]; decide
            · simp only [hc, ↓reduceIte]; omega
          have hsub : q < 2 ^ single.sb → k = 1 - (single.bias : Int) - single.sb := by
            intro hqs
            apply Classical.byContradiction
            intro hne
            have hkeq : k = e - single.sb := by dsimp only [k] at hne ⊢; omega
            have hqlo := floatCheckFlScaledRoundedLower n.natAbs d single.sb (by omega) (by omega)
            change 2 ^ single.sb ≤ Fl.roundQuotient
              (if e - single.sb ≥ 0 then (n.natAbs, d * 2 ^ (e - single.sb).toNat)
                else (n.natAbs * 2 ^ (-(e - single.sb)).toNat, d)).1
              (if e - single.sb ≥ 0 then (n.natAbs, d * 2 ^ (e - single.sb).toNat)
                else (n.natAbs * 2 ^ (-(e - single.sb)).toNat, d)).2 at hqlo
            have hqq : q = Fl.roundQuotient
              (if e - single.sb ≥ 0 then (n.natAbs, d * 2 ^ (e - single.sb).toNat)
                else (n.natAbs * 2 ^ (-(e - single.sb)).toNat, d)).1
              (if e - single.sb ≥ 0 then (n.natAbs, d * 2 ^ (e - single.sb).toNat)
                else (n.natAbs * 2 ^ (-(e - single.sb)).toNat, d)).2 := by
              dsimp only [q, scaled]; rw [hkeq]
            omega
          have hmq : (if kp ≥ 0 then ((if n < 0 then -(m : Int) else (m : Int)) * ((2 ^ kp.toNat : Nat) : Int)) /. 1
              else (if n < 0 then -(m : Int) else (m : Int)) /. ((2 ^ (-kp).toNat : Nat) : Int)) =
              (if k ≥ 0 then ((if n < 0 then -(q : Int) else (q : Int)) * ((2 ^ k.toNat : Nat) : Int)) /. 1
              else (if n < 0 then -(q : Int) else (q : Int)) /. ((2 ^ (-k).toNat : Nat) : Int)) := by
            dsimp only [m, kp, carry]
            by_cases hc : q ≥ 2 ^ (single.sb + 1)
            · simp only [hc, ↓reduceIte]
              have heq : q = 2 ^ (single.sb + 1) := by omega
              have hq2 : q / 2 = 2 ^ single.sb := by rw [heq]; decide
              rw [hq2, heq]
              by_cases hk : k ≥ 0
              · have hk1 : k + 1 ≥ 0 := by omega
                simp only [hk, hk1, ↓reduceIte]
                have hpow : (2 ^ single.sb : Nat) * 2 ^ (k + 1).toNat = 2 ^ (single.sb + 1) * 2 ^ k.toNat := by
                  rw [show (k + 1).toNat = k.toNat + 1 by omega, Nat.pow_succ, Nat.pow_succ]
                  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
                by_cases hnl : n < 0
                · simp only [hnl, ↓reduceIte, Int.neg_mul, ← Int.natCast_mul, hpow]
                · simp only [hnl, ↓reduceIte, ← Int.natCast_mul, hpow]
              · simp only [hk, ↓reduceIte]
                by_cases hk1 : k + 1 ≥ 0
                · simp only [hk1, ↓reduceIte]
                  have hkneg : k = -1 := by omega
                  rw [hkneg]
                  by_cases hnl : n < 0 <;> simp [hnl, single] <;> decide
                · simp only [hk1, ↓reduceIte]
                  have hpow : (2 ^ (-k).toNat : Nat) = 2 ^ (-(k + 1)).toNat * 2 := by
                    rw [← Nat.pow_succ]; congr 1; omega
                  have hp1 : ((2 ^ (-(k + 1)).toNat : Nat) : Int) ≠ 0 :=
                    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos _))
                  have hp2 : ((2 ^ (-k).toNat : Nat) : Int) ≠ 0 :=
                    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos _))
                  rw [Rat.divInt_eq_divInt_iff hp1 hp2, hpow]
                  by_cases hnl : n < 0
                  · simp only [hnl, ↓reduceIte, Int.neg_mul, Int.natCast_mul, single, Nat.pow_succ]
                    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
                  · simp only [hnl, ↓reduceIte, Int.natCast_mul, single, Nat.pow_succ]
                    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
            · simp only [hc, ↓reduceIte]
          rw [← hmq]
          by_cases hms : m < 2 ^ single.sb
          · have hnotc : ¬ q ≥ 2 ^ (single.sb + 1) := by
              intro hc
              have : m = 2 ^ single.sb := by
                dsimp only [m, carry]; simp only [hc, ↓reduceIte]
                have : q = 2 ^ (single.sb + 1) := by omega
                rw [this]; decide
              omega
            have hkeq : kp = 1 - (single.bias : Int) - single.sb := by
              dsimp only [kp, carry]; simp only [hnotc, ↓reduceIte]
              exact hsub (by simpa only [m, carry, hnotc, ↓reduceIte] using hms)
            have hpack : Fl.ofBits ((if decide (n < 0) then 2 ^ (single.eb + single.sb) else 0) +
                (if m < 2 ^ single.sb then m else exp.toNat * 2 ^ single.sb + (m - 2 ^ single.sb))) =
                (floatCheckFlPack (decide (n < 0)) 0 m : Fl single) := by
              simp only [hms, ↓reduceIte]; unfold floatCheckFlPack; simp only [Nat.zero_mul, Nat.zero_add]
            change exactValFl (Fl.ofBits ((if decide (n < 0) then 2 ^ (single.eb + single.sb) else 0) +
                (if m < 2 ^ single.sb then m else exp.toNat * 2 ^ single.sb + (m - 2 ^ single.sb)))) = _
            rw [hpack]
            obtain ⟨hsgn, he0, hfr⟩ := floatCheckFlPackParts (f := single) (decide (n < 0)) 0 m
              (by decide) hms
            have hfinp : (floatCheckFlPack (decide (n < 0)) 0 m : Fl single).isfinite = true := by
              simp only [Fl.isfinite, he0]; decide
            unfold exactValFl Fl.toRat
            simp only [hfinp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he0, hfr, hsgn,
              beq_self_eq_true, Nat.add_zero, hkeq, show ¬ (1 - (single.bias : Int) - single.sb ≥ 0) by decide]
            by_cases hnl : n < 0 <;> simp [hnl]
          · have hmge : 2 ^ single.sb ≤ m := by omega
            have hepos : 1 ≤ exp := by dsimp only [exp, kp, carry]; split <;> omega
            have helt : exp.toNat < single.emax := by dsimp only [exp, kp, carry] at *; omega
            have hpack : Fl.ofBits ((if decide (n < 0) then 2 ^ (single.eb + single.sb) else 0) +
                (if m < 2 ^ single.sb then m else exp.toNat * 2 ^ single.sb + (m - 2 ^ single.sb))) =
                (floatCheckFlPack (decide (n < 0)) exp.toNat (m - 2 ^ single.sb) : Fl single) := by
              simp only [hms, ↓reduceIte]; rfl
            change exactValFl (Fl.ofBits ((if decide (n < 0) then 2 ^ (single.eb + single.sb) else 0) +
                (if m < 2 ^ single.sb then m else exp.toNat * 2 ^ single.sb + (m - 2 ^ single.sb)))) = _
            rw [hpack]
            obtain ⟨hsgn, hef, hfr⟩ := floatCheckFlPackParts (f := single) (decide (n < 0))
              exp.toNat (m - 2 ^ single.sb) (by simp [single, Fmt.emax] at helt ⊢; omega)
              (by simp [single] at hm_lt ⊢; omega)
            have hfinp : (floatCheckFlPack (decide (n < 0)) exp.toNat (m - 2 ^ single.sb) : Fl single).isfinite = true := by
              simp only [Fl.isfinite, hef, bne_iff_ne]; omega
            unfold exactValFl Fl.toRat
            have hene : (exp.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
            have hpeq : (exp.toNat : Int) - single.bias - single.sb = kp := by dsimp only [exp]; omega
            have hmeq : m - 2 ^ single.sb + 2 ^ single.sb = m := Nat.sub_add_cancel hmge
            simp only [hfinp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hef, hfr, hsgn,
              hene, hpeq, hmeq]
            by_cases hnl : n < 0 <;> by_cases hkp : kp ≥ 0 <;> simp [hnl, hkp]
      rw [hround, hpack_val]
      dsimp only
      have h4 : (4 : Rat) = (4 : Int) /. 1 := by decide
      by_cases hk : k ≥ 0
      · simp only [hk, ↓reduceIte]
        simp only [scaled, hk, ↓reduceIte] at hqerr
        rw [Rat.divInt_sub_divInt _ _ (by decide) (by omega), Int.one_mul, Int.mul_one,
          abs_divInt_of_pos _ _ hdi, h4, divInt_le_divInt_of_pos hdi (by decide), Int.mul_one]
        have hpow_le : 2 ^ k.toNat ≤ 8 := by
          have : k.toNat ≤ 3 := by omega
          exact Nat.le_trans (Nat.pow_le_pow_right (by decide) this) (by decide)
        have hqhalf : 2 * ((q : Int) * ((d * 2 ^ k.toNat : Nat) : Int) - (n.natAbs : Int)).natAbs ≤
            d * 2 ^ k.toNat := by
          have hsd : 0 < d * 2 ^ k.toNat := Nat.mul_pos hd (Nat.two_pow_pos _)
          have hm := Nat.mod_lt n.natAbs hsd
          have he := Nat.mod_add_div n.natAbs (d * 2 ^ k.toNat)
          have hprod : ((n.natAbs / (d * 2 ^ k.toNat) : Nat) : Int) * ((d * 2 ^ k.toNat : Nat) : Int) =
              ((n.natAbs / (d * 2 ^ k.toNat)) * (d * 2 ^ k.toNat) : Nat) := Int.natCast_mul _ _
          rw [Nat.mul_comm (d * 2 ^ k.toNat)] at he
          dsimp only [q, scaled]; simp only [hk, ↓reduceIte]; unfold Fl.roundQuotient; dsimp only
          split
          · rename_i hcond
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hcond
            simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, hprod]
            rcases Int.natAbs_eq (((n.natAbs / (d * 2 ^ k.toNat)) * (d * 2 ^ k.toNat) : Nat) +
              ((d * 2 ^ k.toNat : Nat) : Int) - (n.natAbs : Int)) with h | h <;> omega
          · rename_i hcond
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or] at hcond
            rw [hprod]
            rcases Int.natAbs_eq (((n.natAbs / (d * 2 ^ k.toNat)) * (d * 2 ^ k.toNat) : Nat) -
              (n.natAbs : Int)) with h | h <;> omega
        have hsign : ((if n < 0 then -(q : Int) else (q : Int)) * ((2 ^ k.toNat : Nat) : Int) * (d : Int) - n).natAbs =
            ((q : Int) * ((d * 2 ^ k.toNat : Nat) : Int) - (n.natAbs : Int)).natAbs := by
          by_cases hnl : n < 0
          · simp only [hnl, ↓reduceIte, Int.natCast_mul]
            have hn' : (n.natAbs : Int) = -n := by omega
            rw [hn']
            have : -(q : Int) * ((2 ^ k.toNat : Nat) : Int) * (d : Int) - n =
                -((q : Int) * ((d : Int) * ((2 ^ k.toNat : Nat) : Int)) - -n) := by
              have hm : (q : Int) * ((2 ^ k.toNat : Nat) : Int) * (d : Int) =
                  (q : Int) * ((d : Int) * ((2 ^ k.toNat : Nat) : Int)) := by
                rw [Int.mul_assoc, Int.mul_comm ((2 ^ k.toNat : Nat) : Int) (d : Int)]
              rw [Int.neg_mul, Int.neg_mul, hm]; omega
            rw [this, Int.natAbs_neg]
          · simp only [hnl, ↓reduceIte, Int.natCast_mul]
            have hn' : (n.natAbs : Int) = n := by omega
            rw [hn', Int.mul_assoc, Int.mul_comm ((2 ^ k.toNat : Nat) : Int) (d : Int)]
        rw [hsign]
        have h1 : 2 * ((q : Int) * ((d * 2 ^ k.toNat : Nat) : Int) - (n.natAbs : Int)).natAbs ≤ d * 8 :=
          Nat.le_trans hqhalf (Nat.mul_le_mul_left d hpow_le)
        omega
      · simp only [hk, ↓reduceIte]
        simp only [scaled, hk, ↓reduceIte] at hqerr
        have hpow_pos : (0 : Int) < ((2 ^ (-k).toNat : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
        rw [Rat.divInt_sub_divInt _ _ (by omega) (by omega),
          abs_divInt_of_pos _ _ (Int.mul_pos hpow_pos hdi), h4,
          divInt_le_divInt_of_pos (Int.mul_pos hpow_pos hdi) (by decide), Int.mul_one]
        have hsign : ((if n < 0 then -(q : Int) else (q : Int)) * (d : Int) - n * ((2 ^ (-k).toNat : Nat) : Int)).natAbs =
            ((q : Int) * (d : Int) - ((n.natAbs * 2 ^ (-k).toNat : Nat) : Int)).natAbs := by
          by_cases hnl : n < 0
          · simp only [hnl, ↓reduceIte, Int.natCast_mul]
            have hn' : (n.natAbs : Int) = -n := by omega
            rw [hn']
            have : -(q : Int) * (d : Int) - n * ((2 ^ (-k).toNat : Nat) : Int) =
                -((q : Int) * (d : Int) - -n * ((2 ^ (-k).toNat : Nat) : Int)) := by
              rw [Int.neg_mul, Int.neg_mul]; omega
            rw [this, Int.natAbs_neg]
          · simp only [hnl, ↓reduceIte, Int.natCast_mul]
            have hn' : (n.natAbs : Int) = n := by omega
            rw [hn']
        rw [hsign]
        have h1 : ((q : Int) * (d : Int) - ((n.natAbs * 2 ^ (-k).toNat : Nat) : Int)).natAbs ≤ d := hqerr
        have h2 : 1 ≤ 2 ^ (-k).toNat := Nat.two_pow_pos _
        have h3 : d ≤ 4 * (2 ^ (-k).toNat * d) := by
          have := Nat.mul_le_mul_right d h2; omega
        have h4' : (d : Int) ≤ 4 * (((2 ^ (-k).toNat : Nat) : Int) * (d : Int)) := by
          have := Int.ofNat_le.mpr h3
          rw [Int.natCast_mul, Int.natCast_mul] at this
          exact this
        omega

private theorem f64_round_nearest_err (y : F64) (hy : F64.isfinite y = true)
    (hyb : (F64.toRat y).1.natAbs ≤ (F64.toRat y).2 * 2 ^ 54) :
    F64.isfinite (F64.round y .RoundNearest) = true ∧
      (exactValue64 (F64.round y .RoundNearest) - exactValue64 y).abs ≤ (10 : Rat) := by
  have hynan := finite_not_nan y hy
  have hyinf := finite_not_inf y hy
  have hden := toRat_den_pos y hy
  have hdi : (0 : Int) < ((F64.toRat y).2 : Int) := by omega
  let num := (F64.toRat y).1
  let den := (F64.toRat y).2
  let q := num.natAbs / den
  let r := num.natAbs % den
  let inc := 2 * r > den || (2 * r == den && q % 2 == 1)
  let mag := q + if inc then 1 else 0
  have hmag_le : mag ≤ 2 ^ 54 + 1 := by
    have hqle : q ≤ 2 ^ 54 := Nat.div_le_of_le_mul (Nat.mul_comm den (2 ^ 54) ▸ hyb)
    dsimp only [mag]; split <;> omega
  have hmag_err : ((mag : Int) * (den : Int) - (num.natAbs : Int)).natAbs ≤ den := by
    have hm : num.natAbs % den < den := Nat.mod_lt num.natAbs hden
    have he : num.natAbs % den + q * den = num.natAbs := by
      have := Nat.mod_add_div num.natAbs den
      rw [Nat.mul_comm den] at this; exact this
    have hprod : ((q : Nat) : Int) * (den : Int) = (q * den : Nat) := Int.natCast_mul _ _
    dsimp only [mag]
    split
    · simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, hprod]
      rcases Int.natAbs_eq ((q * den : Nat) + (den : Int) - (num.natAbs : Int)) with h | h <;> omega
    · simp only [Nat.add_zero]
      rw [hprod]
      rcases Int.natAbs_eq ((q * den : Nat) - (num.natAbs : Int)) with h | h <;> omega
  let signedMag : Int := if F64.signbit y then -(mag : Int) else (mag : Int)
  have hsm_err : (signedMag /. 1 - exactValue64 y).abs ≤ (1 : Rat) := by
    unfold exactValue64
    rw [Rat.divInt_sub_divInt _ _ (by decide) (by omega), Int.one_mul, Int.mul_one,
      abs_divInt_of_pos _ _ hdi, show (1 : Rat) = (1 : Int) /. 1 by decide,
      divInt_le_divInt_of_pos hdi (by decide), Int.mul_one, Int.one_mul]
    have hnum_sign : (signedMag * (den : Int) - num).natAbs =
        ((mag : Int) * (den : Int) - (num.natAbs : Int)).natAbs := by
      have hs := Reciprocal.rational_sign_weak y hy
      by_cases hsb : F64.signbit y = true
      · have hnp : num ≤ 0 := hs.1 hsb
        have hna : (num.natAbs : Int) = -num := by omega
        dsimp only [signedMag]; simp only [hsb, ↓reduceIte]; rw [hna]
        have : -(mag : Int) * (den : Int) - num = -((mag : Int) * (den : Int) - -num) := by
          rw [Int.neg_mul]; omega
        rw [this, Int.natAbs_neg]
      · have hsf : F64.signbit y = false := Bool.eq_false_iff.mpr hsb
        have hnn : 0 ≤ num := hs.2 hsf
        have hna : (num.natAbs : Int) = num := by omega
        dsimp only [signedMag]; simp only [hsf, Bool.false_eq_true, ↓reduceIte]; rw [hna]
    rw [hnum_sign]
    exact Int.ofNat_le.mpr hmag_err
  have hround_eq : F64.round y .RoundNearest =
      if mag == 0 then F64.zero (F64.signbit y) else F64.ofInt signedMag := by
    change (if F64.isnan y then _ else if F64.isinf y then y else _) = _
    simp only [hynan, hyinf, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hround_eq]
  by_cases hm0 : mag = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte]
    have hz0 : F64.isfinite (F64.zero (F64.signbit y)) = true ∧
        exactValue64 (F64.zero (F64.signbit y)) = 0 := by
      cases F64.signbit y
      · refine ⟨by decide, ?_⟩
        unfold exactValue64 F64.toRat
        simp only [show F64.isfinite (F64.zero false) = true by decide,
          show F64.exponentField (F64.zero false) = 0 by decide,
          show F64.fraction (F64.zero false) = 0 by decide,
          show F64.signbit (F64.zero false) = false by decide,
          show ¬ ((-1074 : Int) ≥ 0) by decide,
          Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
          Nat.add_zero, Int.natCast_zero, Rat.zero_divInt]
      · refine ⟨by decide, ?_⟩
        unfold exactValue64 F64.toRat
        simp only [show F64.isfinite (F64.zero true) = true by decide,
          show F64.exponentField (F64.zero true) = 0 by decide,
          show F64.fraction (F64.zero true) = 0 by decide,
          show F64.signbit (F64.zero true) = true by decide,
          show ¬ ((-1074 : Int) ≥ 0) by decide,
          Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
          Nat.add_zero, Int.natCast_zero, Int.neg_zero, Rat.zero_divInt]
    have hsm0 : signedMag /. 1 = 0 := by
      dsimp only [signedMag]; rw [hm0]; split <;> decide
    rw [hsm0] at hsm_err
    refine ⟨hz0.1, ?_⟩
    rw [hz0.2]
    grind
  · simp only [beq_eq_false_iff_ne.mpr hm0, Bool.false_eq_true, ↓reduceIte]
    have hsm_abs : signedMag.natAbs ≤ 2 ^ 55 := by
      dsimp only [signedMag]
      split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
    have hwf := roundRatWithinRoundoff64 signedMag 1 55 false (by decide) (by decide) (by
      rw [abs_divInt_of_pos _ _ (by decide), rat_natCast_eq_divInt (2 ^ 55),
        divInt_le_divInt_of_pos (by decide) (by decide)]
      omega)
    have herr1 : (exactValue64 (F64.ofInt signedMag) - signedMag /. 1).abs ≤ (9 : Rat) := by
      have h1 := hwf.2
      have h2 : (signedMag /. 1).abs ≤ ((2 ^ 55 : Nat) : Rat) := by
        rw [abs_divInt_of_pos _ _ (by decide), rat_natCast_eq_divInt (2 ^ 55),
          divInt_le_divInt_of_pos (by decide) (by decide)]
        omega
      have h3 : (signedMag /. 1).abs * unitError64 ≤ ((2 ^ 55 : Nat) : Rat) * unitError64 :=
        Rat.mul_le_mul_of_nonneg_right h2 rat_unitError64_nonneg
      exact Rat.le_trans h1 (Rat.le_trans (Rat.add_le_add_right.mpr h3) rat_unit_underflow_le_nine)
    refine ⟨hwf.1, Rat.le_trans (rat_abs_triangle _ (signedMag /. 1) _) ?_⟩
    have := rat_add_le_add herr1 hsm_err
    grind

private theorem rat_le_of_abs_nat {n : Int} {d B : Nat} (hd : 0 < d)
    (h : (n /. (d : Int)).abs ≤ (B : Rat)) : n.natAbs ≤ d * B := by
  have hdi : (0 : Int) < (d : Int) := by omega
  rw [rat_natCast_eq_divInt B, abs_divInt_of_pos _ _ hdi, divInt_le_divInt_of_pos hdi (by decide), Int.mul_one] at h
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, Int.mul_comm]
  exact h

private theorem rat_neg_half_eq : -(1 / 2 : Rat) = (-1 : Int) /. 2 := by
  have h : (2 : Rat) * (-(1 / 2 : Rat)) = (2 : Rat) * ((-1 : Int) /. 2) := by
    have h1 : (2 : Rat) * (-(1 / 2 : Rat)) = -1 := by grind
    have h2 : (2 : Rat) * ((-1 : Int) /. 2) = -1 := by
      rw [show (2 : Rat) = (2 : Int) /. 1 by decide, Rat.divInt_mul_divInt]
      decide
    rw [h1, h2]
  grind

private theorem rat_neg_half_abs : (-(1 / 2 : Rat)).abs = (1 / 2 : Rat) := by
  rw [Rat.abs_of_nonpos (by grind)]; grind

private theorem piReduce_magLe4 {T : FTy} (hT : T = .f32 ∨ T = .f64) (a : FV T)
    (ha : MagLe (if T = .f32 then 24 else 53) a) :
    MagLe 4 (TrigPi.piReduce a).1 := by
  unfold TrigPi.piReduce
  dsimp only
  rcases hT with rfl | rfl
  · simp only [↓reduceIte] at ha
    have hba : (exactValFl a).abs ≤ ((2 ^ 24 : Nat) : Rat) := by
      unfold exactValFl
      have hdp : (0 : Int) < (a.toRat.2 : Int) := Int.natCast_pos.mpr (floatCheckFlRatDenPos single a ha.1)
      rw [abs_divInt_of_pos _ _ hdp, rat_natCast_eq_divInt (2 ^ 24),
        divInt_le_divInt_of_pos hdp (by decide), Int.mul_one]
      have := ha.2; simp only [Nat.one_mul] at this
      have h' := Int.ofNat_le.mpr this; rw [Int.natCast_mul, Int.mul_comm] at h'; exact h'
    have hda : F64.isfinite (toD a) = true ∧ (exactValue64 (toD a) - exactValFl a).abs ≤ (1 : Rat) := by
      rw [toD_f32_finite a ha.1]
      have hw := roundRatWithinRoundoff64 a.toRat.1 a.toRat.2 24 a.signbit
        (floatCheckFlRatDenPos single a ha.1) (by decide) hba
      refine ⟨hw.1, Rat.le_trans hw.2 ?_⟩
      have h1 := Rat.mul_le_mul_of_nonneg_right hba rat_unitError64_nonneg
      exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (rat_unit_underflow_le_one (2 ^ 24) (by decide))
    have h2 : toD (ofInt .f32 2) = F64.ofInt 2 := by decide
    have h2v : exactValue64 (F64.ofInt 2) = (2 : Rat) := by decide
    have htwoAD : F64.isfinite (F64.mul (toD (ofInt .f32 2)) (toD a)) = true ∧
        (exactValue64 (F64.mul (toD (ofInt .f32 2)) (toD a)) - 2 * exactValFl a).abs ≤ (3 : Rat) := by
      have hda_abs : (exactValue64 (toD a)).abs ≤ ((2 ^ 24 : Nat) : Rat) + 1 := by
        have htri := rat_abs_triangle (exactValue64 (toD a)) (exactValFl a) 0
        rw [rat_sub_zero, rat_sub_zero] at htri
        grind
      have hprod_abs : (exactValue64 (toD (ofInt .f32 2)) * exactValue64 (toD a)).abs ≤ ((2 ^ 26 : Nat) : Rat) := by
        rw [h2, h2v, rat_abs_mul, show (2 : Rat).abs = 2 by decide]
        have h1 : ((2 ^ 24 : Nat) : Rat) = 16777216 := by decide
        have h2' : ((2 ^ 26 : Nat) : Rat) = 67108864 := by decide
        grind
      have hmw := mulWithinRoundoff64 (toD (ofInt .f32 2)) (toD a) (by rw [h2]; decide) hda.1 26 (by decide) hprod_abs
      refine ⟨hmw.1, Rat.le_trans (rat_abs_triangle _ (exactValue64 (toD (ofInt .f32 2)) * exactValue64 (toD a)) _) ?_⟩
      have he1 : (exactValue64 (F64.mul (toD (ofInt .f32 2)) (toD a)) -
          exactValue64 (toD (ofInt .f32 2)) * exactValue64 (toD a)).abs ≤ (1 : Rat) := by
        have h1 := Rat.mul_le_mul_of_nonneg_right hprod_abs rat_unitError64_nonneg
        exact Rat.le_trans hmw.2 (Rat.le_trans (Rat.add_le_add_right.mpr h1)
          (rat_unit_underflow_le_one (2 ^ 26) (by decide)))
      have he2 : (exactValue64 (toD (ofInt .f32 2)) * exactValue64 (toD a) - 2 * exactValFl a).abs ≤ (2 : Rat) := by
        rw [h2, h2v, show (2 : Rat) * exactValue64 (toD a) - 2 * exactValFl a =
            2 * (exactValue64 (toD a) - exactValFl a) by grind,
          rat_abs_mul, show (2 : Rat).abs = 2 by decide]
        grind
      grind
    let twoA : FV .f32 := mul (ofInt .f32 2) a
    have h2m : MagLe 1 (ofInt .f32 2) := by decide
    have htwoA_mag : MagLe 25 twoA := fv_mul_magLe (Or.inl rfl) h2m ha (by decide)
    have htwoA_err : (exactValFl twoA - 2 * exactValFl a).abs ≤ (7 : Rat) := by
      dsimp only [twoA, mul]
      rw [ofD_f32_finite _ htwoAD.1]
      have htwoAD_rat : (F64.toRat (F64.mul (toD (ofInt .f32 2)) (toD a))).1.natAbs ≤
          (F64.toRat (F64.mul (toD (ofInt .f32 2)) (toD a))).2 * 2 ^ 26 := by
        obtain ⟨hxf, hxb⟩ := fv_toD_magLe (Or.inl rfl) h2m (by decide)
        obtain ⟨hyf, hyb⟩ := fv_toD_magLe (Or.inl rfl) ha (by decide)
        rw [mul_fin _ _ (finite_not_nan _ hxf) (finite_not_nan _ hyf) (finite_not_inf _ hxf) (finite_not_inf _ hyf)]
        have hrb := (f64_roundRat_magLe
          ((toD (ofInt .f32 2)).toRat.1 * (toD a).toRat.1)
          ((toD (ofInt .f32 2)).toRat.2 * (toD a).toRat.2) 25
          (F64.signbit (toD (ofInt .f32 2)) != F64.signbit (toD a))
          (Nat.mul_pos (toRat_den_pos _ hxf) (toRat_den_pos _ hyf))
          (by decide) (by
            rw [Int.natAbs_mul, show (25 : Nat) = 1 + 24 by decide, Nat.pow_add]
            simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul hxb hyb)).2
        exact Nat.le_trans hrb (Nat.mul_le_mul_left _ (by decide : 2 ^ 25 ≤ 2 ^ 26))
      have hs : (exactValFl (Fl.roundRat (F64.toRat (F64.mul (toD (ofInt .f32 2)) (toD a))).1
          (F64.toRat (F64.mul (toD (ofInt .f32 2)) (toD a))).2
          (Fl.ofF64 (F64.mul (toD (ofInt .f32 2)) (toD a))).signbit : Fl single) -
          exactValue64 (F64.mul (toD (ofInt .f32 2)) (toD a))).abs ≤ (4 : Rat) :=
        single_roundRat_abs_err _ _
          (Fl.ofF64 (F64.mul (toD (ofInt .f32 2)) (toD a))).signbit
          (toRat_den_pos _ htwoAD.1) htwoAD_rat
      have htri := rat_abs_triangle (exactValFl (Fl.roundRat (F64.toRat (F64.mul (toD (ofInt .f32 2)) (toD a))).1
        (F64.toRat (F64.mul (toD (ofInt .f32 2)) (toD a))).2
        (Fl.ofF64 (F64.mul (toD (ofInt .f32 2)) (toD a))).signbit : Fl single))
        (exactValue64 (F64.mul (toD (ofInt .f32 2)) (toD a))) (2 * exactValFl a)
      exact Rat.le_trans htri (by have := rat_add_le_add hs htwoAD.2; grind)
    have hdtwoA : F64.isfinite (toD twoA) = true ∧ (exactValue64 (toD twoA) - exactValFl twoA).abs ≤ (1 : Rat) ∧
        (F64.toRat (toD twoA)).1.natAbs ≤ (F64.toRat (toD twoA)).2 * 2 ^ 25 := by
      have hbd := fv_toD_magLe (Or.inl rfl) htwoA_mag (by decide)
      rw [toD_f32_finite twoA htwoA_mag.1]
      have hba2 : (exactValFl twoA).abs ≤ ((2 ^ 25 : Nat) : Rat) := by
        unfold exactValFl
        have hdp : (0 : Int) < (twoA.toRat.2 : Int) := Int.natCast_pos.mpr (floatCheckFlRatDenPos single twoA htwoA_mag.1)
        rw [abs_divInt_of_pos _ _ hdp, rat_natCast_eq_divInt (2 ^ 25),
          divInt_le_divInt_of_pos hdp (by decide), Int.mul_one]
        have := htwoA_mag.2; simp only [Nat.one_mul] at this
        have h' := Int.ofNat_le.mpr this; rw [Int.natCast_mul, Int.mul_comm] at h'; exact h'
      have hw := roundRatWithinRoundoff64 twoA.toRat.1 twoA.toRat.2 25 twoA.signbit
        (floatCheckFlRatDenPos single twoA htwoA_mag.1) (by decide) hba2
      have h1 := Rat.mul_le_mul_of_nonneg_right hba2 rat_unitError64_nonneg
      refine ⟨hw.1, Rat.le_trans hw.2 (Rat.le_trans (Rat.add_le_add_right.mpr h1)
        (rat_unit_underflow_le_one (2 ^ 25) (by decide))), ?_⟩
      rw [← toD_f32_finite twoA htwoA_mag.1]
      exact hbd.2
    have hrnd := f64_round_nearest_err (toD twoA) hdtwoA.1 (Nat.le_trans hdtwoA.2.2 (Nat.mul_le_mul_left _ (by decide)))
    let nD : F64 := F64.round (toD twoA) .RoundNearest
    have hnD_err : (exactValue64 nD - 2 * exactValFl a).abs ≤ (18 : Rat) := by
      have h2 := rat_abs_triangle (exactValue64 nD) (exactValue64 (toD twoA)) (exactValFl twoA)
      have h3 := rat_abs_triangle (exactValue64 nD) (exactValFl twoA) (2 * exactValFl a)
      grind
    have hnD_rat : (F64.toRat nD).1.natAbs ≤ (F64.toRat nD).2 * 2 ^ 26 := by
      apply rat_le_of_abs_nat (toRat_den_pos nD hrnd.1)
      have htri := rat_abs_triangle (exactValue64 nD) (2 * exactValFl a) 0
      rw [rat_sub_zero, rat_sub_zero] at htri
      have h2a : (2 * exactValFl a).abs ≤ ((2 ^ 25 : Nat) : Rat) := by
        rw [rat_abs_mul, show (2 : Rat).abs = 2 by decide]
        have h1 : ((2 ^ 24 : Nat) : Rat) = 16777216 := by decide
        have h2' : ((2 ^ 25 : Nat) : Rat) = 33554432 := by decide
        grind
      have h25 : ((2 ^ 25 : Nat) : Rat) = 33554432 := by decide
      have h26 : ((2 ^ 26 : Nat) : Rat) = 67108864 := by decide
      grind
    let nF : FV .f32 := roundI twoA
    have hnF_mag : MagLe 26 nF := fv_ofD_magLe (Or.inl rfl) hrnd.1 hnD_rat (by decide)
    have hnF_fin : nF.isfinite = true := hnF_mag.1
    have hnF_err : (exactValFl nF - 2 * exactValFl a).abs ≤ (22 : Rat) := by
      have hs : (exactValFl nF - exactValue64 nD).abs ≤ (4 : Rat) := by
        dsimp only [nF, roundI]
        rw [ofD_f32_finite nD hrnd.1]
        exact single_roundRat_abs_err _ _ _ (toRat_den_pos nD hrnd.1) hnD_rat
      have htri := rat_abs_triangle (exactValFl nF) (exactValue64 nD) (2 * exactValFl a)
      grind
    let h32 : FV .f32 := Fl.ofBits 0xbf000000
    let h64 : F64 := F64.ofBits 0xbfe0000000000000
    have hhalf : neg (div (one .f32) (ofInt .f32 2)) = h32 := by decide
    have hhalf_fin : h32.isfinite = true := by decide
    have hhalf_val : exactValFl h32 = (-1 : Int) /. 2 := by decide
    have hhalf_toD : toD h32 = h64 := by decide
    have hhalfD_val : exactValue64 h64 = (-1 : Int) /. 2 := by decide
    have hhalfD_fin : F64.isfinite h64 = true := by decide
    -- Bound the exact rational (-1/2)*nF + a
    let hval := -(1 / 2 : Rat) * exactValFl nF + exactValFl a
    have hhval_le : hval.abs ≤ (11 : Rat) := by
      have heq : hval = -(1 / 2 : Rat) * (exactValFl nF - 2 * exactValFl a) := by dsimp only [hval]; grind
      rw [heq, rat_abs_mul, rat_neg_half_abs]
      grind
    -- Bound wide = ofD (F64.fma (toD h32) (toD nF) (toD a))
    have hwide : MagLe 4 (ofD (F64.fma (toD h32) (toD nF) (toD a)) : FV .f32) := by
      have hdnF : F64.isfinite (toD nF) = true ∧ (exactValue64 (toD nF) - exactValFl nF).abs ≤ (1 : Rat) := by
        rw [toD_f32_finite nF hnF_fin]
        have hbn : (exactValFl nF).abs ≤ ((2 ^ 26 : Nat) : Rat) := by
          unfold exactValFl
          have hdp : (0 : Int) < (nF.toRat.2 : Int) := Int.natCast_pos.mpr (floatCheckFlRatDenPos single nF hnF_fin)
          rw [abs_divInt_of_pos _ _ hdp, rat_natCast_eq_divInt (2 ^ 26),
            divInt_le_divInt_of_pos hdp (by decide), Int.mul_one]
          have := hnF_mag.2; simp only [Nat.one_mul] at this
          have h' := Int.ofNat_le.mpr this; rw [Int.natCast_mul, Int.mul_comm] at h'; exact h'
        have hw := roundRatWithinRoundoff64 nF.toRat.1 nF.toRat.2 26 nF.signbit
          (floatCheckFlRatDenPos single nF hnF_fin) (by decide) hbn
        have h1 := Rat.mul_le_mul_of_nonneg_right hbn rat_unitError64_nonneg
        exact ⟨hw.1, Rat.le_trans hw.2 (Rat.le_trans (Rat.add_le_add_right.mpr h1)
          (rat_unit_underflow_le_one (2 ^ 26) (by decide)))⟩
      rw [hhalf_toD]
      have hfma : F64.fma h64 (toD nF) (toD a) =
          F64.roundRat
            ((F64.toRat h64).1 * (F64.toRat (toD nF)).1 * ((F64.toRat (toD a)).2 : Int) +
              (F64.toRat (toD a)).1 * (((F64.toRat h64).2 * (F64.toRat (toD nF)).2 : Nat) : Int))
            ((F64.toRat h64).2 * (F64.toRat (toD nF)).2 * (F64.toRat (toD a)).2)
            ((F64.signbit h64 != F64.signbit (toD nF)) && F64.signbit (toD a)) := by
        unfold F64.fma
        simp only [finite_not_nan _ hhalfD_fin, finite_not_nan _ hdnF.1, finite_not_nan _ hda.1,
          finite_not_inf _ hhalfD_fin, finite_not_inf _ hdnF.1, finite_not_inf _ hda.1,
          Bool.false_and, Bool.and_false, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte]
      have hden_pos : 0 < (F64.toRat h64).2 * (F64.toRat (toD nF)).2 * (F64.toRat (toD a)).2 :=
        Nat.mul_pos (Nat.mul_pos (toRat_den_pos _ hhalfD_fin) (toRat_den_pos _ hdnF.1)) (toRat_den_pos _ hda.1)
      have hrat_eq : ((F64.toRat h64).1 * (F64.toRat (toD nF)).1 * ((F64.toRat (toD a)).2 : Int) +
            (F64.toRat (toD a)).1 * (((F64.toRat h64).2 * (F64.toRat (toD nF)).2 : Nat) : Int)) /.
            (((F64.toRat h64).2 * (F64.toRat (toD nF)).2 * (F64.toRat (toD a)).2 : Nat) : Int) =
          -(1 / 2 : Rat) * exactValue64 (toD nF) + exactValue64 (toD a) := by
        rw [rat_neg_half_eq, ← hhalfD_val]; unfold exactValue64
        have hd0 : ((F64.toRat h64).2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (toRat_den_pos _ hhalfD_fin))
        have hd1 : ((F64.toRat (toD nF)).2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (toRat_den_pos _ hdnF.1))
        have hd2 : ((F64.toRat (toD a)).2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (toRat_den_pos _ hda.1))
        rw [Rat.divInt_mul_divInt, Rat.divInt_add_divInt _ _ (Int.mul_ne_zero hd0 hd1) hd2,
          Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
      have hrat_le : ((-(1 / 2 : Rat) * exactValue64 (toD nF) + exactValue64 (toD a))).abs ≤ (16 : Rat) := by
        have hdiff : (-(1 / 2 : Rat) * exactValue64 (toD nF) + exactValue64 (toD a)) - hval =
            -(1 / 2 : Rat) * (exactValue64 (toD nF) - exactValFl nF) + (exactValue64 (toD a) - exactValFl a) := by
          dsimp only [hval]; grind
        have hd_le : ((-(1 / 2 : Rat) * exactValue64 (toD nF) + exactValue64 (toD a)) - hval).abs ≤ (2 : Rat) := by
          rw [hdiff]
          have hadd := rat_abs_add_le (-(1 / 2 : Rat) * (exactValue64 (toD nF) - exactValFl nF))
            (exactValue64 (toD a) - exactValFl a)
          rw [rat_abs_mul, rat_neg_half_abs] at hadd
          grind
        have htri := rat_abs_triangle (-(1 / 2 : Rat) * exactValue64 (toD nF) + exactValue64 (toD a)) hval 0
        rw [rat_sub_zero, rat_sub_zero] at htri
        grind
      have hnum_le : ((F64.toRat h64).1 * (F64.toRat (toD nF)).1 * ((F64.toRat (toD a)).2 : Int) +
            (F64.toRat (toD a)).1 * (((F64.toRat h64).2 * (F64.toRat (toD nF)).2 : Nat) : Int)).natAbs ≤
          ((F64.toRat h64).2 * (F64.toRat (toD nF)).2 * (F64.toRat (toD a)).2) * 2 ^ 4 := by
        rw [show (2 ^ 4 : Nat) = 16 by decide]
        exact rat_le_of_abs_nat hden_pos (by rw [hrat_eq]; exact hrat_le)
      obtain ⟨hff, hfb⟩ := f64_roundRat_magLe _ _ 4 _ hden_pos (by decide) hnum_le
      rw [← hfma] at hff hfb
      exact fv_ofD_magLe (Or.inl rfl) hff hfb (by decide)
    -- Now unfold muladd/fma on .f32
    change MagLe 4 (muladd (neg (div (one .f32) (ofInt .f32 2))) nF a)
    rw [hhalf]
    unfold muladd fma
    simp only [show (FTy.f32 = FTy.f64) = false by decide, hhalf_fin, hnF_fin, ha.1,
      Bool.and_self, ↓reduceIte, Bool.false_eq_true]
    split
    · exact hwide
    · have hden_pos : 0 < h32.toRat.2 * nF.toRat.2 * a.toRat.2 :=
        Nat.mul_pos (Nat.mul_pos (floatCheckFlRatDenPos single h32 hhalf_fin)
          (floatCheckFlRatDenPos single nF hnF_fin))
          (floatCheckFlRatDenPos single a ha.1)
      have hrat_eq : (h32.toRat.1 * nF.toRat.1 * (a.toRat.2 : Int) +
            a.toRat.1 * ((h32.toRat.2 * nF.toRat.2 : Nat) : Int)) /.
            ((h32.toRat.2 * nF.toRat.2 * a.toRat.2 : Nat) : Int) = hval := by
        dsimp only [hval]; rw [rat_neg_half_eq, ← hhalf_val]; unfold exactValFl
        have hd0 : (h32.toRat.2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (floatCheckFlRatDenPos single h32 hhalf_fin))
        have hd1 : (nF.toRat.2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (floatCheckFlRatDenPos single nF hnF_fin))
        have hd2 : (a.toRat.2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (floatCheckFlRatDenPos single a ha.1))
        rw [Rat.divInt_mul_divInt, Rat.divInt_add_divInt _ _ (Int.mul_ne_zero hd0 hd1) hd2,
          Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
      apply fl_roundRat_magLe single (Or.inl rfl) _ _ 4 false hden_pos (by decide)
      rw [show (2 ^ 4 : Nat) = 16 by decide]
      exact rat_le_of_abs_nat hden_pos (by rw [hrat_eq]; grind)
  · -- T = .f64, |a| ≤ 2^53
    simp only [show (FTy.f64 = FTy.f32) = false by decide, Bool.false_eq_true, ↓reduceIte] at ha
    have hba : (exactValue64 (toD a)).abs ≤ ((2 ^ 53 : Nat) : Rat) := by
      unfold exactValue64; rw [fv64_toD_toRat a]
      have hdp : (0 : Int) < (a.toRat.2 : Int) := Int.natCast_pos.mpr (floatCheckFlRatDenPos FTy.f64.fmt a ha.1)
      rw [abs_divInt_of_pos _ _ hdp, rat_natCast_eq_divInt (2 ^ 53),
        divInt_le_divInt_of_pos hdp (by decide), Int.mul_one]
      have := ha.2; simp only [Nat.one_mul] at this
      have h' := Int.ofNat_le.mpr this; rw [Int.natCast_mul, Int.mul_comm] at h'; exact h'
    have hda_fin : F64.isfinite (toD a) = true := by
      rw [fv64_toD_isfinite a]; exact ha.1
    have h2 : toD (ofInt .f64 2) = F64.ofInt 2 := by decide
    have h2v : exactValue64 (F64.ofInt 2) = (2 : Rat) := by decide
    have hprod_abs : (exactValue64 (toD (ofInt .f64 2)) * exactValue64 (toD a)).abs ≤ ((2 ^ 54 : Nat) : Rat) := by
      rw [h2, h2v, rat_abs_mul, show (2 : Rat).abs = 2 by decide]
      have h53 : ((2 ^ 53 : Nat) : Rat) = 9007199254740992 := by decide
      have h54 : ((2 ^ 54 : Nat) : Rat) = 18014398509481984 := by decide
      grind
    have hmw := mulWithinRoundoff64 (toD (ofInt .f64 2)) (toD a) (by rw [h2]; decide) hda_fin 54 (by decide) hprod_abs
    have htwoA_err : (exactValue64 (F64.mul (toD (ofInt .f64 2)) (toD a)) - 2 * exactValue64 (toD a)).abs ≤ (9 : Rat) := by
      rw [h2, h2v] at hmw hprod_abs
      have h1 := Rat.mul_le_mul_of_nonneg_right hprod_abs rat_unitError64_nonneg
      have h54_55 : ((2 ^ 54 : Nat) : Rat) ≤ ((2 ^ 55 : Nat) : Rat) := by
        have h54 : ((2 ^ 54 : Nat) : Rat) = 18014398509481984 := by decide
        have h55 : ((2 ^ 55 : Nat) : Rat) = 36028797018963968 := by decide
        grind
      have h2' := Rat.mul_le_mul_of_nonneg_right h54_55 rat_unitError64_nonneg
      exact Rat.le_trans hmw.2 (Rat.le_trans (Rat.add_le_add_right.mpr (Rat.le_trans h1 h2')) rat_unit_underflow_le_nine)
    have htwoA_rat : (F64.toRat (F64.mul (toD (ofInt .f64 2)) (toD a))).1.natAbs ≤
        (F64.toRat (F64.mul (toD (ofInt .f64 2)) (toD a))).2 * 2 ^ 54 := by
      have h2m : MagLe 1 (ofInt .f64 2) := by decide
      obtain ⟨hxf, hxb⟩ := fv_toD_magLe (Or.inr rfl) h2m (by decide)
      obtain ⟨hyf, hyb⟩ := fv_toD_magLe (Or.inr rfl) ha (by decide)
      rw [mul_fin _ _ (finite_not_nan _ hxf) (finite_not_nan _ hyf) (finite_not_inf _ hxf) (finite_not_inf _ hyf)]
      exact (f64_roundRat_magLe _ _ 54 _ (Nat.mul_pos (toRat_den_pos _ hxf) (toRat_den_pos _ hyf))
        (by decide) (by
          rw [Int.natAbs_mul, show (54 : Nat) = 1 + 53 by decide, Nat.pow_add]
          simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul hxb hyb)).2
    have htoD_twoA : toD (mul (ofInt .f64 2) a) = F64.mul (toD (ofInt .f64 2)) (toD a) :=
      fv64_toD_ofD _
    have hrnd := f64_round_nearest_err (F64.mul (toD (ofInt .f64 2)) (toD a)) hmw.1 htwoA_rat
    let nD : F64 := F64.round (toD (mul (ofInt .f64 2) a)) .RoundNearest
    have hnD_fin : F64.isfinite nD = true := by dsimp only [nD]; rw [htoD_twoA]; exact hrnd.1
    have hnD_err : (exactValue64 nD - 2 * exactValue64 (toD a)).abs ≤ (19 : Rat) := by
      dsimp only [nD]; rw [htoD_twoA]
      have htri := rat_abs_triangle (exactValue64 (F64.round (F64.mul (toD (ofInt .f64 2)) (toD a)) .RoundNearest))
        (exactValue64 (F64.mul (toD (ofInt .f64 2)) (toD a))) (2 * exactValue64 (toD a))
      grind
    have htoD_n : toD (roundI (mul (ofInt .f64 2) a)) = nD :=
      fv64_toD_ofD _
    let h64 : F64 := F64.ofBits 0xbfe0000000000000
    have hhalf_toD : toD (neg (div (one .f64) (ofInt .f64 2))) = h64 := by decide
    have hhalfD_val : exactValue64 h64 = (-1 : Int) /. 2 := by decide
    have hhalfD_fin : F64.isfinite h64 = true := by decide
    unfold muladd fma
    simp only [↓reduceIte, hhalf_toD, htoD_n]
    have hfma : F64.fma h64 nD (toD a) =
        F64.roundRat
          ((F64.toRat h64).1 * (F64.toRat nD).1 * ((F64.toRat (toD a)).2 : Int) +
            (F64.toRat (toD a)).1 * (((F64.toRat h64).2 * (F64.toRat nD).2 : Nat) : Int))
          ((F64.toRat h64).2 * (F64.toRat nD).2 * (F64.toRat (toD a)).2)
          ((F64.signbit h64 != F64.signbit nD) && F64.signbit (toD a)) := by
      unfold F64.fma
      simp only [finite_not_nan _ hhalfD_fin, finite_not_nan _ hnD_fin, finite_not_nan _ hda_fin,
        finite_not_inf _ hhalfD_fin, finite_not_inf _ hnD_fin, finite_not_inf _ hda_fin,
        Bool.false_and, Bool.and_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte]
    have hden_pos : 0 < (F64.toRat h64).2 * (F64.toRat nD).2 * (F64.toRat (toD a)).2 :=
      Nat.mul_pos (Nat.mul_pos (toRat_den_pos _ hhalfD_fin) (toRat_den_pos _ hnD_fin)) (toRat_den_pos _ hda_fin)
    have hrat_eq : ((F64.toRat h64).1 * (F64.toRat nD).1 * ((F64.toRat (toD a)).2 : Int) +
          (F64.toRat (toD a)).1 * (((F64.toRat h64).2 * (F64.toRat nD).2 : Nat) : Int)) /.
          (((F64.toRat h64).2 * (F64.toRat nD).2 * (F64.toRat (toD a)).2 : Nat) : Int) =
        -(1 / 2 : Rat) * (exactValue64 nD - 2 * exactValue64 (toD a)) := by
      have hd0 : ((F64.toRat h64).2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (toRat_den_pos _ hhalfD_fin))
      have hd1 : ((F64.toRat nD).2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (toRat_den_pos _ hnD_fin))
      have hd2 : ((F64.toRat (toD a)).2 : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (toRat_den_pos _ hda_fin))
      have h1 : (-(1 / 2 : Rat) * exactValue64 nD + exactValue64 (toD a)) =
          -(1 / 2 : Rat) * (exactValue64 nD - 2 * exactValue64 (toD a)) := by grind
      rw [← h1, rat_neg_half_eq, ← hhalfD_val]; unfold exactValue64
      rw [Rat.divInt_mul_divInt, Rat.divInt_add_divInt _ _ (Int.mul_ne_zero hd0 hd1) hd2,
        Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    have hrat_le : (-(1 / 2 : Rat) * (exactValue64 nD - 2 * exactValue64 (toD a))).abs ≤ (16 : Rat) := by
      rw [rat_abs_mul, rat_neg_half_abs]
      grind
    have hnum_le : ((F64.toRat h64).1 * (F64.toRat nD).1 * ((F64.toRat (toD a)).2 : Int) +
          (F64.toRat (toD a)).1 * (((F64.toRat h64).2 * (F64.toRat nD).2 : Nat) : Int)).natAbs ≤
        ((F64.toRat h64).2 * (F64.toRat nD).2 * (F64.toRat (toD a)).2) * 2 ^ 4 := by
      rw [show (2 ^ 4 : Nat) = 16 by decide]
      exact rat_le_of_abs_nat hden_pos (by rw [hrat_eq]; exact hrat_le)
    obtain ⟨hff, hfb⟩ := f64_roundRat_magLe _ _ 4 _ hden_pos (by decide) hnum_le
    rw [← hfma] at hff hfb
    exact fv_ofD_magLe (Or.inr rfl) hff hfb (by decide)

private theorem cospiKernelSch_magLe {T : FTy} (hT : T = .f32 ∨ T = .f64)
    (sch : List (FV T)) (x : FV T) (hx : MagLe 4 x)
    (hsch : ∀ c ∈ sch, MagLe 3 c)
    (hlen_lo : 3 ≤ sch.length)
    (hlen : sch.length ≤ if T = .f32 then 6 else 9) :
    MagLe (if T = .f32 then 54 else 81) (TrigPi.cospiKernelSch sch x) := by
  have hnth (k : Nat) (hk : k < 3) : MagLe 3 (Trig.nth sch k) := by
    have hlt : k < sch.length := by omega
    simp only [Trig.nth, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hsch _ (List.getElem_mem hlt)
  have hdrop_mem : ∀ c ∈ sch.drop 3, MagLe 3 c := fun c hc => hsch c (List.mem_of_mem_drop hc)
  have hx2 : MagLe 8 (mul x x) := fv_mul_magLe hT hx hx (by rcases hT with rfl | rfl <;> decide)
  have hc0 : MagLe 3 (Trig.nth sch 0) := hnth 0 (by decide)
  have hc2 : MagLe 3 (neg (Trig.nth sch 1)) := fv_neg_magLe (hnth 1 (by decide))
  have hc2lo : MagLe 3 (neg (Trig.nth sch 2)) := fv_neg_magLe (hnth 2 (by decide))
  have hdrop_len : (sch.drop 3).length ≤ if T = .f32 then 3 else 6 := by
    rw [List.length_drop]; rcases hT with rfl | rfl <;> simp at hlen ⊢ <;> omega
  have hbias_ok : 3 + (8 + 1) * (sch.drop 3).length ≤ T.fmt.bias := by
    rcases hT with rfl | rfl <;> simp [FTy.fmt, single, double, Fmt.bias] at hdrop_len ⊢ <;> omega
  have hhor := fv_horner_magLe hT 8 3 (mul x x) hx2 (sch.drop 3) hdrop_mem hbias_ok
  have hhor' : MagLe (if T = .f32 then 30 else 57) (Trig.horner (mul x x) (sch.drop 3)) :=
    fv_magLe_weaken hhor (by rcases hT with rfl | rfl <;> simp at hdrop_len ⊢ <;> omega)
  unfold TrigPi.cospiKernelSch; dsimp only
  have hr : MagLe (if T = .f32 then 38 else 65) (mul (Trig.horner (mul x x) (sch.drop 3)) (mul x x)) := by
    have := fv_mul_magLe hT hhor' hx2 (by rcases hT with rfl | rfl <;> decide)
    exact fv_magLe_weaken this (by rcases hT with rfl | rfl <;> decide)
  have hax2 : MagLe 11 (mul (neg (Trig.nth sch 1)) (mul x x)) :=
    fv_mul_magLe hT hc2 hx2 (by rcases hT with rfl | rfl <;> decide)
  have hax2lo1 : MagLe 11 (mul (neg (Trig.nth sch 2)) (mul x x)) :=
    fv_mul_magLe hT hc2lo hx2 (by rcases hT with rfl | rfl <;> decide)
  have hax2lo2 : MagLe 12 (add (mul (neg (Trig.nth sch 1)) (mul x x)) (neg (mul (neg (Trig.nth sch 1)) (mul x x)))) :=
    fv_add_magLe hT hax2 (fv_neg_magLe hax2) (by rcases hT with rfl | rfl <;> decide)
  have hax2lo : MagLe 13 (add (mul (neg (Trig.nth sch 2)) (mul x x))
      (add (mul (neg (Trig.nth sch 1)) (mul x x)) (neg (mul (neg (Trig.nth sch 1)) (mul x x))))) :=
    fv_add_magLe hT (fv_magLe_weaken hax2lo1 (by decide)) hax2lo2 (by rcases hT with rfl | rfl <;> decide)
  have hw : MagLe 12 (sub (Trig.nth sch 0) (mul (neg (Trig.nth sch 1)) (mul x x))) :=
    fv_sub_magLe hT (fv_magLe_weaken hc0 (by decide)) hax2 (by rcases hT with rfl | rfl <;> decide)
  have ht1 : MagLe 13 (sub (Trig.nth sch 0) (sub (Trig.nth sch 0) (mul (neg (Trig.nth sch 1)) (mul x x)))) :=
    fv_sub_magLe hT (fv_magLe_weaken hc0 (by decide)) hw (by rcases hT with rfl | rfl <;> decide)
  have ht2 : MagLe 14 (sub (sub (Trig.nth sch 0) (sub (Trig.nth sch 0) (mul (neg (Trig.nth sch 1)) (mul x x))))
      (mul (neg (Trig.nth sch 1)) (mul x x))) :=
    fv_sub_magLe hT ht1 (fv_magLe_weaken hax2 (by decide)) (by rcases hT with rfl | rfl <;> decide)
  have ht3 : MagLe 15 (sub (sub (sub (Trig.nth sch 0) (sub (Trig.nth sch 0) (mul (neg (Trig.nth sch 1)) (mul x x))))
      (mul (neg (Trig.nth sch 1)) (mul x x)))
      (add (mul (neg (Trig.nth sch 2)) (mul x x))
        (add (mul (neg (Trig.nth sch 1)) (mul x x)) (neg (mul (neg (Trig.nth sch 1)) (mul x x)))))) :=
    fv_sub_magLe hT ht2 (fv_magLe_weaken hax2lo (by decide)) (by rcases hT with rfl | rfl <;> decide)
  have hfma := fv_fma_magLe hT hx2 hr ht3 (by rcases hT with rfl | rfl <;> decide)
  have hfma' : MagLe (if T = .f32 then 47 else 74) _ :=
    fv_magLe_weaken hfma (by rcases hT with rfl | rfl <;> decide)
  have hfinal := fv_add_magLe hT (fv_magLe_weaken hw (by rcases hT with rfl | rfl <;> decide)) hfma'
    (by rcases hT with rfl | rfl <;> decide)
  exact fv_magLe_weaken hfinal (by rcases hT with rfl | rfl <;> decide)

private theorem sinpiKernelSch_magLe {T : FTy} (hT : T = .f32 ∨ T = .f64)
    (sch : List (FV T)) (x : FV T) (hx : MagLe 4 x)
    (hsch : ∀ c ∈ sch, MagLe 3 c)
    (hlen_lo : 3 ≤ sch.length)
    (hlen : sch.length ≤ if T = .f32 then 6 else 9) :
    MagLe (if T = .f32 then 54 else 81) (TrigPi.sinpiKernelSch sch x) := by
  have hnth (k : Nat) (hk : k < 3) : MagLe 3 (Trig.nth sch k) := by
    have hlt : k < sch.length := by omega
    simp only [Trig.nth, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hsch _ (List.getElem_mem hlt)
  have hdrop_mem : ∀ c ∈ sch.drop 3, MagLe 3 c := fun c hc => hsch c (List.mem_of_mem_drop hc)
  have hx2 : MagLe 8 (mul x x) := fv_mul_magLe hT hx hx (by rcases hT with rfl | rfl <;> decide)
  have hx4 : MagLe 16 (mul (mul x x) (mul x x)) := fv_mul_magLe hT hx2 hx2 (by rcases hT with rfl | rfl <;> decide)
  have hdrop_len : (sch.drop 3).length ≤ if T = .f32 then 3 else 6 := by
    rw [List.length_drop]; rcases hT with rfl | rfl <;> simp at hlen ⊢ <;> omega
  have hr : MagLe (if T = .f32 then 30 else 57) (if (sch.drop 3).isEmpty then zero T else Trig.horner (mul x x) (sch.drop 3)) := by
    by_cases hemp : (sch.drop 3).isEmpty = true
    · simp only [hemp, ↓reduceIte]
      exact fl_zero_magLeDyadic T.fmt (by rcases hT with rfl | rfl <;> simp [FTy.fmt]) 1 _ false
    · simp only [hemp]
      have hbias_ok : 3 + (8 + 1) * (sch.drop 3).length ≤ T.fmt.bias := by
        rcases hT with rfl | rfl <;> simp [FTy.fmt, single, double, Fmt.bias] at hdrop_len ⊢ <;> omega
      exact fv_magLe_weaken (fv_horner_magLe hT 8 3 (mul x x) hx2 (sch.drop 3) hdrop_mem hbias_ok)
        (by rcases hT with rfl | rfl <;> simp at hdrop_len ⊢ <;> omega)
  unfold TrigPi.sinpiKernelSch; dsimp only
  have hf1 := fv_fma_magLe hT hx4 hr (hnth 1 (by decide)) (by rcases hT with rfl | rfl <;> decide)
  have hf1' : MagLe (if T = .f32 then 47 else 74) _ :=
    fv_magLe_weaken hf1 (by rcases hT with rfl | rfl <;> decide)
  have hf2 := fv_fma_magLe hT (hnth 2 (by decide)) hx2 hf1' (by rcases hT with rfl | rfl <;> decide)
  have hf2' : MagLe (if T = .f32 then 48 else 75) _ :=
    fv_magLe_weaken hf2 (by rcases hT with rfl | rfl <;> decide)
  have hm := fv_mul_magLe hT hx hf2' (by rcases hT with rfl | rfl <;> decide)
  have hm' : MagLe (if T = .f32 then 52 else 79) _ :=
    fv_magLe_weaken hm (by rcases hT with rfl | rfl <;> decide)
  have hf3 := fv_fma_magLe hT (hnth 0 (by decide)) hx hm' (by rcases hT with rfl | rfl <;> decide)
  exact fv_magLe_weaken hf3 (by rcases hT with rfl | rfl <;> decide)

private theorem poly_coeffs_bound_cospi32 : ∀ c ∈ C.cospiPoly32, MagLe 3 c := by
  intro c hc; simp only [C.cospiPoly32, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem poly_coeffs_bound_sinpi32 : ∀ c ∈ C.sinpiPoly32, MagLe 3 c := by
  intro c hc; simp only [C.sinpiPoly32, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem poly_coeffs_bound_cospi64 : ∀ c ∈ C.cospiPoly64, MagLe 3 c := by
  intro c hc; simp only [C.cospiPoly64, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem poly_coeffs_bound_sinpi64 : ∀ c ∈ C.sinpiPoly64, MagLe 3 c := by
  intro c hc; simp only [C.sinpiPoly64, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem poly_coeffs_bound_cosc32 : ∀ c ∈ C.cosc32, MagLe 2 c := by
  intro c hc; simp only [C.cosc32, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem poly_coeffs_bound_cosc64 : ∀ c ∈ C.cosc64, MagLe 2 c := by
  intro c hc; simp only [C.cosc64, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fl_le_pos_iff_bits {f : Fmt} (a b : Fl f)
    (haf : a.isfinite = true) (hbf : b.isfinite = true)
    (has : a.signbit = false) (hbs : b.signbit = false) :
    Fl.le a b = true ↔ a.toBits ≤ b.toBits := by
  have han : a.isnan = false := (floatCheckFlFiniteClasses f a haf).1
  have hbn : b.isnan = false := (floatCheckFlFiniteClasses f b hbf).1
  unfold Fl.le Fl.lt Fl.eq
  simp only [han, hbn, has, hbs, Bool.false_or, Bool.not_false, Bool.true_and,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    rcases h with h1 | h2
    · by_cases hz : (a.iszero && b.iszero) = true
      · simp only [hz, ↓reduceIte, Bool.false_eq_true] at h1
      · simp [hz] at h1; omega
    · rcases h2 with heq | hzz
      · omega
      · rw [Bool.and_eq_true] at hzz
        rcases hzz with ⟨haz, hbz⟩
        have h1 : a.toBits < 2 ^ (f.eb + f.sb) := by
          unfold Fl.signbit at has; simp only [decide_eq_false_iff_not] at has; omega
        have h2 : b.toBits < 2 ^ (f.eb + f.sb) := by
          unfold Fl.signbit at hbs; simp only [decide_eq_false_iff_not] at hbs; omega
        have hm1 : a.magnitude = 0 := by simpa [Fl.iszero] using haz
        have hm2 : b.magnitude = 0 := by simpa [Fl.iszero] using hbz
        unfold Fl.magnitude at hm1 hm2
        rw [Nat.mod_eq_of_lt h1] at hm1; rw [Nat.mod_eq_of_lt h2] at hm2; omega
  · intro h
    by_cases heq : a.toBits = b.toBits
    · exact Or.inr (Or.inl heq)
    · left
      have hlt : a.toBits < b.toBits := by omega
      have hnz : (a.iszero && b.iszero) = false := by
        cases hbz : b.iszero
        · simp
        · have hb0 : b.magnitude = 0 := by simpa [Fl.iszero] using hbz
          have h2 : b.toBits < 2 ^ (f.eb + f.sb) := by
            unfold Fl.signbit at hbs; simp only [decide_eq_false_iff_not] at hbs; omega
          unfold Fl.magnitude at hb0; rw [Nat.mod_eq_of_lt h2] at hb0; omega
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      exact hlt

private theorem abs_signbit_false {T : FTy} (x : FV T) : (abs x).signbit = false := by
  unfold Fl.signbit
  rw [JuliaLean.Derived.Topic4.Group21.trigAbsBits]
  exact decide_eq_false (Nat.not_le_of_lt (JuliaLean.Derived.Topic4.Group21.trigMagnitudeLt x))

private theorem magLe_of_expField_lt {T : FTy} (x : FV T) (hf : x.isfinite = true)
    (b : Nat) (h : x.expField < T.fmt.bias + b) : MagLe b x := by
  refine ⟨hf, ?_⟩
  simp only [Nat.one_mul]
  by_cases he0 : x.expField = 0
  · have hrat := floatCheckFlRatAbs T.fmt x hf
    simp only [he0, beq_self_eq_true, ↓reduceIte, Nat.add_zero] at hrat
    have hfr : x.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hp : ¬ (1 - (T.fmt.bias : Int) - T.fmt.sb ≥ 0) := by
      cases T <;> decide
    simp only [hp, ↓reduceIte] at hrat
    have h1 := congrArg Prod.fst hrat
    have h2 := congrArg Prod.snd hrat
    dsimp only at h1 h2; rw [h1, h2, ← Nat.pow_add]
    have hle : T.fmt.sb ≤ (-(1 - (T.fmt.bias : Int) - T.fmt.sb)).toNat + b := by
      cases T <;> simp [FTy.fmt, half, single, double, Fmt.bias] <;> omega
    exact Nat.le_trans (Nat.le_of_lt hfr) (Nat.pow_le_pow_right (by decide) hle)
  · obtain ⟨_, _, hhi⟩ := floatCheckFlNormalRatBounds T.fmt x hf (by omega) T.fmt.bias b
      (by omega) (by omega)
    exact hhi

private theorem reasonable_magLe {T : FTy} (hT : T = .f32 ∨ T = .f64) (x : FV T)
    (hr : ReasonableFl x) (hf : x.isfinite = true) (hnz : x.iszero = false) :
    MagLe (if T = .f32 then 63 else 511) x := by
  rcases hr with hh | hz | hexp
  · rw [hf] at hh; contradiction
  · rw [hnz] at hz; contradiction
  · apply magLe_of_expField_lt x hf
    unfold ReasonableExp at hexp
    rcases hT with rfl | rfl
    · simp only [FTy.fmt, single, Fmt.bias, ↓reduceIte] at hexp ⊢
      rcases Int.natAbs_eq ((x.expField : Int) - (2 ^ (8 - 1) - 1 : Nat)) with h | h <;> omega
    · simp only [FTy.fmt, double, Fmt.bias, show (FTy.f64 = FTy.f32) = false by decide,
        Bool.false_eq_true, ↓reduceIte] at hexp ⊢
      rcases Int.natAbs_eq ((x.expField : Int) - (2 ^ (11 - 1) - 1 : Nat)) with h | h <;> omega

private theorem piX_and_piXX_bounds {T : FTy} (hT : T = .f32 ∨ T = .f64) (x : FV T)
    (hx : MagLe (if T = .f32 then 63 else 511) x)
    (hxlo : x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 2) :
    MagLeDyadic 7 (if T = .f32 then 62 else 510) (mul (Trig.piT T) x) ∧
    (mul (mul (Trig.piT T) x) x).isfinite = true ∧
    (mul (mul (Trig.piT T) x) x).iszero = false ∧
    (mul (mul (Trig.piT T) x) x).toRat.2 ≤ (mul (mul (Trig.piT T) x) x).toRat.1.natAbs * 2 ^ 3 := by
  have hpi_toD : F64.isfinite (toD (Trig.piT T)) = true ∧
      (F64.toRat (toD (Trig.piT T))).1.natAbs * 2 ≤ (F64.toRat (toD (Trig.piT T))).2 * 7 ∧
      (F64.toRat (toD (Trig.piT T))).2 * 2 ≤ (F64.toRat (toD (Trig.piT T))).1.natAbs := by
    rcases hT with rfl | rfl <;> decide
  obtain ⟨hxdf, hxdb⟩ := fv_toD_magLe hT hx (by rcases hT with rfl | rfl <;> decide)
  have hxdlo : (F64.toRat (toD x)).2 ≤ (F64.toRat (toD x)).1.natAbs * 2 ^ 2 := by
    rcases hT with rfl | rfl
    · have hdp := floatCheckFlRatDenPos FTy.f32.fmt x hx.1
      rw [toD_f32_finite x hx.1, f64_roundRat_eq_toF64 x.toRat.1 x.toRat.2 x.signbit hdp,
        floatCheckFlToF64Rat]
      have hfinD : (Fl.roundRat x.toRat.1 x.toRat.2 x.signbit : Fl double).isfinite = true :=
        (fl_roundRat_magLe double (Or.inr rfl) x.toRat.1 x.toRat.2 63 x.signbit
          hdp (by decide) (by simpa only [Nat.one_mul, ↓reduceIte] using hx.2)).1
      exact (fl_roundRat_ge_pow2 double (Or.inr rfl) x.toRat.1 x.toRat.2 2 x.signbit
        hdp (by decide) hxlo hfinD).2
    · rw [fv64_toD_toRat x]; exact hxlo
  -- Step 1: piXD = F64.mul (toD piT) (toD x)
  let piXD := F64.mul (toD (Trig.piT T)) (toD x)
  have hpiXD_eq : piXD = F64.roundRat ((F64.toRat (toD (Trig.piT T))).1 * (F64.toRat (toD x)).1)
      ((F64.toRat (toD (Trig.piT T))).2 * (F64.toRat (toD x)).2)
      (F64.signbit (toD (Trig.piT T)) != F64.signbit (toD x)) :=
    mul_fin _ _ (finite_not_nan _ hpi_toD.1) (finite_not_nan _ hxdf)
      (finite_not_inf _ hpi_toD.1) (finite_not_inf _ hxdf)
  have hpiXD_den : 0 < (F64.toRat (toD (Trig.piT T))).2 * (F64.toRat (toD x)).2 :=
    Nat.mul_pos (toRat_den_pos _ hpi_toD.1) (toRat_den_pos _ hxdf)
  have hpiXD_num_hi : ((F64.toRat (toD (Trig.piT T))).1 * (F64.toRat (toD x)).1).natAbs ≤
      ((F64.toRat (toD (Trig.piT T))).2 * (F64.toRat (toD x)).2) * (7 * 2 ^ (if T = .f32 then 62 else 510)) := by
    rw [Int.natAbs_mul]
    have h1 := Nat.mul_le_mul hpi_toD.2.1 hxdb
    have hpow : 2 ^ (if T = .f32 then 63 else 511) = 2 * 2 ^ (if T = .f32 then 62 else 510) := by
      rw [← Nat.pow_succ']
      congr 1
      rcases hT with rfl | rfl <;> rfl
    rw [hpow] at h1
    have h2 : ((F64.toRat (toD (Trig.piT T))).1.natAbs * (F64.toRat (toD x)).1.natAbs) * 2 ≤
        ((F64.toRat (toD (Trig.piT T))).2 * (F64.toRat (toD x)).2 * (7 * 2 ^ (if T = .f32 then 62 else 510))) * 2 := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    exact Nat.le_of_mul_le_mul_right h2 (by decide)
  obtain ⟨hpiXDf, hpiXDb⟩ : F64.isfinite piXD = true ∧
      (F64.toRat piXD).1.natAbs ≤ (F64.toRat piXD).2 * (7 * 2 ^ (if T = .f32 then 62 else 510)) := by
    rw [hpiXD_eq]
    exact f64_roundRat_le_dyadic _ _ 7 _ _ hpiXD_den (by decide) (by decide)
      (by rcases hT with rfl | rfl <;> decide) hpiXD_num_hi
  have hpiXD_lo : (F64.toRat piXD).2 ≤ (F64.toRat piXD).1.natAbs * 2 ^ 1 := by
    rw [hpiXD_eq, f64_roundRat_eq_toF64 _ _ _ hpiXD_den, floatCheckFlToF64Rat]
    have hfinfl : (Fl.roundRat ((F64.toRat (toD (Trig.piT T))).1 * (F64.toRat (toD x)).1)
        ((F64.toRat (toD (Trig.piT T))).2 * (F64.toRat (toD x)).2)
        (F64.signbit (toD (Trig.piT T)) != F64.signbit (toD x)) : Fl double).isfinite = true := by
      rw [← (floatCheckFlToF64Classes _).1, ← f64_roundRat_eq_toF64 _ _ _ hpiXD_den, ← hpiXD_eq]; exact hpiXDf
    apply (fl_roundRat_ge_pow2 double (Or.inr rfl) _ _ 1 _ hpiXD_den (by decide) _ hfinfl).2
    rw [Int.natAbs_mul]
    have h1 := Nat.mul_le_mul hpi_toD.2.2 hxdlo
    have h2 : ((F64.toRat (toD (Trig.piT T))).2 * (F64.toRat (toD x)).2) * 2 ≤
        ((F64.toRat (toD (Trig.piT T))).1.natAbs * (F64.toRat (toD x)).1.natAbs * 2 ^ 1) * 2 := by
      simpa only [show (2 ^ 2 : Nat) = 2 ^ 1 * 2 by decide, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    exact Nat.le_of_mul_le_mul_right h2 (by decide)
  -- Step 2: piX = ofD piXD : FV T
  let piX : FV T := mul (Trig.piT T) x
  have hpiX : MagLeDyadic 7 (if T = .f32 then 62 else 510) piX :=
    fv_ofD_le_dyadic hT hpiXDf hpiXDb (by decide) (by rcases hT with rfl | rfl <;> decide)
      (by rcases hT with rfl | rfl <;> decide)
  have hpiX_lo : piX.toRat.2 ≤ piX.toRat.1.natAbs * 2 ^ 1 := by
    dsimp only [piX, mul]
    rcases hT with rfl | rfl
    · rw [ofD_f32_finite piXD hpiXDf]
      have hfinS : (Fl.roundRat (F64.toRat piXD).1 (F64.toRat piXD).2 (Fl.ofF64 piXD).signbit : Fl single).isfinite = true := by
        have := hpiX.1
        dsimp only [piX, mul] at this; rw [ofD_f32_finite piXD hpiXDf] at this
        exact this
      exact (fl_roundRat_ge_pow2 single (Or.inl rfl) _ _ 1 _ (toRat_den_pos _ hpiXDf) (by decide) hpiXD_lo hfinS).2
    · rw [fv64_ofD_toRat]; exact hpiXD_lo
  -- Step 3: piX_toD and piXXD = F64.mul (toD piX) (toD x)
  obtain ⟨hpiXdf, hpiXdb⟩ := fv_toD_le_dyadic hT hpiX (by decide) (by decide)
    (by rcases hT with rfl | rfl <;> decide)
  have hpiXdlo : (F64.toRat (toD piX)).2 ≤ (F64.toRat (toD piX)).1.natAbs * 2 ^ 1 := by
    rcases hT with rfl | rfl
    · have hdp := floatCheckFlRatDenPos FTy.f32.fmt piX hpiX.1
      rw [toD_f32_finite piX hpiX.1, f64_roundRat_eq_toF64 piX.toRat.1 piX.toRat.2 piX.signbit hdp,
        floatCheckFlToF64Rat]
      have hfinD : (Fl.roundRat piX.toRat.1 piX.toRat.2 piX.signbit : Fl double).isfinite = true :=
        (fl_roundRat_le_dyadic double (Or.inr rfl) piX.toRat.1 piX.toRat.2 7 62 piX.signbit
          hdp (by decide) (by decide) (by decide) hpiX.2).1
      exact (fl_roundRat_ge_pow2 double (Or.inr rfl) _ _ 1 _ hdp
        (by decide) hpiX_lo hfinD).2
    · rw [fv64_toD_toRat piX]; exact hpiX_lo
  let piXXD := F64.mul (toD piX) (toD x)
  have hpiXXD_eq : piXXD = F64.roundRat ((F64.toRat (toD piX)).1 * (F64.toRat (toD x)).1)
      ((F64.toRat (toD piX)).2 * (F64.toRat (toD x)).2)
      (F64.signbit (toD piX) != F64.signbit (toD x)) :=
    mul_fin _ _ (finite_not_nan _ hpiXdf) (finite_not_nan _ hxdf)
      (finite_not_inf _ hpiXdf) (finite_not_inf _ hxdf)
  have hpiXXD_den : 0 < (F64.toRat (toD piX)).2 * (F64.toRat (toD x)).2 :=
    Nat.mul_pos (toRat_den_pos _ hpiXdf) (toRat_den_pos _ hxdf)
  have hpiXXD_num_hi : ((F64.toRat (toD piX)).1 * (F64.toRat (toD x)).1).natAbs ≤
      ((F64.toRat (toD piX)).2 * (F64.toRat (toD x)).2) * (7 * 2 ^ (if T = .f32 then 125 else 1021)) := by
    rw [Int.natAbs_mul]
    have h1 := Nat.mul_le_mul hpiXdb hxdb
    have hpow : 2 ^ (if T = .f32 then 62 else 510) * 2 ^ (if T = .f32 then 63 else 511) =
        2 ^ (if T = .f32 then 125 else 1021) := by
      rw [← Nat.pow_add]; rcases hT with rfl | rfl <;> rfl
    rw [← hpow]
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
  obtain ⟨hpiXXDf, hpiXXDb⟩ : F64.isfinite piXXD = true ∧
      (F64.toRat piXXD).1.natAbs ≤ (F64.toRat piXXD).2 * (7 * 2 ^ (if T = .f32 then 125 else 1021)) := by
    rw [hpiXXD_eq]
    exact f64_roundRat_le_dyadic _ _ 7 _ _ hpiXXD_den (by decide) (by decide)
      (by rcases hT with rfl | rfl <;> decide) hpiXXD_num_hi
  have hpiXXD_lo : F64.iszero piXXD = false ∧ (F64.toRat piXXD).2 ≤ (F64.toRat piXXD).1.natAbs * 2 ^ 3 := by
    rw [hpiXXD_eq, f64_roundRat_eq_toF64 _ _ _ hpiXXD_den, (floatCheckFlToF64Classes _).2.2.1, floatCheckFlToF64Rat]
    have hfinfl : (Fl.roundRat ((F64.toRat (toD piX)).1 * (F64.toRat (toD x)).1)
        ((F64.toRat (toD piX)).2 * (F64.toRat (toD x)).2)
        (F64.signbit (toD piX) != F64.signbit (toD x)) : Fl double).isfinite = true := by
      rw [← (floatCheckFlToF64Classes _).1, ← f64_roundRat_eq_toF64 _ _ _ hpiXXD_den, ← hpiXXD_eq]; exact hpiXXDf
    apply fl_roundRat_ge_pow2 double (Or.inr rfl) _ _ 3 _ hpiXXD_den (by decide) _ hfinfl
    rw [Int.natAbs_mul]
    have h1 := Nat.mul_le_mul hpiXdlo hxdlo
    rw [show (2 ^ 3 : Nat) = 2 ^ 1 * 2 ^ 2 by decide]
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
  -- Step 4: piXX = ofD piXXD : FV T
  have hpiXX_mag : MagLeDyadic 7 (if T = .f32 then 125 else 1021) (mul piX x) :=
    fv_ofD_le_dyadic hT hpiXXDf hpiXXDb (by decide) (by rcases hT with rfl | rfl <;> decide)
      (by rcases hT with rfl | rfl <;> decide)
  have hpiXX_lo : (mul piX x).iszero = false ∧ (mul piX x).toRat.2 ≤ (mul piX x).toRat.1.natAbs * 2 ^ 3 := by
    dsimp only [mul]
    rcases hT with rfl | rfl
    · rw [ofD_f32_finite piXXD hpiXXDf]
      have hfinS : (Fl.roundRat (F64.toRat piXXD).1 (F64.toRat piXXD).2 (Fl.ofF64 piXXD).signbit : Fl single).isfinite = true := by
        have := hpiXX_mag.1
        dsimp only [mul] at this; rw [ofD_f32_finite piXXD hpiXXDf] at this
        exact this
      exact fl_roundRat_ge_pow2 single (Or.inl rfl) _ _ 3 _ (toRat_den_pos _ hpiXXDf) (by decide) hpiXXD_lo.2 hfinS
    · rw [fv64_ofD_iszero, fv64_ofD_toRat]; exact hpiXXD_lo
  exact ⟨hpiX, hpiXX_mag.1, hpiXX_lo.1, hpiXX_lo.2⟩

private theorem choosePoly_spec {T : FTy} (a : FV T) (pols : List (FV T × List (FV T)))
    (h : ∀ bp ∈ pols, (∀ c ∈ bp.2, MagLe 2 c) ∧ bp.2.length ≤ 6) :
    (∀ c ∈ TrigMisc.choosePoly a pols, MagLe 2 c) ∧ (TrigMisc.choosePoly a pols).length ≤ 6 := by
  rcases pols with _ | ⟨⟨b1, p0⟩, _ | ⟨⟨b2, p1⟩, _ | ⟨⟨b3, p2⟩, _ | ⟨⟨b4, p3⟩, _ | _⟩⟩⟩⟩
  · exact ⟨fun _ hc => by simp [TrigMisc.choosePoly] at hc, by simp [TrigMisc.choosePoly]⟩
  · exact ⟨fun _ hc => by simp [TrigMisc.choosePoly] at hc, by simp [TrigMisc.choosePoly]⟩
  · unfold TrigMisc.choosePoly; dsimp only
    split
    · exact h (b1, p0) (by simp)
    · exact h (b2, p1) (by simp)
  · exact ⟨fun _ hc => by simp [TrigMisc.choosePoly] at hc, by simp [TrigMisc.choosePoly]⟩
  · unfold TrigMisc.choosePoly; dsimp only
    split
    · split
      · exact h (b1, p0) (by simp)
      · exact h (b2, p1) (by simp)
    · split
      · exact h (b3, p2) (by simp)
      · exact h (b4, p3) (by simp)
  · exact ⟨fun _ hc => by simp [TrigMisc.choosePoly] at hc, by simp [TrigMisc.choosePoly]⟩

theorem coscLargeArgumentReasonable_proven : CoscLargeArgumentReasonable := by
  intro T hT x hreas hfin hnz
  change (match TrigMisc.cosc T x with | .ok y => y.isfinite | .error _ => false) = true
  have hx_mag : MagLe (if T = .f32 then 63 else 511) x := reasonable_magLe hT x hreas hfin hnz
  -- Handle both formats uniformly via helper on cosCardinalEval
  have hbranch (pols : List (FV T × List (FV T))) (bEnd : FV T) (pEnd : List (FV T))
      (hlast : pols.getLast? = some (bEnd, pEnd))
      (hbEnd_fin : bEnd.isfinite = true) (hbEnd_sgn : bEnd.signbit = false)
      (hbEnd_lo : (T.fmt.bias - 2) * 2 ^ T.fmt.sb ≤ bEnd.toBits)
      (hbEnd_hi : bEnd.toBits < T.fmt.bias * 2 ^ T.fmt.sb)
      (hchoose : ∀ a, (∀ c ∈ TrigMisc.choosePoly a pols, MagLe 2 c) ∧ (TrigMisc.choosePoly a pols).length ≤ 6) :
      (match TrigMisc.cosCardinalEval T x pols with | .ok y => y.isfinite | .error _ => false) = true := by
    unfold TrigMisc.cosCardinalEval
    rw [hlast]
    dsimp only
    have haf : (abs x).isfinite = true := (trigAbsIsFinite x).trans hfin
    have has : (abs x).signbit = false := abs_signbit_false x
    by_cases hle : le (abs x) bEnd = true
    · simp only [hle, ↓reduceIte]
      have hbits : (abs x).toBits ≤ bEnd.toBits := (fl_le_pos_iff_bits _ _ haf hbEnd_fin has hbEnd_sgn).mp hle
      have hexp : x.expField < T.fmt.bias + 0 := by
        rw [← (JuliaLean.Derived.Topic4.Group21.trigAbsFields x).1, floatCheckFlExpMagnitude,
          JuliaLean.Derived.Topic4.Group21.trigAbsMagnitude, ← JuliaLean.Derived.Topic4.Group21.trigAbsBits]
        have h1 : (abs x).toBits < T.fmt.bias * 2 ^ T.fmt.sb := Nat.lt_of_le_of_lt hbits hbEnd_hi
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr h1
      have hx0 : MagLe 0 x := magLe_of_expField_lt x hfin 0 hexp
      have hx2 : MagLe 0 (mul x x) := fv_mul_magLe hT hx0 hx0 (by rcases hT with rfl | rfl <;> decide)
      obtain ⟨hcmem, hclen⟩ := hchoose (abs x)
      have hhor := fv_horner_magLe hT 0 2 (mul x x) hx2 (TrigMisc.choosePoly (abs x) pols) hcmem
        (by rcases hT with rfl | rfl <;> simp [FTy.fmt, single, double, Fmt.bias] at hclen ⊢ <;> omega)
      exact (fv_mul_magLe hT hx0 hhor (by rcases hT with rfl | rfl <;> simp [FTy.fmt, single, double, Fmt.bias] at hclen ⊢ <;> omega)).1
    · have hnotinf : x.isinf = false := (floatCheckFlFiniteClasses T.fmt x hfin).2
      simp only [hle, hnotinf, Bool.false_eq_true, ↓reduceIte]
      have hbits_gt : bEnd.toBits < (abs x).toBits := by
        have hnot := mt (fl_le_pos_iff_bits (abs x) bEnd haf hbEnd_fin has hbEnd_sgn).mpr hle
        omega
      have hx_exp_ge : T.fmt.bias - 2 ≤ x.expField := by
        rw [← (JuliaLean.Derived.Topic4.Group21.trigAbsFields x).1, floatCheckFlExpMagnitude,
          JuliaLean.Derived.Topic4.Group21.trigAbsMagnitude, ← JuliaLean.Derived.Topic4.Group21.trigAbsBits]
        exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (Nat.le_of_lt (Nat.lt_of_le_of_lt hbEnd_lo hbits_gt))
      have hx_exp_pos : 0 < x.expField := by rcases hT with rfl | rfl <;> simp [FTy.fmt, single, double, Fmt.bias] at hx_exp_ge ⊢ <;> omega
      have hxlo : x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 2 := by
        obtain ⟨_, hrat_lo, _⟩ := floatCheckFlNormalRatBounds T.fmt x hfin hx_exp_pos 2 T.fmt.emax
          (by rcases hT with rfl | rfl <;> simp [FTy.fmt, single, double, Fmt.bias] at hx_exp_ge ⊢ <;> omega)
          (by have := floatCheckFlFiniteExponent T.fmt x hfin; rcases hT with rfl | rfl <;> simp [FTy.fmt, single, double, Fmt.bias, Fmt.emax] at this ⊢ <;> omega)
        exact hrat_lo
      obtain ⟨hpiX_dy, hpiXX_fin, hpiXX_nz, hpiXX_lo⟩ := piX_and_piXX_bounds hT x hx_mag hxlo
      -- Unfold coscGeneric and split on maxintfloat!
      unfold TrigMisc.coscGeneric
      by_cases hbig : le (Bits.maxintfloat T) (abs x) = true
      · have hcos : TrigPi.cospi T x = .ok (one T) := by
          simp only [TrigPi.cospi, haf, Bool.not_true, Bool.false_eq_true, ite_false, hbig, ite_true]
        have hsin : TrigPi.sinpi T x = .ok (copysign (zero T) x) := by
          simp only [TrigPi.sinpi, haf, Bool.not_true, Bool.false_eq_true, ite_false, hbig, ite_true]
        simp only [hcos, hsin, bind, Except.bind, pure, Except.pure]
        have hpiX : MagLe (if T = .f32 then 65 else 513) (mul (Trig.piT T) x) := by
          apply fv_magLe_of_dyadic hpiX_dy
          have h7 (p q : Nat) (hq : q = p + 3) : 7 * 2 ^ p ≤ 2 ^ q := by
            subst hq; rw [Nat.pow_add, Nat.mul_comm (2 ^ p)]
            exact Nat.mul_le_mul_right (2 ^ p) (by decide)
          rcases hT with rfl | rfl
          · exact h7 62 65 rfl
          · exact h7 510 513 rfl
        have hone : MagLe 0 (one T) := by rcases hT with rfl | rfl <;> decide
        have hzero : MagLe 0 (copysign (zero T) x) := by
          have hcz : copysign (zero T) x = zero T x.signbit := JuliaLean.Derived.Topic4.Group21.trigCopyZero T x
          rw [hcz]; exact fl_zero_magLeDyadic T.fmt (by rcases hT with rfl | rfl <;> simp [FTy.fmt]) 1 0 x.signbit
        have hmul := fv_mul_magLe hT hpiX hone (by rcases hT with rfl | rfl <;> decide)
        have hsub := fv_sub_magLe hT hmul (fv_magLe_weaken hzero (by rcases hT with rfl | rfl <;> decide))
          (by rcases hT with rfl | rfl <;> decide)
        exact fv_div_finite hT hsub hpiXX_fin hpiXX_nz hpiXX_lo (by rcases hT with rfl | rfl <;> decide)
          (by rcases hT with rfl | rfl <;> decide)
      · have hmif_fin : (Bits.maxintfloat T).isfinite = true := by rcases hT with rfl | rfl <;> decide
        have hmif_sgn : (Bits.maxintfloat T).signbit = false := by rcases hT with rfl | rfl <;> decide
        have hmif_bits : (Bits.maxintfloat T).toBits = (T.fmt.bias + (if T = .f32 then 24 else 53)) * 2 ^ T.fmt.sb := by
          rcases hT with rfl | rfl <;> decide
        have habs_lt : (abs x).toBits < (Bits.maxintfloat T).toBits := by
          have hnot := mt (fl_le_pos_iff_bits (Bits.maxintfloat T) (abs x) hmif_fin haf hmif_sgn has).mpr hbig
          omega
        have hx_exp_lt : x.expField < T.fmt.bias + (if T = .f32 then 24 else 53) := by
          rw [← (JuliaLean.Derived.Topic4.Group21.trigAbsFields x).1, floatCheckFlExpMagnitude,
            JuliaLean.Derived.Topic4.Group21.trigAbsMagnitude, ← JuliaLean.Derived.Topic4.Group21.trigAbsBits]
          rw [hmif_bits] at habs_lt
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr habs_lt
        have hx_small : MagLe (if T = .f32 then 24 else 53) x := magLe_of_expField_lt x hfin _ hx_exp_lt
        have ha_small : MagLe (if T = .f32 then 24 else 53) (abs x) := fv_abs_magLe hx_small
        have hrx : MagLe 4 (TrigPi.piReduce (abs x)).1 := piReduce_magLe4 hT (abs x) ha_small
        have hck : MagLe (if T = .f32 then 54 else 81) (TrigPi.cospiKernel T (TrigPi.piReduce (abs x)).1) := by
          rcases hT with rfl | rfl
          · exact cospiKernelSch_magLe (Or.inl rfl) C.cospiPoly32 _ hrx poly_coeffs_bound_cospi32 (by decide) (by decide)
          · exact cospiKernelSch_magLe (Or.inr rfl) C.cospiPoly64 _ hrx poly_coeffs_bound_cospi64 (by decide) (by decide)
        have hsk : MagLe (if T = .f32 then 54 else 81) (TrigPi.sinpiKernel T (TrigPi.piReduce (abs x)).1) := by
          rcases hT with rfl | rfl
          · exact sinpiKernelSch_magLe (Or.inl rfl) C.sinpiPoly32 _ hrx poly_coeffs_bound_sinpi32 (by decide) (by decide)
          · exact sinpiKernelSch_magLe (Or.inr rfl) C.sinpiPoly64 _ hrx poly_coeffs_bound_sinpi64 (by decide) (by decide)
        have hsub0 {v : FV T} (hv : MagLe (if T = .f32 then 54 else 81) v) :
            MagLe (if T = .f32 then 55 else 82) (sub (zero T) v) := by
          have hz0 : MagLe (if T = .f32 then 54 else 81) (zero T) :=
            fl_zero_magLeDyadic T.fmt (by rcases hT with rfl | rfl <;> simp [FTy.fmt]) 1 _ false
          exact fv_magLe_weaken (fv_sub_magLe hT hz0 hv (by rcases hT with rfl | rfl <;> decide))
            (by rcases hT with rfl | rfl <;> decide)
        obtain ⟨c, hcos, hc_mag⟩ : ∃ c, TrigPi.cospi T x = .ok c ∧ MagLe (if T = .f32 then 55 else 82) c := by
          refine ⟨_, by simp only [TrigPi.cospi, haf, Bool.not_true, Bool.false_eq_true, ite_false, hbig]; rfl, ?_⟩
          rcases hr : TrigPi.piReduce (abs x) with ⟨rx, n⟩
          rw [hr] at hck hsk
          dsimp only at hck hsk ⊢
          by_cases hn0 : (n == 0) = true
          · simp only [hn0, ↓reduceIte]
            exact fv_magLe_weaken hck (by rcases hT with rfl | rfl <;> decide)
          · simp only [hn0, ↓reduceIte]
            by_cases hn1 : (n == 1) = true
            · simp only [hn1, ↓reduceIte]; exact hsub0 hsk
            · simp only [hn1, ↓reduceIte]
              by_cases hn2 : (n == 2) = true
              · simp only [hn2, ↓reduceIte]; exact hsub0 hck
              · simp only [hn2, ↓reduceIte]
                exact fv_magLe_weaken hsk (by rcases hT with rfl | rfl <;> decide)
        obtain ⟨s, hsin, hs_mag⟩ : ∃ s, TrigPi.sinpi T x = .ok s ∧ MagLe (if T = .f32 then 55 else 82) s := by
          refine ⟨_, by simp only [TrigPi.sinpi, haf, Bool.not_true, Bool.false_eq_true, ite_false, hbig]; rfl, ?_⟩
          rcases hr : TrigPi.piReduce (abs x) with ⟨rx, n⟩
          rw [hr] at hck hsk
          dsimp only at hck hsk ⊢
          have hres : MagLe (if T = .f32 then 55 else 82)
              (if n == 0 then TrigPi.sinpiKernel T rx else if n == 1 then TrigPi.cospiKernel T rx
                else if n == 2 then sub (zero T) (TrigPi.sinpiKernel T rx) else sub (zero T) (TrigPi.cospiKernel T rx)) := by
            by_cases hn0 : (n == 0) = true
            · simp only [hn0, ↓reduceIte]
              exact fv_magLe_weaken hsk (by rcases hT with rfl | rfl <;> decide)
            · simp only [hn0, ↓reduceIte]
              by_cases hn1 : (n == 1) = true
              · simp only [hn1, ↓reduceIte]
                exact fv_magLe_weaken hck (by rcases hT with rfl | rfl <;> decide)
              · simp only [hn1, ↓reduceIte]
                by_cases hn2 : (n == 2) = true
                · simp only [hn2, ↓reduceIte]; exact hsub0 hsk
                · simp only [hn2, ↓reduceIte]; exact hsub0 hck
          by_cases hsgn : x.signbit = true
          · simp only [hsgn, ↓reduceIte]; exact fv_neg_magLe hres
          · simp only [hsgn, ↓reduceIte]; exact hres
        simp only [hcos, hsin, bind, Except.bind, pure, Except.pure]
        have hpi2 : MagLe 2 (Trig.piT T) := by rcases hT with rfl | rfl <;> decide
        have hpiX : MagLe (if T = .f32 then 26 else 55) (mul (Trig.piT T) x) := by
          have := fv_mul_magLe hT hpi2 hx_small (by rcases hT with rfl | rfl <;> decide)
          exact fv_magLe_weaken this (by rcases hT with rfl | rfl <;> decide)
        have hmul := fv_mul_magLe hT hpiX hc_mag (by rcases hT with rfl | rfl <;> decide)
        have hsub := fv_sub_magLe hT hmul (fv_magLe_weaken hs_mag (by rcases hT with rfl | rfl <;> decide))
          (by rcases hT with rfl | rfl <;> decide)
        exact fv_div_finite hT hsub hpiXX_fin hpiXX_nz hpiXX_lo (by rcases hT with rfl | rfl <;> decide)
          (by rcases hT with rfl | rfl <;> decide)
  rcases hT with rfl | rfl
  · let p32 : List (FV .f32 × List (FV .f32)) :=
      [(lit .f32 0x3e8a4000, [lit .f32 0xc0528d33, lit .f32 0x404fce4a, lit .f32 0xbf9278c9, lit .f32 0x3e5259b1]),
       (lit .f32 0x3ee66000, [lit .f32 0xc0528d18, lit .f32 0x404fcae1, lit .f32 0xbf922d6d, lit .f32 0x3e494658])]
    have hpairs32 : TrigMisc.pairs 4 C.cosc32 = p32 := by
      unfold C.cosc32
      rw [TrigMisc.pairs]; dsimp only [List.take, List.drop]
      rw [TrigMisc.pairs]; dsimp only [List.take, List.drop]
      rw [TrigMisc.pairs]
    have hpol32 : ∀ bp ∈ p32, (∀ c ∈ bp.2, MagLe 2 c) ∧ bp.2.length ≤ 6 := by decide
    unfold TrigMisc.cosc TrigMisc.coscF
    dsimp only
    rw [hpairs32]
    exact hbranch p32 (lit .f32 0x3ee66000)
      [lit .f32 0xc0528d18, lit .f32 0x404fcae1, lit .f32 0xbf922d6d, lit .f32 0x3e494658]
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun a => choosePoly_spec a p32 hpol32)
  · let p64 : List (FV .f64 × List (FV .f64)) :=
      [(lit .f64 0x3fc5c40000000000,
        [lit .f64 0xc00a51a6625307d3, lit .f64 0x4009f9cb402bc398, lit .f64 0xbff24feab5565c48,
         lit .f64 0x3fcac6805326b732, lit .f64 0xbf980608d10e2748, lit .f64 0x3f5d0a576dcb5d72]),
       (lit .f64 0x3fd1480000000000,
        [lit .f64 0xc00a51a66252fcd9, lit .f64 0x4009f9cb40262ab7, lit .f64 0xbff24feab304480f,
         lit .f64 0x3fcac67e56f1391d, lit .f64 0xbf980524577ed4dc, lit .f64 0x3f5cb25eef2af5da]),
       (lit .f64 0x3fd5c40000000000,
        [lit .f64 0xc00a51a66250e59b, lit .f64 0x4009f9cb3fa0530f, lit .f64 0xbff24fea97d508bc,
         lit .f64 0x3fcac67319ed0cf2, lit .f64 0xbf9802c5f947cb3c, lit .f64 0x3f5c4a01290c1fd2]),
       (lit .f64 0x3fd9980000000000,
        [lit .f64 0xc00a51a6623da6e8, lit .f64 0x4009f9cb3c7bfdea, lit .f64 0xbff24fea2e06e2f3,
         lit .f64 0x3fcac6570d757151, lit .f64 0xbf97ff069b7db52e, lit .f64 0x3f5be29eb442a28e])]
    have hpairs64 : TrigMisc.pairs 6 C.cosc64 = p64 := by
      unfold C.cosc64
      rw [TrigMisc.pairs]; dsimp only [List.take, List.drop]
      rw [TrigMisc.pairs]; dsimp only [List.take, List.drop]
      rw [TrigMisc.pairs]; dsimp only [List.take, List.drop]
      rw [TrigMisc.pairs]; dsimp only [List.take, List.drop]
      rw [TrigMisc.pairs]
    have hpol64 : ∀ bp ∈ p64, (∀ c ∈ bp.2, MagLe 2 c) ∧ bp.2.length ≤ 6 := by decide
    unfold TrigMisc.cosc TrigMisc.coscF
    dsimp only
    rw [hpairs64]
    exact hbranch p64 (lit .f64 0x3fd9980000000000)
      [lit .f64 0xc00a51a6623da6e8, lit .f64 0x4009f9cb3c7bfdea, lit .f64 0xbff24fea2e06e2f3,
       lit .f64 0x3fcac6570d757151, lit .f64 0xbf97ff069b7db52e, lit .f64 0x3f5be29eb442a28e]
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun a => choosePoly_spec a p64 hpol64)

end CoscReasonableProof

/-- Registry entries of this area. -/
def entries : List Entry := Methods.entries ++ [
  { id := "mathcov-cosc-large-argument", juliaFile := "base/special/trig.jl"
    juliaFns := ["_cosc(x::Union{Float32, Float64})"]
    statement := "For every finite nonzero Float32 or Float64 input, cosc returns a finite result."
    source := "base/special/trig.jl:1244-1250 (cosc docstring)"
    status := .refuted, prop := ``CoscLargeArgument, thm := some ``coscLargeArgument_refuted
    rprop := some ``CoscLargeArgumentReasonable, rweaken := some ``CoscLargeArgumentReasonable_weaken
    rstatus := .proven, rthm := some ``coscLargeArgumentReasonable_proven
    issue := "none found (queries: cosc; cosc NaN; cosc overflow large; cosc floatmax; related issues #59064 and #59065)"
    notes := "floatmax(Float64) is finite, but cosc returns NaN instead of inv(floatmax(Float64)); release 1.13.2 and nightly reproduce." }
]

end JuliaLean.MathCov
