import JuliaLean.Proofs.base.special.hyperbolic.Forward

/-!
# Reciprocal hyperbolic class, sign, range, and symmetry proofs

Proves the range `[0, 1]`, sign preservation, non-NaN class, and even/odd
symmetries for `sech`, `csch`, `sech16`, and `csch16`, reusing `ExpBounds` and
`Forward`.
-/

namespace JuliaLean.Proofs.base.special.hyperbolic.Reciprocal

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.base.special.hyperbolic
open JuliaLean.Proofs.RemainingGaps
open JuliaLean.Proofs.base.special.exp
open JuliaLean.Proofs.base.special.exp.RoundBound
open ExpBounds Forward

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

local macro "hyperConst " body:ident : term => do
  let ns := Lean.Name.num `_private.JuliaLean.base.special.hyperbolic 0
  pure (Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.special.hyperbolic body.getId)))

local macro "unfoldHyper " body:ident : tactic => do
  let ns := Lean.Name.num `_private.JuliaLean.base.special.hyperbolic 0
  let name := Lean.mkIdent (ns.append (Lean.Name.append `JuliaLean.base.special.hyperbolic body.getId))
  `(tactic| unfold $name:ident)

private theorem fl_ext {f : Fmt} {x y : Fl f} (h : x.toBits = y.toBits) : x = y := by
  obtain ⟨⟨a, _⟩⟩ := x; obtain ⟨⟨b, _⟩⟩ := y; cases h; rfl

private theorem neg_signbit {f : Fmt} (x : Fl f)
    (hw : 2 ^ f.width = 2 * 2 ^ (f.eb + f.sb)) :
    x.neg.signbit = !x.signbit := by
  have hlt : x.toBits < 2 * 2 ^ (f.eb + f.sb) := by
    have := x.bits.isLt; change x.toBits < 2 ^ f.width at this; omega
  unfold Fl.neg Fl.signbit
  cases hs : decide (x.toBits ≥ 2 ^ (f.eb + f.sb))
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false]
    have h1 : x.toBits < 2 ^ (f.eb + f.sb) := by simpa [decide_eq_false_iff_not] using hs
    change decide ((x.toBits + 2 ^ (f.eb + f.sb)) % 2 ^ f.width ≥ 2 ^ (f.eb + f.sb)) = true
    rw [hw, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  · simp only [ite_true, Bool.not_true]
    have h1 : 2 ^ (f.eb + f.sb) ≤ x.toBits := of_decide_eq_true hs
    change decide ((x.toBits - 2 ^ (f.eb + f.sb)) % 2 ^ f.width ≥ 2 ^ (f.eb + f.sb)) = false
    rw [hw, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)

private theorem neg_magnitude {f : Fmt} (x : Fl f)
    (hw : 2 ^ f.width = 2 * 2 ^ (f.eb + f.sb)) :
    x.neg.magnitude = x.magnitude := by
  have hlt : x.toBits < 2 * 2 ^ (f.eb + f.sb) := by
    have := x.bits.isLt; change x.toBits < 2 ^ f.width at this; omega
  unfold Fl.neg Fl.magnitude
  cases hs : x.signbit
  · simp only [Bool.false_eq_true, ite_false]
    have h1 : x.toBits < 2 ^ (f.eb + f.sb) := FloatOrdering.nonnegative_bits x hs
    change ((x.toBits + 2 ^ (f.eb + f.sb)) % 2 ^ f.width) % 2 ^ (f.eb + f.sb) = x.toBits % 2 ^ (f.eb + f.sb)
    rw [hw, Nat.mod_eq_of_lt (a := x.toBits + 2 ^ (f.eb + f.sb)) (by omega), Nat.add_mod_right]
  · simp only [ite_true]
    have h1 : 2 ^ (f.eb + f.sb) ≤ x.toBits := of_decide_eq_true hs
    change ((x.toBits - 2 ^ (f.eb + f.sb)) % 2 ^ f.width) % 2 ^ (f.eb + f.sb) = x.toBits % 2 ^ (f.eb + f.sb)
    rw [hw, Nat.mod_eq_of_lt (a := x.toBits - 2 ^ (f.eb + f.sb)) (by omega), (Nat.mod_eq_sub_mod h1).symm]

private theorem abs_neg_eq (T : FTy) (x : FV T) : FP.abs x.neg = FP.abs x := by
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  apply fl_ext
  unfold FP.abs
  change x.neg.magnitude % 2 ^ T.fmt.width = x.magnitude % 2 ^ T.fmt.width
  rw [neg_magnitude x hw]

private theorem copysign_neg_eq (T : FTy) (a b : FV T) :
    FP.copysign a b.neg = (FP.copysign a b).neg := by
  have hW := Nat.two_pow_pos (T.fmt.eb + T.fmt.sb)
  have hlt : a.magnitude < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.mod_lt a.toBits hW
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  have hns := neg_signbit b hw
  have hcs_bits : ∀ s : Bool, (Fl.ofBits (a.magnitude + if s then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) : FV T).toBits =
      a.magnitude + if s then 2 ^ (T.fmt.eb + T.fmt.sb) else 0 := fun s => by
    change (a.magnitude + if s then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) % 2 ^ T.fmt.width = _
    cases s <;> exact Nat.mod_eq_of_lt (by simp; omega)
  apply fl_ext
  unfold FP.copysign
  rw [hns]
  unfold Fl.neg
  have hcs_sign : (Fl.ofBits (a.magnitude + if b.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) : FV T).signbit = b.signbit := by
    change decide ((Fl.ofBits (a.magnitude + if b.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) : FV T).toBits ≥ 2 ^ (T.fmt.eb + T.fmt.sb)) = b.signbit
    rw [hcs_bits b.signbit]
    cases b.signbit <;> simp [show ¬ a.magnitude ≥ 2 ^ (T.fmt.eb + T.fmt.sb) by omega]
  rw [hcs_sign, hcs_bits (!b.signbit), hcs_bits b.signbit]
  cases b.signbit
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
    change a.magnitude + 2 ^ (T.fmt.eb + T.fmt.sb) = (a.magnitude + 2 ^ (T.fmt.eb + T.fmt.sb)) % 2 ^ T.fmt.width
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, Nat.add_sub_cancel]
    change a.magnitude = a.magnitude % 2 ^ T.fmt.width
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem neg_class (T : FTy) (x : FV T) :
    x.neg.isnan = x.isnan ∧ x.neg.isinf = x.isinf ∧ x.neg.isfinite = x.isfinite ∧
    x.neg.iszero = x.iszero := by
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  have hm := neg_magnitude x hw
  have hpow : 2 ^ (T.fmt.eb + T.fmt.sb) = 2 ^ T.fmt.eb * 2 ^ T.fmt.sb := Nat.pow_add 2 _ _
  have hdiv : ∀ z : FV T, z.expField = z.magnitude / 2 ^ T.fmt.sb ∧
      z.frac = z.magnitude % 2 ^ T.fmt.sb := fun z => by
    unfold Fl.expField Fl.frac Fl.magnitude
    rw [hpow, show z.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb =
      z.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) / 2 ^ T.fmt.sb by
        rw [Nat.mul_comm, Nat.mod_mul_right_div_self],
      show z.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) % 2 ^ T.fmt.sb = z.toBits % 2 ^ T.fmt.sb from
        Nat.mod_mul_left_mod _ _ _]
    exact ⟨rfl, rfl⟩
  have hexp : x.neg.expField = x.expField := by rw [(hdiv _).1, hm, ← (hdiv _).1]
  have hfr : x.neg.frac = x.frac := by rw [(hdiv _).2, hm, ← (hdiv _).2]
  exact ⟨by unfold Fl.isnan; rw [hexp, hfr], by unfold Fl.isinf; rw [hexp, hfr],
    by unfold Fl.isfinite; rw [hexp], by unfold Fl.iszero; rw [hm]⟩

private theorem neg_toRat (T : FTy) (x : FV T) :
    x.neg.toRat.1 = -x.toRat.1 ∧ x.neg.toRat.2 = x.toRat.2 := by
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  have hnc := neg_class T x
  have hns := neg_signbit x hw
  have hm := neg_magnitude x hw
  have hpow : 2 ^ (T.fmt.eb + T.fmt.sb) = 2 ^ T.fmt.eb * 2 ^ T.fmt.sb := Nat.pow_add 2 _ _
  have hdiv : ∀ z : FV T, z.expField = z.magnitude / 2 ^ T.fmt.sb ∧
      z.frac = z.magnitude % 2 ^ T.fmt.sb := fun z => by
    unfold Fl.expField Fl.frac Fl.magnitude
    rw [hpow, show z.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb =
      z.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) / 2 ^ T.fmt.sb by
        rw [Nat.mul_comm, Nat.mod_mul_right_div_self],
      show z.toBits % (2 ^ T.fmt.eb * 2 ^ T.fmt.sb) % 2 ^ T.fmt.sb = z.toBits % 2 ^ T.fmt.sb from
        Nat.mod_mul_left_mod _ _ _]
    exact ⟨rfl, rfl⟩
  have hexp : x.neg.expField = x.expField := by rw [(hdiv _).1, hm, ← (hdiv _).1]
  have hfr : x.neg.frac = x.frac := by rw [(hdiv _).2, hm, ← (hdiv _).2]
  unfold Fl.toRat
  rw [hnc.2.2.1, hexp, hfr, hns]
  cases x.isfinite
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases hp : (if x.expField == 0 then 1 - (T.fmt.bias : Int) - T.fmt.sb
        else (x.expField : Int) - T.fmt.bias - T.fmt.sb) ≥ 0
    · simp only [hp, ite_true]
      cases x.signbit <;> simp [Int.neg_mul]
    · simp only [hp, ite_false]
      cases x.signbit <;> simp

private theorem roundRat_neg (T : FTy) (n : Int) (d : Nat) (s : Bool) (hd : 0 < d) :
    (Fl.roundRat (-n) d (!s) : FV T) = (Fl.roundRat n d s : FV T).neg := by
  have hd0 : d ≠ 0 := by omega
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  by_cases hn0 : n = 0
  · subst n; simp only [Int.neg_zero, Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true]
    cases s <;> cases T <;> decide
  · have hnn0 : -n ≠ 0 := by omega
    have hna : (-n).natAbs = n.natAbs := Int.natAbs_neg n
    have hds : decide (-n < 0) = !decide (n < 0) := by
      by_cases h : n < 0
      · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
    unfold Fl.roundRat
    simp only [beq_iff_eq, hd0, hn0, hnn0, hna, hds, ite_false]
    split
    · cases decide (n < 0) <;> cases T <;> decide
    · split
      · cases decide (n < 0) <;> cases T <;> decide
      · generalize hq : Fl.roundQuotient _ _ = q
        generalize hk : (max (Fl.floorLog2Rat n.natAbs d - (T.fmt.sb : Int)) (1 - (T.fmt.bias : Int) - T.fmt.sb) : Int) = k
        have hq_le : q ≤ 2 ^ (T.fmt.sb + 1) := by
          rw [← hq]
          exact RationalScale.scaled_roundQuotient_bound n.natAbs d T.fmt.sb
            (max (Fl.floorLog2Rat n.natAbs d - T.fmt.sb) (1 - (T.fmt.bias : Int) - T.fmt.sb)) hd
            (by have := Int.le_max_left (Fl.floorLog2Rat n.natAbs d - T.fmt.sb) (1 - (T.fmt.bias : Int) - T.fmt.sb); omega)
        unfold Fl.packRounded
        by_cases hq0 : q = 0
        · simp only [beq_iff_eq, hq0, ite_true]
          cases decide (n < 0) <;> cases T <;> decide
        · simp only [beq_iff_eq, hq0, ite_false]
          generalize hm0 : (if q ≥ 2 ^ (T.fmt.sb + 1) then q / 2 else q) = m0
          generalize hp : (if q ≥ 2 ^ (T.fmt.sb + 1) then k + 1 else k) = p
          by_cases hov : p + (T.fmt.bias : Int) + T.fmt.sb ≥ T.fmt.emax
          · simp only [hov, ite_true]
            cases decide (n < 0) <;> cases T <;> decide
          · simp only [hov, ite_false]
            let m : Nat := if m0 < 2 ^ T.fmt.sb then m0 else (p + (T.fmt.bias : Int) + T.fmt.sb).toNat * 2 ^ T.fmt.sb + (m0 - 2 ^ T.fmt.sb)
            have hm_lt : m < 2 ^ (T.fmt.eb + T.fmt.sb) := by
              dsimp only [m]
              have hpow_eb : 2 ^ (T.fmt.eb + T.fmt.sb) = 2 ^ T.fmt.eb * 2 ^ T.fmt.sb := Nat.pow_add 2 _ _
              have hemax_lt : T.fmt.emax < 2 ^ T.fmt.eb := by cases T <;> decide
              split
              · have : 2 ^ T.fmt.sb ≤ 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              · have h_sub : m0 - 2 ^ T.fmt.sb < 2 ^ T.fmt.sb := by
                  rw [← hm0]
                  have h2 : 2 ^ (T.fmt.sb + 1) = 2 ^ T.fmt.sb + 2 ^ T.fmt.sb := by rw [Nat.pow_succ]; omega
                  split
                  · have hqeq : q = 2 ^ (T.fmt.sb + 1) := by omega
                    rw [hqeq, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]; have := Nat.two_pow_pos T.fmt.sb; omega
                  · omega
                have hexp_lt : (p + (T.fmt.bias : Int) + T.fmt.sb).toNat < T.fmt.emax := by omega
                have h1 := Nat.mul_le_mul_right (2 ^ T.fmt.sb)
                  (show (p + (T.fmt.bias : Int) + T.fmt.sb).toNat + 1 ≤ T.fmt.emax by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1
                have h2 := Nat.mul_le_mul_right (2 ^ T.fmt.sb) (Nat.le_of_lt hemax_lt)
                omega
            change Fl.ofBits ((if !decide (n < 0) then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + m) =
              (Fl.ofBits ((if decide (n < 0) then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + m) : FV T).neg
            apply fl_ext
            have hm_bits : (Fl.ofBits m : FV T).toBits = m := Nat.mod_eq_of_lt (by omega)
            have hm_hi : (Fl.ofBits (2 ^ (T.fmt.eb + T.fmt.sb) + m) : FV T).toBits = 2 ^ (T.fmt.eb + T.fmt.sb) + m :=
              Nat.mod_eq_of_lt (by omega)
            cases decide (n < 0)
            · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Nat.zero_add]
              unfold Fl.neg Fl.signbit
              rw [hm_bits, decide_eq_false (by omega : ¬ m ≥ 2 ^ (T.fmt.eb + T.fmt.sb))]
              simp only [Bool.false_eq_true, ite_false]
              rw [hm_hi]
              change 2 ^ (T.fmt.eb + T.fmt.sb) + m = (m + 2 ^ (T.fmt.eb + T.fmt.sb)) % 2 ^ T.fmt.width
              rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
            · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
              unfold Fl.neg Fl.signbit
              rw [hm_hi, decide_eq_true (by omega : 2 ^ (T.fmt.eb + T.fmt.sb) + m ≥ 2 ^ (T.fmt.eb + T.fmt.sb))]
              simp only [ite_true]
              rw [hm_bits]
              change m = (2 ^ (T.fmt.eb + T.fmt.sb) + m - 2 ^ (T.fmt.eb + T.fmt.sb)) % 2 ^ T.fmt.width
              rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)]

private theorem finite_of_not_nan_not_inf {T : FTy} (x : FV T)
    (hn : x.isnan = false) (hi : x.isinf = false) : x.isfinite = true := by
  unfold Fl.isfinite; unfold Fl.isnan at hn; unfold Fl.isinf at hi
  cases h : (x.expField == T.fmt.emax)
  · exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp h)
  · rw [h] at hn hi
    simp only [Bool.true_and, bne_eq_false_iff_eq] at hn
    simp only [Bool.true_and] at hi
    rw [hn] at hi
    exact absurd hi (by decide)

private theorem conv_neg (S T : FTy) (x : FV S) (hn : x.isnan = false) :
    (FP.conv x.neg : FV T) = (FP.conv x : FV T).neg := by
  have hnc := neg_class S x
  have hnr := neg_toRat S x
  have hwS : 2 ^ S.fmt.width = 2 * 2 ^ (S.fmt.eb + S.fmt.sb) := by cases S <;> decide
  have hns := neg_signbit x hwS
  by_cases heq : T = S
  · subst T
    simp only [FP.conv, Fl.convert, BEq.rfl, ite_true, NaNEncoding.ofBits_toBits]
  · have hfmt : T.fmt ≠ S.fmt := by cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
    simp only [FP.conv, Fl.convert, beq_iff_eq, hfmt, ite_false, hnc.1, hn, Bool.false_eq_true,
      hnc.2.1, hns]
    cases hi : x.isinf
    · simp only [Bool.false_eq_true, ite_false, hnr.1, hnr.2]
      have hf : x.isfinite = true := finite_of_not_nan_not_inf x hn hi
      exact roundRat_neg T x.toRat.1 x.toRat.2 x.signbit (finite_denominator_positive x hf)
    · simp only [ite_true]; cases x.signbit <;> cases T <;> decide

private theorem raw64_toF64_bits (n : Nat) :
    Fl.toF64 (Fl.ofBits n : FV .f64) = Float.F64.ofBits n := by
  apply BitVec.eq_of_toNat_eq
  change n % 2 ^ 64 % 2 ^ 64 = n % 2 ^ 64
  exact Nat.mod_mod _ _

private theorem raw64_toF64_neg (x : F64) :
    Fl.toF64 x.neg = Float.F64.neg (Fl.toF64 x) := by
  have bits : Float.F64.toBits (Fl.toF64 x) = x.toBits := Nat.mod_eq_of_lt x.bits.isLt
  have sign : Float.F64.signbit (Fl.toF64 x) = x.signbit :=
    congrArg (fun b : Nat => decide (b ≥ 2 ^ 63)) bits
  have left : Fl.toF64 x.neg =
      if x.signbit then Float.F64.ofBits (x.toBits - 2 ^ 63)
      else Float.F64.ofBits (x.toBits + 2 ^ 63) := by
    unfold Fl.neg
    split <;> exact raw64_toF64_bits _
  have right : Float.F64.neg (Fl.toF64 x) =
      if x.signbit then Float.F64.ofBits (x.toBits - 2 ^ 63)
      else Float.F64.ofBits (x.toBits + 2 ^ 63) := by
    unfold Float.F64.neg
    rw [sign, bits]
  exact left.trans right.symm

private theorem raw64_ofF64_neg (z : Float.F64) :
    Fl.ofF64 (Float.F64.neg z) = (Fl.ofF64 z).neg := by
  have h1 := congrArg Fl.ofF64 (raw64_toF64_neg (Fl.ofF64 z))
  rw [Binary64Rounding.ofF64_toF64, toF64_ofF64] at h1
  exact h1.symm

private theorem toD_neg (T : FTy) (x : FV T) (hn : x.isnan = false) :
    FP.toD x.neg = Float.F64.neg (FP.toD x) := by
  unfold FP.toD
  change Fl.toF64 (FP.conv x.neg : F64) = _
  rw [conv_neg T .f64 x hn, raw64_toF64_neg]
  rfl

private theorem ofD_neg (T : FTy) (z : Float.F64) (hn : Float.F64.isnan z = false) :
    (FP.ofD (Float.F64.neg z) : FV T) = (FP.ofD z : FV T).neg := by
  unfold FP.ofD
  rw [raw64_ofF64_neg]
  exact conv_neg .f64 T (Fl.ofF64 z) ((Binary64Rounding.ofF64_isnan z).trans hn)

private theorem raw64_roundRat_neg (n : Int) (d : Nat) (s : Bool) (hd : 0 < d) :
    Float.F64.roundRat (-n) d (!s) = Float.F64.neg (Float.F64.roundRat n d s) := by
  have h := congrArg Fl.toF64 (roundRat_neg .f64 n d s hd)
  by_cases hn0 : n = 0
  · subst n; have hd0 : d ≠ 0 := by omega
    simp only [Int.neg_zero, Float.F64.roundRat, beq_iff_eq, hd0, ite_false, ite_true]
    cases s <;> decide
  · have hnn0 : -n ≠ 0 := by omega
    have hna : (-n).natAbs = n.natAbs := Int.natAbs_neg n
    by_cases hu : Float.F64.floorLog2Rat n.natAbs d < -1075
    · have hd0 : d ≠ 0 := by omega
      have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
      have hds : decide (-n < 0) = !decide (n < 0) := by
        by_cases h : n < 0
        · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
      simp only [Float.F64.roundRat, beq_iff_eq, hd0, hn0, hnn0, hna, hds, hover, hu, ite_false, ite_true]
      cases decide (n < 0) <;> decide
    · have h1 := FloatOperations.ofF64_roundRat_above_underflow (-n) d (!s) hd hnn0 (by rw [hna]; omega)
      have h2 := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn0 (by omega)
      have h3 : Fl.ofF64 (Float.F64.roundRat (-n) d (!s)) = Fl.ofF64 (Float.F64.neg (Float.F64.roundRat n d s)) := by
        rw [h1, raw64_ofF64_neg, h2]; exact roundRat_neg .f64 n d s hd
      have h4 := congrArg Fl.toF64 h3
      simpa only [toF64_ofF64] using h4

private theorem raw64_mul_neg_right (a b : Float.F64)
    (haf : Float.F64.isfinite a = true) (hbf : Float.F64.isfinite b = true) :
    Float.F64.mul a (Float.F64.neg b) = Float.F64.neg (Float.F64.mul a b) := by
  have hnb := raw64_neg_props_any b
  simp only [Float.F64.mul, Binary64Zeros.finite_not_nan a haf, Binary64Zeros.finite_not_inf a haf,
    Binary64Zeros.finite_not_nan b hbf, Binary64Zeros.finite_not_inf b hbf,
    hnb.1, hnb.2.1, hnb.2.2.2.2.1, Bool.false_and, Bool.and_false, Bool.false_or,
    Bool.false_eq_true, ite_false]
  rw [hnb.2.2.2.2.2.1, hnb.2.2.2.2.2.2, Int.mul_neg]
  have hsign : (a.signbit != !b.signbit) = !(a.signbit != b.signbit) := by
    cases a.signbit <;> cases b.signbit <;> rfl
  rw [hsign]
  exact raw64_roundRat_neg _ _ _ (Nat.mul_pos (Binary64Zeros.finite_denominator a haf)
    (Binary64Zeros.finite_denominator b hbf))

private theorem raw64_mul_neg_left (a b : Float.F64)
    (haf : Float.F64.isfinite a = true) (hbf : Float.F64.isfinite b = true) :
    Float.F64.mul (Float.F64.neg a) b = Float.F64.neg (Float.F64.mul a b) := by
  have hna := raw64_neg_props_any a
  simp only [Float.F64.mul, Binary64Zeros.finite_not_nan a haf, Binary64Zeros.finite_not_inf a haf,
    Binary64Zeros.finite_not_nan b hbf, Binary64Zeros.finite_not_inf b hbf,
    hna.1, hna.2.1, hna.2.2.2.2.1, Bool.false_and, Bool.and_false, Bool.false_or,
    Bool.false_eq_true, ite_false]
  rw [hna.2.2.2.2.2.1, hna.2.2.2.2.2.2, Int.neg_mul]
  have hsign : ((!a.signbit) != b.signbit) = !(a.signbit != b.signbit) := by
    cases a.signbit <;> cases b.signbit <;> rfl
  rw [hsign]
  exact raw64_roundRat_neg _ _ _ (Nat.mul_pos (Binary64Zeros.finite_denominator a haf)
    (Binary64Zeros.finite_denominator b hbf))

private theorem raw64_fma_neg_neg (a b c : Float.F64)
    (haf : Float.F64.isfinite a = true) (hbf : Float.F64.isfinite b = true)
    (hcf : Float.F64.isfinite c = true) :
    Float.F64.fma (Float.F64.neg a) (Float.F64.neg b) c = Float.F64.fma a b c := by
  have hna := raw64_neg_props_any a
  have hnb := raw64_neg_props_any b
  simp only [Float.F64.fma, Binary64Zeros.finite_not_nan a haf, Binary64Zeros.finite_not_inf a haf,
    Binary64Zeros.finite_not_nan b hbf, Binary64Zeros.finite_not_inf b hbf,
    Binary64Zeros.finite_not_nan c hcf, Binary64Zeros.finite_not_inf c hcf,
    hna.1, hna.2.1, hna.2.2.2.2.1, hnb.1, hnb.2.1, hnb.2.2.2.2.1,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [hna.2.2.2.2.2.1, hna.2.2.2.2.2.2, hnb.2.2.2.2.2.1, hnb.2.2.2.2.2.2,
    Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hsign : ((!a.signbit) != (!b.signbit)) = (a.signbit != b.signbit) := by
    cases a.signbit <;> cases b.signbit <;> rfl
  rw [hsign]

private theorem raw64_fma_neg_left_toRat (a b c1 c2 : Float.F64)
    (haf : Float.F64.isfinite a = true) (hbf : Float.F64.isfinite b = true)
    (hc1f : Float.F64.isfinite c1 = true) (hc2f : Float.F64.isfinite c2 = true)
    (hc_rat : (Float.F64.toRat c2).1 = -(Float.F64.toRat c1).1 ∧ (Float.F64.toRat c2).2 = (Float.F64.toRat c1).2) :
    (Float.F64.toRat (Float.F64.fma (Float.F64.neg a) b c2)).1 = -(Float.F64.toRat (Float.F64.fma a b c1)).1 ∧
    (Float.F64.toRat (Float.F64.fma (Float.F64.neg a) b c2)).2 = (Float.F64.toRat (Float.F64.fma a b c1)).2 ∧
    Float.F64.isfinite (Float.F64.fma (Float.F64.neg a) b c2) = Float.F64.isfinite (Float.F64.fma a b c1) ∧
    (a.toRat.1 * b.toRat.1 * (c1.toRat.2 : Int) + c1.toRat.1 * ((a.toRat.2 * b.toRat.2 : Nat) : Int) ≠ 0 →
      Float.F64.fma (Float.F64.neg a) b c2 = Float.F64.neg (Float.F64.fma a b c1)) := by
  have hna := raw64_neg_props_any a
  simp only [Float.F64.fma, Binary64Zeros.finite_not_nan a haf, Binary64Zeros.finite_not_inf a haf,
    Binary64Zeros.finite_not_nan b hbf, Binary64Zeros.finite_not_inf b hbf,
    Binary64Zeros.finite_not_nan c1 hc1f, Binary64Zeros.finite_not_inf c1 hc1f,
    Binary64Zeros.finite_not_nan c2 hc2f, Binary64Zeros.finite_not_inf c2 hc2f,
    hna.1, hna.2.1, Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
  rw [hna.2.2.2.2.2.1, hna.2.2.2.2.2.2, hc_rat.1, hc_rat.2]
  let n := a.toRat.1 * b.toRat.1 * (c1.toRat.2 : Int) + c1.toRat.1 * ((a.toRat.2 * b.toRat.2 : Nat) : Int)
  let d := a.toRat.2 * b.toRat.2 * c1.toRat.2
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (Binary64Zeros.finite_denominator a haf)
    (Binary64Zeros.finite_denominator b hbf)) (Binary64Zeros.finite_denominator c1 hc1f)
  have hneq : (-a.toRat.1) * b.toRat.1 * (c1.toRat.2 : Int) + (-c1.toRat.1) * ((a.toRat.2 * b.toRat.2 : Nat) : Int) = -n := by
    dsimp only [n]; simp only [Int.neg_mul]; omega
  rw [hneq]
  change (Float.F64.toRat (Float.F64.roundRat (-n) d (a.neg.signbit != b.signbit && c2.signbit))).1 =
      -(Float.F64.toRat (Float.F64.roundRat n d (a.signbit != b.signbit && c1.signbit))).1 ∧
    (Float.F64.toRat (Float.F64.roundRat (-n) d (a.neg.signbit != b.signbit && c2.signbit))).2 =
      (Float.F64.toRat (Float.F64.roundRat n d (a.signbit != b.signbit && c1.signbit))).2 ∧
    Float.F64.isfinite (Float.F64.roundRat (-n) d (a.neg.signbit != b.signbit && c2.signbit)) =
      Float.F64.isfinite (Float.F64.roundRat n d (a.signbit != b.signbit && c1.signbit)) ∧
    (n ≠ 0 → Float.F64.roundRat (-n) d (a.neg.signbit != b.signbit && c2.signbit) =
      Float.F64.neg (Float.F64.roundRat n d (a.signbit != b.signbit && c1.signbit)))
  by_cases hn0 : n = 0
  · have hd0 : d ≠ 0 := by omega
    rw [hn0, Int.neg_zero]
    simp only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false, ite_true]
    refine ⟨?_, ?_, ?_, fun h => absurd rfl h⟩
    · cases ((a.neg.signbit != b.signbit && c2.signbit)) <;>
        cases ((a.signbit != b.signbit && c1.signbit)) <;> decide
    · cases ((a.neg.signbit != b.signbit && c2.signbit)) <;>
        cases ((a.signbit != b.signbit && c1.signbit)) <;> decide
    · cases ((a.neg.signbit != b.signbit && c2.signbit)) <;>
        cases ((a.signbit != b.signbit && c1.signbit)) <;> decide
  · have hign : ∀ s1 s2 : Bool, Float.F64.roundRat (-n) d s1 = Float.F64.roundRat (-n) d s2 := fun s1 s2 => by
      have hd0 : d ≠ 0 := by omega
      have hnn0 : -n ≠ 0 := by omega
      simp only [Float.F64.roundRat, beq_iff_eq, hd0, hnn0, ite_false]
    have heq : Float.F64.roundRat (-n) d (a.neg.signbit != b.signbit && c2.signbit) =
        Float.F64.neg (Float.F64.roundRat n d (a.signbit != b.signbit && c1.signbit)) := by
      rw [hign _ (!(a.signbit != b.signbit && c1.signbit))]
      exact raw64_roundRat_neg n d _ hd
    rw [heq]
    have hnp := raw64_neg_props_any (Float.F64.roundRat n d (a.signbit != b.signbit && c1.signbit))
    exact ⟨hnp.2.2.2.2.2.1, hnp.2.2.2.2.2.2, hnp.2.2.1, fun _ => rfl⟩

/-! ## Reciprocal division class, negation, and half-scaling helpers -/

theorem recip_class (T : FTy) (y : FV T) (hn : y.isnan = false) :
    (FP.div (FP.ofInt T 1) y).isnan = false ∧ (FP.div (FP.ofInt T 1) y).signbit = y.signbit := by
  have hyD := RationalRounding.convert_class T .f64 y hn
  have hy_nan : Float.F64.isnan (FP.toD y) = false := by
    have h1 := Binary64Rounding.ofF64_isnan (FP.toD y)
    rw [show Fl.ofF64 (FP.toD y) = (FP.conv y : F64) from Binary64Rounding.ofF64_toF64 _] at h1
    exact h1.symm.trans hyD.1
  have hy_sign : Float.F64.signbit (FP.toD y) = y.signbit := by
    have h1 := Binary64Rounding.ofF64_signbit (FP.toD y)
    rw [show Fl.ofF64 (FP.toD y) = (FP.conv y : F64) from Binary64Rounding.ofF64_toF64 _] at h1
    exact h1.symm.trans hyD.2
  have h1_toD : FP.toD (FP.ofInt T 1) = Float.F64.ofBits 0x3ff0000000000000 := by cases T <;> decide
  have hraw : Float.F64.isnan (Float.F64.div (FP.toD (FP.ofInt T 1)) (FP.toD y)) = false ∧
      Float.F64.signbit (Float.F64.div (FP.toD (FP.ofInt T 1)) (FP.toD y)) = y.signbit := by
    rw [h1_toD]
    simp only [Float.F64.div,
      show (Float.F64.ofBits 0x3ff0000000000000).isnan = false by decide,
      show (Float.F64.ofBits 0x3ff0000000000000).isinf = false by decide,
      show (Float.F64.ofBits 0x3ff0000000000000).iszero = false by decide,
      show (Float.F64.ofBits 0x3ff0000000000000).signbit = false by decide,
      hy_nan, hy_sign, Bool.false_bne, Bool.false_and, Bool.and_false, Bool.false_or,
      Bool.false_eq_true, ite_false]
    cases hi : Float.F64.isinf (FP.toD y)
    · simp only [Bool.false_eq_true, ite_false]
      cases hz : Float.F64.iszero (FP.toD y)
      · simp only [Bool.false_eq_true, ite_false,
          show (Float.F64.ofBits 0x3ff0000000000000).toRat = (4503599627370496, 4503599627370496) by decide]
        have hyf := FloatOperations.raw_finite_of_not_nan_not_inf (FP.toD y) hy_nan hi
        have hyd := Binary64Zeros.finite_denominator _ hyf
        have hynz : (Float.F64.toRat (FP.toD y)).1 ≠ 0 := by
          have h1 := UnitValue.ofF64_iszero (FP.toD y)
          rw [hz] at h1
          have h2 := finite_nonzero_numerator (Fl.ofF64 (FP.toD y))
            ((Binary64Rounding.ofF64_isfinite _).trans hyf) h1
          rwa [UnitValue.ofF64_toRat] at h2
        have hd : 0 < 4503599627370496 * (Float.F64.toRat (FP.toD y)).1.natAbs :=
          Nat.mul_pos (by decide) (by omega)
        have hc := Binary64Rounding.roundRat_class
          (if (Float.F64.toRat (FP.toD y)).1 < 0 then
            -(4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int))
            else 4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int))
          (4503599627370496 * (Float.F64.toRat (FP.toD y)).1.natAbs) y.signbit hd
        refine ⟨hc.1, hc.2.trans ?_⟩
        have hpos : 0 < 4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int) := by omega
        have hsign_eq : (if (Float.F64.toRat (FP.toD y)).1 < 0 then
            -(4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int))
            else 4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int)) ≠ 0 ∧
            decide ((if (Float.F64.toRat (FP.toD y)).1 < 0 then
              -(4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int))
              else 4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int)) < 0) = y.signbit := by
          cases hys : y.signbit
          · have hnn := FloatOperations.raw_nonnegative_numerator (FP.toD y) hyf (hy_sign.trans hys)
            have hlt : ¬ (Float.F64.toRat (FP.toD y)).1 < 0 := by omega
            simp [hlt, show 4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int) ≠ 0 by omega,
              show ¬ 4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int) < 0 by omega]
          · have hnp : (Float.F64.toRat (FP.toD y)).1 ≤ 0 := by
              rw [← UnitValue.ofF64_toRat]
              exact (finite_numerator_sign (Fl.ofF64 (FP.toD y))
                ((Binary64Rounding.ofF64_isfinite _).trans hyf)).2
                ((Binary64Rounding.ofF64_signbit _).trans (hy_sign.trans hys))
            have hlt : (Float.F64.toRat (FP.toD y)).1 < 0 := by omega
            simp only [hlt, ite_true]
            exact ⟨by omega, decide_eq_true (by omega)⟩
        simp [hsign_eq.1, hsign_eq.2]
      · simp only [ite_true]; cases y.signbit <;> decide
    · simp only [ite_true]; cases y.signbit <;> decide
  have hcv := RationalRounding.convert_class .f64 T _ ((Binary64Rounding.ofF64_isnan _).trans hraw.1)
  exact ⟨hcv.1, hcv.2.trans ((Binary64Rounding.ofF64_signbit _).trans hraw.2)⟩

private theorem recip_neg (T : FTy) (y : FV T) (hn : y.isnan = false) :
    FP.div (FP.ofInt T 1) y.neg = (FP.div (FP.ofInt T 1) y).neg := by
  have hyD := RationalRounding.convert_class T .f64 y hn
  have hy_nan : Float.F64.isnan (FP.toD y) = false := by
    have h1 := Binary64Rounding.ofF64_isnan (FP.toD y)
    rw [show Fl.ofF64 (FP.toD y) = (FP.conv y : F64) from Binary64Rounding.ofF64_toF64 _] at h1
    exact h1.symm.trans hyD.1
  have h1_toD : FP.toD (FP.ofInt T 1) = Float.F64.ofBits 0x3ff0000000000000 := by cases T <;> decide
  have hny := raw64_neg_props_any (FP.toD y)
  have hraw_eq : Float.F64.div (FP.toD (FP.ofInt T 1)) (Float.F64.neg (FP.toD y)) =
      Float.F64.neg (Float.F64.div (FP.toD (FP.ofInt T 1)) (FP.toD y)) := by
    rw [h1_toD]
    simp only [Float.F64.div,
      show (Float.F64.ofBits 0x3ff0000000000000).isnan = false by decide,
      show (Float.F64.ofBits 0x3ff0000000000000).isinf = false by decide,
      show (Float.F64.ofBits 0x3ff0000000000000).iszero = false by decide,
      show (Float.F64.ofBits 0x3ff0000000000000).signbit = false by decide,
      hy_nan, hny.1, hny.2.1, hny.2.2.2.1, hny.2.2.2.2.1,
      Bool.false_bne, Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
    cases hi : Float.F64.isinf (FP.toD y)
    · simp only [Bool.false_eq_true, ite_false]
      cases hz : Float.F64.iszero (FP.toD y)
      · simp only [Bool.false_eq_true, ite_false,
          show (Float.F64.ofBits 0x3ff0000000000000).toRat = (4503599627370496, 4503599627370496) by decide]
        rw [hny.2.2.2.2.2.1, hny.2.2.2.2.2.2, Int.natAbs_neg]
        have hyf := FloatOperations.raw_finite_of_not_nan_not_inf (FP.toD y) hy_nan hi
        have hynz : (Float.F64.toRat (FP.toD y)).1 ≠ 0 := by
          have h1 := UnitValue.ofF64_iszero (FP.toD y)
          rw [hz] at h1
          have h2 := finite_nonzero_numerator (Fl.ofF64 (FP.toD y))
            ((Binary64Rounding.ofF64_isfinite _).trans hyf) h1
          rwa [UnitValue.ofF64_toRat] at h2
        have hd : 0 < 4503599627370496 * (Float.F64.toRat (FP.toD y)).1.natAbs :=
          Nat.mul_pos (by decide) (by omega)
        by_cases hlt : (Float.F64.toRat (FP.toD y)).1 < 0
        · have hnot : ¬ -(Float.F64.toRat (FP.toD y)).1 < 0 := by omega
          simp only [hlt, hnot, ite_true, ite_false]
          have := raw64_roundRat_neg (-(4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int)))
            (4503599627370496 * (Float.F64.toRat (FP.toD y)).1.natAbs) (FP.toD y).signbit hd
          simpa only [Int.neg_neg] using this
        · have hpos : -(Float.F64.toRat (FP.toD y)).1 < 0 := by omega
          simp only [hlt, hpos, ite_true, ite_false]
          exact raw64_roundRat_neg (4503599627370496 * ((Float.F64.toRat (FP.toD y)).2 : Int))
            (4503599627370496 * (Float.F64.toRat (FP.toD y)).1.natAbs) (FP.toD y).signbit hd
      · simp only [ite_true]; cases (FP.toD y).signbit <;> decide
    · simp only [ite_true]; cases (FP.toD y).signbit <;> decide
  have hraw_nan : Float.F64.isnan (Float.F64.div (FP.toD (FP.ofInt T 1)) (FP.toD y)) = false := by
    let yf : F64 := Fl.ofF64 (FP.toD y)
    have hr := recip_class .f64 yf ((Binary64Rounding.ofF64_isnan _).trans hy_nan)
    have h1 : FP.toD yf = FP.toD y := of_to64 _
    have h2 : FP.toD (FP.ofInt T 1) = FP.toD (FP.ofInt .f64 1) := by cases T <;> decide
    have h3 : (FP.div (FP.ofInt .f64 1) yf) =
        Fl.ofF64 (Float.F64.div (FP.toD (FP.ofInt T 1)) (FP.toD y)) := by
      change FP.ofD _ = _; rw [ofD64, h1, h2]
    rw [h3] at hr
    exact (Binary64Rounding.ofF64_isnan _).symm.trans hr.1
  change FP.ofD (Float.F64.div (FP.toD (FP.ofInt T 1)) (FP.toD y.neg)) =
    (FP.ofD (Float.F64.div (FP.toD (FP.ofInt T 1)) (FP.toD y))).neg
  rw [toD_neg T y hn, hraw_eq, ofD_neg T _ hraw_nan]

private theorem neg_half_mul_le_neg_two (T : FTy) (hnot16 : T ≠ .f16) (a : FV T)
    (han : a.isnan = false) (has : a.signbit = false)
    (hge4 : FP.le (FP.ofInt T 4) a = true) :
    FP.le (FP.mul (FP.neg (halfLit T)) a) (FP.ofInt T (-2)) = true := by
  -- First show `2 ≤ half * a`, then negate both sides!
  have hhalf_ge2 : (FP.mul (halfLit T) a).isnan = false ∧ (FP.mul (halfLit T) a).signbit = false ∧
      FP.le (FP.ofInt T 2) (FP.mul (halfLit T) a) = true := by
    have ha_ge2 : FP.le (FP.ofInt T 2) a = true :=
      le_trans_nonneg T (FP.ofInt T 2) (FP.ofInt T 4) a (by cases T <;> decide) (by cases T <;> decide)
        han (by cases T <;> decide) (by cases T <;> decide) has (by cases T <;> decide) hge4
    have haD := RationalRounding.convert_class T .f64 a han
    have ha_nan : Float.F64.isnan (FP.toD a) = false := by
      have h1 := Binary64Rounding.ofF64_isnan (FP.toD a)
      rw [show Fl.ofF64 (FP.toD a) = (FP.conv a : F64) from Binary64Rounding.ofF64_toF64 _] at h1
      exact h1.symm.trans haD.1
    have ha_sign : Float.F64.signbit (FP.toD a) = false := by
      have h1 := Binary64Rounding.ofF64_signbit (FP.toD a)
      rw [show Fl.ofF64 (FP.toD a) = (FP.conv a : F64) from Binary64Rounding.ofF64_toF64 _] at h1
      exact h1.symm.trans (haD.2.trans has)
    have hh_toD : FP.toD (halfLit T) = Float.F64.ofBits 0x3fe0000000000000 := by cases T <;> decide
    have hraw : (Fl.ofF64 (Float.F64.mul (FP.toD (halfLit T)) (FP.toD a))).isnan = false ∧
        (Fl.ofF64 (Float.F64.mul (FP.toD (halfLit T)) (FP.toD a))).signbit = false ∧
        FP.le (FP.ofInt .f64 2) (Fl.ofF64 (Float.F64.mul (FP.toD (halfLit T)) (FP.toD a))) = true := by
      rw [hh_toD]
      simp only [Float.F64.mul,
        show (Float.F64.ofBits 0x3fe0000000000000).isnan = false by decide,
        show (Float.F64.ofBits 0x3fe0000000000000).isinf = false by decide,
        show (Float.F64.ofBits 0x3fe0000000000000).iszero = false by decide,
        show (Float.F64.ofBits 0x3fe0000000000000).signbit = false by decide,
        ha_nan, ha_sign, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_or,
        Bool.false_eq_true, ite_false]
      cases hi : Float.F64.isinf (FP.toD a)
      · simp only [Bool.false_eq_true, ite_false,
          show (Float.F64.ofBits 0x3fe0000000000000).toRat = (4503599627370496, 9007199254740992) by decide]
        have haf := FloatOperations.raw_finite_of_not_nan_not_inf (FP.toD a) ha_nan hi
        -- `a ≥ 4` ⇒ `(FP.toD a).toRat ≥ 4`!
        have ha4 : 4 * ((Float.F64.toRat (FP.toD a)).2 : Int) ≤ (Float.F64.toRat (FP.toD a)).1 := by
          have haf_s : a.isfinite = true := by
            have h1 : (FP.conv a : F64).isinf = false := by
              rw [← Binary64Rounding.ofF64_toF64 (FP.conv a : F64)]
              exact (UnitValue.ofF64_isinf (FP.toD a)).trans hi
            cases hai : a.isinf
            · exact finite_of_not_nan_not_inf a han hai
            · exfalso
              have hcv : (FP.conv a : F64).isinf = true := by
                by_cases heq : T = .f64
                · subst T; simpa only [FP.conv, Fl.convert, BEq.rfl, ite_true, NaNEncoding.ofBits_toBits] using hai
                · have hfmt : FTy.f64.fmt ≠ T.fmt := by cases T <;> simp_all [FTy.fmt, half, single, double]
                  simp only [FP.conv, Fl.convert, beq_iff_eq, hfmt, ite_false, han, Bool.false_eq_true, hai, ite_true]
                  cases a.signbit <;> decide
              exact absurd (hcv.symm.trans h1) (by decide)
          have hb := (FloatOrdering.nonnegative_le_iff (FP.ofInt T 4) a (by cases T <;> decide)
            han (by cases T <;> decide) has).mp hge4
          have hmag : (FP.ofInt T 4).magnitude ≤ a.magnitude := by
            unfold Fl.magnitude
            rw [Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits (FP.ofInt T 4) (by cases T <;> decide)),
                Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits a has)]
            exact hb
          have hmr := ExpBounds.magnitude_rat_le_fty T (FP.ofInt T 4) a (by cases T <;> decide) haf_s hmag
          have h4r : (FP.ofInt T 4).toRat.1.natAbs = 4 * (FP.ofInt T 4).toRat.2 ∧
              0 < (FP.ofInt T 4).toRat.2 := by cases T <;> decide
          rw [h4r.1] at hmr
          have ha4_s : 4 * (a.toRat.2 : Int) ≤ a.toRat.1 := by
            have hnat : 4 * a.toRat.2 ≤ a.toRat.1.natAbs :=
              Nat.le_of_mul_le_mul_right (by
                calc
                  (4 * a.toRat.2) * (FP.ofInt T 4).toRat.2 = (4 * (FP.ofInt T 4).toRat.2) * a.toRat.2 := by ac_rfl
                  _ ≤ a.toRat.1.natAbs * (FP.ofInt T 4).toRat.2 := hmr) h4r.2
            have hann := (finite_numerator_sign a haf_s).1 has
            omega
          -- Exact widening `T → .f64` preserves `toRat` ratio!
          have hwide : (Float.F64.toRat (FP.toD a)).1 * (a.toRat.2 : Int) =
              a.toRat.1 * ((Float.F64.toRat (FP.toD a)).2 : Int) := by
            cases T with
            | f64 =>
              rw [toD64, ← UnitValue.ofF64_toRat, Binary64Rounding.ofF64_toF64]; rfl
            | f32 =>
              exact (RoundBound.widen32_exact a haf_s).2
            | f16 =>
              exact absurd rfl hnot16
          have hda := Int.natCast_pos.mpr (finite_denominator_positive a haf_s)
          have hdd := Int.natCast_pos.mpr (Binary64Zeros.finite_denominator _ haf)
          have h1 := Int.mul_le_mul_of_nonneg_right ha4_s (Int.le_of_lt hdd)
          have h2 : (4 * ((Float.F64.toRat (FP.toD a)).2 : Int)) * (a.toRat.2 : Int) ≤
              (Float.F64.toRat (FP.toD a)).1 * (a.toRat.2 : Int) := by grind
          exact Int.le_of_mul_le_mul_right h2 hda
        have hd := Nat.mul_pos (by decide : 0 < 9007199254740992) (Binary64Zeros.finite_denominator _ haf)
        have he : 0 ≤ Float.F64.floorLog2Rat (4503599627370496 * (Float.F64.toRat (FP.toD a)).1).natAbs
            (9007199254740992 * (Float.F64.toRat (FP.toD a)).2) :=
          RationalOrder.floorLog2Rat_nonnegative (4503599627370496 * (Float.F64.toRat (FP.toD a)).1).natAbs
            (9007199254740992 * (Float.F64.toRat (FP.toD a)).2) (by
              have : (Float.F64.toRat (FP.toD a)).1 ≥ 0 := by omega
              have : (4503599627370496 * (Float.F64.toRat (FP.toD a)).1).natAbs =
                  4503599627370496 * (Float.F64.toRat (FP.toD a)).1.natAbs := by
                simpa using Int.natAbs_mul 4503599627370496 (Float.F64.toRat (FP.toD a)).1
              omega)
        rw [FloatOperations.ofF64_roundRat_above_underflow _ _ false hd (by omega) (by omega)]
        exact roundRat_ge_two_any .f64 _ _ false hd (by simp only [Int.natCast_mul]; omega)
      · simp only [ite_true, Binary64Rounding.ofF64_inf]; decide
    have hc := conv_ge_two_local .f64 T _ hraw.1 hraw.2.1 hraw.2.2
    exact hc
  -- Show `FP.mul (FP.neg (halfLit T)) a = (FP.mul (halfLit T) a).neg`!
  have hmul_neg : FP.mul (FP.neg (halfLit T)) a = (FP.mul (halfLit T) a).neg := by
    have hh_toD : FP.toD (halfLit T) = Float.F64.ofBits 0x3fe0000000000000 := by cases T <;> decide
    have haD := RationalRounding.convert_class T .f64 a han
    have ha_nan : Float.F64.isnan (FP.toD a) = false := by
      have h1 := Binary64Rounding.ofF64_isnan (FP.toD a)
      rw [show Fl.ofF64 (FP.toD a) = (FP.conv a : F64) from Binary64Rounding.ofF64_toF64 _] at h1
      exact h1.symm.trans haD.1
    have hraw_eq : Float.F64.mul (Float.F64.neg (FP.toD (halfLit T))) (FP.toD a) =
        Float.F64.neg (Float.F64.mul (FP.toD (halfLit T)) (FP.toD a)) := by
      cases hi : Float.F64.isinf (FP.toD a)
      · exact raw64_mul_neg_left _ _ (by rw [hh_toD]; decide)
          (FloatOperations.raw_finite_of_not_nan_not_inf _ ha_nan hi)
      · rw [hh_toD]
        simp only [Float.F64.mul,
          show Float.F64.neg (Float.F64.ofBits 0x3fe0000000000000) = Float.F64.ofBits 0xbfe0000000000000 by decide,
          show (Float.F64.ofBits 0xbfe0000000000000).isnan = false by decide,
          show (Float.F64.ofBits 0xbfe0000000000000).isinf = false by decide,
          show (Float.F64.ofBits 0xbfe0000000000000).iszero = false by decide,
          show (Float.F64.ofBits 0xbfe0000000000000).signbit = true by decide,
          show (Float.F64.ofBits 0x3fe0000000000000).isnan = false by decide,
          show (Float.F64.ofBits 0x3fe0000000000000).isinf = false by decide,
          show (Float.F64.ofBits 0x3fe0000000000000).iszero = false by decide,
          show (Float.F64.ofBits 0x3fe0000000000000).signbit = false by decide,
          ha_nan, hi, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_true,
          Bool.false_eq_true, ite_false, ite_true]
        cases (FP.toD a).signbit <;> decide
    have hraw_nan : Float.F64.isnan (Float.F64.mul (FP.toD (halfLit T)) (FP.toD a)) = false := by
      rw [hh_toD]
      simp only [Float.F64.mul,
        show (Float.F64.ofBits 0x3fe0000000000000).isnan = false by decide,
        show (Float.F64.ofBits 0x3fe0000000000000).isinf = false by decide,
        show (Float.F64.ofBits 0x3fe0000000000000).iszero = false by decide,
        ha_nan, Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
      cases hi : Float.F64.isinf (FP.toD a)
      · simp only [Bool.false_eq_true, ite_false]
        have haf := FloatOperations.raw_finite_of_not_nan_not_inf _ ha_nan hi
        exact (Binary64Rounding.roundRat_class _ _ _
          (Nat.mul_pos (by decide) (Binary64Zeros.finite_denominator _ haf))).1
      · simp only [ite_true]; cases ((Float.F64.ofBits 0x3fe0000000000000).signbit != (FP.toD a).signbit) <;> decide
    change FP.ofD (Float.F64.mul (FP.toD (halfLit T).neg) (FP.toD a)) = _
    rw [toD_neg T (halfLit T) (by cases T <;> decide), hraw_eq, ofD_neg T _ hraw_nan]; rfl
  rw [hmul_neg]
  -- If `2 ≤ y` (nonneg), then `y.neg ≤ -2`!
  let y := FP.mul (halfLit T) a
  have h2bits := (FloatOrdering.nonnegative_le_iff (FP.ofInt T 2) y (by cases T <;> decide)
    hhalf_ge2.1 (by cases T <;> decide) hhalf_ge2.2.1).mp hhalf_ge2.2.2
  have hw : 2 ^ T.fmt.width = 2 * 2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
  have hy_lt := FloatOrdering.nonnegative_bits y hhalf_ge2.2.1
  have hyn_bits : y.neg.toBits = y.toBits + 2 ^ (T.fmt.eb + T.fmt.sb) := by
    unfold Fl.neg; dsimp only [y]; simp only [hhalf_ge2.2.1, Bool.false_eq_true, ite_false]
    change (y.toBits + 2 ^ (T.fmt.eb + T.fmt.sb)) % 2 ^ T.fmt.width = _
    exact Nat.mod_eq_of_lt (by omega)
  have hm2_bits : (FP.ofInt T (-2)).toBits = (FP.ofInt T 2).toBits + 2 ^ (T.fmt.eb + T.fmt.sb) := by
    cases T <;> decide
  have hync := neg_class T y
  have hyns := neg_signbit y hw
  have hyn_nan : y.neg.isnan = false := hync.1.trans hhalf_ge2.1
  have hyn_sign : y.neg.signbit = true := by rw [hyns, hhalf_ge2.2.1]; rfl
  have hm2c : (FP.ofInt T (-2)).isnan = false ∧ (FP.ofInt T (-2)).signbit = true ∧
      (FP.ofInt T (-2)).iszero = false := by cases T <;> decide
  change Fl.le y.neg (FP.ofInt T (-2)) = true
  simp [Fl.le, Fl.lt, Fl.eq, hyn_nan, hm2c.1, hyn_sign, hm2c.2.1, hm2c.2.2]
  omega
where
  conv_ge_two_local (S T : FTy) (x : FV S) (hn : x.isnan = false) (hs : x.signbit = false)
      (hge : FP.le (FP.ofInt S 2) x = true) :
      (FP.conv x : FV T).isnan = false ∧ (FP.conv x : FV T).signbit = false ∧
        FP.le (FP.ofInt T 2) (FP.conv x : FV T) = true := by
    by_cases heq : T = S
    · subst T; simpa only [FP.conv, Fl.convert, BEq.rfl, ite_true, NaNEncoding.ofBits_toBits] using ⟨hn, hs, hge⟩
    · have hfmt : T.fmt ≠ S.fmt := by cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
      simp only [FP.conv, Fl.convert, beq_iff_eq, hfmt, ite_false, hn, Bool.false_eq_true, hs]
      cases hi : x.isinf
      · simp only [Bool.false_eq_true, ite_false]
        have hf : x.isfinite = true := finite_of_not_nan_not_inf x hn hi
        have h2f : (FP.ofInt S 2).isfinite = true ∧ (FP.ofInt S 2).signbit = false ∧
            (FP.ofInt S 2).isnan = false := by cases S <;> decide
        have hb := (FloatOrdering.nonnegative_le_iff (FP.ofInt S 2) x h2f.2.2 hn h2f.2.1 hs).mp hge
        have hmag : (FP.ofInt S 2).magnitude ≤ x.magnitude := by
          unfold Fl.magnitude
          rw [Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits (FP.ofInt S 2) h2f.2.1),
              Nat.mod_eq_of_lt (FloatOrdering.nonnegative_bits x hs)]
          exact hb
        have hr := ExpBounds.magnitude_rat_le_fty S (FP.ofInt S 2) x h2f.1 hf hmag
        have h2r : (FP.ofInt S 2).toRat.1.natAbs = 2 * (FP.ofInt S 2).toRat.2 ∧
            0 < (FP.ofInt S 2).toRat.2 := by cases S <;> decide
        rw [h2r.1] at hr
        have hnat : 2 * x.toRat.2 ≤ x.toRat.1.natAbs :=
          Nat.le_of_mul_le_mul_right (by
            calc
              (2 * x.toRat.2) * (FP.ofInt S 2).toRat.2 = (2 * (FP.ofInt S 2).toRat.2) * x.toRat.2 := by ac_rfl
              _ ≤ x.toRat.1.natAbs * (FP.ofInt S 2).toRat.2 := hr) h2r.2
        have hxnn := (finite_numerator_sign x hf).1 hs
        exact roundRat_ge_two_any T x.toRat.1 x.toRat.2 false (finite_denominator_positive x hf) (by omega)
      · simp only [ite_true]; cases T <;> decide

/-! ## Range and class proofs for `sech`, `csch`, `sech16`, `csch16` -/

theorem sech32_below (x : F32) (hn : x.isnan = false) :
    FloatOperations.BelowOne ((hyperConst sech32Body) x) := by
  have ha := abs_nonneg .f32 x hn
  unfoldHyper sech32Body
  dsimp only
  by_cases hlg : FP.le hLargeX32 (FP.abs x) = true
  · simp only [hlg, Bool.not_true, Bool.false_eq_true, ite_false]
    have hge4 := le_trans_nonneg .f32 (FP.ofInt .f32 4) hLargeX32 (FP.abs x) (by decide) (by decide) ha.1
      (by decide) (by decide) ha.2 (by decide) hlg
    have harg := neg_half_mul_le_neg_two .f32 (by decide) (FP.abs x) ha.1 ha.2 hge4
    have hexp := exp32_le_half_of_le_neg_two _ harg
    have h2e := two_mul32_below _ hexp.1 hexp.2.1 hexp.2.2
    have he1 := below_one_of_le_half .f32 _ (UnitValue.finite_not_nan _ hexp.1) hexp.2.1 hexp.2.2
    exact FloatOperations.mul_below .f32 _ _ h2e he1
  · simp only [Bool.eq_false_iff.mpr hlg, Bool.not_false, ite_true]
    exact FloatOperations.recip_below_of_above .f32 _ (cosh32Body_above x hn)

theorem sech64_below (x : F64) (hn : x.isnan = false) :
    FloatOperations.BelowOne (match sech (.f64 x) with | .f64 y => y | .f32 _ => Fl.zero false) := by
  have ha := abs_nonneg .f64 x hn
  unfold sech
  dsimp only
  by_cases hlg : FP.le hLargeX64 (FP.abs x) = true
  · simp only [hlg, Bool.not_true, Bool.false_eq_true, ite_false]
    have hge4 := le_trans_nonneg .f64 (FP.ofInt .f64 4) hLargeX64 (FP.abs x) (by decide) (by decide) ha.1
      (by decide) (by decide) ha.2 (by decide) hlg
    have harg := neg_half_mul_le_neg_two .f64 (by decide) (FP.abs x) ha.1 ha.2 hge4
    have hexp := exp64_le_half_of_le_neg_two _ harg
    have h2e := two_mul64_below _ hexp.1 hexp.2.1 hexp.2.2
    have he1 := below_one_of_le_half .f64 _ (UnitValue.finite_not_nan _ hexp.1) hexp.2.1 hexp.2.2
    exact FloatOperations.mul_below .f64 _ _ h2e he1
  · simp only [Bool.eq_false_iff.mpr hlg, Bool.not_false, ite_true]
    exact FloatOperations.recip_below_of_above .f64 _ (cosh64Body_above x hn)

theorem sech16_below (x : F16) (hn : x.isnan = false) :
    FloatOperations.BelowOne (sech16 x) := by
  have hw := RationalRounding.convert_class .f16 .f32 x hn
  exact FloatOperations.conv_below .f32 .f16 _ (sech32_below (FP.conv x) hw.1)

theorem csch32_class (x : F32) (hn : x.isnan = false) :
    ((hyperConst csch32Body) x).isnan = false ∧ ((hyperConst csch32Body) x).signbit = x.signbit := by
  have ha := abs_nonneg .f32 x hn
  unfoldHyper csch32Body
  dsimp only
  by_cases hlg : FP.le hLargeX32 (FP.abs x) = true
  · simp only [hlg, Bool.not_true, Bool.false_eq_true, ite_false]
    have hge4 := le_trans_nonneg .f32 (FP.ofInt .f32 4) hLargeX32 (FP.abs x) (by decide) (by decide) ha.1
      (by decide) (by decide) ha.2 (by decide) hlg
    have harg := neg_half_mul_le_neg_two .f32 (by decide) (FP.abs x) ha.1 ha.2 hge4
    have hexp := exp32_le_half_of_le_neg_two _ harg
    have hprod := FloatOperations.mul_below .f32 _ _
      (two_mul32_below _ hexp.1 hexp.2.1 hexp.2.2)
      (below_one_of_le_half .f32 _ (UnitValue.finite_not_nan _ hexp.1) hexp.2.1 hexp.2.2)
    exact copysign_class .f32 _ x hprod.1
  · simp only [Bool.eq_false_iff.mpr hlg, Bool.not_false, ite_true]
    have hs := sinh32Body_class x hn
    have hr := recip_class .f32 _ hs.1
    exact ⟨hr.1, hr.2.trans hs.2⟩

theorem csch64_class (x : F64) (hn : x.isnan = false) :
    let y := match csch (.f64 x) with | .f64 y => y | .f32 _ => Fl.zero false
    y.isnan = false ∧ y.signbit = x.signbit := by
  have ha := abs_nonneg .f64 x hn
  unfold csch
  dsimp only
  by_cases hlg : FP.le hLargeX64 (FP.abs x) = true
  · simp only [hlg, Bool.not_true, Bool.false_eq_true, ite_false]
    have hge4 := le_trans_nonneg .f64 (FP.ofInt .f64 4) hLargeX64 (FP.abs x) (by decide) (by decide) ha.1
      (by decide) (by decide) ha.2 (by decide) hlg
    have harg := neg_half_mul_le_neg_two .f64 (by decide) (FP.abs x) ha.1 ha.2 hge4
    have hexp := exp64_le_half_of_le_neg_two _ harg
    have hprod := FloatOperations.mul_below .f64 _ _
      (two_mul64_below _ hexp.1 hexp.2.1 hexp.2.2)
      (below_one_of_le_half .f64 _ (UnitValue.finite_not_nan _ hexp.1) hexp.2.1 hexp.2.2)
    exact copysign_class .f64 _ x hprod.1
  · simp only [Bool.eq_false_iff.mpr hlg, Bool.not_false, ite_true]
    have hs := sinh64Body_class x hn
    have hr := recip_class .f64 _ hs.1
    exact ⟨hr.1, hr.2.trans hs.2⟩

theorem csch16_class (x : F16) (hn : x.isnan = false) :
    (csch16 x).isnan = false ∧ (csch16 x).signbit = x.signbit := by
  have hw := RationalRounding.convert_class .f16 .f32 x hn
  have hc := csch32_class (FP.conv x) hw.1
  have hcv := RationalRounding.convert_class .f32 .f16 _ hc.1
  exact ⟨hcv.1, hcv.2.trans (hc.2.trans hw.2)⟩

/-! ## Even/odd symmetries for `sech32`, `csch32`, `csch64`, `sech16`, `csch16` -/

private theorem square_neg_eq (T : FTy) (x : FV T) (hn : x.isnan = false) :
    FP.mul x.neg x.neg = FP.mul x x := by
  have hxD := RationalRounding.convert_class T .f64 x hn
  have hx_nan : Float.F64.isnan (FP.toD x) = false := by
    have h1 := Binary64Rounding.ofF64_isnan (FP.toD x)
    rw [show Fl.ofF64 (FP.toD x) = (FP.conv x : F64) from Binary64Rounding.ofF64_toF64 _] at h1
    exact h1.symm.trans hxD.1
  change FP.ofD (Float.F64.mul (FP.toD x.neg) (FP.toD x.neg)) = _
  rw [toD_neg T x hn, JuliaLean.Proofs.base.complex.mul_neg_neg_of_not_nan _ _ hx_nan hx_nan]
  rfl

theorem cosh32Body_even (x : F32) (hn : x.isnan = false) :
    (hyperConst cosh32Body) x.neg = (hyperConst cosh32Body) x := by
  unfoldHyper cosh32Body
  dsimp only
  rw [abs_neg_eq .f32 x, square_neg_eq .f32 x hn]

theorem sech32_even_not_nan (x : F32) (hn : x.isnan = false) :
    (hyperConst sech32Body) x.neg = (hyperConst sech32Body) x := by
  unfoldHyper sech32Body
  dsimp only
  rw [abs_neg_eq .f32 x, cosh32Body_even x hn]

theorem sech16_even_not_nan (x : F16) (hn : x.isnan = false) :
    sech16 x.neg = sech16 x := by
  unfold sech16
  rw [conv_neg .f16 .f32 x hn, sech32_even_not_nan (FP.conv x) (RationalRounding.convert_class .f16 .f32 x hn).1]

private theorem raw64_mul_neg_right_of_not_nan (a b : Float.F64)
    (hprod : Float.F64.isnan (Float.F64.mul a b) = false) :
    Float.F64.mul a (Float.F64.neg b) = Float.F64.neg (Float.F64.mul a b) := by
  have hquiet : ∀ u : Float.F64, Float.F64.isnan u = true →
      Float.F64.isnan (if Float.F64.fraction u < 2 ^ 51 then Float.F64.ofBits (Float.F64.toBits u + 2 ^ 51) else u) = true := fun u h => by
    split
    · unfold Float.F64.isnan at h ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
      have hlt : Float.F64.toBits u < 2 ^ 64 := u.isLt
      have hfr : Float.F64.fraction u < 2 ^ 51 := ‹_›
      have hadd : Float.F64.toBits (Float.F64.ofBits (Float.F64.toBits u + 2 ^ 51)) = Float.F64.toBits u + 2 ^ 51 := by
        simp only [Float.F64.toBits, Float.F64.ofBits, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by unfold Float.F64.fraction Float.F64.toBits at hfr; unfold Float.F64.toBits at hlt; omega)
      constructor
      · unfold Float.F64.exponentField at h ⊢; rw [hadd]
        have : (Float.F64.toBits u + 2 ^ 51) / 2 ^ 52 = Float.F64.toBits u / 2 ^ 52 := by
          unfold Float.F64.fraction at hfr; omega
        rw [this]; exact h.1
      · unfold Float.F64.fraction at hfr ⊢; rw [hadd]; omega
    · exact h
  have han : Float.F64.isnan a = false := by
    cases h : Float.F64.isnan a
    · rfl
    · have hq := hquiet a h
      have h1 : Float.F64.isnan (Float.F64.mul a b) = true := by
        simp only [Float.F64.mul, h, ite_true]; exact hq
      exact absurd (h1.symm.trans hprod) (by decide)
  have hbn : Float.F64.isnan b = false := by
    cases h : Float.F64.isnan b
    · rfl
    · have hq := hquiet b h
      have h1 : Float.F64.isnan (Float.F64.mul a b) = true := by
        simp only [Float.F64.mul, han, Bool.false_eq_true, ite_false, h, ite_true]; exact hq
      exact absurd (h1.symm.trans hprod) (by decide)
  have hnb := raw64_neg_props_any b
  simp only [Float.F64.mul, han, hbn, hnb.1, hnb.2.1, hnb.2.2.2.1, Bool.false_eq_true, ite_false] at hprod ⊢
  by_cases hinv : ((Float.F64.isinf a && Float.F64.iszero b) || (Float.F64.iszero a && Float.F64.isinf b)) = true
  · simp only [hinv, ite_true] at hprod; exact absurd hprod (by decide)
  · simp only [Bool.eq_false_iff.mpr hinv, Bool.false_eq_true, ite_false] at hprod ⊢
    by_cases hinf : (Float.F64.isinf a || Float.F64.isinf b) = true
    · simp only [hinf, ite_true, hnb.2.2.2.2.1]
      cases a.signbit <;> cases b.signbit <;> decide
    · simp only [Bool.eq_false_iff.mpr hinf, Bool.false_eq_true, ite_false, hnb.2.2.2.2.1]
      have hai : Float.F64.isinf a = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hinf)).1
      have hbi : Float.F64.isinf b = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hinf)).2
      have haf := FloatOperations.raw_finite_of_not_nan_not_inf a han hai
      have hbf := FloatOperations.raw_finite_of_not_nan_not_inf b hbn hbi
      rw [hnb.2.2.2.2.2.1, hnb.2.2.2.2.2.2, Int.mul_neg]
      have hsign : (a.signbit != !b.signbit) = !(a.signbit != b.signbit) := by
        cases a.signbit <;> cases b.signbit <;> rfl
      rw [hsign]
      exact raw64_roundRat_neg _ _ _ (Nat.mul_pos (Binary64Zeros.finite_denominator a haf)
        (Binary64Zeros.finite_denominator b hbf))

private theorem sinhKernel32_odd_clean (x : F32) (hxf : x.isfinite = true)
    (hxb : x.toRat.1.natAbs ≤ 3 * x.toRat.2) :
    sinhKernel32 x.neg = (sinhKernel32 x).neg := by
  have hn := UnitValue.finite_not_nan x hxf
  have hwx := RoundBound.widen32_exact x hxf
  have hx64_f : Float.F64.isfinite (FP.toD x) = true := hwx.1
  have hx64_nan : Float.F64.isnan (FP.toD x) = false := Binary64Zeros.finite_not_nan _ hx64_f
  have hsq : Float.F64.mul (Float.F64.neg (FP.toD x)) (Float.F64.neg (FP.toD x)) =
      Float.F64.mul (FP.toD x) (FP.toD x) :=
    JuliaLean.Proofs.base.complex.mul_neg_neg_of_not_nan _ _ hx64_nan hx64_nan
  have hsk := (sinhKernel32_class x hxf hxb).1
  unfold sinhKernel32 at hsk ⊢
  dsimp only at hsk ⊢
  let p := MathFuncs.horner (Float.F64.mul (FP.toD x) (FP.toD x)) [
    MathFuncs.lit 0x3ff0000000000000, MathFuncs.lit 0x3fc555556daa2303,
    MathFuncs.lit 0x3f81111185a737e4, MathFuncs.lit 0x3f2a01890574351c,
    MathFuncs.lit 0x3ec71d81bbc11f40, MathFuncs.lit 0x3e5aff5cc31eed3e,
    MathFuncs.lit 0x3de659031d8501c7]
  have hprod_nan : Float.F64.isnan (Float.F64.mul p (FP.toD x)) = false := by
    cases h : Float.F64.isnan (Float.F64.mul p (FP.toD x))
    · rfl
    · exfalso
      have h1 : (FP.ofD (Float.F64.mul p (FP.toD x)) : F32).isnan = true :=
        NaNEncoding.convert_nan .f64 .f32 _ ((Binary64Rounding.ofF64_isnan _).trans h)
      exact absurd (h1.symm.trans hsk) (by decide)
  rw [toD_neg .f32 x hn, hsq]
  change FP.ofD (Float.F64.mul p (Float.F64.neg (FP.toD x))) = (FP.ofD (Float.F64.mul p (FP.toD x))).neg
  rw [raw64_mul_neg_right_of_not_nan p (FP.toD x) hprod_nan, ofD_neg .f32 _ hprod_nan]

private theorem sinhKernel64_odd (x : F64) (hxf : x.isfinite = true)
    (hxb : 1000 * x.toRat.1.natAbs ≤ 2101 * x.toRat.2) :
    sinhKernel64 x.neg = (sinhKernel64 x).neg := by
  by_cases hxz : x.iszero = true
  · have hzero : x = Fl.zero false ∨ x = Fl.zero true := by
      have hm0 : x.magnitude = 0 := by simpa [Fl.iszero] using hxz
      have hw : 2 ^ FTy.f64.fmt.width = 2 * 2 ^ (FTy.f64.fmt.eb + FTy.f64.fmt.sb) := by decide
      have hlt : x.toBits < 2 * 2 ^ (FTy.f64.fmt.eb + FTy.f64.fmt.sb) := by
        have := x.bits.isLt; change x.toBits < 2 ^ FTy.f64.fmt.width at this; omega
      cases hs : x.signbit
      · left; apply fl_ext
        have hb := FloatOrdering.nonnegative_bits x hs
        change x.toBits = 0
        have : x.toBits % 2 ^ (FTy.f64.fmt.eb + FTy.f64.fmt.sb) = 0 := hm0
        rw [Nat.mod_eq_of_lt hb] at this; exact this
      · right; apply fl_ext
        have hb : 2 ^ (FTy.f64.fmt.eb + FTy.f64.fmt.sb) ≤ x.toBits := of_decide_eq_true hs
        have hz : (Fl.zero true : F64).toBits = 2 ^ (FTy.f64.fmt.eb + FTy.f64.fmt.sb) := by decide
        rw [hz]
        have : x.toBits % 2 ^ (FTy.f64.fmt.eb + FTy.f64.fmt.sb) = 0 := hm0
        rw [Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at this; omega
    rcases hzero with rfl | rfl <;> decide
  · -- Nonzero finite `|x| ≤ 2.1`: use `sinhKernel64_parts`!
    have hp := sinhKernel64_parts x hxf (Bool.eq_false_iff.mpr hxz) hxb
    have rx := raw64_of_f64 x hxf
    have hx_raw : FP.to64 x = FP.toD x := (toD64 x).symm
    have hxn_raw : FP.to64 x.neg = Float.F64.neg (FP.toD x) := by
      change Fl.toF64 x.neg = _; rw [raw64_toF64_neg, ← toD64]
    have hsq_eq : Float.F64.mul (Float.F64.neg (FP.toD x)) (Float.F64.neg (FP.toD x)) =
        Float.F64.mul (FP.toD x) (FP.toD x) := by
      have hnx := raw64_neg_props_any (FP.toD x)
      simp only [Float.F64.mul, rx.2.1, rx.2.2.1, hnx.1, hnx.2.1, hnx.2.2.2.2.1,
        bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
        hnx.2.2.2.2.2.1, hnx.2.2.2.2.2.2, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have hx2_f : Float.F64.isfinite (Float.F64.mul (FP.toD x) (FP.toD x)) = true := by
      simpa only [MathFuncs.twoMul, hx_raw] using hp.2.2.1
    have htw_eq : MathFuncs.twoMul (Float.F64.neg (FP.toD x)) (Float.F64.neg (FP.toD x)) =
        MathFuncs.twoMul (FP.toD x) (FP.toD x) := by
      unfold MathFuncs.twoMul
      rw [hsq_eq]
      have hneg_f := (raw64_neg_props_any _).2.2.1.trans hx2_f
      change (_, Float.F64.fma _ _ _) = (_, Float.F64.fma _ _ _)
      rw [raw64_fma_neg_neg _ _ _ rx.1 rx.1 hneg_f]
    -- Let the common parts be named directly!
    let x_raw := FP.to64 x
    let tw := MathFuncs.twoMul x_raw x_raw
    let x2_raw := tw.1
    let x2lo_raw := tw.2
    let hiOrder_raw := MathFuncs.horner x2_raw [
      MathFuncs.lit 0x3f811111111118e9, MathFuncs.lit 0x3f2a01a019fb687c,
      MathFuncs.lit 0x3ec71de3a78d06bd, MathFuncs.lit 0x3e5ae6449263db64,
      MathFuncs.lit 0x3de61273bb901e1c, MathFuncs.lit 0x3d6adcdabd0f458c,
      MathFuncs.lit 0x3ceabfa6cc2be8d4]
    let eh := MathFuncs.exthorner MathFuncs.twoMul x2_raw (JuliaLean.Float.F64.one,
      MathFuncs.lit 0x3fc555555555554a, hiOrder_raw)
    let hi_raw := eh.1
    let lo_raw := eh.2
    let t0_raw := Float.F64.mul x_raw x2lo_raw
    let t1_raw := Float.F64.mul t0_raw (MathFuncs.lit 0x3fc555555555554a)
    let t2_raw := Float.F64.muladd x_raw lo_raw t1_raw
    have hx_f : Float.F64.isfinite x_raw = true := by dsimp only [x_raw]; rw [hx_raw]; exact rx.1
    have hx2lo_f : Float.F64.isfinite x2lo_raw = true := hp.2.2.2.1
    have hhi_f : Float.F64.isfinite hi_raw = true := hp.2.2.2.2.1
    have hlo_f : Float.F64.isfinite lo_raw = true := hp.2.2.2.2.2.1
    have ht0_f : Float.F64.isfinite t0_raw = true := hp.2.2.2.2.2.2.1
    have ht1_f : Float.F64.isfinite t1_raw = true := hp.2.2.2.2.2.2.2.1
    have ht2_f : Float.F64.isfinite t2_raw = true := hp.2.2.2.2.2.2.2.2.1
    have hn_fin_ne : x_raw.toRat.1 * hi_raw.toRat.1 * (t2_raw.toRat.2 : Int) +
        t2_raw.toRat.1 * ((x_raw.toRat.2 * hi_raw.toRat.2 : Nat) : Int) ≠ 0 := hp.2.2.2.2.2.2.2.2.2
    -- Step A: `(-x) * x2lo = -(x * x2lo)` and `(-(x * x2lo)) * c = -(t1)`!
    have ht0_neg : Float.F64.mul (Float.F64.neg x_raw) x2lo_raw = Float.F64.neg t0_raw :=
      raw64_mul_neg_left x_raw x2lo_raw hx_f hx2lo_f
    have ht1_neg : Float.F64.mul (Float.F64.neg t0_raw) (MathFuncs.lit 0x3fc555555555554a) = Float.F64.neg t1_raw :=
      raw64_mul_neg_left t0_raw (MathFuncs.lit 0x3fc555555555554a) ht0_f (by decide)
    -- Step B: `t2_neg` has negated `toRat` and is finite!
    have ht1n_props := raw64_neg_props_any t1_raw
    have ht2_step := raw64_fma_neg_left_toRat x_raw lo_raw t1_raw (Float.F64.neg t1_raw)
      hx_f hlo_f ht1_f (ht1n_props.2.2.1.trans ht1_f)
      ⟨ht1n_props.2.2.2.2.2.1, ht1n_props.2.2.2.2.2.2⟩
    -- Step C: Final `fma (-x) hi t2_neg = -(fma x hi t2)` because `n_fin ≠ 0`!
    have hfin_step := raw64_fma_neg_left_toRat x_raw hi_raw t2_raw
      (Float.F64.fma (Float.F64.neg x_raw) lo_raw (Float.F64.neg t1_raw))
      hx_f hhi_f ht2_f (ht2_step.2.2.1.trans ht2_f) ⟨ht2_step.1, ht2_step.2.1⟩
    have hfin_eq := hfin_step.2.2.2 hn_fin_ne
    unfold sinhKernel64
    dsimp only
    rw [hxn_raw, htw_eq, ← hx_raw]
    change FP.of64 (Float.F64.muladd (Float.F64.neg x_raw) hi_raw
      (Float.F64.muladd (Float.F64.neg x_raw) lo_raw
        (Float.F64.mul (Float.F64.mul (Float.F64.neg x_raw) x2lo_raw) (MathFuncs.lit 0x3fc555555555554a)))) =
      (FP.of64 (Float.F64.muladd x_raw hi_raw t2_raw)).neg
    rw [ht0_neg, ht1_neg]
    change Fl.ofF64 (Float.F64.fma (Float.F64.neg x_raw) hi_raw
      (Float.F64.fma (Float.F64.neg x_raw) lo_raw (Float.F64.neg t1_raw))) =
      (Fl.ofF64 (Float.F64.fma x_raw hi_raw t2_raw)).neg
    rw [hfin_eq, raw64_ofF64_neg]

theorem csch64_odd_not_nan (x : F64) (hn : x.isnan = false) :
    csch (.f64 x.neg) = .f64 (match csch (.f64 x) with | .f64 y => y.neg | .f32 _ => Fl.zero false) := by
  have ha := abs_nonneg .f64 x hn
  unfold csch
  dsimp only
  rw [abs_neg_eq .f64 x]
  by_cases hlg : FP.le hLargeX64 (FP.abs x) = true
  · simp only [hlg, Bool.not_true, Bool.false_eq_true, ite_false]
    exact congrArg Float32or64.f64 (copysign_neg_eq .f64 _ x)
  · simp only [Bool.eq_false_iff.mpr hlg, Bool.not_false, ite_true]
    have hsinh_odd : (hyperConst sinh64Body) x.neg = ((hyperConst sinh64Body) x).neg := by
      unfoldHyper sinh64Body
      dsimp only
      rw [abs_neg_eq .f64 x]
      by_cases hsm : FP.le (FP.abs x) sinhSmallX64 = true
      · simp only [hsm, ite_true]
        have hxb := abs_le_bound_rat .f64 x sinhSmallX64 hn (by decide) hsm
        have h21r : sinhSmallX64.toRat.1.natAbs = 4728779608739021 ∧ sinhSmallX64.toRat.2 = 2251799813685248 := by decide
        have hrat : 1000 * x.toRat.1.natAbs ≤ 2101 * x.toRat.2 := by
          have := hxb.2; rw [h21r.1, h21r.2] at this; omega
        exact sinhKernel64_odd x hxb.1 hrat
      · simp only [Bool.eq_false_iff.mpr hsm, Bool.false_eq_true, ite_false,
          Bool.eq_false_iff.mpr hlg]
        exact copysign_neg_eq .f64 _ x
    rw [hsinh_odd]
    exact congrArg Float32or64.f64 (recip_neg .f64 _ (sinh64Body_class x hn).1)

theorem csch32_odd_not_nan (x : F32) (hn : x.isnan = false) :
    (hyperConst csch32Body) x.neg = ((hyperConst csch32Body) x).neg := by
  have ha := abs_nonneg .f32 x hn
  unfoldHyper csch32Body
  dsimp only
  rw [abs_neg_eq .f32 x]
  by_cases hlg : FP.le hLargeX32 (FP.abs x) = true
  · simp only [hlg, Bool.not_true, Bool.false_eq_true, ite_false]
    exact copysign_neg_eq .f32 _ x
  · simp only [Bool.eq_false_iff.mpr hlg, Bool.not_false, ite_true]
    have hsinh_odd : (hyperConst sinh32Body) x.neg = ((hyperConst sinh32Body) x).neg := by
      unfoldHyper sinh32Body
      dsimp only
      rw [abs_neg_eq .f32 x]
      by_cases hsm : FP.le (FP.abs x) sinhSmallX32 = true
      · simp only [hsm, ite_true]
        have hxb := abs_le_bound_rat .f32 x sinhSmallX32 hn (by decide) hsm
        have h3r : sinhSmallX32.toRat.1.natAbs = 12582912 ∧ sinhSmallX32.toRat.2 = 4194304 := by decide
        have hrat : x.toRat.1.natAbs ≤ 3 * x.toRat.2 := by
          have := hxb.2; rw [h3r.1, h3r.2] at this; omega
        exact sinhKernel32_odd_clean x hxb.1 hrat
      · simp only [Bool.eq_false_iff.mpr hsm, Bool.false_eq_true, ite_false,
          Bool.eq_false_iff.mpr hlg]
        exact copysign_neg_eq .f32 _ x
    rw [hsinh_odd]
    exact recip_neg .f32 _ (sinh32Body_class x hn).1

theorem csch16_odd_not_nan (x : F16) (hn : x.isnan = false) :
    csch16 x.neg = (csch16 x).neg := by
  have hw := RationalRounding.convert_class .f16 .f32 x hn
  unfold csch16
  rw [conv_neg .f16 .f32 x hn, csch32_odd_not_nan (FP.conv x) hw.1,
    conv_neg .f32 .f16 _ (csch32_class (FP.conv x) hw.1).1]

end JuliaLean.Proofs.base.special.hyperbolic.Reciprocal
