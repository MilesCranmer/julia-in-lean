import JuliaLean.Proofs.base.complex.epsilon.hypot_scaling
import JuliaLean.Proofs.base.complex.epsilon.exact_float_operations

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- EpsilonNormalizePart
namespace JuliaLean.Derived.Topic10.Group1.Epsilon

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
open Scalar.ProofsBits Scalar.ProofRound EpsilonExact

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

theorem positive_lt (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (sx : F64.signbit x = false) (sy : F64.signbit y = false) :
    F64.lt x y = true ↔ F64.toBits x < F64.toBits y := by
  have hxb := (signbit_f x).mp sx
  have hyb := (signbit_f y).mp sy
  have hxn := (isnan_f x).mp (Scale.finite_not_nan x hx)
  have hyn := (isnan_f y).mp (Scale.finite_not_nan y hy)
  rw [lt_iff]
  simp only [hxn, hyn, Nat.mod_eq_of_lt hxb, Nat.mod_eq_of_lt hyb]
  simp only [not_false_eq_true, true_and]
  omega

theorem positive_le (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (sx : F64.signbit x = false) (sy : F64.signbit y = false) :
    F64.le x y = true ↔ F64.toBits x ≤ F64.toBits y := by
  have hxb := (signbit_f x).mp sx
  have hyb := (signbit_f y).mp sy
  have hxn := (isnan_f x).mp (Scale.finite_not_nan x hx)
  have hyn := (isnan_f y).mp (Scale.finite_not_nan y hy)
  rw [F64.le, Bool.or_eq_true_iff, positive_lt x y hx hy sx sy, eq_iff]
  simp only [hxn, hyn, Nat.mod_eq_of_lt hxb, Nat.mod_eq_of_lt hyb]
  simp only [not_false_eq_true, true_and]
  omega

theorem power_lt_bits (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 1023)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 1023) :
    F64.toBits (power p) < F64.toBits (power q) ↔ p < q := by
  rw [(power_bits p hp0 hp1).1, (power_bits q hq0 hq1).1]
  by_cases hs : p < -1022 <;> by_cases ht : q < -1022
  · simp only [hs, ht, ↓reduceIte, Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))]
    omega
  · have hp := Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (show (p+1074).toNat < 52 by omega)
    simp only [hs, ht, ↓reduceIte]
    omega
  · have hq := Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (show (q+1074).toNat < 52 by omega)
    simp only [hs, ht, ↓reduceIte]
    omega
  · simp only [hs, ht, ↓reduceIte]
    omega

theorem power_le_bits (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 1023)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 1023) :
    F64.toBits (power p) ≤ F64.toBits (power q) ↔ p ≤ q := by
  have hh := power_lt_bits q p hq0 hq1 hp0 hp1
  omega

theorem power_lt (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 1023)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 1023) :
    F64.lt (power p) (power q) = true ↔ p < q := by
  have hp := power_classes p hp0 hp1
  have hq := power_classes q hq0 hq1
  rw [positive_lt _ _ hp.1 hq.1 hp.2.1 hq.2.1, power_lt_bits p q hp0 hp1 hq0 hq1]

theorem power_le (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 1023)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 1023) :
    F64.le (power p) (power q) = true ↔ p ≤ q := by
  have hp := power_classes p hp0 hp1
  have hq := power_classes q hq0 hq1
  rw [positive_le _ _ hp.1 hq.1 hp.2.1 hq.2.1, power_le_bits p q hp0 hp1 hq0 hq1]

theorem fastRoot_rat : F64.toRat fastRoot = (((0x16a09e667f3bcd : Nat) : Int), 2^79) := by decide

theorem fastRoot_classes : F64.isfinite fastRoot = true ∧ F64.signbit fastRoot = false ∧
    F64.isnan fastRoot = false ∧ F64.isinf fastRoot = false := by decide

theorem fast_product (p : Int) (hp0 : -1047 ≤ p) (hp1 : p ≤ 971) :
    F64.isfinite (F64.mul (power p) fastRoot) = true ∧
    F64.signbit (F64.mul (power p) fastRoot) = false ∧
    F64.toBits (power (p-27)) ≤ F64.toBits (F64.mul (power p) fastRoot) := by
  have hp := power_classes p (by omega) (by omega)
  obtain ⟨i, j, hr, hpij⟩ := power_rat p (by omega) (by omega)
  let c : Nat := 0x16a09e667f3bcd
  let n : Nat := 2^i*c
  let d : Nat := 2^(j+79)
  have hmul : F64.mul (power p) fastRoot = F64.roundRat (n : Int) d false := by
    rw [mul_fin _ _ hp.2.2.2.1 fastRoot_classes.2.2.1 hp.2.2.2.2 fastRoot_classes.2.2.2,
      hp.2.1, fastRoot_classes.2.1, hr, fastRoot_rat]
    simp only [Prod.fst, Prod.snd, bne_self_eq_false, ← Int.natCast_mul, ← Nat.pow_add]
    rfl
  have hc : 0 < c ∧ 2^52 ≤ c ∧ c < 2^53 ∧ c.log2 = 52 := by decide
  have hn : 0 < n := Nat.mul_pos (Nat.two_pow_pos _) hc.1
  have hd : 0 < d := Nat.two_pow_pos _
  have hfloor : fl2 n d = p-27 := by
    change Fl.floorLog2Rat (2^i*c) (2^(j+79)) = p-27
    rw [SmallExact.floorLog2Rat_pow _ _ (by omega : 2^i*c ≠ 0),
      Nat.mul_comm (2^i) c, SmallExact.log2_mul_pow c i (by omega), hc.2.2.2]
    omega
  have hfloor0 : fl2 (2^(i+52)) d = p-27 := by
    change Fl.floorLog2Rat (2^(i+52)) (2^(j+79)) = p-27
    rw [SmallExact.floorLog2Rat_pow _ _ (Nat.ne_of_gt (Nat.two_pow_pos _)), Nat.log2_two_pow]
    omega
  rw [hmul]
  have hfin := (Scalar.RoundMono.round_grid (n : Int) d false (by omega) hd
    (by rw [Int.natAbs_natCast]; rw [hfloor]; omega)
    (by rw [Int.natAbs_natCast, hfloor]; omega)).1
  have hsign : F64.signbit (F64.roundRat (n : Int) d false) = false := by
    have h := (floatCheckRoundRatClass (n : Int) d false (by omega)).2
    simpa only [ite_eq_right (show (n : Int) ≠ 0 by omega), decide_eq_false_iff_not.mpr (show ¬(n : Int)<0 by omega)] using h
  refine ⟨hfin, hsign, ?_⟩
  have hpow : 2^(i+52) ≤ n := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left (2^i) hc.2.1
  have horder := Scalar.RoundMono.round_magnitude_monotone ((2^(i+52) : Nat) : Int) (n : Int)
    d d false false (by have hh := Nat.two_pow_pos (i+52); omega) (by omega) hd hd
    (by rw [Int.natAbs_natCast, hfloor0]; omega) (by rw [Int.natAbs_natCast, hfloor0]; omega)
    (by rw [Int.natAbs_natCast, hfloor]; omega) (by rw [Int.natAbs_natCast, hfloor]; omega)
    (by simp only [Int.natAbs_natCast]; exact Nat.mul_le_mul_right d hpow)
  have hlo := power_classes (p-27) (by omega) (by omega)
  have hround : F64.roundRat ((2^(i+52) : Nat) : Int) d false = power (p-27) :=
    round_power (i+52) (j+79) (p-27) (by omega) (by omega) (by omega) false
  rw [hround, Nat.mod_eq_of_lt ((signbit_f _).mp hlo.2.1),
    Nat.mod_eq_of_lt ((signbit_f _).mp hsign)] at horder
  exact horder

theorem failed_fast_gap (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 971)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 971)
    (hfail : F64.le (power q) (F64.mul (power p) fastRoot) = false) : p-q ≤ 26 := by
  by_cases hg : p-q ≤ 26
  · exact hg
  · have hb := fast_product p (by omega) hp1
    have hq := power_classes q hq0 (by omega)
    have hbits := (power_le_bits q (p-27) hq0 (by omega) (by omega) (by omega)).mpr (by omega)
    have hs := (positive_le _ _ hq.1 hb.1 hq.2.1 hb.2.1).mpr (Nat.le_trans hbits hb.2.2)
    rw [hfail] at hs
    contradiction

theorem minRoot_source : F64.sqrt F64.floatmin = .ok (power (-511)) := by decide

theorem hypotScale_source : F64.mul Fl64.eps (power (-511)) = power (-563) := by decide

theorem scaleInverse_source : F64.div F64.one (power (-563)) = power 563 := by decide

theorem one_power : F64.one = power 0 := by decide

theorem hiRoot_power_test (p : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 971) :
    F64.lt floatCheckHi (power p) = true ↔ 512 ≤ p := by
  have hp := power_classes p hp0 (by omega)
  have hf : F64.isfinite floatCheckHi = true := by decide
  have hs : F64.signbit floatCheckHi = false := by decide
  rw [positive_lt _ _ hf hp.1 hs hp.2.1, (power_bits p hp0 (by omega)).1]
  have hh : F64.toBits floatCheckHi = 0x5fe6a09e667f3bcc := by decide
  rw [hh]
  by_cases hl : p < -1022
  · have hpow := Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat))
      (show (p+1074).toNat < 52 by omega)
    simp only [hl, ↓reduceIte]
    omega
  · simp only [hl, ↓reduceIte]
    omega

theorem scaled_power (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 971)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 971) (horder : q ≤ p) (hgap : p-q ≤ 26) :
    ∃ a t : Int, -511 ≤ a ∧ a ≤ 511 ∧ -511 ≤ a-(p-q) ∧ a+t=p ∧
      (t = 0 ∨ t = 563 ∨ t = -563) ∧
      scaled (power p) (power q) = tail (power a) (power (a-(p-q))) (power t) := by
  unfold scaled
  rw [minRoot_source, floatCheckSqrtHi]
  dsimp only [Bind.bind, Pure.pure, Except.bind, Except.pure]
  rw [hypotScale_source]
  by_cases hbig : 512 ≤ p
  · have ht := (hiRoot_power_test p hp0 hp1).mpr hbig
    simp only [ht, ↓reduceIte, Prod.fst, Prod.snd]
    have hx := power_mul p (-563) hp0 (by omega) (by decide) (by decide) (by omega) (by omega)
    have hy := power_mul q (-563) hq0 (by omega) (by decide) (by decide) (by omega) (by omega)
    rw [hx, hy, scaleInverse_source]
    refine ⟨p-563, 563, by omega, by omega, by omega, by omega, Or.inr (Or.inl rfl), ?_⟩
    congr 2 <;> omega
  · have ht : F64.lt floatCheckHi (power p) = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      exact hbig ((hiRoot_power_test p hp0 hp1).mp hh)
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hsmall : q < -511
    · have hm := (power_lt q (-511) hq0 (by omega) (by decide) (by decide)).mpr hsmall
      simp only [hm, ↓reduceIte, Prod.fst, Prod.snd]
      have hx := power_div p (-563) hp0 (by omega) (by decide) (by decide) (by omega) (by omega)
      have hy := power_div q (-563) hq0 (by omega) (by decide) (by decide) (by omega) (by omega)
      rw [hx, hy]
      refine ⟨p+563, -563, by omega, by omega, by omega, by omega, Or.inr (Or.inr rfl), ?_⟩
      congr 2 <;> omega
    · have hm : F64.lt (power q) (power (-511)) = false := by
        apply Bool.eq_false_iff.mpr
        intro hh
        exact hsmall ((power_lt q (-511) hq0 (by omega) (by decide) (by decide)).mp hh)
      simp only [hm, Bool.false_eq_true, ↓reduceIte, Prod.fst, Prod.snd]
      rw [one_power]
      refine ⟨p, 0, by omega, by omega, by omega, by omega, Or.inl rfl, ?_⟩
      congr 2 <;> omega

theorem hypot_power_ordered (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 971)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 971) (horder : q ≤ p) :
    Fl64.hypot (power p) (power q) =
      if F64.le (power q) (F64.mul (power p) fastRoot) then .ok (power p)
      else scaled (power p) (power q) := by
  have hp := power_classes p hp0 (by omega)
  have hq := power_classes q hq0 (by omega)
  have hlt : F64.lt (power p) (power q) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have hh' := (power_lt p q hp0 (by omega) hq0 (by omega)).mp hh
    omega
  rw [hypot_form, power_abs p hp0 (by omega), power_abs q hq0 (by omega),
    div_one _ hp.1, div_one _ hq.1]
  simp only [prepared, hp.2.2.2.2, hq.2.2.2.2, Bool.false_or, Bool.false_eq_true,
    hlt, ite_false, ordered, fastRoot_source, Bind.bind, Pure.pure, Except.bind, Except.pure]

theorem hypot_power_swap (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 971)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 971) (horder : p < q) :
    Fl64.hypot (power p) (power q) = Fl64.hypot (power q) (power p) := by
  have hp := power_classes p hp0 (by omega)
  have hq := power_classes q hq0 (by omega)
  have hlt := (power_lt p q hp0 (by omega) hq0 (by omega)).mpr horder
  rw [hypot_power_ordered q p hq0 hq1 hp0 hp1 (by omega), hypot_form,
    power_abs p hp0 (by omega), power_abs q hq0 (by omega), div_one _ hp.1, div_one _ hq.1]
  simp only [prepared, hp.2.2.2.2, hq.2.2.2.2, Bool.false_or, Bool.false_eq_true,
    hlt, ite_false, ite_true, ordered, fastRoot_source, Bind.bind, Pure.pure, Except.bind, Except.pure]

def rat (x : F64) : Int × Int := ((F64.toRat x).1, ((F64.toRat x).2 : Int))

def bounds (x y r : F64) : Prop :=
  F64.isfinite r = true ∧ F64.signbit r = false ∧
  RatLessEqual (rat x) (rat r) ∧ RatLessEqual (rat y) (rat r) ∧
  RatLessEqual (rat r) (RatSum (rat x) (rat y))

theorem rat_den_pos (x : F64) (hx : F64.isfinite x = true) : 0 < (rat x).2 :=
  Int.natCast_pos.mpr (toRat_den_pos x hx)

theorem rat_positive_order (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (sx : F64.signbit x = false) (sy : F64.signbit y = false) :
    RatLessEqual (rat x) (rat y) ↔ F64.toBits x ≤ F64.toBits y := by
  change (F64.toRat x).1*((F64.toRat y).2 : Int) ≤
    (F64.toRat y).1*((F64.toRat x).2 : Int) ↔ _
  rw [key64_order x y hx hy, key64_code_order]
  simp only [code64, sx, sy, Bool.false_eq_true, ↓reduceIte,
    Nat.mod_eq_of_lt ((signbit_f _).mp sx), Nat.mod_eq_of_lt ((signbit_f _).mp sy)]
  omega

theorem rat_sum_comm (a b : Int × Int) : RatSum a b = RatSum b a := by
  simp only [RatSum, Int.add_comm, Int.mul_comm]

theorem bounds_swap (x y r : F64) (h : bounds x y r) : bounds y x r := by
  rcases h with ⟨hf, hs, hx, hy, hz⟩
  exact ⟨hf, hs, hy, hx, by rw [rat_sum_comm]; exact hz⟩

theorem rat_le_self_sum (a b : Int × Int) (hb : 0 ≤ b.1) (ha : 0 ≤ a.2) :
    RatLessEqual a (RatSum a b) := by
  change a.1*(a.2*b.2) ≤ (a.1*b.2+b.1*a.2)*a.2
  rw [Int.add_mul, Int.mul_right_comm a.1 b.2 a.2, Int.mul_assoc a.1 a.2 b.2]
  exact Int.le_add_of_nonneg_right (Int.mul_nonneg (Int.mul_nonneg hb ha) ha)

theorem fast_bounds (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 971)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 971) (horder : q ≤ p) :
    bounds (power p) (power q) (power p) := by
  have hp := power_classes p hp0 (by omega)
  have hq := power_classes q hq0 (by omega)
  refine ⟨hp.1, hp.2.1, Int.le_refl _, ?_, ?_⟩
  · exact (rat_positive_order _ _ hq.1 hp.1 hq.2.1 hp.2.1).mpr
      ((power_le_bits q p hq0 (by omega) hp0 (by omega)).mpr horder)
  · apply rat_le_self_sum
    · obtain ⟨i, j, hr, _⟩ := power_rat q hq0 (by omega)
      change 0 ≤ (F64.toRat (power q)).1
      rw [hr]
      exact Int.natCast_nonneg _
    · exact Int.le_of_lt (rat_den_pos _ hp.1)

end JuliaLean.Derived.Topic10.Group1.Epsilon

end
