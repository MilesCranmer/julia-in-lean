import JuliaLean.Proofs.base.complex.epsilon.square_root
import JuliaLean.Proofs.base.complex.epsilon.hypot_normalization
import JuliaLean.Proofs.base.complex.epsilon.component_spacing

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- EpsilonAssemblePart
namespace JuliaLean.Derived.Topic10.Group1.Epsilon

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
open Scalar.ProofsBits Scalar.ProofRound EpsilonExact

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

def ratEquiv (a b : Int × Int) : Prop := a.1*b.2 = b.1*a.2

theorem rat_equiv_left (a b c : Int × Int) (ha : 0 < a.2) (hb : 0 < b.2)
    (hab : ratEquiv a b) : RatLessEqual a c ↔ RatLessEqual b c := by
  have hl : (a.1*c.2)*b.2 = (b.1*c.2)*a.2 := by
    rw [Int.mul_right_comm, show a.1*b.2 = b.1*a.2 from hab, Int.mul_right_comm]
  have hr : (c.1*a.2)*b.2 = (c.1*b.2)*a.2 := Int.mul_right_comm _ _ _
  change a.1*c.2 ≤ c.1*a.2 ↔ b.1*c.2 ≤ c.1*b.2
  calc
    a.1*c.2 ≤ c.1*a.2 ↔ (a.1*c.2)*b.2 ≤ (c.1*a.2)*b.2 := (int_le_cancel_positive hb).symm
    _ ↔ (b.1*c.2)*a.2 ≤ (c.1*b.2)*a.2 := by rw [hl, hr]
    _ ↔ b.1*c.2 ≤ c.1*b.2 := int_le_cancel_positive ha

theorem rat_equiv_right (a b c : Int × Int) (ha : 0 < a.2) (hb : 0 < b.2)
    (hab : ratEquiv a b) : RatLessEqual c a ↔ RatLessEqual c b := by
  have hl : (c.1*a.2)*b.2 = (c.1*b.2)*a.2 := Int.mul_right_comm _ _ _
  have hr : (a.1*c.2)*b.2 = (b.1*c.2)*a.2 := by
    rw [Int.mul_right_comm, show a.1*b.2 = b.1*a.2 from hab, Int.mul_right_comm]
  change c.1*a.2 ≤ a.1*c.2 ↔ c.1*b.2 ≤ b.1*c.2
  calc
    c.1*a.2 ≤ a.1*c.2 ↔ (c.1*a.2)*b.2 ≤ (a.1*c.2)*b.2 := (int_le_cancel_positive hb).symm
    _ ↔ (c.1*b.2)*a.2 ≤ (b.1*c.2)*a.2 := by rw [hl, hr]
    _ ↔ c.1*b.2 ≤ b.1*c.2 := int_le_cancel_positive ha

theorem rat_equiv_sum (a b c d : Int × Int) (hac : ratEquiv a c) (hbd : ratEquiv b d) :
    ratEquiv (RatSum a b) (RatSum c d) := by
  change (a.1*b.2+b.1*a.2)*(c.2*d.2) = (c.1*d.2+d.1*c.2)*(a.2*b.2)
  rw [Int.add_mul, Int.add_mul]
  congr 1
  · calc
      (a.1*b.2)*(c.2*d.2) = (a.1*c.2)*(b.2*d.2) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (c.1*a.2)*(b.2*d.2) := by rw [show a.1*c.2=c.1*a.2 from hac]
      _ = (c.1*d.2)*(a.2*b.2) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · calc
      (b.1*a.2)*(c.2*d.2) = (b.1*d.2)*(a.2*c.2) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (d.1*b.2)*(a.2*c.2) := by rw [show b.1*d.2=d.1*b.2 from hbd]
      _ = (d.1*c.2)*(a.2*b.2) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem spacing_den_pos (x : F64) : 0 < (Spacing64 x).2 := by
  let e : Nat := F64.toBits x / 2^52 % 2048
  let u : Int := if e = 0 then -1074 else (e : Int)-1075
  change 0 < (if u ≥ 0 then (((2^u.toNat : Nat) : Int), (1 : Int))
    else ((1 : Int), ((2^(-u).toNat : Nat) : Int))).2
  split
  · exact Int.zero_lt_one
  · exact Int.natCast_pos.mpr (Nat.two_pow_pos _)

theorem epsilon_bounds_transport (x y r : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (hb : bounds (F64.eps x) (F64.eps y) r) :
    F64.isfinite r = true ∧ F64.signbit r = false ∧
      RatLessEqual (Spacing64 x) (rat r) ∧ RatLessEqual (Spacing64 y) (rat r) ∧
      RatLessEqual (rat r) (RatSum (Spacing64 x) (Spacing64 y)) := by
  have hxs := floatCheckEpsilonFiniteSpacing x hx
  have hys := floatCheckEpsilonFiniteSpacing y hy
  have hxe : ratEquiv (rat (F64.eps x)) (Spacing64 x) := hxs.2.2
  have hye : ratEquiv (rat (F64.eps y)) (Spacing64 y) := hys.2.2
  have hxd := rat_den_pos _ hxs.1
  have hyd := rat_den_pos _ hys.1
  have hxsD := spacing_den_pos x
  have hysD := spacing_den_pos y
  rcases hb with ⟨hf, hs, hrx, hry, hrs⟩
  refine ⟨hf, hs,
    (rat_equiv_left _ _ _ hxd hxsD hxe).mp hrx,
    (rat_equiv_left _ _ _ hyd hysD hye).mp hry, ?_⟩
  exact (rat_equiv_right _ _ _ (Int.mul_pos hxd hyd) (Int.mul_pos hxsD hysD)
    (rat_equiv_sum _ _ _ _ hxe hye)).mp hrs

def TailProperty : Prop :=
  ∀ a t : Int, ∀ d : Nat,
    -511 ≤ a → a ≤ 511 → d ≤ 26 → -511 ≤ a-d →
    -1074 ≤ a+t → a+t ≤ 971 → -1074 ≤ a+t-d →
    (t = 0 ∨ t = 563 ∨ t = -563) →
    ∃ r : F64, tail (power a) (power (a-d)) (power t) = .ok r ∧
      bounds (power (a+t)) (power (a+t-d)) r

theorem hypot_bounds_ordered (htail : TailProperty) (p q : Int)
    (hp0 : -1074 ≤ p) (hp1 : p ≤ 971) (hq0 : -1074 ≤ q) (hq1 : q ≤ 971)
    (horder : q ≤ p) :
    ∃ r : F64, Fl64.hypot (power p) (power q) = .ok r ∧ bounds (power p) (power q) r := by
  rw [hypot_power_ordered p q hp0 hp1 hq0 hq1 horder]
  cases hfast : F64.le (power q) (F64.mul (power p) fastRoot) with
  | true =>
      simp only [↓reduceIte]
      exact ⟨power p, rfl, fast_bounds p q hp0 hp1 hq0 hq1 horder⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hg := failed_fast_gap p q hp0 hp1 hq0 hq1 hfast
      obtain ⟨a, t, ha0, ha1, haq, hat, ht, heval⟩ := scaled_power p q hp0 hp1 hq0 hq1 horder hg
      let d : Nat := (p-q).toNat
      have hdEq : p-q = (d : Int) := by dsimp only [d]; omega
      have hd : d ≤ 26 := by omega
      rw [hdEq] at haq heval
      obtain ⟨r, hr, hb⟩ := htail a t d ha0 ha1 hd haq (by omega) (by omega) (by omega) ht
      refine ⟨r, heval.trans hr, ?_⟩
      have hqeq : p-d = q := by omega
      simpa only [hat, hqeq] using hb

theorem hypot_power_bounds (htail : TailProperty) (p q : Int)
    (hp0 : -1074 ≤ p) (hp1 : p ≤ 971) (hq0 : -1074 ≤ q) (hq1 : q ≤ 971) :
    ∃ r : F64, Fl64.hypot (power p) (power q) = .ok r ∧ bounds (power p) (power q) r := by
  by_cases horder : q ≤ p
  · exact hypot_bounds_ordered htail p q hp0 hp1 hq0 hq1 horder
  · rw [hypot_power_swap p q hp0 hp1 hq0 hq1 (by omega)]
    obtain ⟨r, hr, hb⟩ := hypot_bounds_ordered htail q p hq0 hq1 hp0 hp1 (by omega)
    exact ⟨r, hr, bounds_swap _ _ _ hb⟩

theorem epsilon_finite_bounds (htail : TailProperty) (x y : F64)
    (hx : F64.isfinite x = true) (hy : F64.isfinite y = true) :
    ∃ r : F64, Fl64.hypot (F64.eps x) (F64.eps y) = .ok r ∧
      bounds (F64.eps x) (F64.eps y) r := by
  let p : Int := ((F64.exponentField x-1 : Nat) : Int)-1074
  let q : Int := ((F64.exponentField y-1 : Nat) : Int)-1074
  have hxp : -1074 ≤ p ∧ p ≤ 971 ∧ F64.eps x = power p := floatCheckEpsilonPowerForm x hx
  have hyp : -1074 ≤ q ∧ q ≤ 971 ∧ F64.eps y = power q := floatCheckEpsilonPowerForm y hy
  rw [hxp.2.2, hyp.2.2]
  exact hypot_power_bounds htail p q hxp.1 hxp.2.1 hyp.1 hyp.2.1

theorem complex_epsilon_of_tail (htail : TailProperty) : ComplexEpsilon := by
  constructor
  · intro z
    by_cases hf : F64.isfinite z.re = true ∧ F64.isfinite z.im = true
    · obtain ⟨r, hr, hb⟩ := epsilon_finite_bounds htail z.re z.im hf.1 hf.2
      have he : epsilonComplexF64 z = .ok r := hr
      rw [he]
      refine ⟨fun _ => epsilon_bounds_transport z.re z.im r hf.1 hf.2 hb, ?_⟩
      intro hn
      rcases hn with hn | hn
      · rw [hf.1] at hn
        contradiction
      · rw [hf.2] at hn
        contradiction
    · have hn : F64.isfinite z.re = false ∨ F64.isfinite z.im = false := by
        by_cases hr : F64.isfinite z.re = true
        · exact Or.inr (Bool.eq_false_iff.mpr (fun hi => hf ⟨hr, hi⟩))
        · exact Or.inl (Bool.eq_false_iff.mpr hr)
      obtain ⟨r, hr, hnan⟩ := floatCheckEpsilonComplexNonfinite z hn
      rw [hr]
      exact ⟨fun h => False.elim (hf h), fun _ => hnan⟩
  · exact floatCheckEpsilonType

end JuliaLean.Derived.Topic10.Group1.Epsilon

-- EpsilonBoundsPart
namespace JuliaLean.Derived.Topic10.Group1.EpsilonBounds
open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex.Models1Group19
open JuliaLean.Derived.Topic10.Group1
open Scalar.ProofsBits Scalar.ProofRound
open EpsilonExact EpsilonSqrt
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

theorem round_cross (n m : Int) (i j : Nat) (s : Bool)
    (h : n*((2^j : Nat) : Int) = m*((2^i : Nat) : Int)) :
    F64.roundRat n (2^i) s = F64.roundRat m (2^j) s := by
  rw [← Epsilon.round_scale n (2^i) j s (Nat.ne_of_gt (Nat.two_pow_pos _)), h,
    Nat.mul_comm (2^i) (2^j),
    Epsilon.round_scale m (2^j) i s (Nat.ne_of_gt (Nat.two_pow_pos _))]

theorem log_mantissa (m : Nat) (hlo : 2^52 ≤ m) (hhi : m < 2^53) : m.log2 = 52 := by
  have hn : m ≠ 0 := by omega
  have hh := (Nat.log2_lt hn).mpr hhi
  have hl : ¬ m.log2 < 52 := by
    intro h
    exact (Nat.not_lt_of_ge hlo) ((Nat.log2_lt hn).mp h)
  omega

theorem log_mantissa_le (m : Nat) (hlo : 2^52 ≤ m) (hhi : m ≤ 2^53) :
    52 ≤ m.log2 ∧ m.log2 ≤ 53 := by
  have hn : m ≠ 0 := by omega
  have hh := (Nat.log2_lt hn).mpr (show m < 2^54 by omega)
  have hl : ¬ m.log2 < 52 := by
    intro h
    exact (Nat.not_lt_of_ge hlo) ((Nat.log2_lt hn).mp h)
  omega

theorem normal_rat (p : Int) (m : Nat) (hp0 : -511 ≤ p) (hp1 : p ≤ 511)
    (hm0 : 2^52 ≤ m) (hm1 : m < 2^53) :
    let h := F64.ofBits ((p+1023).toNat*2^52+(m-2^52))
    F64.isfinite h = true ∧ F64.signbit h = false ∧
      ∃ i j : Nat, F64.toRat h = (((m*2^i : Nat) : Int),2^j) ∧
        (i : Int)-(j : Int) = p-52 := by
  dsimp only
  let e := (p+1023).toNat
  let x := F64.ofBits (e*2^52+(m-2^52))
  have he1 : 1 ≤ e := by dsimp only [e]; omega
  have he2 : e ≤ 2046 := by dsimp only [e]; omega
  have heI : (e : Int) = p+1023 := by dsimp only [e]; omega
  have hb : F64.toBits x = e*2^52+(m-2^52) := by
    change F64.toBits (F64.ofBits _) = _
    rw [tb_ofBits, Nat.mod_eq_of_lt (by omega)]
  have hE : F64.toBits x / 2^52 % 2048 = e := by rw [hb]; omega
  have hM : F64.toBits x % 2^52+2^52 = m := by rw [hb]; omega
  have hs : F64.signbit x = false := by rw [signbit_f, hb]; omega
  have hf : F64.isfinite x = true := by
    simp only [F64.isfinite, F64.exponentField, hE, bne_iff_ne]; omega
  refine ⟨hf, hs, ?_⟩
  by_cases hsmall : e ≤ 1074
  · refine ⟨0,1075-e,?_,by omega⟩
    change F64.toRat x = _
    rw [toRat_norm x (by rw [hE]; exact he1) (by rw [hE]; exact hsmall), hM, hE, hs]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
  · refine ⟨e-1075,0,?_,by omega⟩
    change F64.toRat x = _
    rw [toRat_big x (by rw [hE]; omega) (by rw [hE]; omega), hM, hE, hs]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Nat.pow_zero]

theorem product_normal_power (a t : Int) (m : Nat) (ha0 : -511 ≤ a) (ha1 : a ≤ 511)
    (ht0 : -1074 ≤ t) (ht1 : t ≤ 1023) (hm0 : 2^52 ≤ m) (hm1 : m < 2^53) :
    ∃ i j : Nat, (i : Int)-(j : Int) = a+t-52 ∧
      F64.mul (F64.ofBits ((a+1023).toNat*2^52+(m-2^52))) (power t) =
        F64.roundRat ((m*2^i : Nat) : Int) (2^j) false := by
  obtain ⟨hf, hs, i, j, hr, he⟩ := normal_rat a m ha0 ha1 hm0 hm1
  obtain ⟨tf, ts, tz, tn, ti⟩ := power_classes t ht0 ht1
  obtain ⟨u,v, tr,te⟩ := power_rat t ht0 ht1
  refine ⟨i+u,j+v,by omega,?_⟩
  rw [mul_fin _ _ (Scalar.ProofMisc.finite_not_nan _ hf) tn
    (Scalar.ProofMisc.finite_not_inf _ hf) ti, hr, tr, hs, ts]
  simp only [Prod.fst, Prod.snd, bne_self_eq_false]
  rw [← Int.natCast_mul, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]

theorem bits_rat_le (x y : F64) (hxf : F64.isfinite x = true) (hyf : F64.isfinite y = true)
    (hxs : F64.signbit x = false) (hys : F64.signbit y = false)
    (hb : F64.toBits x % 2^63 ≤ F64.toBits y % 2^63) :
    RatLessEqual (Epsilon.rat x) (Epsilon.rat y) := by
  apply (key64_order x y hxf hyf).mpr
  apply (key64_code_order x y).mpr
  simp only [code64, hxs, hys, Bool.false_eq_true, ↓reduceIte]
  exact Int.ofNat_le.mpr hb

theorem round_mantissa_classes (p : Int) (m i j : Nat)
    (hp0 : -1074 ≤ p) (hp1 : p ≤ 971) (hm0 : 2^52 ≤ m) (hm1 : m ≤ 2^53)
    (he : (i : Int)-(j : Int) = p-52) :
    let r := F64.roundRat ((m*2^i : Nat) : Int) (2^j) false
    F64.isfinite r = true ∧ F64.signbit r = false := by
  dsimp only
  have hmpos : 0 < m := by omega
  have hnpos : 0 < m*2^i := Nat.mul_pos hmpos (Nat.two_pow_pos _)
  have hl := log_mantissa_le m hm0 hm1
  have hf : fl2 (((m*2^i : Nat) : Int)).natAbs (2^j) = ((m.log2+i : Nat) : Int)-(j : Int) := by
    rw [Int.natAbs_natCast, fl2_pow m i j hmpos]
  have hgrid := Scalar.RoundMono.round_grid ((m*2^i : Nat) : Int) (2^j) false
    (by omega) (Nat.two_pow_pos _) (by rw [hf]; omega) (by rw [hf]; omega)
  refine ⟨hgrid.1, ?_⟩
  have hs := (floatCheckRoundRatClass ((m*2^i : Nat) : Int) (2^j) false
    (Nat.ne_of_gt (Nat.two_pow_pos _))).2
  rw [ite_f (by omega), decide_eq_false (by omega)] at hs
  exact hs

theorem round_mantissa_order (p : Int) (m n i j : Nat)
    (hp0 : -1074 ≤ p) (hp1 : p ≤ 971)
    (hm0 : 2^52 ≤ m) (hm1 : m ≤ 2^53) (hn0 : 2^52 ≤ n) (hn1 : n ≤ 2^53)
    (he : (i : Int)-(j : Int) = p-52) (hmn : m ≤ n) :
    RatLessEqual (Epsilon.rat (F64.roundRat ((m*2^i : Nat) : Int) (2^j) false))
      (Epsilon.rat (F64.roundRat ((n*2^i : Nat) : Int) (2^j) false)) := by
  have hcM := round_mantissa_classes p m i j hp0 hp1 hm0 hm1 he
  have hcN := round_mantissa_classes p n i j hp0 hp1 hn0 hn1 he
  apply bits_rat_le _ _ hcM.1 hcN.1 hcM.2 hcN.2
  have hlM := log_mantissa_le m hm0 hm1
  have hlN := log_mantissa_le n hn0 hn1
  have hfM : fl2 (((m*2^i : Nat) : Int)).natAbs (2^j) = ((m.log2+i : Nat) : Int)-(j : Int) := by
    rw [Int.natAbs_natCast, fl2_pow m i j (by omega)]
  have hfN : fl2 (((n*2^i : Nat) : Int)).natAbs (2^j) = ((n.log2+i : Nat) : Int)-(j : Int) := by
    rw [Int.natAbs_natCast, fl2_pow n i j (by omega)]
  apply Scalar.RoundMono.round_magnitude_monotone _ _ _ _ _ _
  · have := Nat.mul_pos (show 0 < m by omega) (Nat.two_pow_pos i); omega
  · have := Nat.mul_pos (show 0 < n by omega) (Nat.two_pow_pos i); omega
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _
  · rw [hfM]; omega
  · rw [hfM]; omega
  · rw [hfN]; omega
  · rw [hfN]; omega
  · simp only [Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmn)

theorem mul_one (x : F64) (hx : F64.isfinite x = true) : F64.mul x F64.one = x := by
  rw [mul_fin x F64.one (Scalar.ProofMisc.finite_not_nan x hx) (by decide)
    (Scalar.ProofMisc.finite_not_inf x hx) (by decide)]
  change F64.roundRat ((F64.toRat x).1*((2^52 : Nat) : Int))
    ((F64.toRat x).2*2^52) (F64.signbit x != false) = x
  have hs : (F64.signbit x != false) = F64.signbit x := by cases F64.signbit x <;> rfl
  rw [hs, Epsilon.round_scale _ _ _ _ (Nat.ne_of_gt (toRat_den_pos x hx)), roundRat_toRat x hx]

theorem rat_trans (a b c : Int × Int) (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hab : RatLessEqual a b) (hbc : RatLessEqual b c) : RatLessEqual a c := by
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  change (a.1*b.2)*c.2 ≤ (b.1*a.2)*c.2 at h1
  change (b.1*c.2)*a.2 ≤ (c.1*b.2)*a.2 at h2
  have h : (a.1*c.2)*b.2 ≤ (c.1*a.2)*b.2 := by
    calc
      (a.1*c.2)*b.2 = (a.1*b.2)*c.2 := Int.mul_right_comm _ _ _
      _ ≤ (b.1*a.2)*c.2 := h1
      _ = (b.1*c.2)*a.2 := Int.mul_right_comm _ _ _
      _ ≤ (c.1*b.2)*a.2 := h2
      _ = (c.1*a.2)*b.2 := Int.mul_right_comm _ _ _
  exact (int_le_cancel_positive hb).mp h

theorem lower_round (p : Int) (i j : Nat) (hp0 : -1074 ≤ p) (hp1 : p ≤ 971)
    (he : (i : Int)-(j : Int) = p-52) :
    F64.roundRat (((2^52*2^i : Nat)) : Int) (2^j) false = power p := by
  rw [← Nat.pow_add]
  exact round_power (52+i) j p (by omega) hp0 (by omega) false

theorem lower_bound (p : Int) (d i j : Nat) (hp0 : -1074 ≤ p) (hp1 : p ≤ 971)
    (hq0 : -1074 ≤ p-(d : Int)) (hd : d ≤ 26)
    (he : (i : Int)-(j : Int) = p-52) :
    let r := F64.roundRat ((coefficient d*2^i : Nat) : Int) (2^j) false
    F64.isfinite r = true ∧ F64.signbit r = false ∧
      RatLessEqual (Epsilon.rat (power p)) (Epsilon.rat r) ∧
      RatLessEqual (Epsilon.rat (power (p-(d : Int)))) (Epsilon.rat r) := by
  dsimp only
  have hm := coefficient_bounds d hd
  have hc := round_mantissa_classes p (coefficient d) i j hp0 hp1 hm.1 (by omega) he
  have hl := round_mantissa_order p (2^52) (coefficient d) i j hp0 hp1
    (by decide) (by decide) hm.1 (by omega) he hm.1
  rw [lower_round p i j hp0 hp1 he] at hl
  refine ⟨hc.1,hc.2,hl,?_⟩
  have hp := power_classes p hp0 (by omega)
  have hq := power_classes (p-(d : Int)) hq0 (by omega)
  have hqp : RatLessEqual (Epsilon.rat (power (p-(d : Int)))) (Epsilon.rat (power p)) := by
    apply (Epsilon.rat_positive_order _ _ hq.1 hp.1 hq.2.1 hp.2.1).mpr
    exact (Epsilon.power_le_bits _ _ hq0 (by omega) hp0 (by omega)).mpr (by omega)
  exact rat_trans _ _ _ (Epsilon.rat_den_pos _ hq.1) (Epsilon.rat_den_pos _ hp.1)
    (Epsilon.rat_den_pos _ hc.1) hqp hl

theorem upper_bound (p : Int) (d i j : Nat) (hp0 : -1074 ≤ p) (hp1 : p ≤ 971)
    (hd : d ≤ 26) (he : (i : Int)-(j : Int) = p-52) :
    RatLessEqual
      (Epsilon.rat (F64.roundRat ((coefficient d*2^i : Nat) : Int) (2^j) false))
      (Epsilon.rat (F64.roundRat (((2^52+2^(52-d))*2^i : Nat) : Int) (2^j) false)) := by
  have hm := coefficient_bounds d hd
  have hpow : (2 : Nat)^(52-d) ≤ 2^52 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos := Nat.zero_le ((2 : Nat)^(52-d))
  exact round_mantissa_order p (coefficient d) (2^52+2^(52-d)) i j hp0 hp1
    hm.1 (by omega) (by omega) (by omega) he hm.2.2

theorem tail_raw (a t : Int) (d : Nat) (ha0 : -511 ≤ a) (ha1 : a ≤ 511)
    (ht0 : -1074 ≤ t) (ht1 : t ≤ 1023) (hd : d ≤ 26)
    (hp0 : -1074 ≤ a+t) (hp1 : a+t ≤ 971)
    (hcorr : Epsilon.correction (power a) (power (a-(d : Int)))
      (F64.ofBits ((a+1023).toNat*2^52+(coefficient d-2^52))) =
      F64.ofBits ((a+1023).toNat*2^52+(coefficient d-2^52))) :
    ∃ i j : Nat, (i : Int)-(j : Int) = a+t-52 ∧
      Epsilon.tail (power a) (power (a-(d : Int))) (power t) =
        .ok (F64.roundRat ((coefficient d*2^i : Nat) : Int) (2^j) false) := by
  have hcoef := coefficient_bounds d hd
  obtain ⟨i,j,he,hprod⟩ := product_normal_power a t (coefficient d) ha0 ha1 ht0 ht1 hcoef.1 hcoef.2.1
  refine ⟨i,j,he,?_⟩
  have hsq : F64.muladd (power a) (power a)
      (F64.mul (power (a-(d : Int))) (power (a-(d : Int)))) = sumBits a d :=
    power_square_sum a d ha0 ha1 hd
  unfold Epsilon.tail
  rw [hsq, sqrt_sum a d ha0 ha1 hd]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hcorr, hprod, mul_one _ (round_mantissa_classes (a+t) (coefficient d) i j hp0 hp1
    hcoef.1 (by omega) he).1]

end JuliaLean.Derived.Topic10.Group1.EpsilonBounds

-- EpsilonPowerSumPart
namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex.Models1Group19
open Scalar.ProofsBits
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

theorem floatCheckEpsilonGridExact (c K : Nat) (hc0 : 0 < c) (hc1 : c < 2^53)
    (hbound : c.log2+K ≤ 2046) :
    let n := c*2^K
    let r := F64.roundRat (n : Int) (2^1074) false
    F64.isfinite r = true ∧ F64.signbit r = false ∧
      (F64.toRat r).1 * ((2^1074 : Nat) : Int) = (n : Int) * ((F64.toRat r).2 : Int) := by
  let n := c*2^K
  let z : Fl double := Fl.roundRat (n : Int) (2^1074) false
  have hn : 0 < n := Nat.mul_pos hc0 (Nat.two_pow_pos K)
  have hlog : Fl.floorLog2Rat (n : Int).natAbs (2^1074) = ((c.log2+K : Nat) : Int)-1074 := by
    rw [Int.natAbs_natCast, SmallExact.floorLog2Rat_pow _ _ (by omega)]
    rw [SmallExact.log2_mul_pow c K (by omega)]
    omega
  have hconv : Fl.toF64 z = F64.roundRat (n : Int) (2^1074) false :=
    floatCheckFlToF64RoundRat _ _ _ (by rw [hlog]; omega)
  have hsign : F64.signbit (F64.roundRat (n : Int) (2^1074) false) = false := by
    have hh := (floatCheckRoundRatClass (n : Int) (2^1074) false (by decide)).2
    have hn0 : (n : Int) ≠ 0 := by omega
    have hnn : ¬ (n : Int) < 0 := by omega
    simpa only [ite_eq_right hn0, decide_eq_false_iff_not.mpr hnn] using hh
  have hresult : F64.isfinite (F64.roundRat (n : Int) (2^1074) false) = true ∧
      (F64.toRat (F64.roundRat (n : Int) (2^1074) false)).1 * ((2^1074 : Nat) : Int) =
        (n : Int) * ((F64.toRat (F64.roundRat (n : Int) (2^1074) false)).2 : Int) := by
    by_cases hnorm : 52 ≤ c.log2+K
    · have hr := SmallExact.roundRat_normal_value SmallExact.good_double (n : Int) c K 1074 false
        (by exact Int.natAbs_natCast n) (by omega) hc1 (by change 1075 ≤ c.log2+K+1023; omega)
        (by change c.log2+K+1023 < 1074+2047; omega)
      rw [← hconv, (floatCheckFlToF64Classes z).1, floatCheckFlToF64Rat]
      exact hr
    · have hsmall : n < 2^52 := by
        apply (Nat.log2_lt (by omega : n ≠ 0)).mp
        rw [SmallExact.log2_mul_pow c K (by omega)]
        omega
      have hr := SmallExact.roundRat_subnormal_signed SmallExact.good_double false n 0 1074 false
        hn hsmall (by decide)
      simp only [SmallExact.signed, Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one] at hr
      have hb : F64.roundRat (n : Int) (2^1074) false = F64.ofBits n := by
        rw [← hconv]
        change Fl.toF64 (Fl.roundRat (n : Int) (2^1074) false : Fl double) = F64.ofBits n
        rw [hr]
        change Fl.toF64 (Fl.ofBits (0+(0*2^52+n)) : Fl double) = F64.ofBits n
        rw [floatCheckFlToF64OfBits]
        simp only [Nat.zero_mul, Nat.zero_add]
      have ht : F64.toBits (F64.ofBits n) = n := (tb_ofBits _).trans (Nat.mod_eq_of_lt (by omega))
      have hE : F64.exponentField (F64.ofBits n) = 0 := by
        simp only [F64.exponentField, ht, Nat.div_eq_of_lt hsmall, Nat.zero_mod]
      have hs : F64.signbit (F64.ofBits n) = false := by
        simp only [F64.signbit, ht, decide_eq_false_iff_not]
        omega
      rw [hb]
      refine ⟨?_, ?_⟩
      · simp only [F64.isfinite, hE]
        rfl
      · rw [toRat_subn _ hE]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, ht, Nat.mod_eq_of_lt hsmall]
  exact ⟨hresult.1, hsign, hresult.2⟩

theorem floatCheckEpsilonSumMantissa (d : Nat) (hd : d ≤ 26) :
    (2^d+1).log2 = (if d = 0 then 1 else d) ∧ 0 < 2^d+1 ∧ 2^d+1 < 2^53 := by
  by_cases hz : d = 0
  · subst d
    decide
  · have hp : 2 ≤ 2^d := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ d by omega)
    have hbig : 2^d+1 < 2^(d+1) := by rw [Nat.pow_succ]; omega
    have hlog := (Nat.log2_lt (by omega : 2^d+1 ≠ 0)).mpr hbig
    have hlo := (Nat.le_log2 (by omega : 2^d+1 ≠ 0)).mpr (show 2^d ≤ 2^d+1 by omega)
    have hu : 2^(d+1) ≤ 2^53 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [hz, ↓reduceIte]
    exact ⟨by omega, by omega, by omega⟩

theorem floatCheckCrossCancel (a b c d e f : Int) (hb : b ≠ 0)
    (ha : a*b = c*d) (he : e*b = c*f) : a*f = e*d := by
  apply Int.eq_of_mul_eq_mul_right hb
  calc
    (a*f)*b = (a*b)*f := by rw [Int.mul_right_comm]
    _ = (c*d)*f := by rw [ha]
    _ = (c*f)*d := by rw [Int.mul_right_comm]
    _ = (e*b)*d := by rw [← he]
    _ = (e*d)*b := by rw [Int.mul_right_comm]

theorem floatCheckEpsilonUpperEndpoint (p : Int) (d I J : Nat)
    (hd : d ≤ 26) (hq : -1074 ≤ p-d) (hp : p ≤ 971) (he : (I : Int)-J = p-52) :
    let n : Nat := (2^52+2^(52-d))*2^I
    let r := F64.roundRat (n : Int) (2^J) false
    F64.isfinite r = true ∧ F64.signbit r = false ∧
      (F64.toRat r).1 * ((2^J : Nat) : Int) = (n : Int) * ((F64.toRat r).2 : Int) := by
  let K := (p-d+1074).toNat
  have hK : (K : Int) = p-d+1074 := by dsimp only [K]; omega
  obtain ⟨hlog, hc0, hc1⟩ := floatCheckEpsilonSumMantissa d hd
  have hbound : (2^d+1).log2+K ≤ 2046 := by rw [hlog]; split <;> omega
  have hC : 2^52+2^(52-d) = (2^d+1)*2^(52-d) := by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, show d+(52-d) = 52 by omega]
  have hcross : ((2^52+2^(52-d))*2^I)*2^1074 = ((2^d+1)*2^K)*2^J := by
    rw [hC]
    simp only [Nat.mul_assoc, ← Nat.pow_add]
    apply congrArg (fun v : Nat => (2^d+1)*2^v)
    omega
  have hcrossI : (((2^52+2^(52-d))*2^I : Nat) : Int) * ((2^1074 : Nat) : Int) =
      (((2^d+1)*2^K : Nat) : Int) * ((2^J : Nat) : Int) := by
    simpa only [Int.natCast_mul] using congrArg (fun n : Nat => (n : Int)) hcross
  have hr := EpsilonBounds.round_cross _ _ J 1074 false hcrossI
  have hx := floatCheckEpsilonGridExact (2^d+1) K hc0 hc1 hbound
  dsimp only at hx ⊢
  rw [hr]
  refine ⟨hx.1, hx.2.1, ?_⟩
  exact floatCheckCrossCancel _ ((2^1074 : Nat) : Int) _ _ _ _ (by decide) hx.2.2 hcrossI


theorem floatCheckEpsilonUpperEndpointSum (p : Int) (d I J : Nat)
    (hd : d ≤ 26) (hq : -1074 ≤ p-d) (hp : p ≤ 971) (he : (I : Int)-J = p-52) :
    let n : Nat := (2^52+2^(52-d))*2^I
    let r := F64.roundRat (n : Int) (2^J) false
    let s := RatSum (Epsilon.rat (EpsilonExact.power p)) (Epsilon.rat (EpsilonExact.power (p-d)))
    F64.isfinite r = true ∧ F64.signbit r = false ∧
      (Epsilon.rat r).1 * s.2 = s.1 * (Epsilon.rat r).2 := by
  obtain ⟨a, b, hxr, hpx⟩ := EpsilonExact.power_rat p (by omega) (by omega)
  obtain ⟨c, e, hyr, hqy⟩ := EpsilonExact.power_rat (p-d) hq (by omega)
  let n : Nat := (2^52+2^(52-d))*2^I
  let N := 2^a*2^e+2^c*2^b
  let D := 2^b*2^e
  have hcross : N*2^J = n*D := by
    dsimp only [N, n, D]
    simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
    have h1 : a+e+J = 52+I+(b+e) := by omega
    have h2 : c+b+J = (52-d)+I+(b+e) := by omega
    rw [h1, h2]
  have hcrossI : (N : Int) * ((2^J : Nat) : Int) = (n : Int) * (D : Int) := by
    simpa only [Int.natCast_mul] using congrArg (fun t : Nat => (t : Int)) hcross
  have hr := floatCheckEpsilonUpperEndpoint p d I J hd hq hp he
  dsimp only at hr ⊢
  refine ⟨hr.1, hr.2.1, ?_⟩
  have ht := floatCheckCrossCancel _ ((2^J : Nat) : Int) (n : Int) _ (N : Int) (D : Int)
    (by have hpj := Nat.two_pow_pos J; omega) hr.2.2 hcrossI
  simpa only [Epsilon.rat, RatSum, hxr, hyr, Prod.fst, Prod.snd, n, N, D,
    Int.natCast_add, Int.natCast_mul] using ht

end JuliaLean.Derived.Topic10.Group1

end
