import JuliaLean.base.special.rem2pi
import JuliaLean.base.div
import JuliaLean.Proofs.RemainingGaps.Division.ModulusBounds
import JuliaLean.Proofs.base.special.exp.RoundBound
import JuliaLean.Proofs.base.special.rem2pi.FloatArith
import JuliaLean.Proofs.base.special.rem2pi.CodyWaite
import JuliaLean.Proofs.base.special.rem2pi.PayneHanek
import JuliaLean.Proofs.base.special.rem2pi.Range
import JuliaLean.Proofs.base.special.rem2pi.PiCert

/-!
# Exact π-remainder, `mod_AbstractFloat`, and kernel accuracy bridges for `rem2pi`

Supplies:
- `PiLinNonneg` / `ExactDownQ` / `ExactUpQ` / `NoWorseErr` (definitionally equal to the
  specifications in `JuliaLean.Proofs.base.special.rem2pi`) and `PiCert` bracket bridges,
- `no_f64_between_cell_pos/neg` and `round64_nearest_in_cell_pos/neg` (nearest-cell optimality),
- `mod_down_exact_spec` and `mod_up_exact_spec` (exact remainder + optional single rounding for
  `mod_AbstractFloat x (±OrdinaryTwoPi64)`),
- `no_near_twoPi_multiple_f64` (`|x - 2qπ| > 2^(-60)` for every finite `x` with `|x| ≥ 4`),
- `rem2piDown_reduction_approx` and `rem2piUp_reduction_approx` (for every finite `x` with
  `|x| ≥ pi4o2.1`, identifies the exact quotient `q` and represents `rem2piDown x` / `rem2piUp x`
  as `Fl.roundRat N D s` within `2^(-62)` in Cody-Waite and `2^(-72)` in Payne-Hanek of `x - 2qπ`).
-/

namespace JuliaLean.Proofs.base.special.rem2pi.KernelAccuracy

open JuliaLean JuliaLean.C
open JuliaLean.Promotion (Fl Fmt double)
open JuliaLean.base.float JuliaLean.base.int JuliaLean.base.math
open JuliaLean.base.special.rem_pio2 hiding F64
open JuliaLean.base.special.rem2pi
open JuliaLean.Proofs.RemainingGaps
open JuliaLean.Proofs.RemainingGaps.DecodedPacking
open JuliaLean.Proofs.RemainingGaps.RoundTrip
open JuliaLean.Proofs.base.special.rem2pi.FloatArith
open JuliaLean.Proofs.base.special.rem2pi.CodyWaite
open JuliaLean.Proofs.base.special.rem2pi.PayneHanek
open JuliaLean.Proofs.base.special.rem2pi.Range
open JuliaLean.Proofs.base.special.rem2pi.PiCert

set_option maxRecDepth 200000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

/-! ## Section 1: Exact specification aliases & `PiCert` bracket bridges -/

abbrev PiLinNonneg (a b : Int) : Prop :=
  if b = 0 then 0 ≤ a
  else if 0 < b then JuliaLean.Spec.Pi.rationalBelowPi (-a) b.natAbs
  else JuliaLean.Spec.Pi.piBelowRational a b.natAbs

abbrev ExactDownQ (x : F64) (q : Int) : Prop :=
  let (n, d) := x.toRat
  0 < d ∧ PiLinNonneg n (-2 * q * (d : Int)) ∧ ¬ PiLinNonneg n (-2 * (q + 1) * (d : Int))

abbrev ExactUpQ (x : F64) (q : Int) : Prop :=
  let (n, d) := x.toRat
  0 < d ∧ PiLinNonneg (-n) (2 * q * (d : Int)) ∧ ¬ PiLinNonneg (-n) (2 * (q - 1) * (d : Int))

abbrev NoWorseErr (x y z : F64) (q : Int) : Prop :=
  let (xn, xd) := x.toRat
  let (yn, yd) := y.toRat
  let (zn, zd) := z.toRat
  let a := zn * (yd : Int) - yn * (zd : Int)
  let b := (zn * (yd : Int) + yn * (zd : Int)) * (xd : Int) - 2 * xn * (yd : Int) * (zd : Int)
  let c := 4 * q * (xd : Int) * (yd : Int) * (zd : Int)
  0 < xd ∧ 0 < yd ∧ 0 < zd ∧ PiLinNonneg (a * b) (a * c)

def twoPiProdLo (q : Int) : Int := if 0 ≤ q then q * twoPiLo else q * twoPiHi
def twoPiProdHi (q : Int) : Int := if 0 ≤ q then q * twoPiHi else q * twoPiLo

theorem twoPiLo_lt_twoPiHi : twoPiLo < twoPiHi := by decide +kernel

theorem twoPiProd_le (q : Int) : twoPiProdLo q ≤ twoPiProdHi q := by
  have hlt := twoPiLo_lt_twoPiHi
  unfold twoPiProdLo twoPiProdHi
  by_cases hq : 0 ≤ q
  · simp only [hq, ite_true]
    exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hq
  · simp only [hq, ite_false]
    have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) (by omega : 0 ≤ -q)
    simp only [Int.neg_mul] at h1; omega

theorem twoPiProd_add_one (q : Int) :
    twoPiProdLo (q + 1) ≤ twoPiProdLo q + twoPiHi ∧
    twoPiProdLo q + twoPiLo ≤ twoPiProdLo (q + 1) ∧
    twoPiProdHi (q + 1) ≤ twoPiProdHi q + twoPiHi ∧
    twoPiProdHi q + twoPiLo ≤ twoPiProdHi (q + 1) := by
  have hlt := twoPiLo_lt_twoPiHi
  unfold twoPiProdLo twoPiProdHi
  by_cases hq : 0 ≤ q
  · have hq1 : 0 ≤ q + 1 := by omega
    simp only [hq, hq1, ite_true, Int.add_mul, Int.one_mul]; omega
  · by_cases hq1 : 0 ≤ q + 1
    · have hqm1 : q = -1 := by omega
      subst hqm1
      simp only [show ¬ (0 : Int) ≤ -1 by decide, show (0 : Int) ≤ -1 + 1 by decide,
        ite_true, ite_false, Int.add_mul, Int.one_mul, Int.neg_mul, Int.zero_mul]; omega
    · simp only [hq, hq1, ite_false, Int.add_mul, Int.one_mul]; omega

theorem piLinNonneg_of_piCert (a b : Int)
    (h : if b = 0 then 0 ≤ a
         else if 0 < b then 0 < a * ((2 ^ piCertBits : Nat) : Int) + b * piCertLo
         else 0 < a * ((2 ^ piCertBits : Nat) : Int) + b * piCertHi) :
    PiLinNonneg a b := by
  unfold PiLinNonneg
  by_cases hb0 : b = 0
  · simp only [hb0, ite_true] at h ⊢; exact h
  · simp only [hb0, ite_false] at h ⊢
    by_cases hbp : 0 < b
    · simp only [hbp, ite_true] at h ⊢
      apply rationalBelowPi_of_piCert (by omega : 0 < b.natAbs)
      rw [Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hbp), Int.neg_mul, Int.mul_comm piCertLo b]; omega
    · simp only [hbp, ite_false] at h ⊢
      apply piBelowRational_of_piCert (by omega : 0 < b.natAbs)
      rw [Int.ofNat_natAbs_of_nonpos (by omega : b ≤ 0), Int.mul_neg, Int.mul_comm piCertHi b]; omega

theorem not_piLinNonneg_of_piCert (a b : Int) (hb : b ≠ 0)
    (h : if 0 < b then a * ((2 ^ piCertBits : Nat) : Int) + b * piCertHi < 0
         else a * ((2 ^ piCertBits : Nat) : Int) + b * piCertLo < 0) :
    ¬ PiLinNonneg a b := by
  unfold PiLinNonneg
  simp only [hb, ite_false]
  by_cases hbp : 0 < b
  · simp only [hbp, ite_true] at h ⊢
    apply not_rationalBelowPi_of_piCert (by omega : 0 < b.natAbs)
    rw [Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hbp), Int.neg_mul, Int.mul_comm piCertHi b]; omega
  · simp only [hbp, ite_false] at h ⊢
    apply not_piBelowRational_of_piCert (by omega : 0 < b.natAbs)
    rw [Int.ofNat_natAbs_of_nonpos (by omega : b ≤ 0), Int.mul_neg, Int.mul_comm piCertLo b]; omega

theorem exactDownQ_of_bracket (x : F64) (hx : x.isfinite = true) (q : Int)
    (hLo : twoPiProdHi q * (x.toRat.2 : Int) < x.toRat.1 * ((2 ^ piCertBits : Nat) : Int))
    (hHi : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) < twoPiProdLo (q + 1) * (x.toRat.2 : Int)) :
    ExactDownQ x q := by
  change 0 < x.toRat.2 ∧ PiLinNonneg x.toRat.1 (-2 * q * (x.toRat.2 : Int)) ∧
    ¬ PiLinNonneg x.toRat.1 (-2 * (q + 1) * (x.toRat.2 : Int))
  have hd := den_pos x hx
  have hdI : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr hd
  refine ⟨hd, ?_, ?_⟩
  · apply piLinNonneg_of_piCert
    by_cases hq0 : q = 0
    · subst hq0
      rw [Int.mul_zero, Int.zero_mul, if_pos rfl]
      unfold twoPiProdHi at hLo; rw [if_pos (by omega : (0 : Int) ≤ 0), Int.zero_mul, Int.zero_mul] at hLo
      have hp : (0 : Int) < ((2 ^ piCertBits : Nat) : Int) := by decide
      by_cases hn : 0 ≤ x.toRat.1; · exact hn
      · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show x.toRat.1 ≤ 0 by omega) (Int.le_of_lt hp); omega
    · have hb0 : -2 * q * (x.toRat.2 : Int) ≠ 0 := by
        intro h0
        rcases Int.mul_eq_zero.mp h0 with h1 | h2 <;> omega
      rw [if_neg hb0]
      by_cases hqpos : 0 < q
      · have hneg : ¬ 0 < -2 * q * (x.toRat.2 : Int) := by
          have h := Int.mul_pos (by omega : 0 < 2 * q) hdI
          rw [Int.neg_mul, Int.neg_mul]; omega
        rw [if_neg hneg]
        unfold twoPiProdHi at hLo; rw [if_pos (by omega : 0 ≤ q)] at hLo; unfold twoPiHi at hLo
        have hEq : (-2 * q * (x.toRat.2 : Int)) * piCertHi = -(q * (2 * piCertHi) * (x.toRat.2 : Int)) := by
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
        rw [hEq]; omega
      · have hpos : 0 < -2 * q * (x.toRat.2 : Int) := Int.mul_pos (by omega : 0 < -2 * q) hdI
        rw [if_pos hpos]
        unfold twoPiProdHi at hLo; rw [if_neg (by omega : ¬ 0 ≤ q)] at hLo; unfold twoPiLo at hLo
        have hEq : (-2 * q * (x.toRat.2 : Int)) * piCertLo = -(q * (2 * piCertLo) * (x.toRat.2 : Int)) := by
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
        rw [hEq]; omega
  · by_cases hq1 : q + 1 = 0
    · rw [hq1, Int.mul_zero, Int.zero_mul]; unfold PiLinNonneg; rw [if_pos rfl]
      rw [hq1] at hHi; unfold twoPiProdLo at hHi; rw [if_pos (by omega : (0 : Int) ≤ 0), Int.zero_mul, Int.zero_mul] at hHi
      have hp : (0 : Int) < ((2 ^ piCertBits : Nat) : Int) := by decide
      intro hnn
      have := Int.mul_nonneg hnn (Int.le_of_lt hp); omega
    · have hb0 : -2 * (q + 1) * (x.toRat.2 : Int) ≠ 0 := by
        intro h0; rcases Int.mul_eq_zero.mp h0 with h1 | h2 <;> omega
      apply not_piLinNonneg_of_piCert _ _ hb0
      by_cases hqp : 0 < q + 1
      · have hneg : ¬ 0 < -2 * (q + 1) * (x.toRat.2 : Int) := by
          have h := Int.mul_pos (by omega : 0 < 2 * (q + 1)) hdI
          rw [Int.neg_mul, Int.neg_mul]; omega
        rw [if_neg hneg]
        unfold twoPiProdLo at hHi; rw [if_pos (by omega : 0 ≤ q + 1)] at hHi; unfold twoPiLo at hHi
        have hEq : (-2 * (q + 1) * (x.toRat.2 : Int)) * piCertLo = -((q + 1) * (2 * piCertLo) * (x.toRat.2 : Int)) := by
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
        rw [hEq]; omega
      · have hpos : 0 < -2 * (q + 1) * (x.toRat.2 : Int) := Int.mul_pos (by omega : 0 < -2 * (q + 1)) hdI
        rw [if_pos hpos]
        unfold twoPiProdLo at hHi; rw [if_neg (by omega : ¬ 0 ≤ q + 1)] at hHi; unfold twoPiHi at hHi
        have hEq : (-2 * (q + 1) * (x.toRat.2 : Int)) * piCertHi = -((q + 1) * (2 * piCertHi) * (x.toRat.2 : Int)) := by
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
        rw [hEq]; omega

theorem exactUpQ_of_bracket (x : F64) (hx : x.isfinite = true) (q : Int)
    (hLo : twoPiProdHi (q - 1) * (x.toRat.2 : Int) < x.toRat.1 * ((2 ^ piCertBits : Nat) : Int))
    (hHi : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) < twoPiProdLo q * (x.toRat.2 : Int)) :
    ExactUpQ x q := by
  change 0 < x.toRat.2 ∧ PiLinNonneg (-x.toRat.1) (2 * q * (x.toRat.2 : Int)) ∧
    ¬ PiLinNonneg (-x.toRat.1) (2 * (q - 1) * (x.toRat.2 : Int))
  have hd := den_pos x hx
  have hdI : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr hd
  refine ⟨hd, ?_, ?_⟩
  · apply piLinNonneg_of_piCert
    by_cases hq0 : q = 0
    · subst hq0
      rw [Int.mul_zero, Int.zero_mul, if_pos rfl]
      unfold twoPiProdLo at hHi; rw [if_pos (by omega : (0 : Int) ≤ 0), Int.zero_mul, Int.zero_mul] at hHi
      have hp : (0 : Int) < ((2 ^ piCertBits : Nat) : Int) := by decide
      by_cases hn : x.toRat.1 ≤ 0; · omega
      · exfalso; have := Int.mul_pos (show 0 < x.toRat.1 by omega) hp; omega
    · have hb0 : 2 * q * (x.toRat.2 : Int) ≠ 0 := by
        intro h0; rcases Int.mul_eq_zero.mp h0 with h1 | h2 <;> omega
      rw [if_neg hb0]
      by_cases hqp : 0 < q
      · have hpos : 0 < 2 * q * (x.toRat.2 : Int) := Int.mul_pos (by omega : 0 < 2 * q) hdI
        rw [if_pos hpos]
        unfold twoPiProdLo at hHi; rw [if_pos (by omega : 0 ≤ q)] at hHi; unfold twoPiLo at hHi
        have hEq : 2 * q * (x.toRat.2 : Int) * piCertLo = q * (2 * piCertLo) * (x.toRat.2 : Int) := by ac_rfl
        rw [Int.neg_mul, hEq]; omega
      · have hneg : ¬ 0 < 2 * q * (x.toRat.2 : Int) := by
          have := Int.mul_pos (by omega : 0 < -(2 * q)) hdI; rw [Int.neg_mul] at this; omega
        rw [if_neg hneg]
        unfold twoPiProdLo at hHi; rw [if_neg (by omega : ¬ 0 ≤ q)] at hHi; unfold twoPiHi at hHi
        have hEq : 2 * q * (x.toRat.2 : Int) * piCertHi = q * (2 * piCertHi) * (x.toRat.2 : Int) := by ac_rfl
        rw [Int.neg_mul, hEq]; omega
  · by_cases hq1 : q - 1 = 0
    · rw [hq1, Int.mul_zero, Int.zero_mul]; unfold PiLinNonneg; rw [if_pos rfl]
      rw [hq1] at hLo; unfold twoPiProdHi at hLo; rw [if_pos (by omega : (0 : Int) ≤ 0), Int.zero_mul, Int.zero_mul] at hLo
      have hp : (0 : Int) < ((2 ^ piCertBits : Nat) : Int) := by decide
      intro hnp
      have := Int.mul_nonpos_of_nonpos_of_nonneg (show x.toRat.1 ≤ 0 by omega) (Int.le_of_lt hp); omega
    · have hb0 : 2 * (q - 1) * (x.toRat.2 : Int) ≠ 0 := by
        intro h0; rcases Int.mul_eq_zero.mp h0 with h1 | h2 <;> omega
      apply not_piLinNonneg_of_piCert _ _ hb0
      by_cases hqp : 0 < q - 1
      · have hpos : 0 < 2 * (q - 1) * (x.toRat.2 : Int) := Int.mul_pos (by omega : 0 < 2 * (q - 1)) hdI
        rw [if_pos hpos]
        unfold twoPiProdHi at hLo; rw [if_pos (by omega : 0 ≤ q - 1)] at hLo; unfold twoPiHi at hLo
        have hEq : 2 * (q - 1) * (x.toRat.2 : Int) * piCertHi = (q - 1) * (2 * piCertHi) * (x.toRat.2 : Int) := by ac_rfl
        rw [Int.neg_mul, hEq]; omega
      · have hneg : ¬ 0 < 2 * (q - 1) * (x.toRat.2 : Int) := by
          have := Int.mul_pos (by omega : 0 < -(2 * (q - 1))) hdI; rw [Int.neg_mul] at this; omega
        rw [if_neg hneg]
        unfold twoPiProdHi at hLo; rw [if_neg (by omega : ¬ 0 ≤ q - 1)] at hLo; unfold twoPiLo at hLo
        have hEq : 2 * (q - 1) * (x.toRat.2 : Int) * piCertLo = (q - 1) * (2 * piCertLo) * (x.toRat.2 : Int) := by ac_rfl
        rw [Int.neg_mul, hEq]; omega

private theorem noWorseErr_fac_pos (a xn xd yn yd zn zd q p P : Int) :
    a * ((zn * yd + yn * zd) * xd - 2 * xn * yd * zd) * P + a * (4 * q * xd * yd * zd) * p =
    a * ((zn * yd + yn * zd) * (xd * P) - 2 * (xn * P - q * (2 * p) * xd) * (yd * zd)) := by
  simp only [Int.mul_sub, Int.sub_mul]
  have s1 : a * ((zn * yd + yn * zd) * xd) * P = a * ((zn * yd + yn * zd) * (xd * P)) := by ac_rfl
  have s2 : a * (2 * xn * yd * zd) * P = a * (2 * (xn * P) * (yd * zd)) := by ac_rfl
  have s3 : a * (4 * q * xd * yd * zd) * p = a * (2 * (q * (2 * p) * xd) * (yd * zd)) := by
    rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
  rw [s1, s2, s3]; omega

private theorem noWorseErr_fac_neg (a xn xd yn yd zn zd q p P : Int) :
    a * ((zn * yd + yn * zd) * xd - 2 * xn * yd * zd) * P + a * (4 * q * xd * yd * zd) * p =
    (-a) * (2 * (xn * P - q * (2 * p) * xd) * (yd * zd) - (zn * yd + yn * zd) * (xd * P)) := by
  rw [noWorseErr_fac_pos, Int.neg_mul, ← Int.mul_neg, Int.neg_sub]

theorem noWorseErr_of_bracket (x y z : F64) (q : Int)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
    (hGt : y.toRat.1 * (z.toRat.2 : Int) < z.toRat.1 * (y.toRat.2 : Int) →
      2 * (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) *
        ((y.toRat.2 * z.toRat.2 : Nat) : Int) <
      (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int))
    (hLt : z.toRat.1 * (y.toRat.2 : Int) < y.toRat.1 * (z.toRat.2 : Int) →
      (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) <
      2 * (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) *
        ((y.toRat.2 * z.toRat.2 : Nat) : Int)) :
    NoWorseErr x y z q := by
  have hxd := den_pos x hx
  have hyd := den_pos y hy
  have hzd := den_pos z hz
  refine ⟨hxd, hyd, hzd, ?_⟩
  let a := z.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (z.toRat.2 : Int)
  let b := (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * (x.toRat.2 : Int) -
    2 * x.toRat.1 * (y.toRat.2 : Int) * (z.toRat.2 : Int)
  let c := 4 * q * (x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)
  change PiLinNonneg (a * b) (a * c)
  by_cases ha0 : a = 0
  · rw [ha0, Int.zero_mul, Int.zero_mul]; unfold PiLinNonneg; rw [if_pos rfl]; exact Int.le_refl 0
  · apply piLinNonneg_of_piCert
    have hD_pos : (0 : Int) < (x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) :=
      Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr hxd) (Int.natCast_pos.mpr hyd)) (Int.natCast_pos.mpr hzd)
    by_cases hap : 0 < a
    · have h1 := hGt (by dsimp only [a] at hap; omega)
      by_cases hq0 : q = 0
      · subst hq0
        have hc0 : a * c = 0 := by dsimp only [c]; rw [Int.mul_zero, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.mul_zero]
        rw [if_pos hc0]
        unfold twoPiProdLo at h1; rw [if_pos (by omega : (0 : Int) ≤ 0), Int.zero_mul, Int.zero_mul, Int.sub_zero] at h1
        have hEq : b * ((2 ^ piCertBits : Nat) : Int) =
            (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
            2 * (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int)) * ((y.toRat.2 * z.toRat.2 : Nat) : Int) := by
          dsimp only [b]; rw [Int.sub_mul, Int.natCast_mul x.toRat.2, Int.natCast_mul y.toRat.2]; congr 1 <;> ac_rfl
        have hb_pos : 0 < b := by
          have : 0 < b * ((2 ^ piCertBits : Nat) : Int) := by rw [hEq]; omega
          by_cases h : 0 < b; · exact h
          · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show b ≤ 0 by omega) (by decide : (0 : Int) ≤ (2 ^ piCertBits : Nat)); omega
        exact Int.le_of_lt (Int.mul_pos hap hb_pos)
      · have hac_ne : a * c ≠ 0 := by
          intro h0; rcases Int.mul_eq_zero.mp h0 with h | h
          · exact ha0 h
          · dsimp only [c] at h
            have : 4 * q * ((x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)) = 0 := by
              have : 4 * q * (x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) =
                  4 * q * ((x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)) := by ac_rfl
              rw [← this]; exact h
            rcases Int.mul_eq_zero.mp this with h' | h' <;> omega
        rw [if_neg hac_ne]
        by_cases hqp : 0 < q
        · have hac_pos : 0 < a * c := by
            have hc_pos : 0 < c := by
              have : c = (4 * q) * ((x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)) := by dsimp only [c]; ac_rfl
              rw [this]; exact Int.mul_pos (by omega) hD_pos
            exact Int.mul_pos hap hc_pos
          rw [if_pos hac_pos]
          unfold twoPiProdLo at h1; rw [if_pos (by omega : 0 ≤ q)] at h1; unfold twoPiLo at h1
          have hfac : a * b * ((2 ^ piCertBits : Nat) : Int) + a * c * piCertLo =
              a * ((z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
                2 * (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - q * (2 * piCertLo) * (x.toRat.2 : Int)) *
                  ((y.toRat.2 * z.toRat.2 : Nat) : Int)) := by
            dsimp only [b, c]; rw [Int.natCast_mul x.toRat.2, Int.natCast_mul y.toRat.2]
            exact noWorseErr_fac_pos a x.toRat.1 x.toRat.2 y.toRat.1 y.toRat.2 z.toRat.1 z.toRat.2 q piCertLo ((2 ^ piCertBits : Nat) : Int)
          rw [hfac]; exact Int.mul_pos hap (by omega)
        · have hac_neg : ¬ 0 < a * c := by
            have hc_neg : c < 0 := by
              have : c = (4 * q) * ((x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)) := by dsimp only [c]; ac_rfl
              rw [this]; exact Int.mul_neg_of_neg_of_pos (by omega) hD_pos
            have := Int.mul_neg_of_pos_of_neg hap hc_neg; omega
          rw [if_neg hac_neg]
          unfold twoPiProdLo at h1; rw [if_neg (by omega : ¬ 0 ≤ q)] at h1; unfold twoPiHi at h1
          have hfac : a * b * ((2 ^ piCertBits : Nat) : Int) + a * c * piCertHi =
              a * ((z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
                2 * (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - q * (2 * piCertHi) * (x.toRat.2 : Int)) *
                  ((y.toRat.2 * z.toRat.2 : Nat) : Int)) := by
            dsimp only [b, c]; rw [Int.natCast_mul x.toRat.2, Int.natCast_mul y.toRat.2]
            exact noWorseErr_fac_pos a x.toRat.1 x.toRat.2 y.toRat.1 y.toRat.2 z.toRat.1 z.toRat.2 q piCertHi ((2 ^ piCertBits : Nat) : Int)
          rw [hfac]; exact Int.mul_pos hap (by omega)
    · have han : a < 0 := by omega
      have h1 := hLt (by dsimp only [a] at han; omega)
      by_cases hq0 : q = 0
      · subst hq0
        have hc0 : a * c = 0 := by dsimp only [c]; rw [Int.mul_zero, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.mul_zero]
        rw [if_pos hc0]
        unfold twoPiProdHi at h1; rw [if_pos (by omega : (0 : Int) ≤ 0), Int.zero_mul, Int.zero_mul, Int.sub_zero] at h1
        have hEq : b * ((2 ^ piCertBits : Nat) : Int) =
            (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
            2 * (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int)) * ((y.toRat.2 * z.toRat.2 : Nat) : Int) := by
          dsimp only [b]; rw [Int.sub_mul, Int.natCast_mul x.toRat.2, Int.natCast_mul y.toRat.2]; congr 1 <;> ac_rfl
        have hb_neg : b < 0 := by
          have : b * ((2 ^ piCertBits : Nat) : Int) < 0 := by rw [hEq]; omega
          by_cases h : b < 0; · exact h
          · exfalso; have := Int.mul_nonneg (show 0 ≤ b by omega) (by decide : (0 : Int) ≤ (2 ^ piCertBits : Nat)); omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt han) (Int.le_of_lt hb_neg)
      · have hac_ne : a * c ≠ 0 := by
          intro h0; rcases Int.mul_eq_zero.mp h0 with h | h
          · exact ha0 h
          · dsimp only [c] at h
            have : 4 * q * ((x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)) = 0 := by
              have : 4 * q * (x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) =
                  4 * q * ((x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)) := by ac_rfl
              rw [← this]; exact h
            rcases Int.mul_eq_zero.mp this with h' | h' <;> omega
        rw [if_neg hac_ne]
        by_cases hqp : 0 < q
        · have hac_neg : ¬ 0 < a * c := by
            have hc_pos : 0 < c := by
              have : c = (4 * q) * ((x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)) := by dsimp only [c]; ac_rfl
              rw [this]; exact Int.mul_pos (by omega) hD_pos
            have := Int.mul_neg_of_neg_of_pos han hc_pos; omega
          rw [if_neg hac_neg]
          unfold twoPiProdHi at h1; rw [if_pos (by omega : 0 ≤ q)] at h1; unfold twoPiHi at h1
          have hfac : a * b * ((2 ^ piCertBits : Nat) : Int) + a * c * piCertHi =
              (-a) * (2 * (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - q * (2 * piCertHi) * (x.toRat.2 : Int)) *
                  ((y.toRat.2 * z.toRat.2 : Nat) : Int) -
                (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)) := by
            dsimp only [b, c]; rw [Int.natCast_mul x.toRat.2, Int.natCast_mul y.toRat.2]
            exact noWorseErr_fac_neg a x.toRat.1 x.toRat.2 y.toRat.1 y.toRat.2 z.toRat.1 z.toRat.2 q piCertHi ((2 ^ piCertBits : Nat) : Int)
          rw [hfac]; exact Int.mul_pos (by omega) (by omega)
        · have hac_pos : 0 < a * c := by
            have hc_neg : c < 0 := by
              have : c = (4 * q) * ((x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)) := by dsimp only [c]; ac_rfl
              rw [this]; exact Int.mul_neg_of_neg_of_pos (by omega) hD_pos
            have h1 := Int.mul_pos (show 0 < -a by omega) (show 0 < -c by omega)
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h1; exact h1
          rw [if_pos hac_pos]
          unfold twoPiProdHi at h1; rw [if_neg (by omega : ¬ 0 ≤ q)] at h1; unfold twoPiLo at h1
          have hfac : a * b * ((2 ^ piCertBits : Nat) : Int) + a * c * piCertLo =
              (-a) * (2 * (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - q * (2 * piCertLo) * (x.toRat.2 : Int)) *
                  ((y.toRat.2 * z.toRat.2 : Nat) : Int) -
                (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)) := by
            dsimp only [b, c]; rw [Int.natCast_mul x.toRat.2, Int.natCast_mul y.toRat.2]
            exact noWorseErr_fac_neg a x.toRat.1 x.toRat.2 y.toRat.1 y.toRat.2 z.toRat.1 z.toRat.2 q piCertLo ((2 ^ piCertBits : Nat) : Int)
          rw [hfac]; exact Int.mul_pos (by omega) (by omega)

private theorem dist_sub_id (yn yd zn zd r S : Int) :
    (zn * S - r * zd) * yd - (yn * S - r * yd) * zd = (zn * yd - yn * zd) * S := by
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have s1 : zn * S * yd = zn * yd * S := by ac_rfl
  have s2 : yn * S * zd = yn * zd * S := by ac_rfl
  have s3 : r * zd * yd = r * yd * zd := by ac_rfl
  rw [s1, s2, s3]; omega

private theorem dist_sum_id (yn yd zn zd r S : Int) :
    (zn * S - r * zd) * yd + (yn * S - r * yd) * zd = (zn * yd + yn * zd) * S - 2 * r * (yd * zd) := by
  rw [Int.sub_mul, Int.sub_mul, Int.add_mul]
  have s1 : zn * S * yd = zn * yd * S := by ac_rfl
  have s2 : yn * S * zd = yn * zd * S := by ac_rfl
  have s3 : r * zd * yd = r * (yd * zd) := by ac_rfl
  have s4 : r * yd * zd = r * (yd * zd) := by ac_rfl
  have s5 : 2 * r * (yd * zd) = 2 * (r * (yd * zd)) := by ac_rfl
  rw [s1, s2, s3, s4, s5]; omega

/-- If `y`'s worst-case error from `[rLo, rHi]` is strictly smaller than `z`'s best-case error
from `[rLo, rHi]`, then `NoWorseErr x y z q` holds. -/
theorem noWorseErr_of_dist_lt (x y z : F64) (q : Int)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
    (hy_lo : ∀ r : Int,
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤ r →
      r ≤ x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) →
      (y.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (y.toRat.2 : Int)).natAbs * z.toRat.2 <
      (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)).natAbs * y.toRat.2) :
    NoWorseErr x y z q := by
  have hle_prod := twoPiProd_le q
  have hxd_nn : (0 : Int) ≤ (x.toRat.2 : Int) := Int.natCast_nonneg _
  have hr_le : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hle_prod hxd_nn; omega
  apply noWorseErr_of_bracket x y z q hx hy hz
  · intro hgt
    have hlt := Int.ofNat_lt.mpr (hy_lo _ hr_le (Int.le_refl _))
    rw [Int.natCast_mul _ z.toRat.2, Int.natCast_mul _ y.toRat.2] at hlt
    let r := x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)
    let dy := (y.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (y.toRat.2 : Int)) * (z.toRat.2 : Int)
    let dz := (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)) * (y.toRat.2 : Int)
    have hdy_lt_dz : dy < dz := by
      have hsub : dz - dy = (z.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (z.toRat.2 : Int)) *
          ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) :=
        dist_sub_id y.toRat.1 y.toRat.2 z.toRat.1 z.toRat.2 r ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)
      have hpos : (0 : Int) < ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) :=
        Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
      have := Int.mul_pos (by omega : 0 < z.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (z.toRat.2 : Int)) hpos
      omega
    have hsum : dz + dy = (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - 2 * r * ((y.toRat.2 * z.toRat.2 : Nat) : Int) := by
      rw [Int.natCast_mul y.toRat.2]
      exact dist_sum_id y.toRat.1 y.toRat.2 z.toRat.1 z.toRat.2 r ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)
    have hdy_abs : (dy.natAbs : Int) = ((y.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (y.toRat.2 : Int)).natAbs : Int) * (z.toRat.2 : Int) := by
      dsimp only [dy]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
    have hdz_abs : (dz.natAbs : Int) = ((z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)).natAbs : Int) * (y.toRat.2 : Int) := by
      dsimp only [dz]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
    dsimp only [r] at hdy_abs hdz_abs hsum
    omega
  · intro hlt_zy
    have hlt := Int.ofNat_lt.mpr (hy_lo _ (Int.le_refl _) hr_le)
    rw [Int.natCast_mul _ z.toRat.2, Int.natCast_mul _ y.toRat.2] at hlt
    let r := x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)
    let dy := (y.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (y.toRat.2 : Int)) * (z.toRat.2 : Int)
    let dz := (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)) * (y.toRat.2 : Int)
    have hdz_lt_dy : dz < dy := by
      have hsub : dy - dz = (y.toRat.1 * (z.toRat.2 : Int) - z.toRat.1 * (y.toRat.2 : Int)) *
          ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) :=
        dist_sub_id z.toRat.1 z.toRat.2 y.toRat.1 y.toRat.2 r ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)
      have hpos : (0 : Int) < ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) :=
        Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
      have := Int.mul_pos (by omega : 0 < y.toRat.1 * (z.toRat.2 : Int) - z.toRat.1 * (y.toRat.2 : Int)) hpos
      omega
    have hsum : dz + dy = (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - 2 * r * ((y.toRat.2 * z.toRat.2 : Nat) : Int) := by
      rw [Int.natCast_mul y.toRat.2]
      exact dist_sum_id y.toRat.1 y.toRat.2 z.toRat.1 z.toRat.2 r ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)
    have hdy_abs : (dy.natAbs : Int) = ((y.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (y.toRat.2 : Int)).natAbs : Int) * (z.toRat.2 : Int) := by
      dsimp only [dy]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
    have hdz_abs : (dz.natAbs : Int) = ((z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)).natAbs : Int) * (y.toRat.2 : Int) := by
      dsimp only [dz]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
    dsimp only [r] at hdy_abs hdz_abs hsum
    omega

/-! ## Section 2: Nearest-Float64-cell optimality (for `|q| ≤ 3` & Payne-Hanek candidates) -/

/-- No finite `F64` lies strictly between `k * 2^(-t)` and `(k + 1) * 2^(-t)` for
`2^52 ≤ k < 2^53` and `0 ≤ t ≤ 1074`. -/
theorem no_f64_between_cell_pos (k t : Nat) (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53)
    (ht : t ≤ 1074) (z : F64) (hz : z.isfinite = true) :
    (k : Int) * (z.toRat.2 : Int) < z.toRat.1 * ((2 ^ t : Nat) : Int) →
    ((k + 1 : Nat) : Int) * (z.toRat.2 : Int) ≤ z.toRat.1 * ((2 ^ t : Nat) : Int) := by
  intro hgt
  have hdz : (0 : Int) < (z.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos z hz)
  have hz_pos : 0 < z.toRat.1 := by
    have hk_pos : (0 : Int) < (k : Int) * (z.toRat.2 : Int) := Int.mul_pos (by omega) hdz
    by_cases h : 0 < z.toRat.1; · exact h
    · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show z.toRat.1 ≤ 0 by omega) (Int.natCast_nonneg (2 ^ t)); omega
  have hsc_ge : -(t : Int) ≤ decodedScale z := by
    by_cases hge : -(t : Int) ≤ decodedScale z
    · exact hge
    · exfalso
      have hfu := finite_scale_upper z hz
      dsimp only at hfu
      have hpos0 : (decodedScale z).toNat = 0 := by omega
      have hneg_ge : t + 1 ≤ (-decodedScale z).toNat := by omega
      rw [hpos0, Nat.pow_zero, Nat.mul_one] at hfu
      have hz_abs : (z.toRat.1.natAbs : Int) = z.toRat.1 := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hz_pos)
      have hfuI := Int.ofNat_lt.mpr hfu
      rw [Int.natCast_mul, Int.natCast_mul, hz_abs] at hfuI
      have hpow_le : ((2 ^ (t + 1) : Nat) : Int) ≤ ((2 ^ (-decodedScale z).toNat : Nat) : Int) :=
        Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hneg_ge)
      have h1 : z.toRat.1 * ((2 ^ (t + 1) : Nat) : Int) ≤ z.toRat.1 * ((2 ^ (-decodedScale z).toNat : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_left hpow_le (Int.le_of_lt hz_pos)
      have h2 : ((2 ^ 52 : Nat) : Int) * (z.toRat.2 : Int) < z.toRat.1 * ((2 ^ t : Nat) : Int) := by
        have := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk1) (Int.le_of_lt hdz); omega
      have h2' := Int.mul_lt_mul_of_pos_left h2 (by decide : (0 : Int) < 2)
      have hL : 2 * (((2 ^ 52 : Nat) : Int) * (z.toRat.2 : Int)) = (z.toRat.2 : Int) * ((2 ^ 53 : Nat) : Int) := by
        rw [show ((2 ^ 53 : Nat) : Int) = 2 * ((2 ^ 52 : Nat) : Int) by decide]; ac_rfl
      have hR : 2 * (z.toRat.1 * ((2 ^ t : Nat) : Int)) = z.toRat.1 * ((2 ^ (t + 1) : Nat) : Int) := by
        rw [show ((2 ^ (t + 1) : Nat) : Int) = 2 * ((2 ^ t : Nat) : Int) by
          rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl]; ac_rfl
      rw [hL, hR] at h2'; omega
  have hgrid := toRat_on_coarser_scale z (-(t : Int)) hz hsc_ge
  have h1 : (-(t : Int)).toNat = 0 := by omega
  have h2 : (-(-(t : Int))).toNat = t := by omega
  rw [h1, h2, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hgrid
  let m := signedMantissa z.signbit (decodedSignificand z * 2 ^ (decodedScale z - -(t : Int)).toNat)
  have hm_eq : z.toRat.1 * ((2 ^ t : Nat) : Int) = m * (z.toRat.2 : Int) := hgrid
  rw [hm_eq] at hgt ⊢
  have hk_lt_m : (k : Int) < m := (Int.mul_lt_mul_right hdz).mp hgt
  exact Int.mul_le_mul_of_nonneg_right (by omega : ((k + 1 : Nat) : Int) ≤ m) (Int.le_of_lt hdz)

theorem no_f64_between_cell_pos_lt (k t : Nat) (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53)
    (ht : t ≤ 1074) (z : F64) (hz : z.isfinite = true) :
    z.toRat.1 * ((2 ^ t : Nat) : Int) < ((k + 1 : Nat) : Int) * (z.toRat.2 : Int) →
    z.toRat.1 * ((2 ^ t : Nat) : Int) ≤ (k : Int) * (z.toRat.2 : Int) := by
  intro hlt
  by_cases h : z.toRat.1 * ((2 ^ t : Nat) : Int) ≤ (k : Int) * (z.toRat.2 : Int)
  · exact h
  · exfalso
    have := no_f64_between_cell_pos k t hk1 hk2 ht z hz (by omega)
    omega

theorem no_f64_between_cell_neg (k t : Nat) (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53)
    (ht : t ≤ 1074) (z : F64) (hz : z.isfinite = true) :
    z.toRat.1 * ((2 ^ t : Nat) : Int) < -(k : Int) * (z.toRat.2 : Int) →
    z.toRat.1 * ((2 ^ t : Nat) : Int) ≤ -((k + 1 : Nat) : Int) * (z.toRat.2 : Int) := by
  intro hlt
  have hnf : z.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64 z]; exact hz
  have hnr := RemainderSigned.neg_toRat .f64 z hz
  rw [Int.neg_mul] at hlt
  have h1 := no_f64_between_cell_pos k t hk1 hk2 ht z.neg hnf (by rw [hnr]; dsimp only; rw [Int.neg_mul]; omega)
  rw [hnr] at h1; dsimp only at h1; rw [Int.neg_mul] at h1; rw [Int.neg_mul]; omega

theorem no_f64_between_cell_neg_gt (k t : Nat) (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53)
    (ht : t ≤ 1074) (z : F64) (hz : z.isfinite = true) :
    -((k + 1 : Nat) : Int) * (z.toRat.2 : Int) < z.toRat.1 * ((2 ^ t : Nat) : Int) →
    -(k : Int) * (z.toRat.2 : Int) ≤ z.toRat.1 * ((2 ^ t : Nat) : Int) := by
  intro hgt
  by_cases h : -(k : Int) * (z.toRat.2 : Int) ≤ z.toRat.1 * ((2 ^ t : Nat) : Int)
  · exact h
  · exfalso
    have := no_f64_between_cell_neg k t hk1 hk2 ht z hz (by omega)
    omega

/-- If `y = Fl.roundRat n d s` approximates a positive exact value inside `[k * 2^(-t), (k+1) * 2^(-t)]`
(`2^52 ≤ k < 2^53`, `t ≤ 62`) and `n/d` is strictly below `(k + 1/2) * 2^(-t)` while `≥ k * 2^(-t) - 2^(-t-2)`,
then `y = k * 2^(-t)` and beats every finite `z`. -/
theorem round64_cell_lo_pos (k t : Nat) (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53) (ht : t ≤ 62)
    (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hlo : ((4 * k - 1 : Nat) : Int) * (d : Int) < 4 * n * ((2 ^ t : Nat) : Int))
    (hhi : 2 * n * ((2 ^ t : Nat) : Int) < ((2 * k + 1 : Nat) : Int) * (d : Int)) :
    let y : F64 := Fl.roundRat n d s
    y.isfinite = true ∧ y.toRat.1 * ((2 ^ t : Nat) : Int) = (k : Int) * (y.toRat.2 : Int) := by
  have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have hn_pos : 0 < n := by
    have h1 : (0 : Int) < ((4 * k - 1 : Nat) : Int) * (d : Int) := Int.mul_pos (by omega) hdI
    by_cases h : 0 < n; · exact h
    · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show 4 * n ≤ 0 by omega) (Int.natCast_nonneg (2 ^ t)); omega
  have hpow1 : ((2 ^ (t + 1) : Nat) : Int) = 2 * ((2 ^ t : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
  -- `|n/d| < 2^(53 - t)` -> `round64_err_int` at `e = 53 - t` gives `|y - n/d| ≤ 2^(-t-1)`!
  have hcap : n.natAbs * 2 ^ (-(53 - (t : Int))).toNat < d * 2 ^ (53 - (t : Int)).toNat := by
    have hn_abs : (n.natAbs : Int) = n := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hn_pos)
    have hI : 2 * ((n.natAbs : Int) * ((2 ^ t : Nat) : Int)) < 2 * ((d : Int) * ((2 ^ 53 : Nat) : Int)) := by
      rw [← Int.mul_assoc, hn_abs]
      have : ((2 * k + 1 : Nat) : Int) ≤ 2 * ((2 ^ 53 : Nat) : Int) := by omega
      have h1 := Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hdI)
      have h2 : 2 * ((d : Int) * ((2 ^ 53 : Nat) : Int)) = 2 * ((2 ^ 53 : Nat) : Int) * (d : Int) := by ac_rfl
      rw [h2]; omega
    have hN : n.natAbs * 2 ^ t < d * 2 ^ 53 :=
      Int.ofNat_lt.mp (by rw [Int.natCast_mul, Int.natCast_mul]; omega)
    by_cases h53 : t ≤ 53
    · have h1 : (-(53 - (t : Int))).toNat = 0 := by omega
      have h2 : (53 - (t : Int)).toNat = 53 - t := by omega
      rw [h1, h2, Nat.pow_zero, Nat.mul_one]
      have hpow : 2 ^ 53 = 2 ^ (53 - t) * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.mul_assoc] at hN
      exact Nat.lt_of_mul_lt_mul_right hN
    · have h1 : (-(53 - (t : Int))).toNat = t - 53 := by omega
      have h2 : (53 - (t : Int)).toNat = 0 := by omega
      rw [h1, h2, Nat.pow_zero, Nat.mul_one]
      have hpow : 2 ^ t = 2 ^ (t - 53) * 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.mul_assoc] at hN
      exact Nat.lt_of_mul_lt_mul_right hN
  have herr := round64_err_int n d s (53 - (t : Int)) hd (by omega) (by omega) hcap
  let y : F64 := Fl.roundRat n d s
  have hyf : y.isfinite = true := herr.1
  have hdy : (0 : Int) < (y.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos y hyf)
  have he_i : (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)).natAbs * 2 ^ (t + 1) ≤ d * y.toRat.2 := by
    have he := herr.2
    have h1 : (54 - (53 - (t : Int))).toNat = t + 1 := by omega
    have h2 : ((53 - (t : Int)) - 54).toNat = 0 := by omega
    rw [h1, h2, Nat.pow_zero, Nat.mul_one] at he
    exact he
  have heI := Int.ofNat_le.mpr he_i
  rw [Int.natCast_mul, Int.natCast_mul] at heI
  -- Upper bound: `y < (k + 1) * 2^(-t)`, so `y ≤ k * 2^(-t)`!
  have hy_le : y.toRat.1 * ((2 ^ t : Nat) : Int) ≤ (k : Int) * (y.toRat.2 : Int) := by
    apply no_f64_between_cell_pos_lt k t hk1 hk2 (by omega) y hyf
    have h1 := Int.mul_lt_mul_of_pos_right hhi hdy
    have h2 : (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤ (d : Int) * (y.toRat.2 : Int) := by
      have : (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤
          ((y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)).natAbs : Int) * ((2 ^ (t + 1) : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      omega
    rw [Int.sub_mul, hpow1] at h2
    have a1 : y.toRat.1 * (d : Int) * (2 * ((2 ^ t : Nat) : Int)) = 2 * (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (d : Int) := by ac_rfl
    have a2 : n * (y.toRat.2 : Int) * (2 * ((2 ^ t : Nat) : Int)) = 2 * n * ((2 ^ t : Nat) : Int) * (y.toRat.2 : Int) := by ac_rfl
    have a3 : ((2 * k + 1 : Nat) : Int) * (d : Int) * (y.toRat.2 : Int) = (2 * (k : Int) + 1) * ((d : Int) * (y.toRat.2 : Int)) := by
      rw [show ((2 * k + 1 : Nat) : Int) = 2 * (k : Int) + 1 by omega]; ac_rfl
    rw [a1, a2] at h2; rw [a3] at h1
    have htot : 2 * (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (d : Int) < 2 * (((k + 1 : Nat) : Int) * (y.toRat.2 : Int)) * (d : Int) := by
      have a4 : 2 * (((k + 1 : Nat) : Int) * (y.toRat.2 : Int)) * (d : Int) =
          (2 * (k : Int) + 2) * ((d : Int) * (y.toRat.2 : Int)) := by
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, Int.add_mul, Int.mul_add, Int.add_mul, Int.add_mul, Int.one_mul]
        congr 1 <;> ac_rfl
      rw [a4, Int.add_mul]
      rw [Int.add_mul, Int.one_mul] at h1
      omega
    have hlt2 := (Int.mul_lt_mul_right hdI).mp htot
    omega
  -- Lower bound: `y ≥ k * 2^(-t)`!
  have hy_ge : (k : Int) * (y.toRat.2 : Int) ≤ y.toRat.1 * ((2 ^ t : Nat) : Int) := by
    by_cases hge : (k : Int) * (y.toRat.2 : Int) ≤ y.toRat.1 * ((2 ^ t : Nat) : Int)
    · exact hge
    · exfalso
      by_cases hk_gt : 2 ^ 52 < k
      · have hy_prev := no_f64_between_cell_pos_lt (k - 1) t (by omega) (by omega) (by omega) y hyf
          (by rw [show k - 1 + 1 = k by omega]; omega)
        have h1 := Int.mul_lt_mul_of_pos_right hlo hdy
        have h2 : (n * (y.toRat.2 : Int) - y.toRat.1 * (d : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤ (d : Int) * (y.toRat.2 : Int) := by
          have : (n * (y.toRat.2 : Int) - y.toRat.1 * (d : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤
              ((y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)).natAbs : Int) * ((2 ^ (t + 1) : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
          omega
        have h2' := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 2)
        rw [Int.sub_mul, Int.mul_sub, hpow1] at h2'
        have a1 : 2 * (n * (y.toRat.2 : Int) * (2 * ((2 ^ t : Nat) : Int))) = 4 * n * ((2 ^ t : Nat) : Int) * (y.toRat.2 : Int) := by
          rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
        have a2 : 2 * (y.toRat.1 * (d : Int) * (2 * ((2 ^ t : Nat) : Int))) = 4 * (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (d : Int) := by
          rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
        have hy4 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hy_prev (by decide : (0 : Int) ≤ 4)) (Int.le_of_lt hdI)
        have a3 : 4 * (((k - 1 : Nat) : Int) * (y.toRat.2 : Int)) * (d : Int) = (4 * (k : Int) - 4) * ((d : Int) * (y.toRat.2 : Int)) := by
          rw [show ((k - 1 : Nat) : Int) = (k : Int) - 1 by omega, Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.one_mul]
          congr 1 <;> ac_rfl
        have a4 : ((4 * k - 1 : Nat) : Int) * (d : Int) * (y.toRat.2 : Int) = (4 * (k : Int) - 1) * ((d : Int) * (y.toRat.2 : Int)) := by
          rw [show ((4 * k - 1 : Nat) : Int) = 4 * (k : Int) - 1 by omega]; ac_rfl
        rw [a1, a2] at h2'; rw [a3] at hy4; rw [a4] at h1
        have hp := Int.mul_pos hdI hdy
        rw [Int.sub_mul] at hy4 h1; omega
      · have hk_eq : k = 2 ^ 52 := by omega
        subst hk_eq
        have hy_prev := no_f64_between_cell_pos_lt (2 ^ 53 - 1) (t + 1) (by decide) (by decide) (by omega) y hyf (by
          rw [show 2 ^ 53 - 1 + 1 = 2 ^ 53 by decide, hpow1]
          have : ((2 ^ 53 : Nat) : Int) = 2 * ((2 ^ 52 : Nat) : Int) := by decide
          rw [this]; have a1 : y.toRat.1 * (2 * ((2 ^ t : Nat) : Int)) = 2 * (y.toRat.1 * ((2 ^ t : Nat) : Int)) := by ac_rfl
          have a2 : 2 * ((2 ^ 52 : Nat) : Int) * (y.toRat.2 : Int) = 2 * (((2 ^ 52 : Nat) : Int) * (y.toRat.2 : Int)) := by ac_rfl
          rw [a1, a2]; omega)
        by_cases hn_lt : n * ((2 ^ t : Nat) : Int) < ((2 ^ 52 : Nat) : Int) * (d : Int)
        · have hcap2 : n.natAbs * 2 ^ (-(52 - (t : Int))).toNat < d * 2 ^ (52 - (t : Int)).toNat := by
            have hn_abs : (n.natAbs : Int) = n := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hn_pos)
            have hN : n.natAbs * 2 ^ t < d * 2 ^ 52 := Int.ofNat_lt.mp (by
              rw [Int.natCast_mul, Int.natCast_mul, hn_abs, Int.mul_comm (d : Int)]; exact hn_lt)
            by_cases h52 : t ≤ 52
            · rw [show (-(52 - (t : Int))).toNat = 0 by omega, show (52 - (t : Int)).toNat = 52 - t by omega, Nat.pow_zero, Nat.mul_one]
              have hpow : 2 ^ 52 = 2 ^ (52 - t) * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
              rw [hpow, ← Nat.mul_assoc] at hN; exact Nat.lt_of_mul_lt_mul_right hN
            · rw [show (-(52 - (t : Int))).toNat = t - 52 by omega, show (52 - (t : Int)).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
              have hpow : 2 ^ t = 2 ^ (t - 52) * 2 ^ 52 := by rw [← Nat.pow_add]; congr 1; omega
              rw [hpow, ← Nat.mul_assoc] at hN; exact Nat.lt_of_mul_lt_mul_right hN
          have herr2 := round64_err_int n d s (52 - (t : Int)) hd (by omega) (by omega) hcap2
          have he2 : (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)).natAbs * 2 ^ (t + 2) ≤ d * y.toRat.2 := by
            have he := herr2.2
            rw [show (54 - (52 - (t : Int))).toNat = t + 2 by omega,
              show ((52 - (t : Int)) - 54).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at he
            exact he
          have he2I := Int.ofNat_le.mpr he2
          rw [Int.natCast_mul, Int.natCast_mul] at he2I
          have h1 := Int.mul_lt_mul_of_pos_right hlo hdy
          have h2 : (n * (y.toRat.2 : Int) - y.toRat.1 * (d : Int)) * ((2 ^ (t + 2) : Nat) : Int) ≤ (d : Int) * (y.toRat.2 : Int) := by
            have : (n * (y.toRat.2 : Int) - y.toRat.1 * (d : Int)) * ((2 ^ (t + 2) : Nat) : Int) ≤
                ((y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)).natAbs : Int) * ((2 ^ (t + 2) : Nat) : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
            omega
          have hpow2 : ((2 ^ (t + 2) : Nat) : Int) = 4 * ((2 ^ t : Nat) : Int) := by
            rw [Nat.pow_add, Nat.mul_comm, Int.natCast_mul]; rfl
          rw [Int.sub_mul, hpow2] at h2
          have a1 : n * (y.toRat.2 : Int) * (4 * ((2 ^ t : Nat) : Int)) = 4 * n * ((2 ^ t : Nat) : Int) * (y.toRat.2 : Int) := by ac_rfl
          have a2 : y.toRat.1 * (d : Int) * (4 * ((2 ^ t : Nat) : Int)) = 2 * (y.toRat.1 * ((2 ^ (t + 1) : Nat) : Int)) * (d : Int) := by
            rw [hpow1, show (4 : Int) = 2 * 2 by decide]; ac_rfl
          have hy2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hy_prev (by decide : (0 : Int) ≤ 2)) (Int.le_of_lt hdI)
          have a3 : 2 * (((2 ^ 53 - 1 : Nat) : Int) * (y.toRat.2 : Int)) * (d : Int) =
              ((4 * 2 ^ 52 - 2 : Nat) : Int) * ((d : Int) * (y.toRat.2 : Int)) := by
            rw [show ((4 * 2 ^ 52 - 2 : Nat) : Int) = 2 * ((2 ^ 53 - 1 : Nat) : Int) by decide]; ac_rfl
          have a4 : ((4 * 2 ^ 52 - 1 : Nat) : Int) * (d : Int) * (y.toRat.2 : Int) =
              ((4 * 2 ^ 52 - 1 : Nat) : Int) * ((d : Int) * (y.toRat.2 : Int)) := by ac_rfl
          rw [a1, a2] at h2; rw [a3] at hy2; rw [a4] at h1
          have hgap : ((4 * 2 ^ 52 - 1 : Nat) : Int) = ((4 * 2 ^ 52 - 2 : Nat) : Int) + 1 := by decide
          rw [hgap, Int.add_mul, Int.one_mul] at h1; omega
        · have hn_ge : ((2 ^ 52 : Nat) : Int) * (d : Int) ≤ n * ((2 ^ t : Nat) : Int) := by omega
          by_cases hn_eq : n * ((2 ^ t : Nat) : Int) = ((2 ^ 52 : Nat) : Int) * (d : Int)
          · have hex := round64_dyadic_exact n d s false (2 ^ 52) (-(t : Int)) hd (by decide) (by omega) (by omega) (by
              rw [show (-(-(t : Int))).toNat = t by omega, show (-(t : Int)).toNat = 0 by omega,
                Nat.pow_zero, Int.natCast_one, Int.mul_one]
              simp only [signedMantissa, Bool.false_eq_true, ite_false]
              exact hn_eq)
            have hy_eq : y.toRat.1 * (d : Int) = n * (y.toRat.2 : Int) := hex.2
            have hm1 : y.toRat.1 * ((2 ^ t : Nat) : Int) * (d : Int) = ((2 ^ 52 : Nat) : Int) * (y.toRat.2 : Int) * (d : Int) := by
              calc
                y.toRat.1 * ((2 ^ t : Nat) : Int) * (d : Int) = (y.toRat.1 * (d : Int)) * ((2 ^ t : Nat) : Int) := by ac_rfl
                _ = (n * ((2 ^ t : Nat) : Int)) * (y.toRat.2 : Int) := by rw [hy_eq]; ac_rfl
                _ = ((2 ^ 52 : Nat) : Int) * (y.toRat.2 : Int) * (d : Int) := by rw [hn_eq]; ac_rfl
            have := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hdI) hm1
            omega
          · have hn_gt : ((2 ^ 52 : Nat) : Int) * (d : Int) < n * ((2 ^ t : Nat) : Int) := by omega
            have h1 : ((2 ^ 53 : Nat) : Int) * ((d : Int) * (y.toRat.2 : Int)) <
                n * (y.toRat.2 : Int) * ((2 ^ (t + 1) : Nat) : Int) := by
              have hmul := Int.mul_lt_mul_of_pos_right hn_gt (Int.mul_pos (by decide : (0 : Int) < 2) hdy)
              have hL : ((2 ^ 52 : Nat) : Int) * (d : Int) * (2 * (y.toRat.2 : Int)) =
                  ((2 ^ 53 : Nat) : Int) * ((d : Int) * (y.toRat.2 : Int)) := by
                rw [show ((2 ^ 53 : Nat) : Int) = 2 * ((2 ^ 52 : Nat) : Int) by decide]; ac_rfl
              have hR : n * ((2 ^ t : Nat) : Int) * (2 * (y.toRat.2 : Int)) =
                  n * (y.toRat.2 : Int) * ((2 ^ (t + 1) : Nat) : Int) := by
                rw [hpow1]; ac_rfl
              rw [hL, hR] at hmul; exact hmul
            have hy_u : y.toRat.1 * (d : Int) * ((2 ^ (t + 1) : Nat) : Int) ≤
                ((2 ^ 53 - 1 : Nat) : Int) * ((d : Int) * (y.toRat.2 : Int)) := by
              have hmul := Int.mul_le_mul_of_nonneg_right hy_prev (Int.le_of_lt hdI)
              have hL : y.toRat.1 * ((2 ^ (t + 1) : Nat) : Int) * (d : Int) =
                  y.toRat.1 * (d : Int) * ((2 ^ (t + 1) : Nat) : Int) := by ac_rfl
              have hR : ((2 ^ 53 - 1 : Nat) : Int) * (y.toRat.2 : Int) * (d : Int) =
                  ((2 ^ 53 - 1 : Nat) : Int) * ((d : Int) * (y.toRat.2 : Int)) := by ac_rfl
              rw [hL, hR] at hmul; exact hmul
            have h2 : (n * (y.toRat.2 : Int) - y.toRat.1 * (d : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤ (d : Int) * (y.toRat.2 : Int) := by
              have : (n * (y.toRat.2 : Int) - y.toRat.1 * (d : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤
                  ((y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)).natAbs : Int) * ((2 ^ (t + 1) : Nat) : Int) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
              omega
            rw [Int.sub_mul] at h2
            have hgap : ((2 ^ 53 : Nat) : Int) = ((2 ^ 53 - 1 : Nat) : Int) + 1 := by decide
            rw [hgap, Int.add_mul, Int.one_mul] at h1
            omega
  exact ⟨hyf, Int.le_antisymm hy_le hy_ge⟩

/-- Upper-half positive cell rounding: if `2^52 ≤ k < 2^53`, `1 ≤ t ≤ 62`, and
`(k + 1/2) * 2^(-t) < n/d < (k + 1 + 1/4) * 2^(-t)`, then `Fl.roundRat n d s = (k + 1) * 2^(-t)`. -/
theorem round64_cell_hi_pos (k t : Nat) (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 62)
    (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hlo : ((2 * k + 1 : Nat) : Int) * (d : Int) < 2 * n * ((2 ^ t : Nat) : Int))
    (hhi : 4 * n * ((2 ^ t : Nat) : Int) < ((4 * (k + 1) + 1 : Nat) : Int) * (d : Int)) :
    let y : F64 := Fl.roundRat n d s
    y.isfinite = true ∧ y.toRat.1 * ((2 ^ t : Nat) : Int) = ((k + 1 : Nat) : Int) * (y.toRat.2 : Int) := by
  have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have hn_pos : 0 < n := by
    have h1 : (0 : Int) < ((2 * k + 1 : Nat) : Int) * (d : Int) := Int.mul_pos (by omega) hdI
    by_cases h : 0 < n; · exact h
    · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show 2 * n ≤ 0 by omega) (Int.natCast_nonneg (2 ^ t)); omega
  have hpow1 : ((2 ^ (t + 1) : Nat) : Int) = 2 * ((2 ^ t : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
  by_cases htop : k = 2 ^ 53 - 1 ∧ ((2 ^ 53 : Nat) : Int) * (d : Int) ≤ n * ((2 ^ t : Nat) : Int)
  · rcases htop with ⟨hk_eq, hn_ge⟩
    subst hk_eq
    have hpow : ((2 ^ t : Nat) : Int) = 2 * ((2 ^ (t - 1) : Nat) : Int) := by
      rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
    have hres := round64_cell_lo_pos (2 ^ 52) (t - 1) (Nat.le_refl _) (by decide) (by omega) n d s hd
      (by
        rw [hpow] at hn_ge
        have hc : ((4 * 2 ^ 52 - 1 : Nat) : Int) < 2 * ((2 ^ 53 : Nat) : Int) := by decide
        have := Int.mul_lt_mul_of_pos_right hc hdI
        have a1 : 2 * (n * (2 * ((2 ^ (t - 1) : Nat) : Int))) = 4 * n * ((2 ^ (t - 1) : Nat) : Int) := by
          rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
        have a2 : 2 * (((2 ^ 53 : Nat) : Int) * (d : Int)) = 2 * ((2 ^ 53 : Nat) : Int) * (d : Int) := by ac_rfl
        omega)
      (by
        rw [hpow] at hhi
        have a1 : 4 * n * (2 * ((2 ^ (t - 1) : Nat) : Int)) = 4 * (2 * n * ((2 ^ (t - 1) : Nat) : Int)) := by ac_rfl
        rw [a1] at hhi
        have hc : ((4 * (2 ^ 53 - 1 + 1) + 1 : Nat) : Int) ≤ 4 * ((2 * 2 ^ 52 + 1 : Nat) : Int) := by decide
        have := Int.mul_le_mul_of_nonneg_right hc (Int.le_of_lt hdI)
        omega)
    refine ⟨hres.1, ?_⟩
    rw [hpow, show ((2 ^ 53 - 1 + 1 : Nat) : Int) = 2 * ((2 ^ 52 : Nat) : Int) by decide]
    have a1 : (Fl.roundRat n d s : F64).toRat.1 * (2 * ((2 ^ (t - 1) : Nat) : Int)) =
        2 * ((Fl.roundRat n d s : F64).toRat.1 * ((2 ^ (t - 1) : Nat) : Int)) := by ac_rfl
    rw [a1, hres.2]; ac_rfl
  · have hn_lt : n * ((2 ^ t : Nat) : Int) < ((2 ^ 53 : Nat) : Int) * (d : Int) := by
      by_cases hk_top : k = 2 ^ 53 - 1
      · by_cases hge : ((2 ^ 53 : Nat) : Int) * (d : Int) ≤ n * ((2 ^ t : Nat) : Int)
        · exact absurd ⟨hk_top, hge⟩ htop
        · omega
      · have hle : ((4 * (k + 1) + 1 : Nat) : Int) ≤ 4 * ((2 ^ 53 : Nat) : Int) := by omega
        have h1 := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hdI)
        have h4 : 4 * (n * ((2 ^ t : Nat) : Int)) < 4 * (((2 ^ 53 : Nat) : Int) * (d : Int)) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc]; omega
        omega
    have hcap : n.natAbs * 2 ^ (-(53 - (t : Int))).toNat < d * 2 ^ (53 - (t : Int)).toNat := by
      have hn_abs : (n.natAbs : Int) = n := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hn_pos)
      have hN : n.natAbs * 2 ^ t < d * 2 ^ 53 := Int.ofNat_lt.mp (by
        rw [Int.natCast_mul, Int.natCast_mul, hn_abs, Int.mul_comm (d : Int)]; exact hn_lt)
      by_cases h53 : t ≤ 53
      · rw [show (-(53 - (t : Int))).toNat = 0 by omega, show (53 - (t : Int)).toNat = 53 - t by omega, Nat.pow_zero, Nat.mul_one]
        have hpow : 2 ^ 53 = 2 ^ (53 - t) * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.mul_assoc] at hN; exact Nat.lt_of_mul_lt_mul_right hN
      · rw [show (-(53 - (t : Int))).toNat = t - 53 by omega, show (53 - (t : Int)).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
        have hpow : 2 ^ t = 2 ^ (t - 53) * 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.mul_assoc] at hN; exact Nat.lt_of_mul_lt_mul_right hN
    have herr := round64_err_int n d s (53 - (t : Int)) hd (by omega) (by omega) hcap
    let y : F64 := Fl.roundRat n d s
    have hyf : y.isfinite = true := herr.1
    have hdy : (0 : Int) < (y.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos y hyf)
    have he_i : (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)).natAbs * 2 ^ (t + 1) ≤ d * y.toRat.2 := by
      have he := herr.2
      rw [show (54 - (53 - (t : Int))).toNat = t + 1 by omega,
        show ((53 - (t : Int)) - 54).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at he
      exact he
    have heI := Int.ofNat_le.mpr he_i
    rw [Int.natCast_mul, Int.natCast_mul] at heI
    have hy_ge : ((k + 1 : Nat) : Int) * (y.toRat.2 : Int) ≤ y.toRat.1 * ((2 ^ t : Nat) : Int) := by
      apply no_f64_between_cell_pos k t hk1 hk2 (by omega) y hyf
      have h1 := Int.mul_lt_mul_of_pos_right hlo hdy
      have h2 : (n * (y.toRat.2 : Int) - y.toRat.1 * (d : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤ (d : Int) * (y.toRat.2 : Int) := by
        have : (n * (y.toRat.2 : Int) - y.toRat.1 * (d : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤
            ((y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)).natAbs : Int) * ((2 ^ (t + 1) : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
        omega
      rw [Int.sub_mul, hpow1] at h2
      have a1 : y.toRat.1 * (d : Int) * (2 * ((2 ^ t : Nat) : Int)) = 2 * (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (d : Int) := by ac_rfl
      have a2 : n * (y.toRat.2 : Int) * (2 * ((2 ^ t : Nat) : Int)) = 2 * n * ((2 ^ t : Nat) : Int) * (y.toRat.2 : Int) := by ac_rfl
      have a3 : ((2 * k + 1 : Nat) : Int) * (d : Int) * (y.toRat.2 : Int) =
          2 * ((k : Int) * (y.toRat.2 : Int)) * (d : Int) + (d : Int) * (y.toRat.2 : Int) := by
        rw [show ((2 * k + 1 : Nat) : Int) = 2 * (k : Int) + 1 by omega, Int.add_mul, Int.add_mul, Int.one_mul]
        congr 1; ac_rfl
      rw [a1, a2] at h2; rw [a3] at h1
      have hlt2 : 2 * ((k : Int) * (y.toRat.2 : Int)) * (d : Int) < 2 * (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (d : Int) := by omega
      have := (Int.mul_lt_mul_right hdI).mp hlt2
      omega
    have hy_le : y.toRat.1 * ((2 ^ t : Nat) : Int) ≤ ((k + 1 : Nat) : Int) * (y.toRat.2 : Int) := by
      by_cases hk_lt : k + 1 < 2 ^ 53
      · apply no_f64_between_cell_pos_lt (k + 1) t (by omega) hk_lt (by omega) y hyf
        have h1 := Int.mul_lt_mul_of_pos_right hhi hdy
        have h2 : (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤ (d : Int) * (y.toRat.2 : Int) := by
          have : (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤
              ((y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)).natAbs : Int) * ((2 ^ (t + 1) : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
          omega
        have h2' := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 2)
        rw [Int.sub_mul, Int.mul_sub, hpow1] at h2'
        have a1 : 2 * (y.toRat.1 * (d : Int) * (2 * ((2 ^ t : Nat) : Int))) = 4 * (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (d : Int) := by
          rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
        have a2 : 2 * (n * (y.toRat.2 : Int) * (2 * ((2 ^ t : Nat) : Int))) = 4 * n * ((2 ^ t : Nat) : Int) * (y.toRat.2 : Int) := by
          rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
        have a3 : ((4 * (k + 1) + 1 : Nat) : Int) * (d : Int) * (y.toRat.2 : Int) =
            (4 * ((k + 1 : Nat) : Int) + 1) * ((d : Int) * (y.toRat.2 : Int)) := by
          rw [show ((4 * (k + 1) + 1 : Nat) : Int) = 4 * ((k + 1 : Nat) : Int) + 1 by omega]; ac_rfl
        have a4 : 4 * (((k + 1 + 1 : Nat) : Int) * (y.toRat.2 : Int)) * (d : Int) =
            (4 * ((k + 1 : Nat) : Int) + 4) * ((d : Int) * (y.toRat.2 : Int)) := by
          rw [show ((k + 1 + 1 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 by omega, Int.add_mul, Int.mul_add, Int.add_mul, Int.add_mul, Int.one_mul]
          congr 1 <;> ac_rfl
        rw [a1, a2] at h2'; rw [a3] at h1
        have hp := Int.mul_pos hdI hdy
        have hlt4 : 4 * (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (d : Int) < 4 * (((k + 1 + 1 : Nat) : Int) * (y.toRat.2 : Int)) * (d : Int) := by
          rw [a4]; rw [Int.add_mul] at h1 ⊢; omega
        have := (Int.mul_lt_mul_right hdI).mp hlt4
        omega
      · have hk_eq : k + 1 = 2 ^ 53 := by omega
        rw [hk_eq]
        have hpow : ((2 ^ t : Nat) : Int) = 2 * ((2 ^ (t - 1) : Nat) : Int) := by
          rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
        have hle_prev := no_f64_between_cell_pos_lt (2 ^ 52) (t - 1) (Nat.le_refl _) (by decide) (by omega) y hyf (by
          have h1 := Int.mul_lt_mul_of_pos_right hn_lt hdy
          have h2 : (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤ (d : Int) * (y.toRat.2 : Int) := by
            have : (y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)) * ((2 ^ (t + 1) : Nat) : Int) ≤
                ((y.toRat.1 * (d : Int) - n * (y.toRat.2 : Int)).natAbs : Int) * ((2 ^ (t + 1) : Nat) : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
            omega
          rw [Int.sub_mul, show ((2 ^ (t + 1) : Nat) : Int) = 4 * ((2 ^ (t - 1) : Nat) : Int) by
            rw [show t + 1 = (t - 1) + 2 by omega, Nat.pow_add, Nat.mul_comm, Int.natCast_mul]; rfl] at h2
          rw [hpow] at h1
          have a1 : y.toRat.1 * (d : Int) * (4 * ((2 ^ (t - 1) : Nat) : Int)) = 4 * (y.toRat.1 * ((2 ^ (t - 1) : Nat) : Int)) * (d : Int) := by ac_rfl
          have a2 : n * (y.toRat.2 : Int) * (4 * ((2 ^ (t - 1) : Nat) : Int)) = 2 * (n * (2 * ((2 ^ (t - 1) : Nat) : Int)) * (y.toRat.2 : Int)) := by
            rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
          have a3 : 4 * (((2 ^ 52 + 1 : Nat) : Int) * (y.toRat.2 : Int)) * (d : Int) =
              2 * (((2 ^ 53 : Nat) : Int) * (d : Int) * (y.toRat.2 : Int)) + 4 * ((d : Int) * (y.toRat.2 : Int)) := by
            rw [show ((2 ^ 52 + 1 : Nat) : Int) = ((2 ^ 52 : Nat) : Int) + 1 by decide,
              show ((2 ^ 53 : Nat) : Int) = 2 * ((2 ^ 52 : Nat) : Int) by decide,
              Int.add_mul, Int.mul_add, Int.add_mul, Int.one_mul]
            congr 1
            · rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
            · ac_rfl
          rw [a1, a2] at h2
          have hp := Int.mul_pos hdI hdy
          have hlt4 : 4 * (y.toRat.1 * ((2 ^ (t - 1) : Nat) : Int)) * (d : Int) <
              4 * (((2 ^ 52 + 1 : Nat) : Int) * (y.toRat.2 : Int)) * (d : Int) := by rw [a3]; omega
          have := (Int.mul_lt_mul_right hdI).mp hlt4
          omega)
        rw [hpow, show ((2 ^ 53 : Nat) : Int) = 2 * ((2 ^ 52 : Nat) : Int) by decide]
        have a1 : y.toRat.1 * (2 * ((2 ^ (t - 1) : Nat) : Int)) = 2 * (y.toRat.1 * ((2 ^ (t - 1) : Nat) : Int)) := by ac_rfl
        have a2 : 2 * ((2 ^ 52 : Nat) : Int) * (y.toRat.2 : Int) = 2 * (((2 ^ 52 : Nat) : Int) * (y.toRat.2 : Int)) := by ac_rfl
        rw [a1, a2]; omega
    exact ⟨hyf, Int.le_antisymm hy_le hy_ge⟩

/-- Exact negation equivariance of `Fl.roundRat` on rational values (ignores sign of zero). -/
theorem round64_neg_toRat (n : Int) (d : Nat) (s s' : Bool) (hd : 0 < d) :
    (Fl.roundRat (-n) d s' : F64).isfinite = (Fl.roundRat n d s : F64).isfinite ∧
    (Fl.roundRat (-n) d s' : F64).toRat =
      (-(Fl.roundRat n d s : F64).toRat.1, (Fl.roundRat n d s : F64).toRat.2) := by
  by_cases hn0 : n = 0
  · subst n
    simp only [Int.neg_zero, Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_false, ite_true]
    cases s <;> cases s' <;> decide
  · have hneg_eq : (Fl.roundRat (-n) d s' : F64) = (Fl.roundRat n d s : F64).neg := by
      have hne : -n ≠ 0 := by omega
      have hne_lt : decide (-n < 0) = !decide (n < 0) := by
        by_cases h : n < 0 <;> simp [h, show ¬ (-n < 0) ↔ 0 ≤ -n by omega] <;> omega
      simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, hn0, hne, ite_false, Int.natAbs_neg, hne_lt]
      split
      · cases decide (n < 0) <;> decide
      · split
        · cases decide (n < 0) <;> decide
        · let q := RationalError.roundedPayload n.natAbs d (RationalError.roundingScale double n d)
          let k := RationalError.roundingScale double n d
          change Fl.packRounded (!decide (n < 0)) q k = (Fl.packRounded (decide (n < 0)) q k : F64).neg
          by_cases hq0 : q = 0
          · simp only [Fl.packRounded, beq_iff_eq, hq0, ite_true]; cases decide (n < 0) <;> decide
          · unfold Fl.packRounded
            simp only [beq_iff_eq, hq0, ite_false]
            let m0 := if q ≥ 2 ^ (double.sb + 1) then q / 2 else q
            let p := if q ≥ 2 ^ (double.sb + 1) then k + 1 else k
            change (if p + double.bias + double.sb ≥ double.emax then Fl.inf (!decide (n < 0))
              else Fl.ofBits ((if (!decide (n < 0)) = true then 2 ^ (double.eb + double.sb) else 0) +
                if m0 < 2 ^ double.sb then m0 else (p + double.bias + double.sb).toNat * 2 ^ double.sb + (m0 - 2 ^ double.sb))) =
              (if p + double.bias + double.sb ≥ double.emax then Fl.inf (decide (n < 0))
              else Fl.ofBits ((if decide (n < 0) = true then 2 ^ (double.eb + double.sb) else 0) +
                if m0 < 2 ^ double.sb then m0 else (p + double.bias + double.sb).toNat * 2 ^ double.sb + (m0 - 2 ^ double.sb))).neg
            by_cases hov : p + double.bias + double.sb ≥ double.emax
            · simp only [hov, ite_true]; cases decide (n < 0) <;> decide
            · simp only [hov, ite_false]
              have hpay_lt : (if m0 < 2 ^ double.sb then m0
                  else (p + double.bias + double.sb).toNat * 2 ^ double.sb + (m0 - 2 ^ double.sb)) < 2 ^ (double.eb + double.sb) := by
                have hq_le : q ≤ 2 ^ (double.sb + 1) :=
                  RationalScale.scaled_roundQuotient_bound n.natAbs d double.sb k hd (by unfold k RationalError.roundingScale; omega)
                have hm0_lt : m0 < 2 ^ (double.sb + 1) := by
                  dsimp [m0]; split
                  · have : q = 2 ^ (double.sb + 1) := by omega
                    rw [this]; decide
                  · omega
                split
                · exact Nat.lt_trans (by assumption) (by decide)
                · have hexp_le : (p + double.bias + double.sb).toNat ≤ 2046 := by
                    change (p + 1023 + 52).toNat ≤ 2046
                    change ¬ (p + 1023 + 52 ≥ 2047) at hov
                    omega
                  have h1 : (p + double.bias + double.sb).toNat * 2 ^ 52 + (m0 - 2 ^ 52) < 2047 * 2 ^ 52 := by
                    have h2 : m0 - 2 ^ 52 < 2 ^ 52 := by change m0 < 2 ^ 53 at hm0_lt; omega
                    have h3 := Nat.mul_le_mul_right (2 ^ 52) hexp_le; omega
                  exact Nat.lt_trans h1 (by decide)
              generalize (if m0 < 2 ^ double.sb then m0
                else (p + double.bias + double.sb).toNat * 2 ^ double.sb + (m0 - 2 ^ double.sb)) = pay at hpay_lt ⊢
              change pay < 2 ^ 63 at hpay_lt
              cases decide (n < 0)
              · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
                have htb : (Fl.ofBits (f := FTy.f64.fmt) pay).toBits = pay := by
                  unfold Fl.toBits Fl.ofBits; change pay % 2 ^ 64 = pay
                  exact Nat.mod_eq_of_lt (by omega)
                have hsb : (Fl.ofBits (f := FTy.f64.fmt) pay).signbit = false := by
                  unfold Fl.signbit; rw [htb]; exact decide_eq_false (by change ¬ (pay ≥ 2 ^ 63); omega)
                unfold Fl.neg; rw [hsb, if_neg (by decide), htb]
                change Fl.ofBits (2 ^ 63 + pay) = Fl.ofBits (pay + 2 ^ 63)
                rw [Nat.add_comm]
              · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
                have htb : (Fl.ofBits (f := FTy.f64.fmt) (2 ^ (double.eb + double.sb) + pay)).toBits =
                    2 ^ (double.eb + double.sb) + pay := by
                  unfold Fl.toBits Fl.ofBits; change (2 ^ 63 + pay) % 2 ^ 64 = 2 ^ 63 + pay
                  exact Nat.mod_eq_of_lt (by omega)
                have hsb : (Fl.ofBits (f := FTy.f64.fmt) (2 ^ (double.eb + double.sb) + pay)).signbit = true := by
                  unfold Fl.signbit; rw [htb]; exact decide_eq_true (by change 2 ^ 63 + pay ≥ 2 ^ 63; omega)
                unfold Fl.neg; rw [hsb, if_pos rfl, htb]
                change Fl.ofBits pay = Fl.ofBits (2 ^ 63 + pay - 2 ^ 63)
                rw [Nat.add_sub_cancel_left]
    rw [hneg_eq, DivisionZero.neg_finite .f64]
    refine ⟨rfl, ?_⟩
    cases hf : (Fl.roundRat n d s : F64).isfinite
    · have hnf : (Fl.roundRat n d s : F64).neg.isfinite = false := by rw [DivisionZero.neg_finite .f64, hf]
      simp only [Fl.toRat, hf, hnf, Bool.not_false, ite_true, Int.neg_zero]
    · exact RemainderSigned.neg_toRat .f64 _ hf

theorem round64_cell_lo_neg (k t : Nat) (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53) (ht : t ≤ 62)
    (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hlo : -((2 * k + 1 : Nat) : Int) * (d : Int) < 2 * n * ((2 ^ t : Nat) : Int))
    (hhi : 4 * n * ((2 ^ t : Nat) : Int) < -((4 * k - 1 : Nat) : Int) * (d : Int)) :
    let y : F64 := Fl.roundRat n d s
    y.isfinite = true ∧ y.toRat.1 * ((2 ^ t : Nat) : Int) = -(k : Int) * (y.toRat.2 : Int) := by
  have hpos := round64_cell_lo_pos k t hk1 hk2 ht (-n) d (!s) hd
    (by rw [Int.mul_neg, Int.neg_mul]; rw [Int.neg_mul] at hhi; omega)
    (by rw [Int.mul_neg, Int.neg_mul]; rw [Int.neg_mul] at hlo; omega)
  have hneg := round64_neg_toRat n d s (!s) hd
  refine ⟨by rw [← hneg.1]; exact hpos.1, ?_⟩
  have h2 := hpos.2
  rw [hneg.2] at h2; dsimp only at h2
  rw [Int.neg_mul] at h2; rw [Int.neg_mul]; omega

theorem round64_cell_hi_neg (k t : Nat) (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 62)
    (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hlo : -((4 * (k + 1) + 1 : Nat) : Int) * (d : Int) < 4 * n * ((2 ^ t : Nat) : Int))
    (hhi : 2 * n * ((2 ^ t : Nat) : Int) < -((2 * k + 1 : Nat) : Int) * (d : Int)) :
    let y : F64 := Fl.roundRat n d s
    y.isfinite = true ∧ y.toRat.1 * ((2 ^ t : Nat) : Int) = -((k + 1 : Nat) : Int) * (y.toRat.2 : Int) := by
  have hpos := round64_cell_hi_pos k t hk1 hk2 ht1 ht2 (-n) d (!s) hd
    (by rw [Int.mul_neg, Int.neg_mul]; rw [Int.neg_mul] at hhi; omega)
    (by rw [Int.mul_neg, Int.neg_mul]; rw [Int.neg_mul] at hlo; omega)
  have hneg := round64_neg_toRat n d s (!s) hd
  refine ⟨by rw [← hneg.1]; exact hpos.1, ?_⟩
  have h2 := hpos.2
  rw [hneg.2] at h2; dsimp only at h2
  rw [Int.neg_mul] at h2; rw [Int.neg_mul]; omega

/-- One-shot positive nearest-cell optimality: if `y = Fl.roundRat N D s` approximates `[rLo, rHi]`
within `2^(-errBits)` and `[rLo, rHi]` lies in `[k * 2^(-t), (k+1) * 2^(-t)]` at distance
`≥ 2^(-marginBits)` from the midpoint `(k + 1/2) * 2^(-t)` (with `marginBits < errBits` and
`t + 2 < errBits`), then `NoWorseErr x y z q` for EVERY finite `z`. -/
theorem noWorseErr_of_approx_cell_pos (x z : F64) (q : Int)
    (N : Int) (D : Nat) (s : Bool) (k t marginBits errBits : Nat)
    (hx : x.isfinite = true) (hz : z.isfinite = true) (hD : 0 < D)
    (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53) (ht1 : 1 ≤ t) (ht2 : t ≤ 62)
    (hm_lt_e : marginBits < errBits) (ht_lt_e : t + 2 < errBits) (he_le : errBits ≤ piCertBits)
    (hrLo_ge : (k : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) ≤
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int))
    (hrHi_le : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) ≤
      ((k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int))
    (hsep :
      (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) +
          ((x.toRat.2 * 2 ^ (piCertBits - marginBits) : Nat) : Int)) * 2 ≤
        ((2 * k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) ∨
      ((2 * k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) +
          2 * ((x.toRat.2 * 2 ^ (piCertBits - marginBits) : Nat) : Int) ≤
        2 * (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)))
    (hN_lo : (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (D : Int) -
        N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
      ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int))
    (hN_hi : N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (D : Int) ≤
      ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int)) :
    NoWorseErr x (Fl.roundRat N D s) z q := by
  let rLo := x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)
  let rHi := x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
  have hDI : (0 : Int) < (D : Int) := Int.natCast_pos.mpr hD
  have hpow_t : 2 ^ piCertBits = 2 ^ t * 2 ^ (piCertBits - t) := by rw [← Nat.pow_add]; congr 1; omega
  have hpow_m : 2 ^ (piCertBits - errBits) * 2 ≤ 2 ^ (piCertBits - marginBits) := by
    rw [show 2 ^ (piCertBits - errBits) * 2 = 2 ^ (piCertBits - errBits + 1) by rw [Nat.pow_succ]]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_q : 4 * 2 ^ (piCertBits - errBits) < 2 ^ (piCertBits - t) := by
    rw [show 4 * 2 ^ (piCertBits - errBits) = 2 ^ (piCertBits - errBits + 2) by
      rw [Nat.pow_add, Nat.mul_comm]]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hscale_pos : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
  rcases hsep with hL | hR
  · -- Left half: `N/D ∈ ((k - 1/4) * 2^(-t), (k + 1/2) * 2^(-t))`, so `y = k * 2^(-t)`!
    have hlo_N : ((4 * k - 1 : Nat) : Int) * (D : Int) < 4 * N * ((2 ^ t : Nat) : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hrLo_ge (Int.le_of_lt hDI)
      have h2 : 4 * ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int) <
          (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
        have hlt := Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hpow_q) (Int.mul_pos hDI hdx)
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul x.toRat.2]
        rw [Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl] at hlt
        have a1 : (D : Int) * (x.toRat.2 : Int) * (4 * ((2 ^ (piCertBits - errBits) : Nat) : Int)) =
            4 * ((D : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - errBits) : Nat) : Int)) := by ac_rfl
        have a2 : (D : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - t) : Nat) : Int) =
            (D : Int) * ((x.toRat.2 : Int) * ((2 ^ (piCertBits - t) : Nat) : Int)) := by ac_rfl
        rw [a1, a2] at hlt; exact hlt
      have h3 : ((4 * k - 1 : Nat) : Int) * (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) <
          4 * N * ((2 ^ t : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
        have s1 : 4 * N * ((2 ^ t : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
            4 * (N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)) := by
          rw [hpow_t, Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ t)]; ac_rfl
        have s2 : ((4 * k - 1 : Nat) : Int) * (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
            4 * ((k : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) * (D : Int)) -
              (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
          rw [show ((4 * k - 1 : Nat) : Int) = 4 * (k : Int) - 1 by omega, Int.sub_mul, Int.sub_mul, Int.one_mul]
          congr 1; ac_rfl
        rw [s1, s2]; omega
      exact (Int.mul_lt_mul_right hscale_pos).mp h3
    have hhi_N : 2 * N * ((2 ^ t : Nat) : Int) < ((2 * k + 1 : Nat) : Int) * (D : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hL (Int.le_of_lt hDI)
      have h2 : 2 * ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int) <
          2 * ((x.toRat.2 * 2 ^ (piCertBits - marginBits) : Nat) : Int) * (D : Int) := by
        have hlt_p : 2 ^ (piCertBits - errBits) < 2 ^ (piCertBits - marginBits) :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        have hlt := Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hlt_p) (Int.mul_pos (by decide : (0 : Int) < 2) (Int.mul_pos hDI hdx))
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul x.toRat.2]
        have a1 : 2 * ((D : Int) * (x.toRat.2 : Int)) * ((2 ^ (piCertBits - errBits) : Nat) : Int) =
            2 * ((D : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - errBits) : Nat) : Int)) := by ac_rfl
        have a2 : 2 * ((D : Int) * (x.toRat.2 : Int)) * ((2 ^ (piCertBits - marginBits) : Nat) : Int) =
            2 * ((x.toRat.2 : Int) * ((2 ^ (piCertBits - marginBits) : Nat) : Int)) * (D : Int) := by ac_rfl
        rw [a1, a2] at hlt; exact hlt
      have h3 : 2 * N * ((2 ^ t : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) <
          ((2 * k + 1 : Nat) : Int) * (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
        have s1 : 2 * N * ((2 ^ t : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
            2 * (N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)) := by
          rw [hpow_t, Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ t)]; ac_rfl
        have s2 : ((2 * k + 1 : Nat) : Int) * (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
            ((2 * k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) * (D : Int) := by ac_rfl
        have s3 : (rHi + ((x.toRat.2 * 2 ^ (piCertBits - marginBits) : Nat) : Int)) * 2 * (D : Int) =
            2 * (rHi * (D : Int)) + 2 * ((x.toRat.2 * 2 ^ (piCertBits - marginBits) : Nat) : Int) * (D : Int) := by
          rw [Int.add_mul, Int.add_mul]; congr 1 <;> ac_rfl
        rw [s3] at h1; rw [s1, s2]; dsimp only [rHi] at h1; omega
      exact (Int.mul_lt_mul_right hscale_pos).mp h3
    have hy := round64_cell_lo_pos k t hk1 hk2 ht2 N D s hD hlo_N hhi_N
    let y : F64 := Fl.roundRat N D s
    have hdy : (0 : Int) < (y.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos y hy.1)
    have hdz : (0 : Int) < (z.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos z hz)
    apply noWorseErr_of_bracket x y z q hx hy.1 hz
    · intro hgt
      have hz_gt : (k : Int) * (z.toRat.2 : Int) < z.toRat.1 * ((2 ^ t : Nat) : Int) := by
        have hmul := Int.mul_lt_mul_of_pos_right hgt (Int.natCast_pos.mpr (Nat.two_pow_pos t))
        have a1 : y.toRat.1 * (z.toRat.2 : Int) * ((2 ^ t : Nat) : Int) =
            (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (z.toRat.2 : Int) := by ac_rfl
        have a2 : z.toRat.1 * (y.toRat.2 : Int) * ((2 ^ t : Nat) : Int) =
            (z.toRat.1 * ((2 ^ t : Nat) : Int)) * (y.toRat.2 : Int) := by ac_rfl
        rw [a1, a2, hy.2] at hmul
        have a3 : (k : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) =
            ((k : Int) * (z.toRat.2 : Int)) * (y.toRat.2 : Int) := by ac_rfl
        rw [a3] at hmul; exact (Int.mul_lt_mul_right hdy).mp hmul
      have hz_ge := no_f64_between_cell_pos k t hk1 hk2 (by omega) z hz hz_gt
      have hsum_ge : ((2 * k + 1 : Nat) : Int) * ((y.toRat.2 * z.toRat.2 : Nat) : Int) ≤
          (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((2 ^ t : Nat) : Int) := by
        have h1 := Int.mul_le_mul_of_nonneg_right hz_ge (Int.le_of_lt hdy)
        rw [Int.add_mul]
        have a1 : y.toRat.1 * (z.toRat.2 : Int) * ((2 ^ t : Nat) : Int) = (k : Int) * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) := by
          calc
            _ = (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (z.toRat.2 : Int) := by ac_rfl
            _ = (k : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) := by rw [hy.2]
            _ = _ := by ac_rfl
        have a2 : z.toRat.1 * (y.toRat.2 : Int) * ((2 ^ t : Nat) : Int) = z.toRat.1 * ((2 ^ t : Nat) : Int) * (y.toRat.2 : Int) := by ac_rfl
        have a3 : ((k + 1 : Nat) : Int) * (z.toRat.2 : Int) * (y.toRat.2 : Int) = ((k + 1 : Nat) : Int) * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) := by ac_rfl
        have a4 : ((2 * k + 1 : Nat) : Int) = ((k + 1 : Nat) : Int) + (k : Int) := by omega
        rw [a1, a2, a4, Int.natCast_mul y.toRat.2, Int.add_mul]; rw [a3] at h1; omega
      have hrHi_lt : 2 * rHi < ((2 * k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
        have hm_pos : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - marginBits) : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
        dsimp only [rHi]; omega
      have hA := Int.mul_lt_mul_of_pos_right hrHi_lt (Int.mul_pos hdy hdz)
      have hB := Int.mul_le_mul_of_nonneg_right hsum_ge (Int.le_of_lt hscale_pos)
      have s1 : (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((2 ^ t : Nat) : Int) *
          ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
          (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
        rw [hpow_t, Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ t)]; ac_rfl
      have s2 : ((2 * k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) =
          ((2 * k + 1 : Nat) : Int) * ((y.toRat.2 * z.toRat.2 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
        rw [Int.natCast_mul y.toRat.2]; ac_rfl
      have s3 : 2 * rHi * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) = 2 * rHi * ((y.toRat.2 * z.toRat.2 : Nat) : Int) := by
        rw [Int.natCast_mul y.toRat.2]
      rw [s1] at hB; rw [s2, s3] at hA; dsimp only [rHi] at hA; omega
    · intro hlt
      have hz_lt : z.toRat.1 * ((2 ^ t : Nat) : Int) < (k : Int) * (z.toRat.2 : Int) := by
        have hmul := Int.mul_lt_mul_of_pos_right hlt (Int.natCast_pos.mpr (Nat.two_pow_pos t))
        have a1 : y.toRat.1 * (z.toRat.2 : Int) * ((2 ^ t : Nat) : Int) =
            (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (z.toRat.2 : Int) := by ac_rfl
        have a2 : z.toRat.1 * (y.toRat.2 : Int) * ((2 ^ t : Nat) : Int) =
            (z.toRat.1 * ((2 ^ t : Nat) : Int)) * (y.toRat.2 : Int) := by ac_rfl
        rw [a1, a2, hy.2] at hmul
        have a3 : (k : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) =
            ((k : Int) * (z.toRat.2 : Int)) * (y.toRat.2 : Int) := by ac_rfl
        rw [a3] at hmul; exact (Int.mul_lt_mul_right hdy).mp hmul
      have hsum_lt : (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((2 ^ t : Nat) : Int) <
          (2 * (k : Int)) * ((y.toRat.2 * z.toRat.2 : Nat) : Int) := by
        have h1 := Int.mul_lt_mul_of_pos_right hz_lt hdy
        rw [Int.add_mul]
        have a1 : y.toRat.1 * (z.toRat.2 : Int) * ((2 ^ t : Nat) : Int) = (k : Int) * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) := by
          calc
            _ = (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (z.toRat.2 : Int) := by ac_rfl
            _ = (k : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) := by rw [hy.2]
            _ = _ := by ac_rfl
        have a2 : z.toRat.1 * (y.toRat.2 : Int) * ((2 ^ t : Nat) : Int) = z.toRat.1 * ((2 ^ t : Nat) : Int) * (y.toRat.2 : Int) := by ac_rfl
        have a3 : (k : Int) * (z.toRat.2 : Int) * (y.toRat.2 : Int) = (k : Int) * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) := by ac_rfl
        rw [a1, a2, Int.natCast_mul y.toRat.2]; rw [a3] at h1; rw [show 2 * (k : Int) = (k : Int) + (k : Int) by omega, Int.add_mul]; omega
      have hA := Int.mul_lt_mul_of_pos_right hsum_lt hscale_pos
      have hB := Int.mul_le_mul_of_nonneg_right hrLo_ge (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (Int.mul_nonneg (Int.le_of_lt hdy) (Int.le_of_lt hdz)))
      have s1 : (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((2 ^ t : Nat) : Int) *
          ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
          (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
        rw [hpow_t, Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ t)]; ac_rfl
      have s2 : 2 * (k : Int) * ((y.toRat.2 * z.toRat.2 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
          (k : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) * (2 * ((y.toRat.2 : Int) * (z.toRat.2 : Int))) := by
        rw [Int.natCast_mul y.toRat.2]; ac_rfl
      have s3 : rLo * (2 * ((y.toRat.2 : Int) * (z.toRat.2 : Int))) = 2 * rLo * ((y.toRat.2 * z.toRat.2 : Nat) : Int) := by
        rw [Int.natCast_mul y.toRat.2]; ac_rfl
      rw [s1, s2] at hA; rw [s3] at hB; dsimp only [rLo] at hB; omega
  · -- Right half: `N/D ∈ ((k + 1/2) * 2^(-t), (k + 1 + 1/4) * 2^(-t))`, so `y = (k + 1) * 2^(-t)`!
    have hlo_N : ((2 * k + 1 : Nat) : Int) * (D : Int) < 2 * N * ((2 ^ t : Nat) : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hR (Int.le_of_lt hDI)
      have h2 : 2 * ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int) <
          2 * ((x.toRat.2 * 2 ^ (piCertBits - marginBits) : Nat) : Int) * (D : Int) := by
        have hlt_p : 2 ^ (piCertBits - errBits) < 2 ^ (piCertBits - marginBits) :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        have hlt := Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hlt_p) (Int.mul_pos (by decide : (0 : Int) < 2) (Int.mul_pos hDI hdx))
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul x.toRat.2]
        have a1 : 2 * ((D : Int) * (x.toRat.2 : Int)) * ((2 ^ (piCertBits - errBits) : Nat) : Int) =
            2 * ((D : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - errBits) : Nat) : Int)) := by ac_rfl
        have a2 : 2 * ((D : Int) * (x.toRat.2 : Int)) * ((2 ^ (piCertBits - marginBits) : Nat) : Int) =
            2 * ((x.toRat.2 : Int) * ((2 ^ (piCertBits - marginBits) : Nat) : Int)) * (D : Int) := by ac_rfl
        rw [a1, a2] at hlt; exact hlt
      have h3 : ((2 * k + 1 : Nat) : Int) * (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) <
          2 * N * ((2 ^ t : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
        have s1 : 2 * N * ((2 ^ t : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
            2 * (N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)) := by
          rw [hpow_t, Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ t)]; ac_rfl
        have s2 : ((2 * k + 1 : Nat) : Int) * (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
            ((2 * k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) * (D : Int) := by ac_rfl
        rw [Int.add_mul, show 2 * rLo * (D : Int) = 2 * (rLo * (D : Int)) by ac_rfl] at h1
        rw [s1, s2]; dsimp only [rLo] at h1; omega
      exact (Int.mul_lt_mul_right hscale_pos).mp h3
    have hhi_N : 4 * N * ((2 ^ t : Nat) : Int) < ((4 * (k + 1) + 1 : Nat) : Int) * (D : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hrHi_le (Int.le_of_lt hDI)
      have h2 : 4 * ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int) <
          (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
        have hlt := Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hpow_q) (Int.mul_pos hDI hdx)
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul x.toRat.2]
        rw [Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl] at hlt
        have a1 : (D : Int) * (x.toRat.2 : Int) * (4 * ((2 ^ (piCertBits - errBits) : Nat) : Int)) =
            4 * ((D : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - errBits) : Nat) : Int)) := by ac_rfl
        have a2 : (D : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - t) : Nat) : Int) =
            (D : Int) * ((x.toRat.2 : Int) * ((2 ^ (piCertBits - t) : Nat) : Int)) := by ac_rfl
        rw [a1, a2] at hlt; exact hlt
      have h3 : 4 * N * ((2 ^ t : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) <
          ((4 * (k + 1) + 1 : Nat) : Int) * (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
        have s1 : 4 * N * ((2 ^ t : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
            4 * (N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)) := by
          rw [hpow_t, Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ t)]; ac_rfl
        have s2 : ((4 * (k + 1) + 1 : Nat) : Int) * (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
            4 * (((k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) * (D : Int)) +
              (D : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
          rw [show ((4 * (k + 1) + 1 : Nat) : Int) = 4 * ((k + 1 : Nat) : Int) + 1 by omega, Int.add_mul, Int.add_mul, Int.one_mul]
          congr 1; ac_rfl
        rw [s1, s2]; omega
      exact (Int.mul_lt_mul_right hscale_pos).mp h3
    have hy := round64_cell_hi_pos k t hk1 hk2 ht1 ht2 N D s hD hlo_N hhi_N
    let y : F64 := Fl.roundRat N D s
    have hdy : (0 : Int) < (y.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos y hy.1)
    have hdz : (0 : Int) < (z.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos z hz)
    apply noWorseErr_of_bracket x y z q hx hy.1 hz
    · intro hgt
      have hz_gt : ((k + 1 : Nat) : Int) * (z.toRat.2 : Int) < z.toRat.1 * ((2 ^ t : Nat) : Int) := by
        have hmul := Int.mul_lt_mul_of_pos_right hgt (Int.natCast_pos.mpr (Nat.two_pow_pos t))
        have a1 : y.toRat.1 * (z.toRat.2 : Int) * ((2 ^ t : Nat) : Int) =
            (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (z.toRat.2 : Int) := by ac_rfl
        have a2 : z.toRat.1 * (y.toRat.2 : Int) * ((2 ^ t : Nat) : Int) =
            (z.toRat.1 * ((2 ^ t : Nat) : Int)) * (y.toRat.2 : Int) := by ac_rfl
        rw [a1, a2, hy.2] at hmul
        have a3 : ((k + 1 : Nat) : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) =
            (((k + 1 : Nat) : Int) * (z.toRat.2 : Int)) * (y.toRat.2 : Int) := by ac_rfl
        rw [a3] at hmul; exact (Int.mul_lt_mul_right hdy).mp hmul
      have hsum_gt : (2 * ((k + 1 : Nat) : Int)) * ((y.toRat.2 * z.toRat.2 : Nat) : Int) <
          (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((2 ^ t : Nat) : Int) := by
        have h1 := Int.mul_lt_mul_of_pos_right hz_gt hdy
        rw [Int.add_mul]
        have a1 : y.toRat.1 * (z.toRat.2 : Int) * ((2 ^ t : Nat) : Int) = ((k + 1 : Nat) : Int) * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) := by
          calc
            _ = (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (z.toRat.2 : Int) := by ac_rfl
            _ = ((k + 1 : Nat) : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) := by rw [hy.2]
            _ = _ := by ac_rfl
        have a2 : z.toRat.1 * (y.toRat.2 : Int) * ((2 ^ t : Nat) : Int) = z.toRat.1 * ((2 ^ t : Nat) : Int) * (y.toRat.2 : Int) := by ac_rfl
        have a3 : ((k + 1 : Nat) : Int) * (z.toRat.2 : Int) * (y.toRat.2 : Int) = ((k + 1 : Nat) : Int) * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) := by ac_rfl
        rw [a1, a2, Int.natCast_mul y.toRat.2]; rw [a3] at h1; rw [show 2 * ((k + 1 : Nat) : Int) = ((k + 1 : Nat) : Int) + ((k + 1 : Nat) : Int) by omega, Int.add_mul]; omega
      have hA := Int.mul_lt_mul_of_pos_right hsum_gt hscale_pos
      have hB := Int.mul_le_mul_of_nonneg_right hrHi_le (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (Int.mul_nonneg (Int.le_of_lt hdy) (Int.le_of_lt hdz)))
      have s1 : (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((2 ^ t : Nat) : Int) *
          ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
          (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
        rw [hpow_t, Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ t)]; ac_rfl
      have s2 : 2 * ((k + 1 : Nat) : Int) * ((y.toRat.2 * z.toRat.2 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
          ((k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) * (2 * ((y.toRat.2 : Int) * (z.toRat.2 : Int))) := by
        rw [Int.natCast_mul y.toRat.2]; ac_rfl
      have s3 : rHi * (2 * ((y.toRat.2 : Int) * (z.toRat.2 : Int))) = 2 * rHi * ((y.toRat.2 * z.toRat.2 : Nat) : Int) := by
        rw [Int.natCast_mul y.toRat.2]; ac_rfl
      rw [s1, s2] at hA; rw [s3] at hB; dsimp only [rHi] at hB; omega
    · intro hlt
      have hz_lt : z.toRat.1 * ((2 ^ t : Nat) : Int) < ((k + 1 : Nat) : Int) * (z.toRat.2 : Int) := by
        have hmul := Int.mul_lt_mul_of_pos_right hlt (Int.natCast_pos.mpr (Nat.two_pow_pos t))
        have a1 : y.toRat.1 * (z.toRat.2 : Int) * ((2 ^ t : Nat) : Int) =
            (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (z.toRat.2 : Int) := by ac_rfl
        have a2 : z.toRat.1 * (y.toRat.2 : Int) * ((2 ^ t : Nat) : Int) =
            (z.toRat.1 * ((2 ^ t : Nat) : Int)) * (y.toRat.2 : Int) := by ac_rfl
        rw [a1, a2, hy.2] at hmul
        have a3 : ((k + 1 : Nat) : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) =
            (((k + 1 : Nat) : Int) * (z.toRat.2 : Int)) * (y.toRat.2 : Int) := by ac_rfl
        rw [a3] at hmul; exact (Int.mul_lt_mul_right hdy).mp hmul
      have hz_le := no_f64_between_cell_pos_lt k t hk1 hk2 (by omega) z hz hz_lt
      have hsum_le : (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((2 ^ t : Nat) : Int) ≤
          ((2 * k + 1 : Nat) : Int) * ((y.toRat.2 * z.toRat.2 : Nat) : Int) := by
        have h1 := Int.mul_le_mul_of_nonneg_right hz_le (Int.le_of_lt hdy)
        rw [Int.add_mul]
        have a1 : y.toRat.1 * (z.toRat.2 : Int) * ((2 ^ t : Nat) : Int) = ((k + 1 : Nat) : Int) * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) := by
          calc
            _ = (y.toRat.1 * ((2 ^ t : Nat) : Int)) * (z.toRat.2 : Int) := by ac_rfl
            _ = ((k + 1 : Nat) : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int) := by rw [hy.2]
            _ = _ := by ac_rfl
        have a2 : z.toRat.1 * (y.toRat.2 : Int) * ((2 ^ t : Nat) : Int) = z.toRat.1 * ((2 ^ t : Nat) : Int) * (y.toRat.2 : Int) := by ac_rfl
        have a3 : (k : Int) * (z.toRat.2 : Int) * (y.toRat.2 : Int) = (k : Int) * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) := by ac_rfl
        have a4 : ((2 * k + 1 : Nat) : Int) = (k : Int) + ((k + 1 : Nat) : Int) := by omega
        rw [a1, a2, a4, Int.natCast_mul y.toRat.2, Int.add_mul]; rw [a3] at h1; omega
      have hrLo_gt : ((2 * k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) < 2 * rLo := by
        have hm_pos : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - marginBits) : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
        dsimp only [rLo]; omega
      have hA := Int.mul_lt_mul_of_pos_right hrLo_gt (Int.mul_pos hdy hdz)
      have hB := Int.mul_le_mul_of_nonneg_right hsum_le (Int.le_of_lt hscale_pos)
      have s1 : (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((2 ^ t : Nat) : Int) *
          ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) =
          (z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
        rw [hpow_t, Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ t)]; ac_rfl
      have s2 : ((2 * k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) =
          ((2 * k + 1 : Nat) : Int) * ((y.toRat.2 * z.toRat.2 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) := by
        rw [Int.natCast_mul y.toRat.2]; ac_rfl
      have s3 : 2 * rLo * ((y.toRat.2 : Int) * (z.toRat.2 : Int)) = 2 * rLo * ((y.toRat.2 * z.toRat.2 : Nat) : Int) := by
        rw [Int.natCast_mul y.toRat.2]
      rw [s1] at hB; rw [s2, s3] at hA; dsimp only [rLo] at hA; omega

/-- Negated mirror of `noWorseErr_of_approx_cell_pos` for negative remainders `r ∈ [-(k+1)*2^(-t), -k*2^(-t)]`. -/
theorem noWorseErr_of_approx_cell_neg (x z : F64) (q : Int)
    (N : Int) (D : Nat) (s : Bool) (k t marginBits errBits : Nat)
    (hx : x.isfinite = true) (hz : z.isfinite = true) (hD : 0 < D)
    (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53) (ht1 : 1 ≤ t) (ht2 : t ≤ 62)
    (hm_lt_e : marginBits < errBits) (ht_lt_e : t + 2 < errBits) (he_le : errBits ≤ piCertBits)
    (hrLo_ge : -((k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) ≤
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int))
    (hrHi_le : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) ≤
      -(k : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int))
    (hsep :
      (2 * (-(x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int))) +
          2 * ((x.toRat.2 * 2 ^ (piCertBits - marginBits) : Nat) : Int) ≤
        ((2 * k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int)) ∨
      (((2 * k + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - t) : Nat) : Int) +
          2 * ((x.toRat.2 * 2 ^ (piCertBits - marginBits) : Nat) : Int) ≤
        2 * (-(x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)))))
    (hN_lo : (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (D : Int) -
        N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
      ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int))
    (hN_hi : N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (D : Int) ≤
      ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int)) :
    NoWorseErr x (Fl.roundRat N D s) z q := by
  have hnx : x.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hx
  have hnz : z.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hz
  have hxr := RemainderSigned.neg_toRat .f64 x hx
  have hzr := RemainderSigned.neg_toRat .f64 z hz
  have htLo_neg : twoPiProdLo (-q) = -twoPiProdHi q := by
    unfold twoPiProdLo twoPiProdHi
    by_cases hq0 : q = 0
    · subst hq0; simp
    · by_cases hqp : 0 ≤ q
      · simp only [hqp, show ¬ 0 ≤ -q by omega, ite_true, ite_false, Int.neg_mul]
      · simp only [hqp, show 0 ≤ -q by omega, ite_true, ite_false, Int.neg_mul]
  have htHi_neg : twoPiProdHi (-q) = -twoPiProdLo q := by
    unfold twoPiProdLo twoPiProdHi
    by_cases hq0 : q = 0
    · subst hq0; simp
    · by_cases hqp : 0 ≤ q
      · simp only [hqp, show ¬ 0 ≤ -q by omega, ite_true, ite_false, Int.neg_mul]
      · simp only [hqp, show 0 ≤ -q by omega, ite_true, ite_false, Int.neg_mul]
  rw [Int.neg_mul] at hrLo_ge hrHi_le
  have hpos := noWorseErr_of_approx_cell_pos x.neg z.neg (-q) (-N) D (!s) k t marginBits errBits
    hnx hnz hD hk1 hk2 ht1 ht2 hm_lt_e ht_lt_e he_le
    (by rw [hxr, htHi_neg]; dsimp only; rw [Int.neg_mul, Int.neg_mul]; omega)
    (by rw [hxr, htLo_neg]; dsimp only; rw [Int.neg_mul, Int.neg_mul]; omega)
    (by
      rw [hxr, htLo_neg, htHi_neg]; dsimp only
      rcases hsep with hL | hR
      · left; rw [Int.neg_mul, Int.neg_mul, Int.add_mul]; omega
      · right; rw [Int.neg_mul, Int.neg_mul]; omega)
    (by
      rw [hxr, htHi_neg]; dsimp only
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
      rw [Int.sub_mul] at hN_hi ⊢
      have h1 : (-(- (twoPiProdLo q * (x.toRat.2 : Int)))) * (D : Int) = twoPiProdLo q * (x.toRat.2 : Int) * (D : Int) := by
        rw [Int.neg_neg]
      rw [Int.neg_mul, Int.neg_mul] at h1 ⊢; omega)
    (by
      rw [hxr, htLo_neg]; dsimp only
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
      rw [Int.sub_mul] at hN_lo ⊢
      rw [Int.neg_mul, Int.neg_mul]; omega)
  have hnr := round64_neg_toRat N D s (!s) hD
  unfold NoWorseErr at hpos ⊢
  rw [hxr, hzr, hnr.2] at hpos
  dsimp only at hpos ⊢
  have negDiff (a b : Int) : -a - -b = -(a - b) := by omega
  simp only [Int.neg_mul, Int.mul_neg, ← Int.neg_add, negDiff, Int.neg_neg] at hpos
  exact hpos

/-! ## Section 3: Exact `mod_AbstractFloat` specifications (`mod_down_exact_spec`, `mod_up_exact_spec`) -/

private theorem pi4o2_units_eq :
    RemainderLoop.dyadicUnits pi4o2.1 = pi4hNum * 2 ^ 1027 := by decide +kernel

private theorem pi4o2_h_toRat_47 :
    pi4o2.1.toRat = (7074237752028440, 2 ^ 50) ∧
    (7074237752028440 : Int) = (pi4hNum : Int) * 8 ∧
    pi4o2.1.isfinite = true ∧ pi4o2.1.iszero = false ∧ pi4o2.1.signbit = false := by decide +kernel

private theorem npi4o2_h_toRat_47 :
    (neg_float pi4o2.1).toRat = (-7074237752028440, 2 ^ 50) ∧
    (neg_float pi4o2.1).isfinite = true ∧ (neg_float pi4o2.1).iszero = false ∧
    (neg_float pi4o2.1).signbit = true ∧
    RemainderLoop.dyadicUnits (neg_float pi4o2.1) = pi4hNum * 2 ^ 1027 := by decide +kernel

private theorem dyadicUnits_zero_of_iszero (v : F64) (h : v.iszero = true) :
    RemainderLoop.dyadicUnits v = 0 := by
  have hm : v.magnitude = 0 := of_decide_eq_true h
  have hmp := NaNEncoding.magnitude_parts v
  change v.magnitude = v.frac + 2 ^ 52 * v.expField at hmp
  have hfr : v.frac = 0 := by omega
  have he : v.expField = 0 := by omega
  unfold RemainderLoop.dyadicUnits
  change (v.frac + if v.expField = 0 then 0 else 2 ^ 52) * 2 ^ (v.expField - 1) = 0
  rw [hfr, he]; decide

private theorem dyadicUnits_strict_mono_mag (a b : F64) (h : a.magnitude < b.magnitude) :
    RemainderLoop.dyadicUnits a < RemainderLoop.dyadicUnits b := by
  have hma := NaNEncoding.magnitude_parts a
  have hmb := NaNEncoding.magnitude_parts b
  change a.magnitude = a.frac + 2 ^ 52 * a.expField at hma
  change b.magnitude = b.frac + 2 ^ 52 * b.expField at hmb
  have hfa : a.frac < 2 ^ 52 := Nat.mod_lt _ (by decide : 0 < 2 ^ 52)
  have hfb : b.frac < 2 ^ 52 := Nat.mod_lt _ (by decide : 0 < 2 ^ 52)
  unfold RemainderLoop.dyadicUnits
  change (a.frac + if a.expField = 0 then 0 else 2 ^ 52) * 2 ^ (a.expField - 1) <
    (b.frac + if b.expField = 0 then 0 else 2 ^ 52) * 2 ^ (b.expField - 1)
  by_cases heq : a.expField = b.expField
  · rw [heq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have helt : a.expField < b.expField := by omega
    rw [if_neg (by omega : b.expField ≠ 0)]
    by_cases ha0 : a.expField = 0
    · rw [ha0, if_pos rfl, Nat.add_zero, show (0 : Nat) - 1 = 0 by decide, Nat.pow_zero, Nat.mul_one]
      have hge : 2 ^ 52 ≤ (b.frac + 2 ^ 52) * 2 ^ (b.expField - 1) := by
        have := Nat.mul_le_mul (show 2 ^ 52 ≤ b.frac + 2 ^ 52 by omega) (Nat.two_pow_pos (b.expField - 1))
        omega
      omega
    · rw [if_neg ha0]
      have h1 : (a.frac + 2 ^ 52) * 2 ^ (a.expField - 1) < 2 ^ 53 * 2 ^ (a.expField - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      have h2 : 2 ^ 53 * 2 ^ (a.expField - 1) ≤ 2 ^ 52 * 2 ^ (b.expField - 1) := by
        rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by decide, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      have h3 : 2 ^ 52 * 2 ^ (b.expField - 1) ≤ (b.frac + 2 ^ 52) * 2 ^ (b.expField - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

private theorem magnitude_eq_of_dyadicUnits_eq (a b : F64)
    (h : RemainderLoop.dyadicUnits a = RemainderLoop.dyadicUnits b) :
    a.magnitude = b.magnitude := by
  rcases Nat.lt_trichotomy a.magnitude b.magnitude with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (dyadicUnits_strict_mono_mag a b hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (dyadicUnits_strict_mono_mag b a hgt))

/-- Exact specification of `z = mod_AbstractFloat x pi4o2.1` for every finite `x : F64`:
there exists an integer `k` such that `z_ex = x - k * pi4o2.1 ∈ [0, pi4o2.1)`, `z` is finite,
and EITHER `z = z_ex` exactly (which always holds when `0 ≤ x`), OR `z = Fl.roundRat z_ex`
(so `|z - z_ex| ≤ 2^(-51)`, `≤ 2^(-52)` if `z_ex < 4`, `≤ 2^(-53)` if `z_ex < 2`). -/
theorem mod_down_exact_spec (x : F64) (hx : x.isfinite = true) :
    let z := mod_AbstractFloat x pi4o2.1
    z.isfinite = true ∧
    ∃ k : Int,
      0 ≤ x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) ∧
      x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) <
        (pi4hNum : Int) * (x.toRat.2 : Int) ∧
      ((z.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) =
          (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) ∨
        (x.toRat.1 < 0 ∧
          ∃ s : Bool, z = Fl.roundRat
            (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int))
            (x.toRat.2 * 2 ^ 47) s)) := by
  have hpi := pi4o2_h_toRat_47
  have hdx := den_pos x hx
  cases hxz : x.iszero
  · have hmod := RemainderLoop.mod_finite_sign .f64 x pi4o2.1 hx hpi.2.2.1 hxz hpi.2.2.2.1
    have hrem := RemainderSigned.rem_IEEEFloat_units .f64 x pi4o2.1 hx hpi.2.2.1 hxz hpi.2.2.2.1
    let r := rem_IEEEFloat x pi4o2.1
    have hbr : mod_AbstractFloat x pi4o2.1 =
        if r.iszero then Fl.zero pi4o2.1.signbit else if r.signbit != pi4o2.1.signbit then add_float r pi4o2.1 else r :=
      RemainderLoop.mod_branches .f64 x pi4o2.1 hpi.2.2.1 hpi.2.2.2.1 hrem.1
    have hr_fin : r.isfinite = true := hrem.1
    have hr_sgn : r.signbit = x.signbit := hrem.2.1
    have hr_u : RemainderLoop.dyadicUnits r = RemainderLoop.dyadicUnits x % RemainderLoop.dyadicUnits pi4o2.1 := hrem.2.2
    let ux := RemainderLoop.dyadicUnits x
    let uy := RemainderLoop.dyadicUnits pi4o2.1
    have huy_eq : uy = pi4hNum * 2 ^ 1027 := pi4o2_units_eq
    have huy_pos : 0 < uy := by rw [huy_eq]; decide
    let qN : Nat := ux / uy
    let rN : Nat := ux % uy
    have hdiv_mod : ux = qN * uy + rN := by
      have := Nat.div_add_mod ux uy; rw [Nat.mul_comm] at this; exact this.symm
    have hrN_lt : rN < uy := Nat.mod_lt ux huy_pos
    have hxv := RemainderSigned.signed_units_value .f64 x hx
    have hrv := RemainderSigned.signed_units_value .f64 r hr_fin
    change x.toRat.1 * ((2 ^ 1074 : Nat) : Int) = signedMantissa x.signbit ux * (x.toRat.2 : Int) at hxv
    change r.toRat.1 * ((2 ^ 1074 : Nat) : Int) = signedMantissa r.signbit (RemainderLoop.dyadicUnits r) * (r.toRat.2 : Int) at hrv
    rw [hr_sgn, hr_u] at hrv
    have hpow1074 : (2 ^ 1074 : Nat) = 2 ^ 47 * 2 ^ 1027 := by decide
    have hxu47 : x.toRat.1 * ((2 ^ 47 : Nat) : Int) * ((2 ^ 1027 : Nat) : Int) =
        signedMantissa x.signbit ux * (x.toRat.2 : Int) := by
      rw [← hxv, hpow1074, Int.natCast_mul]; ac_rfl
    have hru47 : r.toRat.1 * ((2 ^ 47 : Nat) : Int) * ((2 ^ 1027 : Nat) : Int) =
        signedMantissa x.signbit rN * (r.toRat.2 : Int) := by
      rw [← hrv, hpow1074, Int.natCast_mul]; ac_rfl
    refine ⟨hmod.1, ?_⟩
    rw [hbr]
    cases hrz : r.iszero
    · rw [if_neg (by decide : ¬ false = true), hr_sgn, hpi.2.2.2.2]
      have hrN_pos : 0 < rN := by
        have := RemainderLoop.dyadicUnits_positive r hrz
        rw [hr_u] at this; exact this
      cases hxs : x.signbit
      · -- `x > 0`, `r > 0`: `z = r = x - qN * pi4o2.1` exact!
        rw [if_neg (by decide : ¬ (false != false) = true)]
        refine ⟨(qN : Int), ?_, ?_, Or.inl ?_⟩
        · have h1 : (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - (qN : Int) * (pi4hNum : Int) * (x.toRat.2 : Int)) * ((2 ^ 1027 : Nat) : Int) =
              (rN : Int) * (x.toRat.2 : Int) := by
            rw [Int.sub_mul, hxu47, hxs]; simp only [signedMantissa, Bool.false_eq_true, ite_false]
            rw [hdiv_mod, huy_eq, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.add_mul]
            have a1 : (qN : Int) * (pi4hNum : Int) * (x.toRat.2 : Int) * ((2 ^ 1027 : Nat) : Int) =
                (qN : Int) * ((pi4hNum : Int) * ((2 ^ 1027 : Nat) : Int)) * (x.toRat.2 : Int) := by ac_rfl
            rw [a1]; omega
          have hp : (0 : Int) < ((2 ^ 1027 : Nat) : Int) := by decide
          have hnn : 0 ≤ (rN : Int) * (x.toRat.2 : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          by_cases h : 0 ≤ x.toRat.1 * ((2 ^ 47 : Nat) : Int) - (qN : Int) * (pi4hNum : Int) * (x.toRat.2 : Int)
          · exact h
          · exfalso
            have := Int.mul_neg_of_neg_of_pos (show x.toRat.1 * ((2 ^ 47 : Nat) : Int) - (qN : Int) * (pi4hNum : Int) * (x.toRat.2 : Int) < 0 by omega) hp
            omega
        · have h1 : (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - (qN : Int) * (pi4hNum : Int) * (x.toRat.2 : Int)) * ((2 ^ 1027 : Nat) : Int) =
              (rN : Int) * (x.toRat.2 : Int) := by
            rw [Int.sub_mul, hxu47, hxs]; simp only [signedMantissa, Bool.false_eq_true, ite_false]
            rw [hdiv_mod, huy_eq, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.add_mul]
            have a1 : (qN : Int) * (pi4hNum : Int) * (x.toRat.2 : Int) * ((2 ^ 1027 : Nat) : Int) =
                (qN : Int) * ((pi4hNum : Int) * ((2 ^ 1027 : Nat) : Int)) * (x.toRat.2 : Int) := by ac_rfl
            rw [a1]; omega
          have hlt := Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hrN_lt) (Int.natCast_pos.mpr hdx)
          rw [huy_eq, Int.natCast_mul] at hlt
          have a2 : (pi4hNum : Int) * ((2 ^ 1027 : Nat) : Int) * (x.toRat.2 : Int) =
              ((pi4hNum : Int) * (x.toRat.2 : Int)) * ((2 ^ 1027 : Nat) : Int) := by ac_rfl
          rw [a2, ← h1] at hlt
          exact (Int.mul_lt_mul_right (by decide : (0 : Int) < ((2 ^ 1027 : Nat) : Int))).mp hlt
        · apply Int.eq_of_mul_eq_mul_right (by decide : ((2 ^ 1027 : Nat) : Int) ≠ 0)
          have h1 : (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - (qN : Int) * (pi4hNum : Int) * (x.toRat.2 : Int)) * ((2 ^ 1027 : Nat) : Int) =
              (rN : Int) * (x.toRat.2 : Int) := by
            rw [Int.sub_mul, hxu47, hxs]; simp only [signedMantissa, Bool.false_eq_true, ite_false]
            rw [hdiv_mod, huy_eq, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.add_mul]
            have a1 : (qN : Int) * (pi4hNum : Int) * (x.toRat.2 : Int) * ((2 ^ 1027 : Nat) : Int) =
                (qN : Int) * ((pi4hNum : Int) * ((2 ^ 1027 : Nat) : Int)) * (x.toRat.2 : Int) := by ac_rfl
            rw [a1]; omega
          rw [hxs] at hru47; simp only [signedMantissa, Bool.false_eq_true, ite_false] at hru47
          calc
            r.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) * ((2 ^ 1027 : Nat) : Int) =
                (r.toRat.1 * ((2 ^ 47 : Nat) : Int) * ((2 ^ 1027 : Nat) : Int)) * (x.toRat.2 : Int) := by
                rw [Int.natCast_mul]; ac_rfl
            _ = ((rN : Int) * (x.toRat.2 : Int)) * (r.toRat.2 : Int) := by rw [hru47]; ac_rfl
            _ = _ := by rw [← h1]; ac_rfl
      · -- `x < 0`, `r < 0`: `z = add_float r pi4o2.1 = Fl.roundRat (x - (-qN - 1) * pi4o2.1)`!
        rw [if_pos (by decide : (true != false) = true)]
        let k : Int := -(qN : Int) - 1
        have hx_neg : x.toRat.1 < 0 := by
          have hux_pos : 0 < ux := RemainderLoop.dyadicUnits_positive x hxz
          rw [hxs] at hxv; simp only [signedMantissa, ite_true, Int.neg_mul] at hxv
          have hneg : x.toRat.1 * ((2 ^ 1074 : Nat) : Int) < 0 := by
            have := Int.mul_pos (Int.natCast_pos.mpr hux_pos) (Int.natCast_pos.mpr hdx); omega
          by_cases h : x.toRat.1 < 0; · exact h
          · exfalso; have := Int.mul_nonneg (show 0 ≤ x.toRat.1 by omega) (by decide : (0 : Int) ≤ ((2 ^ 1074 : Nat) : Int)); omega
        have h1 : (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * ((2 ^ 1027 : Nat) : Int) =
            ((uy - rN : Nat) : Int) * (x.toRat.2 : Int) := by
          rw [Int.sub_mul, hxu47, hxs]; simp only [signedMantissa, ite_true, Int.neg_mul]
          rw [Int.ofNat_sub (Nat.le_of_lt hrN_lt), hdiv_mod, huy_eq, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
          dsimp only [k]; rw [Int.sub_mul, Int.neg_mul, Int.one_mul, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
          have a1 : -((qN : Int) * (pi4hNum : Int)) * (x.toRat.2 : Int) * ((2 ^ 1027 : Nat) : Int) =
              -((qN : Int) * ((pi4hNum : Int) * ((2 ^ 1027 : Nat) : Int)) * (x.toRat.2 : Int)) := by
            rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
          have a2 : (pi4hNum : Int) * (x.toRat.2 : Int) * ((2 ^ 1027 : Nat) : Int) =
              (pi4hNum : Int) * ((2 ^ 1027 : Nat) : Int) * (x.toRat.2 : Int) := by ac_rfl
          rw [a1, a2]; omega
        refine ⟨k, ?_, ?_, Or.inr ⟨hx_neg, r.signbit && pi4o2.1.signbit, ?_⟩⟩
        · have hnn : 0 ≤ ((uy - rN : Nat) : Int) * (x.toRat.2 : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          by_cases h : 0 ≤ x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)
          · exact h
          · exfalso
            have := Int.mul_neg_of_neg_of_pos (show x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) < 0 by omega)
              (by decide : (0 : Int) < ((2 ^ 1027 : Nat) : Int))
            omega
        · have hlt : ((uy - rN : Nat) : Int) * (x.toRat.2 : Int) < (uy : Int) * (x.toRat.2 : Int) :=
            Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr (show uy - rN < uy by omega)) (Int.natCast_pos.mpr hdx)
          rw [← h1, huy_eq, Int.natCast_mul] at hlt
          have a2 : (pi4hNum : Int) * ((2 ^ 1027 : Nat) : Int) * (x.toRat.2 : Int) =
              ((pi4hNum : Int) * (x.toRat.2 : Int)) * ((2 ^ 1027 : Nat) : Int) := by ac_rfl
          rw [a2] at hlt
          exact (Int.mul_lt_mul_right (by decide : (0 : Int) < ((2 ^ 1027 : Nat) : Int))).mp hlt
        · rw [add_float_eq r pi4o2.1 hr_fin hpi.2.2.1]
          apply JuliaLean.Proofs.base.special.exp.RoundBound.ratios_round_equal _ (Nat.mul_pos (den_pos r hr_fin) (den_pos pi4o2.1 hpi.2.2.1))
            (Nat.mul_pos hdx (by decide : 0 < 2 ^ 47))
          apply Int.eq_of_mul_eq_mul_right (by decide : ((2 ^ 1027 : Nat) : Int) ≠ 0)
          rw [hpi.1, hpi.2.1]; dsimp only
          rw [hxs] at hru47; simp only [signedMantissa, ite_true, Int.neg_mul] at hru47
          have hpow50 : ((2 ^ 50 : Nat) : Int) = 8 * ((2 ^ 47 : Nat) : Int) := by decide
          rw [hpow50]
          have hL : (r.toRat.1 * (8 * ((2 ^ 47 : Nat) : Int)) + (pi4hNum : Int) * 8 * (r.toRat.2 : Int)) *
              ((x.toRat.2 * 2 ^ 47 : Nat) : Int) * ((2 ^ 1027 : Nat) : Int) =
              8 * ((r.toRat.1 * ((2 ^ 47 : Nat) : Int) * ((2 ^ 1027 : Nat) : Int) +
                (pi4hNum : Int) * ((2 ^ 1027 : Nat) : Int) * (r.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 47 : Nat) : Int)) := by
            simp only [Int.add_mul, Int.mul_add]; congr 1 <;> ac_rfl
          have hR : (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) *
              ((r.toRat.2 * (8 * 2 ^ 47) : Nat) : Int) * ((2 ^ 1027 : Nat) : Int) =
              8 * (((x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * ((2 ^ 1027 : Nat) : Int)) *
                ((r.toRat.2 * 2 ^ 47 : Nat) : Int)) := by
            rw [Int.natCast_mul r.toRat.2, Int.natCast_mul 8, Int.natCast_mul r.toRat.2, show ((8 : Nat) : Int) = 8 from rfl]; ac_rfl
          rw [hL, hR, hru47, h1, Int.ofNat_sub (Nat.le_of_lt hrN_lt), huy_eq, Int.natCast_mul pi4hNum]
          rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.neg_mul]
          have t1 : (pi4hNum : Int) * ((2 ^ 1027 : Nat) : Int) * (r.toRat.2 : Int) * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) =
              (pi4hNum : Int) * ((2 ^ 1027 : Nat) : Int) * (x.toRat.2 : Int) * ((r.toRat.2 * 2 ^ 47 : Nat) : Int) := by
            rw [Int.natCast_mul x.toRat.2, Int.natCast_mul r.toRat.2]; ac_rfl
          have t2 : (rN : Int) * (r.toRat.2 : Int) * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) =
              (rN : Int) * (x.toRat.2 : Int) * ((r.toRat.2 * 2 ^ 47 : Nat) : Int) := by
            rw [Int.natCast_mul x.toRat.2, Int.natCast_mul r.toRat.2]; ac_rfl
          rw [t1, t2]; congr 1; omega
    · -- `r.iszero = true`: exact multiple `x = k * pi4o2.1`, `z = 0`!
      rw [if_pos rfl]
      have hrN0 : rN = 0 := by
        have hz := dyadicUnits_zero_of_iszero r hrz
        dsimp only [rN]; rw [← hr_u]; exact hz
      let k : Int := signedMantissa x.signbit qN
      have hxk : x.toRat.1 * ((2 ^ 47 : Nat) : Int) = k * (pi4hNum : Int) * (x.toRat.2 : Int) := by
        apply Int.eq_of_mul_eq_mul_right (by decide : ((2 ^ 1027 : Nat) : Int) ≠ 0)
        rw [hxu47, hdiv_mod, hrN0, Nat.add_zero, huy_eq]
        dsimp only [k]; cases x.signbit
        · unfold signedMantissa; rw [if_neg (by decide), if_neg (by decide), Int.natCast_mul, Int.natCast_mul]; ac_rfl
        · unfold signedMantissa; rw [if_pos rfl, if_pos rfl, Int.natCast_mul, Int.natCast_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
      refine ⟨k, by omega, ?_, Or.inl ?_⟩
      · rw [hxk, Int.sub_self]; exact Int.mul_pos (by decide) (Int.natCast_pos.mpr hdx)
      · rw [hxk, Int.sub_self, Int.zero_mul, DecodedPacking.zero_numerator, Int.zero_mul]
  · -- `x.iszero = true`: `z = 0`, `k = 0`!
    have hxn : x.toRat.1 = 0 := DivisionZero.numerator_of_iszero .f64 x hxz
    have hr : rem_IEEEFloat x pi4o2.1 = x := by
      have hxz_enc := DivisionZero.iszero_encoding x hxz
      rw [hxz_enc]; exact DivisionZero.rem_zero .f64 x.signbit pi4o2.1 hpi.2.2.1 hpi.2.2.2.1
    have hbr := RemainderLoop.mod_branches .f64 x pi4o2.1 hpi.2.2.1 hpi.2.2.2.1 (by rw [hr]; exact hx)
    rw [hbr, hr, hxz]; simp only [ite_true]
    refine ⟨DivisionZero.zero_finite .f64 _, 0, ?_, ?_, Or.inl ?_⟩
    · rw [hxn]; simp
    · rw [hxn]; simp only [Int.zero_mul, Int.sub_zero]; exact Int.mul_pos (by decide) (Int.natCast_pos.mpr hdx)
    · rw [hxn, DecodedPacking.zero_numerator]; simp

/-- Exact negation equivariance of `mod_AbstractFloat`:
`(mod_AbstractFloat x (neg_float y)).toRat = (-(mod_AbstractFloat x.neg y).toRat.1, ...)`. -/
theorem mod_neg_toRat (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false) :
    (mod_AbstractFloat x (neg_float y)).isfinite = true ∧
    (mod_AbstractFloat x (neg_float y)).toRat =
      (-(mod_AbstractFloat x.neg y).toRat.1, (mod_AbstractFloat x.neg y).toRat.2) := by
  rw [neg_float_eq]
  have hnx : x.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hx
  have hny : y.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hy
  have hnyz : y.neg.iszero = false := by
    unfold Fl.iszero; rw [NaNEncoding.magnitude_parts, (DivisionZero.neg_fields .f64 y).1, (DivisionZero.neg_fields .f64 y).2.1, ← NaNEncoding.magnitude_parts]
    exact hyz
  have hnxz : x.neg.iszero = x.iszero := by
    unfold Fl.iszero; rw [NaNEncoding.magnitude_parts, (DivisionZero.neg_fields .f64 x).1, (DivisionZero.neg_fields .f64 x).2.1, ← NaNEncoding.magnitude_parts]
  cases hxz : x.iszero
  · have hnxz' : x.neg.iszero = false := hnxz.trans hxz
    have hm1 := RemainderLoop.mod_finite_sign .f64 x y.neg hx hny hxz hnyz
    have hr1 := RemainderSigned.rem_IEEEFloat_units .f64 x y.neg hx hny hxz hnyz
    have hr2 := RemainderSigned.rem_IEEEFloat_units .f64 x.neg y hnx hy hnxz' hyz
    have hb1 := RemainderLoop.mod_branches .f64 x y.neg hny hnyz hr1.1
    have hb2 := RemainderLoop.mod_branches .f64 x.neg y hy hyz hr2.1
    let r1 := rem_IEEEFloat x y.neg
    let r2 := rem_IEEEFloat x.neg y
    have hr_u : RemainderLoop.dyadicUnits r1 = RemainderLoop.dyadicUnits r2 := by
      rw [hr1.2.2, hr2.2.2, RemainderSigned.neg_units .f64 x, RemainderSigned.neg_units .f64 y]
    have hr_z : r1.iszero = r2.iszero := by
      cases h1 : r1.iszero <;> cases h2 : r2.iszero
      · rfl
      · exfalso; have hp := RemainderLoop.dyadicUnits_positive r1 h1; have hz := dyadicUnits_zero_of_iszero r2 h2; omega
      · exfalso; have hp := RemainderLoop.dyadicUnits_positive r2 h2; have hz := dyadicUnits_zero_of_iszero r1 h1; omega
      · rfl
    have hr1_eq_neg : r1 = r2.neg := by
      have hmag : r1.magnitude = r2.magnitude := magnitude_eq_of_dyadicUnits_eq r1 r2 hr_u
      have hsgn : r1.signbit = r2.neg.signbit := by
        rw [hr1.2.1, RemainderSigned.neg_signbit, hr2.2.1, RemainderSigned.neg_signbit, Bool.not_not]
      have hmag_neg : r2.neg.magnitude = r2.magnitude := by
        rw [NaNEncoding.magnitude_parts, NaNEncoding.magnitude_parts,
          (DivisionZero.neg_fields .f64 r2).1, (DivisionZero.neg_fields .f64 r2).2.1]
      have hsplit (v : F64) : v.toBits = (if v.signbit then 2 ^ 63 else 0) + v.magnitude := by
        have hlt : v.toBits < 2 ^ 64 := v.bits.isLt
        change v.toBits = (if decide (v.toBits ≥ 2 ^ 63) = true then 2 ^ 63 else 0) + v.toBits % 2 ^ 63
        by_cases hs : v.toBits ≥ 2 ^ 63
        · rw [decide_eq_true hs, if_pos rfl]; omega
        · rw [decide_eq_false hs, if_neg (by decide)]; omega
      rw [← NaNEncoding.ofBits_toBits r1, ← NaNEncoding.ofBits_toBits r2.neg]
      congr 1
      rw [hsplit r1, hsplit r2.neg, hsgn, hmag_neg, hmag]
    refine ⟨hm1.1, ?_⟩
    rw [hb1, hb2]
    change (if r1.iszero then Fl.zero y.neg.signbit else if r1.signbit != y.neg.signbit then add_float r1 y.neg else r1).toRat = _
    rw [hr_z]
    cases hz2 : r2.iszero
    · simp only [Bool.false_eq_true, ite_false]
      have hbne : (r1.signbit != y.neg.signbit) = (r2.signbit != y.signbit) := by
        rw [hr1.2.1, hr2.2.1, RemainderSigned.neg_signbit, RemainderSigned.neg_signbit]
        cases x.signbit <;> cases y.signbit <;> rfl
      rw [hbne]
      cases hne : (r2.signbit != y.signbit)
      · simp only [Bool.false_eq_true, ite_false]
        rw [hr1_eq_neg, RemainderSigned.neg_toRat .f64 r2 hr2.1]
      · simp only [ite_true]
        rw [hr1_eq_neg, add_float_eq r2.neg y.neg (by rw [DivisionZero.neg_finite .f64]; exact hr2.1) hny,
          add_float_eq r2 y hr2.1 hy, RemainderSigned.neg_toRat .f64 r2 hr2.1, RemainderSigned.neg_toRat .f64 y hy]
        dsimp only
        have hneg_n : -r2.toRat.1 * (y.toRat.2 : Int) + -y.toRat.1 * (r2.toRat.2 : Int) =
            -(r2.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (r2.toRat.2 : Int)) := by
          simp only [Int.neg_mul]; omega
        rw [hneg_n]
        exact (round64_neg_toRat _ (r2.toRat.2 * y.toRat.2) _ _ (Nat.mul_pos (den_pos r2 hr2.1) (den_pos y hy))).2
    · simp only [ite_true, DecodedPacking.zero_numerator]
      rw [RemainderSigned.neg_signbit]
      cases y.signbit <;> decide
  · -- `x.iszero = true`: both `mod_AbstractFloat` return signed zero!
    have hnxz' : x.neg.iszero = true := hnxz.trans hxz
    have hr1 : rem_IEEEFloat x y.neg = x := by
      have hxz_enc := DivisionZero.iszero_encoding x hxz
      rw [hxz_enc]; exact DivisionZero.rem_zero .f64 x.signbit y.neg hny hnyz
    have hr2 : rem_IEEEFloat x.neg y = x.neg := by
      have hnxz_enc := DivisionZero.iszero_encoding x.neg hnxz'
      rw [hnxz_enc]; exact DivisionZero.rem_zero .f64 x.neg.signbit y hy hyz
    rw [RemainderLoop.mod_branches .f64 x y.neg hny hnyz (by rw [hr1]; exact hx),
      RemainderLoop.mod_branches .f64 x.neg y hy hyz (by rw [hr2]; exact hnx), hr1, hr2, hxz, hnxz']
    simp only [ite_true]
    refine ⟨DivisionZero.zero_finite .f64 _, ?_⟩
    rw [RemainderSigned.neg_signbit]
    cases y.signbit <;> decide

/-- Exact specification of `z = mod_AbstractFloat x (neg_float pi4o2.1)` for every finite `x : F64`. -/
theorem mod_up_exact_spec (x : F64) (hx : x.isfinite = true) :
    let z := mod_AbstractFloat x (neg_float pi4o2.1)
    z.isfinite = true ∧
    ∃ k : Int,
      -(pi4hNum : Int) * (x.toRat.2 : Int) < x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) ∧
      x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) ≤ 0 ∧
      ((z.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) =
          (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) ∨
        (0 < x.toRat.1 ∧
          ∃ s : Bool, z.toRat = (Fl.roundRat
            (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int))
            (x.toRat.2 * 2 ^ 47) s : F64).toRat)) := by
  have hpi := pi4o2_h_toRat_47
  have hmn := mod_neg_toRat x pi4o2.1 hx hpi.2.2.1 hpi.2.2.2.1
  have hnx : x.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hx
  have hxr := RemainderSigned.neg_toRat .f64 x hx
  have hdn := mod_down_exact_spec x.neg hnx
  refine ⟨hmn.1, ?_⟩
  rcases hdn.2 with ⟨k', hk1, hk2, hbr⟩
  rw [hxr] at hk1 hk2 hbr; dsimp only at hk1 hk2 hbr
  refine ⟨-k', ?_, ?_, ?_⟩
  · rw [Int.neg_mul] at hk2; rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; omega
  · rw [Int.neg_mul] at hk1; rw [Int.neg_mul, Int.neg_mul]; omega
  · rcases hbr with hex | ⟨hneg, s, hrr⟩
    · left
      rw [hmn.2]; dsimp only
      rw [Int.sub_mul, Int.neg_mul, Int.neg_mul] at hex
      rw [Int.sub_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]; omega
    · right
      refine ⟨by omega, !s, ?_⟩
      rw [hmn.2, hrr]
      have hnr := round64_neg_toRat
        (-x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k' * (pi4hNum : Int) * (x.toRat.2 : Int))
        (x.toRat.2 * 2 ^ 47) s (!s) (Nat.mul_pos (den_pos x hx) (by decide))
      rw [← hnr.2]
      exact congrArg (fun n => (Fl.roundRat n (x.toRat.2 * 2 ^ 47) (!s) : F64).toRat)
        (by rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; omega)

/-! ## Section 4: `no_near_twoPi_multiple_f64` (`|x - 2qπ| > 2^(-60)` for all `|x| ≥ 4`) -/

private theorem sm_mul (b : Bool) (m n : Nat) :
    signedMantissa b (m * n) = signedMantissa b m * (n : Int) := by
  cases b <;> simp only [signedMantissa, ite_true, ite_false, Bool.false_eq_true, Int.natCast_mul, Int.neg_mul]

/-- Exact scaled binary64 representation at `2^piCertBits` for any normal `x` with `x.expField ≥ 1025`. -/
theorem normal_toRat_piCertBits (x : F64) (hx : x.isfinite = true) (heL : 1025 ≤ x.expField) :
    let e : Nat := x.expField - 1023
    let M : Nat := 2 ^ 52 + x.frac
    x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) =
      signedMantissa x.signbit (M * 2 ^ (piCertBits + e - 52)) * (x.toRat.2 : Int) := by
  have hts := toRat_scaled x hx
  have hsig : decodedSignificand x = 2 ^ 52 + x.frac := by
    unfold decodedSignificand
    change x.frac + (if x.expField = 0 then 0 else 2 ^ 52) = 2 ^ 52 + x.frac
    split <;> omega
  have hsc : decodedScale x = ((x.expField - 1023 : Nat) : Int) - 52 := by
    unfold decodedScale
    change (if x.expField = 0 then 1 else (x.expField : Int)) - 1023 - 52 = ((x.expField - 1023 : Nat) : Int) - 52
    split <;> omega
  rw [hsig, hsc] at hts
  let e : Nat := x.expField - 1023
  let M : Nat := 2 ^ 52 + x.frac
  have hpc : 52 ≤ piCertBits := by decide
  have he2 : 2 ≤ e := by dsimp only [e]; omega
  have hpk := Int.toNat_sub_toNat_neg ((e : Int) - 52)
  have hexp : piCertBits + ((e : Int) - 52).toNat = (-((e : Int) - 52)).toNat + (piCertBits + e - 52) := by omega
  have hpow : (2 ^ piCertBits : Nat) * 2 ^ ((e : Int) - 52).toNat =
      2 ^ (-((e : Int) - 52)).toNat * 2 ^ (piCertBits + e - 52) := by
    rw [← Nat.pow_add, ← Nat.pow_add, hexp]
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (-((e : Int) - 52)).toNat)))
  have hreord : ∀ a b c d : Int, a * b * c * d = a * (d * b) * c := fun a b c d => by ac_rfl
  have hreord2 : ∀ a b c d : Int, a * (b * c) * d = (a * c) * d * b := fun a b c d => by ac_rfl
  calc
    x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * ((2 ^ (-((e : Int) - 52)).toNat : Nat) : Int) =
        (x.toRat.1 * ((2 ^ (-((e : Int) - 52)).toNat : Nat) : Int)) * ((2 ^ piCertBits : Nat) : Int) :=
      Int.mul_right_comm _ _ _
    _ = signedMantissa x.signbit M * (((2 ^ piCertBits : Nat) : Int) * ((2 ^ ((e : Int) - 52).toNat : Nat) : Int)) * (x.toRat.2 : Int) := by
        dsimp only [M, e]; rw [hts]; exact hreord _ _ _ _
    _ = signedMantissa x.signbit M * (((2 ^ (-((e : Int) - 52)).toNat : Nat) : Int) * ((2 ^ (piCertBits + e - 52) : Nat) : Int)) * (x.toRat.2 : Int) := by
        rw [← Int.natCast_mul, hpow, Int.natCast_mul]
    _ = signedMantissa x.signbit (M * 2 ^ (piCertBits + e - 52)) * (x.toRat.2 : Int) * ((2 ^ (-((e : Int) - 52)).toNat : Nat) : Int) := by
        rw [sm_mul]; exact hreord2 _ _ _ _

/-- Every finite `x : F64` with `1025 ≤ x.expField ≤ 2046` (`|x| ≥ 4`) stays strictly separated
by `> 2^(-60)` from every integer multiple `2qπ` (in both `(twoPiLo, twoPiHi)` bracket directions). -/
theorem no_near_twoPi_multiple_f64 (x : F64) (q : Int) (hx : x.isfinite = true)
    (heL : 1025 ≤ x.expField) :
    ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) <
        x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ∨
    x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) <
        -((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) := by
  by_cases h1 : ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) <
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)
  · exact Or.inl h1
  · by_cases h2 : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) <
        -((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int)
    · exact Or.inr h2
    · exfalso
      have heU : x.expField ≤ 2046 := by
        have hlt : x.expField < 2048 := Nat.mod_lt _ (by decide : 0 < 2048)
        unfold Fl.isfinite at hx; simp only [bne_iff_ne] at hx; change x.expField ≠ 2047 at hx; omega
      let e : Nat := x.expField - 1023
      let M : Nat := 2 ^ 52 + x.frac
      have hM1 : cfMMin ≤ M := by dsimp only [cfMMin, M]; omega
      have hM2 : M < cfMMax := by
        have hfr : x.frac < 2 ^ 52 := Nat.mod_lt _ (by decide : 0 < 2 ^ 52)
        dsimp only [cfMMax, M]; omega
      have hxt := normal_toRat_piCertBits x hx heL
      have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
      let K : Int := if x.signbit then -q else q
      have hK_bounds :
          ((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) - twoPiProdHi K ≤ ((2 ^ (piCertBits - 60) : Nat) : Int) ∧
          -((2 ^ (piCertBits - 60) : Nat) : Int) ≤ ((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) - twoPiProdLo K := by
        rw [hxt] at h1 h2
        cases hs : x.signbit
        · rw [hs] at h1 h2; unfold signedMantissa at h1 h2; rw [if_neg (by decide)] at h1 h2
          have hKeq : K = q := by dsimp only [K]; rw [hs]; rfl
          rw [hKeq]
          have a1 : (((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) - twoPiProdHi q) * (x.toRat.2 : Int) ≤
              ((2 ^ (piCertBits - 60) : Nat) : Int) * (x.toRat.2 : Int) := by
            dsimp only [M, e]; rw [Int.sub_mul]; rw [Int.natCast_mul x.toRat.2, Int.mul_comm (x.toRat.2 : Int)] at h1; omega
          have a2 : -((2 ^ (piCertBits - 60) : Nat) : Int) * (x.toRat.2 : Int) ≤
              (((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) - twoPiProdLo q) * (x.toRat.2 : Int) := by
            dsimp only [M, e]; rw [Int.sub_mul, Int.neg_mul]; rw [Int.natCast_mul x.toRat.2, Int.mul_comm (x.toRat.2 : Int)] at h2; omega
          exact ⟨(Int.mul_le_mul_right hdx).mp a1, (Int.mul_le_mul_right hdx).mp a2⟩
        · rw [hs] at h1 h2; unfold signedMantissa at h1 h2; rw [if_pos rfl, Int.neg_mul] at h1 h2
          have hKeq : K = -q := by dsimp only [K]; rw [hs]; rfl
          have htLo_neg : twoPiProdLo (-q) = -twoPiProdHi q := by
            unfold twoPiProdLo twoPiProdHi
            by_cases hq0 : q = 0
            · subst hq0; simp
            · by_cases hqp : 0 ≤ q
              · simp only [hqp, show ¬ 0 ≤ -q by omega, ite_true, ite_false, Int.neg_mul]
              · simp only [hqp, show 0 ≤ -q by omega, ite_true, ite_false, Int.neg_mul]
          have htHi_neg : twoPiProdHi (-q) = -twoPiProdLo q := by
            unfold twoPiProdLo twoPiProdHi
            by_cases hq0 : q = 0
            · subst hq0; simp
            · by_cases hqp : 0 ≤ q
              · simp only [hqp, show ¬ 0 ≤ -q by omega, ite_true, ite_false, Int.neg_mul]
              · simp only [hqp, show 0 ≤ -q by omega, ite_true, ite_false, Int.neg_mul]
          rw [hKeq, htLo_neg, htHi_neg]
          have a1 : (((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) - -twoPiProdLo q) * (x.toRat.2 : Int) ≤
              ((2 ^ (piCertBits - 60) : Nat) : Int) * (x.toRat.2 : Int) := by
            dsimp only [M, e]; rw [Int.sub_mul, Int.neg_mul]; rw [Int.natCast_mul x.toRat.2, Int.mul_comm (x.toRat.2 : Int)] at h2; omega
          have a2 : -((2 ^ (piCertBits - 60) : Nat) : Int) * (x.toRat.2 : Int) ≤
              (((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) - -twoPiProdHi q) * (x.toRat.2 : Int) := by
            dsimp only [M, e]; rw [Int.sub_mul, Int.neg_mul, Int.neg_mul]; rw [Int.natCast_mul x.toRat.2, Int.mul_comm (x.toRat.2 : Int)] at h1; omega
          exact ⟨(Int.mul_le_mul_right hdx).mp a1, (Int.mul_le_mul_right hdx).mp a2⟩
      have heps := eps_d_pos
      have hK_nn : 0 ≤ K := by
        by_cases hk : 0 ≤ K
        · exact hk
        · exfalso
          have hhi_neg : twoPiProdHi K ≤ 0 := by
            unfold twoPiProdHi; rw [if_neg hk]
            exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          have hbig : ((2 ^ (piCertBits - 60) : Nat) : Int) < ((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) := by
            apply Int.ofNat_lt.mpr
            calc
              2 ^ (piCertBits - 60) < 2 ^ 52 * 2 ^ (piCertBits + 2 - 52) := by decide
              _ ≤ M * 2 ^ (piCertBits + e - 52) := Nat.mul_le_mul (by dsimp only [M]; omega) (Nat.pow_le_pow_right (by decide) (by omega))
          omega
      have hK_lo : ((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) - ((2 ^ (piCertBits - 60) : Nat) : Int) ≤ K * (twoPiHiNat : Int) := by
        have h := hK_bounds.1; unfold twoPiProdHi at h; rw [if_pos hK_nn] at h; rw [heps.2.2.2.1]; omega
      have hK_hi : K * (twoPiLoNat : Int) ≤ ((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) + ((2 ^ (piCertBits - 60) : Nat) : Int) := by
        have h := hK_bounds.2; unfold twoPiProdLo at h; rw [if_pos hK_nn] at h; rw [heps.2.2.1]; omega
      have hgLo : (gammaLo e : Int) * (twoPiHiNat : Int) ≤ ((2 ^ (piCertBits + e - 52 + cfShiftBits) : Nat) : Int) := by
        rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr (Nat.div_mul_le_self _ _)
      have hgHi : ((2 ^ (piCertBits + e - 52 + cfShiftBits) : Nat) : Int) ≤ (gammaHi e : Int) * (twoPiLoNat : Int) := by
        rw [← Int.natCast_mul]; apply Int.ofNat_le.mpr
        unfold gammaHi
        have hd := Nat.div_add_mod (2 ^ (piCertBits + e - 52 + cfShiftBits) + twoPiLoNat - 1) twoPiLoNat
        have hm := Nat.mod_lt (2 ^ (piCertBits + e - 52 + cfShiftBits) + twoPiLoNat - 1) heps.2.2.2.2.1
        rw [Nat.mul_comm] at hd; omega
      have h4_lt_lo : ((2 ^ (piCertBits - 60) * near2piInvTol : Nat) : Int) < (twoPiLoNat : Int) := by decide +kernel
      have h4_lt_hi : ((2 ^ (piCertBits - 60) * near2piInvTol : Nat) : Int) < (twoPiHiNat : Int) := by decide +kernel
      have hcf_def : cfScale = 2 ^ cfShiftBits := rfl
      have hm4 : ∀ a b c d : Int, a * b * (c * d) = a * c * (d * b) := fun a b c d => by ac_rfl
      have hm3 : ∀ a b c : Int, a * (b * c) = b * (a * c) := fun a b c => by ac_rfl
      have hm4b : ∀ a b c d : Int, a * b * c * d = a * c * (b * d) := fun a b c d => by ac_rfl
      have hm3b : ∀ a b c : Int, a * b * c = a * c * b := fun a b c => by ac_rfl
      have hlin_lo : ∀ a b c d e f : Int, a ≤ c → c - d ≤ b → d ≤ e → a - b ≤ e := fun a b c d e _ h1 h2 h3 => by omega
      have hlin_hi : ∀ a b c d e f : Int, c ≤ a → b ≤ c + d → d ≤ e → b - a ≤ e := fun a b c d e _ h1 h2 h3 => by omega
      apply no_near_twoPi_multiple e M K (by dsimp only [e]; omega) (by dsimp only [e]; omega) hM1 hM2
      · -- `M * gammaLo e * near2piInvTol - K * (cfScale * near2piInvTol) ≤ cfScale`
        apply (Int.mul_le_mul_right (Int.natCast_pos.mpr heps.2.2.2.2.2.1)).mp
        have hA := Int.mul_le_mul_of_nonneg_left hgLo (Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg near2piInvTol))
        have hB := Int.mul_le_mul_of_nonneg_right hK_lo (Int.natCast_nonneg (cfScale * near2piInvTol))
        have hC := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h4_lt_hi) (Int.natCast_nonneg cfScale)
        have s3 : (M : Int) * (near2piInvTol : Int) * ((2 ^ (piCertBits + e - 52 + cfShiftBits) : Nat) : Int) =
            ((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) * ((cfScale * near2piInvTol : Nat) : Int) := by
          rw [Nat.pow_add, ← hcf_def, Int.natCast_mul (2 ^ (piCertBits + e - 52)) cfScale,
            Int.natCast_mul M (2 ^ (piCertBits + e - 52)), Int.natCast_mul cfScale near2piInvTol]
          exact hm4 _ _ _ _
        have s4 : ((2 ^ (piCertBits - 60) : Nat) : Int) * ((cfScale * near2piInvTol : Nat) : Int) =
            (cfScale : Int) * ((2 ^ (piCertBits - 60) * near2piInvTol : Nat) : Int) := by
          rw [Int.natCast_mul cfScale near2piInvTol, Int.natCast_mul (2 ^ (piCertBits - 60)) near2piInvTol]
          exact hm3 _ _ _
        rw [Int.sub_mul, hm4b (M : Int), hm3b K]; rw [s3] at hA; rw [Int.sub_mul, s4] at hB
        exact hlin_lo _ _ _ _ _ 0 hA hB hC
      · -- `K * (cfScale * near2piInvTol) - M * gammaHi e * near2piInvTol ≤ cfScale`
        apply (Int.mul_le_mul_right (Int.natCast_pos.mpr heps.2.2.2.2.1)).mp
        have hA := Int.mul_le_mul_of_nonneg_left hgHi (Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg near2piInvTol))
        have hB := Int.mul_le_mul_of_nonneg_right hK_hi (Int.natCast_nonneg (cfScale * near2piInvTol))
        have hC := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h4_lt_lo) (Int.natCast_nonneg cfScale)
        have s3 : (M : Int) * (near2piInvTol : Int) * ((2 ^ (piCertBits + e - 52 + cfShiftBits) : Nat) : Int) =
            ((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) * ((cfScale * near2piInvTol : Nat) : Int) := by
          rw [Nat.pow_add, ← hcf_def, Int.natCast_mul (2 ^ (piCertBits + e - 52)) cfScale,
            Int.natCast_mul M (2 ^ (piCertBits + e - 52)), Int.natCast_mul cfScale near2piInvTol]
          exact hm4 _ _ _ _
        have s4 : ((2 ^ (piCertBits - 60) : Nat) : Int) * ((cfScale * near2piInvTol : Nat) : Int) =
            (cfScale : Int) * ((2 ^ (piCertBits - 60) * near2piInvTol : Nat) : Int) := by
          rw [Int.natCast_mul cfScale near2piInvTol, Int.natCast_mul (2 ^ (piCertBits - 60)) near2piInvTol]
          exact hm3 _ _ _
        rw [Int.sub_mul, hm4b (M : Int), hm3b K]; rw [s3] at hA; rw [Int.add_mul, s4] at hB
        exact hlin_hi _ _ _ _ _ 0 hA hB hC

/-! ## Section 5: `remPio2Kernel_exact_pi` (Cody-Waite + Payne-Hanek exact `π/2` approximation) -/

def pio2ProdLo (N : Int) : Int := if 0 ≤ N then N * piCertLo else N * piCertHi
def pio2ProdHi (N : Int) : Int := if 0 ≤ N then N * piCertHi else N * piCertLo

private theorem piCertLo_lt_piCertHi : piCertLo < piCertHi := by decide +kernel

private theorem inv2piFullNat_eq : inv2piFullNat = inv2piNat := by decide +kernel

private theorem pio2Prod_quad_down (Q : Int) (r : Nat) (hr : r < 4) :
    pio2ProdLo (4 * Q + (r : Int)) - (r : Int) * piCertHi ≤ 2 * twoPiProdLo Q ∧
    2 * twoPiProdLo Q ≤ pio2ProdLo (4 * Q + (r : Int)) - (r : Int) * piCertLo ∧
    pio2ProdHi (4 * Q + (r : Int)) - (r : Int) * piCertHi ≤ 2 * twoPiProdHi Q ∧
    2 * twoPiProdHi Q ≤ pio2ProdHi (4 * Q + (r : Int)) - (r : Int) * piCertLo := by
  have hlt := piCertLo_lt_piCertHi
  unfold pio2ProdLo pio2ProdHi twoPiProdLo twoPiProdHi twoPiLo twoPiHi
  by_cases hQ : 0 ≤ Q
  · have hN : 0 ≤ 4 * Q + (r : Int) := by omega
    simp only [hQ, hN, ite_true, Int.add_mul]
    have hmul : (r : Int) * piCertLo ≤ (r : Int) * piCertHi :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) (Int.natCast_nonneg r)
    have s1 : 2 * (Q * (2 * piCertLo)) = 4 * Q * piCertLo := by rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
    have s2 : 2 * (Q * (2 * piCertHi)) = 4 * Q * piCertHi := by rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
    rw [s1, s2]; omega
  · have hN : ¬ 0 ≤ 4 * Q + (r : Int) := by omega
    simp only [hQ, hN, ite_false, Int.add_mul]
    have hmul : (r : Int) * piCertLo ≤ (r : Int) * piCertHi :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) (Int.natCast_nonneg r)
    have s1 : 2 * (Q * (2 * piCertLo)) = 4 * Q * piCertLo := by rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
    have s2 : 2 * (Q * (2 * piCertHi)) = 4 * Q * piCertHi := by rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
    rw [s1, s2]; omega

private theorem pio2Prod_mul4 (Q : Int) :
    pio2ProdLo (4 * Q) = 2 * twoPiProdLo Q ∧ pio2ProdHi (4 * Q) = 2 * twoPiProdHi Q := by
  have h := pio2Prod_quad_down Q 0 (by decide)
  simp only [Int.natCast_zero, Int.add_zero, Int.zero_mul, Int.sub_zero] at h
  exact ⟨Int.le_antisymm h.1 h.2.1, Int.le_antisymm h.2.2.1 h.2.2.2⟩

private theorem pio2Prod_quad_up (Q : Int) (r : Nat) (hr : r < 4) :
    pio2ProdLo (4 * Q + (r : Int)) + ((4 - r : Nat) : Int) * piCertLo ≤ 2 * twoPiProdLo (Q + 1) ∧
    2 * twoPiProdLo (Q + 1) ≤ pio2ProdLo (4 * Q + (r : Int)) + ((4 - r : Nat) : Int) * piCertHi ∧
    pio2ProdHi (4 * Q + (r : Int)) + ((4 - r : Nat) : Int) * piCertLo ≤ 2 * twoPiProdHi (Q + 1) ∧
    2 * twoPiProdHi (Q + 1) ≤ pio2ProdHi (4 * Q + (r : Int)) + ((4 - r : Nat) : Int) * piCertHi := by
  have hlt := piCertLo_lt_piCertHi
  unfold pio2ProdLo pio2ProdHi twoPiProdLo twoPiProdHi twoPiLo twoPiHi
  have hsub : ((4 - r : Nat) : Int) = 4 - (r : Int) := by omega
  have hmul : 4 * piCertLo - (r : Int) * piCertLo ≤ 4 * piCertHi - (r : Int) * piCertHi := by
    have h := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) (by omega : 0 ≤ 4 - (r : Int))
    rw [Int.sub_mul, Int.sub_mul] at h; exact h
  have hmulr : (r : Int) * piCertLo ≤ (r : Int) * piCertHi :=
    Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) (Int.natCast_nonneg r)
  by_cases hQ : 0 ≤ Q
  · have hN : 0 ≤ 4 * Q + (r : Int) := by omega
    have hQ1 : 0 ≤ Q + 1 := by omega
    simp only [hN, hQ1, ite_true, hsub, Int.add_mul, Int.sub_mul, Int.one_mul]
    have s1 : 2 * (Q * (2 * piCertLo) + 2 * piCertLo) = 4 * Q * piCertLo + 4 * piCertLo := by
      rw [Int.mul_add, show (4 : Int) = 2 * 2 by decide]; congr 1 <;> ac_rfl
    have s2 : 2 * (Q * (2 * piCertHi) + 2 * piCertHi) = 4 * Q * piCertHi + 4 * piCertHi := by
      rw [Int.mul_add, show (4 : Int) = 2 * 2 by decide]; congr 1 <;> ac_rfl
    rw [s1, s2]; omega
  · by_cases hQ1 : 0 ≤ Q + 1
    · have hQm1 : Q = -1 := by omega
      subst hQm1
      have hN : ¬ 0 ≤ 4 * (-1 : Int) + (r : Int) := by omega
      simp only [hN, hQ1, ite_true, ite_false, hsub, Int.add_mul, Int.sub_mul, Int.one_mul]
      rw [show (4 : Int) * -1 = -4 by decide,
        Int.neg_mul 4 piCertHi, Int.neg_mul 4 piCertLo,
        Int.neg_mul 1 (2 * piCertLo), Int.one_mul,
        Int.neg_mul 1 (2 * piCertHi), Int.one_mul]
      omega
    · have hN : ¬ 0 ≤ 4 * Q + (r : Int) := by omega
      simp only [hN, hQ1, ite_false, hsub, Int.add_mul, Int.sub_mul, Int.one_mul]
      have s1 : 2 * (Q * (2 * piCertLo) + 2 * piCertLo) = 4 * Q * piCertLo + 4 * piCertLo := by
        rw [Int.mul_add, show (4 : Int) = 2 * 2 by decide]; congr 1 <;> ac_rfl
      have s2 : 2 * (Q * (2 * piCertHi) + 2 * piCertHi) = 4 * Q * piCertHi + 4 * piCertHi := by
        rw [Int.mul_add, show (4 : Int) = 2 * 2 by decide]; congr 1 <;> ac_rfl
      rw [s1, s2]; omega

private theorem cw_base_id (Sy x1 x2 N C Dy P156 Pr : Int) :
    (Sy * (x2 * P156) - (x1 * P156 - N * C * x2) * Dy) * (2 * Pr) =
    2 * Sy * (x2 * (P156 * Pr)) - (2 * x1 * (P156 * Pr) - 2 * N * C * Pr * x2) * Dy := by
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have t1 : Sy * (x2 * P156) * (2 * Pr) = 2 * Sy * (x2 * (P156 * Pr)) := by ac_rfl
  have t2 : x1 * P156 * Dy * (2 * Pr) = 2 * x1 * (P156 * Pr) * Dy := by ac_rfl
  have t3 : N * C * x2 * Dy * (2 * Pr) = 2 * N * C * Pr * x2 * Dy := by ac_rfl
  rw [t1, t2, t3]

private theorem cw_combine_hi (Sy x1 x2 Dy P pioLo cwN e1 e2 eTot : Int)
    (h1 : 2 * Sy * (x2 * P) - (2 * x1 * P - cwN * x2) * Dy ≤ Dy * x2 * e1)
    (h2 : Dy * x2 * (pioLo - cwN) ≤ Dy * x2 * e2)
    (hs : Dy * x2 * e1 + Dy * x2 * e2 ≤ Dy * x2 * eTot) :
    2 * Sy * (x2 * P) - (2 * x1 * P - pioLo * x2) * Dy ≤ Dy * x2 * eTot := by
  rw [Int.sub_mul] at h1 ⊢; rw [Int.mul_sub] at h2
  have a1 : Dy * x2 * pioLo = pioLo * x2 * Dy := by ac_rfl
  have a2 : Dy * x2 * cwN = cwN * x2 * Dy := by ac_rfl
  rw [a1, a2] at h2; omega

private theorem cw_combine_lo (Sy x1 x2 Dy P pioHi cwN e1 e2 eTot : Int)
    (h1 : -(2 * Sy * (x2 * P) - (2 * x1 * P - cwN * x2) * Dy) ≤ Dy * x2 * e1)
    (h2 : Dy * x2 * (cwN - pioHi) ≤ Dy * x2 * e2)
    (hs : Dy * x2 * e1 + Dy * x2 * e2 ≤ Dy * x2 * eTot) :
    (2 * x1 * P - pioHi * x2) * Dy - 2 * Sy * (x2 * P) ≤ Dy * x2 * eTot := by
  rw [Int.sub_mul] at h1 ⊢; rw [Int.mul_sub] at h2
  have a1 : Dy * x2 * pioHi = pioHi * x2 * Dy := by ac_rfl
  have a2 : Dy * x2 * cwN = cwN * x2 * Dy := by ac_rfl
  rw [a1, a2] at h2; omega

/-- Helper: converts Cody-Waite `Pio2CW_num / 2^156` accuracy (`≤ 2^(-65)`) into exact `π/2`
accuracy (`≤ 2^(-64)`) for `|N| ≤ 2^20`. -/
private theorem codyWaite_to_exact_pi (x : F64) (y : DF64) (N : Int)
    (hx : x.isfinite = true) (hyhi : y.hi.isfinite = true) (hylo : y.lo.isfinite = true)
    (hN : N.natAbs ≤ 2 ^ 20)
    (hacc : ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
      (x.toRat.1 * (2 ^ 156 : Nat) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)).natAbs * 2 ^ 65 ≤
      x.toRat.2 * y.hi.toRat.2 * y.lo.toRat.2 * 2 ^ 156) :
    2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
      (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) ≤
      ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - 64) : Nat) : Int) ∧
    (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) -
      2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
      ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - 64) : Nat) : Int) := by
  let Sy := y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)
  let Dy := y.hi.toRat.2 * y.lo.toRat.2
  have hcw := pio2CW_piCert; dsimp only at hcw
  have hcw_eq : (Pio2CW_num : Int) = 143482587720256841293275162491978472764192344513 := rfl
  have hN_err :
      (pio2ProdLo N - 2 * N * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int)) ≤
        ((2 ^ 21 * 2 ^ (piCertBits - 156) : Nat) : Int) ∧
      (2 * N * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int) - pio2ProdHi N) ≤
        ((2 ^ 21 * 2 ^ (piCertBits - 156) : Nat) : Int) := by
    have hlt := piCertLo_lt_piCertHi
    have hd1 : piCertLo - 2 * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int) ≤ 2 * ((2 ^ (piCertBits - 156) : Nat) : Int) := by
      rw [hcw_eq]; omega
    have hd2 : 2 * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int) - piCertLo ≤ 2 * ((2 ^ (piCertBits - 156) : Nat) : Int) := by
      rw [hcw_eq]; omega
    have hd3 : piCertHi - 2 * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int) ≤ 2 * ((2 ^ (piCertBits - 156) : Nat) : Int) := by
      rw [hcw_eq]; omega
    have hd4 : 2 * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int) - piCertHi ≤ 2 * ((2 ^ (piCertBits - 156) : Nat) : Int) := by
      rw [hcw_eq]; omega
    have hpow21 : ((2 ^ 21 * 2 ^ (piCertBits - 156) : Nat) : Int) =
        ((2 ^ 20 : Nat) : Int) * (2 * ((2 ^ (piCertBits - 156) : Nat) : Int)) := by
      rw [Int.natCast_mul]; rw [show ((2 ^ 21 : Nat) : Int) = ((2 ^ 20 : Nat) : Int) * 2 by decide]; ac_rfl
    rw [hpow21]
    unfold pio2ProdLo pio2ProdHi
    by_cases hNp : 0 ≤ N
    · rw [if_pos hNp, if_pos hNp]
      have hNle : N ≤ (2 ^ 20 : Nat) := by omega
      constructor
      · have h1 := Int.mul_le_mul_of_nonneg_left hd1 hNp
        have h2 := Int.mul_le_mul_of_nonneg_right hNle (by decide : (0 : Int) ≤ 2 * ((2 ^ (piCertBits - 156) : Nat) : Int))
        rw [Int.mul_sub] at h1
        have a1 : N * (2 * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int)) =
            2 * N * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int) := by ac_rfl
        rw [a1] at h1; omega
      · have h1 := Int.mul_le_mul_of_nonneg_left hd4 hNp
        have h2 := Int.mul_le_mul_of_nonneg_right hNle (by decide : (0 : Int) ≤ 2 * ((2 ^ (piCertBits - 156) : Nat) : Int))
        rw [Int.mul_sub] at h1
        have a1 : N * (2 * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int)) =
            2 * N * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int) := by ac_rfl
        rw [a1] at h1; omega
    · rw [if_neg hNp, if_neg hNp]
      have hNle : -N ≤ (2 ^ 20 : Nat) := by omega
      constructor
      · have h1 := Int.mul_le_mul_of_nonneg_left hd4 (by omega : 0 ≤ -N)
        have h2 := Int.mul_le_mul_of_nonneg_right hNle (by decide : (0 : Int) ≤ 2 * ((2 ^ (piCertBits - 156) : Nat) : Int))
        rw [Int.mul_sub, Int.neg_mul, Int.neg_mul] at h1
        have a1 : N * (2 * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int)) =
            2 * N * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int) := by ac_rfl
        rw [a1] at h1; omega
      · have h1 := Int.mul_le_mul_of_nonneg_left hd1 (by omega : 0 ≤ -N)
        have h2 := Int.mul_le_mul_of_nonneg_right hNle (by decide : (0 : Int) ≤ 2 * ((2 ^ (piCertBits - 156) : Nat) : Int))
        rw [Int.mul_sub, Int.neg_mul, Int.neg_mul] at h1
        have a1 : N * (2 * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int)) =
            2 * N * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int) := by ac_rfl
        rw [a1] at h1; omega
  have haccI := Int.ofNat_le.mpr hacc
  rw [Int.natCast_mul _ (2 ^ 65),
    Int.natCast_mul (x.toRat.2 * y.hi.toRat.2 * y.lo.toRat.2) (2 ^ 156),
    Int.natCast_mul (x.toRat.2 * y.hi.toRat.2) y.lo.toRat.2,
    Int.natCast_mul x.toRat.2 y.hi.toRat.2] at haccI
  have hpow_c : 2 ^ piCertBits = 2 ^ 156 * 2 ^ (piCertBits - 156) := by decide
  have hscale_acc :
      (Sy * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) - (x.toRat.1 * ((2 ^ 156 : Nat) : Int) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (Dy : Int)).natAbs *
        ((2 * 2 ^ (piCertBits - 156) : Nat) : Int) ≤
      (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 65) : Nat) : Int) := by
    have hmul := Int.mul_le_mul_of_nonneg_right haccI (by decide : (0 : Int) ≤ ((2 ^ (piCertBits + 1 - 156) : Nat) : Int))
    have hL : ((Sy * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) - (x.toRat.1 * ((2 ^ 156 : Nat) : Int) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (Dy : Int)).natAbs : Int) *
        ((2 ^ 65 : Nat) : Int) * ((2 ^ (piCertBits + 1 - 156) : Nat) : Int) =
        (((Sy * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) - (x.toRat.1 * ((2 ^ 156 : Nat) : Int) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (Dy : Int)).natAbs : Int) *
          ((2 * 2 ^ (piCertBits - 156) : Nat) : Int)) * ((2 ^ 65 : Nat) : Int) := by
      have hp : ((2 ^ (piCertBits + 1 - 156) : Nat) : Int) = ((2 * 2 ^ (piCertBits - 156) : Nat) : Int) := by decide
      rw [hp]; ac_rfl
    have hR : (x.toRat.2 : Int) * (y.hi.toRat.2 : Int) * (y.lo.toRat.2 : Int) * ((2 ^ 156 : Nat) : Int) * ((2 ^ (piCertBits + 1 - 156) : Nat) : Int) =
        ((Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 65) : Nat) : Int)) * ((2 ^ 65 : Nat) : Int) := by
      have hp : ((2 ^ 156 : Nat) : Int) * ((2 ^ (piCertBits + 1 - 156) : Nat) : Int) =
          ((2 ^ (piCertBits + 1 - 65) : Nat) : Int) * ((2 ^ 65 : Nat) : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul]; decide
      dsimp only [Dy]; rw [Int.natCast_mul]
      calc
        _ = (y.hi.toRat.2 : Int) * (y.lo.toRat.2 : Int) * (x.toRat.2 : Int) * (((2 ^ 156 : Nat) : Int) * ((2 ^ (piCertBits + 1 - 156) : Nat) : Int)) := by ac_rfl
        _ = (y.hi.toRat.2 : Int) * (y.lo.toRat.2 : Int) * (x.toRat.2 : Int) * (((2 ^ (piCertBits + 1 - 65) : Nat) : Int) * ((2 ^ 65 : Nat) : Int)) := by rw [hp]
        _ = _ := by ac_rfl
    rw [hL, hR] at hmul
    exact (Int.mul_le_mul_right (by decide : (0 : Int) < ((2 ^ 65 : Nat) : Int))).mp hmul
  have hD_nn : (0 : Int) ≤ (Dy : Int) * (x.toRat.2 : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hsum_c : ((2 ^ (piCertBits + 1 - 65) : Nat) : Int) + ((2 ^ 21 * 2 ^ (piCertBits - 156) : Nat) : Int) ≤
      ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) := by decide
  have hsum_scaled := Int.mul_le_mul_of_nonneg_left hsum_c hD_nn
  rw [Int.mul_add] at hsum_scaled
  have hbase_id : (Sy * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
      (x.toRat.1 * ((2 ^ 156 : Nat) : Int) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (Dy : Int)) *
      ((2 * 2 ^ (piCertBits - 156) : Nat) : Int) =
      2 * Sy * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) -
      (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - 2 * N * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int) * (x.toRat.2 : Int)) * (Dy : Int) := by
    rw [hpow_c, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ 156), Int.natCast_mul 2, show ((2 : Nat) : Int) = 2 from rfl]
    exact cw_base_id Sy x.toRat.1 x.toRat.2 N Pio2CW_num Dy ((2 ^ 156 : Nat) : Int) ((2 ^ (piCertBits - 156) : Nat) : Int)
  have hRHS_eq : ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - 64) : Nat) : Int) =
      (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) := by
    dsimp only [Dy]; rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2), Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2)]
  constructor
  · have h1 : (Sy * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
        (x.toRat.1 * ((2 ^ 156 : Nat) : Int) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (Dy : Int)) *
        ((2 * 2 ^ (piCertBits - 156) : Nat) : Int) ≤
        (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 65) : Nat) : Int) := by
      have habs : (Sy * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * ((2 ^ 156 : Nat) : Int) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (Dy : Int)) ≤
          ((Sy * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * ((2 ^ 156 : Nat) : Int) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (Dy : Int)).natAbs : Int) := by omega
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right habs (Int.natCast_nonneg _)) hscale_acc
    have h2 := Int.mul_le_mul_of_nonneg_left hN_err.1 hD_nn
    rw [hbase_id] at h1
    rw [hRHS_eq, Int.natCast_mul x.toRat.2]
    exact cw_combine_hi Sy x.toRat.1 x.toRat.2 Dy ((2 ^ piCertBits : Nat) : Int) (pio2ProdLo N)
      (2 * N * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int))
      ((2 ^ (piCertBits + 1 - 65) : Nat) : Int) ((2 ^ 21 * 2 ^ (piCertBits - 156) : Nat) : Int)
      ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) h1 h2 hsum_scaled
  · have h1 : -((Sy * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
        (x.toRat.1 * ((2 ^ 156 : Nat) : Int) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (Dy : Int)) *
        ((2 * 2 ^ (piCertBits - 156) : Nat) : Int)) ≤
        (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 65) : Nat) : Int) := by
      have habs : -(Sy * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * ((2 ^ 156 : Nat) : Int) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (Dy : Int)) ≤
          ((Sy * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * ((2 ^ 156 : Nat) : Int) - N * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (Dy : Int)).natAbs : Int) := by omega
      rw [← Int.neg_mul]
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right habs (Int.natCast_nonneg _)) hscale_acc
    have h2 := Int.mul_le_mul_of_nonneg_left hN_err.2 hD_nn
    rw [hbase_id] at h1
    rw [hRHS_eq, Int.natCast_mul x.toRat.2]
    exact cw_combine_lo Sy x.toRat.1 x.toRat.2 Dy ((2 ^ piCertBits : Nat) : Int) (pio2ProdHi N)
      (2 * N * (Pio2CW_num : Int) * ((2 ^ (piCertBits - 156) : Nat) : Int))
      ((2 ^ (piCertBits + 1 - 65) : Nat) : Int) ((2 ^ 21 * 2 ^ (piCertBits - 156) : Nat) : Int)
      ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) h1 h2 hsum_scaled

private theorem add_eq_add {a b c d : Int} (h1 : a = c) (h2 : b = d) : a + b = c + d := by rw [h1, h2]
private theorem sub_eq_sub {a b c d : Int} (h1 : a = c) (h2 : b = d) : a - b = c - d := by rw [h1, h2]
private theorem int_bounds_of_natAbs {z : Int} {b : Nat} (h : z.natAbs ≤ b) : -(b : Int) ≤ z ∧ z ≤ (b : Int) := by omega

private theorem ph_fac_lo (a b p128 psh tp : Int) :
    (a * (psh * p128) + b * psh) * tp = ((a * p128 + b) * tp) * psh := by
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  exact add_eq_add (by ac_rfl) (by ac_rfl)

private theorem ph_fac_hi (a b c p128 psh tp : Int) :
    (a * (psh * p128) + b * psh + c) * tp = ((a * p128 + b) * tp) * psh + c * tp := by
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  exact add_eq_add (add_eq_add (by ac_rfl) (by ac_rfl)) rfl

private theorem ph_pow_reord (a b c : Int) : (2 * a) * b * c = (b * a) * (2 * c) := by ac_rfl
private theorem ph_m2x (a b : Int) : a * (2 * b) = 2 * a * b := by ac_rfl
private theorem ph_ms2 (a b c : Int) : a * b * (2 * c) = (2 * a) * c * b := by ac_rfl
private theorem ph_4_to_2 (a b : Int) : 4 * a * b = 2 * (a * (2 * b)) := by rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
private theorem ph_n4_to_n2 (a b : Int) : -4 * a * b = -2 * (a * (2 * b)) := by rw [show (-4 : Int) = (-2) * 2 by decide]; ac_rfl
private theorem ph_32 (a b c : Int) : a * (32 * b) * c = 32 * (a * b * c) := by ac_rfl
private theorem ph_neg_s2 (a b c : Int) : a * b * (2 * c) = -(-2 * a * c * b) := by
  rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_neg]; ac_rfl

private theorem ph_s1_id (a b c d e f : Int) :
    a * c * d * b * e + f * c * d * e = ((a * b + f) * c) * d * e := by
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  exact add_eq_add (by ac_rfl) rfl

private theorem ph_s2_pos (a b c d : Int) :
    (a + b) * c * (2 * d) = (2 * a) * d * c + (d * (2 * b)) * c := by
  rw [Int.add_mul, Int.add_mul]
  exact add_eq_add (by ac_rfl) (by ac_rfl)

private theorem ph_s2_neg (a b c d : Int) :
    (a + 15 * b) * c * (2 * d) = -(-2 * a * d * c) + 30 * (d * b * c) := by
  rw [Int.add_mul, Int.add_mul]
  exact add_eq_add
    (by rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_neg]; ac_rfl)
    (by rw [show (30 : Int) = 15 * 2 by decide]; ac_rfl)

private theorem ph_lin_1 (a b c d e : Int) (h1 : c + a < b) (h2 : 0 ≤ e) (h3 : c + a = d) : a - e ≤ b - c := by omega
private theorem ph_lin_2 (a b c d : Int) (h1 : a < b + c) (h2 : c < d) : a < b + d := by omega
private theorem ph_lin_3 (a b c d e : Int) (h1 : b < d + e) (h2 : c + a = d) : b - c ≤ a + e := by omega
private theorem ph_lin_4 (a b c d e g : Int) (h1 : b < -d + 30 * g) (h2 : -g ≤ e - a) (h3 : c + e = d) (h4 : 0 < g) :
    a - 32 * g ≤ -b - c := by omega
private theorem ph_lin_5 (a b c d e g : Int) (h1 : -d < b) (h2 : -g ≤ a - e) (h3 : c + e = d) (h4 : 0 < g) :
    -b - c ≤ a + 32 * g := by omega
private theorem ph_twoPiLo_nonneg : (0 : Int) ≤ twoPiLo := by decide +kernel
private theorem ph_twoPiHi_pos : (0 : Int) < twoPiHi := by decide +kernel
private theorem ph_inv2pi_lo : 2 ^ 1213 < inv2piNat := by decide +kernel
private theorem ph_2twoPiHi_lt16 : (2 : Int) * twoPiHi < ((2 ^ (piCertBits + 4) : Nat) : Int) := by decide +kernel
private theorem ph_2twoPiHi_lt15 : (2 : Int) * twoPiHi < 15 * ((2 ^ piCertBits : Nat) : Int) := by decide +kernel
private theorem ph_piGap_le14 : (piCertHi - piCertLo).natAbs ≤ 2 ^ 14 := by decide +kernel
private theorem ph_pio2_lo_diff :
    (2 * 949488118409084645196998 * ((2 ^ (piCertBits - 79) : Nat) : Int) - piCertLo).natAbs ≤ 2 ^ (piCertBits - 77) := by
  decide +kernel
private theorem ph_pio2_hi_diff :
    (piCertHi - 2 * 949488118409084645196998 * ((2 ^ (piCertBits - 79) : Nat) : Int)).natAbs ≤ 2 ^ (piCertBits - 77) := by
  decide +kernel
private theorem ph_sum_c_le :
    ((2 ^ (piCertBits + 129 - 74) : Nat) : Int) + ((2 ^ 127 * 2 ^ (piCertBits - 77) : Nat) : Int) +
      ((2 ^ (piCertBits + 5) : Nat) : Int) ≤
    ((2 ^ (piCertBits + 1 - 73) : Nat) : Int) * ((2 ^ 128 : Nat) : Int) := by decide +kernel
private theorem ph_ha1 (a b c d : Int) : 2 * a * b * c * d = 2 * (a * (b * c * d)) := by ac_rfl
private theorem ph_mul_rc (a b c : Int) : a * b * c = a * c * b := by ac_rfl
private theorem ph_hy1 (a b c d e : Int) : a * (b * c * d) * e = b * a * (e * c) * d := by ac_rfl
private theorem ph_hy2 (a b c d e f : Int) : a * b * c * (d * e) * f = a * (d * b * e) * f * c := by ac_rfl
private theorem ph_a1 (a b c d : Int) : a * b * (c * d) = c * d * b * a := by ac_rfl
private theorem ph_a2 (a b c d : Int) : a * b * (c * d) = a * (c * d * b) := by ac_rfl
private theorem ph_a4 (a b c : Int) : a * (b * c) = b * a * c := by ac_rfl
private theorem ph_le_natAbs (z : Int) : z ≤ (z.natAbs : Int) := by omega
private theorem ph_neg_le_natAbs (z : Int) : -z ≤ (z.natAbs : Int) := by omega

private theorem ph_combine_lo (sy fph flo diff c1 c2 c3 rhs : Int)
    (h1 : sy - fph ≤ c1) (h2 : fph - flo ≤ c2) (h3 : flo - c3 ≤ diff) (h4 : c1 + c2 + c3 ≤ rhs) :
    sy - diff ≤ rhs := by omega

private theorem ph_combine_hi (sy fph fhi diff c1 c2 c3 rhs : Int)
    (h1 : -(sy - fph) ≤ c1) (h2 : fhi - fph ≤ c2) (h3 : diff ≤ fhi + c3) (h4 : c1 + c2 + c3 ≤ rhs) :
    diff - sy ≤ rhs := by omega

/-- Payne-Hanek exact `π/2` approximation (`≤ 2^(-73)`) for `1043 ≤ x.expField ≤ 2046`. -/
private theorem paynehanek_exact_pi (x : F64) (hx : x.isfinite = true)
    (heL : 1043 ≤ x.expField) (heU : x.expField ≤ 2046) :
    let (q, y) := paynehanek x
    ∃ N : Int,
      N % 4 = q.val % 4 ∧
      y.hi.isfinite = true ∧ y.lo.isfinite = true ∧
      y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2 ∧
      (y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0) ∧
      y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2 ∧
      2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
          ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) *
          ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) ≤
        ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - 73) : Nat) : Int) ∧
      (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) *
          ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) -
        2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
          ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
        ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - 73) : Nat) : Int) := by
  have hps := paynehanek_spec x
  have hw_ex := paynehanekW_exact_val x heL heU
  generalize hp_eq : paynehanek x = p at hps ⊢
  rcases p with ⟨q, y⟩
  dsimp only at hps ⊢
  let w := paynehanekW x
  let f := remT .i128 (shl_Int w (JInt.lit .i64 2))
  have hq0 : 0 ≤ q.val := hps.1
  have hq4 : q.val ≤ 4 := hps.2.1
  have hqf : 4 * w.val = q.val * 2 ^ 128 + f.val := hps.2.2.1
  have hyhi : y.hi.isfinite = true := hps.2.2.2.1
  have hylo : y.lo.isfinite = true := hps.2.2.2.2.1
  have h7855 := hps.2.2.2.2.2.1
  have hyz := hps.2.2.2.2.2.2.1
  have hyrat := hps.2.2.2.2.2.2.2.1
  have hmul_acc := hps.2.2.2.2.2.2.2.2
  have hfb : -(2 ^ 127 : Int) ≤ f.val ∧ f.val < 2 ^ 127 := by
    have h := f.property; simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, ite_true] at h; omega
  let X : Nat := 2 ^ 52 + x.frac
  have hX_lo : 2 ^ 52 ≤ X := by dsimp [X]; omega
  have hX_hi : X < 2 ^ 53 := by have := Nat.mod_lt x.toBits (by decide : 0 < 2 ^ 52); dsimp [X, Fl.frac]; omega
  let k : Int := (x.expField : Int) - 1075
  let sh : Nat := (1024 - k).toNat
  have hsh_lo : 53 ≤ sh := by dsimp [sh, k]; omega
  have hsh_hi : sh ≤ 1056 := by dsimp [sh, k]; omega
  have hsh_eq : (sh : Int) + k = 1024 := by dsimp [sh, k]; omega
  let Q_hi : Nat := inv2piFullNat / 2 ^ (sh + 192)
  let A : Nat := (inv2piFullNat / 2 ^ sh) % 2 ^ 192
  let R_lo : Nat := inv2piFullNat % 2 ^ sh
  let qA : Nat := ((X * A) / 2 ^ 64) / 2 ^ 128
  let wPos : Nat := ((X * A) / 2 ^ 64) % 2 ^ 128
  let rA : Nat := (X * A) % 2 ^ 64
  let M_int : Nat := X * Q_hi + qA
  let Rem : Nat := rA * 2 ^ sh + X * R_lo
  -- Exact decomposition `X * inv2piNat = M_int * 2^(sh + 192) + wPos * 2^(sh + 64) + Rem`!
  have hinv_decomp : inv2piNat = (Q_hi * 2 ^ 192 + A) * 2 ^ sh + R_lo := by
    rw [← inv2piFullNat_eq]
    have h1 := Nat.div_add_mod inv2piFullNat (2 ^ sh)
    have h2 := Nat.div_add_mod (inv2piFullNat / 2 ^ sh) (2 ^ 192)
    have hdiv : (inv2piFullNat / 2 ^ sh) / 2 ^ 192 = Q_hi := by
      dsimp only [Q_hi]; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [hdiv, Nat.mul_comm (2 ^ 192)] at h2
    rw [Nat.mul_comm (2 ^ sh), ← h2] at h1
    exact h1.symm
  have hXA_decomp : X * A = (qA * 2 ^ 128 + wPos) * 2 ^ 64 + rA := by
    have h1 := Nat.div_add_mod (X * A) (2 ^ 64)
    have h2 := Nat.div_add_mod ((X * A) / 2 ^ 64) (2 ^ 128)
    rw [Nat.mul_comm (2 ^ 128)] at h2
    rw [Nat.mul_comm (2 ^ 64), ← h2] at h1
    exact h1.symm
  have hXinv_decomp : X * inv2piNat = M_int * 2 ^ (sh + 192) + wPos * 2 ^ (sh + 64) + Rem := by
    rw [hinv_decomp, Nat.mul_add, Nat.add_mul (Q_hi * 2 ^ 192) A, Nat.mul_add]
    have h0 : X * (Q_hi * 2 ^ 192 * 2 ^ sh) = X * Q_hi * 2 ^ (sh + 192) := by
      rw [Nat.mul_assoc Q_hi, ← Nat.pow_add, Nat.add_comm 192 sh]
      exact (Nat.mul_assoc X Q_hi (2 ^ (sh + 192))).symm
    have h1 : X * A * 2 ^ sh = qA * 2 ^ (sh + 192) + wPos * 2 ^ (sh + 64) + rA * 2 ^ sh := by
      rw [hXA_decomp, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc qA, ← Nat.pow_add, Nat.mul_assoc qA, ← Nat.pow_add,
        Nat.mul_assoc wPos, ← Nat.pow_add, show 128 + 64 + sh = sh + 192 by omega, show 64 + sh = sh + 64 by omega]
    have h2 : X * (A * 2 ^ sh) = X * A * 2 ^ sh := (Nat.mul_assoc X A (2 ^ sh)).symm
    rw [h0, h2, h1]; dsimp only [M_int, Rem]; rw [Nat.add_mul (X * Q_hi) qA]; simp only [Nat.add_assoc]
  have hRem_lt : Rem + X < 2 ^ 65 * 2 ^ sh := by
    have hrA_lt : rA < 2 ^ 64 := Nat.mod_lt _ (by decide : 0 < 2 ^ 64)
    have hRlo_lt : R_lo < 2 ^ sh := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hX_le_sh : X < 2 ^ sh := Nat.lt_of_lt_of_le hX_hi (Nat.pow_le_pow_right (by decide) hsh_lo)
    have h1 : rA * 2 ^ sh ≤ (2 ^ 64 - 1) * 2 ^ sh := Nat.mul_le_mul_right _ (by omega)
    have h2 : X * R_lo ≤ (2 ^ 53 - 1) * 2 ^ sh := by
      have := Nat.mul_le_mul (show X ≤ 2 ^ 53 - 1 by omega) (Nat.le_of_lt hRlo_lt); exact this
    have h3 : (2 ^ 64 - 1) * 2 ^ sh + (2 ^ 53 - 1) * 2 ^ sh + 2 ^ sh < 2 ^ 65 * 2 ^ sh := by
      calc (2 ^ 64 - 1) * 2 ^ sh + (2 ^ 53 - 1) * 2 ^ sh + 2 ^ sh =
            ((2 ^ 64 - 1) + (2 ^ 53 - 1) + 1) * 2 ^ sh := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        _ < 2 ^ 65 * 2 ^ sh := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos sh)
    dsimp only [Rem]; omega
  -- `M_int ≥ 100000` (since `|x| ≥ 2^20`)!
  have hM_ge : 100000 ≤ M_int := by
    have hinv_lo : 2 ^ 1213 < inv2piNat := ph_inv2pi_lo
    have h1 : 2 ^ 52 * 2 ^ 1213 < X * inv2piNat :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 1213) hX_lo) (Nat.mul_lt_mul_of_pos_left hinv_lo (by omega : 0 < X))
    have htail : wPos * 2 ^ (sh + 64) + Rem < 2 * 2 ^ (sh + 192) := by
      have hw_lt : wPos < 2 ^ 128 := Nat.mod_lt _ (by decide : 0 < 2 ^ 128)
      have h1' : wPos * 2 ^ (sh + 64) < 2 ^ 128 * 2 ^ (sh + 64) := Nat.mul_lt_mul_of_pos_right hw_lt (Nat.two_pow_pos _)
      have h1'' : 2 ^ 128 * 2 ^ (sh + 64) = 2 ^ (sh + 192) := by rw [← Nat.pow_add]; congr 1; omega
      have h2' : Rem < 2 ^ (sh + 192) := by
        have hpow : 2 ^ 65 * 2 ^ sh ≤ 2 ^ (sh + 192) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    have hpow_le : 2 ^ (sh + 192) ≤ 2 ^ 1248 := Nat.pow_le_pow_right (by decide) (by omega)
    have hbig : 100002 * 2 ^ (sh + 192) ≤ X * inv2piNat := by
      have hc : 100002 * 2 ^ 1248 ≤ 2 ^ 52 * 2 ^ 1213 := by
        rw [← Nat.pow_add, show 52 + 1213 = 17 + 1248 by decide, Nat.pow_add]
        exact Nat.mul_le_mul_right _ (by decide)
      exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left 100002 hpow_le) hc) (Nat.le_of_lt h1)
    rw [hXinv_decomp] at hbig
    have hlt2 : M_int * 2 ^ (sh + 192) + 2 * 2 ^ (sh + 192) > 100002 * 2 ^ (sh + 192) := by omega
    rw [← Nat.add_mul] at hlt2
    have := Nat.lt_of_mul_lt_mul_right hlt2
    omega
  -- Exact rational value of `x` scaled by `2^(sh + 192 + piCertBits)`:
  -- `x.toRat.1 * 2^(sh + 192 + piCertBits) = signedMantissa x.signbit (X * 2^(1216 + piCertBits)) * x.toRat.2`!
  have hx_pow : x.toRat.1 * ((2 ^ (sh + 192 + piCertBits) : Nat) : Int) =
      signedMantissa x.signbit (X * 2 ^ (1216 + piCertBits)) * (x.toRat.2 : Int) := by
    have hxt := normal_toRat_piCertBits x hx (by omega)
    have hpc : 52 ≤ piCertBits := by decide
    have hsh_x : sh + (x.expField - 1023) = 1076 := by dsimp only [k] at hsh_eq; omega
    have hexp : (sh + 192) + (piCertBits + (x.expField - 1023) - 52) = 1216 + piCertBits := by omega
    have hm := congrArg (fun v => v * ((2 ^ (sh + 192) : Nat) : Int)) hxt
    have hL : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * ((2 ^ (sh + 192) : Nat) : Int) =
        x.toRat.1 * ((2 ^ (sh + 192 + piCertBits) : Nat) : Int) := by
      rw [Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add, Nat.add_comm piCertBits]
    have hR : signedMantissa x.signbit ((2 ^ 52 + x.frac) * 2 ^ (piCertBits + (x.expField - 1023) - 52)) * (x.toRat.2 : Int) *
        ((2 ^ (sh + 192) : Nat) : Int) =
        signedMantissa x.signbit (X * 2 ^ (1216 + piCertBits)) * (x.toRat.2 : Int) := by
      dsimp only [X]
      rw [Int.mul_right_comm, ← sm_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm _ (sh + 192), hexp]
    rw [hL, hR] at hm; exact hm
  -- From `inv2pi_piCert`: `X * inv2piNat * twoPiLo < X * 2^(1216 + piCertBits) < (X * inv2piNat + X) * twoPiHi`!
  have hcert := inv2pi_piCert
  have hXposI : (0 : Int) < (X : Int) := Int.natCast_pos.mpr (by omega)
  have hX_lo_pi : ((X * inv2piNat : Nat) : Int) * twoPiLo < ((X * 2 ^ (1216 + piCertBits) : Nat) : Int) := by
    have := Int.mul_lt_mul_of_pos_left hcert.1 hXposI
    rw [Int.natCast_mul X inv2piNat, Int.natCast_mul X (2 ^ (1216 + piCertBits))]
    rw [← Int.mul_assoc] at this; exact this
  have hX_hi_pi : ((X * 2 ^ (1216 + piCertBits) : Nat) : Int) < ((X * inv2piNat + X : Nat) : Int) * twoPiHi := by
    have := Int.mul_lt_mul_of_pos_left hcert.2 hXposI
    rw [Int.natCast_mul X (2 ^ (1216 + piCertBits)), Int.natCast_add (X * inv2piNat) X, Int.natCast_mul X inv2piNat]
    rw [← Int.mul_assoc, Int.natCast_add inv2piNat 1, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_add, Int.mul_one] at this
    exact this
  -- Choose `Q_2pi` and `N = 4 * Q_2pi + q.val`, and prove the exact `2 * x * 2^piCertBits - pio2ProdLo/Hi N` bounds vs `f.val / 2^128 * piCertLo/Hi`!
  let Q_2pi : Int := if x.signbit then (if wPos = 0 then -(M_int : Int) else -(M_int : Int) - 1) else (M_int : Int)
  let N : Int := 4 * Q_2pi + q.val
  have hN_mod : N % 4 = q.val % 4 := by dsimp only [N]; omega
  -- Key identity: `4 * Q_2pi * 2^128 + 4 * w.val = N * 2^128 + f.val` and relates to `M_int * 2^128 + wPos`!
  have hQw_sign :
      (x.signbit = false → 0 ≤ N ∧
        (N * ((2 ^ 128 : Nat) : Int) + f.val) = 4 * ((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int))) ∧
      (x.signbit = true → N < 0 ∧
        (N * ((2 ^ 128 : Nat) : Int) + f.val) = -4 * ((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int))) := by
    have hw_val : w.val = if x.signbit then (((2 ^ 128 - wPos) % 2 ^ 128 : Nat) : Int) else (wPos : Int) := hw_ex
    have hwPos_lt : wPos < 2 ^ 128 := Nat.mod_lt _ (by decide : 0 < 2 ^ 128)
    have hp128 : ((2 ^ 128 : Nat) : Int) = (2 ^ 128 : Int) := by decide
    constructor
    · intro hs
      have hQ : Q_2pi = (M_int : Int) := by dsimp only [Q_2pi]; rw [hs]; rfl
      have hw' : w.val = (wPos : Int) := by rw [hs] at hw_val; exact hw_val
      refine ⟨by dsimp only [N]; rw [hQ]; omega, ?_⟩
      dsimp only [N]; rw [hQ, hp128, Int.add_mul, Int.add_assoc, ← hqf, hw', Int.mul_add, Int.mul_assoc]
    · intro hs
      have hw' : w.val = (((2 ^ 128 - wPos) % 2 ^ 128 : Nat) : Int) := by rw [hs] at hw_val; exact hw_val
      by_cases hw0 : wPos = 0
      · have hQ : Q_2pi = -(M_int : Int) := by dsimp only [Q_2pi]; rw [hs, if_pos rfl, if_pos hw0]
        have hw0' : w.val = 0 := by rw [hw', hw0]; decide
        refine ⟨by dsimp only [N]; rw [hQ]; omega, ?_⟩
        dsimp only [N]; rw [hQ, hw0, hp128, Int.add_mul, Int.add_assoc, ← hqf, hw0']; omega
      · have hQ : Q_2pi = -(M_int : Int) - 1 := by dsimp only [Q_2pi]; rw [hs, if_pos rfl, if_neg hw0]
        have hw1' : w.val = (2 ^ 128 : Int) - (wPos : Int) := by
          rw [hw', Nat.mod_eq_of_lt (by omega : 2 ^ 128 - wPos < 2 ^ 128), Int.ofNat_sub (Nat.le_of_lt hwPos_lt), hp128]
        refine ⟨by dsimp only [N]; rw [hQ]; omega, ?_⟩
        dsimp only [N]; rw [hQ, hp128, Int.add_mul, Int.add_assoc, ← hqf, hw1']
        rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.mul_one, Int.neg_mul, Int.neg_mul, Int.mul_add, Int.mul_assoc 4]
        omega
  -- Prove the two `f * piCert` bounds directly using top-level algebra helpers (zero `congr 1`/`ac_rfl` on large powers!).
  have hf_bounds :
      f.val * piCertLo * (x.toRat.2 : Int) - ((x.toRat.2 * 2 ^ (piCertBits + 5) : Nat) : Int) ≤
        (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) * ((2 ^ 128 : Nat) : Int) ∧
      (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) * ((2 ^ 128 : Nat) : Int) ≤
        f.val * piCertHi * (x.toRat.2 : Int) + ((x.toRat.2 * 2 ^ (piCertBits + 5) : Nat) : Int) := by
    have hpow_sh : 2 ^ (sh + 192) = 2 ^ (sh + 64) * 2 ^ 128 := by rw [← Nat.pow_add, Nat.add_assoc]
    have hsh_pos : (0 : Int) < ((2 ^ (sh + 64) : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
    have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
    -- Extract the unsigned lower bracket:
    have hu_lo : (((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiLo) * ((2 ^ (sh + 64) : Nat) : Int) <
        ((X * 2 ^ (1216 + piCertBits) : Nat) : Int) := by
      have h1 : ((M_int * 2 ^ (sh + 192) + wPos * 2 ^ (sh + 64) : Nat) : Int) ≤ ((X * inv2piNat : Nat) : Int) := by
        apply Int.ofNat_le.mpr; rw [hXinv_decomp]; omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 ph_twoPiLo_nonneg
      have hL : ((M_int * 2 ^ (sh + 192) + wPos * 2 ^ (sh + 64) : Nat) : Int) * twoPiLo =
          (((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiLo) * ((2 ^ (sh + 64) : Nat) : Int) := by
        rw [hpow_sh, Int.natCast_add, Int.natCast_mul M_int, Int.natCast_mul (2 ^ (sh + 64)), Int.natCast_mul wPos]
        exact ph_fac_lo _ _ _ _ _
      rw [hL] at h2; exact Int.lt_of_le_of_lt h2 hX_lo_pi
    -- Express `2 * x.toRat.1 * 2^piCertBits * 2^128 * 2^(sh + 64)` via `hx_pow`!
    have hx_id : (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int)) * ((2 ^ 128 : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int) =
        2 * signedMantissa x.signbit (X * 2 ^ (1216 + piCertBits)) * (x.toRat.2 : Int) := by
      have hp : ((2 ^ piCertBits : Nat) : Int) * ((2 ^ 128 : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int) =
          ((2 ^ (sh + 192 + piCertBits) : Nat) : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
        exact congrArg (fun m => ((2 ^ m : Nat) : Int)) (by omega)
      rw [ph_ha1, hp, hx_pow, Int.mul_assoc]
    cases hs : x.signbit
    · obtain ⟨hN_nn, hNf_eq⟩ := hQw_sign.1 hs
      rw [hs] at hx_id; unfold signedMantissa at hx_id; rw [if_neg (by decide)] at hx_id
      have hpLo : pio2ProdLo N = N * piCertLo := by unfold pio2ProdLo; rw [if_pos hN_nn]
      have hpHi : pio2ProdHi N = N * piCertHi := by unfold pio2ProdHi; rw [if_pos hN_nn]
      rw [hpLo, hpHi]
      have h2lo : (N * ((2 ^ 128 : Nat) : Int) + f.val) * piCertLo =
          2 * (((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiLo) := by
        rw [hNf_eq]; unfold twoPiLo; exact ph_4_to_2 _ _
      have h2hi : (N * ((2 ^ 128 : Nat) : Int) + f.val) * piCertHi =
          2 * (((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiHi) := by
        rw [hNf_eq]; unfold twoPiHi; exact ph_4_to_2 _ _
      constructor
      · apply (Int.mul_le_mul_right hsh_pos).mp
        have h1 := Int.mul_lt_mul_of_pos_right hu_lo (Int.mul_pos (by decide : (0 : Int) < 2) hdx)
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, hx_id]
        have s1 : N * piCertLo * (x.toRat.2 : Int) * ((2 ^ 128 : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int) +
            f.val * piCertLo * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) =
            ((N * ((2 ^ 128 : Nat) : Int) + f.val) * piCertLo) * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) :=
          ph_s1_id _ _ _ _ _ _
        rw [ph_ms2, ← h2lo, ph_m2x] at h1
        have hpos_e : (0 : Int) ≤ ((x.toRat.2 * 2 ^ (piCertBits + 5) : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        exact ph_lin_1 _ _ _ _ _ (by rw [s1]; exact h1) hpos_e s1
      · apply (Int.mul_le_mul_right hsh_pos).mp
        rw [Int.sub_mul, Int.sub_mul, Int.add_mul (f.val * piCertHi * (x.toRat.2 : Int)), hx_id]
        have s1 : N * piCertHi * (x.toRat.2 : Int) * ((2 ^ 128 : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int) +
            f.val * piCertHi * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) =
            ((N * ((2 ^ 128 : Nat) : Int) + f.val) * piCertHi) * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) :=
          ph_s1_id _ _ _ _ _ _
        have hrem_pi4 : ((Rem + X : Nat) : Int) * twoPiHi < ((2 ^ (sh + 64) * 2 ^ (piCertBits + 4) : Nat) : Int) := by
          have h1' := Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hRem_lt) ph_twoPiHi_pos
          have hc : (2 : Int) * twoPiHi < ((2 ^ (piCertBits + 4) : Nat) : Int) := ph_2twoPiHi_lt16
          have h2' := Int.mul_lt_mul_of_pos_left hc (Int.natCast_pos.mpr (Nat.two_pow_pos (sh + 64)))
          have hpow : ((2 ^ 65 * 2 ^ sh : Nat) : Int) * twoPiHi = ((2 ^ (sh + 64) : Nat) : Int) * (2 * twoPiHi) := by
            rw [Int.natCast_mul (2 ^ 65), show ((2 ^ 65 : Nat) : Int) = 2 * ((2 ^ 64 : Nat) : Int) by decide,
              Nat.pow_add, Int.natCast_mul (2 ^ sh)]
            exact ph_pow_reord _ _ _
          rw [hpow] at h1'; rw [Int.natCast_mul (2 ^ (sh + 64))]
          exact Int.lt_trans h1' h2'
        have hu_hi4 : ((X * 2 ^ (1216 + piCertBits) : Nat) : Int) <
            ((((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiHi) + ((2 ^ (piCertBits + 4) : Nat) : Int)) * ((2 ^ (sh + 64) : Nat) : Int) := by
          rw [hXinv_decomp] at hX_hi_pi
          have hR : ((M_int * 2 ^ (sh + 192) + wPos * 2 ^ (sh + 64) + Rem + X : Nat) : Int) * twoPiHi =
              (((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiHi) * ((2 ^ (sh + 64) : Nat) : Int) +
              ((Rem + X : Nat) : Int) * twoPiHi := by
            rw [hpow_sh, Nat.add_assoc (M_int * _ + _), Int.natCast_add (M_int * _ + _), Int.natCast_add (M_int * _),
              Int.natCast_mul M_int, Int.natCast_mul (2 ^ (sh + 64)), Int.natCast_mul wPos]
            exact ph_fac_hi _ _ _ _ _ _
          rw [hR] at hX_hi_pi
          rw [Int.add_mul]; rw [Int.natCast_mul (2 ^ (sh + 64)), Int.mul_comm ((2 ^ (sh + 64) : Nat) : Int)] at hrem_pi4
          exact ph_lin_2 _ _ _ _ hX_hi_pi hrem_pi4
        have h1' := Int.mul_lt_mul_of_pos_right hu_hi4 (Int.mul_pos (by decide : (0 : Int) < 2) hdx)
        have s2' : ((((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiHi) + ((2 ^ (piCertBits + 4) : Nat) : Int)) *
            ((2 ^ (sh + 64) : Nat) : Int) * (2 * (x.toRat.2 : Int)) =
            (2 * (((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiHi)) * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) +
            ((x.toRat.2 * 2 ^ (piCertBits + 5) : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int) := by
          have hp : ((2 ^ (piCertBits + 5) : Nat) : Int) = 2 * ((2 ^ (piCertBits + 4) : Nat) : Int) := by
            rw [show piCertBits + 5 = (piCertBits + 4) + 1 by decide, Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
          rw [Int.natCast_mul x.toRat.2, hp]
          exact ph_s2_pos _ _ _ _
        rw [s2', ← h2hi, ph_m2x] at h1'
        exact ph_lin_3 _ _ _ _ _ h1' s1
    · obtain ⟨hN_neg, hNf_eq⟩ := hQw_sign.2 hs
      rw [hs] at hx_id; unfold signedMantissa at hx_id; rw [if_pos rfl, Int.mul_neg, Int.neg_mul] at hx_id
      have hpLo : pio2ProdLo N = N * piCertHi := by unfold pio2ProdLo; rw [if_neg (by omega : ¬ 0 ≤ N)]
      have hpHi : pio2ProdHi N = N * piCertLo := by unfold pio2ProdHi; rw [if_neg (by omega : ¬ 0 ≤ N)]
      rw [hpLo, hpHi]
      have h2lo : (N * ((2 ^ 128 : Nat) : Int) + f.val) * piCertLo =
          -2 * (((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiLo) := by
        rw [hNf_eq]; unfold twoPiLo; exact ph_n4_to_n2 _ _
      have h2hi : (N * ((2 ^ 128 : Nat) : Int) + f.val) * piCertHi =
          -2 * (((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiHi) := by
        rw [hNf_eq]; unfold twoPiHi; exact ph_n4_to_n2 _ _
      have hfd_small : -((2 ^ piCertBits : Nat) : Int) ≤ f.val * (piCertHi - piCertLo) ∧
          f.val * (piCertHi - piCertLo) ≤ ((2 ^ piCertBits : Nat) : Int) := by
        have h1 : f.val.natAbs ≤ 2 ^ 127 := by omega
        have h2 : (piCertHi - piCertLo).natAbs ≤ 2 ^ 14 := ph_piGap_le14
        have h3 : (f.val * (piCertHi - piCertLo)).natAbs = f.val.natAbs * (piCertHi - piCertLo).natAbs := Int.natAbs_mul _ _
        have h4 : 2 ^ 127 * 2 ^ 14 ≤ 2 ^ piCertBits := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
        have h5 : (f.val * (piCertHi - piCertLo)).natAbs ≤ 2 ^ piCertBits := Nat.le_trans (by rw [h3]; exact Nat.mul_le_mul h1 h2) h4
        exact int_bounds_of_natAbs h5
      have hrem_pi15 : ((Rem + X : Nat) : Int) * twoPiHi < ((2 ^ (sh + 64) : Nat) : Int) * (15 * ((2 ^ piCertBits : Nat) : Int)) := by
        have h1' := Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hRem_lt) ph_twoPiHi_pos
        have hc : (2 : Int) * twoPiHi < 15 * ((2 ^ piCertBits : Nat) : Int) := ph_2twoPiHi_lt15
        have h2' := Int.mul_lt_mul_of_pos_left hc (Int.natCast_pos.mpr (Nat.two_pow_pos (sh + 64)))
        have hpow : ((2 ^ 65 * 2 ^ sh : Nat) : Int) * twoPiHi = ((2 ^ (sh + 64) : Nat) : Int) * (2 * twoPiHi) := by
          rw [Int.natCast_mul (2 ^ 65), show ((2 ^ 65 : Nat) : Int) = 2 * ((2 ^ 64 : Nat) : Int) by decide,
            Nat.pow_add, Int.natCast_mul (2 ^ sh)]
          exact ph_pow_reord _ _ _
        rw [hpow] at h1'; exact Int.lt_trans h1' h2'
      have hu_hi15 : ((X * 2 ^ (1216 + piCertBits) : Nat) : Int) <
          ((((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiHi) + 15 * ((2 ^ piCertBits : Nat) : Int)) * ((2 ^ (sh + 64) : Nat) : Int) := by
        rw [hXinv_decomp] at hX_hi_pi
        have hR : ((M_int * 2 ^ (sh + 192) + wPos * 2 ^ (sh + 64) + Rem + X : Nat) : Int) * twoPiHi =
            (((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiHi) * ((2 ^ (sh + 64) : Nat) : Int) +
            ((Rem + X : Nat) : Int) * twoPiHi := by
          rw [hpow_sh, Nat.add_assoc (M_int * _ + _), Int.natCast_add (M_int * _ + _), Int.natCast_add (M_int * _),
            Int.natCast_mul M_int, Int.natCast_mul (2 ^ (sh + 64)), Int.natCast_mul wPos]
          exact ph_fac_hi _ _ _ _ _ _
        rw [hR] at hX_hi_pi
        rw [Int.add_mul, Int.mul_comm (15 * ((2 ^ piCertBits : Nat) : Int))]
        exact ph_lin_2 _ _ _ _ hX_hi_pi hrem_pi15
      constructor
      · apply (Int.mul_le_mul_right hsh_pos).mp
        have h1' := Int.mul_lt_mul_of_pos_right hu_hi15 (Int.mul_pos (by decide : (0 : Int) < 2) hdx)
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, hx_id]
        have s1 : N * piCertHi * (x.toRat.2 : Int) * ((2 ^ 128 : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int) +
            f.val * piCertHi * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) =
            ((N * ((2 ^ 128 : Nat) : Int) + f.val) * piCertHi) * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) :=
          ph_s1_id _ _ _ _ _ _
        have s2 : ((((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiHi) + 15 * ((2 ^ piCertBits : Nat) : Int)) *
            ((2 ^ (sh + 64) : Nat) : Int) * (2 * (x.toRat.2 : Int)) =
            -(((N * ((2 ^ 128 : Nat) : Int) + f.val) * piCertHi) * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int)) +
            30 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int)) := by
          rw [h2hi]; exact ph_s2_neg _ _ _ _
        rw [s2, ph_m2x] at h1'
        have hfd := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hfd_small.1 (Int.le_of_lt hdx)) (Int.le_of_lt hsh_pos)
        rw [Int.mul_sub, Int.sub_mul, Int.sub_mul] at hfd
        have h32 : ((x.toRat.2 * 2 ^ (piCertBits + 5) : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int) =
            32 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int)) := by
          rw [Int.natCast_mul x.toRat.2, show ((2 ^ (piCertBits + 5) : Nat) : Int) = 32 * ((2 ^ piCertBits : Nat) : Int) by
            rw [Nat.pow_add, Nat.mul_comm, Int.natCast_mul]; rfl]
          exact ph_32 _ _ _
        have h1x : ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) =
            ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) * ((2 ^ (sh + 64) : Nat) : Int) := by
          rw [Int.mul_comm ((2 ^ piCertBits : Nat) : Int)]
        rw [Int.neg_mul, Int.neg_mul, h1x] at hfd; rw [h32]
        have hpos_x : (0 : Int) < ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) * ((2 ^ (sh + 64) : Nat) : Int) :=
          Int.mul_pos (Int.mul_pos hdx (Int.natCast_pos.mpr (Nat.two_pow_pos _))) hsh_pos
        exact ph_lin_4 _ _ _ _ _ _ h1' hfd s1 hpos_x
      · apply (Int.mul_le_mul_right hsh_pos).mp
        have h1' := Int.mul_lt_mul_of_pos_right hu_lo (Int.mul_pos (by decide : (0 : Int) < 2) hdx)
        rw [Int.sub_mul, Int.sub_mul, Int.add_mul (f.val * piCertHi * (x.toRat.2 : Int)), hx_id]
        have s1 : N * piCertLo * (x.toRat.2 : Int) * ((2 ^ 128 : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int) +
            f.val * piCertLo * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) =
            ((N * ((2 ^ 128 : Nat) : Int) + f.val) * piCertLo) * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) :=
          ph_s1_id _ _ _ _ _ _
        have s2 : ((M_int : Int) * ((2 ^ 128 : Nat) : Int) + (wPos : Int)) * twoPiLo * ((2 ^ (sh + 64) : Nat) : Int) * (2 * (x.toRat.2 : Int)) =
            -(((N * ((2 ^ 128 : Nat) : Int) + f.val) * piCertLo) * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int)) := by
          rw [h2lo]; exact ph_neg_s2 _ _ _
        rw [s2, ph_m2x] at h1'
        have hfd := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hfd_small.1 (Int.le_of_lt hdx)) (Int.le_of_lt hsh_pos)
        rw [Int.mul_sub, Int.sub_mul, Int.sub_mul] at hfd
        have h32 : ((x.toRat.2 * 2 ^ (piCertBits + 5) : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int) =
            32 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int) * ((2 ^ (sh + 64) : Nat) : Int)) := by
          rw [Int.natCast_mul x.toRat.2, show ((2 ^ (piCertBits + 5) : Nat) : Int) = 32 * ((2 ^ piCertBits : Nat) : Int) by
            rw [Nat.pow_add, Nat.mul_comm, Int.natCast_mul]; rfl]
          exact ph_32 _ _ _
        have h1x : ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) * ((2 ^ (sh + 64) : Nat) : Int) =
            ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) * ((2 ^ (sh + 64) : Nat) : Int) := by
          rw [Int.mul_comm ((2 ^ piCertBits : Nat) : Int)]
        rw [Int.neg_mul, Int.neg_mul, h1x] at hfd; rw [h32]
        have hpos_x : (0 : Int) < ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) * ((2 ^ (sh + 64) : Nat) : Int) :=
          Int.mul_pos (Int.mul_pos hdx (Int.natCast_pos.mpr (Nat.two_pow_pos _))) hsh_pos
        exact ph_lin_5 _ _ _ _ _ _ h1' hfd s1 hpos_x
  -- Combine `hf_bounds` + `hmul_acc` (`≤ 2^(-74)`) + `pio2PH_piCert` (`≤ 2^(-78)`) -> `≤ 2^(-73)`!
  refine ⟨N, hN_mod, hyhi, hylo, h7855, hyz, hyrat, ?_⟩
  let Sy := y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)
  let Dy := y.hi.toRat.2 * y.lo.toRat.2
  have hDy_pos : (0 : Int) < (Dy : Int) := Int.natCast_pos.mpr (Nat.mul_pos (den_pos y.hi hyhi) (den_pos y.lo hylo))
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
  have hph_err :
      (f.val * (2 * 949488118409084645196998 * ((2 ^ (piCertBits - 79) : Nat) : Int) - piCertLo)) ≤
        ((2 ^ 127 * 2 ^ (piCertBits - 77) : Nat) : Int) ∧
      (f.val * (piCertHi - 2 * 949488118409084645196998 * ((2 ^ (piCertBits - 79) : Nat) : Int))) ≤
        ((2 ^ 127 * 2 ^ (piCertBits - 77) : Nat) : Int) := by
    have ha1 := ph_pio2_lo_diff
    have ha2 := ph_pio2_hi_diff
    have hf127 : f.val.natAbs ≤ 2 ^ 127 := by omega
    have m1 := Nat.mul_le_mul hf127 ha1
    have m2 := Nat.mul_le_mul hf127 ha2
    rw [← Int.natAbs_mul] at m1 m2
    exact ⟨(int_bounds_of_natAbs m1).2, (int_bounds_of_natAbs m2).2⟩
  have hmulI := Int.ofNat_le.mpr hmul_acc
  rw [Int.natCast_mul _ (2 ^ 74), Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2) (2 ^ 207)] at hmulI
  have hscale_y :
      (Sy * ((2 ^ 207 : Nat) : Int) - f.val * 949488118409084645196998 * (Dy : Int)).natAbs *
        ((2 * 2 ^ (piCertBits - 79) : Nat) : Int) ≤
      (Dy : Int) * ((2 ^ (piCertBits + 129 - 74) : Nat) : Int) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hmulI (Int.natCast_nonneg (2 * 2 ^ (piCertBits - 79)))
    have hL : ((Sy * ((2 ^ 207 : Nat) : Int) - f.val * 949488118409084645196998 * (Dy : Int)).natAbs : Int) *
        ((2 ^ 74 : Nat) : Int) * ((2 * 2 ^ (piCertBits - 79) : Nat) : Int) =
        (((Sy * ((2 ^ 207 : Nat) : Int) - f.val * 949488118409084645196998 * (Dy : Int)).natAbs : Int) *
          ((2 * 2 ^ (piCertBits - 79) : Nat) : Int)) * ((2 ^ 74 : Nat) : Int) :=
      ph_mul_rc _ _ _
    have hR : (Dy : Int) * ((2 ^ 207 : Nat) : Int) * ((2 * 2 ^ (piCertBits - 79) : Nat) : Int) =
        ((Dy : Int) * ((2 ^ (piCertBits + 129 - 74) : Nat) : Int)) * ((2 ^ 74 : Nat) : Int) := by
      have hp : ((2 ^ 207 : Nat) : Int) * ((2 * 2 ^ (piCertBits - 79) : Nat) : Int) =
          ((2 ^ (piCertBits + 129 - 74) : Nat) : Int) * ((2 ^ 74 : Nat) : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul]; apply congrArg Int.ofNat
        rw [show 2 * 2 ^ (piCertBits - 79) = 2 ^ (piCertBits - 78) by
          rw [show piCertBits - 78 = (piCertBits - 79) + 1 by decide, Nat.pow_succ, Nat.mul_comm]]
        rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide)
      rw [Int.mul_assoc, hp, ← Int.mul_assoc]
    rw [hL, hR] at hmul
    exact (Int.mul_le_mul_right (Int.natCast_pos.mpr (Nat.two_pow_pos 74))).mp hmul
  have hsum_c := ph_sum_c_le
  have hDx_nn : (0 : Int) ≤ (Dy : Int) * (x.toRat.2 : Int) := Int.mul_nonneg (Int.le_of_lt hDy_pos) (Int.le_of_lt hdx)
  have htot := Int.mul_le_mul_of_nonneg_left hsum_c hDx_nn
  rw [Int.mul_add, Int.mul_add] at htot
  have hy_id : (Sy * ((2 ^ 207 : Nat) : Int) - f.val * 949488118409084645196998 * (Dy : Int)) *
      ((2 * 2 ^ (piCertBits - 79) : Nat) : Int) * (x.toRat.2 : Int) =
      2 * Sy * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * ((2 ^ 128 : Nat) : Int) -
      f.val * (2 * 949488118409084645196998 * ((2 ^ (piCertBits - 79) : Nat) : Int)) * (x.toRat.2 : Int) * (Dy : Int) := by
    have hp : ((2 ^ 207 : Nat) : Int) * ((2 * 2 ^ (piCertBits - 79) : Nat) : Int) =
        2 * ((2 ^ piCertBits : Nat) : Int) * ((2 ^ 128 : Nat) : Int) := by
      rw [← Int.natCast_mul, show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_mul 2, ← Int.natCast_mul]; apply congrArg Int.ofNat
      rw [show 2 * 2 ^ (piCertBits - 79) = 2 ^ (piCertBits - 78) by
        rw [show piCertBits - 78 = (piCertBits - 79) + 1 by decide, Nat.pow_succ, Nat.mul_comm]]
      rw [show 2 * 2 ^ piCertBits = 2 ^ (piCertBits + 1) by rw [Nat.pow_succ 2 piCertBits, Nat.mul_comm]]
      rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide)
    rw [Int.sub_mul, Int.sub_mul]
    apply sub_eq_sub
    · calc
        Sy * ((2 ^ 207 : Nat) : Int) * ((2 * 2 ^ (piCertBits - 79) : Nat) : Int) * (x.toRat.2 : Int) =
            Sy * (((2 ^ 207 : Nat) : Int) * ((2 * 2 ^ (piCertBits - 79) : Nat) : Int)) * (x.toRat.2 : Int) := by
              rw [Int.mul_assoc Sy]
        _ = Sy * (2 * ((2 ^ piCertBits : Nat) : Int) * ((2 ^ 128 : Nat) : Int)) * (x.toRat.2 : Int) := by rw [hp]
        _ = 2 * Sy * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * ((2 ^ 128 : Nat) : Int) := by
            rw [Int.natCast_mul x.toRat.2]; exact ph_hy1 _ _ _ _ _
    · rw [Int.natCast_mul 2, show ((2 : Nat) : Int) = 2 from rfl]; exact ph_hy2 _ _ _ _ _ _
  have hRHS_eq : ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - 73) : Nat) : Int) =
      (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 73) : Nat) : Int) := by
    dsimp only [Dy]; rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2), Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2)]
  constructor
  · apply (Int.mul_le_mul_right (Int.natCast_pos.mpr (Nat.two_pow_pos 128))).mp
    have h1 : (Sy * ((2 ^ 207 : Nat) : Int) - f.val * 949488118409084645196998 * (Dy : Int)) *
        ((2 * 2 ^ (piCertBits - 79) : Nat) : Int) * (x.toRat.2 : Int) ≤
        (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 129 - 74) : Nat) : Int) := by
      have ha := Int.le_trans (Int.mul_le_mul_of_nonneg_right (ph_le_natAbs _) (Int.natCast_nonneg _)) hscale_y
      have hb := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt hdx)
      have hR : (Dy : Int) * ((2 ^ (piCertBits + 129 - 74) : Nat) : Int) * (x.toRat.2 : Int) =
          (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 129 - 74) : Nat) : Int) := ph_mul_rc _ _ _
      rw [hR] at hb; exact hb
    have h2 := Int.mul_le_mul_of_nonneg_left hph_err.1 hDx_nn
    have h3 := Int.mul_le_mul_of_nonneg_left hf_bounds.1 (Int.le_of_lt hDy_pos)
    rw [hy_id] at h1
    rw [Int.mul_sub, Int.mul_sub] at h2
    rw [Int.mul_sub] at h3
    rw [hRHS_eq, Int.sub_mul]
    have a1 : (Dy : Int) * (x.toRat.2 : Int) * (f.val * (2 * 949488118409084645196998 * ((2 ^ (piCertBits - 79) : Nat) : Int))) =
        f.val * (2 * 949488118409084645196998 * ((2 ^ (piCertBits - 79) : Nat) : Int)) * (x.toRat.2 : Int) * (Dy : Int) := ph_a1 _ _ _ _
    have a2 : (Dy : Int) * (x.toRat.2 : Int) * (f.val * piCertLo) = (Dy : Int) * (f.val * piCertLo * (x.toRat.2 : Int)) := ph_a2 _ _ _ _
    have a3 : (Dy : Int) * ((x.toRat.2 * 2 ^ (piCertBits + 5) : Nat) : Int) =
        (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 5) : Nat) : Int) := by
      rw [Int.natCast_mul x.toRat.2, ← Int.mul_assoc]
    have a4 : (Dy : Int) * ((2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) * ((2 ^ 128 : Nat) : Int)) =
        (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) * (Dy : Int) * ((2 ^ 128 : Nat) : Int) := ph_a4 _ _ _
    have a5 : (Dy : Int) * (x.toRat.2 : Int) * (((2 ^ (piCertBits + 1 - 73) : Nat) : Int) * ((2 ^ 128 : Nat) : Int)) =
        (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 73) : Nat) : Int) * ((2 ^ 128 : Nat) : Int) :=
      (Int.mul_assoc _ _ _).symm
    rw [a1, a2] at h2; rw [a3, a4] at h3; rw [a5] at htot
    change 2 * Sy * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * ((2 ^ 128 : Nat) : Int) -
        (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) * (Dy : Int) * ((2 ^ 128 : Nat) : Int) ≤ _
    exact ph_combine_lo _ _ _ _ _ _ _ _ h1 h2 h3 htot
  · apply (Int.mul_le_mul_right (Int.natCast_pos.mpr (Nat.two_pow_pos 128))).mp
    have h1 : -((Sy * ((2 ^ 207 : Nat) : Int) - f.val * 949488118409084645196998 * (Dy : Int)) *
        ((2 * 2 ^ (piCertBits - 79) : Nat) : Int) * (x.toRat.2 : Int)) ≤
        (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 129 - 74) : Nat) : Int) := by
      have ha := Int.le_trans (Int.mul_le_mul_of_nonneg_right (ph_neg_le_natAbs _) (Int.natCast_nonneg _)) hscale_y
      have hb := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt hdx)
      rw [Int.neg_mul, Int.neg_mul] at hb
      have hR : (Dy : Int) * ((2 ^ (piCertBits + 129 - 74) : Nat) : Int) * (x.toRat.2 : Int) =
          (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 129 - 74) : Nat) : Int) := ph_mul_rc _ _ _
      rw [hR] at hb; exact hb
    have h2 := Int.mul_le_mul_of_nonneg_left hph_err.2 hDx_nn
    have h3 := Int.mul_le_mul_of_nonneg_left hf_bounds.2 (Int.le_of_lt hDy_pos)
    rw [hy_id] at h1
    rw [Int.mul_sub, Int.mul_sub] at h2
    rw [Int.mul_add (Dy : Int) (f.val * piCertHi * (x.toRat.2 : Int))] at h3
    rw [hRHS_eq, Int.sub_mul]
    have a1 : (Dy : Int) * (x.toRat.2 : Int) * (f.val * (2 * 949488118409084645196998 * ((2 ^ (piCertBits - 79) : Nat) : Int))) =
        f.val * (2 * 949488118409084645196998 * ((2 ^ (piCertBits - 79) : Nat) : Int)) * (x.toRat.2 : Int) * (Dy : Int) := ph_a1 _ _ _ _
    have a2 : (Dy : Int) * (x.toRat.2 : Int) * (f.val * piCertHi) = (Dy : Int) * (f.val * piCertHi * (x.toRat.2 : Int)) := ph_a2 _ _ _ _
    have a3 : (Dy : Int) * ((x.toRat.2 * 2 ^ (piCertBits + 5) : Nat) : Int) =
        (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 5) : Nat) : Int) := by
      rw [Int.natCast_mul x.toRat.2, ← Int.mul_assoc]
    have a4 : (Dy : Int) * ((2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) * ((2 ^ 128 : Nat) : Int)) =
        (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) * (Dy : Int) * ((2 ^ 128 : Nat) : Int) := ph_a4 _ _ _
    have a5 : (Dy : Int) * (x.toRat.2 : Int) * (((2 ^ (piCertBits + 1 - 73) : Nat) : Int) * ((2 ^ 128 : Nat) : Int)) =
        (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 73) : Nat) : Int) * ((2 ^ 128 : Nat) : Int) :=
      (Int.mul_assoc _ _ _).symm
    rw [a1, a2] at h2; rw [a3, a4] at h3; rw [a5] at htot
    change (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) * (Dy : Int) * ((2 ^ 128 : Nat) : Int) -
        2 * Sy * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * ((2 ^ 128 : Nat) : Int) ≤ _
    exact ph_combine_hi _ _ _ _ _ _ _ _ h1 h2 h3 htot

/-- Unified exact-`π/2` specification of `remPio2Kernel x` for every finite `x` with `|x| ≥ pi4o2.1`. -/
theorem remPio2Kernel_exact_pi (x : F64) (hx : x.isfinite = true)
    (hmag : pi4o2.1.magnitude ≤ x.magnitude) :
    let (n, y) := remPio2Kernel x
    let errBits : Nat := if (poshighword64 x).val < 0x413921fb then 64 else 73
    ∃ N : Int,
      N % 4 = n.val % 4 ∧
      y.hi.isfinite = true ∧ y.lo.isfinite = true ∧
      y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2 ∧
      (y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0) ∧
      y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2 ∧
      2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
          ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) *
          ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) ≤
        ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - errBits) : Nat) : Int) ∧
      (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) *
          ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) -
        2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
          ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
        ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - errBits) : Nat) : Int) := by
  have hpi4m : pi4o2.1.magnitude = 0x401921fb54442d18 := by decide +kernel
  have hdiv_lo : (0x401921fb : Int) ≤ ((x.magnitude / 2 ^ 32 : Nat) : Int) := by omega
  unfold remPio2Kernel
  dsimp only
  have hn1 : ¬ (poshighword64 x).val ≤ 0x400f6a7a := by rw [poshighword64_val x]; omega
  simp only [hn1, ite_false]
  by_cases h1 : (poshighword64 x).val ≤ 0x401c463b
  · have hn2 : ¬ (poshighword64 x).val ≤ 0x4015fdbc := by rw [poshighword64_val x]; clear hn1 h1; omega
    have hlt_ph : (poshighword64 x).val < 0x413921fb := by rw [poshighword64_val x] at h1 ⊢; clear hn1 hn2; omega
    simp only [h1, ite_true, hn2, ite_false, hlt_ph]
    by_cases heq : (poshighword64 x).val = 0x401921fb
    · simp only [heq, beq_self_eq_true, ite_true]
      have h := codyWaiteExtPio2_spec x hx (Or.inl ⟨heq, by rw [← hpi4m]; exact hmag⟩)
      generalize hc : codyWaiteExtPio2 (fun h => shr_Int h (JInt.lit .i64 20)) x (poshighword64 x) = p at h ⊢
      rcases p with ⟨n, y⟩; dsimp only at h ⊢
      have hcw := codyWaite_to_exact_pi x y n.val hx h.2.2.1 h.2.2.2.1 h.2.1 h.2.2.2.2.2.2.2
      exact ⟨n.val, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, hcw.1, hcw.2⟩
    · have hneq : ((poshighword64 x).val == 0x401921fb) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hneq, Bool.false_eq_true, ite_false]
      have hlo_cw : 0x401921fc ≤ (poshighword64 x).val := by
        rw [poshighword64_val x] at heq ⊢; clear hn1 hn2 h1 hlt_ph hneq; omega
      have h := codyWaite2cPio2_spec x hx hlo_cw h1
      dsimp only at h
      generalize hc : (if lt_float (zero_float .f64) x then
        codyWaite2cPio2 (fun v : F64 => neg_float v) (fun (a b c : F64) => muladd_float a b c) x (Fl.ofBits 0x4010000000000000) (JInt.lit .i64 4)
        else codyWaite2cPio2 (fun v : F64 => neg_float v) (fun (a b c : F64) => muladd_float a b c) x (Fl.ofBits 0xc010000000000000) (JInt.lit .i64 (-4))) = p at h ⊢
      rcases p with ⟨n, y⟩; dsimp only at h ⊢
      have hcw := codyWaite_to_exact_pi x y n.val hx h.2.1 h.2.2.1 (by have := h.1; omega) h.2.2.2.2.2.2
      exact ⟨n.val, rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hcw.1, hcw.2⟩
  · simp only [h1, ite_false]
    by_cases h2 : (poshighword64 x).val < 0x413921fb
    · simp only [h2, ite_true]
      have hlo_ext : 0x401c463c ≤ (poshighword64 x).val := by
        rw [poshighword64_val x] at h1 ⊢; clear hn1 h2; omega
      have h := codyWaiteExtPio2_spec x hx (Or.inr ⟨hlo_ext, h2⟩)
      generalize hc : codyWaiteExtPio2 (fun h => shr_Int h (JInt.lit .i64 20)) x (poshighword64 x) = p at h ⊢
      rcases p with ⟨n, y⟩; dsimp only at h ⊢
      have hcw := codyWaite_to_exact_pi x y n.val hx h.2.2.1 h.2.2.2.1 h.2.1 h.2.2.2.2.2.2.2
      exact ⟨n.val, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, hcw.1, hcw.2⟩
    · simp only [h2, ite_false]
      have hx_exp_eq : x.expField = x.magnitude / 2 ^ 52 := by
        unfold Fl.expField Fl.magnitude; change (x.toBits / 2 ^ 52) % 2048 = (x.toBits % 2 ^ 63) / 2 ^ 52
        rw [show (2 : Nat) ^ 63 = 2 ^ 52 * 2048 by decide, Nat.mod_mul_right_div_self]
      have heL : 1043 ≤ x.expField := by rw [poshighword64_val x] at h2; clear hn1 h1; omega
      have heU : x.expField ≤ 2046 := by
        have hlt : x.expField < 2048 := Nat.mod_lt _ (by decide : 0 < 2048)
        unfold Fl.isfinite at hx; simp only [bne_iff_ne] at hx; change x.expField ≠ 2047 at hx; clear hn1 h1 h2; omega
      exact paynehanek_exact_pi x hx heL heU

/-! ## Section 6: `rem2piDown_reduction_approx` and `rem2piUp_reduction_approx` -/

private theorem band_i64_two_val (n : JInt .i64) :
    (band n (JInt.lit .i64 2)).val = if 2 ≤ n.val % 4 then 2 else 0 := by
  have hand : (BitVec.ofInt 64 n.val &&& BitVec.ofInt 64 2).toNat = (n.val % (2 ^ 64 : Int)).toNat &&& 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofInt]; rfl
  change wrapInt .i64 (BitVec.ofInt 64 n.val &&& BitVec.ofInt 64 2).toInt = _
  rw [BitVec.toInt_eq_toNat_cond, hand]
  let m : Nat := (n.val % (2 ^ 64 : Int)).toNat
  have hm_and : m &&& 2 = if 2 ≤ m % 4 then 2 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi1 : i = 1
    · subst hi1
      have htb2 : (2 : Nat).testBit 1 = true := by decide
      rw [htb2, Bool.and_true]
      have hm1 : m.testBit 1 = decide (2 ≤ m % 4) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [Nat.pow_one]
        by_cases h : 2 ≤ m % 4 <;> simp [h] <;> omega
      rw [hm1]
      by_cases h : 2 ≤ m % 4 <;> simp [h] <;> decide
    · have htb2 : (2 : Nat).testBit i = false := by
        cases i with
        | zero => decide
        | succ j =>
          cases j with
          | zero => exact absurd rfl hi1
          | succ k => exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [htb2, Bool.and_false]
      by_cases h : 2 ≤ m % 4 <;> simp only [h, ite_true, ite_false]
      · exact htb2.symm
      · exact (Nat.zero_testBit i).symm
  have hm_mod4 : m % 4 = (n.val % 4).toNat := by
    have hnn : 0 ≤ n.val % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
    have h4 : (n.val % (2 ^ 64 : Int)) % 4 = n.val % 4 := by omega
    dsimp only [m]; omega
  rw [show (n.val % (2 ^ 64 : Int)).toNat &&& 2 = m &&& 2 from rfl, hm_and]
  have hiff : 2 ≤ m % 4 ↔ 2 ≤ n.val % 4 := by
    have : 0 ≤ n.val % 4 := Int.emod_nonneg _ (by decide)
    omega
  by_cases h : 2 ≤ n.val % 4
  · rw [if_pos (hiff.mpr h), if_pos h]; decide
  · rw [if_neg (by omega : ¬ 2 ≤ m % 4), if_neg h]; decide

private theorem pi1o2_acc_props :
    pi1o2.1.isfinite = true ∧ pi1o2.2.isfinite = true ∧
    1020 ≤ pi1o2.1.expField ∧ pi1o2.1.expField ≤ 1026 ∧
    pi1o2.2.toRat.1.natAbs * 2 ^ 50 < pi1o2.2.toRat.2 ∧
    pi1o2.1.magnitude = 0x3ff921fb54442d18 ∧
    (pi1o2.1.toRat.1 * (pi1o2.2.toRat.2 : Int) + pi1o2.2.toRat.1 * (pi1o2.1.toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) -
      pio2ProdLo 1 * ((pi1o2.1.toRat.2 * pi1o2.2.toRat.2 : Nat) : Int) ≤
      ((pi1o2.1.toRat.2 * pi1o2.2.toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) ∧
    pio2ProdHi 1 * ((pi1o2.1.toRat.2 * pi1o2.2.toRat.2 : Nat) : Int) -
      (pi1o2.1.toRat.1 * (pi1o2.2.toRat.2 : Int) + pi1o2.2.toRat.1 * (pi1o2.1.toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) ≤
      ((pi1o2.1.toRat.2 * pi1o2.2.toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) := by decide +kernel

private theorem pi2o2_acc_props :
    pi2o2.1.isfinite = true ∧ pi2o2.2.isfinite = true ∧
    1020 ≤ pi2o2.1.expField ∧ pi2o2.1.expField ≤ 1026 ∧
    pi2o2.2.toRat.1.natAbs * 2 ^ 50 < pi2o2.2.toRat.2 ∧
    pi1o2.1.magnitude ≤ pi2o2.1.magnitude ∧
    (pi2o2.1.toRat.1 * (pi2o2.2.toRat.2 : Int) + pi2o2.2.toRat.1 * (pi2o2.1.toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) -
      pio2ProdLo 2 * ((pi2o2.1.toRat.2 * pi2o2.2.toRat.2 : Nat) : Int) ≤
      ((pi2o2.1.toRat.2 * pi2o2.2.toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) ∧
    pio2ProdHi 2 * ((pi2o2.1.toRat.2 * pi2o2.2.toRat.2 : Nat) : Int) -
      (pi2o2.1.toRat.1 * (pi2o2.2.toRat.2 : Int) + pi2o2.2.toRat.1 * (pi2o2.1.toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) ≤
      ((pi2o2.1.toRat.2 * pi2o2.2.toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) := by decide +kernel

private theorem pi3o2_acc_props :
    pi3o2.1.isfinite = true ∧ pi3o2.2.isfinite = true ∧
    1020 ≤ pi3o2.1.expField ∧ pi3o2.1.expField ≤ 1026 ∧
    pi3o2.2.toRat.1.natAbs * 2 ^ 50 < pi3o2.2.toRat.2 ∧
    pi1o2.1.magnitude ≤ pi3o2.1.magnitude ∧
    (pi3o2.1.toRat.1 * (pi3o2.2.toRat.2 : Int) + pi3o2.2.toRat.1 * (pi3o2.1.toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) -
      pio2ProdLo 3 * ((pi3o2.1.toRat.2 * pi3o2.2.toRat.2 : Nat) : Int) ≤
      ((pi3o2.1.toRat.2 * pi3o2.2.toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) ∧
    pio2ProdHi 3 * ((pi3o2.1.toRat.2 * pi3o2.2.toRat.2 : Nat) : Int) -
      (pi3o2.1.toRat.1 * (pi3o2.2.toRat.2 : Int) + pi3o2.2.toRat.1 * (pi3o2.1.toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) ≤
      ((pi3o2.1.toRat.2 * pi3o2.2.toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) := by decide +kernel

private theorem pi4o2_acc_props :
    pi4o2.1.isfinite = true ∧ pi4o2.2.isfinite = true ∧
    1020 ≤ pi4o2.1.expField ∧ pi4o2.1.expField ≤ 1026 ∧
    pi4o2.2.toRat.1.natAbs * 2 ^ 50 < pi4o2.2.toRat.2 ∧
    pi1o2.1.magnitude ≤ pi4o2.1.magnitude ∧
    (pi4o2.1.toRat.1 * (pi4o2.2.toRat.2 : Int) + pi4o2.2.toRat.1 * (pi4o2.1.toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) -
      pio2ProdLo 4 * ((pi4o2.1.toRat.2 * pi4o2.2.toRat.2 : Nat) : Int) ≤
      ((pi4o2.1.toRat.2 * pi4o2.2.toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) ∧
    pio2ProdHi 4 * ((pi4o2.1.toRat.2 * pi4o2.2.toRat.2 : Nat) : Int) -
      (pi4o2.1.toRat.1 * (pi4o2.2.toRat.2 : Int) + pi4o2.2.toRat.1 * (pi4o2.1.toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) ≤
      ((pi4o2.1.toRat.2 * pi4o2.2.toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) := by decide +kernel

private theorem npi1o2_acc_props :
    (neg_float pi1o2.1).isfinite = true ∧ (neg_float pi1o2.2).isfinite = true ∧
    1020 ≤ (neg_float pi1o2.1).expField ∧ (neg_float pi1o2.1).expField ≤ 1026 ∧
    (neg_float pi1o2.2).toRat.1.natAbs * 2 ^ 50 < (neg_float pi1o2.2).toRat.2 ∧
    pi1o2.1.magnitude ≤ (neg_float pi1o2.1).magnitude ∧
    ((neg_float pi1o2.1).toRat.1 * ((neg_float pi1o2.2).toRat.2 : Int) + (neg_float pi1o2.2).toRat.1 * ((neg_float pi1o2.1).toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) -
      pio2ProdLo (-1) * (((neg_float pi1o2.1).toRat.2 * (neg_float pi1o2.2).toRat.2 : Nat) : Int) ≤
      (((neg_float pi1o2.1).toRat.2 * (neg_float pi1o2.2).toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) ∧
    pio2ProdHi (-1) * (((neg_float pi1o2.1).toRat.2 * (neg_float pi1o2.2).toRat.2 : Nat) : Int) -
      ((neg_float pi1o2.1).toRat.1 * ((neg_float pi1o2.2).toRat.2 : Int) + (neg_float pi1o2.2).toRat.1 * ((neg_float pi1o2.1).toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) ≤
      (((neg_float pi1o2.1).toRat.2 * (neg_float pi1o2.2).toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) := by decide +kernel

private theorem npi2o2_acc_props :
    (neg_float pi2o2.1).isfinite = true ∧ (neg_float pi2o2.2).isfinite = true ∧
    1020 ≤ (neg_float pi2o2.1).expField ∧ (neg_float pi2o2.1).expField ≤ 1026 ∧
    (neg_float pi2o2.2).toRat.1.natAbs * 2 ^ 50 < (neg_float pi2o2.2).toRat.2 ∧
    pi1o2.1.magnitude ≤ (neg_float pi2o2.1).magnitude ∧
    ((neg_float pi2o2.1).toRat.1 * ((neg_float pi2o2.2).toRat.2 : Int) + (neg_float pi2o2.2).toRat.1 * ((neg_float pi2o2.1).toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) -
      pio2ProdLo (-2) * (((neg_float pi2o2.1).toRat.2 * (neg_float pi2o2.2).toRat.2 : Nat) : Int) ≤
      (((neg_float pi2o2.1).toRat.2 * (neg_float pi2o2.2).toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) ∧
    pio2ProdHi (-2) * (((neg_float pi2o2.1).toRat.2 * (neg_float pi2o2.2).toRat.2 : Nat) : Int) -
      ((neg_float pi2o2.1).toRat.1 * ((neg_float pi2o2.2).toRat.2 : Int) + (neg_float pi2o2.2).toRat.1 * ((neg_float pi2o2.1).toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) ≤
      (((neg_float pi2o2.1).toRat.2 * (neg_float pi2o2.2).toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) := by decide +kernel

private theorem npi3o2_acc_props :
    (neg_float pi3o2.1).isfinite = true ∧ (neg_float pi3o2.2).isfinite = true ∧
    1020 ≤ (neg_float pi3o2.1).expField ∧ (neg_float pi3o2.1).expField ≤ 1026 ∧
    (neg_float pi3o2.2).toRat.1.natAbs * 2 ^ 50 < (neg_float pi3o2.2).toRat.2 ∧
    pi1o2.1.magnitude ≤ (neg_float pi3o2.1).magnitude ∧
    ((neg_float pi3o2.1).toRat.1 * ((neg_float pi3o2.2).toRat.2 : Int) + (neg_float pi3o2.2).toRat.1 * ((neg_float pi3o2.1).toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) -
      pio2ProdLo (-3) * (((neg_float pi3o2.1).toRat.2 * (neg_float pi3o2.2).toRat.2 : Nat) : Int) ≤
      (((neg_float pi3o2.1).toRat.2 * (neg_float pi3o2.2).toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) ∧
    pio2ProdHi (-3) * (((neg_float pi3o2.1).toRat.2 * (neg_float pi3o2.2).toRat.2 : Nat) : Int) -
      ((neg_float pi3o2.1).toRat.1 * ((neg_float pi3o2.2).toRat.2 : Int) + (neg_float pi3o2.2).toRat.1 * ((neg_float pi3o2.1).toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) ≤
      (((neg_float pi3o2.1).toRat.2 * (neg_float pi3o2.2).toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) := by decide +kernel

private theorem npi4o2_acc_props :
    (neg_float pi4o2.1).isfinite = true ∧ (neg_float pi4o2.2).isfinite = true ∧
    1020 ≤ (neg_float pi4o2.1).expField ∧ (neg_float pi4o2.1).expField ≤ 1026 ∧
    (neg_float pi4o2.2).toRat.1.natAbs * 2 ^ 50 < (neg_float pi4o2.2).toRat.2 ∧
    pi1o2.1.magnitude ≤ (neg_float pi4o2.1).magnitude ∧
    ((neg_float pi4o2.1).toRat.1 * ((neg_float pi4o2.2).toRat.2 : Int) + (neg_float pi4o2.2).toRat.1 * ((neg_float pi4o2.1).toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) -
      pio2ProdLo (-4) * (((neg_float pi4o2.1).toRat.2 * (neg_float pi4o2.2).toRat.2 : Nat) : Int) ≤
      (((neg_float pi4o2.1).toRat.2 * (neg_float pi4o2.2).toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) ∧
    pio2ProdHi (-4) * (((neg_float pi4o2.1).toRat.2 * (neg_float pi4o2.2).toRat.2 : Nat) : Int) -
      ((neg_float pi4o2.1).toRat.1 * ((neg_float pi4o2.2).toRat.2 : Int) + (neg_float pi4o2.2).toRat.1 * ((neg_float pi4o2.1).toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) ≤
      (((neg_float pi4o2.1).toRat.2 * (neg_float pi4o2.2).toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int) := by decide +kernel

private theorem y_sum_aux (y : DF64)
    (hyhi : y.hi.isfinite = true) (hylo : y.lo.isfinite = true)
    (h7855 : y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2)
    (hyrat : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2) :
    (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)).natAbs * 10000 ≤
      7856 * (y.hi.toRat.2 * y.lo.toRat.2) ∧
    y.lo.toRat.1.natAbs * 2 ^ 36 < y.lo.toRat.2 ∧
    y.hi.magnitude < pi1o2.1.magnitude := by
  have hdhi := den_pos y.hi hyhi; have hdlo := den_pos y.lo hylo
  have hlo36 : y.lo.toRat.1.natAbs * 2 ^ 36 < y.lo.toRat.2 := by
    have h1 := Nat.mul_le_mul_right 10000 hyrat
    have h2 := Nat.mul_le_mul_right y.lo.toRat.2 h7855
    have hA : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 * 10000 = (y.lo.toRat.1.natAbs * 2 ^ 36) * (16 * 10000 * y.hi.toRat.2) := by
      rw [show (2 ^ 40 : Nat) = 2 ^ 36 * 16 by decide]; ac_rfl
    have hB : y.hi.toRat.1.natAbs * y.lo.toRat.2 * 10000 ≤ 7855 * y.hi.toRat.2 * y.lo.toRat.2 := by
      rw [show y.hi.toRat.1.natAbs * y.lo.toRat.2 * 10000 = y.hi.toRat.1.natAbs * 10000 * y.lo.toRat.2 by ac_rfl]; exact h2
    have hC : 7855 * y.hi.toRat.2 * y.lo.toRat.2 < y.lo.toRat.2 * (16 * 10000 * y.hi.toRat.2) := by
      have := Nat.mul_lt_mul_of_pos_right (by decide : 7855 < 16 * 10000) (Nat.mul_pos hdhi hdlo)
      calc
        7855 * y.hi.toRat.2 * y.lo.toRat.2 = 7855 * (y.hi.toRat.2 * y.lo.toRat.2) := by ac_rfl
        _ < 16 * 10000 * (y.hi.toRat.2 * y.lo.toRat.2) := this
        _ = _ := by ac_rfl
    rw [hA] at h1
    exact Nat.lt_of_mul_lt_mul_right (by omega :
      (y.lo.toRat.1.natAbs * 2 ^ 36) * (16 * 10000 * y.hi.toRat.2) < y.lo.toRat.2 * (16 * 10000 * y.hi.toRat.2))
  have hsum : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)).natAbs * 10000 ≤
      7856 * (y.hi.toRat.2 * y.lo.toRat.2) := by
    have htri := Int.natAbs_add_le (y.hi.toRat.1 * (y.lo.toRat.2 : Int)) (y.lo.toRat.1 * (y.hi.toRat.2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right 10000 htri; rw [Nat.add_mul] at h1
    have hA : y.hi.toRat.1.natAbs * y.lo.toRat.2 * 10000 ≤ 7855 * (y.hi.toRat.2 * y.lo.toRat.2) := by
      have := Nat.mul_le_mul_right y.lo.toRat.2 h7855
      calc _ = y.hi.toRat.1.natAbs * 10000 * y.lo.toRat.2 := by ac_rfl
        _ ≤ _ := this
        _ = _ := by ac_rfl
    have hB : y.lo.toRat.1.natAbs * y.hi.toRat.2 * 10000 ≤ y.hi.toRat.2 * y.lo.toRat.2 := by
      have hlt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by decide : 10000 ≤ 2 ^ 36)) hlo36
      have := Nat.mul_le_mul_right y.hi.toRat.2 (Nat.le_of_lt hlt)
      calc _ = y.lo.toRat.1.natAbs * 10000 * y.hi.toRat.2 := by ac_rfl
        _ ≤ _ := this
        _ = _ := by ac_rfl
    omega
  have hmag : y.hi.magnitude < pi1o2.1.magnitude := by
    by_cases h : y.hi.magnitude < pi1o2.1.magnitude
    · exact h
    · exfalso
      have hle := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 pi1o2.1 y.hi pi1o2_acc_props.1 hyhi (Nat.not_lt.mp h)
      have hp1 : pi1o2.1.toRat = (7074237752028440, 2 ^ 52) := by decide +kernel
      rw [hp1] at hle; dsimp only at hle
      change 7074237752028440 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * 2 ^ 52 at hle
      have h1 := Nat.mul_le_mul_right 10000 hle
      have h2 := Nat.mul_le_mul_right (2 ^ 52) h7855
      have hlt := Nat.mul_lt_mul_of_pos_right (by decide : 7855 * 2 ^ 52 < 7074237752028440 * 10000) hdhi
      have a1 : y.hi.toRat.1.natAbs * 2 ^ 52 * 10000 = y.hi.toRat.1.natAbs * 10000 * 2 ^ 52 := by ac_rfl
      have a2 : 7074237752028440 * y.hi.toRat.2 * 10000 = 7074237752028440 * 10000 * y.hi.toRat.2 := by ac_rfl
      have a3 : 7855 * y.hi.toRat.2 * 2 ^ 52 = 7855 * 2 ^ 52 * y.hi.toRat.2 := by ac_rfl
      rw [a1, a2] at h1; rw [a3] at h2
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hlt)
  exact ⟨hsum, hlo36, hmag⟩

private theorem add22_combine_lo (Nrs Drs Dy Dc Sy Sc x1 x2 pN pm pQ P Pe88 Pek Pe103 Pe15 PeOut : Int)
    (hA : ((Sy * Dc + Sc * Dy) * Drs - Nrs * (Dy * Dc)) * (2 * P) * x2 ≤ Drs * Dy * Dc * x2 * Pe88)
    (hB : ((2 * x1 * P - pN * x2) * Dy - 2 * Sy * (x2 * P)) * (Drs * Dc) ≤ Dy * x2 * Pek * (Drs * Dc))
    (hC : (pm * Dc - Sc * (2 * P)) * (Drs * Dy * x2) ≤ Dc * Pe103 * (Drs * Dy * x2))
    (hD : Drs * Dy * Dc * x2 * (pN - pm - 2 * pQ) ≤ Drs * Dy * Dc * x2 * Pe15)
    (hBud : Drs * Dy * Dc * x2 * Pe88 + Drs * Dy * Dc * x2 * Pek + Drs * Dy * Dc * x2 * Pe103 + Drs * Dy * Dc * x2 * Pe15 ≤
      Drs * Dy * Dc * x2 * (2 * PeOut)) :
    ((x1 * P - pQ * x2) * Drs - Nrs * (x2 * P)) * (2 * Dy * Dc) ≤ Drs * x2 * PeOut * (2 * Dy * Dc) := by
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub] at hA hB hC hD ⊢
  have t1 : Nrs * (Dy * Dc) * (2 * P) * x2 = Nrs * (x2 * P) * (2 * Dy * Dc) := by ac_rfl
  have t2 : Sy * Dc * Drs * (2 * P) * x2 = 2 * Sy * (x2 * P) * (Drs * Dc) := by ac_rfl
  have t3 : Sc * Dy * Drs * (2 * P) * x2 = Sc * (2 * P) * (Drs * Dy * x2) := by ac_rfl
  have t4 : 2 * x1 * P * Dy * (Drs * Dc) = x1 * P * Drs * (2 * Dy * Dc) := by ac_rfl
  have t5 : pN * x2 * Dy * (Drs * Dc) = Drs * Dy * Dc * x2 * pN := by ac_rfl
  have t6 : pm * Dc * (Drs * Dy * x2) = Drs * Dy * Dc * x2 * pm := by ac_rfl
  have t7 : pQ * x2 * Drs * (2 * Dy * Dc) = Drs * Dy * Dc * x2 * (2 * pQ) := by ac_rfl
  have t8 : Dy * x2 * Pek * (Drs * Dc) = Drs * Dy * Dc * x2 * Pek := by ac_rfl
  have t9 : Dc * Pe103 * (Drs * Dy * x2) = Drs * Dy * Dc * x2 * Pe103 := by ac_rfl
  have t10 : Drs * Dy * Dc * x2 * (2 * PeOut) = Drs * x2 * PeOut * (2 * Dy * Dc) := by ac_rfl
  rw [t1, t2, t3] at hA; rw [t4, t5, t8] at hB; rw [t6, t9] at hC; rw [t10] at hBud; rw [t7]; omega

private theorem add22_combine_hi (Nrs Drs Dy Dc Sy Sc x1 x2 pN pm pQ P Pe88 Pek Pe103 Pe15 PeOut : Int)
    (hA : (Nrs * (Dy * Dc) - (Sy * Dc + Sc * Dy) * Drs) * (2 * P) * x2 ≤ Drs * Dy * Dc * x2 * Pe88)
    (hB : (2 * Sy * (x2 * P) - (2 * x1 * P - pN * x2) * Dy) * (Drs * Dc) ≤ Dy * x2 * Pek * (Drs * Dc))
    (hC : (Sc * (2 * P) - pm * Dc) * (Drs * Dy * x2) ≤ Dc * Pe103 * (Drs * Dy * x2))
    (hD : Drs * Dy * Dc * x2 * (2 * pQ - (pN - pm)) ≤ Drs * Dy * Dc * x2 * Pe15)
    (hBud : Drs * Dy * Dc * x2 * Pe88 + Drs * Dy * Dc * x2 * Pek + Drs * Dy * Dc * x2 * Pe103 + Drs * Dy * Dc * x2 * Pe15 ≤
      Drs * Dy * Dc * x2 * (2 * PeOut)) :
    (Nrs * (x2 * P) - (x1 * P - pQ * x2) * Drs) * (2 * Dy * Dc) ≤ Drs * x2 * PeOut * (2 * Dy * Dc) := by
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub] at hA hB hC hD ⊢
  have t1 : Nrs * (Dy * Dc) * (2 * P) * x2 = Nrs * (x2 * P) * (2 * Dy * Dc) := by ac_rfl
  have t2 : Sy * Dc * Drs * (2 * P) * x2 = 2 * Sy * (x2 * P) * (Drs * Dc) := by ac_rfl
  have t3 : Sc * Dy * Drs * (2 * P) * x2 = Sc * (2 * P) * (Drs * Dy * x2) := by ac_rfl
  have t4 : 2 * x1 * P * Dy * (Drs * Dc) = x1 * P * Drs * (2 * Dy * Dc) := by ac_rfl
  have t5 : pN * x2 * Dy * (Drs * Dc) = Drs * Dy * Dc * x2 * pN := by ac_rfl
  have t6 : pm * Dc * (Drs * Dy * x2) = Drs * Dy * Dc * x2 * pm := by ac_rfl
  have t7 : pQ * x2 * Drs * (2 * Dy * Dc) = Drs * Dy * Dc * x2 * (2 * pQ) := by ac_rfl
  have t8 : Dy * x2 * Pek * (Drs * Dc) = Drs * Dy * Dc * x2 * Pek := by ac_rfl
  have t9 : Dc * Pe103 * (Drs * Dy * x2) = Drs * Dy * Dc * x2 * Pe103 := by ac_rfl
  have t10 : Drs * Dy * Dc * x2 * (2 * PeOut) = Drs * x2 * PeOut * (2 * Dy * Dc) := by ac_rfl
  rw [t1, t2, t3] at hA; rw [t4, t5, t8] at hB; rw [t6, t9] at hC; rw [t10] at hBud; rw [t7]; omega

/-- Unified `add22condh y.hi y.lo ch cl` accuracy lemma covering ALL 8 `add22condh` branches
of `rem2piDown` (`m ∈ {1, 2, 3, 4}`) and `rem2piUp` (`m ∈ {-4, -3, -2, -1}`). -/
private theorem add22_quad_approx (x : F64) (y : DF64) (ch cl : F64) (q N m : Int) (kErr outErr : Nat)
    (hx : x.isfinite = true) (hyhi : y.hi.isfinite = true) (hylo : y.lo.isfinite = true)
    (hch : ch.isfinite = true) (hcl : cl.isfinite = true)
    (heL : 1020 ≤ ch.expField) (heU : ch.expField ≤ 1026)
    (hmag : y.hi.magnitude < ch.magnitude)
    (hyl_b : y.lo.toRat.1.natAbs * 2 ^ 36 < y.lo.toRat.2)
    (hcl_b : cl.toRat.1.natAbs * 2 ^ 50 < cl.toRat.2)
    (hN_eq : N = 4 * q + m) (hm_bd : m.natAbs ≤ 4)
    (hk_lo : outErr + 1 ≤ kErr) (hk_hi : kErr ≤ 75)
    (hy_hi_err : 2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
      (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) ≤
      ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - kErr) : Nat) : Int))
    (hy_lo_err : (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) -
      2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
      ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - kErr) : Nat) : Int))
    (hc_hi_err : (ch.toRat.1 * (cl.toRat.2 : Int) + cl.toRat.1 * (ch.toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) -
      pio2ProdLo m * ((ch.toRat.2 * cl.toRat.2 : Nat) : Int) ≤
      ((ch.toRat.2 * cl.toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int))
    (hc_lo_err : pio2ProdHi m * ((ch.toRat.2 * cl.toRat.2 : Nat) : Int) -
      (ch.toRat.1 * (cl.toRat.2 : Int) + cl.toRat.1 * (ch.toRat.2 : Int)) * ((2 ^ (piCertBits + 1) : Nat) : Int) ≤
      ((ch.toRat.2 * cl.toRat.2 * 2 ^ (piCertBits + 1 - 103) : Nat) : Int)) :
    ∃ (Nrs : Int) (Drs : Nat) (s : Bool),
      0 < Drs ∧
      add22condh y.hi y.lo ch cl = Fl.roundRat Nrs Drs s ∧
      (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (Drs : Int) -
        Nrs * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
        ((Drs * x.toRat.2 * 2 ^ (piCertBits - outErr) : Nat) : Int) ∧
      Nrs * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (Drs : Int) ≤
        ((Drs * x.toRat.2 * 2 ^ (piCertBits - outErr) : Nat) : Int) := by
  have hspec := add22condh_spec y.hi y.lo ch cl hyhi hylo hch hcl heL heU hmag hyl_b hcl_b
  let r : F64 := add_float (T := .f64) y.hi ch
  let s : F64 := add_float (T := .f64) (add_float (T := .f64) (add_float (T := .f64) (sub_float (T := .f64) ch r) y.hi) y.lo) cl
  have hzh_eq : add22condh y.hi y.lo ch cl = add_float r s := hspec.1
  have hr_fin : r.isfinite = true := hspec.2.1
  have hs_fin : s.isfinite = true := hspec.2.2.1
  have hadd_err := hspec.2.2.2.2
  let Nrs : Int := r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)
  let Drs : Nat := r.toRat.2 * s.toRat.2
  have hDrs_pos : 0 < Drs := Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin)
  refine ⟨Nrs, Drs, r.signbit && s.signbit, hDrs_pos, ?_, ?_⟩
  · rw [hzh_eq]; exact add_float_eq r s hr_fin hs_fin
  · let Dy : Nat := y.hi.toRat.2 * y.lo.toRat.2
    let Dc : Nat := ch.toRat.2 * cl.toRat.2
    let Sy : Int := y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)
    let Sc : Int := ch.toRat.1 * (cl.toRat.2 : Int) + cl.toRat.1 * (ch.toRat.2 : Int)
    have hDy_pos : (0 : Int) < (Dy : Int) := Int.natCast_pos.mpr (Nat.mul_pos (den_pos y.hi hyhi) (den_pos y.lo hylo))
    have hDc_pos : (0 : Int) < (Dc : Int) := Int.natCast_pos.mpr (Nat.mul_pos (den_pos ch hch) (den_pos cl hcl))
    have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
    have hDrsI : (0 : Int) < (Drs : Int) := Int.natCast_pos.mpr hDrs_pos
    have hDen_pos : (0 : Int) < (2 : Int) * (Dy : Int) * (Dc : Int) := Int.mul_pos (Int.mul_pos (by decide) hDy_pos) hDc_pos
    have hshift :
        2 * twoPiProdLo q - (pio2ProdLo N - pio2ProdLo m) ≤ ((2 ^ 15 : Nat) : Int) ∧
        pio2ProdHi N - pio2ProdHi m - 2 * twoPiProdHi q ≤ ((2 ^ 15 : Nat) : Int) := by
      have hlt := piCertLo_lt_piCertHi
      have h4diff : 4 * (piCertHi - piCertLo) ≤ ((2 ^ 15 : Nat) : Int) := by decide +kernel
      have hm1 : -(4 * (piCertHi - piCertLo)) ≤ m * piCertHi - m * piCertLo ∧
          m * piCertHi - m * piCertLo ≤ 4 * (piCertHi - piCertLo) := by
        have ha := Int.mul_le_mul_of_nonneg_right (show -(4 : Int) ≤ m by omega) (by omega : 0 ≤ piCertHi - piCertLo)
        have hb := Int.mul_le_mul_of_nonneg_right (show m ≤ (4 : Int) by omega) (by omega : 0 ≤ piCertHi - piCertLo)
        rw [Int.neg_mul] at ha; rw [Int.mul_sub m] at ha hb; exact ⟨ha, hb⟩
      have hmq : (4 * q) * piCertLo = 2 * (q * (2 * piCertLo)) := by rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
      have hmqH : (4 * q) * piCertHi = 2 * (q * (2 * piCertHi)) := by rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl
      rw [hN_eq]
      unfold pio2ProdLo pio2ProdHi twoPiProdLo twoPiProdHi twoPiLo twoPiHi
      by_cases hq : 0 ≤ q <;> by_cases hm : 0 ≤ m <;> by_cases h4 : 0 ≤ 4 * q + m <;>
        simp only [hq, hm, h4, ite_true, ite_false, Int.add_mul]
      all_goals
        rw [hmq, hmqH]
        have hqbd : q = 0 ∨ q = -1 ∨ (0 < q ∧ 0 ≤ 4 * q + m) ∨ (q < -1 ∧ ¬ 0 ≤ 4 * q + m) := by omega
        rcases hqbd with hq0 | hqm1 | ⟨_, _⟩ | ⟨_, _⟩
        · subst hq0; simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.sub_zero]; constructor <;> omega
        · subst hqm1; rw [Int.neg_mul 1, Int.one_mul, Int.neg_mul 1, Int.one_mul]; constructor <;> omega
        · constructor <;> omega
        · constructor <;> omega
    have hadd_clean : (Nrs * ((Dy * Dc : Nat) : Int) - (Sy * (Dc : Int) + Sc * (Dy : Int)) * (Drs : Int)).natAbs * 2 ^ 88 ≤
        Drs * Dy * Dc := by
      have h : (Nrs * ((y.hi.toRat.2 * y.lo.toRat.2 * ch.toRat.2 * cl.toRat.2 : Nat) : Int) -
          (Sy * (Dc : Int) + Sc * (Dy : Int)) * (Drs : Int)).natAbs * 2 ^ 88 ≤
          r.toRat.2 * s.toRat.2 * y.hi.toRat.2 * y.lo.toRat.2 * ch.toRat.2 * cl.toRat.2 := hadd_err
      have h1 : y.hi.toRat.2 * y.lo.toRat.2 * ch.toRat.2 * cl.toRat.2 = Dy * Dc := by dsimp only [Dy, Dc]; ac_rfl
      have h2 : r.toRat.2 * s.toRat.2 * y.hi.toRat.2 * y.lo.toRat.2 * ch.toRat.2 * cl.toRat.2 = Drs * Dy * Dc := by
        dsimp only [Drs, Dy, Dc]; ac_rfl
      rw [h1, h2] at h; exact h
    have hadd_I : ((Nrs * ((Dy * Dc : Nat) : Int) - (Sy * (Dc : Int) + Sc * (Dy : Int)) * (Drs : Int)).natAbs : Int) *
        ((2 ^ (piCertBits + 1) : Nat) : Int) ≤
        ((Drs * Dy * Dc * 2 ^ (piCertBits + 1 - 88) : Nat) : Int) := by
      have h1 := Int.ofNat_le.mpr hadd_clean
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at h1
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Int) ≤ ((2 ^ (piCertBits + 1 - 88) : Nat) : Int))
      have hpow : ((2 ^ 88 : Nat) : Int) * ((2 ^ (piCertBits + 1 - 88) : Nat) : Int) = ((2 ^ (piCertBits + 1) : Nat) : Int) := by decide
      rw [Int.mul_assoc, hpow] at h2
      rw [Int.natCast_mul (Drs * Dy * Dc), Int.natCast_mul (Drs * Dy), Int.natCast_mul Drs]
      exact h2
    have hpc : 103 ≤ piCertBits := by decide
    have hbudget :
        2 ^ (piCertBits + 1 - 88) + 2 ^ (piCertBits + 1 - kErr) + 2 ^ (piCertBits + 1 - 103) + 2 ^ 15 ≤
        2 ^ (piCertBits + 1 - outErr) := by
      have h1 : 2 ^ (piCertBits + 1 - kErr) * 2 ≤ 2 ^ (piCertBits + 1 - outErr) := by
        rw [show 2 ^ (piCertBits + 1 - kErr) * 2 = 2 ^ (piCertBits + 1 - kErr + 1) by rw [Nat.pow_succ]]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (piCertBits + 1 - 88) + 2 ^ (piCertBits + 1 - 103) + 2 ^ 15 ≤ 2 ^ (piCertBits + 1 - 75) := by decide
      have h3 : 2 ^ (piCertBits + 1 - 75) ≤ 2 ^ (piCertBits + 1 - kErr) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hDen_all : (0 : Int) < (Drs : Int) * (Dy : Int) * (Dc : Int) * (x.toRat.2 : Int) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos hDrsI hDy_pos) hDc_pos) hdx
    have hbud_I := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hbudget) (Int.le_of_lt hDen_all)
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.mul_add, Int.mul_add, Int.mul_add] at hbud_I
    have hpow1 : ((2 ^ (piCertBits + 1) : Nat) : Int) = 2 * ((2 ^ piCertBits : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
    have hpow_out : ((2 ^ (piCertBits + 1 - outErr) : Nat) : Int) = 2 * ((2 ^ (piCertBits - outErr) : Nat) : Int) := by
      rw [show piCertBits + 1 - outErr = (piCertBits - outErr) + 1 by omega, Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
    rw [hpow_out] at hbud_I
    constructor
    · apply (Int.mul_le_mul_right hDen_pos).mp
      have hA : ((Sy * (Dc : Int) + Sc * (Dy : Int)) * (Drs : Int) - Nrs * ((Dy : Int) * (Dc : Int))) * (2 * ((2 ^ piCertBits : Nat) : Int)) * (x.toRat.2 : Int) ≤
          (Drs : Int) * (Dy : Int) * (Dc : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 88) : Nat) : Int) := by
        have habs : (Sy * (Dc : Int) + Sc * (Dy : Int)) * (Drs : Int) - Nrs * ((Dy * Dc : Nat) : Int) ≤
            ((Nrs * ((Dy * Dc : Nat) : Int) - (Sy * (Dc : Int) + Sc * (Dy : Int)) * (Drs : Int)).natAbs : Int) := by omega
        have h1 := Int.le_trans (Int.mul_le_mul_of_nonneg_right habs (Int.natCast_nonneg _)) hadd_I
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdx)
        rw [Int.natCast_mul Dy, hpow1] at h2
        have hR : ((Drs * Dy * Dc * 2 ^ (piCertBits + 1 - 88) : Nat) : Int) * (x.toRat.2 : Int) =
            (Drs : Int) * (Dy : Int) * (Dc : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 88) : Nat) : Int) := by
          rw [Int.natCast_mul (Drs * Dy * Dc), Int.natCast_mul (Drs * Dy), Int.natCast_mul Drs]; ac_rfl
        rw [hR] at h2; exact h2
      have hB : ((2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) * (Dy : Int) -
          2 * Sy * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int))) * ((Drs : Int) * (Dc : Int)) ≤
          (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - kErr) : Nat) : Int) * ((Drs : Int) * (Dc : Int)) := by
        have h := Int.mul_le_mul_of_nonneg_right hy_lo_err (Int.mul_nonneg (Int.le_of_lt hDrsI) (Int.le_of_lt hDc_pos))
        rw [Int.natCast_mul x.toRat.2, Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2), Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2)] at h
        exact h
      have hC : (pio2ProdHi m * (Dc : Int) - Sc * (2 * ((2 ^ piCertBits : Nat) : Int))) * ((Drs : Int) * (Dy : Int) * (x.toRat.2 : Int)) ≤
          (Dc : Int) * ((2 ^ (piCertBits + 1 - 103) : Nat) : Int) * ((Drs : Int) * (Dy : Int) * (x.toRat.2 : Int)) := by
        have h := Int.mul_le_mul_of_nonneg_right hc_lo_err (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hDrsI) (Int.le_of_lt hDy_pos)) (Int.le_of_lt hdx))
        rw [hpow1, Int.natCast_mul (ch.toRat.2 * cl.toRat.2)] at h
        exact h
      have hD := Int.mul_le_mul_of_nonneg_left hshift.2 (Int.le_of_lt hDen_all)
      rw [Int.natCast_mul x.toRat.2, Int.natCast_mul (Drs * x.toRat.2), Int.natCast_mul Drs]
      exact add22_combine_lo Nrs Drs Dy Dc Sy Sc x.toRat.1 x.toRat.2 (pio2ProdHi N) (pio2ProdHi m) (twoPiProdHi q)
        ((2 ^ piCertBits : Nat) : Int) ((2 ^ (piCertBits + 1 - 88) : Nat) : Int) ((2 ^ (piCertBits + 1 - kErr) : Nat) : Int)
        ((2 ^ (piCertBits + 1 - 103) : Nat) : Int) ((2 ^ 15 : Nat) : Int) ((2 ^ (piCertBits - outErr) : Nat) : Int)
        hA hB hC hD hbud_I
    · apply (Int.mul_le_mul_right hDen_pos).mp
      have hA : (Nrs * ((Dy : Int) * (Dc : Int)) - (Sy * (Dc : Int) + Sc * (Dy : Int)) * (Drs : Int)) * (2 * ((2 ^ piCertBits : Nat) : Int)) * (x.toRat.2 : Int) ≤
          (Drs : Int) * (Dy : Int) * (Dc : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 88) : Nat) : Int) := by
        have habs : Nrs * ((Dy * Dc : Nat) : Int) - (Sy * (Dc : Int) + Sc * (Dy : Int)) * (Drs : Int) ≤
            ((Nrs * ((Dy * Dc : Nat) : Int) - (Sy * (Dc : Int) + Sc * (Dy : Int)) * (Drs : Int)).natAbs : Int) := by omega
        have h1 := Int.le_trans (Int.mul_le_mul_of_nonneg_right habs (Int.natCast_nonneg _)) hadd_I
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdx)
        rw [Int.natCast_mul Dy, hpow1] at h2
        have hR : ((Drs * Dy * Dc * 2 ^ (piCertBits + 1 - 88) : Nat) : Int) * (x.toRat.2 : Int) =
            (Drs : Int) * (Dy : Int) * (Dc : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 88) : Nat) : Int) := by
          rw [Int.natCast_mul (Drs * Dy * Dc), Int.natCast_mul (Drs * Dy), Int.natCast_mul Drs]; ac_rfl
        rw [hR] at h2; exact h2
      have hB : (2 * Sy * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) -
          (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) * (Dy : Int)) * ((Drs : Int) * (Dc : Int)) ≤
          (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - kErr) : Nat) : Int) * ((Drs : Int) * (Dc : Int)) := by
        have h := Int.mul_le_mul_of_nonneg_right hy_hi_err (Int.mul_nonneg (Int.le_of_lt hDrsI) (Int.le_of_lt hDc_pos))
        rw [Int.natCast_mul x.toRat.2, Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2), Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2)] at h
        exact h
      have hC : (Sc * (2 * ((2 ^ piCertBits : Nat) : Int)) - pio2ProdLo m * (Dc : Int)) * ((Drs : Int) * (Dy : Int) * (x.toRat.2 : Int)) ≤
          (Dc : Int) * ((2 ^ (piCertBits + 1 - 103) : Nat) : Int) * ((Drs : Int) * (Dy : Int) * (x.toRat.2 : Int)) := by
        have h := Int.mul_le_mul_of_nonneg_right hc_hi_err (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hDrsI) (Int.le_of_lt hDy_pos)) (Int.le_of_lt hdx))
        rw [hpow1, Int.natCast_mul (ch.toRat.2 * cl.toRat.2)] at h
        exact h
      have hD := Int.mul_le_mul_of_nonneg_left hshift.1 (Int.le_of_lt hDen_all)
      rw [Int.natCast_mul x.toRat.2, Int.natCast_mul (Drs * x.toRat.2), Int.natCast_mul Drs]
      exact add22_combine_hi Nrs Drs Dy Dc Sy Sc x.toRat.1 x.toRat.2 (pio2ProdLo N) (pio2ProdLo m) (twoPiProdLo q)
        ((2 ^ piCertBits : Nat) : Int) ((2 ^ (piCertBits + 1 - 88) : Nat) : Int) ((2 ^ (piCertBits + 1 - kErr) : Nat) : Int)
        ((2 ^ (piCertBits + 1 - 103) : Nat) : Int) ((2 ^ 15 : Nat) : Int) ((2 ^ (piCertBits - outErr) : Nat) : Int)
        hA hB hC hD hbud_I

private theorem quad_contra_0 (a b c d : Int)
    (h1 : a - b ≤ c) (h2 : c < d) (h3 : b < -d) (h4 : 0 < a) : False := by omega

private theorem quad_contra_4 (a b c d : Int)
    (h1 : b - a ≤ c) (h2 : c < d) (h3 : d < b) (h4 : a ≤ 0) : False := by omega

private theorem quad_lin_gap_hi (sy x1 qp n1 mpi c7856 c64 cgap : Int)
    (h1 : x1 - n1 - sy ≤ c64) (h2 : sy ≤ c7856) (h3 : n1 + mpi ≤ qp) (hc : c7856 + c64 + cgap < mpi) :
    x1 - qp < -cgap := by omega

private theorem quad_lin_gap_lo (sy x1 qp n1 mpi c7856 c64 cgap : Int)
    (h1 : sy - (x1 - n1) ≤ c64) (h2 : -c7856 ≤ sy) (h3 : qp ≤ n1 + mpi) (hc : c7856 + c64 + mpi < cgap) :
    -cgap < x1 - qp := by omega

private theorem quad_lt_of_sub_gt (a b c d : Int)
    (h1 : b < a) (h2 : d < b - c) (h3 : 0 < d) : c < a := by omega

private theorem quad_neg_lt_add (a b c d : Int)
    (h1 : -a < b) (h2 : b - c < d) : -c < a + d := by omega

private theorem quad_lt_add (a b c d : Int)
    (h1 : b < a) (h2 : -d < b - c) : c < a + d := by omega

private theorem quad_neg_lt_of_sub_lt (a b c d : Int)
    (h1 : -a < b) (h2 : b - c < -d) (h3 : 0 < d) : -c < a := by omega

/-- Helper: deduces `ExactDownQ x q` directly from `remPio2Kernel_exact_pi` + `y` bounds + `no_near_twoPi_multiple_f64`. -/
private theorem exactDownQ_of_quad (x : F64) (y : DF64) (q N : Int) (m : Nat) (kErr : Nat)
    (hx : x.isfinite = true) (hyhi : y.hi.isfinite = true) (hylo : y.lo.isfinite = true)
    (heL : 1025 ≤ x.expField)
    (hN_eq : N = 4 * q + (m : Int)) (hm_le : m ≤ 4) (hk : 64 ≤ kErr) (hkU : kErr ≤ piCertBits)
    (hsum : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)).natAbs * 10000 ≤
      7856 * (y.hi.toRat.2 * y.lo.toRat.2))
    (hm0 : m = 0 → 0 < y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int))
    (hm4 : m = 4 → y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int) ≤ 0)
    (hy_hi_err : 2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
      (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) ≤
      ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - kErr) : Nat) : Int))
    (hy_lo_err : (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) -
      2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
      ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - kErr) : Nat) : Int)) :
    ExactDownQ x q := by
  let Sy := y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)
  let Dy := y.hi.toRat.2 * y.lo.toRat.2
  have hDy_pos : (0 : Int) < (Dy : Int) := Int.natCast_pos.mpr (Nat.mul_pos (den_pos y.hi hyhi) (den_pos y.lo hylo))
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
  have hSy_bd : -(7856 : Int) * (Dy : Int) ≤ Sy * 10000 ∧ Sy * 10000 ≤ (7856 : Int) * (Dy : Int) := by
    have hI := Int.ofNat_le.mpr hsum; simp only [Int.natCast_mul] at hI; omega
  have hpow64 : 2 ^ (piCertBits + 1 - kErr) ≤ 2 ^ (piCertBits + 1 - 64) := Nat.pow_le_pow_right (by decide) (by omega)
  have herr_64_hi : 2 * Sy * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
      (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) * (Dy : Int) ≤
      (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) := by
    have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hpow64) (Int.mul_nonneg (Int.le_of_lt hDy_pos) (Int.le_of_lt hdx))
    rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2), Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2)] at hy_hi_err
    exact Int.le_trans hy_hi_err hmul
  have herr_64_lo : (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) * (Dy : Int) -
      2 * Sy * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
      (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) := by
    have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hpow64) (Int.mul_nonneg (Int.le_of_lt hDy_pos) (Int.le_of_lt hdx))
    rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2), Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2)] at hy_lo_err
    exact Int.le_trans hy_lo_err hmul
  -- Helper to convert `2 * x - 2 * twoPiProd q` bounds into `ExactDownQ x q` via `exactDownQ_of_bracket`!
  apply exactDownQ_of_bracket x hx q
  · -- Prove `0 < x - twoPiProdHi q` (strictly positive!)
    by_cases hm_eq0 : m = 0
    · subst hm_eq0
      have hN4 : N = 4 * q := by omega
      have hpLo : pio2ProdLo N = 2 * twoPiProdLo q := by rw [hN4]; exact (pio2Prod_mul4 q).1
      rcases no_near_twoPi_multiple_f64 x q hx heL with hgt | hlt
      · have hp : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
        omega
      · exfalso
        -- `x - twoPiProdLo q < -2^(-60)` while `y_sum > 0` and `y_sum - (x - twoPiProdLo q) ≤ 2^(-64)` -> contradiction!
        have hpos_y : 0 < Sy := hm0 rfl
        have hmul := Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos (by decide : (0 : Int) < 2) hDy_pos)
        rw [hpLo] at herr_64_hi
        have hgap : ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) < 2 * ((2 ^ (piCertBits - 60) : Nat) : Int) := by decide +kernel
        have hgap_m := Int.mul_lt_mul_of_pos_left hgap (Int.mul_pos hDy_pos hdx)
        have s1 : (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (2 * (Dy : Int)) =
            (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - 2 * twoPiProdLo q * (x.toRat.2 : Int)) * (Dy : Int) := by
          rw [Int.sub_mul, Int.sub_mul]; congr 1
          · exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = c * a * b * d) _ _ _ _
          · exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = c * a * b * d) _ _ _ _
        have s2 : -((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) * (2 * (Dy : Int)) =
            -((Dy : Int) * (x.toRat.2 : Int) * (2 * ((2 ^ (piCertBits - 60) : Nat) : Int))) := by
          rw [Int.neg_mul, Int.natCast_mul x.toRat.2]; congr 1
          exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = d * a * (c * b)) _ _ _ _
        rw [s1, s2] at hmul
        have hSy_pos : 0 < 2 * Sy * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) :=
          Int.mul_pos (by omega) (Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _)))
        exact quad_contra_0 _ _ _ _ herr_64_hi hgap_m hmul hSy_pos
    · -- `1 ≤ m ≤ 4`: `x - 2qπ ≥ m * π/2 - 0.7856 - 2^(-64) > 0.78 > 0`!
      have hm_ge1 : 1 ≤ m := by omega
      have hx_lt1024 : x.toRat.1.natAbs < x.toRat.2 * 2 ^ 1024 := by
        have hu := finite_scale_upper x hx
        have hsc : decodedScale x ≤ 971 := by
          have hlt : x.expField < 2048 := Nat.mod_lt _ (by decide : 0 < 2048)
          unfold Fl.isfinite at hx; simp only [bne_iff_ne] at hx; change x.expField ≠ 2047 at hx
          unfold decodedScale
          change (if x.expField = 0 then 1 else (x.expField : Int)) - 1023 - 52 ≤ 971
          split <;> omega
        have h1 := Int.toNat_sub_toNat_neg (decodedScale x)
        have hexp : 53 + (decodedScale x).toNat ≤ 1024 + (-decodedScale x).toNat := by omega
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have h2 : x.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale x).toNat) ≤ x.toRat.2 * 2 ^ 1024 * 2 ^ (-decodedScale x).toNat := by
          rw [← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add]; exact Nat.mul_le_mul_left _ hpow
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hu h2)
      -- First prove `2 * x * 2^1232 - 2 * twoPiProdLo q * x.2 > 0.7 * 2^1232 * x.2`:
      have hpio_lo : 2 * twoPiProdLo q ≤ pio2ProdLo N - (m : Int) * piCertLo + 4 * (piCertHi - piCertLo) := by
        rw [hN_eq]
        have hm4' : m < 4 ∨ m = 4 := by omega
        rcases hm4' with hlt4 | hm4e
        · have h := pio2Prod_quad_down q m hlt4; have := piCertLo_lt_piCertHi; omega
        · subst hm4e
          have hq1 := twoPiProd_add_one q
          rw [show (4 : Int) * q + ((4 : Nat) : Int) = 4 * (q + 1) by omega, (pio2Prod_mul4 (q + 1)).1,
            show ((4 : Nat) : Int) = 4 from rfl]
          unfold twoPiLo twoPiHi at hq1; have := piCertLo_lt_piCertHi; omega
      have hgap_lo : (x.toRat.2 : Int) * ((2 ^ (piCertBits - 1) : Nat) : Int) <
          x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) := by
        apply (Int.mul_lt_mul_right (Int.mul_pos (by decide : (0 : Int) < 20000) hDy_pos)).mp
        have h1 := Int.mul_le_mul_of_nonneg_right herr_64_hi (by decide : (0 : Int) ≤ 10000)
        have h2 := Int.mul_le_mul_of_nonneg_right hSy_bd.1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (Int.natCast_nonneg (x.toRat.2 * 2 ^ piCertBits)))
        have h3 := Int.mul_le_mul_of_nonneg_right hpio_lo (Int.mul_nonneg (Int.le_of_lt hdx) (Int.mul_nonneg (Int.le_of_lt hDy_pos) (by decide : (0 : Int) ≤ 10000)))
        have hc : 2 * 7856 * ((2 ^ piCertBits : Nat) : Int) + 10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) +
            10000 * (4 * (piCertHi - piCertLo)) + 2 * 10000 * ((2 ^ (piCertBits - 1) : Nat) : Int) <
            10000 * piCertLo := by decide +kernel
        have hm_pi : piCertLo ≤ (m : Int) * piCertLo := by
          have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (m : Int) by omega) (by decide : (0 : Int) ≤ piCertLo)
          simpa only [Int.one_mul] using this
        have hc_m := Int.mul_lt_mul_of_pos_left (by omega : 2 * 7856 * ((2 ^ piCertBits : Nat) : Int) + 10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) +
            10000 * (4 * (piCertHi - piCertLo)) + 2 * 10000 * ((2 ^ (piCertBits - 1) : Nat) : Int) < 10000 * ((m : Int) * piCertLo))
            (Int.mul_pos hdx hDy_pos)
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.natCast_mul x.toRat.2] at h1
        rw [Int.natCast_mul x.toRat.2] at h2
        rw [Int.add_mul, Int.sub_mul] at h3
        rw [Int.mul_add, Int.mul_add, Int.mul_add] at hc_m
        rw [Int.sub_mul]
        have a1 : 2 * Sy * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) * 10000 =
            Sy * 10000 * (2 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int))) := by ac_rfl
        have a2 : -(7856 : Int) * (Dy : Int) * (2 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int))) =
            -((x.toRat.2 : Int) * (Dy : Int) * (2 * 7856 * ((2 ^ piCertBits : Nat) : Int))) := by rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
        have a3 : (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) * 10000 =
            (x.toRat.2 : Int) * (Dy : Int) * (10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int)) := by ac_rfl
        have a4 : 2 * twoPiProdLo q * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
            twoPiProdLo q * (x.toRat.2 : Int) * (20000 * (Dy : Int)) := by rw [show (20000 : Int) = 2 * 10000 by decide]; ac_rfl
        have a5 : pio2ProdLo N * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
            pio2ProdLo N * (x.toRat.2 : Int) * (Dy : Int) * 10000 := by ac_rfl
        have a6 : (m : Int) * piCertLo * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
            (x.toRat.2 : Int) * (Dy : Int) * (10000 * ((m : Int) * piCertLo)) := by ac_rfl
        have a7 : 4 * (piCertHi - piCertLo) * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
            (x.toRat.2 : Int) * (Dy : Int) * (10000 * (4 * (piCertHi - piCertLo))) := by ac_rfl
        have a8 : 2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * (Dy : Int) * 10000 =
            x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * (20000 * (Dy : Int)) := by rw [show (20000 : Int) = 2 * 10000 by decide]; ac_rfl
        have a9 : (x.toRat.2 : Int) * ((2 ^ (piCertBits - 1) : Nat) : Int) * (20000 * (Dy : Int)) =
            (x.toRat.2 : Int) * (Dy : Int) * (2 * 10000 * ((2 ^ (piCertBits - 1) : Nat) : Int)) := by rw [show (20000 : Int) = 2 * 10000 by decide]; ac_rfl
        rw [a1, a3, a8] at h1; rw [a2] at h2; rw [a4, a5, a6, a7] at h3; rw [a9]; omega
      have hq_abs : q.natAbs ≤ 2 ^ 1024 := by
        have hpio_hi : pio2ProdHi N - (m : Int) * piCertHi - 4 * (piCertHi - piCertLo) ≤ 2 * twoPiProdHi q := by
          rw [hN_eq]
          have hm4' : m < 4 ∨ m = 4 := by omega
          rcases hm4' with hlt4 | hm4e
          · have h := pio2Prod_quad_down q m hlt4; have := piCertLo_lt_piCertHi; omega
          · subst hm4e
            have hq1 := twoPiProd_add_one q
            rw [show (4 : Int) * q + ((4 : Nat) : Int) = 4 * (q + 1) by omega, (pio2Prod_mul4 (q + 1)).2,
              show ((4 : Nat) : Int) = 4 from rfl]
            unfold twoPiLo twoPiHi at hq1; have := piCertLo_lt_piCertHi; omega
        have hgap_hi : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) <
            (x.toRat.2 : Int) * ((8 * 2 ^ piCertBits : Nat) : Int) := by
          apply (Int.mul_lt_mul_right (Int.mul_pos (by decide : (0 : Int) < 20000) hDy_pos)).mp
          have h1 := Int.mul_le_mul_of_nonneg_right herr_64_lo (by decide : (0 : Int) ≤ 10000)
          have h2 := Int.mul_le_mul_of_nonneg_right hSy_bd.2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (Int.natCast_nonneg (x.toRat.2 * 2 ^ piCertBits)))
          have h3 := Int.mul_le_mul_of_nonneg_right hpio_hi (Int.mul_nonneg (Int.le_of_lt hdx) (Int.mul_nonneg (Int.le_of_lt hDy_pos) (by decide : (0 : Int) ≤ 10000)))
          have hm_pi : (m : Int) * piCertHi ≤ 4 * piCertHi :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ piCertHi)
          have hc : 2 * 7856 * ((2 ^ piCertBits : Nat) : Int) + 10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) +
              10000 * (4 * piCertHi) + 10000 * (4 * (piCertHi - piCertLo)) <
              2 * 10000 * ((8 * 2 ^ piCertBits : Nat) : Int) := by decide +kernel
          have hc_m := Int.mul_lt_mul_of_pos_left (by omega : 2 * 7856 * ((2 ^ piCertBits : Nat) : Int) + 10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) +
              10000 * ((m : Int) * piCertHi) + 10000 * (4 * (piCertHi - piCertLo)) < 2 * 10000 * ((8 * 2 ^ piCertBits : Nat) : Int))
              (Int.mul_pos hdx hDy_pos)
          rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.natCast_mul x.toRat.2] at h1
          rw [Int.natCast_mul x.toRat.2] at h2
          rw [Int.sub_mul, Int.sub_mul] at h3
          rw [Int.mul_add, Int.mul_add, Int.mul_add] at hc_m
          rw [Int.sub_mul]
          have a1 : 2 * Sy * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) * 10000 =
              Sy * 10000 * (2 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int))) := by ac_rfl
          have a2 : (7856 : Int) * (Dy : Int) * (2 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int))) =
              (x.toRat.2 : Int) * (Dy : Int) * (2 * 7856 * ((2 ^ piCertBits : Nat) : Int)) := by ac_rfl
          have a3 : (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) * 10000 =
              (x.toRat.2 : Int) * (Dy : Int) * (10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int)) := by ac_rfl
          have a4 : 2 * twoPiProdHi q * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
              twoPiProdHi q * (x.toRat.2 : Int) * (20000 * (Dy : Int)) := by rw [show (20000 : Int) = 2 * 10000 by decide]; ac_rfl
          have a5 : pio2ProdHi N * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
              pio2ProdHi N * (x.toRat.2 : Int) * (Dy : Int) * 10000 := by ac_rfl
          have a6 : (m : Int) * piCertHi * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
              (x.toRat.2 : Int) * (Dy : Int) * (10000 * ((m : Int) * piCertHi)) := by ac_rfl
          have a7 : 4 * (piCertHi - piCertLo) * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
              (x.toRat.2 : Int) * (Dy : Int) * (10000 * (4 * (piCertHi - piCertLo))) := by ac_rfl
          have a8 : 2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * (Dy : Int) * 10000 =
              x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * (20000 * (Dy : Int)) := by rw [show (20000 : Int) = 2 * 10000 by decide]; ac_rfl
          have a9 : (x.toRat.2 : Int) * ((8 * 2 ^ piCertBits : Nat) : Int) * (20000 * (Dy : Int)) =
              (x.toRat.2 : Int) * (Dy : Int) * (2 * 10000 * ((8 * 2 ^ piCertBits : Nat) : Int)) := by rw [show (20000 : Int) = 2 * 10000 by decide]; ac_rfl
          rw [a1, a3, a8] at h1; rw [a2] at h2; rw [a4, a5, a6, a7] at h3; rw [a9]; omega
        have hxI : -((x.toRat.2 : Int) * ((2 ^ 1024 : Nat) : Int)) < x.toRat.1 ∧ x.toRat.1 < (x.toRat.2 : Int) * ((2 ^ 1024 : Nat) : Int) := by
          have := Int.ofNat_lt.mpr hx_lt1024; rw [Int.natCast_mul] at this; omega
        have hlo_t : ((2 ^ piCertBits : Nat) : Int) ≤ twoPiLo := by decide +kernel
        have hm_rot : ∀ u v w : Int, u * v * w = v * w * u := fun u v w => by ac_rfl
        by_cases hq_nn : 0 ≤ q
        · unfold twoPiProdLo at hgap_lo; rw [if_pos hq_nn] at hgap_lo
          have h1 : q * twoPiLo < ((2 ^ 1024 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) := by
            have := Int.mul_lt_mul_of_pos_right hxI.2 (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))
            have h0 : (0 : Int) < (x.toRat.2 : Int) * ((2 ^ (piCertBits - 1) : Nat) : Int) :=
              Int.mul_pos hdx (Int.natCast_pos.mpr (Nat.two_pow_pos _))
            have hlt_x : q * twoPiLo * (x.toRat.2 : Int) < (((2 ^ 1024 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int)) * (x.toRat.2 : Int) := by
              rw [hm_rot (x.toRat.2 : Int)] at this
              exact quad_lt_of_sub_gt _ _ _ _ this hgap_lo h0
            exact (Int.mul_lt_mul_right hdx).mp hlt_x
          have h2 : q * ((2 ^ piCertBits : Nat) : Int) ≤ q * twoPiLo := Int.mul_le_mul_of_nonneg_left hlo_t hq_nn
          have h3 := (Int.mul_lt_mul_right (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))).mp (Int.lt_of_le_of_lt h2 h1)
          omega
        · unfold twoPiProdHi at hgap_hi; rw [if_neg hq_nn] at hgap_hi
          have h1 : (-q) * twoPiLo < ((2 ^ 1024 + 8 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) := by
            have := Int.mul_lt_mul_of_pos_right hxI.1 (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))
            have hlt_x : (-q) * twoPiLo * (x.toRat.2 : Int) < (((2 ^ 1024 + 8 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int)) * (x.toRat.2 : Int) := by
              rw [Int.neg_mul, Int.neg_mul, Int.natCast_add, show ((8 : Nat) : Int) = 8 from rfl, Int.add_mul, Int.add_mul]
              rw [Int.neg_mul, hm_rot (x.toRat.2 : Int)] at this
              rw [Int.natCast_mul 8, show ((8 : Nat) : Int) = 8 from rfl, Int.mul_comm (x.toRat.2 : Int)] at hgap_hi
              exact quad_neg_lt_add _ _ _ _ this hgap_hi
            exact (Int.mul_lt_mul_right hdx).mp hlt_x
          have h2 : (-q) * (6 * ((2 ^ piCertBits : Nat) : Int)) ≤ (-q) * twoPiLo :=
            Int.mul_le_mul_of_nonneg_left (by decide +kernel) (by omega)
          have hlt6 : (-q) * 6 < ((2 ^ 1024 + 8 : Nat) : Int) := by
            apply (Int.mul_lt_mul_right (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))).mp
            have s1 : (-q) * 6 * ((2 ^ piCertBits : Nat) : Int) = (-q) * (6 * ((2 ^ piCertBits : Nat) : Int)) := Int.mul_assoc _ _ _
            rw [s1]; exact Int.lt_of_le_of_lt h2 h1
          omega
      have hspan : twoPiProdHi q - twoPiProdLo q < ((2 ^ (piCertBits - 1) : Nat) : Int) := by
        have h1 : twoPiProdHi q - twoPiProdLo q = (q.natAbs : Int) * (twoPiHi - twoPiLo) := by
          unfold twoPiProdHi twoPiProdLo
          by_cases hq : 0 ≤ q
          · simp only [hq, ite_true, ← Int.mul_sub, Int.ofNat_natAbs_of_nonneg hq]
          · simp only [hq, ite_false, ← Int.mul_sub, Int.ofNat_natAbs_of_nonpos (by omega : q ≤ 0), Int.neg_mul]
            rw [Int.mul_sub, Int.mul_sub]; omega
        rw [h1]
        have h2 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hq_abs) (by decide +kernel : (0 : Int) ≤ twoPiHi - twoPiLo)
        have hc : ((2 ^ 1024 : Nat) : Int) * (twoPiHi - twoPiLo) < ((2 ^ (piCertBits - 1) : Nat) : Int) := by decide +kernel
        exact Int.lt_of_le_of_lt h2 hc
      have hspan_x := Int.mul_lt_mul_of_pos_right hspan hdx
      rw [Int.sub_mul] at hspan_x
      have s1 : ((2 ^ (piCertBits - 1) : Nat) : Int) * (x.toRat.2 : Int) = (x.toRat.2 : Int) * ((2 ^ (piCertBits - 1) : Nat) : Int) := Int.mul_comm _ _
      rw [s1] at hspan_x; omega
  · -- Prove `x < twoPiProdLo (q + 1)`!
    by_cases hm_eq4 : m = 4
    · subst hm_eq4
      have hN4 : N = 4 * (q + 1) := by omega
      have hpHi : pio2ProdHi N = 2 * twoPiProdHi (q + 1) := by rw [hN4]; exact (pio2Prod_mul4 (q + 1)).2
      rcases no_near_twoPi_multiple_f64 x (q + 1) hx heL with hgt | hlt
      · exfalso
        have hnp_y : Sy ≤ 0 := hm4 rfl
        have hmul := Int.mul_lt_mul_of_pos_right hgt (Int.mul_pos (by decide : (0 : Int) < 2) hDy_pos)
        rw [hpHi] at herr_64_lo
        have hgap : ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) < 2 * ((2 ^ (piCertBits - 60) : Nat) : Int) := by decide +kernel
        have hgap_m := Int.mul_lt_mul_of_pos_left hgap (Int.mul_pos hDy_pos hdx)
        have s1 : (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi (q + 1) * (x.toRat.2 : Int)) * (2 * (Dy : Int)) =
            (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - 2 * twoPiProdHi (q + 1) * (x.toRat.2 : Int)) * (Dy : Int) := by
          rw [Int.sub_mul, Int.sub_mul]; congr 1
          · exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = c * a * b * d) _ _ _ _
          · exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = c * a * b * d) _ _ _ _
        have s2 : ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) * (2 * (Dy : Int)) =
            (Dy : Int) * (x.toRat.2 : Int) * (2 * ((2 ^ (piCertBits - 60) : Nat) : Int)) := by
          rw [Int.natCast_mul x.toRat.2]
          exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = d * a * (c * b)) _ _ _ _
        rw [s1, s2] at hmul
        have hSy_np : 2 * Sy * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
        exact quad_contra_4 _ _ _ _ herr_64_lo hgap_m hmul hSy_np
      · have hp : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
        omega
    · have hm_lt4 : m < 4 := by omega
      have hq_up := pio2Prod_quad_up q m hm_lt4
      have hgap_hi : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi (q + 1) * (x.toRat.2 : Int) <
          -((x.toRat.2 : Int) * ((2 ^ (piCertBits - 1) : Nat) : Int)) := by
        apply (Int.mul_lt_mul_right (Int.mul_pos (by decide : (0 : Int) < 20000) hDy_pos)).mp
        have h1 := Int.mul_le_mul_of_nonneg_right herr_64_lo (by decide : (0 : Int) ≤ 10000)
        have h2 := Int.mul_le_mul_of_nonneg_right hSy_bd.2 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (Int.natCast_nonneg (x.toRat.2 * 2 ^ piCertBits)))
        have hq_up1 : pio2ProdHi N + ((4 - m : Nat) : Int) * piCertLo ≤ 2 * twoPiProdHi (q + 1) := by
          rw [hN_eq]; exact hq_up.2.2.1
        have h3 := Int.mul_le_mul_of_nonneg_right hq_up1
          (Int.mul_nonneg (Int.le_of_lt hdx) (Int.mul_nonneg (Int.le_of_lt hDy_pos) (by decide : (0 : Int) ≤ 10000)))
        have hm_pi : piCertLo ≤ ((4 - m : Nat) : Int) * piCertLo := by
          have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ ((4 - m : Nat) : Int) by omega) (by decide : (0 : Int) ≤ piCertLo)
          simpa only [Int.one_mul] using this
        have hc : 2 * 7856 * ((2 ^ piCertBits : Nat) : Int) + 10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) +
            2 * 10000 * ((2 ^ (piCertBits - 1) : Nat) : Int) <
            10000 * piCertLo := by decide +kernel
        have hc_m := Int.mul_lt_mul_of_pos_left (by omega : 2 * 7856 * ((2 ^ piCertBits : Nat) : Int) + 10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) +
            2 * 10000 * ((2 ^ (piCertBits - 1) : Nat) : Int) < 10000 * (((4 - m : Nat) : Int) * piCertLo))
            (Int.mul_pos hdx hDy_pos)
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.natCast_mul x.toRat.2] at h1
        rw [Int.natCast_mul x.toRat.2] at h2
        rw [Int.add_mul] at h3
        rw [Int.mul_add, Int.mul_add] at hc_m
        rw [Int.sub_mul]
        have a1 : 2 * Sy * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) * 10000 =
            Sy * 10000 * (2 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int))) := by ac_rfl
        have a2 : (7856 : Int) * (Dy : Int) * (2 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int))) =
            (x.toRat.2 : Int) * (Dy : Int) * (2 * 7856 * ((2 ^ piCertBits : Nat) : Int)) := by ac_rfl
        have a3 : (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) * 10000 =
            (x.toRat.2 : Int) * (Dy : Int) * (10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int)) := by ac_rfl
        have a4 : 2 * twoPiProdHi (q + 1) * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
            twoPiProdHi (q + 1) * (x.toRat.2 : Int) * (20000 * (Dy : Int)) := by rw [show (20000 : Int) = 2 * 10000 by decide]; ac_rfl
        have a5 : pio2ProdHi N * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
            pio2ProdHi N * (x.toRat.2 : Int) * (Dy : Int) * 10000 := by ac_rfl
        have a6 : ((4 - m : Nat) : Int) * piCertLo * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
            (x.toRat.2 : Int) * (Dy : Int) * (10000 * (((4 - m : Nat) : Int) * piCertLo)) := by ac_rfl
        have a8 : 2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * (Dy : Int) * 10000 =
            x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * (20000 * (Dy : Int)) := by rw [show (20000 : Int) = 2 * 10000 by decide]; ac_rfl
        have a9 : -((x.toRat.2 : Int) * ((2 ^ (piCertBits - 1) : Nat) : Int)) * (20000 * (Dy : Int)) =
            -((x.toRat.2 : Int) * (Dy : Int) * (2 * 10000 * ((2 ^ (piCertBits - 1) : Nat) : Int))) := by
          rw [Int.neg_mul, show (20000 : Int) = 2 * 10000 by decide]
          exact congrArg Neg.neg ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = a * d * (c * b)) _ _ _ _)
        rw [a1, a3, a8] at h1; rw [a2] at h2; rw [a4, a5, a6] at h3; rw [a9]
        exact quad_lin_gap_hi _ _ _ _ _ _ _ _ h1 h2 h3 hc_m
      have hx_lt1024 : x.toRat.1.natAbs < x.toRat.2 * 2 ^ 1024 := by
        have hu := finite_scale_upper x hx
        have hsc : decodedScale x ≤ 971 := by
          have hlt : x.expField < 2048 := Nat.mod_lt _ (by decide : 0 < 2048)
          unfold Fl.isfinite at hx; simp only [bne_iff_ne] at hx; change x.expField ≠ 2047 at hx
          unfold decodedScale
          change (if x.expField = 0 then 1 else (x.expField : Int)) - 1023 - 52 ≤ 971
          split <;> omega
        have h1 := Int.toNat_sub_toNat_neg (decodedScale x)
        have hexp : 53 + (decodedScale x).toNat ≤ 1024 + (-decodedScale x).toNat := by omega
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have h2 : x.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale x).toNat) ≤ x.toRat.2 * 2 ^ 1024 * 2 ^ (-decodedScale x).toNat := by
          rw [← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add]; exact Nat.mul_le_mul_left _ hpow
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hu h2)
      have hq1_abs : (q + 1).natAbs ≤ 2 ^ 1024 := by
        have hgap_lo : -((x.toRat.2 : Int) * ((8 * 2 ^ piCertBits : Nat) : Int)) <
            x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo (q + 1) * (x.toRat.2 : Int) := by
          apply (Int.mul_lt_mul_right (Int.mul_pos (by decide : (0 : Int) < 20000) hDy_pos)).mp
          have h1 := Int.mul_le_mul_of_nonneg_right herr_64_hi (by decide : (0 : Int) ≤ 10000)
          have h2 := Int.mul_le_mul_of_nonneg_right hSy_bd.1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (Int.natCast_nonneg (x.toRat.2 * 2 ^ piCertBits)))
          have hq_up2 : 2 * twoPiProdLo (q + 1) ≤ pio2ProdLo N + ((4 - m : Nat) : Int) * piCertHi := by
            rw [hN_eq]; exact hq_up.2.1
          have h3 := Int.mul_le_mul_of_nonneg_right hq_up2
            (Int.mul_nonneg (Int.le_of_lt hdx) (Int.mul_nonneg (Int.le_of_lt hDy_pos) (by decide : (0 : Int) ≤ 10000)))
          have hm_pi : ((4 - m : Nat) : Int) * piCertHi ≤ 4 * piCertHi :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ piCertHi)
          have hc : 2 * 7856 * ((2 ^ piCertBits : Nat) : Int) + 10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) +
              10000 * (4 * piCertHi) < 2 * 10000 * ((8 * 2 ^ piCertBits : Nat) : Int) := by decide +kernel
          have hc_m := Int.mul_lt_mul_of_pos_left (by omega : 2 * 7856 * ((2 ^ piCertBits : Nat) : Int) + 10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) +
              10000 * (((4 - m : Nat) : Int) * piCertHi) < 2 * 10000 * ((8 * 2 ^ piCertBits : Nat) : Int))
              (Int.mul_pos hdx hDy_pos)
          rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.natCast_mul x.toRat.2] at h1
          rw [Int.natCast_mul x.toRat.2] at h2
          rw [Int.add_mul] at h3
          rw [Int.mul_add, Int.mul_add] at hc_m
          rw [Int.sub_mul]
          have a1 : 2 * Sy * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) * 10000 =
              Sy * 10000 * (2 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int))) := by ac_rfl
          have a2 : -(7856 : Int) * (Dy : Int) * (2 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int))) =
              -((x.toRat.2 : Int) * (Dy : Int) * (2 * 7856 * ((2 ^ piCertBits : Nat) : Int))) := by rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
          have a3 : (Dy : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int) * 10000 =
              (x.toRat.2 : Int) * (Dy : Int) * (10000 * ((2 ^ (piCertBits + 1 - 64) : Nat) : Int)) := by ac_rfl
          have a4 : 2 * twoPiProdLo (q + 1) * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
              twoPiProdLo (q + 1) * (x.toRat.2 : Int) * (20000 * (Dy : Int)) := by rw [show (20000 : Int) = 2 * 10000 by decide]; ac_rfl
          have a5 : pio2ProdLo N * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
              pio2ProdLo N * (x.toRat.2 : Int) * (Dy : Int) * 10000 := by ac_rfl
          have a6 : ((4 - m : Nat) : Int) * piCertHi * ((x.toRat.2 : Int) * ((Dy : Int) * 10000)) =
              (x.toRat.2 : Int) * (Dy : Int) * (10000 * (((4 - m : Nat) : Int) * piCertHi)) := by ac_rfl
          have a8 : 2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * (Dy : Int) * 10000 =
              x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * (20000 * (Dy : Int)) := by rw [show (20000 : Int) = 2 * 10000 by decide]; ac_rfl
          have a9 : -((x.toRat.2 : Int) * ((8 * 2 ^ piCertBits : Nat) : Int)) * (20000 * (Dy : Int)) =
              -((x.toRat.2 : Int) * (Dy : Int) * (2 * 10000 * ((8 * 2 ^ piCertBits : Nat) : Int))) := by
            rw [Int.neg_mul, show (20000 : Int) = 2 * 10000 by decide]
            exact congrArg Neg.neg ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = a * d * (c * b)) _ _ _ _)
          rw [a1, a3, a8] at h1; rw [a2] at h2; rw [a4, a5, a6] at h3; rw [a9]
          exact quad_lin_gap_lo _ _ _ _ _ _ _ _ h1 h2 h3 hc_m
        have hxI : -((x.toRat.2 : Int) * ((2 ^ 1024 : Nat) : Int)) < x.toRat.1 ∧ x.toRat.1 < (x.toRat.2 : Int) * ((2 ^ 1024 : Nat) : Int) := by
          have := Int.ofNat_lt.mpr hx_lt1024; rw [Int.natCast_mul] at this; omega
        have hm_rot : ∀ u v w : Int, u * v * w = v * w * u := fun u v w => by ac_rfl
        by_cases hq_nn : 0 ≤ q + 1
        · unfold twoPiProdLo at hgap_lo; rw [if_pos hq_nn] at hgap_lo
          have h1 : (q + 1) * twoPiLo < ((2 ^ 1024 + 8 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) := by
            have := Int.mul_lt_mul_of_pos_right hxI.2 (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))
            have hlt_x : (q + 1) * twoPiLo * (x.toRat.2 : Int) < (((2 ^ 1024 + 8 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int)) * (x.toRat.2 : Int) := by
              rw [Int.natCast_add, show ((8 : Nat) : Int) = 8 from rfl,
                Int.add_mul ((2 ^ 1024 : Nat) : Int) 8, Int.add_mul (((2 ^ 1024 : Nat) : Int) * _)]
              rw [hm_rot (x.toRat.2 : Int)] at this
              rw [Int.natCast_mul 8, show ((8 : Nat) : Int) = 8 from rfl, Int.mul_comm (x.toRat.2 : Int)] at hgap_lo
              exact quad_lt_add _ _ _ _ this hgap_lo
            exact (Int.mul_lt_mul_right hdx).mp hlt_x
          have h2 : (q + 1) * (6 * ((2 ^ piCertBits : Nat) : Int)) ≤ (q + 1) * twoPiLo :=
            Int.mul_le_mul_of_nonneg_left (by decide +kernel) hq_nn
          have hlt6 : (q + 1) * 6 < ((2 ^ 1024 + 8 : Nat) : Int) := by
            apply (Int.mul_lt_mul_right (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))).mp
            have s1 : (q + 1) * 6 * ((2 ^ piCertBits : Nat) : Int) = (q + 1) * (6 * ((2 ^ piCertBits : Nat) : Int)) := Int.mul_assoc _ _ _
            rw [s1]; exact Int.lt_of_le_of_lt h2 h1
          omega
        · unfold twoPiProdHi at hgap_hi; rw [if_neg hq_nn] at hgap_hi
          have h1 : (-(q + 1)) * twoPiLo < ((2 ^ 1024 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) := by
            have := Int.mul_lt_mul_of_pos_right hxI.1 (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))
            have h0 : (0 : Int) < (x.toRat.2 : Int) * ((2 ^ (piCertBits - 1) : Nat) : Int) :=
              Int.mul_pos hdx (Int.natCast_pos.mpr (Nat.two_pow_pos _))
            have hlt_x : (-(q + 1)) * twoPiLo * (x.toRat.2 : Int) < (((2 ^ 1024 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int)) * (x.toRat.2 : Int) := by
              rw [Int.neg_mul, Int.neg_mul]
              rw [Int.neg_mul, hm_rot (x.toRat.2 : Int)] at this
              exact quad_neg_lt_of_sub_lt _ _ _ _ this hgap_hi h0
            exact (Int.mul_lt_mul_right hdx).mp hlt_x
          have h2 : (-(q + 1)) * ((2 ^ piCertBits : Nat) : Int) ≤ (-(q + 1)) * twoPiLo :=
            Int.mul_le_mul_of_nonneg_left (by decide +kernel) (by omega)
          have h3 := (Int.mul_lt_mul_right (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))).mp (Int.lt_of_le_of_lt h2 h1)
          omega
      have hspan : twoPiProdHi (q + 1) - twoPiProdLo (q + 1) < ((2 ^ (piCertBits - 1) : Nat) : Int) := by
        have h1 : twoPiProdHi (q + 1) - twoPiProdLo (q + 1) = ((q + 1).natAbs : Int) * (twoPiHi - twoPiLo) := by
          unfold twoPiProdHi twoPiProdLo
          by_cases hq : 0 ≤ q + 1
          · simp only [hq, ite_true, ← Int.mul_sub, Int.ofNat_natAbs_of_nonneg hq]
          · simp only [hq, ite_false, ← Int.mul_sub, Int.ofNat_natAbs_of_nonpos (by omega : q + 1 ≤ 0), Int.neg_mul]
            rw [Int.mul_sub, Int.mul_sub]; omega
        rw [h1]
        have h2 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hq1_abs) (by decide +kernel : (0 : Int) ≤ twoPiHi - twoPiLo)
        have hc : ((2 ^ 1024 : Nat) : Int) * (twoPiHi - twoPiLo) < ((2 ^ (piCertBits - 1) : Nat) : Int) := by decide +kernel
        exact Int.lt_of_le_of_lt h2 hc
      have hspan_x := Int.mul_lt_mul_of_pos_right hspan hdx
      rw [Int.sub_mul] at hspan_x
      have s1 : ((2 ^ (piCertBits - 1) : Nat) : Int) * (x.toRat.2 : Int) = (x.toRat.2 : Int) * ((2 ^ (piCertBits - 1) : Nat) : Int) := Int.mul_comm _ _
      rw [s1] at hspan_x; omega

/-- Helper: deduces `ExactUpQ x q` directly from `remPio2Kernel_exact_pi` + `y` bounds + `no_near_twoPi_multiple_f64`. -/
private theorem exactUpQ_of_quad (x : F64) (y : DF64) (q N : Int) (m : Nat) (kErr : Nat)
    (hx : x.isfinite = true) (hyhi : y.hi.isfinite = true) (hylo : y.lo.isfinite = true)
    (heL : 1025 ≤ x.expField)
    (hN_eq : N = 4 * q - (m : Int)) (hm_le : m ≤ 4) (hk : 64 ≤ kErr) (hkU : kErr ≤ piCertBits)
    (hsum : (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)).natAbs * 10000 ≤
      7856 * (y.hi.toRat.2 * y.lo.toRat.2))
    (hm0 : m = 0 → y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int) < 0)
    (hm4 : m = 4 → 0 ≤ y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int))
    (hy_hi_err : 2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
      (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdLo N * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) ≤
      ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - kErr) : Nat) : Int))
    (hy_lo_err : (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - pio2ProdHi N * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) -
      2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
      ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 * 2 ^ (piCertBits + 1 - kErr) : Nat) : Int)) :
    ExactUpQ x q := by
  -- Negate `(x, y, q, N)` into `(x.neg, ⟨y.hi.neg, y.lo.neg⟩, -q, -N)` and apply `exactDownQ_of_quad`!
  have hnx : x.neg.isfinite = true := (DivisionZero.neg_finite .f64 x).trans hx
  have hnyhi : y.hi.neg.isfinite = true := (DivisionZero.neg_finite .f64 y.hi).trans hyhi
  have hnylo : y.lo.neg.isfinite = true := (DivisionZero.neg_finite .f64 y.lo).trans hylo
  have hxr : x.neg.toRat = (-x.toRat.1, x.toRat.2) := RemainderSigned.neg_toRat .f64 x hx
  have hyhir : y.hi.neg.toRat = (-y.hi.toRat.1, y.hi.toRat.2) := RemainderSigned.neg_toRat .f64 y.hi hyhi
  have hylor : y.lo.neg.toRat = (-y.lo.toRat.1, y.lo.toRat.2) := RemainderSigned.neg_toRat .f64 y.lo hylo
  have hpLo_neg : pio2ProdLo (-N) = -pio2ProdHi N := by
    unfold pio2ProdLo pio2ProdHi
    by_cases h0 : N = 0
    · subst h0; simp
    · by_cases hp : 0 ≤ N
      · simp only [hp, show ¬ 0 ≤ -N by omega, ite_true, ite_false, Int.neg_mul]
      · simp only [hp, show 0 ≤ -N by omega, ite_true, ite_false, Int.neg_mul]
  have hpHi_neg : pio2ProdHi (-N) = -pio2ProdLo N := by
    unfold pio2ProdLo pio2ProdHi
    by_cases h0 : N = 0
    · subst h0; simp
    · by_cases hp : 0 ≤ N
      · simp only [hp, show ¬ 0 ≤ -N by omega, ite_true, ite_false, Int.neg_mul]
      · simp only [hp, show 0 ≤ -N by omega, ite_true, ite_false, Int.neg_mul]
  have hneg_sum : -y.hi.toRat.1 * (y.lo.toRat.2 : Int) + -y.lo.toRat.1 * (y.hi.toRat.2 : Int) =
      -(y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) := by
    simp only [Int.neg_mul]; omega
  have hdn := exactDownQ_of_quad x.neg ⟨y.hi.neg, y.lo.neg⟩ (-q) (-N) m kErr
    hnx hnyhi hnylo (by rw [(DivisionZero.neg_fields .f64 x).1]; exact heL)
    (by omega) hm_le hk hkU
    (by
      dsimp only; rw [hyhir, hylor, hneg_sum, Int.natAbs_neg]; exact hsum)
    (by intro h0; dsimp only; rw [hyhir, hylor]; dsimp only; simp only [Int.neg_mul]; have := hm0 h0; omega)
    (by intro h4; dsimp only; rw [hyhir, hylor]; dsimp only; simp only [Int.neg_mul]; have := hm4 h4; omega)
    (by
      dsimp only; rw [hxr, hyhir, hylor, hpLo_neg, hneg_sum]; dsimp only
      simp only [Int.mul_neg, Int.neg_mul, Int.sub_mul] at hy_lo_err ⊢; omega)
    (by
      dsimp only; rw [hxr, hyhir, hylor, hpHi_neg, hneg_sum]; dsimp only
      simp only [Int.mul_neg, Int.neg_mul, Int.sub_mul] at hy_hi_err ⊢; omega)
  unfold ExactDownQ at hdn
  unfold ExactUpQ
  rw [hxr] at hdn; dsimp only at hdn ⊢
  have h1 : -2 * -q = 2 * q := by rw [Int.mul_neg, Int.neg_mul]; omega
  have h2 : -2 * (-q + 1) = 2 * (q - 1) := by rw [Int.mul_add, Int.mul_neg, Int.mul_sub]; omega
  rw [h1, h2] at hdn; exact hdn

private theorem y_sum_pos_of_hi_pos (y : DF64) (hyhi : y.hi.isfinite = true) (hylo : y.lo.isfinite = true)
    (hyrat : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2)
    (hpos : 0 < y.hi.toRat.1) :
    0 < y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int) := by
  have hdlo := den_pos y.lo hylo
  have h1 : y.lo.toRat.1.natAbs * y.hi.toRat.2 < y.hi.toRat.1.natAbs * y.lo.toRat.2 := by
    by_cases hl0 : y.lo.toRat.1.natAbs = 0
    · rw [hl0, Nat.zero_mul]; exact Nat.mul_pos (by omega) hdlo
    · have : y.lo.toRat.1.natAbs * y.hi.toRat.2 < y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 := by
        have h := Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2 ^ 40) (by omega : 0 < y.lo.toRat.1.natAbs)
        rw [Nat.mul_one] at h; exact Nat.mul_lt_mul_of_pos_right h (den_pos y.hi hyhi)
      omega
  have hI := Int.ofNat_lt.mpr h1
  simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hpos)] at hI
  have habs : -(y.lo.toRat.1.natAbs : Int) * (y.hi.toRat.2 : Int) ≤ y.lo.toRat.1 * (y.hi.toRat.2 : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  rw [Int.neg_mul] at habs; omega

private theorem y_sum_neg_of_hi_neg (y : DF64) (hyhi : y.hi.isfinite = true) (hylo : y.lo.isfinite = true)
    (hyrat : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2)
    (hneg : y.hi.toRat.1 < 0) :
    y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int) < 0 := by
  have hdlo := den_pos y.lo hylo
  have h1 : y.lo.toRat.1.natAbs * y.hi.toRat.2 < y.hi.toRat.1.natAbs * y.lo.toRat.2 := by
    by_cases hl0 : y.lo.toRat.1.natAbs = 0
    · rw [hl0, Nat.zero_mul]; exact Nat.mul_pos (by omega) hdlo
    · have : y.lo.toRat.1.natAbs * y.hi.toRat.2 < y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 := by
        have h := Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2 ^ 40) (by omega : 0 < y.lo.toRat.1.natAbs)
        rw [Nat.mul_one] at h; exact Nat.mul_lt_mul_of_pos_right h (den_pos y.hi hyhi)
      omega
  have hI := Int.ofNat_lt.mpr h1
  simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg), Int.neg_mul] at hI
  have habs : y.lo.toRat.1 * (y.hi.toRat.2 : Int) ≤ (y.lo.toRat.1.natAbs : Int) * (y.hi.toRat.2 : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  omega

private theorem y_sum_nonpos_of_hi_nonpos (y : DF64) (hyhi : y.hi.isfinite = true) (hylo : y.lo.isfinite = true)
    (hyz : y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0)
    (hyrat : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2)
    (hnp : y.hi.toRat.1 ≤ 0) :
    y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int) ≤ 0 := by
  by_cases h0 : y.hi.toRat.1 = 0
  · rw [h0, hyz h0]; simp
  · exact Int.le_of_lt (y_sum_neg_of_hi_neg y hyhi hylo hyrat (by omega))

private theorem y_sum_nonneg_of_hi_nonneg (y : DF64) (hyhi : y.hi.isfinite = true) (hylo : y.lo.isfinite = true)
    (hyz : y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0)
    (hyrat : y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2)
    (hnn : 0 ≤ y.hi.toRat.1) :
    0 ≤ y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int) := by
  by_cases h0 : y.hi.toRat.1 = 0
  · rw [h0, hyz h0]; simp
  · exact Int.le_of_lt (y_sum_pos_of_hi_pos y hyhi hylo hyrat (by omega))

private theorem lt_zero_pos (v : F64) (hv : v.isfinite = true) :
    lt_float (T := .f64) (zero_float .f64) v = true ↔ 0 < v.toRat.1 := by
  have hz0 : (zero_float .f64).isfinite = true := by decide
  have hz1 : (zero_float .f64).toRat.1 = 0 := by decide
  have hz2 : (0 : Int) < ((zero_float .f64).toRat.2 : Int) := Int.natCast_pos.mpr (den_pos _ hz0)
  rw [lt_rat_iff (zero_float .f64) v hz0 hv, hz1, Int.zero_mul]
  change 0 < v.toRat.1 * ((zero_float .f64).toRat.2 : Int) ↔ 0 < v.toRat.1
  constructor
  · intro h
    by_cases hp : 0 < v.toRat.1
    · exact hp
    · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show v.toRat.1 ≤ 0 by omega) (Int.le_of_lt hz2); omega
  · intro h; exact Int.mul_pos h hz2

private theorem lt_zero_neg (v : F64) (hv : v.isfinite = true) :
    lt_float (T := .f64) v (zero_float .f64) = true ↔ v.toRat.1 < 0 := by
  have hz0 : (zero_float .f64).isfinite = true := by decide
  have hz1 : (zero_float .f64).toRat.1 = 0 := by decide
  have hz2 : (0 : Int) < ((zero_float .f64).toRat.2 : Int) := Int.natCast_pos.mpr (den_pos _ hz0)
  rw [lt_rat_iff v (zero_float .f64) hv hz0, hz1, Int.zero_mul]
  change v.toRat.1 * ((zero_float .f64).toRat.2 : Int) < 0 ↔ v.toRat.1 < 0
  constructor
  · intro h
    by_cases hn : v.toRat.1 < 0
    · exact hn
    · exfalso; have := Int.mul_nonneg (show 0 ≤ v.toRat.1 by omega) (Int.le_of_lt hz2); omega
  · intro h; exact Int.mul_neg_of_neg_of_pos h hz2

/-- Master reduction-branch accuracy bridge for `rem2piDown` over all finite `x` with `|x| ≥ pi4o2.1`. -/
theorem rem2piDown_reduction_approx (x : F64) (hx : x.isfinite = true)
    (hmag : pi4o2.1.magnitude ≤ x.magnitude) :
    let errBits : Nat := if (poshighword64 x).val < 0x413921fb then 62 else 72
    ∃ (q : Int) (N : Int) (D : Nat) (s : Bool),
      0 < D ∧
      ExactDownQ x q ∧
      rem2piDown x = Fl.roundRat N D s ∧
      (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (D : Int) -
        N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
        ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int) ∧
      N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (D : Int) ≤
        ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int) := by
  have heL : 1025 ≤ x.expField := by
    have hpi4e : pi4o2.1.expField = 1025 := by decide +kernel
    rw [← hpi4e]; exact expField_le_of_mag_le pi4o2.1 x hmag
  have hnan : isnan_IEEEFloat x = false := by
    unfold isnan_IEEEFloat isnan_AbstractFloat eq_IEEEFloat eq_float jlEqFloat Fl.eq
    simp only [DivisionZero.finite_not_nan x hx, beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.and_self, Bool.not_false, Bool.not_true]
  have hinf : isinf_IEEEFloat x = false := RemainderSigned.source_isinf_finite .f64 x hx
  -- Show `rem2piDown x` enters the `remPio2Kernel x` reduction branch!
  have hred_eq : rem2piDown x =
      (let (n, y) := remPio2Kernel x
       if (n.val % 2 == 0) then
         if ((band n (JInt.lit .i64 2)).val == 2) then add22condh y.hi y.lo pi2o2.1 pi2o2.2
         else if lt_float (T := .f64) (zero_float .f64) y.hi then add_float (T := .f64) y.hi y.lo
         else add22condh y.hi y.lo pi4o2.1 pi4o2.2
       else if ((band n (JInt.lit .i64 2)).val == 2) then add22condh y.hi y.lo pi3o2.1 pi3o2.2
       else add22condh y.hi y.lo pi1o2.1 pi1o2.2) := by
    have hpi4 := pi4o2_h_toRat_47
    have hnpi4 := npi4o2_h_toRat_47
    have hrat_mag := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 pi4o2.1 x hpi4.2.2.1 hx hmag
    rw [hpi4.1] at hrat_mag; dsimp only at hrat_mag
    change 7074237752028440 * x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 50 at hrat_mag
    cases hs : x.signbit
    · have hnn := (finite_numerator_sign x hx).1 hs
      have hge : 7074237752028440 * (x.toRat.2 : Int) ≤ x.toRat.1 * ((2 ^ 50 : Nat) : Int) := by
        have hI := Int.ofNat_le.mpr hrat_mag
        simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg hnn] at hI; omega
      have hlt_f : lt_float x pi4o2.1 = false := by
        cases hc : lt_float x pi4o2.1
        · rfl
        · exfalso; have := (lt_rat_iff x pi4o2.1 hx hpi4.2.2.1).mp hc; rw [hpi4.1] at this; omega
      exact rem2piDown_reduce_eq x hnan hinf (Or.inl hlt_f)
    · have hnp := (finite_numerator_sign x hx).2 hs
      have hle : x.toRat.1 * ((2 ^ 50 : Nat) : Int) ≤ -7074237752028440 * (x.toRat.2 : Int) := by
        have hI := Int.ofNat_le.mpr hrat_mag
        simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos hnp, Int.neg_mul] at hI; omega
      have hge0_f : le_float (zero_float .f64) x = false := by
        cases hc : le_float (zero_float .f64) x
        · rfl
        · exfalso
          have hle := (le_rat_iff (zero_float .f64) x (by decide) hx).mp hc
          rw [show (zero_float .f64).toRat.1 = 0 from rfl, Int.zero_mul] at hle
          have hz2 : (0 : Int) < ((zero_float .f64).toRat.2 : Int) := Int.natCast_pos.mpr (den_pos _ (by decide))
          have hdx := den_pos x hx
          have hxneg : x.toRat.1 < 0 := by omega
          have := Int.mul_neg_of_neg_of_pos hxneg hz2; omega
      have hgt_f : lt_float (neg_float pi4o2.1) x = false := by
        cases hc : lt_float (neg_float pi4o2.1) x
        · rfl
        · exfalso; have := (lt_rat_iff (neg_float pi4o2.1) x hnpi4.2.1 hx).mp hc; rw [hnpi4.1] at this; omega
      exact rem2piDown_reduce_eq x hnan hinf (Or.inr ⟨hge0_f, hgt_f⟩)
  rw [hred_eq]
  have hker := remPio2Kernel_exact_pi x hx hmag
  generalize hkp : remPio2Kernel x = p at hker ⊢
  rcases p with ⟨n, y⟩
  dsimp only at hker ⊢
  generalize hkErr_def : (if (poshighword64 x).val < 0x413921fb then 64 else 73) = kErr at hker
  generalize houtErr_def : (if (poshighword64 x).val < 0x413921fb then 62 else 72) = outErr
  have hk_ge64 : 64 ≤ kErr := by rw [← hkErr_def]; split <;> decide
  have hk_le75 : kErr ≤ 75 := by rw [← hkErr_def]; split <;> decide
  have hk_leP : kErr ≤ piCertBits := Nat.le_trans hk_le75 (by decide)
  have hk_out : outErr + 1 ≤ kErr := by
    rw [← hkErr_def, ← houtErr_def]
    by_cases hc : (poshighword64 x).val < 0x413921fb <;> simp only [hc, ite_true, ite_false] <;> decide
  have hout_leP : outErr + 1 ≤ piCertBits := by omega
  clear hkErr_def houtErr_def
  obtain ⟨N, hNmod, hyhi, hylo, h7855, hyz, hyrat, hy_hi_err, hy_lo_err⟩ := hker
  have hya := y_sum_aux y hyhi hylo h7855 hyrat
  let Q : Int := N / 4
  have hN_div : N = 4 * Q + N % 4 := (Int.mul_ediv_add_emod N 4).symm
  have hN_r0 : 0 ≤ N % 4 := Int.emod_nonneg N (by decide)
  have hN_r4 : N % 4 < 4 := Int.emod_lt_of_pos N (by decide)
  by_cases hev : n.val % 2 = 0
  · have hev_b : (n.val % 2 == 0) = true := beq_iff_eq.mpr hev
    simp only [hev_b, ite_true]
    by_cases hb : 2 ≤ n.val % 4
    · have hb_b : ((band n (JInt.lit .i64 2)).val == 2) = true := by rw [band_i64_two_val n]; simp [hb]
      simp only [hb_b, ite_true]
      have hNm2 : N % 4 = 2 := by omega
      have hN_eq : N = 4 * Q + 2 := by omega
      have hq := exactDownQ_of_quad x y Q N 2 kErr hx hyhi hylo heL hN_eq (by decide) hk_ge64 hk_leP
        hya.1 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hy_hi_err hy_lo_err
      have hp2 := pi2o2_acc_props
      obtain ⟨Nrs, Drs, s, hDrs, hrr, hlo, hhi⟩ := add22_quad_approx x y pi2o2.1 pi2o2.2 Q N 2 kErr outErr
        hx hyhi hylo hp2.1 hp2.2.1 hp2.2.2.1 hp2.2.2.2.1 (Nat.lt_of_lt_of_le hya.2.2 hp2.2.2.2.2.2.1)
        hya.2.1 hp2.2.2.2.2.1 hN_eq (by decide) hk_out hk_le75 hy_hi_err hy_lo_err hp2.2.2.2.2.2.2.1 hp2.2.2.2.2.2.2.2
      exact ⟨Q, Nrs, Drs, s, hDrs, hq, hrr, hlo, hhi⟩
    · have hb_b : ((band n (JInt.lit .i64 2)).val == 2) = false := by rw [band_i64_two_val n]; simp [hb]
      simp only [hb_b, Bool.false_eq_true, ite_false]
      have hNm0 : N % 4 = 0 := by omega
      have hN_eq : N = 4 * Q := by omega
      by_cases hypos : lt_float (T := .f64) (zero_float .f64) y.hi = true
      · simp only [hypos, ite_true]
        have hyhi_pos : 0 < y.hi.toRat.1 := (lt_zero_pos y.hi hyhi).mp hypos
        have hq := exactDownQ_of_quad x y Q N 0 kErr hx hyhi hylo heL (by omega) (by decide) hk_ge64 hk_leP
          hya.1 (fun _ => y_sum_pos_of_hi_pos y hyhi hylo hyrat hyhi_pos) (fun h => absurd h (by decide)) hy_hi_err hy_lo_err
        have hpLo : pio2ProdLo N = 2 * twoPiProdLo Q := by rw [hN_eq]; exact (pio2Prod_mul4 Q).1
        have hpHi : pio2ProdHi N = 2 * twoPiProdHi Q := by rw [hN_eq]; exact (pio2Prod_mul4 Q).2
        refine ⟨Q, y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int),
          y.hi.toRat.2 * y.lo.toRat.2, y.hi.signbit && y.lo.signbit,
          Nat.mul_pos (den_pos y.hi hyhi) (den_pos y.lo hylo), hq, add_float_eq y.hi y.lo hyhi hylo, ?_, ?_⟩
        · rw [hpHi] at hy_lo_err
          have hpow : 2 ^ (piCertBits + 1 - kErr) ≤ 2 * 2 ^ (piCertBits - outErr) := by
            rw [show 2 * 2 ^ (piCertBits - outErr) = 2 ^ (piCertBits + 1 - outErr) by
              rw [show piCertBits + 1 - outErr = (piCertBits - outErr) + 1 by omega, Nat.pow_succ, Nat.mul_comm]]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hpow)
            (Int.natCast_nonneg (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2))
          have h1 : (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - 2 * twoPiProdHi Q * (x.toRat.2 : Int)) *
              ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
              2 * ((x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi Q * (x.toRat.2 : Int)) *
                ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) := by
            rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]; congr 1 <;> ac_rfl
          rw [h1] at hy_lo_err
          rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2)] at hy_lo_err
          rw [Int.natCast_mul 2, show ((2 : Nat) : Int) = 2 from rfl] at hmul
          rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2)]
          have a1 : ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 : Nat) : Int) * (2 * ((2 ^ (piCertBits - outErr) : Nat) : Int)) =
              2 * (((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 : Nat) : Int) * ((2 ^ (piCertBits - outErr) : Nat) : Int)) := by ac_rfl
          have a2 : 2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
              2 * ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)) := by ac_rfl
          rw [a1] at hmul; rw [a2] at hy_lo_err; omega
        · rw [hpLo] at hy_hi_err
          have hpow : 2 ^ (piCertBits + 1 - kErr) ≤ 2 * 2 ^ (piCertBits - outErr) := by
            rw [show 2 * 2 ^ (piCertBits - outErr) = 2 ^ (piCertBits + 1 - outErr) by
              rw [show piCertBits + 1 - outErr = (piCertBits - outErr) + 1 by omega, Nat.pow_succ, Nat.mul_comm]]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hpow)
            (Int.natCast_nonneg (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2))
          have h1 : (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - 2 * twoPiProdLo Q * (x.toRat.2 : Int)) *
              ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
              2 * ((x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo Q * (x.toRat.2 : Int)) *
                ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) := by
            rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]; congr 1 <;> ac_rfl
          rw [h1] at hy_hi_err
          rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2)] at hy_hi_err
          rw [Int.natCast_mul 2, show ((2 : Nat) : Int) = 2 from rfl] at hmul
          rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2)]
          have a1 : ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 : Nat) : Int) * (2 * ((2 ^ (piCertBits - outErr) : Nat) : Int)) =
              2 * (((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 : Nat) : Int) * ((2 ^ (piCertBits - outErr) : Nat) : Int)) := by ac_rfl
          have a2 : 2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
              2 * ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)) := by ac_rfl
          rw [a1] at hmul; rw [a2] at hy_hi_err; omega
      · have hypos_f : lt_float (T := .f64) (zero_float .f64) y.hi = false := Bool.eq_false_iff.mpr hypos
        simp only [hypos_f, Bool.false_eq_true, ite_false]
        have hyhi_np : y.hi.toRat.1 ≤ 0 := by
          by_cases h : y.hi.toRat.1 ≤ 0; · exact h
          · exact absurd ((lt_zero_pos y.hi hyhi).mpr (Int.lt_of_not_ge h)) hypos
        have hN_eq4 : N = 4 * (Q - 1) + 4 := by omega
        have hq := exactDownQ_of_quad x y (Q - 1) N 4 kErr hx hyhi hylo heL hN_eq4 (by decide) hk_ge64 hk_leP
          hya.1 (fun h => absurd h (by decide)) (fun _ => y_sum_nonpos_of_hi_nonpos y hyhi hylo hyz hyrat hyhi_np) hy_hi_err hy_lo_err
        have hp4 := pi4o2_acc_props
        obtain ⟨Nrs, Drs, s, hDrs, hrr, hlo, hhi⟩ := add22_quad_approx x y pi4o2.1 pi4o2.2 (Q - 1) N 4 kErr outErr
          hx hyhi hylo hp4.1 hp4.2.1 hp4.2.2.1 hp4.2.2.2.1 (Nat.lt_of_lt_of_le hya.2.2 hp4.2.2.2.2.2.1)
          hya.2.1 hp4.2.2.2.2.1 hN_eq4 (by decide) hk_out hk_le75 hy_hi_err hy_lo_err hp4.2.2.2.2.2.2.1 hp4.2.2.2.2.2.2.2
        exact ⟨Q - 1, Nrs, Drs, s, hDrs, hq, hrr, hlo, hhi⟩
  · have hev_b : (n.val % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
    simp only [hev_b, Bool.false_eq_true, ite_false]
    by_cases hb : 2 ≤ n.val % 4
    · have hb_b : ((band n (JInt.lit .i64 2)).val == 2) = true := by rw [band_i64_two_val n]; simp [hb]
      simp only [hb_b, ite_true]
      have hNm3 : N % 4 = 3 := by omega
      have hN_eq : N = 4 * Q + 3 := by omega
      have hq := exactDownQ_of_quad x y Q N 3 kErr hx hyhi hylo heL hN_eq (by decide) hk_ge64 hk_leP
        hya.1 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hy_hi_err hy_lo_err
      have hp3 := pi3o2_acc_props
      obtain ⟨Nrs, Drs, s, hDrs, hrr, hlo, hhi⟩ := add22_quad_approx x y pi3o2.1 pi3o2.2 Q N 3 kErr outErr
        hx hyhi hylo hp3.1 hp3.2.1 hp3.2.2.1 hp3.2.2.2.1 (Nat.lt_of_lt_of_le hya.2.2 hp3.2.2.2.2.2.1)
        hya.2.1 hp3.2.2.2.2.1 hN_eq (by decide) hk_out hk_le75 hy_hi_err hy_lo_err hp3.2.2.2.2.2.2.1 hp3.2.2.2.2.2.2.2
      exact ⟨Q, Nrs, Drs, s, hDrs, hq, hrr, hlo, hhi⟩
    · have hb_b : ((band n (JInt.lit .i64 2)).val == 2) = false := by rw [band_i64_two_val n]; simp [hb]
      simp only [hb_b, Bool.false_eq_true, ite_false]
      have hNm1 : N % 4 = 1 := by omega
      have hN_eq : N = 4 * Q + 1 := by omega
      have hq := exactDownQ_of_quad x y Q N 1 kErr hx hyhi hylo heL hN_eq (by decide) hk_ge64 hk_leP
        hya.1 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hy_hi_err hy_lo_err
      have hp1 := pi1o2_acc_props
      obtain ⟨Nrs, Drs, s, hDrs, hrr, hlo, hhi⟩ := add22_quad_approx x y pi1o2.1 pi1o2.2 Q N 1 kErr outErr
        hx hyhi hylo hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 hya.2.2
        hya.2.1 hp1.2.2.2.2.1 hN_eq (by decide) hk_out hk_le75 hy_hi_err hy_lo_err hp1.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2
      exact ⟨Q, Nrs, Drs, s, hDrs, hq, hrr, hlo, hhi⟩

/-- Master reduction-branch accuracy bridge for `rem2piUp` over all finite `x` with `|x| ≥ pi4o2.1`. -/
theorem rem2piUp_reduction_approx (x : F64) (hx : x.isfinite = true)
    (hmag : pi4o2.1.magnitude ≤ x.magnitude) :
    let errBits : Nat := if (poshighword64 x).val < 0x413921fb then 62 else 72
    ∃ (q : Int) (N : Int) (D : Nat) (s : Bool),
      0 < D ∧
      ExactUpQ x q ∧
      rem2piUp x = Fl.roundRat N D s ∧
      (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (D : Int) -
        N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
        ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int) ∧
      N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (D : Int) ≤
        ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int) := by
  have heL : 1025 ≤ x.expField := by
    have hpi4e : pi4o2.1.expField = 1025 := by decide +kernel
    rw [← hpi4e]; exact expField_le_of_mag_le pi4o2.1 x hmag
  have hnan : isnan_IEEEFloat x = false := by
    unfold isnan_IEEEFloat isnan_AbstractFloat eq_IEEEFloat eq_float jlEqFloat Fl.eq
    simp only [DivisionZero.finite_not_nan x hx, beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.and_self, Bool.not_false, Bool.not_true]
  have hinf : isinf_IEEEFloat x = false := RemainderSigned.source_isinf_finite .f64 x hx
  have hred_eq : rem2piUp x =
      (let (n, y) := remPio2Kernel x
       if (n.val % 2 == 0) then
         if ((band n (JInt.lit .i64 2)).val == 2) then add22condh y.hi y.lo (neg_float pi2o2.1) (neg_float pi2o2.2)
         else if lt_float (T := .f64) y.hi (zero_float .f64) then add_float (T := .f64) y.hi y.lo
         else add22condh y.hi y.lo (neg_float pi4o2.1) (neg_float pi4o2.2)
       else if ((band n (JInt.lit .i64 2)).val == 2) then add22condh y.hi y.lo (neg_float pi1o2.1) (neg_float pi1o2.2)
       else add22condh y.hi y.lo (neg_float pi3o2.1) (neg_float pi3o2.2)) := by
    have hpi4 := pi4o2_h_toRat_47
    have hnpi4 := npi4o2_h_toRat_47
    have hrat_mag := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 pi4o2.1 x hpi4.2.2.1 hx hmag
    rw [hpi4.1] at hrat_mag; dsimp only at hrat_mag
    change 7074237752028440 * x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 50 at hrat_mag
    cases hs : x.signbit
    · have hnn := (finite_numerator_sign x hx).1 hs
      have hge : 7074237752028440 * (x.toRat.2 : Int) ≤ x.toRat.1 * ((2 ^ 50 : Nat) : Int) := by
        have hI := Int.ofNat_le.mpr hrat_mag
        simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg hnn] at hI; omega
      have hle0_f : le_float x (zero_float .f64) = false := by
        cases hc : le_float x (zero_float .f64)
        · rfl
        · exfalso
          have hle := (le_rat_iff x (zero_float .f64) hx (by decide)).mp hc
          rw [show (zero_float .f64).toRat.1 = 0 from rfl, Int.zero_mul] at hle
          have hz2 : (0 : Int) < ((zero_float .f64).toRat.2 : Int) := Int.natCast_pos.mpr (den_pos _ (by decide))
          have hdx := den_pos x hx
          have hxpos : 0 < x.toRat.1 := by omega
          have := Int.mul_pos hxpos hz2; omega
      have hlt_f : lt_float x pi4o2.1 = false := by
        cases hc : lt_float x pi4o2.1
        · rfl
        · exfalso; have := (lt_rat_iff x pi4o2.1 hx hpi4.2.2.1).mp hc; rw [hpi4.1] at this; omega
      exact rem2piUp_reduce_eq x hnan hinf (Or.inr ⟨hle0_f, hlt_f⟩)
    · have hnp := (finite_numerator_sign x hx).2 hs
      have hle : x.toRat.1 * ((2 ^ 50 : Nat) : Int) ≤ -7074237752028440 * (x.toRat.2 : Int) := by
        have hI := Int.ofNat_le.mpr hrat_mag
        simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos hnp, Int.neg_mul] at hI; omega
      have hgt_f : lt_float (neg_float pi4o2.1) x = false := by
        cases hc : lt_float (neg_float pi4o2.1) x
        · rfl
        · exfalso; have := (lt_rat_iff (neg_float pi4o2.1) x hnpi4.2.1 hx).mp hc; rw [hnpi4.1] at this; omega
      exact rem2piUp_reduce_eq x hnan hinf (Or.inl hgt_f)
  rw [hred_eq]
  have hker := remPio2Kernel_exact_pi x hx hmag
  generalize hkp : remPio2Kernel x = p at hker ⊢
  rcases p with ⟨n, y⟩
  dsimp only at hker ⊢
  generalize hkErr_def : (if (poshighword64 x).val < 0x413921fb then 64 else 73) = kErr at hker
  generalize houtErr_def : (if (poshighword64 x).val < 0x413921fb then 62 else 72) = outErr
  have hk_ge64 : 64 ≤ kErr := by rw [← hkErr_def]; split <;> decide
  have hk_le75 : kErr ≤ 75 := by rw [← hkErr_def]; split <;> decide
  have hk_leP : kErr ≤ piCertBits := Nat.le_trans hk_le75 (by decide)
  have hk_out : outErr + 1 ≤ kErr := by
    rw [← hkErr_def, ← houtErr_def]
    by_cases hc : (poshighword64 x).val < 0x413921fb <;> simp only [hc, ite_true, ite_false] <;> decide
  have hout_leP : outErr + 1 ≤ piCertBits := by omega
  clear hkErr_def houtErr_def
  obtain ⟨N, hNmod, hyhi, hylo, h7855, hyz, hyrat, hy_hi_err, hy_lo_err⟩ := hker
  have hya := y_sum_aux y hyhi hylo h7855 hyrat
  let Q : Int := N / 4
  have hN_div : N = 4 * Q + N % 4 := (Int.mul_ediv_add_emod N 4).symm
  have hN_r0 : 0 ≤ N % 4 := Int.emod_nonneg N (by decide)
  have hN_r4 : N % 4 < 4 := Int.emod_lt_of_pos N (by decide)
  by_cases hev : n.val % 2 = 0
  · have hev_b : (n.val % 2 == 0) = true := beq_iff_eq.mpr hev
    simp only [hev_b, ite_true]
    by_cases hb : 2 ≤ n.val % 4
    · have hb_b : ((band n (JInt.lit .i64 2)).val == 2) = true := by rw [band_i64_two_val n]; simp [hb]
      simp only [hb_b, ite_true]
      have hNm2 : N % 4 = 2 := by omega
      have hN_eq : N = 4 * (Q + 1) - (2 : Nat) := by omega
      have hq := exactUpQ_of_quad x y (Q + 1) N 2 kErr hx hyhi hylo heL hN_eq (by decide) hk_ge64 hk_leP
        hya.1 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hy_hi_err hy_lo_err
      have hp2 := npi2o2_acc_props
      obtain ⟨Nrs, Drs, s, hDrs, hrr, hlo, hhi⟩ := add22_quad_approx x y (neg_float pi2o2.1) (neg_float pi2o2.2) (Q + 1) N (-2) kErr outErr
        hx hyhi hylo hp2.1 hp2.2.1 hp2.2.2.1 hp2.2.2.2.1 (Nat.lt_of_lt_of_le hya.2.2 hp2.2.2.2.2.2.1)
        hya.2.1 hp2.2.2.2.2.1 (by omega) (by decide) hk_out hk_le75 hy_hi_err hy_lo_err hp2.2.2.2.2.2.2.1 hp2.2.2.2.2.2.2.2
      exact ⟨Q + 1, Nrs, Drs, s, hDrs, hq, hrr, hlo, hhi⟩
    · have hb_b : ((band n (JInt.lit .i64 2)).val == 2) = false := by rw [band_i64_two_val n]; simp [hb]
      simp only [hb_b, Bool.false_eq_true, ite_false]
      have hNm0 : N % 4 = 0 := by omega
      have hN_eq : N = 4 * Q := by omega
      by_cases hyneg : lt_float (T := .f64) y.hi (zero_float .f64) = true
      · simp only [hyneg, ite_true]
        have hyhi_neg : y.hi.toRat.1 < 0 := (lt_zero_neg y.hi hyhi).mp hyneg
        have hq := exactUpQ_of_quad x y Q N 0 kErr hx hyhi hylo heL (by omega) (by decide) hk_ge64 hk_leP
          hya.1 (fun _ => y_sum_neg_of_hi_neg y hyhi hylo hyrat hyhi_neg) (fun h => absurd h (by decide)) hy_hi_err hy_lo_err
        have hpLo : pio2ProdLo N = 2 * twoPiProdLo Q := by rw [hN_eq]; exact (pio2Prod_mul4 Q).1
        have hpHi : pio2ProdHi N = 2 * twoPiProdHi Q := by rw [hN_eq]; exact (pio2Prod_mul4 Q).2
        refine ⟨Q, y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int),
          y.hi.toRat.2 * y.lo.toRat.2, y.hi.signbit && y.lo.signbit,
          Nat.mul_pos (den_pos y.hi hyhi) (den_pos y.lo hylo), hq, add_float_eq y.hi y.lo hyhi hylo, ?_, ?_⟩
        · rw [hpHi] at hy_lo_err
          have hpow : 2 ^ (piCertBits + 1 - kErr) ≤ 2 * 2 ^ (piCertBits - outErr) := by
            rw [show 2 * 2 ^ (piCertBits - outErr) = 2 ^ (piCertBits + 1 - outErr) by
              rw [show piCertBits + 1 - outErr = (piCertBits - outErr) + 1 by omega, Nat.pow_succ, Nat.mul_comm]]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hpow)
            (Int.natCast_nonneg (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2))
          have h1 : (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - 2 * twoPiProdHi Q * (x.toRat.2 : Int)) *
              ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
              2 * ((x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi Q * (x.toRat.2 : Int)) *
                ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) := by
            rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]; congr 1 <;> ac_rfl
          rw [h1] at hy_lo_err
          rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2)] at hy_lo_err
          rw [Int.natCast_mul 2, show ((2 : Nat) : Int) = 2 from rfl] at hmul
          rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2)]
          have a1 : ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 : Nat) : Int) * (2 * ((2 ^ (piCertBits - outErr) : Nat) : Int)) =
              2 * (((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 : Nat) : Int) * ((2 ^ (piCertBits - outErr) : Nat) : Int)) := by ac_rfl
          have a2 : 2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
              2 * ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)) := by ac_rfl
          rw [a1] at hmul; rw [a2] at hy_lo_err; omega
        · rw [hpLo] at hy_hi_err
          have hpow : 2 ^ (piCertBits + 1 - kErr) ≤ 2 * 2 ^ (piCertBits - outErr) := by
            rw [show 2 * 2 ^ (piCertBits - outErr) = 2 ^ (piCertBits + 1 - outErr) by
              rw [show piCertBits + 1 - outErr = (piCertBits - outErr) + 1 by omega, Nat.pow_succ, Nat.mul_comm]]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hpow)
            (Int.natCast_nonneg (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2))
          have h1 : (2 * x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - 2 * twoPiProdLo Q * (x.toRat.2 : Int)) *
              ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int) =
              2 * ((x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo Q * (x.toRat.2 : Int)) *
                ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)) := by
            rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]; congr 1 <;> ac_rfl
          rw [h1] at hy_hi_err
          rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2)] at hy_hi_err
          rw [Int.natCast_mul 2, show ((2 : Nat) : Int) = 2 from rfl] at hmul
          rw [Int.natCast_mul (y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2)]
          have a1 : ((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 : Nat) : Int) * (2 * ((2 ^ (piCertBits - outErr) : Nat) : Int)) =
              2 * (((y.hi.toRat.2 * y.lo.toRat.2 * x.toRat.2 : Nat) : Int) * ((2 ^ (piCertBits - outErr) : Nat) : Int)) := by ac_rfl
          have a2 : 2 * (y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
              2 * ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int)) := by ac_rfl
          rw [a1] at hmul; rw [a2] at hy_hi_err; omega
      · have hyneg_f : lt_float (T := .f64) y.hi (zero_float .f64) = false := Bool.eq_false_iff.mpr hyneg
        simp only [hyneg_f, Bool.false_eq_true, ite_false]
        have hyhi_nn : 0 ≤ y.hi.toRat.1 := by
          by_cases h : 0 ≤ y.hi.toRat.1; · exact h
          · exact absurd ((lt_zero_neg y.hi hyhi).mpr (Int.lt_of_not_ge h)) hyneg
        have hN_eq4 : N = 4 * (Q + 1) - (4 : Nat) := by omega
        have hq := exactUpQ_of_quad x y (Q + 1) N 4 kErr hx hyhi hylo heL hN_eq4 (by decide) hk_ge64 hk_leP
          hya.1 (fun h => absurd h (by decide)) (fun _ => y_sum_nonneg_of_hi_nonneg y hyhi hylo hyz hyrat hyhi_nn) hy_hi_err hy_lo_err
        have hp4 := npi4o2_acc_props
        obtain ⟨Nrs, Drs, s, hDrs, hrr, hlo, hhi⟩ := add22_quad_approx x y (neg_float pi4o2.1) (neg_float pi4o2.2) (Q + 1) N (-4) kErr outErr
          hx hyhi hylo hp4.1 hp4.2.1 hp4.2.2.1 hp4.2.2.2.1 (Nat.lt_of_lt_of_le hya.2.2 hp4.2.2.2.2.2.1)
          hya.2.1 hp4.2.2.2.2.1 (by omega) (by decide) hk_out hk_le75 hy_hi_err hy_lo_err hp4.2.2.2.2.2.2.1 hp4.2.2.2.2.2.2.2
        exact ⟨Q + 1, Nrs, Drs, s, hDrs, hq, hrr, hlo, hhi⟩
  · have hev_b : (n.val % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
    simp only [hev_b, Bool.false_eq_true, ite_false]
    by_cases hb : 2 ≤ n.val % 4
    · have hb_b : ((band n (JInt.lit .i64 2)).val == 2) = true := by rw [band_i64_two_val n]; simp [hb]
      simp only [hb_b, ite_true]
      have hNm3 : N % 4 = 3 := by omega
      have hN_eq : N = 4 * (Q + 1) - (1 : Nat) := by omega
      have hq := exactUpQ_of_quad x y (Q + 1) N 1 kErr hx hyhi hylo heL hN_eq (by decide) hk_ge64 hk_leP
        hya.1 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hy_hi_err hy_lo_err
      have hp1 := npi1o2_acc_props
      obtain ⟨Nrs, Drs, s, hDrs, hrr, hlo, hhi⟩ := add22_quad_approx x y (neg_float pi1o2.1) (neg_float pi1o2.2) (Q + 1) N (-1) kErr outErr
        hx hyhi hylo hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 (Nat.lt_of_lt_of_le hya.2.2 hp1.2.2.2.2.2.1)
        hya.2.1 hp1.2.2.2.2.1 (by omega) (by decide) hk_out hk_le75 hy_hi_err hy_lo_err hp1.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2
      exact ⟨Q + 1, Nrs, Drs, s, hDrs, hq, hrr, hlo, hhi⟩
    · have hb_b : ((band n (JInt.lit .i64 2)).val == 2) = false := by rw [band_i64_two_val n]; simp [hb]
      simp only [hb_b, Bool.false_eq_true, ite_false]
      have hNm1 : N % 4 = 1 := by omega
      have hN_eq : N = 4 * (Q + 1) - (3 : Nat) := by omega
      have hq := exactUpQ_of_quad x y (Q + 1) N 3 kErr hx hyhi hylo heL hN_eq (by decide) hk_ge64 hk_leP
        hya.1 (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hy_hi_err hy_lo_err
      have hp3 := npi3o2_acc_props
      obtain ⟨Nrs, Drs, s, hDrs, hrr, hlo, hhi⟩ := add22_quad_approx x y (neg_float pi3o2.1) (neg_float pi3o2.2) (Q + 1) N (-3) kErr outErr
        hx hyhi hylo hp3.1 hp3.2.1 hp3.2.2.1 hp3.2.2.2.1 (Nat.lt_of_lt_of_le hya.2.2 hp3.2.2.2.2.2.1)
        hya.2.1 hp3.2.2.2.2.1 (by omega) (by decide) hk_out hk_le75 hy_hi_err hy_lo_err hp3.2.2.2.2.2.2.1 hp3.2.2.2.2.2.2.2
      exact ⟨Q + 1, Nrs, Drs, s, hDrs, hq, hrr, hlo, hhi⟩

end JuliaLean.Proofs.base.special.rem2pi.KernelAccuracy
