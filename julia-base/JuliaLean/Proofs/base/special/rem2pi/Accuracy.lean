import JuliaLean.base.special.rem2pi
import JuliaLean.base.div
import JuliaLean.Proofs.RemainingGaps.Division.ModulusBounds
import JuliaLean.Proofs.base.special.exp.RoundBound
import JuliaLean.Proofs.base.special.rem2pi.FloatArith
import JuliaLean.Proofs.base.special.rem2pi.CodyWaite
import JuliaLean.Proofs.base.special.rem2pi.PayneHanek
import JuliaLean.Proofs.base.special.rem2pi.Range
import JuliaLean.Proofs.base.special.rem2pi.PiCert
import JuliaLean.Proofs.base.special.rem2pi.KernelAccuracy

/-!
# High-precision remainder accuracy for `rem2piDown` and `rem2piUp`

Proves `rem2piDown_accuracy_finite` and `rem2piUp_accuracy_finite` over every finite
binary64 input `x : FV .f64`:
- Fast identity intervals (`[0, pi4o2.1)` Down, `(-pi4o2.1, 0]` Up): exact zero error,
- Wrap intervals (`(-pi4o2.1, 0)` Down, `(0, pi4o2.1)` Up): Sterbenz / grid-`-51`
  exactness when `|r| < 4`, tie when `|x| ≤ 2^(-51)`, and odd-multiple-of-`2^(-104)`
  separation when `4 ≤ |r|` and `|x| > 2^(-51)`,
- Reduction domain (`|x| ≥ pi4o2.1`): Region A (`|q| ∈ {1, 2, 3}` via distance bound +
  `smallQMid_sound`), Region B (`|q| ≥ 4, e ≤ 56` via distance bound), and Region C
  (`57 ≤ e ≤ 1023` via distance bound + 967-row CF certificate `paynehanek_cf_sound`).
-/

namespace JuliaLean.Proofs.base.special.rem2pi.Accuracy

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
open JuliaLean.Proofs.base.special.rem2pi.KernelAccuracy

set_option maxRecDepth 200000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

/-! ## Section 1: Shared distance, tie, and negation helpers -/

private theorem pi4o2_const :
    pi4o2.1.isfinite = true ∧ pi4o2.2.isfinite = true ∧
    pi4o2.1.toRat = (7074237752028440, 2 ^ 50) ∧
    pi4o2.2.toRat = (4967757600021511, 2 ^ 104) ∧
    pi4o2.1.expField = 1025 ∧ pi4o2.1.signbit = false ∧
    pi4o2.1.iszero = false ∧
    decodedScale pi4o2.1 = -50 ∧
    pi4o2.1.magnitude = 0x401921fb54442d18 := by decide +kernel

private theorem npi4o2_const :
    (neg_float pi4o2.1).isfinite = true ∧ (neg_float pi4o2.2).isfinite = true ∧
    (neg_float pi4o2.1).toRat = (-7074237752028440, 2 ^ 50) ∧
    (neg_float pi4o2.2).toRat = (-4967757600021511, 2 ^ 104) ∧
    (neg_float pi4o2.1).expField = 1025 ∧ (neg_float pi4o2.1).signbit = true ∧
    (neg_float pi4o2.1).iszero = false ∧
    (neg_float pi4o2.1).magnitude = 0x401921fb54442d18 := by decide +kernel

private theorem int_sub_neg (a b : Int) : a - -b = a + b := by omega
private theorem int_lt_of_le_of_ne {a b : Int} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := by omega
private theorem int_le_of_not_lt {a b : Int} (h : ¬ a < b) : b ≤ a := by omega
private theorem natAbs_le_of_bounds {z : Int} {b : Nat} (h1 : -(b : Int) ≤ z) (h2 : z ≤ (b : Int)) : z.natAbs ≤ b := by omega
private theorem natAbs_ge_of_pos {z : Int} {b : Nat} (h : (b : Int) ≤ z) : b ≤ z.natAbs := by omega
private theorem natAbs_ge_of_neg {z : Int} {b : Nat} (h : z ≤ -(b : Int)) : b ≤ z.natAbs := by omega
private theorem abs_lt_of_natAbs_lt {a : Int} {b : Nat} (h : a.natAbs < b) : -(b : Int) < a ∧ a < (b : Int) := by omega
private theorem natAbs_le_of_lt_nat {q : Int} {n : Nat} (h0 : 0 ≤ q) (h : q < (n : Int)) : q.natAbs ≤ n := by omega
private theorem natAbs_le_of_neg_lt_nat {q : Int} {n : Nat} (h0 : ¬ 0 ≤ q) (h : -q < (n : Int)) : q.natAbs ≤ n := by omega
private theorem twoPiHi_sub_lo_cap :
    ((2 ^ 1024 + 7 : Nat) : Int) * (twoPiHi - twoPiLo) ≤ ((2 ^ (piCertBits - 190) : Nat) : Int) := by
  decide +kernel
private theorem pow_50_104_88 :
    ((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int) =
    ((2 ^ (piCertBits - 88) : Nat) : Int) * ((2 ^ 88 : Nat) : Int) := by
  rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
  exact congrArg Int.ofNat (by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide))
private theorem pow_154_piCert :
    ((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int) = ((2 ^ piCertBits : Nat) : Int) := by
  rw [← Int.natCast_mul, ← Int.natCast_mul]
  exact congrArg Int.ofNat (by rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide))
private theorem pow_50_154_104 :
    ((2 ^ 50 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int) = ((2 ^ (piCertBits - 104) : Nat) : Int) := by
  rw [← Int.natCast_mul]
  exact congrArg Int.ofNat (by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide))
private theorem pow_104_154 :
    ((2 ^ 104 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int) = ((2 ^ 54 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int) := by
  rw [← Int.natCast_mul, ← Int.natCast_mul]
  exact congrArg Int.ofNat (by rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide))
private theorem pow_103_piCert :
    ((2 ^ piCertBits : Nat) : Int) = ((2 ^ 103 : Nat) : Int) * ((2 ^ (piCertBits - 103) : Nat) : Int) := by
  rw [← Int.natCast_mul]
  exact congrArg Int.ofNat (by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide))
private theorem pow_53_103_50 :
    ((2 ^ (piCertBits - 50) : Nat) : Int) = ((2 ^ 53 : Nat) : Int) * ((2 ^ (piCertBits - 103) : Nat) : Int) := by
  rw [← Int.natCast_mul]
  exact congrArg Int.ofNat (by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide))
private theorem pow_103_2_104 :
    ((2 ^ (piCertBits - 103) : Nat) : Int) = 2 * ((2 ^ (piCertBits - 104) : Nat) : Int) := by
  rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_mul]
  exact congrArg Int.ofNat (by rw [Nat.mul_comm 2, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by decide))
private theorem add_eq_add {a b c d : Int} (h1 : a = c) (h2 : b = d) : a + b = c + d := by rw [h1, h2]
private theorem sub_eq_sub {a b c d : Int} (h1 : a = c) (h2 : b = d) : a - b = c - d := by rw [h1, h2]
private theorem nat_ac_4 (a b c d : Nat) : a * (b * (c * d)) = a * c * (b * d) := by ac_rfl
private theorem nat_ac_4b (a b c d : Nat) : a * b * (c * d) = d * c * b * a := by ac_rfl
private theorem nat_ac_4c (a b c d : Nat) : a * b * c * d = c * b * d * a := by ac_rfl
private theorem nat_ac_3a (a b c : Nat) : a * (b * c) = a * c * b := by ac_rfl
private theorem nat_ac_4d (a b c d : Nat) : a * b * c * d = d * a * c * b := by ac_rfl
private theorem twoPiLo_eq_P4 : twoPiLo = (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) + (epsLoNat : Int) := by decide +kernel
private theorem twoPiHi_eq_P4 : twoPiHi = (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) + (epsHiNat : Int) := by decide +kernel
private theorem twoPiLoNat_le_twoPiHiNat : twoPiLoNat ≤ twoPiHiNat := by decide +kernel
private theorem P4_pos : (0 : Int) < (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) :=
  Int.mul_pos (by decide) (Int.natCast_pos.mpr (Nat.two_pow_pos _))
private theorem P4_eq_7074 : (7074237752028440 : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int) =
    (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
  have h1 : (7074237752028440 : Int) = (pi4hNum : Int) * ((2 ^ 3 : Nat) : Int) := by decide
  rw [h1, Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add]
  exact congrArg (fun k => (pi4hNum : Int) * ((2 ^ k : Nat) : Int)) (by decide)
private theorem twoPiLo_nonneg_acc : (0 : Int) ≤ twoPiLo := by decide +kernel
private theorem epsHiNat_pos_acc : (0 : Int) < (epsHiNat : Int) := by decide +kernel
private theorem pow_50_piCert : ((2 ^ 50 : Nat) : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int) = ((2 ^ piCertBits : Nat) : Int) := by
  rw [← Int.natCast_mul]; exact congrArg Int.ofNat (by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide))
private theorem pow_47_piCert : (2 ^ piCertBits : Nat) = 2 ^ 47 * 2 ^ (piCertBits - 47) := by
  rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide)
private theorem dyadicUnits_f64_eq (x : F64) :
    RemainderLoop.dyadicUnits x = if x.expField = 0 then x.frac else (x.frac + 2 ^ 52) * 2 ^ (x.expField - 1) := by
  unfold RemainderLoop.dyadicUnits
  by_cases h : x.expField = 0
  · rw [if_pos h, if_pos h, h]; simp
  · rw [if_neg h, if_neg h]; rfl

private theorem zero_const :
    (zero_float .f64).isfinite = true ∧ (zero_float .f64).toRat.1 = 0 ∧
    0 < (zero_float .f64).toRat.2 := ⟨by decide, rfl, den_pos _ (by decide)⟩

private theorem add_zero_exact (e : F64) (he : e.isfinite = true) :
    let u := add_float e (zero_float .f64)
    u.isfinite = true ∧ u.toRat.1 * (e.toRat.2 : Int) = e.toRat.1 * (u.toRat.2 : Int) := by
  have hz0 := zero_const
  have hurr : add_float e (zero_float .f64) =
      Fl.roundRat (e.toRat.1 * ((zero_float .f64).toRat.2 : Int))
        (e.toRat.2 * (zero_float .f64).toRat.2) (e.signbit && (zero_float .f64).signbit) := by
    rw [add_float_eq e (zero_float .f64) he hz0.1, hz0.2.1]
    simp only [Int.zero_mul, Int.add_zero]
  dsimp only
  rw [hurr]
  have hts := toRat_scaled e he
  have hbd := decodedScale_bounds .f64 e he
  have hts' : (e.toRat.1 * ((zero_float .f64).toRat.2 : Int)) * (2 ^ (-decodedScale e).toNat : Nat) =
      signedMantissa e.signbit (decodedSignificand e) * (2 ^ (decodedScale e).toNat : Nat) *
        ((e.toRat.2 * (zero_float .f64).toRat.2 : Nat) : Int) := by
    calc
      _ = (e.toRat.1 * (2 ^ (-decodedScale e).toNat : Nat)) * ((zero_float .f64).toRat.2 : Int) := by ac_rfl
      _ = (signedMantissa e.signbit (decodedSignificand e) * (2 ^ (decodedScale e).toNat : Nat) * (e.toRat.2 : Int)) *
            ((zero_float .f64).toRat.2 : Int) := by rw [hts]
      _ = _ := by rw [Int.natCast_mul]; ac_rfl
  have hex := round64_dyadic_exact (e.toRat.1 * ((zero_float .f64).toRat.2 : Int))
    (e.toRat.2 * (zero_float .f64).toRat.2) (e.signbit && (zero_float .f64).signbit)
    e.signbit (decodedSignificand e) (decodedScale e)
    (Nat.mul_pos (den_pos e he) hz0.2.2) (decodedSignificand_bounds e).1
    (by have h1 := hbd.1; change 1 - 1023 - 52 ≤ decodedScale e at h1; omega)
    (by have h2 := hbd.2; change decodedScale e + 1023 + 52 < 2047 at h2; omega) hts'
  refine ⟨hex.1, ?_⟩
  have hz_ne : ((zero_float .f64).toRat.2 : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hz0.2.2)
  apply Int.eq_of_mul_eq_mul_right hz_ne
  have h2 := hex.2
  rw [Int.natCast_mul] at h2
  calc
    _ = (Fl.roundRat (e.toRat.1 * ((zero_float .f64).toRat.2 : Int)) (e.toRat.2 * (zero_float .f64).toRat.2)
          (e.signbit && (zero_float .f64).signbit) : F64).toRat.1 *
        ((e.toRat.2 : Int) * ((zero_float .f64).toRat.2 : Int)) := by ac_rfl
    _ = e.toRat.1 * ((zero_float .f64).toRat.2 : Int) *
        ((Fl.roundRat (e.toRat.1 * ((zero_float .f64).toRat.2 : Int)) (e.toRat.2 * (zero_float .f64).toRat.2)
          (e.signbit && (zero_float .f64).signbit) : F64).toRat.2 : Int) := h2
    _ = _ := by ac_rfl

/-- Equal rational values give a tie in `NoWorseErr`. -/
theorem noWorseErr_of_toRat_eq (x y z : F64) (q : Int)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
    (heq : y.toRat.1 * (z.toRat.2 : Int) = z.toRat.1 * (y.toRat.2 : Int)) :
    NoWorseErr x y z q := by
  change 0 < x.toRat.2 ∧ 0 < y.toRat.2 ∧ 0 < z.toRat.2 ∧
    PiLinNonneg
      ((z.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (z.toRat.2 : Int)) *
        ((z.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (z.toRat.2 : Int)) * (x.toRat.2 : Int) -
          2 * x.toRat.1 * (y.toRat.2 : Int) * (z.toRat.2 : Int)))
      ((z.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (z.toRat.2 : Int)) *
        (4 * q * (x.toRat.2 : Int) * (y.toRat.2 : Int) * (z.toRat.2 : Int)))
  refine ⟨den_pos x hx, den_pos y hy, den_pos z hz, ?_⟩
  have ha : z.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (z.toRat.2 : Int) = 0 := by omega
  rw [ha, Int.zero_mul, Int.zero_mul]
  unfold PiLinNonneg; rw [if_pos rfl]; exact Int.le_refl 0

/-- Negating the rational values of `x, y, z` and `q` preserves `NoWorseErr`. -/
theorem noWorseErr_of_neg_toRat (x y z x' y' z' : F64) (q : Int)
    (hx : x'.toRat = (-x.toRat.1, x.toRat.2))
    (hy : y'.toRat = (-y.toRat.1, y.toRat.2))
    (hz : z'.toRat = (-z.toRat.1, z.toRat.2))
    (h : NoWorseErr x' y' z' (-q)) :
    NoWorseErr x y z q := by
  unfold NoWorseErr at h ⊢
  rw [hx, hy, hz] at h
  dsimp only at h ⊢
  have negDiff (a b : Int) : -a - -b = -(a - b) := by omega
  simp only [Int.neg_mul, Int.mul_neg, ← Int.neg_add, negDiff, Int.neg_neg] at h
  exact h

/-- `NoWorseErr x y z q` from uniform `y`-error upper bound `<` `z`-error lower bound over `[rLo, rHi]`. -/
theorem dist_lt_of_y_le_z_gt (x y z : F64) (q : Int) (Ey Ez : Nat)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
    (hE : Ey < Ez)
    (hy_err : ∀ r : Int,
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤ r →
      r ≤ x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) →
      (y.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (y.toRat.2 : Int)).natAbs ≤
        Ey * x.toRat.2 * y.toRat.2)
    (hz_err : ∀ r : Int,
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤ r →
      r ≤ x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) →
      Ez * x.toRat.2 * z.toRat.2 ≤
        (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)).natAbs) :
    NoWorseErr x y z q := by
  apply noWorseErr_of_dist_lt x y z q hx hy hz
  intro r h1 h2
  have hA := Nat.mul_le_mul_right z.toRat.2 (hy_err r h1 h2)
  have hB := Nat.mul_le_mul_right y.toRat.2 (hz_err r h1 h2)
  have hpos := Nat.mul_pos (Nat.mul_pos (den_pos x hx) (den_pos y hy)) (den_pos z hz)
  have hC := Nat.mul_lt_mul_of_pos_right hE hpos
  have s1 : Ey * x.toRat.2 * y.toRat.2 * z.toRat.2 = Ey * (x.toRat.2 * y.toRat.2 * z.toRat.2) := by ac_rfl
  have s2 : Ez * x.toRat.2 * z.toRat.2 * y.toRat.2 = Ez * (x.toRat.2 * y.toRat.2 * z.toRat.2) := by ac_rfl
  rw [s1] at hA; rw [s2] at hB; omega

/-- If `y = Fl.roundRat N D s`, `|N/D| < 2^eY` (`1 ≤ eY ≤ 3`), and `N/D` is within `2^(-errBits)`
of `[rLo, rHi]`, then `y` is finite and `|y - r| ≤ 2^(eY - 54) + 2^(-errBits)` on `[rLo, rHi]`. -/
theorem round_y_err_bound (x : F64) (q : Int) (N : Int) (D : Nat) (s : Bool) (eY errBits : Nat)
    (hx : x.isfinite = true) (hD : 0 < D) (heY1 : 1 ≤ eY) (heY3 : eY ≤ 3) (herr : errBits ≤ piCertBits)
    (hq_gap : twoPiProdHi q - twoPiProdLo q ≤ ((2 ^ (piCertBits - 190) : Nat) : Int))
    (hcap : N.natAbs < D * 2 ^ eY)
    (hN_lo : (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (D : Int) -
        N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
      ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int))
    (hN_hi : N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (D : Int) ≤
      ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int)) :
    let y : F64 := Fl.roundRat N D s
    y.isfinite = true ∧
    ∀ r : Int,
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤ r →
      r ≤ x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) →
      (y.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (y.toRat.2 : Int)).natAbs ≤
        (2 ^ (piCertBits + eY - 54) + 2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190)) * x.toRat.2 * y.toRat.2 := by
  have herr_rr := round64_err_int N D s (eY : Int) hD (by omega) (by omega)
    (by rw [show (-(eY : Int)).toNat = 0 by omega, show ((eY : Int)).toNat = eY by omega, Nat.pow_zero, Nat.mul_one]; exact hcap)
  let y : F64 := Fl.roundRat N D s
  refine ⟨herr_rr.1, ?_⟩
  have hr_err : (y.toRat.1 * (D : Int) - N * (y.toRat.2 : Int)).natAbs * 2 ^ (54 - eY) ≤ D * y.toRat.2 := by
    have h := herr_rr.2
    rw [show (54 - (eY : Int)).toNat = 54 - eY by omega, show ((eY : Int) - 54).toNat = 0 by omega,
      Nat.pow_zero, Nat.mul_one] at h
    exact h
  intro r hr1 hr2
  have hNr_abs : (N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (D : Int)).natAbs ≤
      D * x.toRat.2 * (2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190)) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hr1 (Int.natCast_nonneg D)
    have h2 := Int.mul_le_mul_of_nonneg_right hr2 (Int.natCast_nonneg D)
    have hgapD : (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (D : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (D : Int) ≤
        ((D * x.toRat.2 * 2 ^ (piCertBits - 190) : Nat) : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_right hq_gap (Int.natCast_nonneg x.toRat.2)) (Int.natCast_nonneg D)
      have hL : (twoPiProdHi q - twoPiProdLo q) * (x.toRat.2 : Int) * (D : Int) =
          (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (D : Int) -
          (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (D : Int) := by
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]; omega
      have hR : ((2 ^ (piCertBits - 190) : Nat) : Int) * (x.toRat.2 : Int) * (D : Int) =
          ((D * x.toRat.2 * 2 ^ (piCertBits - 190) : Nat) : Int) := by
        rw [Int.natCast_mul (D * x.toRat.2), Int.natCast_mul D x.toRat.2]
        exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = c * b * a) _ _ _
      rw [hL, hR] at hm; exact hm
    have hsum_cast : ((D * x.toRat.2 * (2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190)) : Nat) : Int) =
        ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int) +
        ((D * x.toRat.2 * 2 ^ (piCertBits - 190) : Nat) : Int) := by
      rw [Nat.mul_add, Int.natCast_add]
    exact natAbs_le_of_bounds (by rw [hsum_cast]; omega) (by rw [hsum_cast]; omega)
  have hid : (y.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (y.toRat.2 : Int)) * (D : Int) =
      (y.toRat.1 * (D : Int) - N * (y.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) +
      (N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (D : Int)) * (y.toRat.2 : Int) := by
    simp only [Int.sub_mul]
    have t1 : y.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * (D : Int) =
        y.toRat.1 * (D : Int) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) :=
      (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
    have t2 : N * (y.toRat.2 : Int) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
        N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * (y.toRat.2 : Int) :=
      (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
    have t3 : r * (y.toRat.2 : Int) * (D : Int) = r * (D : Int) * (y.toRat.2 : Int) :=
      (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
    rw [t1, t2, t3]; omega
  have htri := Int.natAbs_add_le
    ((y.toRat.1 * (D : Int) - N * (y.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int))
    ((N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (D : Int)) * (y.toRat.2 : Int))
  rw [← hid] at htri
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
  have hpc54 : 54 ≤ piCertBits := by decide
  have hpow : 2 ^ piCertBits = 2 ^ (54 - eY) * 2 ^ (piCertBits + eY - 54) := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hA : (y.toRat.1 * (D : Int) - N * (y.toRat.2 : Int)).natAbs * (x.toRat.2 * 2 ^ piCertBits) ≤
      (2 ^ (piCertBits + eY - 54) * x.toRat.2 * y.toRat.2) * D := by
    rw [hpow]
    have hm := Nat.mul_le_mul_right (x.toRat.2 * 2 ^ (piCertBits + eY - 54)) hr_err
    calc
      _ = (y.toRat.1 * (D : Int) - N * (y.toRat.2 : Int)).natAbs * 2 ^ (54 - eY) * (x.toRat.2 * 2 ^ (piCertBits + eY - 54)) :=
          nat_ac_4 _ _ _ _
      _ ≤ D * y.toRat.2 * (x.toRat.2 * 2 ^ (piCertBits + eY - 54)) := hm
      _ = _ := nat_ac_4b _ _ _ _
  have hB : (N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (D : Int)).natAbs * y.toRat.2 ≤
      ((2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190)) * x.toRat.2 * y.toRat.2) * D := by
    have hm := Nat.mul_le_mul_right y.toRat.2 hNr_abs
    calc
      _ ≤ D * x.toRat.2 * (2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190)) * y.toRat.2 := hm
      _ = _ := nat_ac_4c _ _ _ _
  have hR : (2 ^ (piCertBits + eY - 54) + 2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190)) * x.toRat.2 * y.toRat.2 * D =
      (2 ^ (piCertBits + eY - 54) * x.toRat.2 * y.toRat.2) * D +
      ((2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190)) * x.toRat.2 * y.toRat.2) * D := by
    rw [Nat.add_assoc, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  exact Nat.le_of_mul_le_mul_right (by rw [hR]; exact Nat.le_trans htri (Nat.add_le_add hA hB)) hD

/-- Rational negation of `add_float` and `sub_float`. -/
private theorem add_float_neg_toRat (a b a' b' : F64)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (ha' : a'.isfinite = true) (hb' : b'.isfinite = true)
    (hra : a'.toRat = (-a.toRat.1, a.toRat.2))
    (hrb : b'.toRat = (-b.toRat.1, b.toRat.2)) :
    (add_float a' b').isfinite = (add_float a b).isfinite ∧
    (add_float a' b').toRat = (-(add_float a b).toRat.1, (add_float a b).toRat.2) := by
  rw [add_float_eq a' b' ha' hb', add_float_eq a b ha hb, hra, hrb]
  dsimp only
  have hneg : -a.toRat.1 * (b.toRat.2 : Int) + -b.toRat.1 * (a.toRat.2 : Int) =
      -(a.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (a.toRat.2 : Int)) := by
    simp only [Int.neg_mul]; omega
  rw [hneg]
  exact round64_neg_toRat _ (a.toRat.2 * b.toRat.2) _ _ (Nat.mul_pos (den_pos a ha) (den_pos b hb))

private theorem sub_float_neg_toRat (a b a' b' : F64)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (ha' : a'.isfinite = true) (hb' : b'.isfinite = true)
    (hra : a'.toRat = (-a.toRat.1, a.toRat.2))
    (hrb : b'.toRat = (-b.toRat.1, b.toRat.2)) :
    (sub_float a' b').isfinite = (sub_float a b).isfinite ∧
    (sub_float a' b').toRat = (-(sub_float a b).toRat.1, (sub_float a b).toRat.2) := by
  rw [sub_float_eq a' b' ha' hb', sub_float_eq a b ha hb, hra, hrb]
  dsimp only
  have hneg : -a.toRat.1 * (b.toRat.2 : Int) - -b.toRat.1 * (a.toRat.2 : Int) =
      -(a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)) := by
    simp only [Int.neg_mul]; omega
  rw [hneg]
  exact round64_neg_toRat _ (a.toRat.2 * b.toRat.2) _ _ (Nat.mul_pos (den_pos a ha) (den_pos b hb))

/-! ## Section 2: Wrap-branch accuracy (`(-pi4o2.1, 0)` Down & `(0, pi4o2.1)` Up) -/

/-- Exact `mod_AbstractFloat x pi4o2.1 = add_float x pi4o2.1` on the negative wrap interval `(-pi4o2.1, 0)`. -/
private theorem mod_down_wrap_eq (x : F64) (hx : x.isfinite = true)
    (hx_neg : x.toRat.1 < 0) (hx_mag : x.magnitude < pi4o2.1.magnitude) :
    mod_AbstractFloat x pi4o2.1 = add_float x pi4o2.1 := by
  have hpi := pi4o2_const
  have hxz : x.iszero = false := by
    cases h : x.iszero
    · rfl
    · exfalso; have := DivisionZero.numerator_of_iszero .f64 x h; omega
  have hxs : x.signbit = true := by
    cases hs : x.signbit
    · exfalso; have := (finite_numerator_sign x hx).1 hs; omega
    · rfl
  have hrem := RemainderSigned.rem_IEEEFloat_units .f64 x pi4o2.1 hx hpi.1 hxz hpi.2.2.2.2.2.2.1
  have hbr := RemainderLoop.mod_branches .f64 x pi4o2.1 hpi.1 hpi.2.2.2.2.2.2.1 hrem.1
  have hdu_lt : RemainderLoop.dyadicUnits x < RemainderLoop.dyadicUnits pi4o2.1 := by
    have hlt_rat : x.toRat.1.natAbs * pi4o2.1.toRat.2 < pi4o2.1.toRat.1.natAbs * x.toRat.2 := by
      have hle := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 x pi4o2.1 hx hpi.1 (Nat.le_of_lt hx_mag)
      by_cases heq : x.toRat.1.natAbs * pi4o2.1.toRat.2 = pi4o2.1.toRat.1.natAbs * x.toRat.2
      · exfalso
        have hxv := RemainderSigned.signed_units_value .f64 x hx
        have hpv := RemainderSigned.signed_units_value .f64 pi4o2.1 hpi.1
        have h1 := congrArg Int.natAbs hxv; have h2 := congrArg Int.natAbs hpv
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1 h2
        have hsm1 : (signedMantissa x.signbit (RemainderLoop.dyadicUnits x)).natAbs = RemainderLoop.dyadicUnits x := by
          cases x.signbit <;> simp [signedMantissa]
        have hsm2 : (signedMantissa pi4o2.1.signbit (RemainderLoop.dyadicUnits pi4o2.1)).natAbs = RemainderLoop.dyadicUnits pi4o2.1 := by
          cases pi4o2.1.signbit <;> simp [signedMantissa]
        rw [hsm1] at h1; rw [hsm2] at h2
        have hdu_eq : RemainderLoop.dyadicUnits x = RemainderLoop.dyadicUnits pi4o2.1 := by
          have hm1 := congrArg (· * pi4o2.1.toRat.2) h1
          have hm2 := congrArg (· * x.toRat.2) h2
          have hL : x.toRat.1.natAbs * 2 ^ (base.float.FTy.f64.fmt.bias + base.float.FTy.f64.fmt.sb - 1) * pi4o2.1.toRat.2 =
              pi4o2.1.toRat.1.natAbs * 2 ^ (base.float.FTy.f64.fmt.bias + base.float.FTy.f64.fmt.sb - 1) * x.toRat.2 := by
            calc _ = (x.toRat.1.natAbs * pi4o2.1.toRat.2) * 2 ^ (base.float.FTy.f64.fmt.bias + base.float.FTy.f64.fmt.sb - 1) := by ac_rfl
              _ = (pi4o2.1.toRat.1.natAbs * x.toRat.2) * 2 ^ (base.float.FTy.f64.fmt.bias + base.float.FTy.f64.fmt.sb - 1) := by rw [heq]
              _ = _ := by ac_rfl
          rw [hL, hm2] at hm1
          have hR : RemainderLoop.dyadicUnits x * x.toRat.2 * pi4o2.1.toRat.2 =
              RemainderLoop.dyadicUnits x * (x.toRat.2 * pi4o2.1.toRat.2) := by ac_rfl
          have hR2 : RemainderLoop.dyadicUnits pi4o2.1 * pi4o2.1.toRat.2 * x.toRat.2 =
              RemainderLoop.dyadicUnits pi4o2.1 * (x.toRat.2 * pi4o2.1.toRat.2) := by ac_rfl
          rw [hR, hR2] at hm1
          exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (den_pos x hx) (den_pos pi4o2.1 hpi.1)) hm1.symm
        have hparts_x : x.magnitude = x.frac + 2 ^ 52 * x.expField := NaNEncoding.magnitude_parts x
        have hfr_lt : x.frac < 2 ^ 52 := Nat.mod_lt _ (by decide : 0 < 2 ^ 52)
        have hpi_du : RemainderLoop.dyadicUnits pi4o2.1 = 7074237752028440 * 2 ^ 1024 := by decide +kernel
        rw [hpi_du] at hdu_eq
        rw [dyadicUnits_f64_eq x] at hdu_eq
        have he_le : x.expField ≤ 1025 := by omega
        by_cases he0 : x.expField = 0
        · rw [if_pos he0] at hdu_eq; omega
        · rw [if_neg he0] at hdu_eq
          by_cases he1025 : x.expField = 1025
          · rw [he1025] at hdu_eq
            have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 1024) hdu_eq
            omega
          · have hlt_e : x.expField < 1025 := by omega
            have h1 : (x.frac + 2 ^ 52) * 2 ^ (x.expField - 1) < 2 ^ 53 * 2 ^ (x.expField - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
            have h2 : 2 ^ 53 * 2 ^ (x.expField - 1) ≤ 2 ^ 52 * 2 ^ 1024 := by
              rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by decide, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
            have h3 : 2 ^ 52 * 2 ^ 1024 < 7074237752028440 * 2 ^ 1024 :=
              Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 1024)
            omega
      · omega
    have hxv := RemainderSigned.signed_units_value .f64 x hx
    have hpv := RemainderSigned.signed_units_value .f64 pi4o2.1 hpi.1
    have h1 := congrArg Int.natAbs hxv; have h2 := congrArg Int.natAbs hpv
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1 h2
    have hsm1 : (signedMantissa x.signbit (RemainderLoop.dyadicUnits x)).natAbs = RemainderLoop.dyadicUnits x := by
      cases x.signbit <;> simp [signedMantissa]
    have hsm2 : (signedMantissa pi4o2.1.signbit (RemainderLoop.dyadicUnits pi4o2.1)).natAbs = RemainderLoop.dyadicUnits pi4o2.1 := by
      cases pi4o2.1.signbit <;> simp [signedMantissa]
    rw [hsm1] at h1; rw [hsm2] at h2
    have hmul := Nat.mul_lt_mul_of_pos_right hlt_rat (Nat.two_pow_pos (base.float.FTy.f64.fmt.bias + base.float.FTy.f64.fmt.sb - 1))
    have a1 : x.toRat.1.natAbs * pi4o2.1.toRat.2 * 2 ^ (base.float.FTy.f64.fmt.bias + base.float.FTy.f64.fmt.sb - 1) =
        RemainderLoop.dyadicUnits x * (x.toRat.2 * pi4o2.1.toRat.2) := by
      calc _ = (x.toRat.1.natAbs * 2 ^ (base.float.FTy.f64.fmt.bias + base.float.FTy.f64.fmt.sb - 1)) * pi4o2.1.toRat.2 := by ac_rfl
        _ = (RemainderLoop.dyadicUnits x * x.toRat.2) * pi4o2.1.toRat.2 := by rw [h1]
        _ = _ := by ac_rfl
    have a2 : pi4o2.1.toRat.1.natAbs * x.toRat.2 * 2 ^ (base.float.FTy.f64.fmt.bias + base.float.FTy.f64.fmt.sb - 1) =
        RemainderLoop.dyadicUnits pi4o2.1 * (x.toRat.2 * pi4o2.1.toRat.2) := by
      calc _ = (pi4o2.1.toRat.1.natAbs * 2 ^ (base.float.FTy.f64.fmt.bias + base.float.FTy.f64.fmt.sb - 1)) * x.toRat.2 := by ac_rfl
        _ = (RemainderLoop.dyadicUnits pi4o2.1 * pi4o2.1.toRat.2) * x.toRat.2 := by rw [h2]
        _ = _ := by ac_rfl
    rw [a1, a2] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hr_eq_x : rem_IEEEFloat x pi4o2.1 = x := by
    let r := rem_IEEEFloat x pi4o2.1
    have hdu : RemainderLoop.dyadicUnits r = RemainderLoop.dyadicUnits x := by
      rw [hrem.2.2, Nat.mod_eq_of_lt hdu_lt]
    have hsgn : r.signbit = x.signbit := hrem.2.1
    have hmag_eq : r.magnitude = x.magnitude := by
      have h_ne (a b : F64) (hdu_eq : RemainderLoop.dyadicUnits a = RemainderLoop.dyadicUnits b)
          (hlt : a.magnitude < b.magnitude) : False := by
        have hpa : a.magnitude = a.frac + 2 ^ 52 * a.expField := NaNEncoding.magnitude_parts a
        have hpb : b.magnitude = b.frac + 2 ^ 52 * b.expField := NaNEncoding.magnitude_parts b
        have haf_lt : a.frac < 2 ^ 52 := Nat.mod_lt _ (by decide : 0 < 2 ^ 52)
        have hbf_lt : b.frac < 2 ^ 52 := Nat.mod_lt _ (by decide : 0 < 2 ^ 52)
        rw [dyadicUnits_f64_eq a, dyadicUnits_f64_eq b] at hdu_eq
        by_cases heq : a.expField = b.expField
        · by_cases ha0 : a.expField = 0
          · rw [if_pos ha0, if_pos (by omega : b.expField = 0)] at hdu_eq; omega
          · rw [if_neg ha0, if_neg (by omega : b.expField ≠ 0), heq] at hdu_eq
            have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hdu_eq; omega
        · have helt : a.expField < b.expField := by omega
          by_cases ha0 : a.expField = 0
          · rw [if_pos ha0, if_neg (by omega : b.expField ≠ 0)] at hdu_eq
            have := Nat.mul_le_mul (show 2 ^ 52 ≤ b.frac + 2 ^ 52 by omega) (Nat.two_pow_pos (b.expField - 1)); omega
          · rw [if_neg ha0, if_neg (by omega : b.expField ≠ 0)] at hdu_eq
            have h1 : (a.frac + 2 ^ 52) * 2 ^ (a.expField - 1) < 2 ^ 53 * 2 ^ (a.expField - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
            have h2 : 2 ^ 53 * 2 ^ (a.expField - 1) ≤ 2 ^ 52 * 2 ^ (b.expField - 1) := by
              rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by decide, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
            have h3 : 2 ^ 52 * 2 ^ (b.expField - 1) ≤ (b.frac + 2 ^ 52) * 2 ^ (b.expField - 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
      by_cases h1 : r.magnitude < x.magnitude
      · exact absurd (h_ne r x hdu h1) id
      · by_cases h2 : x.magnitude < r.magnitude
        · exact absurd (h_ne x r hdu.symm h2) id
        · omega
    have hsplit (v : F64) : v.toBits = (if v.signbit then 2 ^ 63 else 0) + v.magnitude := by
      change v.toBits = (if decide (v.toBits ≥ 2 ^ 63) = true then 2 ^ 63 else 0) + v.toBits % 2 ^ 63
      have hlt : v.toBits < 2 ^ 64 := v.bits.isLt
      by_cases hs : v.toBits ≥ 2 ^ 63 <;> simp only [hs, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add] <;> omega
    change r = x
    rw [← NaNEncoding.ofBits_toBits r, ← NaNEncoding.ofBits_toBits x]
    congr 1; rw [hsplit r, hsplit x, hsgn, hmag_eq]
  rw [hbr, hr_eq_x, hxz, hxs, hpi.2.2.2.2.2.1]
  simp only [Bool.false_eq_true, ite_false, show (true != false) = true by decide, ite_true]

/-- Concrete check at `x = -2^(-51)` (`0xbcc0000000000000`) for `rem2piDown` wrap tie. -/
private theorem rem2piDown_neg_pow51 :
    let x : F64 := Fl.ofBits 0xbcc0000000000000
    rem2piDown x = pi4o2.1 ∧ add_float x pi4o2.1 = pi4o2.1 := by decide +kernel

private theorem b_sub_104_props :
    let b : F64 := Fl.ofBits 0x3cbfffffffffffff
    b.isfinite = true ∧ b.signbit = false ∧
    10 ≤ b.expField ∧ b.expField ≤ 2000 ∧
    decodedScale b = -104 ∧
    b.toRat = (2 ^ 53 - 1, 2 ^ 104) := by decide +kernel

private theorem four_minus_51_props :
    let b : F64 := Fl.ofBits 0x400fffffffffffff
    b.isfinite = true ∧ b.signbit = false ∧
    10 ≤ b.expField ∧ b.expField ≤ 2000 ∧
    decodedScale b = -51 ∧
    b.toRat = (2 ^ 53 - 1, 2 ^ 51) := by decide +kernel

private theorem selectRemWrap' {α : Type} (isNaN isInf inBand keepsInput wraps : Bool)
    (x nan wrapped : α) (reduce : Id α)
    (hn : isNaN = false) (hi : isInf = false)
    (hb : inBand = true) (hk : keepsInput = false) (hw : wraps = true) :
    (Id.run do
      if isNaN then return x
      if isInf then return nan
      if inBand then
        if keepsInput then return x
        else if wraps then return wrapped
      reduce) = wrapped := by
  simp only [hn, hi, hb, hk, hw, Bool.false_eq_true, ite_false, ite_true, Id.run_pure]

/-- Exactness of `r = add_float x pi4o2.1` when `r < 4` on `(-pi4o2.1, 0)`. -/
private theorem wrap_r_exact_of_lt4 (x r : F64)
    (hx : x.isfinite = true) (hr_fin : r.isfinite = true)
    (hx_neg : x.toRat.1 < 0)
    (hx_gt : -7074237752028440 * (x.toRat.2 : Int) < x.toRat.1 * ((2 ^ 50 : Nat) : Int))
    (hr_eq : r = add_float x pi4o2.1)
    (hr4 : r.toRat.1 < 4 * (r.toRat.2 : Int)) :
    r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) =
      (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) := by
  have hpi := pi4o2_const
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
  have hdr : (0 : Int) < (r.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos r hr_fin)
  by_cases hst : 2 * x.toRat.1 * ((2 ^ 50 : Nat) : Int) ≤ -7074237752028440 * (x.toRat.2 : Int)
  · -- Sterbenz: `pi4o2.1 / 2 ≤ -x < pi4o2.1`, so `r = sub_float pi4o2.1 x.neg` is exact!
    have hnx : x.neg.isfinite = true := (DivisionZero.neg_finite .f64 x).trans hx
    have hxr : x.neg.toRat = (-x.toRat.1, x.toRat.2) := RemainderSigned.neg_toRat .f64 x hx
    have hr_sub : r = sub_float pi4o2.1 x.neg := by
      rw [hr_eq, add_float_eq x pi4o2.1 hx hpi.1, sub_float_eq pi4o2.1 x.neg hpi.1 hnx, hxr, RemainderSigned.neg_signbit]
      simp only [Bool.not_not, Int.neg_mul, int_sub_neg, Int.add_comm, Nat.mul_comm, Bool.and_comm]
    have hx_abs_eq : (x.toRat.1.natAbs : Int) = -x.toRat.1 := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hx_neg)
    have hsb := sterbenz_sub_exact pi4o2.1 x.neg hpi.1 hnx
      (Or.inl ⟨by rw [hpi.2.2.1]; decide, by rw [hxr]; dsimp only; omega⟩)
      (by rw [hpi.2.2.1, hxr]; dsimp only; rw [Int.natAbs_neg]
          apply Int.ofNat_le.mp
          change ((x.toRat.1.natAbs * 2 ^ 50 : Nat) : Int) ≤ ((2 * 7074237752028440 * x.toRat.2 : Nat) : Int)
          rw [Int.natCast_mul x.toRat.1.natAbs, Int.natCast_mul (2 * 7074237752028440), Int.natCast_mul 2,
            show ((2 : Nat) : Int) = 2 from rfl, show ((7074237752028440 : Nat) : Int) = 7074237752028440 from rfl,
            hx_abs_eq, Int.neg_mul]; omega)
      (by rw [hpi.2.2.1, hxr]; dsimp only; rw [Int.natAbs_neg]
          apply Int.ofNat_le.mp
          change ((7074237752028440 * x.toRat.2 : Nat) : Int) ≤ ((2 * x.toRat.1.natAbs * 2 ^ 50 : Nat) : Int)
          rw [Int.natCast_mul 7074237752028440, Int.natCast_mul (2 * x.toRat.1.natAbs), Int.natCast_mul 2,
            show ((2 : Nat) : Int) = 2 from rfl, show ((7074237752028440 : Nat) : Int) = 7074237752028440 from rfl,
            hx_abs_eq, Int.mul_neg, Int.neg_mul]; omega)
    rw [← hr_sub, hpi.2.2.1, hxr] at hsb; dsimp only at hsb
    have h2 := hsb.2
    simp only [Int.neg_mul, int_sub_neg, Int.natCast_mul] at h2 ⊢
    have s1 : r.toRat.1 * (((2 ^ 50 : Nat) : Int) * (x.toRat.2 : Int)) = r.toRat.1 * ((x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int)) := by ac_rfl
    have s2 : 7074237752028440 * (x.toRat.2 : Int) + x.toRat.1 * ((2 ^ 50 : Nat) : Int) =
        x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int) := Int.add_comm _ _
    rw [s1, s2] at h2; exact h2
  · -- `-pi4o2.1 / 2 < x < 0` and `r < 4` -> `x ≤ -2` (`decodedScale x ≥ -51`) and `x + pi4o2.1 < 4` -> `add_exact_on_grid x pi4o2.1 (-51)`!
    have hsum_lt4 : x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int) < 4 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) := by
      by_cases hlt : x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int) < 4 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)
      · exact hlt
      · exfalso
        -- If `x + pi4o2.1 ≥ 4`, then `r ≥ 4` (contradicting `hr4`)!
        have hge4 : 4 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) ≤ x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int) := by omega
        have hrr : r = Fl.roundRat (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) := by
          rw [hr_eq, add_float_eq x pi4o2.1 hx hpi.1, hpi.2.2.1]
        -- `r < 4` => by `no_f64_between_cell_pos_lt (2^53 - 1) 51`, `r ≤ 4 - 2^(-51)`!
        -- And `round64_err_int` at `e = 3` gives `|r - (x + pi4o2.1)| ≤ 2^(-51)`, so `x + pi4o2.1 = 4` (contradicts `round64_dyadic_exact`) or `x + pi4o2.1 > 4` (contradicts `|r - (x + pi4o2.1)| ≤ 2^(-51)`!)!
        have hr_le_prev := no_f64_between_cell_pos_lt (2 ^ 53 - 1) 51 (by decide) (by decide) (by decide) r hr_fin (by
          rw [show 2 ^ 53 - 1 + 1 = 2 ^ 53 by decide]
          have : ((2 ^ 53 : Nat) : Int) = 4 * ((2 ^ 51 : Nat) : Int) := by decide
          rw [this]; have := Int.mul_lt_mul_of_pos_right hr4 (by decide : (0 : Int) < ((2 ^ 51 : Nat) : Int))
          have a1 : 4 * (r.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int) = 4 * ((2 ^ 51 : Nat) : Int) * (r.toRat.2 : Int) := by ac_rfl
          rw [a1] at this; exact this)
        by_cases heq4 : x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int) = 4 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)
        · have hex4 := round64_dyadic_exact (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int))
            (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) false 4 0 (Nat.mul_pos (den_pos x hx) (by decide))
            (by decide) (by decide) (by decide) (by
              simp only [Int.neg_zero, Int.toNat_zero, Nat.pow_zero, Int.natCast_one, Int.mul_one, signedMantissa, Bool.false_eq_true, ite_false]
              exact heq4)
          rw [← hrr, heq4] at hex4
          have h1 : r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) = 4 * (r.toRat.2 : Int) * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) := by
            rw [hex4.2]; exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
          have heq_r4 := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (by decide : 0 < 2 ^ 50)))) h1
          exact Int.ne_of_lt hr4 heq_r4
        · have hgt4 : 4 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) < x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int) := int_lt_of_le_of_ne hge4 (Ne.symm heq4)
          have herr3 := round64_err_int (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int))
            (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) 3 (Nat.mul_pos (den_pos x hx) (by decide)) (by decide) (by decide)
            (by
              simp only [show (-(3 : Int)).toNat = 0 by decide, show (3 : Int).toNat = 3 by decide, Nat.pow_zero, Nat.mul_one]
              have hc : (7074237752028440 : Nat) < 2 ^ 50 * 8 := by decide
              have := Nat.mul_lt_mul_of_pos_left hc (den_pos x hx)
              have hN : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)).natAbs < 7074237752028440 * x.toRat.2 := by omega
              have s1 : x.toRat.2 * (2 ^ 50 * 8) = x.toRat.2 * 2 ^ 50 * 2 ^ 3 := by rw [show (8 : Nat) = 2 ^ 3 by decide]; ac_rfl
              rw [s1] at this; omega)
          rw [← hrr] at herr3
          have he := herr3.2
          simp only [show (54 - (3 : Int)).toNat = 51 by decide, show ((3 : Int) - 54).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at he
          have heI := Int.ofNat_le.mpr he
          rw [Int.natCast_mul _ (2 ^ 51), Int.natCast_mul (x.toRat.2 * 2 ^ 50) r.toRat.2] at heI
          have h1 := Int.mul_lt_mul_of_pos_right hgt4 (Int.mul_pos hdr (by decide : (0 : Int) < ((2 ^ 51 : Nat) : Int)))
          have h2 := Int.mul_le_mul_of_nonneg_right hr_le_prev (Int.natCast_nonneg (x.toRat.2 * 2 ^ 50))
          have h3 : ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) -
              r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * ((2 ^ 51 : Nat) : Int) ≤
              ((x.toRat.2 * 2 ^ 50 : Nat) : Int) * (r.toRat.2 : Int) := by
            have ha : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) -
                r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) ≤
                ((r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) -
                (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int)).natAbs : Int) := by omega
            exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ha (by decide : (0 : Int) ≤ ((2 ^ 51 : Nat) : Int))) heI
          rw [Int.sub_mul] at h3
          have s1 : r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int) =
              r.toRat.1 * ((2 ^ 51 : Nat) : Int) * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) := by ac_rfl
          have s2 : 4 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) * ((r.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int)) =
              ((2 ^ 53 : Nat) : Int) * (r.toRat.2 : Int) * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) := by
            rw [show ((2 ^ 53 : Nat) : Int) = 4 * ((2 ^ 51 : Nat) : Int) by decide]; ac_rfl
          have s3 : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((r.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int)) =
              (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int) := by ac_rfl
          have s4 : ((x.toRat.2 * 2 ^ 50 : Nat) : Int) * (r.toRat.2 : Int) = (r.toRat.2 : Int) * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) :=
            Int.mul_comm _ _
          have s5 : ((2 ^ 53 : Nat) : Int) = ((2 ^ 53 - 1 : Nat) : Int) + 1 := by decide
          rw [s2, s3] at h1; rw [s1, s4] at h3; rw [s5, Int.add_mul, Int.one_mul, Int.add_mul] at h1; omega
    have hx_le_m2 : x.toRat.1 ≤ -2 * (x.toRat.2 : Int) := by
      have hc : 6 * ((2 ^ 50 : Nat) : Int) < 7074237752028440 := by decide
      have := Int.mul_lt_mul_of_pos_right hc hdx
      rw [Int.natCast_mul] at hsum_lt4
      have h1 : x.toRat.1 * ((2 ^ 50 : Nat) : Int) < -2 * (x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) := by
        have s1 : -2 * (x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) = 4 * ((x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int)) - 6 * ((2 ^ 50 : Nat) : Int) * (x.toRat.2 : Int) := by
          rw [show (-2 : Int) = 4 - 6 by decide, Int.sub_mul, Int.sub_mul]
          exact sub_eq_sub
            ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (b * c)) _ _ _)
            ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _)
        rw [s1]; omega
      have := (Int.mul_lt_mul_right (by decide : (0 : Int) < ((2 ^ 50 : Nat) : Int))).mp h1
      omega
    have hx_exp : 1024 ≤ x.expField := by
      by_cases h : 1024 ≤ x.expField; · exact h
      · exfalso
        have hu := finite_scale_upper x hx
        have hsc : decodedScale x ≤ -52 := by
          unfold decodedScale; change (if x.expField = 0 then 1 else (x.expField : Int)) - 1023 - 52 ≤ -52; split <;> omega
        have h1 := Int.toNat_sub_toNat_neg (decodedScale x)
        have hexp : 53 + (decodedScale x).toNat + 0 ≤ 1 + (-decodedScale x).toNat := by omega
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have h2 : x.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale x).toNat) ≤ x.toRat.2 * 2 * 2 ^ (-decodedScale x).toNat := by
          rw [← Nat.pow_add, Nat.mul_assoc, show (2 : Nat) = 2 ^ 1 by decide, ← Nat.pow_add]
          exact Nat.mul_le_mul_left _ (by simpa using hpow)
        have hlt2 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hu h2)
        omega
    have hx_sc : -51 ≤ decodedScale x := by
      unfold decodedScale; change -51 ≤ (if x.expField = 0 then 1 else (x.expField : Int)) - 1023 - 52; split <;> omega
    have hag := add_exact_on_grid x pi4o2.1 (-51) hx hpi.1 (by decide) (by decide) hx_sc (by rw [hpi.2.2.2.2.2.2.2.1]; decide)
      (by
        rw [hpi.2.2.1]; dsimp only
        simp only [show (-(-51 : Int)).toNat = 51 by decide, show (-51 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one]
        have h1 : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)).natAbs < 4 * (x.toRat.2 * 2 ^ 50) := by omega
        have := Nat.mul_lt_mul_of_pos_right h1 (by decide : 0 < 2 ^ 51)
        have hR : 4 * (x.toRat.2 * 2 ^ 50) * 2 ^ 51 = x.toRat.2 * 2 ^ 50 * 2 ^ 53 := by
          calc 4 * (x.toRat.2 * 2 ^ 50) * 2 ^ 51 = x.toRat.2 * 2 ^ 50 * (4 * 2 ^ 51) := by ac_rfl
            _ = _ := by rw [show (4 : Nat) * 2 ^ 51 = 2 ^ 53 by decide]
        rw [hR] at this; exact this)
    rw [← hr_eq, hpi.2.2.1] at hag; dsimp only at hag; exact hag.2

/-- Wrap W1 accuracy (`r < 4` on `(-pi4o2.1, 0)`). -/
private theorem wrap_W1_accuracy (x r s y : F64)
    (hx : x.isfinite = true) (hr_fin : r.isfinite = true)
    (hs_fin : s.isfinite = true) (hy_fin : y.isfinite = true)
    (hr_pos_le : 0 < r.toRat.1 ∧ r.toRat.1 * ((2 ^ 50 : Nat) : Int) ≤ 7074237752028440 * (r.toRat.2 : Int))
    (hr4 : r.toRat.1 < 4 * (r.toRat.2 : Int))
    (hr_exact : r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) =
      (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int))
    (hy_rs : y = add_float r s)
    (hadd_err : ((r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) *
        ((x.toRat.2 * (zero_float .f64).toRat.2 * pi4o2.1.toRat.2 * pi4o2.2.toRat.2 : Nat) : Int) -
      ((x.toRat.1 * ((zero_float .f64).toRat.2 : Int) + (zero_float .f64).toRat.1 * (x.toRat.2 : Int)) *
          ((pi4o2.1.toRat.2 * pi4o2.2.toRat.2 : Nat) : Int) +
        (pi4o2.1.toRat.1 * (pi4o2.2.toRat.2 : Int) + pi4o2.2.toRat.1 * (pi4o2.1.toRat.2 : Int)) *
          ((x.toRat.2 * (zero_float .f64).toRat.2 : Nat) : Int)) *
        ((r.toRat.2 * s.toRat.2 : Nat) : Int)).natAbs * 2 ^ 88 ≤
      r.toRat.2 * s.toRat.2 * x.toRat.2 * (zero_float .f64).toRat.2 * pi4o2.1.toRat.2 * pi4o2.2.toRat.2) :
    NoWorseErr x y r (-1) := by
  have hpi := pi4o2_const
  have hz0 := zero_const
  have hdr : (0 : Int) < (r.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos r hr_fin)
  have hr_le_prev := no_f64_between_cell_pos_lt (2 ^ 53 - 1) 51 (by decide) (by decide) (by decide) r hr_fin (by
    rw [show 2 ^ 53 - 1 + 1 = 2 ^ 53 by decide]
    have : ((2 ^ 53 : Nat) : Int) = 4 * ((2 ^ 51 : Nat) : Int) := by decide
    rw [this]; have := Int.mul_lt_mul_of_pos_right hr4 (by decide : (0 : Int) < ((2 ^ 51 : Nat) : Int))
    have a1 : 4 * (r.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int) = 4 * ((2 ^ 51 : Nat) : Int) * (r.toRat.2 : Int) := by ac_rfl
    rw [a1] at this; exact this)
  -- Bound `|(r + s) - (x + pi4o2.1 + pi4o2.2)| ≤ 2^(-88)` -> `|(r + s) - (x + 2π)| ≤ 2^(-87)` and `|r + s| < 4`!
  let Nrs : Int := r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)
  let Drs : Nat := r.toRat.2 * s.toRat.2
  have hDrs_pos : 0 < Drs := Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin)
  have hadd_s : (Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
      ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
        4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)).natAbs * 2 ^ 88 ≤
      Drs * x.toRat.2 * 2 ^ 50 * 2 ^ 104 := by
    have h : (Nrs * ((x.toRat.2 * (zero_float .f64).toRat.2 * pi4o2.1.toRat.2 * pi4o2.2.toRat.2 : Nat) : Int) -
        ((x.toRat.1 * ((zero_float .f64).toRat.2 : Int) + (zero_float .f64).toRat.1 * (x.toRat.2 : Int)) *
            ((pi4o2.1.toRat.2 * pi4o2.2.toRat.2 : Nat) : Int) +
          (pi4o2.1.toRat.1 * (pi4o2.2.toRat.2 : Int) + pi4o2.2.toRat.1 * (pi4o2.1.toRat.2 : Int)) *
            ((x.toRat.2 * (zero_float .f64).toRat.2 : Nat) : Int)) * (Drs : Int)).natAbs * 2 ^ 88 ≤
        r.toRat.2 * s.toRat.2 * x.toRat.2 * (zero_float .f64).toRat.2 * pi4o2.1.toRat.2 * pi4o2.2.toRat.2 := hadd_err
    rw [hz0.2.1, hpi.2.2.1, hpi.2.2.2.1] at h; dsimp only at h
    simp only [Int.zero_mul, Int.add_zero] at h
    have hfac_aux : ∀ (nrs drs xn xd z c1 c2 p50 p104 : Int),
        nrs * (xd * z * p50 * p104) -
          (xn * z * (p50 * p104) + (c1 * p104 + c2 * p50) * (xd * z)) * drs =
        (nrs * (xd * p50 * p104) - ((xn * p50 + c1 * xd) * p104 + c2 * (xd * p50)) * drs) * z := by
      intro nrs drs xn xd z c1 c2 p50 p104
      simp only [Int.sub_mul, Int.add_mul]
      have s1 : nrs * (xd * z * p50 * p104) = nrs * (xd * p50 * p104) * z := by ac_rfl
      have s2 : xn * z * (p50 * p104) * drs = xn * p50 * p104 * drs * z := by ac_rfl
      have s3 : c1 * p104 * (xd * z) * drs = c1 * xd * p104 * drs * z := by ac_rfl
      have s4 : c2 * p50 * (xd * z) * drs = c2 * (xd * p50) * drs * z := by ac_rfl
      rw [s1, s2, s3, s4]; omega
    have hfacL : Nrs * ((x.toRat.2 * (zero_float .f64).toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
        (x.toRat.1 * ((zero_float .f64).toRat.2 : Int) * ((2 ^ 50 * 2 ^ 104 : Nat) : Int) +
          (7074237752028440 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * ((2 ^ 50 : Nat) : Int)) *
            ((x.toRat.2 * (zero_float .f64).toRat.2 : Nat) : Int)) * (Drs : Int) =
        (Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
          ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
            4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)) *
        ((zero_float .f64).toRat.2 : Int) := by
      simp only [Int.natCast_mul]
      exact hfac_aux Nrs (Drs : Int) x.toRat.1 (x.toRat.2 : Int) ((zero_float .f64).toRat.2 : Int)
        7074237752028440 4967757600021511 ((2 ^ 50 : Nat) : Int) ((2 ^ 104 : Nat) : Int)
    have hL : (Nrs * ((x.toRat.2 * (zero_float .f64).toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
        (x.toRat.1 * ((zero_float .f64).toRat.2 : Int) * ((2 ^ 50 * 2 ^ 104 : Nat) : Int) +
          (7074237752028440 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * ((2 ^ 50 : Nat) : Int)) *
            ((x.toRat.2 * (zero_float .f64).toRat.2 : Nat) : Int)) * (Drs : Int)).natAbs * 2 ^ 88 =
        (Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
          ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
            4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)).natAbs * 2 ^ 88 *
        (zero_float .f64).toRat.2 := by
      rw [hfacL, Int.natAbs_mul, Int.natAbs_natCast]; ac_rfl
    have hR : r.toRat.2 * s.toRat.2 * x.toRat.2 * (zero_float .f64).toRat.2 * 2 ^ 50 * 2 ^ 104 =
        (Drs * x.toRat.2 * 2 ^ 50 * 2 ^ 104) * (zero_float .f64).toRat.2 := by dsimp only [Drs]; ac_rfl
    rw [hL, hR] at h
    exact Nat.le_of_mul_le_mul_right h hz0.2.2
  have hNrs_lt4 : Nrs.natAbs < Drs * 2 ^ 2 := by
    -- `x + pi4o2.1 = r ≤ 4 - 2^(-51)`, `pi4o2.2 < 2^(-51) - 2^(-53)`, err `≤ 2^(-88)` -> `0 < Nrs / Drs < 4`!
    have haddI := Int.ofNat_le.mpr hadd_s
    rw [Int.natCast_mul _ (2 ^ 88), Int.natCast_mul (Drs * x.toRat.2 * 2 ^ 50),
      Int.natCast_mul (Drs * x.toRat.2), Int.natCast_mul Drs] at haddI
    -- Substitute `x + pi4o2.1 = r` via `hr_exact`!
    have hsub_r : ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
          4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (r.toRat.2 : Int) =
        (r.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (r.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) := by
      rw [Int.add_mul ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int)),
        Int.add_mul (r.toRat.1 * ((2 ^ 104 : Nat) : Int))]
      have s1 : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) * (r.toRat.2 : Int) =
          ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) := by ac_rfl
      rw [s1, ← hr_exact]
      exact add_eq_add (by ac_rfl) (by ac_rfl)
    -- `0 < r + pi4o2.2 ≤ 4 - 2^(-51) + 4967757600021511 / 2^104` -> `|Nrs| < 4 * Drs`!
    have hr_s_hi : (r.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (r.toRat.2 : Int)) <
        (4 * ((2 ^ 104 : Nat) : Int) - ((2 ^ 16 : Nat) : Int)) * (r.toRat.2 : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hr_le_prev (by decide : (0 : Int) ≤ ((2 ^ 53 : Nat) : Int))
      have hc : ((2 ^ 53 - 1 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) + 4967757600021511 < 4 * ((2 ^ 104 : Nat) : Int) - ((2 ^ 16 : Nat) : Int) := by decide
      have h2 := Int.mul_lt_mul_of_pos_right hc hdr
      have hp : ((2 ^ 51 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) = ((2 ^ 104 : Nat) : Int) := by decide
      rw [Int.mul_assoc, hp] at h1; rw [Int.add_mul] at h2
      have s1 : ((2 ^ 53 - 1 : Nat) : Int) * (r.toRat.2 : Int) * ((2 ^ 53 : Nat) : Int) =
          ((2 ^ 53 - 1 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) * (r.toRat.2 : Int) := by ac_rfl
      rw [s1] at h1; omega
    have hr_s_lo : ((2 ^ 16 : Nat) : Int) * (r.toRat.2 : Int) <
        (r.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (r.toRat.2 : Int)) := by
      have h1 : 0 < r.toRat.1 * ((2 ^ 104 : Nat) : Int) := Int.mul_pos hr_pos_le.1 (by decide)
      have hc : ((2 ^ 16 : Nat) : Int) < 4967757600021511 := by decide
      have := Int.mul_lt_mul_of_pos_right hc hdr; omega
    have htot_hi : Nrs < 4 * (Drs : Int) := by
      apply (Int.mul_lt_mul_right (Int.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos (den_pos r hr_fin) (Nat.mul_pos (den_pos x hx) (by decide : 0 < 2 ^ 50))) (by decide : 0 < 2 ^ 104 * 2 ^ 88)))).mp
      have h1 := Int.mul_le_mul_of_nonneg_right haddI (Int.le_of_lt hdr)
      have h2 := Int.mul_lt_mul_of_pos_right hr_s_hi (Int.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos (den_pos x hx) (by decide : 0 < 2 ^ 50)) (Nat.mul_pos hDrs_pos (by decide : 0 < 2 ^ 88))))
      have hdiff : (Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
          ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
            4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)) * ((2 ^ 88 : Nat) : Int) * (r.toRat.2 : Int) ≤
          (Drs : Int) * (x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * (r.toRat.2 : Int) := by
        have ha : Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
            ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int) ≤
            ((Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
            ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)).natAbs : Int) := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right ha (by decide)) (Int.le_of_lt hdr)) h1
      rw [Int.sub_mul, Int.sub_mul] at hdiff
      have hsub' : ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
          4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int) * ((2 ^ 88 : Nat) : Int) * (r.toRat.2 : Int) =
          (r.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (r.toRat.2 : Int)) *
            ((x.toRat.2 * 2 ^ 50 * (Drs * 2 ^ 88) : Nat) : Int) := by
        calc _ = (((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (r.toRat.2 : Int)) * ((Drs : Int) * ((2 ^ 88 : Nat) : Int)) := by ac_rfl
          _ = _ := by rw [hsub_r]; simp only [Int.natCast_mul]; ac_rfl
      rw [hsub'] at hdiff
      have hc16 : ((2 ^ 104 : Nat) : Int) = ((2 ^ 16 : Nat) : Int) * ((2 ^ 88 : Nat) : Int) := by decide
      have s1 : Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) * ((2 ^ 88 : Nat) : Int) * (r.toRat.2 : Int) =
          Nrs * ((r.toRat.2 * (x.toRat.2 * 2 ^ 50) * (2 ^ 104 * 2 ^ 88) : Nat) : Int) := by simp only [Int.natCast_mul]; ac_rfl
      have s2 : (4 * ((2 ^ 104 : Nat) : Int) - ((2 ^ 16 : Nat) : Int)) * (r.toRat.2 : Int) *
          ((x.toRat.2 * 2 ^ 50 * (Drs * 2 ^ 88) : Nat) : Int) =
          4 * (Drs : Int) * ((r.toRat.2 * (x.toRat.2 * 2 ^ 50) * (2 ^ 104 * 2 ^ 88) : Nat) : Int) -
          (Drs : Int) * (x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * (r.toRat.2 : Int) := by
        rw [Int.sub_mul, Int.sub_mul]; simp only [Int.natCast_mul]; congr 1
        · ac_rfl
        · rw [hc16]; ac_rfl
      rw [s1] at hdiff; rw [s2] at h2; omega
    have htot_lo : 0 < Nrs := by
      apply (Int.mul_lt_mul_right (Int.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos (den_pos r hr_fin) (Nat.mul_pos (den_pos x hx) (by decide : 0 < 2 ^ 50))) (by decide : 0 < 2 ^ 104 * 2 ^ 88)))).mp
      rw [Int.zero_mul]
      have h1 := Int.mul_le_mul_of_nonneg_right haddI (Int.le_of_lt hdr)
      have h2 := Int.mul_lt_mul_of_pos_right hr_s_lo (Int.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos (den_pos x hx) (by decide : 0 < 2 ^ 50)) (Nat.mul_pos hDrs_pos (by decide : 0 < 2 ^ 88))))
      have hdiff : (((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
            4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int) -
          Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int)) * ((2 ^ 88 : Nat) : Int) * (r.toRat.2 : Int) ≤
          (Drs : Int) * (x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * (r.toRat.2 : Int) := by
        have ha : ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int) -
            Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) ≤
            ((Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
            ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)).natAbs : Int) := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right ha (by decide)) (Int.le_of_lt hdr)) h1
      rw [Int.sub_mul, Int.sub_mul] at hdiff
      have hsub' : ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
          4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int) * ((2 ^ 88 : Nat) : Int) * (r.toRat.2 : Int) =
          (r.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (r.toRat.2 : Int)) *
            ((x.toRat.2 * 2 ^ 50 * (Drs * 2 ^ 88) : Nat) : Int) := by
        calc _ = (((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (r.toRat.2 : Int)) * ((Drs : Int) * ((2 ^ 88 : Nat) : Int)) := by ac_rfl
          _ = _ := by rw [hsub_r]; simp only [Int.natCast_mul]; ac_rfl
      rw [hsub'] at hdiff
      have hc16 : ((2 ^ 104 : Nat) : Int) = ((2 ^ 16 : Nat) : Int) * ((2 ^ 88 : Nat) : Int) := by decide
      have s1 : Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) * ((2 ^ 88 : Nat) : Int) * (r.toRat.2 : Int) =
          Nrs * ((r.toRat.2 * (x.toRat.2 * 2 ^ 50) * (2 ^ 104 * 2 ^ 88) : Nat) : Int) := by simp only [Int.natCast_mul]; ac_rfl
      have s2 : ((2 ^ 16 : Nat) : Int) * (r.toRat.2 : Int) * ((x.toRat.2 * 2 ^ 50 * (Drs * 2 ^ 88) : Nat) : Int) =
          (Drs : Int) * (x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * (r.toRat.2 : Int) := by
        simp only [Int.natCast_mul]; rw [hc16]; ac_rfl
      rw [s1] at hdiff; rw [s2] at h2; omega
    omega
  -- Now `Nrs / Drs` approximates `x + 2π` within `2^(-87)`, and `|y - Nrs/Drs| ≤ 2^(-52)` -> `|y - r_ex| ≤ 2^(-52) + 2^(-87)`!
  -- Meanwhile `r = x + pi4o2.1`, so `|r - r_ex| = 2π - pi4o2.1 ≥ epsLoNat / 2^piCertBits > 2^(-52) + 2^(-87)`!
  have hNrs_pi :
      (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi (-1) * (x.toRat.2 : Int)) * (Drs : Int) -
        Nrs * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
        ((Drs * x.toRat.2 * 2 ^ (piCertBits - 87) : Nat) : Int) ∧
      Nrs * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo (-1) * (x.toRat.2 : Int)) * (Drs : Int) ≤
        ((Drs * x.toRat.2 * 2 ^ (piCertBits - 87) : Nat) : Int) := by
    have hp4_lo : twoPiLo - ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int) ≤
        ((2 ^ (piCertBits - 103) : Nat) : Int) := by decide +kernel
    have hp4_hi : ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int) - twoPiHi ≤
        ((2 ^ (piCertBits - 103) : Nat) : Int) := by decide +kernel
    have haddI := Int.ofNat_le.mpr hadd_s
    rw [Int.natCast_mul _ (2 ^ 88), Int.natCast_mul (Drs * x.toRat.2 * 2 ^ 50),
      Int.natCast_mul (Drs * x.toRat.2), Int.natCast_mul Drs] at haddI
    have hscale : (Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
        ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
          4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)).natAbs *
        ((2 ^ (piCertBits - 154) : Nat) : Int) ≤
        (Drs : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - 88) : Nat) : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_right haddI (Int.natCast_nonneg (2 ^ (piCertBits - 154)))
      have hR : (Drs : Int) * (x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int) =
          ((Drs : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - 88) : Nat) : Int)) * ((2 ^ 88 : Nat) : Int) := by
        have hp := pow_50_104_88
        calc _ = (Drs : Int) * (x.toRat.2 : Int) * (((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int)) :=
              (fun a b c d e : Int => by ac_rfl : ∀ a b c d e : Int, a * b * c * d * e = a * b * (c * d * e)) _ _ _ _ _
          _ = _ := by rw [hp]; exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = a * b * c * d) _ _ _ _
      have hL : ((Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
            ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)).natAbs : Int) *
            ((2 ^ 88 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int) =
          (((Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
            ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)).natAbs : Int) *
            ((2 ^ (piCertBits - 154) : Nat) : Int)) * ((2 ^ 88 : Nat) : Int) :=
        (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
      rw [hL, hR] at hm
      exact (Int.mul_le_mul_right (by decide : (0 : Int) < ((2 ^ 88 : Nat) : Int))).mp hm
    have hid_s : (Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
        ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
          4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)) * ((2 ^ (piCertBits - 154) : Nat) : Int) =
        Nrs * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) +
          ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int) * (x.toRat.2 : Int)) * (Drs : Int) := by
      have hp1 := pow_154_piCert
      have hp2 := pow_50_154_104
      have hp3 := pow_104_154
      simp only [Int.sub_mul, Int.add_mul, Int.natCast_mul, Int.natCast_add,
        show ((7074237752028440 : Nat) : Int) = 7074237752028440 from rfl,
        show ((4967757600021511 : Nat) : Int) = 4967757600021511 from rfl]
      have s1 : Nrs * ((x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int)) * ((2 ^ (piCertBits - 154) : Nat) : Int) =
          Nrs * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) := by
        calc _ = Nrs * (x.toRat.2 : Int) * (((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int)) :=
              (fun a b c d e : Int => by ac_rfl : ∀ a b c d e : Int, a * (b * c * d) * e = a * b * (c * d * e)) _ _ _ _ _
          _ = _ := by rw [hp1]; exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (b * c)) _ _ _
      have s2 : x.toRat.1 * ((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * (Drs : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int) =
          x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) * (Drs : Int) := by
        calc _ = x.toRat.1 * (((2 ^ 50 : Nat) : Int) * ((2 ^ 104 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int)) * (Drs : Int) :=
              (fun a b c d e : Int => by ac_rfl : ∀ a b c d e : Int, a * b * c * d * e = a * (b * c * e) * d) _ _ _ _ _
          _ = _ := by rw [hp1]
      have s3 : 7074237752028440 * (x.toRat.2 : Int) * ((2 ^ 104 : Nat) : Int) * (Drs : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int) =
          7074237752028440 * ((2 ^ 54 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int) * (x.toRat.2 : Int) * (Drs : Int) := by
        calc _ = 7074237752028440 * (x.toRat.2 : Int) * (Drs : Int) * (((2 ^ 104 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int)) :=
              (fun a b c d e : Int => by ac_rfl : ∀ a b c d e : Int, a * b * c * d * e = a * b * d * (c * e)) _ _ _ _ _
          _ = _ := by rw [hp3]; exact (fun a b c d e : Int => by ac_rfl : ∀ a b c d e : Int, a * b * c * (d * e) = a * d * e * b * c) _ _ _ _ _
      have s4 : 4967757600021511 * ((x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int)) * (Drs : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int) =
          4967757600021511 * ((2 ^ (piCertBits - 104) : Nat) : Int) * (x.toRat.2 : Int) * (Drs : Int) := by
        calc _ = 4967757600021511 * (x.toRat.2 : Int) * (Drs : Int) * (((2 ^ 50 : Nat) : Int) * ((2 ^ (piCertBits - 154) : Nat) : Int)) :=
              (fun a b c d e : Int => by ac_rfl : ∀ a b c d e : Int, a * (b * c) * d * e = a * b * d * (c * e)) _ _ _ _ _
          _ = _ := by rw [hp2]; exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = a * d * b * c) _ _ _ _
      rw [s1, s2, s3, s4]; omega
    have htpLo : twoPiProdLo (-1) = -twoPiHi := by unfold twoPiProdLo; decide +kernel
    have htpHi : twoPiProdHi (-1) = -twoPiLo := by unfold twoPiProdHi; decide +kernel
    have hbud : ((2 ^ (piCertBits - 88) : Nat) : Int) + ((2 ^ (piCertBits - 103) : Nat) : Int) ≤ ((2 ^ (piCertBits - 87) : Nat) : Int) := by decide +kernel
    have hDx : (0 : Int) ≤ (Drs : Int) * (x.toRat.2 : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hbud_m := Int.mul_le_mul_of_nonneg_left hbud hDx
    rw [Int.mul_add] at hbud_m
    constructor
    · rw [htpHi, Int.neg_mul, int_sub_neg]
      have h1 : -((Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
          ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
            4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)) * ((2 ^ (piCertBits - 154) : Nat) : Int)) ≤
          (Drs : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - 88) : Nat) : Int) := by
        have ha : -(Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
            ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)) ≤
            ((Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
            ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)).natAbs : Int) := by omega
        rw [← Int.neg_mul]; exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg _)) hscale
      rw [hid_s] at h1
      have h2 := Int.mul_le_mul_of_nonneg_left hp4_lo hDx
      rw [Int.mul_sub] at h2
      simp only [Int.add_mul, Int.natCast_mul] at h1 h2 hbud_m ⊢
      have a1 : (Drs : Int) * (x.toRat.2 : Int) * (((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int)) =
          ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int) * (x.toRat.2 : Int) * (Drs : Int) :=
        (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = c * d * b * a) _ _ _ _
      have a2 : (Drs : Int) * (x.toRat.2 : Int) * twoPiLo = twoPiLo * (x.toRat.2 : Int) * (Drs : Int) :=
        (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = c * b * a) _ _ _
      rw [a1, a2] at h2; omega
    · rw [htpLo, Int.neg_mul, int_sub_neg]
      have h1 : (Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
          ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
            4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)) * ((2 ^ (piCertBits - 154) : Nat) : Int) ≤
          (Drs : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - 88) : Nat) : Int) := by
        have ha : (Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
            ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)) ≤
            ((Nrs * ((x.toRat.2 * 2 ^ 50 * 2 ^ 104 : Nat) : Int) -
            ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) +
              4967757600021511 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * (Drs : Int)).natAbs : Int) := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg _)) hscale
      rw [hid_s] at h1
      have h2 := Int.mul_le_mul_of_nonneg_left hp4_hi hDx
      rw [Int.mul_sub] at h2
      simp only [Int.add_mul, Int.natCast_mul] at h1 h2 hbud_m ⊢
      have a1 : (Drs : Int) * (x.toRat.2 : Int) * (((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int)) =
          ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int) * (x.toRat.2 : Int) * (Drs : Int) :=
        (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = c * d * b * a) _ _ _ _
      have a2 : (Drs : Int) * (x.toRat.2 : Int) * twoPiHi = twoPiHi * (x.toRat.2 : Int) * (Drs : Int) :=
        (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = c * b * a) _ _ _
      rw [a1, a2] at h2; omega
  have hy_rr : y = Fl.roundRat Nrs Drs (r.signbit && s.signbit) := by
    rw [hy_rs]; exact add_float_eq r s hr_fin hs_fin
  have hq_gap_m1 : twoPiProdHi (-1) - twoPiProdLo (-1) ≤ ((2 ^ (piCertBits - 190) : Nat) : Int) := by
    unfold twoPiProdHi twoPiProdLo; decide +kernel
  have hy_bd := round_y_err_bound x (-1) Nrs Drs (r.signbit && s.signbit) 2 87 hx hDrs_pos (by decide) (by decide) (by decide) hq_gap_m1 hNrs_lt4 hNrs_pi.1 hNrs_pi.2
  rw [← hy_rr] at hy_bd
  apply dist_lt_of_y_le_z_gt x y r (-1)
    (2 ^ (piCertBits + 2 - 54) + 2 ^ (piCertBits - 87) + 2 ^ (piCertBits - 190)) epsLoNat hx hy_fin hr_fin
    (by decide +kernel) hy_bd.2
  intro rv hrv1 hrv2
  -- `r = x + pi4o2.1`, while `rv ≥ x + twoPiLo`, so `rv - r ≥ (twoPiLo - pi4o2.1) = epsLoNat`!
  have htpHi : twoPiProdHi (-1) = -twoPiLo := by unfold twoPiProdHi; decide +kernel
  rw [htpHi, Int.neg_mul, int_sub_neg] at hrv1
  have heps := eps_d_pos.2.2.2.2.2.2.1
  have hpi4_eq : (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) = 7074237752028440 * ((2 ^ (piCertBits - 50) : Nat) : Int) := P4_eq_7074.symm
  have hr_1232 : r.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
      (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) + 7074237752028440 * ((2 ^ (piCertBits - 50) : Nat) : Int) * (x.toRat.2 : Int)) * (r.toRat.2 : Int) := by
    have hm := congrArg (fun v => v * ((2 ^ (piCertBits - 50) : Nat) : Int)) hr_exact
    have hp := pow_50_piCert
    have hL : r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int) =
        r.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
      rw [Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2]
      calc _ = r.toRat.1 * (x.toRat.2 : Int) * (((2 ^ 50 : Nat) : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int)) :=
            (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * (b * c) * d = a * b * (c * d)) _ _ _ _
        _ = _ := by rw [hp]; exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (b * c)) _ _ _
    have hR : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int) =
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) + 7074237752028440 * ((2 ^ (piCertBits - 50) : Nat) : Int) * (x.toRat.2 : Int)) * (r.toRat.2 : Int) := by
      simp only [Int.add_mul]
      exact add_eq_add
        (by rw [← hp]; exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = a * (b * d) * c) _ _ _ _)
        ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = a * d * b * c) _ _ _ _)
    rw [hL, hR] at hm; exact hm
  rw [hr_1232]
  have hdiff_ge : ((epsLoNat * x.toRat.2 * r.toRat.2 : Nat) : Int) ≤
      rv * (r.toRat.2 : Int) - (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) + 7074237752028440 * ((2 ^ (piCertBits - 50) : Nat) : Int) * (x.toRat.2 : Int)) * (r.toRat.2 : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hrv1 (Int.le_of_lt hdr)
    rw [Int.add_mul] at h1 ⊢; rw [Int.natCast_mul, Int.natCast_mul, heps, hpi4_eq, Int.sub_mul, Int.sub_mul]; omega
  omega

/-- Adding `s` with `|s| < 2^(-51)` to a grid point `r = kr * 2^(-50)` (`2^52 < kr < 2^53`) rounds back to `r`. -/
private theorem add_small_exact_at_50 (r s y : F64) (kr : Nat)
    (hr_fin : r.isfinite = true) (hs_fin : s.isfinite = true)
    (hkr_lo : 2 ^ 52 < kr) (hkr_hi : kr < 2 ^ 53)
    (hr_grid : r.toRat.1 * ((2 ^ 50 : Nat) : Int) = (kr : Int) * (r.toRat.2 : Int))
    (hs_lt : s.toRat.1.natAbs * 2 ^ 51 < s.toRat.2)
    (hy_rs : y = add_float r s) :
    y.toRat.1 * (r.toRat.2 : Int) = r.toRat.1 * (y.toRat.2 : Int) := by
  have hdr : (0 : Int) < (r.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos r hr_fin)
  have hpos : (0 : Int) < ((r.toRat.2 * s.toRat.2 : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin))
  have hy_rr : y = Fl.roundRat (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int))
      (r.toRat.2 * s.toRat.2) (r.signbit && s.signbit) := by
    rw [hy_rs]; exact add_float_eq r s hr_fin hs_fin
  have hsI : -(s.toRat.2 : Int) < s.toRat.1 * ((2 ^ 51 : Nat) : Int) ∧ s.toRat.1 * ((2 ^ 51 : Nat) : Int) < (s.toRat.2 : Int) :=
    abs_lt_of_natAbs_lt (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact hs_lt)
  have hp51 : ((2 ^ 51 : Nat) : Int) = 2 * ((2 ^ 50 : Nat) : Int) := by decide
  have h2r : 2 * (r.toRat.1 * (s.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) =
      2 * (kr : Int) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
    calc _ = 2 * (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (s.toRat.2 : Int) := by ac_rfl
      _ = _ := by rw [hr_grid, Int.natCast_mul]; ac_rfl
  have h4r : 4 * (r.toRat.1 * (s.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) =
      4 * (kr : Int) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
    calc _ = 4 * (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (s.toRat.2 : Int) := by ac_rfl
      _ = _ := by rw [hr_grid, Int.natCast_mul]; ac_rfl
  by_cases hs0 : 0 ≤ s.toRat.1
  · have hcell := round64_cell_lo_pos kr 50 (by omega) hkr_hi (by decide)
      (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) (r.toRat.2 * s.toRat.2)
      (r.signbit && s.signbit) (Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin))
      (by
        rw [Int.mul_add, Int.add_mul, h4r]
        have a2 : 0 ≤ 4 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg hs0 (Int.le_of_lt hdr))) (by decide)
        rw [Int.ofNat_sub (by omega : 1 ≤ 4 * kr), Int.natCast_mul 4 kr, show ((4 : Nat) : Int) = 4 from rfl,
          show ((1 : Nat) : Int) = 1 from rfl, Int.sub_mul, Int.one_mul]; omega)
      (by
        rw [Int.mul_add, Int.add_mul, h2r]
        have a2 : 2 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) < ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
          have h1 := Int.mul_lt_mul_of_pos_right hsI.2 hdr
          rw [Int.natCast_mul]
          have s1 : 2 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) = s.toRat.1 * ((2 ^ 51 : Nat) : Int) * (r.toRat.2 : Int) := by
            rw [hp51]; ac_rfl
          rw [s1, Int.mul_comm (r.toRat.2 : Int)]; exact h1
        rw [Int.natCast_add (2 * kr) 1, Int.natCast_mul 2 kr, show ((2 : Nat) : Int) = 2 from rfl,
          show ((1 : Nat) : Int) = 1 from rfl, Int.add_mul, Int.one_mul]; omega)
    rw [← hy_rr] at hcell
    apply Int.eq_of_mul_eq_mul_right (by decide : ((2 ^ 50 : Nat) : Int) ≠ 0)
    calc y.toRat.1 * (r.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) = (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (r.toRat.2 : Int) := by ac_rfl
      _ = ((kr : Int) * (r.toRat.2 : Int)) * (y.toRat.2 : Int) := by rw [hcell.2]; ac_rfl
      _ = _ := by rw [← hr_grid]; ac_rfl
  · have hcell := round64_cell_hi_pos (kr - 1) 50 (by omega) (by omega) (by decide) (by decide)
      (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) (r.toRat.2 * s.toRat.2)
      (r.signbit && s.signbit) (Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin))
      (by
        rw [Int.mul_add, Int.add_mul, h2r]
        have a2 : -((r.toRat.2 * s.toRat.2 : Nat) : Int) < 2 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) := by
          have h1 := Int.mul_lt_mul_of_pos_right hsI.1 hdr
          rw [Int.natCast_mul]
          have s1 : 2 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) = s.toRat.1 * ((2 ^ 51 : Nat) : Int) * (r.toRat.2 : Int) := by
            rw [hp51]; ac_rfl
          rw [s1]; rw [Int.neg_mul] at h1; rw [Int.mul_comm (r.toRat.2 : Int)]; exact h1
        have hc : ((2 * (kr - 1) + 1 : Nat) : Int) = 2 * (kr : Int) - 1 := by omega
        rw [hc, Int.sub_mul, Int.one_mul]; omega)
      (by
        rw [Int.mul_add, Int.add_mul, h4r]
        have a2 : 4 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) < 0 :=
          Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_pos_of_neg (by decide) (Int.mul_neg_of_neg_of_pos (by omega) hdr)) (by decide)
        have hc : ((4 * (kr - 1 + 1) + 1 : Nat) : Int) = 4 * (kr : Int) + 1 := by omega
        rw [hc, Int.add_mul, Int.one_mul]; omega)
    rw [show kr - 1 + 1 = kr by omega, ← hy_rr] at hcell
    apply Int.eq_of_mul_eq_mul_right (by decide : ((2 ^ 50 : Nat) : Int) ≠ 0)
    calc y.toRat.1 * (r.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) = (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (r.toRat.2 : Int) := by ac_rfl
      _ = ((kr : Int) * (r.toRat.2 : Int)) * (y.toRat.2 : Int) := by rw [hcell.2]; ac_rfl
      _ = _ := by rw [← hr_grid]; ac_rfl

/-- Wrap W2 accuracy (`-2^(-51) < x < 0`). -/
private theorem wrap_W2_accuracy (x r e u s y : F64)
    (hx : x.isfinite = true) (hr_fin : r.isfinite = true) (he_fin : e.isfinite = true)
    (hs_fin : s.isfinite = true) (hy_fin : y.isfinite = true)
    (hx_neg : x.toRat.1 < 0)
    (hx_gt51 : -(x.toRat.2 : Int) < x.toRat.1 * ((2 ^ 51 : Nat) : Int))
    (hr_eq : r = add_float x pi4o2.1) (hs_eq : s = add_float u pi4o2.2) (hy_rs : y = add_float r s)
    (hre0 : (r.toRat.1 * (e.toRat.2 : Int) + e.toRat.1 * (r.toRat.2 : Int)) * ((pi4o2.1.toRat.2 * x.toRat.2 : Nat) : Int) =
      (pi4o2.1.toRat.1 * (x.toRat.2 : Int) + x.toRat.1 * (pi4o2.1.toRat.2 : Int)) * ((r.toRat.2 * e.toRat.2 : Nat) : Int))
    (hu_exact : u.isfinite = true ∧ u.toRat.1 * (e.toRat.2 : Int) = e.toRat.1 * (u.toRat.2 : Int)) :
    NoWorseErr x y r (-1) := by
  have hpi := pi4o2_const
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
  have hdr : (0 : Int) < (r.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos r hr_fin)
  have hrr : r = Fl.roundRat (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int))
      (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) := by
    rw [hr_eq, add_float_eq x pi4o2.1 hx hpi.1, hpi.2.2.1]
  have hr_eq_pi := round64_cell_hi_pos 7074237752028439 50 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) (x.toRat.2 * 2 ^ 50)
    (x.signbit && pi4o2.1.signbit) (Nat.mul_pos (den_pos x hx) (by decide))
    (by
      rw [Int.mul_add, Int.add_mul]
      have h1 := Int.mul_lt_mul_of_pos_right hx_gt51 (by decide : (0 : Int) < ((2 ^ 50 : Nat) : Int))
      have hp51 : ((2 ^ 51 : Nat) : Int) = 2 * ((2 ^ 50 : Nat) : Int) := by decide
      have a1 : 2 * (x.toRat.1 * ((2 ^ 50 : Nat) : Int)) * ((2 ^ 50 : Nat) : Int) =
          x.toRat.1 * ((2 ^ 51 : Nat) : Int) * ((2 ^ 50 : Nat) : Int) := by rw [hp51]; ac_rfl
      have a2 : 2 * (7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) =
          (2 * 7074237752028439 + 2 : Int) * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) := by
        rw [Int.natCast_mul]; rw [show (2 * 7074237752028439 + 2 : Int) = 2 * 7074237752028440 by decide +kernel]; ac_rfl
      rw [a1, a2]; rw [Int.neg_mul, ← Int.natCast_mul] at h1
      have a3 : ((2 * 7074237752028439 + 1 : Nat) : Int) = (2 * 7074237752028439 + 2 : Int) - 1 := by decide +kernel
      rw [a3, Int.sub_mul, Int.one_mul]; omega)
    (by
      have hneg_x : 4 * (x.toRat.1 * ((2 ^ 50 : Nat) : Int)) * ((2 ^ 50 : Nat) : Int) < 0 :=
        Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_pos_of_neg (by decide) (Int.mul_neg_of_neg_of_pos hx_neg (by decide))) (by decide)
      rw [Int.mul_add, Int.add_mul]
      have a1 : 4 * (7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) =
          (4 * (7074237752028439 + 1) : Int) * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) := by
        rw [Int.natCast_mul, show (4 * (7074237752028439 + 1) : Int) = 4 * 7074237752028440 by decide +kernel]; ac_rfl
      rw [a1]
      have a2 : ((4 * (7074237752028439 + 1) + 1 : Nat) : Int) = (4 * (7074237752028439 + 1) : Int) + 1 := by decide +kernel
      rw [a2, Int.add_mul, Int.one_mul]; omega)
  rw [← hrr] at hr_eq_pi
  have hr_eq_pi2 : r.toRat.1 * ((2 ^ 50 : Nat) : Int) = 7074237752028440 * (r.toRat.2 : Int) := by
    have h := hr_eq_pi.2
    rw [show ((7074237752028439 + 1 : Nat) : Int) = 7074237752028440 by decide +kernel] at h
    exact h
  -- `r = pi4o2.1` (on `toRat`) -> `e = x` (on `toRat`) -> `u = x` (on `toRat`)!
  have he_eq_x : e.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (e.toRat.2 : Int) := by
    have hre := hre0
    rw [hpi.2.2.1] at hre; dsimp only at hre
    have h1 : r.toRat.1 * ((2 ^ 50 : Nat) : Int) = 7074237752028440 * (r.toRat.2 : Int) := hr_eq_pi2
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.mul_pos (den_pos r hr_fin) (Nat.two_pow_pos 50))))
    simp only [Int.add_mul, Int.natCast_mul] at hre ⊢
    have s1 : r.toRat.1 * (e.toRat.2 : Int) * (((2 ^ 50 : Nat) : Int) * (x.toRat.2 : Int)) =
        7074237752028440 * (x.toRat.2 : Int) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) := by
      calc _ = (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * ((e.toRat.2 : Int) * (x.toRat.2 : Int)) := by ac_rfl
        _ = (7074237752028440 * (r.toRat.2 : Int)) * ((e.toRat.2 : Int) * (x.toRat.2 : Int)) := by rw [h1]
        _ = _ := by ac_rfl
    rw [s1] at hre
    have s2 : e.toRat.1 * (r.toRat.2 : Int) * (((2 ^ 50 : Nat) : Int) * (x.toRat.2 : Int)) =
        e.toRat.1 * (x.toRat.2 : Int) * ((r.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int)) := by ac_rfl
    have s3 : x.toRat.1 * ((2 ^ 50 : Nat) : Int) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) =
        x.toRat.1 * (e.toRat.2 : Int) * ((r.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int)) := by ac_rfl
    rw [s2, s3] at hre; omega
  have hu_eq_x : u.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (u.toRat.2 : Int) := by
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (den_pos e he_fin)))
    calc u.toRat.1 * (x.toRat.2 : Int) * (e.toRat.2 : Int) = (u.toRat.1 * (e.toRat.2 : Int)) * (x.toRat.2 : Int) := by ac_rfl
      _ = (e.toRat.1 * (x.toRat.2 : Int)) * (u.toRat.2 : Int) := by rw [hu_exact.2]; ac_rfl
      _ = x.toRat.1 * (u.toRat.2 : Int) * (e.toRat.2 : Int) := by rw [he_eq_x]; ac_rfl
  -- `s = add_float u pi4o2.2 = Fl.roundRat (x + pi4o2.2)`: since `-2^(-51) < x < 0`, `-2^(-52) < x + pi4o2.2 < pi4o2.2 < 2^(-51) - 2^(-53)` -> `|s| < 2^(-51)`!
  have hs_rr : s = Fl.roundRat (x.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int))
      (x.toRat.2 * 2 ^ 104) (u.signbit && pi4o2.2.signbit) := by
    rw [hs_eq, add_float_eq u pi4o2.2 hu_exact.1 hpi.2.1, hpi.2.2.2.1]
    apply JuliaLean.Proofs.base.special.exp.RoundBound.ratios_round_equal _ (Nat.mul_pos (den_pos u hu_exact.1) (by decide))
      (Nat.mul_pos (den_pos x hx) (by decide))
    simp only [Int.add_mul, Int.natCast_mul]
    apply add_eq_add
    · calc u.toRat.1 * ((2 ^ 104 : Nat) : Int) * ((x.toRat.2 : Int) * ((2 ^ 104 : Nat) : Int)) =
          (u.toRat.1 * (x.toRat.2 : Int)) * (((2 ^ 104 : Nat) : Int) * ((2 ^ 104 : Nat) : Int)) := by ac_rfl
        _ = _ := by rw [hu_eq_x]; ac_rfl
    · ac_rfl
  have hs_abs_lt51 : s.toRat.1.natAbs * 2 ^ 51 < s.toRat.2 := by
    have hN_lo : -(x.toRat.2 : Int) * ((2 ^ 53 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int) <
        x.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int) := by
      have h1 := Int.mul_lt_mul_of_pos_right hx_gt51 (by decide : (0 : Int) < ((2 ^ 53 : Nat) : Int))
      have hp : ((2 ^ 51 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) = ((2 ^ 104 : Nat) : Int) := by decide +kernel
      rw [Int.mul_assoc, hp] at h1; omega
    have hN_hi : x.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int) < 4967757600021511 * (x.toRat.2 : Int) := by
      have : x.toRat.1 * ((2 ^ 104 : Nat) : Int) < 0 := Int.mul_neg_of_neg_of_pos hx_neg (Int.natCast_pos.mpr (Nat.two_pow_pos 104)); omega
    have hN_abs : (x.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int)).natAbs ≤ 4967757600021511 * x.toRat.2 := by
      have hle := Int.mul_le_mul_of_nonneg_right (show ((2 ^ 53 : Nat) : Int) - 4967757600021511 ≤ 4967757600021511 by decide +kernel) (Int.le_of_lt hdx)
      rw [Int.sub_mul] at hle
      have s1 : -(x.toRat.2 : Int) * ((2 ^ 53 : Nat) : Int) = -(((2 ^ 53 : Nat) : Int) * (x.toRat.2 : Int)) := by
        rw [Int.neg_mul]; exact congrArg Neg.neg (Int.mul_comm _ _)
      rw [s1] at hN_lo
      exact natAbs_le_of_bounds
        (by rw [Int.natCast_mul 4967757600021511, show ((4967757600021511 : Nat) : Int) = 4967757600021511 from rfl]; omega)
        (by rw [Int.natCast_mul 4967757600021511, show ((4967757600021511 : Nat) : Int) = 4967757600021511 from rfl]; omega)
    have hcap : (x.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int)).natAbs * 2 ^ 51 < x.toRat.2 * 2 ^ 104 := by
      have hc : 4967757600021511 * 2 ^ 51 < 2 ^ 104 := by decide +kernel
      have h1 := Nat.mul_le_mul_right (2 ^ 51) hN_abs
      have h2 := Nat.mul_lt_mul_of_pos_left hc (den_pos x hx)
      calc _ ≤ 4967757600021511 * x.toRat.2 * 2 ^ 51 := h1
        _ = x.toRat.2 * (4967757600021511 * 2 ^ 51) := by ac_rfl
        _ < _ := h2
    have herr_s := round64_err_int (x.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int))
      (x.toRat.2 * 2 ^ 104) (u.signbit && pi4o2.2.signbit) (-51) (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos 104)) (by decide) (by decide)
      (by simpa only [show (-(-51 : Int)).toNat = 51 by decide, show (-51 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] using hcap)
    rw [← hs_rr] at herr_s
    have he := herr_s.2
    simp only [show (54 - (-51 : Int)).toNat = 105 by decide, show ((-51 : Int) - 54).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at he
    have htri := Int.natAbs_add_le
      (s.toRat.1 * ((x.toRat.2 * 2 ^ 104 : Nat) : Int) - (x.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int)) * (s.toRat.2 : Int))
      ((x.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int)) * (s.toRat.2 : Int))
    rw [Int.sub_add_cancel] at htri; simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right (2 ^ 105) htri; rw [Nat.add_mul] at h1
    have hB : (x.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int)).natAbs * s.toRat.2 * 2 ^ 105 ≤
        4967757600021511 * 2 ^ 105 * (x.toRat.2 * s.toRat.2) := by
      have := Nat.mul_le_mul_right (s.toRat.2 * 2 ^ 105) hN_abs
      calc _ = (x.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (x.toRat.2 : Int)).natAbs * (s.toRat.2 * 2 ^ 105) := by ac_rfl
        _ ≤ 4967757600021511 * x.toRat.2 * (s.toRat.2 * 2 ^ 105) := this
        _ = _ := by ac_rfl
    have hc : 2 ^ 104 + 4967757600021511 * 2 ^ 105 < 2 ^ 158 := by decide +kernel
    have hC := Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos (den_pos x hx) (den_pos s hs_fin))
    rw [Nat.add_mul] at hC
    have hL : s.toRat.1.natAbs * (x.toRat.2 * 2 ^ 104) * 2 ^ 105 = (s.toRat.1.natAbs * 2 ^ 51) * (x.toRat.2 * 2 ^ 158) := by
      calc s.toRat.1.natAbs * (x.toRat.2 * 2 ^ 104) * 2 ^ 105 = s.toRat.1.natAbs * x.toRat.2 * (2 ^ 104 * 2 ^ 105) := by ac_rfl
        _ = s.toRat.1.natAbs * x.toRat.2 * (2 ^ 51 * 2 ^ 158) := by rw [show 2 ^ 104 * 2 ^ 105 = 2 ^ 51 * 2 ^ 158 by decide +kernel]
        _ = _ := by ac_rfl
    have hR : 2 ^ 158 * (x.toRat.2 * s.toRat.2) = s.toRat.2 * (x.toRat.2 * 2 ^ 158) := by ac_rfl
    have hE' : x.toRat.2 * 2 ^ 104 * s.toRat.2 = 2 ^ 104 * (x.toRat.2 * s.toRat.2) := by ac_rfl
    rw [hE'] at he; rw [hL] at h1; rw [hR] at hC
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.add_le_add he hB)) hC)
  -- Since `r = 7074237752028440 / 2^50` and `|s| < 2^(-51)`, `add_float r s = r`!
  have hy_eq_r : y.toRat.1 * (r.toRat.2 : Int) = r.toRat.1 * (y.toRat.2 : Int) :=
    add_small_exact_at_50 r s y 7074237752028440 hr_fin hs_fin
      (by decide +kernel) (by decide +kernel) hr_eq_pi2 hs_abs_lt51 hy_rs
  exact noWorseErr_of_toRat_eq x y r (-1) hx hy_fin hr_fin hy_eq_r

/-- Wrap W3 accuracy (`4 ≤ r` and `x < -2^(-51)`). -/
private theorem wrap_W3_accuracy (x r e u s y : F64)
    (hx : x.isfinite = true) (hr_fin : r.isfinite = true) (he_fin : e.isfinite = true)
    (hs_fin : s.isfinite = true) (hy_fin : y.isfinite = true)
    (hx_neg : x.toRat.1 < 0)
    (hx_gt : -7074237752028440 * (x.toRat.2 : Int) < x.toRat.1 * ((2 ^ 50 : Nat) : Int))
    (hx_lt51 : x.toRat.1 * ((2 ^ 51 : Nat) : Int) < -(x.toRat.2 : Int))
    (hr_ge4 : 4 * (r.toRat.2 : Int) ≤ r.toRat.1)
    (hr_pos_le : 0 < r.toRat.1 ∧ r.toRat.1 * ((2 ^ 50 : Nat) : Int) ≤ 7074237752028440 * (r.toRat.2 : Int))
    (hr_eq : r = add_float x pi4o2.1) (hs_eq : s = add_float u pi4o2.2) (hy_rs : y = add_float r s)
    (hre0 : (r.toRat.1 * (e.toRat.2 : Int) + e.toRat.1 * (r.toRat.2 : Int)) * ((pi4o2.1.toRat.2 * x.toRat.2 : Nat) : Int) =
      (pi4o2.1.toRat.1 * (x.toRat.2 : Int) + x.toRat.1 * (pi4o2.1.toRat.2 : Int)) * ((r.toRat.2 * e.toRat.2 : Nat) : Int))
    (hu_exact : u.isfinite = true ∧ u.toRat.1 * (e.toRat.2 : Int) = e.toRat.1 * (u.toRat.2 : Int)) :
    NoWorseErr x y r (-1) := by
  have hpi := pi4o2_const
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
  have hdr : (0 : Int) < (r.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos r hr_fin)
  have hds : (0 : Int) < (s.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos s hs_fin)
  -- `x.expField ≥ 972`, so `decodedScale x ≥ -103`!
  have hx_exp : 972 ≤ x.expField := by
    by_cases h : 972 ≤ x.expField; · exact h
    · exfalso
      have hu := finite_scale_upper x hx
      have hsc : decodedScale x ≤ -104 := by
        unfold decodedScale; change (if x.expField = 0 then 1 else (x.expField : Int)) - 1023 - 52 ≤ -104; split <;> omega
      have h1 := Int.toNat_sub_toNat_neg (decodedScale x)
      have hexp : 53 + (decodedScale x).toNat + 51 ≤ (-decodedScale x).toNat := by omega
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      have h2 := Nat.mul_lt_mul_of_pos_right hu (by decide : 0 < 2 ^ 51)
      have hR : x.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale x).toNat) * 2 ^ 51 ≤ x.toRat.2 * 2 ^ (-decodedScale x).toNat := by
        rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
        exact Nat.mul_le_mul_left _ hpow
      have hL : x.toRat.1.natAbs * 2 ^ (-decodedScale x).toNat * 2 ^ 51 =
          (x.toRat.1.natAbs * 2 ^ 51) * 2 ^ (-decodedScale x).toNat := by ac_rfl
      rw [hL] at h2
      have hlt := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h2 hR)
      omega
  have hx_sc : -103 ≤ decodedScale x := by
    unfold decodedScale; change -103 ≤ (if x.expField = 0 then 1 else (x.expField : Int)) - 1023 - 52; split <;> omega
  -- `4 ≤ r ≤ pi4o2.1 < 8` -> `r.expField = 1025`, `decodedScale r = -50`, `r = kr * 2^(-50)` with `2^52 ≤ kr ≤ 7074237752028440`!
  have hr_exp : r.expField = 1025 := by
    have hlo_e : 1025 ≤ r.expField := by
      by_cases h : 1025 ≤ r.expField; · exact h
      · exfalso
        have hu := finite_scale_upper r hr_fin
        have hsc : decodedScale r ≤ -51 := by
          unfold decodedScale; change (if r.expField = 0 then 1 else (r.expField : Int)) - 1023 - 52 ≤ -51; split <;> omega
        have h1 := Int.toNat_sub_toNat_neg (decodedScale r)
        have hexp : 53 + (decodedScale r).toNat ≤ 2 + (-decodedScale r).toNat := by omega
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have hR : r.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale r).toNat) ≤ r.toRat.2 * 4 * 2 ^ (-decodedScale r).toNat := by
          rw [← Nat.pow_add, Nat.mul_assoc, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
          exact Nat.mul_le_mul_left _ hpow
        have hlt := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hu hR)
        omega
    have hhi_e : r.expField ≤ 1025 := by
      by_cases h : r.expField ≤ 1025; · exact h
      · exfalso
        have hnb := normal_bounds r hr_fin (by omega)
        have hsc : -49 ≤ decodedScale r := by
          unfold decodedScale; change -49 ≤ (if r.expField = 0 then 1 else (r.expField : Int)) - 1023 - 52; split <;> omega
        have h1 := Int.toNat_sub_toNat_neg (decodedScale r)
        have hexp : 3 + (-decodedScale r).toNat ≤ 52 + (decodedScale r).toNat := by omega
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have hL : r.toRat.2 * 8 * 2 ^ (-decodedScale r).toNat ≤ r.toRat.2 * (2 ^ 52 * 2 ^ (decodedScale r).toNat) := by
          rw [Nat.mul_assoc, show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, ← Nat.pow_add]
          exact Nat.mul_le_mul_left _ hpow
        have hge := Nat.le_of_mul_le_mul_right (Nat.le_trans hL hnb.1) (Nat.two_pow_pos _)
        have hc : 7074237752028440 < 8 * 2 ^ 50 := by decide
        have := Nat.mul_lt_mul_of_pos_right hc (den_pos r hr_fin)
        omega
    omega
  let kr : Nat := 2 ^ 52 + r.frac
  have hkr_lo : 2 ^ 52 ≤ kr := by dsimp only [kr]; omega
  have hkr_hi : kr ≤ 7074237752028440 := by
    have hts := toRat_scaled r hr_fin
    have hsig : decodedSignificand r = kr := by
      unfold decodedSignificand; change r.frac + (if r.expField = 0 then 0 else 2 ^ 52) = 2 ^ 52 + r.frac; split <;> omega
    have hsc : decodedScale r = -50 := by unfold decodedScale; rw [hr_exp]; decide
    have hrs : r.signbit = false := by
      cases hs : r.signbit; · rfl
      · exfalso; have := (finite_numerator_sign r hr_fin).2 hs; omega
    rw [hsig, hsc, hrs] at hts
    simp only [signedMantissa, Bool.false_eq_true, ite_false, show (-(-50 : Int)).toNat = 50 by decide,
      show (-50 : Int).toNat = 0 by decide, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hts
    have hle := hr_pos_le.2; rw [hts] at hle
    exact Int.ofNat_le.mp ((Int.mul_le_mul_right hdr).mp hle)
  have hr_grid50 : r.toRat.1 * ((2 ^ 50 : Nat) : Int) = (kr : Int) * (r.toRat.2 : Int) := by
    have hts := toRat_scaled r hr_fin
    have hsig : decodedSignificand r = kr := by
      unfold decodedSignificand; change r.frac + (if r.expField = 0 then 0 else 2 ^ 52) = 2 ^ 52 + r.frac; split <;> omega
    have hsc : decodedScale r = -50 := by unfold decodedScale; rw [hr_exp]; decide
    have hrs : r.signbit = false := by
      cases hs : r.signbit; · rfl
      · exfalso; have := (finite_numerator_sign r hr_fin).2 hs; omega
    rw [hsig, hsc, hrs] at hts
    simpa only [signedMantissa, Bool.false_eq_true, ite_false, show (-(-50 : Int)).toNat = 50 by decide,
      show (-50 : Int).toNat = 0 by decide, Nat.pow_zero, Int.natCast_one, Int.mul_one] using hts
  -- Express `x` on grid `2^(-103)` -> `e = pi4o2.1 - r + x` is an EVEN integer multiple `2 * me` of `2^(-104)`!
  let mx103 : Int := signedMantissa x.signbit (decodedSignificand x * 2 ^ (decodedScale x - (-103)).toNat)
  have hx_grid103 : x.toRat.1 * ((2 ^ 103 : Nat) : Int) = mx103 * (x.toRat.2 : Int) := by
    have h := toRat_on_coarser_scale x (-103) hx hx_sc
    simpa only [show (-(-103 : Int)).toNat = 103 by decide, show (-103 : Int).toNat = 0 by decide,
      Nat.pow_zero, Int.natCast_one, Int.mul_one] using h
  let me : Int := (7074237752028440 - (kr : Int)) * ((2 ^ 53 : Nat) : Int) + mx103
  have he_grid103 : e.toRat.1 * ((2 ^ 103 : Nat) : Int) = me * (e.toRat.2 : Int) := by
    have hre := hre0
    rw [hpi.2.2.1] at hre; dsimp only at hre
    apply Int.eq_of_mul_eq_mul_right (by have := Nat.mul_pos (den_pos r hr_fin) (den_pos x hx); omega : ((r.toRat.2 * x.toRat.2 : Nat) : Int) ≠ 0)
    have hmul := congrArg (fun v => v * ((2 ^ 53 : Nat) : Int)) hre
    have hp103 : ((2 ^ 50 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) = ((2 ^ 103 : Nat) : Int) := by decide
    simp only [Int.add_mul, Int.natCast_mul] at hmul ⊢
    have s1 : r.toRat.1 * (e.toRat.2 : Int) * (((2 ^ 50 : Nat) : Int) * (x.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) =
        (kr : Int) * ((2 ^ 53 : Nat) : Int) * (e.toRat.2 : Int) * ((r.toRat.2 : Int) * (x.toRat.2 : Int)) := by
      calc _ = (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (((2 ^ 53 : Nat) : Int) * (e.toRat.2 : Int) * (x.toRat.2 : Int)) := by ac_rfl
        _ = ((kr : Int) * (r.toRat.2 : Int)) * (((2 ^ 53 : Nat) : Int) * (e.toRat.2 : Int) * (x.toRat.2 : Int)) := by rw [hr_grid50]
        _ = _ := by ac_rfl
    have s2 : e.toRat.1 * (r.toRat.2 : Int) * (((2 ^ 50 : Nat) : Int) * (x.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) =
        e.toRat.1 * ((2 ^ 103 : Nat) : Int) * ((r.toRat.2 : Int) * (x.toRat.2 : Int)) := by
      calc _ = e.toRat.1 * (((2 ^ 50 : Nat) : Int) * ((2 ^ 53 : Nat) : Int)) * ((r.toRat.2 : Int) * (x.toRat.2 : Int)) := by ac_rfl
        _ = _ := by rw [hp103]
    have s3 : 7074237752028440 * (x.toRat.2 : Int) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) =
        7074237752028440 * ((2 ^ 53 : Nat) : Int) * (e.toRat.2 : Int) * ((r.toRat.2 : Int) * (x.toRat.2 : Int)) := by ac_rfl
    have s4 : x.toRat.1 * ((2 ^ 50 : Nat) : Int) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) =
        mx103 * (e.toRat.2 : Int) * ((r.toRat.2 : Int) * (x.toRat.2 : Int)) := by
      calc _ = (x.toRat.1 * (((2 ^ 50 : Nat) : Int) * ((2 ^ 53 : Nat) : Int))) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) := by ac_rfl
        _ = (mx103 * (x.toRat.2 : Int)) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) := by rw [hp103, hx_grid103]
        _ = _ := by ac_rfl
    rw [s1, s2, s3, s4] at hmul
    dsimp only [me]; simp only [Int.add_mul, Int.sub_mul]; omega
  -- Bound `|me| ≤ 2^52` (since `|e| = |x + pi4o2.1 - r| ≤ 2^(-51)`!) and if `kr = 2^52`, `-2^51 ≤ me`!
  have hme_bd : -((2 ^ 52 : Nat) : Int) ≤ me ∧ me ≤ ((2 ^ 52 : Nat) : Int) := by
    have hrr : r = Fl.roundRat (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int))
        (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) := by
      rw [hr_eq, add_float_eq x pi4o2.1 hx hpi.1, hpi.2.2.1]
    have herr3 := round64_err_int (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int))
      (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) 3 (Nat.mul_pos (den_pos x hx) (by decide)) (by decide) (by decide)
      (by
        simp only [show (-(3 : Int)).toNat = 0 by decide, show (3 : Int).toNat = 3 by decide, Nat.pow_zero, Nat.mul_one]
        have hc : (7074237752028440 : Nat) < 2 ^ 50 * 8 := by decide
        have := Nat.mul_lt_mul_of_pos_left hc (den_pos x hx)
        have hN : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)).natAbs < 7074237752028440 * x.toRat.2 := by
          have : x.toRat.1 * ((2 ^ 50 : Nat) : Int) < 0 := Int.mul_neg_of_neg_of_pos hx_neg (by decide); omega
        have s1 : x.toRat.2 * (2 ^ 50 * 8) = x.toRat.2 * 2 ^ 50 * 2 ^ 3 := by rw [show (8 : Nat) = 2 ^ 3 by decide]; ac_rfl
        rw [s1] at this; omega)
    rw [← hrr] at herr3
    have he := herr3.2
    simp only [show (54 - (3 : Int)).toNat = 51 by decide, show ((3 : Int) - 54).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at he
    have heI := Int.ofNat_le.mpr he; simp only [Int.natCast_mul] at heI
    have hre := hre0; rw [hpi.2.2.1] at hre; dsimp only at hre
    have hdiff_eq : (r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) -
        (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) =
        -me * ((x.toRat.2 * r.toRat.2 : Nat) : Int) := by
      apply Int.eq_of_mul_eq_mul_right (by have := den_pos e he_fin; omega : (e.toRat.2 : Int) ≠ 0)
      have hm := congrArg (fun v => v * ((2 ^ 53 : Nat) : Int)) hre
      have hp : ((2 ^ 50 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) = ((2 ^ 103 : Nat) : Int) := by decide
      simp only [Int.sub_mul, Int.add_mul, Int.natCast_mul] at hm ⊢
      have s1 : e.toRat.1 * (r.toRat.2 : Int) * (((2 ^ 50 : Nat) : Int) * (x.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) =
          me * ((x.toRat.2 : Int) * (r.toRat.2 : Int)) * (e.toRat.2 : Int) := by
        calc _ = (e.toRat.1 * (((2 ^ 50 : Nat) : Int) * ((2 ^ 53 : Nat) : Int))) * ((x.toRat.2 : Int) * (r.toRat.2 : Int)) := by ac_rfl
          _ = _ := by rw [hp, he_grid103]; ac_rfl
      have s2 : r.toRat.1 * (e.toRat.2 : Int) * (((2 ^ 50 : Nat) : Int) * (x.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) =
          r.toRat.1 * ((x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int)) * ((2 ^ 53 : Nat) : Int) * (e.toRat.2 : Int) := by ac_rfl
      have s3 : 7074237752028440 * (x.toRat.2 : Int) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) =
          7074237752028440 * (x.toRat.2 : Int) * (r.toRat.2 : Int) * ((2 ^ 53 : Nat) : Int) * (e.toRat.2 : Int) := by ac_rfl
      have s4 : x.toRat.1 * ((2 ^ 50 : Nat) : Int) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) =
          x.toRat.1 * ((2 ^ 50 : Nat) : Int) * (r.toRat.2 : Int) * ((2 ^ 53 : Nat) : Int) * (e.toRat.2 : Int) := by ac_rfl
      rw [s1, s2, s3, s4] at hm; rw [Int.neg_mul, Int.neg_mul]; omega
    have habs := congrArg Int.natAbs hdiff_eq
    simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at habs
    have hm := Nat.mul_le_mul_right (2 ^ 53) he
    have hL : (r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) -
        (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int)).natAbs * 2 ^ 51 * 2 ^ 53 =
        me.natAbs * (x.toRat.2 * r.toRat.2 * 2 ^ 51) := by
      calc _ = (r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) -
            (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int)).natAbs * 2 ^ 53 * 2 ^ 51 := by ac_rfl
        _ = _ := by rw [habs]; ac_rfl
    have hR : x.toRat.2 * 2 ^ 50 * r.toRat.2 * 2 ^ 53 = 2 ^ 52 * (x.toRat.2 * r.toRat.2 * 2 ^ 51) := by
      calc x.toRat.2 * 2 ^ 50 * r.toRat.2 * 2 ^ 53 = x.toRat.2 * r.toRat.2 * (2 ^ 50 * 2 ^ 53) := by ac_rfl
        _ = x.toRat.2 * r.toRat.2 * (2 ^ 52 * 2 ^ 51) := by rw [show 2 ^ 50 * 2 ^ 53 = 2 ^ 52 * 2 ^ 51 by decide +kernel]
        _ = _ := by ac_rfl
    rw [hL, hR] at hm
    have hme_nat := Nat.le_of_mul_le_mul_right hm (Nat.mul_pos (Nat.mul_pos (den_pos x hx) (den_pos r hr_fin)) (by decide))
    omega
  have hme_kr4 : kr = 2 ^ 52 → -((2 ^ 51 : Nat) : Int) ≤ me := by
    intro hkr4
    by_cases h : -((2 ^ 51 : Nat) : Int) ≤ me; · exact h
    · exfalso
      -- `me < -2^51` means `x + pi4o2.1 < 4 - 2^(-52)`, so `r ≤ 4 - 2^(-51)` by `round64_le_of_lt_mid` at `b = 4 - 2^(-51)`, contradicting `r ≥ 4`!
      have hrr : r = Fl.roundRat (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int))
          (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) := by
        rw [hr_eq, add_float_eq x pi4o2.1 hx hpi.1, hpi.2.2.1]
      have hb := four_minus_51_props
      let b : F64 := Fl.ofBits 0x400fffffffffffff
      have hsum_103 : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) =
          ((2 ^ 52 : Int) * ((2 ^ 53 : Nat) : Int) + me) * (x.toRat.2 : Int) := by
        dsimp only [me]; rw [hkr4]; rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.add_mul]
        have hp : ((2 ^ 50 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) = ((2 ^ 103 : Nat) : Int) := by decide
        rw [Int.mul_assoc, hp, hx_grid103]; omega
      have hle_b := round64_le_of_lt_mid (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int))
        (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) b (Nat.mul_pos (den_pos x hx) (by decide))
        hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
        (by
          rw [hb.2.2.2.2.1, show (-((-51 : Int) + 53)).toNat = 0 by decide, show ((-51 : Int) + 53).toNat = 2 by decide, Nat.pow_zero, Nat.mul_one]
          have hlt : ((2 ^ 52 : Int) * ((2 ^ 53 : Nat) : Int) + me) < 4 * ((2 ^ 103 : Nat) : Int) := by
            have hc : (2 ^ 52 : Int) * ((2 ^ 53 : Nat) : Int) = 4 * ((2 ^ 103 : Nat) : Int) := by decide
            omega
          have hpos_s : 0 < x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int) := by omega
          have h1 : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int) <
              (x.toRat.2 * 2 ^ 50 * 4 : Int) * ((2 ^ 53 : Nat) : Int) := by
            rw [hsum_103]
            have := Int.mul_lt_mul_of_pos_right hlt hdx
            have s1 : (x.toRat.2 * 2 ^ 50 * 4 : Int) * ((2 ^ 53 : Nat) : Int) = 4 * ((2 ^ 103 : Nat) : Int) * (x.toRat.2 : Int) := by
              have hp : (2 ^ 50 : Int) * ((2 ^ 53 : Nat) : Int) = ((2 ^ 103 : Nat) : Int) := by decide
              calc _ = 4 * ((2 ^ 50 : Int) * ((2 ^ 53 : Nat) : Int)) * (x.toRat.2 : Int) := by ac_rfl
                _ = _ := by rw [hp]
            rw [s1]; exact this
          have h2 := (Int.mul_lt_mul_right (by decide : (0 : Int) < ((2 ^ 53 : Nat) : Int))).mp h1
          omega)
        (by
          rw [hb.2.2.2.2.2, hb.2.2.2.2.1]; dsimp only
          simp only [show (1 - (-51 : Int)).toNat = 52 by decide, show ((-51 : Int) - 1).toNat = 0 by decide, Nat.pow_zero, Int.natCast_one, Int.mul_one]
          apply (Int.mul_lt_mul_right (by decide : (0 : Int) < ((2 ^ 53 : Nat) : Int))).mp
          have hL : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 51 : Nat) : Int) * ((2 ^ 52 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) =
              ((2 ^ 52 : Int) * ((2 ^ 53 : Nat) : Int) + me) * (x.toRat.2 : Int) * ((2 ^ 103 : Nat) : Int) := by
            calc _ = ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((2 ^ 53 : Nat) : Int)) * (((2 ^ 51 : Nat) : Int) * ((2 ^ 52 : Nat) : Int)) := by ac_rfl
              _ = _ := by rw [hsum_103, show ((2 ^ 51 : Nat) : Int) * ((2 ^ 52 : Nat) : Int) = ((2 ^ 103 : Nat) : Int) by decide]
          have hR : ((2 ^ 53 - 1 : Int) * ((2 ^ 52 : Nat) : Int) + ((2 ^ 51 : Nat) : Int)) * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) =
              ((2 ^ 52 : Int) * ((2 ^ 53 : Nat) : Int) - ((2 ^ 51 : Nat) : Int)) * (x.toRat.2 : Int) * ((2 ^ 103 : Nat) : Int) := by
            have hc : ((2 ^ 53 - 1 : Int) * ((2 ^ 52 : Nat) : Int) + ((2 ^ 51 : Nat) : Int)) * ((2 ^ 50 : Nat) : Int) =
                ((2 ^ 52 : Int) * ((2 ^ 53 : Nat) : Int) - ((2 ^ 51 : Nat) : Int)) * ((2 ^ 50 : Nat) : Int) := by decide
            -- Wait: check the powers! `(2^53 - 1) * 2^52 + 2^51 = 2^105 - 2^52 + 2^51 = 2^105 - 2^51 = 2^52 * 2^53 - 2^51`!
            rw [Int.natCast_mul]
            have hc2 : ((2 ^ 53 - 1 : Int) * ((2 ^ 52 : Nat) : Int) + ((2 ^ 51 : Nat) : Int)) =
                (2 ^ 52 : Int) * ((2 ^ 53 : Nat) : Int) - ((2 ^ 51 : Nat) : Int) := by decide
            have hp : ((2 ^ 50 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) = ((2 ^ 103 : Nat) : Int) := by decide
            rw [hc2]; calc _ = ((2 ^ 52 : Int) * ((2 ^ 53 : Nat) : Int) - ((2 ^ 51 : Nat) : Int)) * (x.toRat.2 : Int) * (((2 ^ 50 : Nat) : Int) * ((2 ^ 53 : Nat) : Int)) := by ac_rfl
              _ = _ := by rw [hp]
          rw [hL, hR]
          exact Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right (by omega) hdx) (by decide))
      rw [← hrr, hb.2.2.2.2.2] at hle_b; dsimp only at hle_b
      have h1 := Int.mul_le_mul_of_nonneg_right hr_ge4 (by decide : (0 : Int) ≤ ((2 ^ 51 : Nat) : Int))
      have hc : (2 ^ 53 - 1 : Int) < 4 * ((2 ^ 51 : Nat) : Int) := by decide
      have := Int.mul_lt_mul_of_pos_right hc hdr
      have s1 : 4 * (r.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int) = 4 * ((2 ^ 51 : Nat) : Int) * (r.toRat.2 : Int) := by ac_rfl
      rw [s1] at h1; omega
  -- Now `s = add_float u pi4o2.2 = Fl.roundRat (2 * me + 4967757600021511) (2 ^ 104)`!
  let mOdd : Int := 2 * me + 4967757600021511
  have hs_rr : s = Fl.roundRat mOdd (2 ^ 104) (u.signbit && pi4o2.2.signbit) := by
    rw [hs_eq, add_float_eq u pi4o2.2 hu_exact.1 hpi.2.1, hpi.2.2.2.1]
    apply JuliaLean.Proofs.base.special.exp.RoundBound.ratios_round_equal _ (Nat.mul_pos (den_pos u hu_exact.1) (by decide)) (by decide)
    have hu103 : u.toRat.1 * ((2 ^ 103 : Nat) : Int) = me * (u.toRat.2 : Int) := by
      apply Int.eq_of_mul_eq_mul_right (by have := den_pos e he_fin; omega : (e.toRat.2 : Int) ≠ 0)
      calc u.toRat.1 * ((2 ^ 103 : Nat) : Int) * (e.toRat.2 : Int) = (u.toRat.1 * (e.toRat.2 : Int)) * ((2 ^ 103 : Nat) : Int) := by ac_rfl
        _ = (e.toRat.1 * ((2 ^ 103 : Nat) : Int)) * (u.toRat.2 : Int) := by rw [hu_exact.2]; ac_rfl
        _ = _ := by rw [he_grid103]; ac_rfl
    have hp104 : ((2 ^ 104 : Nat) : Int) = 2 * ((2 ^ 103 : Nat) : Int) := by decide
    have h1 : u.toRat.1 * ((2 ^ 104 : Nat) : Int) + 4967757600021511 * (u.toRat.2 : Int) = mOdd * (u.toRat.2 : Int) := by
      rw [hp104, show u.toRat.1 * (2 * ((2 ^ 103 : Nat) : Int)) = 2 * (u.toRat.1 * ((2 ^ 103 : Nat) : Int)) by ac_rfl, hu103]
      dsimp only [mOdd]; rw [Int.add_mul (2 * me), Int.mul_assoc 2 me]
    rw [h1, Int.natCast_mul]; ac_rfl
  have hmOdd_ne : mOdd ≠ ((2 ^ 53 : Nat) : Int) := by dsimp only [mOdd]; omega
  -- Split on `mOdd < 2^53` vs `2^53 < mOdd`!
  by_cases hm_lt : mOdd < ((2 ^ 53 : Nat) : Int)
  · -- `mOdd ≤ 2^53 - 1`, so `s ≤ (2^53 - 1) / 2^104 < 2^(-51)` AND `s > -2^(-51)` (and `s ≥ 0` if `kr = 2^52`) -> `y = r` (tie!)
    have hm_le : mOdd ≤ ((2 ^ 53 - 1 : Nat) : Int) := by omega
    have hb := b_sub_104_props
    let b : F64 := Fl.ofBits 0x3cbfffffffffffff
    have hs_le_b := round64_le_of_rat_le mOdd (2 ^ 104) (u.signbit && pi4o2.2.signbit) b (by decide)
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
      (by
        rw [hb.2.2.2.2.1, show (-((-104 : Int) + 53)).toNat = 51 by decide, show ((-104 : Int) + 53).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one]
        have : mOdd.natAbs < 2 ^ 53 := by dsimp only [mOdd]; omega
        have := Nat.mul_lt_mul_of_pos_right this (by decide : 0 < 2 ^ 51)
        simpa only [show 2 ^ 53 * 2 ^ 51 = 2 ^ 104 by decide] using this)
      (by rw [hb.2.2.2.2.2]; dsimp only; exact Int.mul_le_mul_of_nonneg_right hm_le (by decide))
    rw [← hs_rr, hb.2.2.2.2.2] at hs_le_b; dsimp only at hs_le_b
    have hs_lt51 : s.toRat.1 * ((2 ^ 51 : Nat) : Int) < (s.toRat.2 : Int) := by
      have h1 := hs_le_b.2
      have hc : ((2 ^ 53 - 1 : Nat) : Int) < ((2 ^ 53 : Nat) : Int) := by decide
      have hp : ((2 ^ 104 : Nat) : Int) = ((2 ^ 51 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) := by decide
      rw [hp] at h1
      have hlt := Int.mul_lt_mul_of_pos_right hc hds
      have h2 : s.toRat.1 * ((2 ^ 51 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) < (s.toRat.2 : Int) * ((2 ^ 53 : Nat) : Int) := by
        rw [Int.mul_assoc]; rw [Int.mul_comm] at hlt; omega
      exact (Int.mul_lt_mul_right (by decide : (0 : Int) < ((2 ^ 53 : Nat) : Int))).mp h2
    have hs_gt_m51 : -(s.toRat.2 : Int) < s.toRat.1 * ((2 ^ 51 : Nat) : Int) := by
      have herr_s := round64_err_int mOdd (2 ^ 104) (u.signbit && pi4o2.2.signbit) (-51) (by decide) (by decide) (by decide)
        (by
          simp only [show (-(-51 : Int)).toNat = 51 by decide, show (-51 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one]
          have : mOdd.natAbs < 2 ^ 53 := by dsimp only [mOdd]; omega
          have := Nat.mul_lt_mul_of_pos_right this (by decide : 0 < 2 ^ 51)
          simpa only [show 2 ^ 53 * 2 ^ 51 = 2 ^ 104 by decide] using this)
      rw [← hs_rr] at herr_s
      have he := herr_s.2
      simp only [show (54 - (-51 : Int)).toNat = 105 by decide, show ((-51 : Int) - 54).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at he
      have heI := Int.ofNat_le.mpr he; simp only [Int.natCast_mul] at heI
      have hlo_m : -((2 ^ 53 - 4967757600021511 : Nat) : Int) ≤ mOdd := by dsimp only [mOdd]; omega
      have h1 : (mOdd * (s.toRat.2 : Int) - s.toRat.1 * ((2 ^ 104 : Nat) : Int)) * ((2 ^ 105 : Nat) : Int) ≤ ((2 ^ 104 : Nat) : Int) * (s.toRat.2 : Int) := by
        have ha : mOdd * (s.toRat.2 : Int) - s.toRat.1 * ((2 ^ 104 : Nat) : Int) ≤
            ((s.toRat.1 * ((2 ^ 104 : Nat) : Int) - mOdd * (s.toRat.2 : Int)).natAbs : Int) := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ha (by decide)) heI
      have h2 := Int.mul_le_mul_of_nonneg_right hlo_m (Int.mul_nonneg (Int.le_of_lt hds) (by decide : (0 : Int) ≤ ((2 ^ 105 : Nat) : Int)))
      rw [Int.sub_mul] at h1
      have hc : ((2 ^ 104 : Nat) : Int) + ((2 ^ 53 - 4967757600021511 : Nat) : Int) * ((2 ^ 105 : Nat) : Int) < ((2 ^ 53 : Nat) : Int) * ((2 ^ 105 : Nat) : Int) := by decide
      have h3 := Int.mul_lt_mul_of_pos_right hc hds
      have hlt_sc : -(s.toRat.2 : Int) * (((2 ^ 53 : Nat) : Int) * ((2 ^ 105 : Nat) : Int)) <
          s.toRat.1 * ((2 ^ 51 : Nat) : Int) * (((2 ^ 53 : Nat) : Int) * ((2 ^ 105 : Nat) : Int)) := by
        have a1 : s.toRat.1 * ((2 ^ 104 : Nat) : Int) * ((2 ^ 105 : Nat) : Int) =
            s.toRat.1 * ((2 ^ 51 : Nat) : Int) * (((2 ^ 53 : Nat) : Int) * ((2 ^ 105 : Nat) : Int)) := by
          rw [show ((2 ^ 104 : Nat) : Int) = ((2 ^ 51 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) by decide]; ac_rfl
        have a2 : -(s.toRat.2 : Int) * (((2 ^ 53 : Nat) : Int) * ((2 ^ 105 : Nat) : Int)) =
            -(((2 ^ 53 : Nat) : Int) * ((2 ^ 105 : Nat) : Int) * (s.toRat.2 : Int)) := by rw [Int.neg_mul]; congr 1; ac_rfl
        have a3 : -((2 ^ 53 - 4967757600021511 : Nat) : Int) * ((s.toRat.2 : Int) * ((2 ^ 105 : Nat) : Int)) =
            -(((2 ^ 53 - 4967757600021511 : Nat) : Int) * ((2 ^ 105 : Nat) : Int) * (s.toRat.2 : Int)) := by rw [Int.neg_mul]; congr 1; ac_rfl
        have a4 : mOdd * ((s.toRat.2 : Int) * ((2 ^ 105 : Nat) : Int)) = mOdd * (s.toRat.2 : Int) * ((2 ^ 105 : Nat) : Int) := by ac_rfl
        rw [a1] at h1; rw [a3, a4] at h2; rw [Int.add_mul] at h3; rw [a2]; omega
      exact (Int.mul_lt_mul_right (by decide : (0 : Int) < ((2 ^ 53 : Nat) : Int) * ((2 ^ 105 : Nat) : Int))).mp hlt_sc
    -- Conclude `y = add_float r s = r`!
    have hy_eq_r : y.toRat.1 * (r.toRat.2 : Int) = r.toRat.1 * (y.toRat.2 : Int) := by
      have hy_rr : y = Fl.roundRat (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int))
          (r.toRat.2 * s.toRat.2) (r.signbit && s.signbit) := by
        rw [hy_rs]; exact add_float_eq r s hr_fin hs_fin
      by_cases hs0 : 0 ≤ s.toRat.1
      · have hcell := round64_cell_lo_pos kr 50 hkr_lo (by omega) (by decide)
          (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) (r.toRat.2 * s.toRat.2)
          (r.signbit && s.signbit) (Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin))
          (by
            rw [Int.mul_add, Int.add_mul]
            have a1 : 4 * (r.toRat.1 * (s.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) = 4 * (kr : Int) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
              calc _ = 4 * (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (s.toRat.2 : Int) := by ac_rfl
                _ = _ := by rw [hr_grid50, Int.natCast_mul]; ac_rfl
            have a2 : 0 ≤ 4 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) :=
              Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg hs0 (Int.le_of_lt hdr))) (by decide)
            have hpos : (0 : Int) < ((r.toRat.2 * s.toRat.2 : Nat) : Int) := Int.natCast_pos.mpr (Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin))
            rw [a1, Int.ofNat_sub (by omega : 1 ≤ 4 * kr), Int.natCast_mul 4 kr, show ((4 : Nat) : Int) = 4 from rfl,
              show ((1 : Nat) : Int) = 1 from rfl, Int.sub_mul, Int.one_mul]; omega)
          (by
            rw [Int.mul_add, Int.add_mul]
            have a1 : 2 * (r.toRat.1 * (s.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) = 2 * (kr : Int) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
              calc _ = 2 * (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (s.toRat.2 : Int) := by ac_rfl
                _ = _ := by rw [hr_grid50, Int.natCast_mul]; ac_rfl
            have a2 : 2 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) < ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
              have h1 := Int.mul_lt_mul_of_pos_right hs_lt51 hdr
              rw [Int.natCast_mul]
              have s1 : 2 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) = s.toRat.1 * ((2 ^ 51 : Nat) : Int) * (r.toRat.2 : Int) := by
                rw [show ((2 ^ 51 : Nat) : Int) = 2 * ((2 ^ 50 : Nat) : Int) by decide]; ac_rfl
              rw [s1, Int.mul_comm (r.toRat.2 : Int)]; exact h1
            rw [a1, Int.natCast_add (2 * kr) 1, Int.natCast_mul 2 kr, show ((2 : Nat) : Int) = 2 from rfl,
              show ((1 : Nat) : Int) = 1 from rfl, Int.add_mul, Int.one_mul]; omega)
        rw [← hy_rr] at hcell
        apply Int.eq_of_mul_eq_mul_right (by decide : ((2 ^ 50 : Nat) : Int) ≠ 0)
        calc y.toRat.1 * (r.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) = (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (r.toRat.2 : Int) := by ac_rfl
          _ = ((kr : Int) * (r.toRat.2 : Int)) * (y.toRat.2 : Int) := by rw [hcell.2]; ac_rfl
          _ = _ := by rw [← hr_grid50]; ac_rfl
      · -- `s < 0`: must have `kr > 2^52` (since at `kr = 2^52`, `mOdd ≥ -2^52 + 4967757600021511 > 0` so `s ≥ 0`)!
        have hkr_gt : 2 ^ 52 < kr := by
          by_cases h : 2 ^ 52 < kr; · exact h
          · exfalso
            have hkr_eq : kr = 2 ^ 52 := by omega
            have hme_ge := hme_kr4 hkr_eq
            have hm_pos : 0 < mOdd := by dsimp only [mOdd]; omega
            -- Positive `mOdd` rounds to `0 ≤ s.toRat.1`!
            have hrr_s := hs_rr
            have herr_s := round64_err_int mOdd (2 ^ 104) (u.signbit && pi4o2.2.signbit) (-51) (by decide) (by decide) (by decide)
              (by
                simp only [show (-(-51 : Int)).toNat = 51 by decide, show (-51 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one]
                have : mOdd.natAbs < 2 ^ 53 := by dsimp only [mOdd]; omega
                have := Nat.mul_lt_mul_of_pos_right this (by decide : 0 < 2 ^ 51)
                simpa only [show 2 ^ 53 * 2 ^ 51 = 2 ^ 104 by decide] using this)
            rw [← hrr_s] at herr_s
            have he := herr_s.2
            simp only [show (54 - (-51 : Int)).toNat = 105 by decide, show ((-51 : Int) - 54).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at he
            have heI := Int.ofNat_le.mpr he; simp only [Int.natCast_mul] at heI
            have hm_ge_big : 2 ≤ mOdd := by dsimp only [mOdd]; omega
            have h1 : (mOdd * (s.toRat.2 : Int) - s.toRat.1 * ((2 ^ 104 : Nat) : Int)) * ((2 ^ 105 : Nat) : Int) ≤ ((2 ^ 104 : Nat) : Int) * (s.toRat.2 : Int) := by
              have ha : mOdd * (s.toRat.2 : Int) - s.toRat.1 * ((2 ^ 104 : Nat) : Int) ≤
                  ((s.toRat.1 * ((2 ^ 104 : Nat) : Int) - mOdd * (s.toRat.2 : Int)).natAbs : Int) := by omega
              exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ha (by decide)) heI
            have h2 := Int.mul_le_mul_of_nonneg_right hm_ge_big (Int.mul_nonneg (Int.le_of_lt hds) (by decide : (0 : Int) ≤ ((2 ^ 105 : Nat) : Int)))
            rw [Int.sub_mul] at h1
            have hs_neg_m : s.toRat.1 * ((2 ^ 104 : Nat) : Int) * ((2 ^ 105 : Nat) : Int) ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg (Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by decide)) (by decide)
            have hbig : ((2 ^ 104 : Nat) : Int) * (s.toRat.2 : Int) < 2 * ((s.toRat.2 : Int) * ((2 ^ 105 : Nat) : Int)) := by
              have hc : ((2 ^ 104 : Nat) : Int) < 2 * ((2 ^ 105 : Nat) : Int) := by decide
              have := Int.mul_lt_mul_of_pos_right hc hds
              have a1 : 2 * ((2 ^ 105 : Nat) : Int) * (s.toRat.2 : Int) = 2 * ((s.toRat.2 : Int) * ((2 ^ 105 : Nat) : Int)) := by ac_rfl
              rw [a1] at this; exact this
            have a2 : mOdd * ((s.toRat.2 : Int) * ((2 ^ 105 : Nat) : Int)) = mOdd * (s.toRat.2 : Int) * ((2 ^ 105 : Nat) : Int) := by ac_rfl
            rw [a2] at h2; omega
        have hcell := round64_cell_hi_pos (kr - 1) 50 (by omega) (by omega) (by decide) (by decide)
          (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) (r.toRat.2 * s.toRat.2)
          (r.signbit && s.signbit) (Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin))
          (by
            rw [Int.mul_add, Int.add_mul]
            have a1 : 2 * (r.toRat.1 * (s.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) = 2 * (kr : Int) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
              calc _ = 2 * (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (s.toRat.2 : Int) := by ac_rfl
                _ = _ := by rw [hr_grid50, Int.natCast_mul]; ac_rfl
            have a2 : -((r.toRat.2 * s.toRat.2 : Nat) : Int) < 2 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) := by
              have h1 := Int.mul_lt_mul_of_pos_right hs_gt_m51 hdr
              rw [Int.natCast_mul]
              have s1 : 2 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) = s.toRat.1 * ((2 ^ 51 : Nat) : Int) * (r.toRat.2 : Int) := by
                rw [show ((2 ^ 51 : Nat) : Int) = 2 * ((2 ^ 50 : Nat) : Int) by decide]; ac_rfl
              rw [s1]; rw [Int.neg_mul] at h1; rw [Int.mul_comm (r.toRat.2 : Int)]; exact h1
            rw [a1]; have hc : ((2 * (kr - 1) + 1 : Nat) : Int) = 2 * (kr : Int) - 1 := by omega
            rw [hc, Int.sub_mul, Int.one_mul]; omega)
          (by
            rw [Int.mul_add, Int.add_mul]
            have a1 : 4 * (r.toRat.1 * (s.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) = 4 * (kr : Int) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
              calc _ = 4 * (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (s.toRat.2 : Int) := by ac_rfl
                _ = _ := by rw [hr_grid50, Int.natCast_mul]; ac_rfl
            have a2 : 4 * (s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) < 0 :=
              Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_pos_of_neg (by decide) (Int.mul_neg_of_neg_of_pos (by omega) hdr)) (by decide)
            have hpos : (0 : Int) < ((r.toRat.2 * s.toRat.2 : Nat) : Int) := Int.natCast_pos.mpr (Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin))
            rw [a1]; have hc : ((4 * (kr - 1 + 1) + 1 : Nat) : Int) = 4 * (kr : Int) + 1 := by omega
            rw [hc, Int.add_mul, Int.one_mul]; omega)
        rw [show kr - 1 + 1 = kr by omega, ← hy_rr] at hcell
        apply Int.eq_of_mul_eq_mul_right (by decide : ((2 ^ 50 : Nat) : Int) ≠ 0)
        calc y.toRat.1 * (r.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) = (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (r.toRat.2 : Int) := by ac_rfl
          _ = ((kr : Int) * (r.toRat.2 : Int)) * (y.toRat.2 : Int) := by rw [hcell.2]; ac_rfl
          _ = _ := by rw [← hr_grid50]; ac_rfl
    exact noWorseErr_of_toRat_eq x y r (-1) hx hy_fin hr_fin hy_eq_r
  · -- `2^53 < mOdd`, i.e., `2^53 + 1 ≤ mOdd`, so `x + 2π > r + 2^(-51)` AND `y ∈ {r, r + 2^(-50)}`!
    have hm_ge : ((2 ^ 53 + 1 : Nat) : Int) ≤ mOdd := by omega
    have hm_hi : mOdd ≤ ((2 ^ 53 + 4967757600021511 : Nat) : Int) := by dsimp only [mOdd]; omega
    -- Bound `s`: `2^(-51) ≤ s < 2^(-50)` (via `round64_err_int` at `e = -50`)!
    have hs_bounds : (s.toRat.2 : Int) ≤ s.toRat.1 * ((2 ^ 51 : Nat) : Int) ∧
        s.toRat.1 * ((2 ^ 50 : Nat) : Int) < (s.toRat.2 : Int) := by
      have herr_s := round64_err_int mOdd (2 ^ 104) (u.signbit && pi4o2.2.signbit) (-50) (by decide) (by decide) (by decide)
        (by
          simp only [show (-(-50 : Int)).toNat = 50 by decide, show (-50 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one]
          have h1 : mOdd.natAbs ≤ 2 ^ 53 + 4967757600021511 := by omega
          have hc : (2 ^ 53 + 4967757600021511) * 2 ^ 50 < 2 ^ 104 := by decide +kernel
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 50) h1) hc)
      rw [← hs_rr] at herr_s
      have he := herr_s.2
      simp only [show (54 - (-50 : Int)).toNat = 104 by decide, show ((-50 : Int) - 54).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at he
      have heI := Int.ofNat_le.mpr he; simp only [Int.natCast_mul] at heI
      have hlo1 : (mOdd * (s.toRat.2 : Int) - s.toRat.1 * ((2 ^ 104 : Nat) : Int)) * ((2 ^ 104 : Nat) : Int) ≤ ((2 ^ 104 : Nat) : Int) * (s.toRat.2 : Int) := by
        have ha : mOdd * (s.toRat.2 : Int) - s.toRat.1 * ((2 ^ 104 : Nat) : Int) ≤
            ((s.toRat.1 * ((2 ^ 104 : Nat) : Int) - mOdd * (s.toRat.2 : Int)).natAbs : Int) := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ha (by decide)) heI
      have hhi1 : (s.toRat.1 * ((2 ^ 104 : Nat) : Int) - mOdd * (s.toRat.2 : Int)) * ((2 ^ 104 : Nat) : Int) ≤ ((2 ^ 104 : Nat) : Int) * (s.toRat.2 : Int) := by
        have ha : s.toRat.1 * ((2 ^ 104 : Nat) : Int) - mOdd * (s.toRat.2 : Int) ≤
            ((s.toRat.1 * ((2 ^ 104 : Nat) : Int) - mOdd * (s.toRat.2 : Int)).natAbs : Int) := by omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ha (by decide)) heI
      have hlo2 : mOdd * (s.toRat.2 : Int) - s.toRat.1 * ((2 ^ 104 : Nat) : Int) ≤ (s.toRat.2 : Int) :=
        (Int.mul_le_mul_right (by decide : (0 : Int) < ((2 ^ 104 : Nat) : Int))).mp (by rw [Int.mul_comm ((2 ^ 104 : Nat) : Int)] at hlo1; exact hlo1)
      have hhi2 : s.toRat.1 * ((2 ^ 104 : Nat) : Int) - mOdd * (s.toRat.2 : Int) ≤ (s.toRat.2 : Int) :=
        (Int.mul_le_mul_right (by decide : (0 : Int) < ((2 ^ 104 : Nat) : Int))).mp (by rw [Int.mul_comm ((2 ^ 104 : Nat) : Int)] at hhi1; exact hhi1)
      constructor
      · apply (Int.mul_le_mul_right (by decide : (0 : Int) < ((2 ^ 53 : Nat) : Int))).mp
        have hp : ((2 ^ 51 : Nat) : Int) * ((2 ^ 53 : Nat) : Int) = ((2 ^ 104 : Nat) : Int) := by decide
        rw [Int.mul_assoc, hp]
        have h1 := Int.mul_le_mul_of_nonneg_right hm_ge (Int.le_of_lt hds)
        rw [Int.natCast_add (2 ^ 53) 1, show ((1 : Nat) : Int) = 1 from rfl, Int.add_mul, Int.one_mul] at h1
        have s1 : (s.toRat.2 : Int) * ((2 ^ 53 : Nat) : Int) = ((2 ^ 53 : Nat) : Int) * (s.toRat.2 : Int) := Int.mul_comm _ _
        rw [s1]; omega
      · apply (Int.mul_lt_mul_right (by decide : (0 : Int) < ((2 ^ 54 : Nat) : Int))).mp
        have hp : ((2 ^ 50 : Nat) : Int) * ((2 ^ 54 : Nat) : Int) = ((2 ^ 104 : Nat) : Int) := by decide
        rw [Int.mul_assoc, hp]
        have h1 := Int.mul_le_mul_of_nonneg_right hm_hi (Int.le_of_lt hds)
        have hc : ((2 ^ 53 + 4967757600021511 : Nat) : Int) + 1 < ((2 ^ 54 : Nat) : Int) := by decide
        have h2 := Int.mul_lt_mul_of_pos_right hc hds
        rw [Int.add_mul, Int.one_mul] at h2
        have s1 : (s.toRat.2 : Int) * ((2 ^ 54 : Nat) : Int) = ((2 ^ 54 : Nat) : Int) * (s.toRat.2 : Int) := Int.mul_comm _ _
        rw [s1]; omega
    -- Prove `y = r` OR `y = (kr + 1) * 2^(-50)`!
    have hy_rr : y = Fl.roundRat (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) (r.toRat.2 * s.toRat.2) (r.signbit && s.signbit) := by
      rw [hy_rs]; exact add_float_eq r s hr_fin hs_fin
    have hy_cell : y.toRat.1 * ((2 ^ 50 : Nat) : Int) = (kr : Int) * (y.toRat.2 : Int) ∨
        y.toRat.1 * ((2 ^ 50 : Nat) : Int) = ((kr + 1 : Nat) : Int) * (y.toRat.2 : Int) := by
      have herr_y := round64_err_int (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int))
        (r.toRat.2 * s.toRat.2) (r.signbit && s.signbit) 3 (Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin)) (by decide) (by decide)
        (by
          simp only [show (-(3 : Int)).toNat = 0 by decide, show (3 : Int).toNat = 3 by decide, Nat.pow_zero, Nat.mul_one]
          have hr_lt7 : r.toRat.1 * ((2 ^ 50 : Nat) : Int) ≤ 7074237752028440 * (r.toRat.2 : Int) := hr_pos_le.2
          have hsum_pos : 0 < r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int) := by
            have h1 : 0 < r.toRat.1 * (s.toRat.2 : Int) := Int.mul_pos hr_pos_le.1 hds
            have h2 : 0 ≤ s.toRat.1 * (r.toRat.2 : Int) := by
              have hs_pos : 0 < s.toRat.1 := by
                by_cases h : 0 < s.toRat.1; · exact h
                · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show s.toRat.1 ≤ 0 by omega) (by decide : (0 : Int) ≤ ((2 ^ 51 : Nat) : Int)); omega
              exact Int.mul_nonneg (Int.le_of_lt hs_pos) (Int.le_of_lt hdr)
            omega
          have hsum_hi : (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) <
              (7074237752028440 + 1 : Int) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
            rw [Int.add_mul]
            have a1 : r.toRat.1 * (s.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) ≤ 7074237752028440 * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
              have := Int.mul_le_mul_of_nonneg_right hr_lt7 (Int.le_of_lt hds)
              rw [Int.natCast_mul]; calc _ = r.toRat.1 * ((2 ^ 50 : Nat) : Int) * (s.toRat.2 : Int) := by ac_rfl
                _ ≤ _ := this
                _ = _ := by ac_rfl
            have a2 : s.toRat.1 * (r.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) < ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
              have := Int.mul_lt_mul_of_pos_right hs_bounds.2 hdr
              rw [Int.natCast_mul, Int.mul_comm (r.toRat.2 : Int)]
              calc _ = s.toRat.1 * ((2 ^ 50 : Nat) : Int) * (r.toRat.2 : Int) := by ac_rfl
                _ < _ := this
            rw [Int.add_mul, Int.one_mul]; omega
          have hc : (7074237752028440 + 1 : Int) < 8 * ((2 ^ 50 : Nat) : Int) := by decide
          have hlt8 := Int.mul_lt_mul_of_pos_right hc (Int.natCast_pos.mpr (Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin)))
          have hlt_n : r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int) <
              8 * ((r.toRat.2 * s.toRat.2 : Nat) : Int) :=
            (Int.mul_lt_mul_right (by decide : (0 : Int) < ((2 ^ 50 : Nat) : Int))).mp
              (by have s1 : 8 * ((2 ^ 50 : Nat) : Int) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) =
                    8 * ((r.toRat.2 * s.toRat.2 : Nat) : Int) * ((2 ^ 50 : Nat) : Int) := by ac_rfl
                  rw [s1] at hlt8; omega)
          omega)
      rw [← hy_rr] at herr_y
      have he := herr_y.2
      simp only [show (54 - (3 : Int)).toNat = 51 by decide, show ((3 : Int) - 54).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at he
      have heI := Int.ofNat_le.mpr he; simp only [Int.natCast_mul] at heI
      have hdy : (0 : Int) < (y.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos y hy_fin)
      have hDrsI : (0 : Int) < ((r.toRat.2 * s.toRat.2 : Nat) : Int) := Int.natCast_pos.mpr (Nat.mul_pos (den_pos r hr_fin) (den_pos s hs_fin))
      -- `r + s ≥ kr * 2^(-50) + 2^(-51)` and `|y - (r + s)| ≤ 2^(-51)` => `y ≥ kr * 2^(-50)`!
      have hy_ge : (kr : Int) * (y.toRat.2 : Int) ≤ y.toRat.1 * ((2 ^ 50 : Nat) : Int) := by
        have h1 : ((r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) * (y.toRat.2 : Int) -
            y.toRat.1 * ((r.toRat.2 * s.toRat.2 : Nat) : Int)) * ((2 ^ 51 : Nat) : Int) ≤
            ((r.toRat.2 * s.toRat.2 : Nat) : Int) * (y.toRat.2 : Int) := by
          have ha : (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) * (y.toRat.2 : Int) -
              y.toRat.1 * ((r.toRat.2 * s.toRat.2 : Nat) : Int) ≤
              ((y.toRat.1 * ((r.toRat.2 * s.toRat.2 : Nat) : Int) -
              (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) * (y.toRat.2 : Int)).natAbs : Int) := by omega
          have := Int.le_trans (Int.mul_le_mul_of_nonneg_right ha (by decide)) heI
          rw [Int.natCast_mul]; exact this
        have h2 := Int.mul_le_mul_of_nonneg_right hs_bounds.1 (Int.mul_nonneg (Int.le_of_lt hdr) (Int.le_of_lt hdy))
        rw [Int.sub_mul, Int.add_mul, Int.add_mul] at h1
        have hp51 : ((2 ^ 51 : Nat) : Int) = 2 * ((2 ^ 50 : Nat) : Int) := by decide
        have s1 : r.toRat.1 * (s.toRat.2 : Int) * (y.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int) =
            2 * ((kr : Int) * (y.toRat.2 : Int)) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
          rw [hp51, Int.natCast_mul]
          calc _ = 2 * (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * ((s.toRat.2 : Int) * (y.toRat.2 : Int)) := by ac_rfl
            _ = 2 * ((kr : Int) * (r.toRat.2 : Int)) * ((s.toRat.2 : Int) * (y.toRat.2 : Int)) := by rw [hr_grid50]
            _ = _ := by ac_rfl
        have s2 : s.toRat.1 * (r.toRat.2 : Int) * (y.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int) =
            s.toRat.1 * ((2 ^ 51 : Nat) : Int) * ((r.toRat.2 : Int) * (y.toRat.2 : Int)) := by ac_rfl
        have s3 : (s.toRat.2 : Int) * ((r.toRat.2 : Int) * (y.toRat.2 : Int)) = ((r.toRat.2 * s.toRat.2 : Nat) : Int) * (y.toRat.2 : Int) := by
          rw [Int.natCast_mul]; ac_rfl
        have s4 : y.toRat.1 * ((r.toRat.2 * s.toRat.2 : Nat) : Int) * ((2 ^ 51 : Nat) : Int) =
            2 * (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by rw [hp51]; ac_rfl
        rw [s1, s2, s4] at h1; rw [s3] at h2
        have hle2 := (Int.mul_le_mul_right hDrsI).mp (by omega : 2 * ((kr : Int) * (y.toRat.2 : Int)) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) ≤ 2 * (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * ((r.toRat.2 * s.toRat.2 : Nat) : Int))
        omega
      -- `r + s < (kr + 1) * 2^(-50)` and `|y - (r + s)| ≤ 2^(-51)` => `y < (kr + 2) * 2^(-50)` => `y ≤ (kr + 1) * 2^(-50)`!
      have hy_le : y.toRat.1 * ((2 ^ 50 : Nat) : Int) ≤ ((kr + 1 : Nat) : Int) * (y.toRat.2 : Int) := by
        apply no_f64_between_cell_pos_lt (kr + 1) 50 (by omega) (by omega) (by decide) y hy_fin
        have h1 : (y.toRat.1 * ((r.toRat.2 * s.toRat.2 : Nat) : Int) -
            (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) * (y.toRat.2 : Int)) * ((2 ^ 51 : Nat) : Int) ≤
            ((r.toRat.2 * s.toRat.2 : Nat) : Int) * (y.toRat.2 : Int) := by
          have ha : y.toRat.1 * ((r.toRat.2 * s.toRat.2 : Nat) : Int) -
              (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) * (y.toRat.2 : Int) ≤
              ((y.toRat.1 * ((r.toRat.2 * s.toRat.2 : Nat) : Int) -
              (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) * (y.toRat.2 : Int)).natAbs : Int) := by omega
          have := Int.le_trans (Int.mul_le_mul_of_nonneg_right ha (by decide)) heI
          rw [Int.natCast_mul]; exact this
        have h2 := Int.mul_lt_mul_of_pos_right hs_bounds.2 (Int.mul_pos (by decide : (0 : Int) < 2) (Int.mul_pos hdr hdy))
        rw [Int.sub_mul, Int.add_mul, Int.add_mul] at h1
        have hp51 : ((2 ^ 51 : Nat) : Int) = 2 * ((2 ^ 50 : Nat) : Int) := by decide
        have s1 : r.toRat.1 * (s.toRat.2 : Int) * (y.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int) =
            2 * ((kr : Int) * (y.toRat.2 : Int)) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
          rw [hp51, Int.natCast_mul]
          calc _ = 2 * (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * ((s.toRat.2 : Int) * (y.toRat.2 : Int)) := by ac_rfl
            _ = 2 * ((kr : Int) * (r.toRat.2 : Int)) * ((s.toRat.2 : Int) * (y.toRat.2 : Int)) := by rw [hr_grid50]
            _ = _ := by ac_rfl
        have s2 : s.toRat.1 * (r.toRat.2 : Int) * (y.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int) =
            s.toRat.1 * ((2 ^ 50 : Nat) : Int) * (2 * ((r.toRat.2 : Int) * (y.toRat.2 : Int))) := by rw [hp51]; ac_rfl
        have s3 : (s.toRat.2 : Int) * (2 * ((r.toRat.2 : Int) * (y.toRat.2 : Int))) = 2 * (((r.toRat.2 * s.toRat.2 : Nat) : Int) * (y.toRat.2 : Int)) := by
          rw [Int.natCast_mul]; ac_rfl
        have s4 : y.toRat.1 * ((r.toRat.2 * s.toRat.2 : Nat) : Int) * ((2 ^ 51 : Nat) : Int) =
            2 * (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by rw [hp51]; ac_rfl
        rw [s1, s2, s4] at h1; rw [s3] at h2
        have hlt2 : 2 * (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) <
            2 * (((kr + 1 + 1 : Nat) : Int) * (y.toRat.2 : Int)) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) := by
          have s5 : 2 * (((kr + 1 + 1 : Nat) : Int) * (y.toRat.2 : Int)) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) =
              2 * ((kr : Int) * (y.toRat.2 : Int)) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) +
              4 * (((r.toRat.2 * s.toRat.2 : Nat) : Int) * (y.toRat.2 : Int)) := by
            rw [Int.natCast_add (kr + 1) 1, Int.natCast_add kr 1, show ((1 : Nat) : Int) = 1 from rfl]
            rw [Int.add_mul ((kr : Int) + 1), Int.add_mul (kr : Int), Int.one_mul, Int.mul_add 2, Int.mul_add 2, Int.add_mul, Int.add_mul]
            have sc : 2 * (y.toRat.2 : Int) * ((r.toRat.2 * s.toRat.2 : Nat) : Int) =
                2 * (((r.toRat.2 * s.toRat.2 : Nat) : Int) * (y.toRat.2 : Int)) := by ac_rfl
            rw [sc]; omega
          have hp := Int.mul_pos hDrsI hdy
          rw [s5]; omega
        have := (Int.mul_lt_mul_right hDrsI).mp hlt2; omega
      by_cases heq : y.toRat.1 * ((2 ^ 50 : Nat) : Int) = (kr : Int) * (y.toRat.2 : Int)
      · exact Or.inl heq
      · have hge1 := no_f64_between_cell_pos kr 50 hkr_lo (by omega) (by decide) y hy_fin (by omega)
        exact Or.inr (by omega)
    rcases hy_cell with hy_r | hy_next
    · apply noWorseErr_of_toRat_eq x y r (-1) hx hy_fin hr_fin
      apply Int.eq_of_mul_eq_mul_right (by decide : ((2 ^ 50 : Nat) : Int) ≠ 0)
      calc y.toRat.1 * (r.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) = (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (r.toRat.2 : Int) := by ac_rfl
        _ = ((kr : Int) * (r.toRat.2 : Int)) * (y.toRat.2 : Int) := by rw [hy_r]; ac_rfl
        _ = _ := by rw [← hr_grid50]; ac_rfl
    · -- `r = kr * 2^(-50)`, `y = (kr + 1) * 2^(-50)`, so `r < y` and `r + y = (2*kr + 1) * 2^(-50) < 2 * (x + twoPiLo)`!
      apply noWorseErr_of_bracket x y r (-1) hx hy_fin hr_fin
      · intro hgt
        exfalso
        have h1 := Int.mul_lt_mul_of_pos_right hgt (by decide : (0 : Int) < ((2 ^ 50 : Nat) : Int))
        have s1 : y.toRat.1 * (r.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) = ((kr + 1 : Nat) : Int) * (y.toRat.2 : Int) * (r.toRat.2 : Int) := by
          calc _ = (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (r.toRat.2 : Int) := by ac_rfl
            _ = _ := by rw [hy_next]
        have s2 : r.toRat.1 * (y.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) = (kr : Int) * (y.toRat.2 : Int) * (r.toRat.2 : Int) := by
          calc _ = (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (y.toRat.2 : Int) := by ac_rfl
            _ = _ := by rw [hr_grid50]; ac_rfl
        rw [s1, s2, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_mul] at h1
        have := Int.mul_pos (Int.natCast_pos.mpr (den_pos y hy_fin)) hdr; omega
      · intro _
        have htpHi : twoPiProdHi (-1) = -twoPiLo := by unfold twoPiProdHi; decide +kernel
        rw [htpHi, Int.neg_mul, int_sub_neg]
        -- Need `(r + y) * x.2 * 2^piCertBits < 2 * (x.1 * 2^piCertBits + twoPiLo * x.2) * y.2 * r.2`!
        -- Recall `x = mx103 / 2^103`, `r = kr / 2^50`, `y = (kr + 1) / 2^50`,
        -- `2 * (x + pi4o2.1 + pi4o2.2) = (2 * kr + mOdd / 2^53) / 2^50 ≥ (2 * kr + 1 + 2^(-53)) / 2^50`!
        -- And `twoPiLo / 2^piCertBits > (pi4o2.1 + pi4o2.2) - 2^(-105)`!
        have hpi_gap : ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int) <
            twoPiLo + ((2 ^ (piCertBits - 105) : Nat) : Int) := by decide +kernel
        have hdy : (0 : Int) < (y.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos y hy_fin)
        have hsum_ry : (r.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int) =
            (2 * (kr : Int) + 1) * ((y.toRat.2 * r.toRat.2 : Nat) : Int) := by
          rw [Int.add_mul, Int.natCast_mul]
          have s1 : r.toRat.1 * (y.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) = (kr : Int) * ((y.toRat.2 : Int) * (r.toRat.2 : Int)) := by
            calc _ = (r.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (y.toRat.2 : Int) := by ac_rfl
              _ = _ := by rw [hr_grid50]; ac_rfl
          have s2 : y.toRat.1 * (r.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) = ((kr + 1 : Nat) : Int) * ((y.toRat.2 : Int) * (r.toRat.2 : Int)) := by
            calc _ = (y.toRat.1 * ((2 ^ 50 : Nat) : Int)) * (r.toRat.2 : Int) := by ac_rfl
              _ = _ := by rw [hy_next]; ac_rfl
          rw [s1, s2, Int.natCast_add kr 1, show ((1 : Nat) : Int) = 1 from rfl, Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_assoc 2]; omega
        have hx_1232 : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) = mx103 * ((2 ^ (piCertBits - 103) : Nat) : Int) * (x.toRat.2 : Int) := by
          rw [pow_103_piCert, ← Int.mul_assoc, hx_grid103]
          exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        have hmx_id : 2 * mx103 + ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) =
            (2 * (kr : Int)) * ((2 ^ 53 : Nat) : Int) + mOdd := by
          dsimp only [mOdd, me]
          rw [Int.natCast_add, Int.natCast_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
          have hp : 2 * ((2 ^ 53 : Nat) : Int) = ((2 ^ 54 : Nat) : Int) := by decide
          have s1 : 2 * (7074237752028440 * ((2 ^ 53 : Nat) : Int)) = 7074237752028440 * ((2 ^ 54 : Nat) : Int) := by
            rw [← hp]; ac_rfl
          have s2 : 2 * ((kr : Int) * ((2 ^ 53 : Nat) : Int)) = (2 * (kr : Int)) * ((2 ^ 53 : Nat) : Int) := by ac_rfl
          rw [s1, s2]; omega
        have h_inner : (2 * (kr : Int) + 1) * ((2 ^ (piCertBits - 50) : Nat) : Int) <
            2 * (mx103 * ((2 ^ (piCertBits - 103) : Nat) : Int) + twoPiLo) := by
          have h3 := congrArg (fun v => v * ((2 ^ (piCertBits - 103) : Nat) : Int)) hmx_id
          rw [Int.add_mul (2 * mx103)] at h3
          have h4 : (2 * (kr : Int) + 1) * ((2 ^ (piCertBits - 50) : Nat) : Int) + ((2 ^ (piCertBits - 103) : Nat) : Int) ≤
              ((2 * (kr : Int)) * ((2 ^ 53 : Nat) : Int) + mOdd) * ((2 ^ (piCertBits - 103) : Nat) : Int) := by
            have hm1 := Int.mul_le_mul_of_nonneg_right hm_ge (Int.natCast_nonneg (2 ^ (piCertBits - 103)))
            rw [Int.natCast_add (2 ^ 53) 1, Int.natCast_one, Int.add_mul, Int.one_mul] at hm1
            rw [pow_53_103_50, Int.add_mul, Int.one_mul, Int.add_mul, ← Int.mul_assoc (2 * (kr : Int))]; omega
          have h5 := Int.mul_lt_mul_of_pos_left hpi_gap (by decide : (0 : Int) < 2)
          rw [Int.mul_add] at h5
          have s1 : 2 * (((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((2 ^ (piCertBits - 104) : Nat) : Int)) =
              ((7074237752028440 * 2 ^ 54 + 4967757600021511 : Nat) : Int) * ((2 ^ (piCertBits - 103) : Nat) : Int) := by
            rw [pow_103_2_104]
            exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = b * (a * c)) _ _ _
          have s2 : 2 * ((2 ^ (piCertBits - 105) : Nat) : Int) < ((2 ^ (piCertBits - 103) : Nat) : Int) := by decide +kernel
          have s3 : 2 * mx103 * ((2 ^ (piCertBits - 103) : Nat) : Int) = 2 * (mx103 * ((2 ^ (piCertBits - 103) : Nat) : Int)) :=
            Int.mul_assoc _ _ _
          rw [s1] at h5; rw [s3] at h3; rw [Int.mul_add]; omega
        have hmul := Int.mul_lt_mul_of_pos_right h_inner (Int.mul_pos hdx (Int.mul_pos hdy hdr))
        have hL : (r.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (r.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
            (2 * (kr : Int) + 1) * ((2 ^ (piCertBits - 50) : Nat) : Int) * ((x.toRat.2 : Int) * ((y.toRat.2 : Int) * (r.toRat.2 : Int))) := by
          rw [Int.natCast_mul x.toRat.2, ← pow_50_piCert]
          calc _ = ((r.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (r.toRat.2 : Int)) * ((2 ^ 50 : Nat) : Int)) * ((x.toRat.2 : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int)) :=
                (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * (b * (c * d)) = a * c * (b * d)) _ _ _ _
            _ = ((2 * (kr : Int) + 1) * ((y.toRat.2 * r.toRat.2 : Nat) : Int)) * ((x.toRat.2 : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int)) := by rw [hsum_ry]
            _ = _ := by rw [Int.natCast_mul y.toRat.2]; exact (fun a b c d e : Int => by ac_rfl : ∀ a b c d e : Int, a * (b * c) * (d * e) = a * e * (d * (b * c))) _ _ _ _ _
        have hR : 2 * (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) + twoPiLo * (x.toRat.2 : Int)) * ((y.toRat.2 * r.toRat.2 : Nat) : Int) =
            2 * (mx103 * ((2 ^ (piCertBits - 103) : Nat) : Int) + twoPiLo) * ((x.toRat.2 : Int) * ((y.toRat.2 : Int) * (r.toRat.2 : Int))) := by
          rw [hx_1232, ← Int.add_mul, Int.natCast_mul y.toRat.2]
          exact (fun a b c d e : Int => by ac_rfl : ∀ a b c d e : Int, a * (b * c) * (d * e) = a * b * (c * (d * e))) _ _ _ _ _
        rw [hL, hR]; exact hmul

/-- Full accuracy proof on the negative wrap interval `(-pi4o2.1, 0)` for `rem2piDown`. -/
theorem rem2piDown_wrap_accuracy (x : F64) (hx : x.isfinite = true)
    (hneg : le_float (zero_float .f64) x = false)
    (hlo : lt_float (neg_float pi4o2.1) x = true) :
    let y := rem2piDown x
    let z := mod_AbstractFloat x pi4o2.1
    y.isfinite = true ∧ z.isfinite = true ∧ ExactDownQ x (-1) ∧ NoWorseErr x y z (-1) := by
  have hpi := pi4o2_const
  have hnpi := npi4o2_const
  have hz0 := zero_const
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
  have hx_neg : x.toRat.1 < 0 := by
    by_cases h : x.toRat.1 < 0; · exact h
    · exfalso
      have hle := (le_rat_iff (zero_float .f64) x hz0.1 hx).mpr
        (by rw [hz0.2.1, Int.zero_mul]; exact Int.mul_nonneg (by omega) (Int.natCast_nonneg _))
      rw [hle] at hneg; exact Bool.false_ne_true hneg.symm
  have hx_gt : -7074237752028440 * (x.toRat.2 : Int) < x.toRat.1 * ((2 ^ 50 : Nat) : Int) := by
    have h := (lt_rat_iff (neg_float pi4o2.1) x hnpi.1 hx).mp hlo; rw [hnpi.2.2.1] at h; exact h
  have hx_lt_hi : lt_float x pi4o2.1 = true :=
    (lt_rat_iff x pi4o2.1 hx hpi.1).mpr (by rw [hpi.2.2.1]; dsimp only; omega)
  have hx_mag : x.magnitude < pi4o2.1.magnitude := by
    by_cases h : x.magnitude < pi4o2.1.magnitude; · exact h
    · exfalso
      have hle := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 pi4o2.1 x hpi.1 hx (Nat.not_lt.mp h)
      rw [hpi.2.2.1] at hle; dsimp only at hle
      change 7074237752028440 * x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 50 at hle
      have hI := Int.ofNat_le.mpr hle
      simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hx_neg), Int.neg_mul] at hI
      omega
  have hnan : isnan_IEEEFloat x = false := by
    unfold isnan_IEEEFloat isnan_AbstractFloat eq_IEEEFloat eq_float jlEqFloat Fl.eq
    simp only [DivisionZero.finite_not_nan x hx, beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.and_self, Bool.not_false, Bool.not_true]
  have hinf : isinf_IEEEFloat x = false := RemainderSigned.source_isinf_finite .f64 x hx
  have hy_eq : rem2piDown x = add22condh x (zero_float .f64) pi4o2.1 pi4o2.2 := by
    unfold rem2piDown
    exact selectRemWrap' _ _ _ _ _ _ _ _ _ hnan hinf hx_lt_hi hneg hlo
  have hz_eq : mod_AbstractFloat x pi4o2.1 = add_float x pi4o2.1 := mod_down_wrap_eq x hx hx_neg hx_mag
  have hq : ExactDownQ x (-1) := by
    apply exactDownQ_of_bracket x hx (-1)
    · -- `0 < x + twoPiLo`
      have hc : (7074237752028440 : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int) < twoPiLo := by decide +kernel
      have h1 := Int.mul_lt_mul_of_pos_right hc hdx
      have h2 := Int.mul_lt_mul_of_pos_right hx_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (piCertBits - 50)))
      rw [Int.mul_assoc x.toRat.1, pow_50_piCert] at h2
      have hneg1 : twoPiProdHi (-1) = -twoPiLo := by unfold twoPiProdHi; decide +kernel
      rw [hneg1, Int.neg_mul]
      have s1 : -7074237752028440 * (x.toRat.2 : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int) =
          -(7074237752028440 * ((2 ^ (piCertBits - 50) : Nat) : Int) * (x.toRat.2 : Int)) := by
        rw [Int.neg_mul, Int.neg_mul]
        exact congrArg Neg.neg ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _)
      rw [s1] at h2; omega
    · -- `x < 0`
      have h0 : twoPiProdLo (-1 + 1) = 0 := by unfold twoPiProdLo; simp
      rw [h0, Int.zero_mul]
      exact Int.mul_neg_of_neg_of_pos hx_neg (Int.natCast_pos.mpr (Nat.two_pow_pos _))
  have hspec := add22condh_spec x (zero_float .f64) pi4o2.1 pi4o2.2 hx hz0.1 hpi.1 hpi.2.1
    (by rw [hpi.2.2.2.2.1]; decide) (by rw [hpi.2.2.2.2.1]; decide) hx_mag
    (by rw [hz0.2.1]; simpa using hz0.2.2) (by rw [hpi.2.2.2.1]; decide)
  let r := add_float x pi4o2.1
  let t := sub_float pi4o2.1 r
  let e := add_float t x
  let u := add_float e (zero_float .f64)
  let s := add_float u pi4o2.2
  have hy_rs : rem2piDown x = add_float r s := by rw [hy_eq]; exact hspec.1
  have hr_fin : r.isfinite = true := hspec.2.1
  have hs_fin : s.isfinite = true := hspec.2.2.1
  have hy_fin : (rem2piDown x).isfinite = true := by rw [hy_eq]; exact hspec.2.2.2.1
  have hadd_err := hspec.2.2.2.2
  have hdr : (0 : Int) < (r.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos r hr_fin)
  have hds : (0 : Int) < (s.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos s hs_fin)
  -- Helper: `add_float x pi4o2.1 = add_float pi4o2.1 x` and `fastTwoSum_exact pi4o2.1 x` gives `r + e = pi4o2.1 + x`!
  have hadd_comm : add_float x pi4o2.1 = add_float pi4o2.1 x := by
    rw [add_float_eq x pi4o2.1 hx hpi.1, add_float_eq pi4o2.1 x hpi.1 hx, Int.add_comm, Nat.mul_comm, Bool.and_comm]
  have hfts := fastTwoSum_exact pi4o2.1 x hpi.1 hx (by rw [hpi.2.2.2.2.1]; decide)
    (by rw [hpi.2.2.2.2.1]; decide) (Nat.le_of_lt hx_mag)
  rw [← hadd_comm] at hfts
  have he_fin : e.isfinite = true := hfts.2.2.1
  -- Clean exact `u = e` (on `toRat`) via `add_zero_exact`!
  have hu_exact : u.isfinite = true ∧ u.toRat.1 * (e.toRat.2 : Int) = e.toRat.1 * (u.toRat.2 : Int) :=
    add_zero_exact e he_fin
  -- Also `0 < r ≤ pi4o2.1`!
  have hr_pos_le : 0 < r.toRat.1 ∧ r.toRat.1 * ((2 ^ 50 : Nat) : Int) ≤ 7074237752028440 * (r.toRat.2 : Int) := by
    have hsum_pos : 0 < x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int) := by omega
    have hsum_lt : x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int) < 7074237752028440 * (x.toRat.2 : Int) := by
      have : x.toRat.1 * ((2 ^ 50 : Nat) : Int) < 0 := Int.mul_neg_of_neg_of_pos hx_neg (by decide); omega
    have hrr : r = Fl.roundRat (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) := by
      dsimp only [r]; rw [add_float_eq x pi4o2.1 hx hpi.1, hpi.2.2.1]
    have hle_pi := round64_le_of_rat_le (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int))
      (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) pi4o2.1 (Nat.mul_pos (den_pos x hx) (by decide))
      hpi.1 hpi.2.2.2.2.2.1 (by rw [hpi.2.2.2.2.1]; decide) (by rw [hpi.2.2.2.2.1]; decide)
      (by
        rw [hpi.2.2.2.2.2.2.2.1, show (-((-50 : Int) + 53)).toNat = 0 by decide, show ((-50 : Int) + 53).toNat = 3 by decide, Nat.pow_zero, Nat.mul_one]
        have hc : (7074237752028440 : Nat) < 2 ^ 50 * 8 := by decide
        have := Nat.mul_lt_mul_of_pos_left hc (den_pos x hx)
        have hN : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)).natAbs < 7074237752028440 * x.toRat.2 := by omega
        have s1 : x.toRat.2 * (2 ^ 50 * 8) = x.toRat.2 * 2 ^ 50 * 2 ^ 3 := by rw [show (8 : Nat) = 2 ^ 3 by decide]; ac_rfl
        rw [s1] at this; omega)
      (by
        rw [hpi.2.2.1]; dsimp only
        have h1 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hsum_lt) (by decide : (0 : Int) ≤ (2 ^ 50 : Nat))
        simp only [Int.natCast_mul]
        have s1 : (7074237752028440 : Int) * (x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) =
            (7074237752028440 : Int) * ((x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int)) := by ac_rfl
        rw [s1] at h1; exact h1)
    rw [← hrr, hpi.2.2.1] at hle_pi; dsimp only at hle_pi
    have hpos_r : 0 < r.toRat.1 := by
      have herr3 := round64_err_int (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int))
        (x.toRat.2 * 2 ^ 50) (x.signbit && pi4o2.1.signbit) 3 (Nat.mul_pos (den_pos x hx) (by decide)) (by decide) (by decide)
        (by
          simp only [show (-(3 : Int)).toNat = 0 by decide, show (3 : Int).toNat = 3 by decide, Nat.pow_zero, Nat.mul_one]
          have hc : (7074237752028440 : Nat) < 2 ^ 50 * 8 := by decide
          have := Nat.mul_lt_mul_of_pos_left hc (den_pos x hx)
          have hN : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)).natAbs < 7074237752028440 * x.toRat.2 := by omega
          have s1 : x.toRat.2 * (2 ^ 50 * 8) = x.toRat.2 * 2 ^ 50 * 2 ^ 3 := by rw [show (8 : Nat) = 2 ^ 3 by decide]; ac_rfl
          rw [s1] at this; omega)
      rw [← hrr] at herr3
      -- Actually if `x + pi4o2.1 ≥ 2^(-50)` (which `no_f64_between_cell_neg_gt` gives!), then `|r - (x + pi4o2.1)| ≤ 2^(-51)` => `r ≥ 2^(-51) > 0`!
      have hsep1 : (x.toRat.2 : Int) ≤ x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int) := by
        have h1 := no_f64_between_cell_neg_gt 7074237752028439 50 (by decide) (by decide) (by decide) x hx
          (by rw [show 7074237752028439 + 1 = 7074237752028440 by decide]; omega)
        omega
      have he := herr3.2
      simp only [show (54 - (3 : Int)).toNat = 51 by decide, show ((3 : Int) - 54).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at he
      have heI := Int.ofNat_le.mpr he
      rw [Int.natCast_mul _ (2 ^ 51), Int.natCast_mul (x.toRat.2 * 2 ^ 50) r.toRat.2] at heI
      have h1 := Int.mul_le_mul_of_nonneg_right hsep1 (Int.mul_nonneg (Int.le_of_lt hdr) (by decide : (0 : Int) ≤ ((2 ^ 51 : Nat) : Int)))
      have h2 : ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) -
          r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) * ((2 ^ 51 : Nat) : Int) ≤
          (x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) * (r.toRat.2 : Int) := by
        have hle1 : ((x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) -
            r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int)) ≤
            ((r.toRat.1 * ((x.toRat.2 * 2 ^ 50 : Nat) : Int) -
              (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int)).natAbs : Int) := by omega
        have hle2 := Int.le_trans (Int.mul_le_mul_of_nonneg_right hle1 (by decide : (0 : Int) ≤ ((2 ^ 51 : Nat) : Int))) heI
        rw [Int.natCast_mul x.toRat.2 (2 ^ 50)] at hle2
        exact hle2
      rw [Int.sub_mul] at h2
      have hp51 : ((2 ^ 51 : Nat) : Int) = 2 * ((2 ^ 50 : Nat) : Int) := by decide
      have hrp : 0 < r.toRat.1 * (((x.toRat.2 * 2 ^ 50 : Nat) : Int) * ((2 ^ 51 : Nat) : Int)) := by
        have hp_pos : (0 : Int) < (x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) * (r.toRat.2 : Int) :=
          Int.mul_pos (Int.mul_pos hdx (by decide)) hdr
        have s1 : (x.toRat.2 : Int) * ((r.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int)) =
            2 * ((x.toRat.2 : Int) * ((2 ^ 50 : Nat) : Int) * (r.toRat.2 : Int)) := by rw [hp51]; ac_rfl
        have s2 : (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * ((r.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int)) =
            (x.toRat.1 * ((2 ^ 50 : Nat) : Int) + 7074237752028440 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) * ((2 ^ 51 : Nat) : Int) := by ac_rfl
        rw [s1, s2] at h1; rw [Int.mul_assoc r.toRat.1] at h2; omega
      by_cases h : 0 < r.toRat.1; · exact h
      · exfalso
        have hnp := Int.mul_nonpos_of_nonpos_of_nonneg (int_le_of_not_lt h)
          (Int.mul_nonneg (Int.natCast_nonneg (x.toRat.2 * 2 ^ 50)) (Int.natCast_nonneg (2 ^ 51)))
        exact Int.not_le.mpr hrp hnp
    exact ⟨hpos_r, hle_pi.2⟩
  refine ⟨hy_fin, by rw [hz_eq]; exact hr_fin, hq, ?_⟩
  rw [hz_eq]
  -- Split into W1 (`r < 4`), W2 (`4 ≤ r ∧ -2^(-51) ≤ x`), W3 (`4 ≤ r ∧ x < -2^(-51)`)!
  by_cases hr4 : r.toRat.1 < 4 * (r.toRat.2 : Int)
  · have hr_exact := wrap_r_exact_of_lt4 x r hx hr_fin hx_neg hx_gt rfl hr4
    exact wrap_W1_accuracy x r s (rem2piDown x) hx hr_fin hs_fin hy_fin hr_pos_le hr4 hr_exact hy_rs hadd_err
  · -- `4 ≤ r ≤ pi4o2.1 < 8`!
    have hr_ge4 : 4 * (r.toRat.2 : Int) ≤ r.toRat.1 := by omega
    -- Split into W2 (`-2^(-51) ≤ x < 0`) vs W3 (`x < -2^(-51)`)!
    by_cases hx51 : -(x.toRat.2 : Int) ≤ x.toRat.1 * ((2 ^ 51 : Nat) : Int)
    · -- **W2 (`-2^(-51) ≤ x < 0`)**: either `x = -2^(-51)` (concrete tie!) or `-2^(-51) < x < 0` (`r = pi4o2.1 = y`, tie!)
      by_cases hx_eq51 : x.toRat.1 * ((2 ^ 51 : Nat) : Int) = -(x.toRat.2 : Int)
      · -- `x = -2^(-51)` (`Fl.ofBits 0xbcc0000000000000`)!
        have hx_bits : x = Fl.ofBits 0xbcc0000000000000 := by
          have hc : (Fl.ofBits 0xbcc0000000000000 : F64).isfinite = true ∧
              (Fl.ofBits 0xbcc0000000000000 : F64).iszero = false ∧
              (Fl.ofBits 0xbcc0000000000000 : F64).toRat = (-(2 ^ 52), 2 ^ 103) := by decide +kernel
          have hle1 := (le_rat_iff x (Fl.ofBits 0xbcc0000000000000) hx hc.1).mpr (by rw [hc.2.2]; dsimp only; omega)
          have hle2 := (le_rat_iff (Fl.ofBits 0xbcc0000000000000) x hc.1 hx).mpr (by rw [hc.2.2]; dsimp only; omega)
          have hlt1 : Fl.lt x (Fl.ofBits 0xbcc0000000000000) = false := by
            cases h : Fl.lt x (Fl.ofBits 0xbcc0000000000000)
            · rfl
            · exfalso; have := (lt_rat_iff x (Fl.ofBits 0xbcc0000000000000) hx hc.1).mp h; rw [hc.2.2] at this; omega
          change (Fl.lt x (Fl.ofBits 0xbcc0000000000000) || Fl.eq x (Fl.ofBits 0xbcc0000000000000)) = true at hle1
          rw [hlt1, Bool.false_or] at hle1
          unfold Fl.eq at hle1
          simp only [DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan _ hc.1,
            Bool.not_false, Bool.true_and, hc.2.1, Bool.and_false, Bool.or_false, beq_iff_eq] at hle1
          rw [← NaNEncoding.ofBits_toBits x, hle1]; rfl
        have hconc := rem2piDown_neg_pow51
        rw [hx_bits, hconc.1, hconc.2]
        exact noWorseErr_of_toRat_eq _ _ _ (-1) (by rw [← hx_bits]; exact hx) hpi.1 hpi.1 rfl
      · -- `-2^(-51) < x < 0`: `r = pi4o2.1`, `e = x`, `|s| < 2^(-51)`, so `y = pi4o2.1 = r`!
        have hx_gt51 : -(x.toRat.2 : Int) < x.toRat.1 * ((2 ^ 51 : Nat) : Int) := by omega
        exact wrap_W2_accuracy x r e u s (rem2piDown x) hx hr_fin he_fin hs_fin hy_fin hx_neg hx_gt51 rfl rfl hy_rs hfts.2.2.2.2 hu_exact
    · have hx_lt51 : x.toRat.1 * ((2 ^ 51 : Nat) : Int) < -(x.toRat.2 : Int) := by omega
      exact wrap_W3_accuracy x r e u s (rem2piDown x) hx hr_fin he_fin hs_fin hy_fin hx_neg hx_gt hx_lt51 hr_ge4 hr_pos_le rfl rfl hy_rs hfts.2.2.2.2 hu_exact

/-- Full accuracy proof on the positive wrap interval `(0, pi4o2.1)` for `rem2piUp`,
obtained by exact rational negation symmetry from `rem2piDown_wrap_accuracy`. -/
theorem rem2piUp_wrap_accuracy (x : F64) (hx : x.isfinite = true)
    (hpos : le_float x (zero_float .f64) = false)
    (hhi : lt_float x pi4o2.1 = true) :
    let y := rem2piUp x
    let z := mod_AbstractFloat x (neg_float pi4o2.1)
    y.isfinite = true ∧ z.isfinite = true ∧ ExactUpQ x 1 ∧ NoWorseErr x y z 1 := by
  have hpi := pi4o2_const
  have hnpi := npi4o2_const
  have hz0 := zero_const
  have hnx : x.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hx
  have hxr := RemainderSigned.neg_toRat .f64 x hx
  have hx_pos : 0 < x.toRat.1 := by
    by_cases h : 0 < x.toRat.1; · exact h
    · exfalso
      have hle := (le_rat_iff x (zero_float .f64) hx hz0.1).mpr
        (by rw [hz0.2.1, Int.zero_mul]; exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _))
      rw [hle] at hpos; exact Bool.false_ne_true hpos.symm
  have hx_lt_pi : x.toRat.1 * ((2 ^ 50 : Nat) : Int) < 7074237752028440 * (x.toRat.2 : Int) := by
    have h := (lt_rat_iff x pi4o2.1 hx hpi.1).mp hhi; rw [hpi.2.2.1] at h; exact h
  have hx_gt_npi : lt_float (neg_float pi4o2.1) x = true :=
    (lt_rat_iff (neg_float pi4o2.1) x hnpi.1 hx).mpr (by rw [hnpi.2.2.1]; dsimp only; omega)
  have hnx_neg : le_float (zero_float .f64) x.neg = false := by
    cases hc : le_float (zero_float .f64) x.neg
    · rfl
    · exfalso
      have hle := (le_rat_iff (zero_float .f64) x.neg hz0.1 hnx).mp hc
      rw [hz0.2.1, hxr] at hle; dsimp only at hle
      rw [Int.zero_mul, Int.neg_mul] at hle
      have := Int.mul_pos hx_pos (Int.natCast_pos.mpr hz0.2.2); omega
  have hnx_lo : lt_float (neg_float pi4o2.1) x.neg = true :=
    (lt_rat_iff (neg_float pi4o2.1) x.neg hnpi.1 hnx).mpr (by rw [hnpi.2.2.1, hxr]; dsimp only; rw [Int.neg_mul]; omega)
  have hdn := rem2piDown_wrap_accuracy x.neg hnx hnx_neg hnx_lo
  have hnan : isnan_IEEEFloat x = false := by
    unfold isnan_IEEEFloat isnan_AbstractFloat eq_IEEEFloat eq_float jlEqFloat Fl.eq
    simp only [DivisionZero.finite_not_nan x hx, beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.and_self, Bool.not_false, Bool.not_true]
  have hinf : isinf_IEEEFloat x = false := RemainderSigned.source_isinf_finite .f64 x hx
  have hy_up_eq : rem2piUp x = add22condh x (zero_float .f64) (neg_float pi4o2.1) (neg_float pi4o2.2) := by
    unfold rem2piUp
    exact selectRemWrap' _ _ _ _ _ _ _ _ _ hnan hinf hx_gt_npi hpos hhi
  have hnx_lt_pi : lt_float x.neg pi4o2.1 = true :=
    (lt_rat_iff x.neg pi4o2.1 hnx hpi.1).mpr (by rw [hpi.2.2.1, hxr]; dsimp only; rw [Int.neg_mul]; omega)
  have hnan_n : isnan_IEEEFloat x.neg = false := by
    unfold isnan_IEEEFloat isnan_AbstractFloat eq_IEEEFloat eq_float jlEqFloat Fl.eq
    simp only [DivisionZero.finite_not_nan x.neg hnx, beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.and_self, Bool.not_false, Bool.not_true]
  have hinf_n : isinf_IEEEFloat x.neg = false := RemainderSigned.source_isinf_finite .f64 x.neg hnx
  have hy_dn_eq : rem2piDown x.neg = add22condh x.neg (zero_float .f64) pi4o2.1 pi4o2.2 := by
    unfold rem2piDown
    exact selectRemWrap' _ _ _ _ _ _ _ _ _ hnan_n hinf_n hnx_lt_pi hnx_neg hnx_lo
  -- Show `(rem2piUp x).toRat = (-(rem2piDown x.neg).toRat.1, (rem2piDown x.neg).toRat.2)` step-by-step through `add22condh`!
  have hx_mag : x.magnitude < pi4o2.1.magnitude := by
    by_cases h : x.magnitude < pi4o2.1.magnitude; · exact h
    · exfalso
      have hle := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 pi4o2.1 x hpi.1 hx (Nat.not_lt.mp h)
      rw [hpi.2.2.1] at hle; dsimp only at hle
      change 7074237752028440 * x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 50 at hle
      have hI := Int.ofNat_le.mpr hle
      simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hx_pos)] at hI; omega
  have hnx_mag : x.neg.magnitude < pi4o2.1.magnitude := by
    have hm : x.neg.magnitude = x.magnitude := by
      rw [NaNEncoding.magnitude_parts, NaNEncoding.magnitude_parts, (DivisionZero.neg_fields .f64 x).1, (DivisionZero.neg_fields .f64 x).2.1]
    rw [hm]; exact hx_mag
  have hsp_up := add22condh_spec x (zero_float .f64) (neg_float pi4o2.1) (neg_float pi4o2.2)
    hx hz0.1 hnpi.1 hnpi.2.1 (by rw [hnpi.2.2.2.2.1]; decide) (by rw [hnpi.2.2.2.2.1]; decide)
    (by rw [hnpi.2.2.2.2.2.2.2, ← hpi.2.2.2.2.2.2.2.2]; exact hx_mag) (by rw [hz0.2.1]; simpa using hz0.2.2) (by rw [hnpi.2.2.2.1]; decide)
  have hsp_dn := add22condh_spec x.neg (zero_float .f64) pi4o2.1 pi4o2.2
    hnx hz0.1 hpi.1 hpi.2.1 (by rw [hpi.2.2.2.2.1]; decide) (by rw [hpi.2.2.2.2.1]; decide)
    hnx_mag (by rw [hz0.2.1]; simpa using hz0.2.2) (by rw [hpi.2.2.2.1]; decide)
  have hup_neg_dn : (rem2piUp x).isfinite = true ∧
      (rem2piUp x).toRat = (-(rem2piDown x.neg).toRat.1, (rem2piDown x.neg).toRat.2) := by
    rw [hy_up_eq, hy_dn_eq, hsp_up.1, hsp_dn.1]
    have hfin_r2 := hsp_dn.2.1
    have hfin_s2 := hsp_dn.2.2.1
    have hfin_r1 := hsp_up.2.1
    have hfin_s1 := hsp_up.2.2.1
    have hr_neg := add_float_neg_toRat x.neg pi4o2.1 x (neg_float pi4o2.1) hnx hpi.1 hx hnpi.1
      (by rw [hxr]; simp) (by rw [hnpi.2.2.1, hpi.2.2.1])
    have hfts_dn := fastTwoSum_exact pi4o2.1 x.neg hpi.1 hnx (by rw [hpi.2.2.2.2.1]; decide)
      (by rw [hpi.2.2.2.2.1]; decide) (Nat.le_of_lt hnx_mag)
    have hadd_c : add_float x.neg pi4o2.1 = add_float pi4o2.1 x.neg := by
      rw [add_float_eq x.neg pi4o2.1 hnx hpi.1, add_float_eq pi4o2.1 x.neg hpi.1 hnx, Int.add_comm, Nat.mul_comm, Bool.and_comm]
    rw [← hadd_c] at hfts_dn
    have hfts_up := fastTwoSum_exact (neg_float pi4o2.1) x hnpi.1 hx (by rw [hnpi.2.2.2.2.1]; decide)
      (by rw [hnpi.2.2.2.2.1]; decide) (by rw [hnpi.2.2.2.2.2.2.2, ← hpi.2.2.2.2.2.2.2.2]; exact Nat.le_of_lt hx_mag)
    have hadd_c2 : add_float x (neg_float pi4o2.1) = add_float (neg_float pi4o2.1) x := by
      rw [add_float_eq x (neg_float pi4o2.1) hx hnpi.1, add_float_eq (neg_float pi4o2.1) x hnpi.1 hx, Int.add_comm, Nat.mul_comm, Bool.and_comm]
    rw [← hadd_c2] at hfts_up
    have ht_neg := sub_float_neg_toRat pi4o2.1 (add_float x.neg pi4o2.1) (neg_float pi4o2.1) (add_float x (neg_float pi4o2.1))
      hpi.1 hfin_r2 hnpi.1 hfin_r1 (by rw [hnpi.2.2.1, hpi.2.2.1]) hr_neg.2
    have he_neg := add_float_neg_toRat (sub_float pi4o2.1 (add_float x.neg pi4o2.1)) x.neg
      (sub_float (neg_float pi4o2.1) (add_float x (neg_float pi4o2.1))) x
      hfts_dn.2.1 hnx hfts_up.2.1 hx ht_neg.2 (by rw [hxr]; simp)
    have hu_fin2 : (add_float (add_float (sub_float pi4o2.1 (add_float x.neg pi4o2.1)) x.neg) (zero_float .f64)).isfinite = true :=
      (add_zero_exact _ hfts_dn.2.2.1).1
    have hu_fin1 : (add_float (add_float (sub_float (neg_float pi4o2.1) (add_float x (neg_float pi4o2.1))) x) (zero_float .f64)).isfinite = true :=
      (add_zero_exact _ hfts_up.2.2.1).1
    have hu_neg := add_float_neg_toRat _ (zero_float .f64) _ (zero_float .f64) hfts_dn.2.2.1 hz0.1 hfts_up.2.2.1 hz0.1
      he_neg.2 (Prod.ext (by rw [hz0.2.1]; rfl) rfl)
    have hs_neg := add_float_neg_toRat _ pi4o2.2 _ (neg_float pi4o2.2) hu_fin2 hpi.2.1 hu_fin1 hnpi.2.1
      hu_neg.2 (by rw [hnpi.2.2.2.1, hpi.2.2.2.1])
    have hzh_neg := add_float_neg_toRat _ _ _ _ hfin_r2 hfin_s2 hfin_r1 hfin_s1 hr_neg.2 hs_neg.2
    exact ⟨by rw [← hsp_up.1]; exact hsp_up.2.2.2.1, hzh_neg.2⟩
  have hmod_neg := mod_neg_toRat x pi4o2.1 hx hpi.1 hpi.2.2.2.2.2.2.1
  have hq_up : ExactUpQ x 1 := by
    have h := hdn.2.2.1
    unfold ExactDownQ at h; unfold ExactUpQ; rw [hxr] at h; dsimp only at h ⊢
    exact h
  refine ⟨hup_neg_dn.1, hmod_neg.1, hq_up, ?_⟩
  apply noWorseErr_of_neg_toRat x (rem2piUp x) (mod_AbstractFloat x (neg_float pi4o2.1))
    x.neg (rem2piDown x.neg) (mod_AbstractFloat x.neg pi4o2.1) 1
    hxr (by rw [hup_neg_dn.2]; simp) (by rw [hmod_neg.2]; simp) hdn.2.2.2

/-! ## Section 3: Reduction-branch accuracy (`|x| ≥ pi4o2.1`) for `rem2piDown` and `rem2piUp` -/

/-- Certify that for `|q| ∈ {1, 2, 3}`, `[twoPiProdLo q, twoPiProdHi q]` stays at distance
`≥ 2^(-55)` from every integer multiple of `2^(-50)` (and both endpoints lie in the same cell). -/
private def checkSmallQGrid (q : Int) : Bool :=
  let aLo := twoPiProdLo q
  let aHi := twoPiProdHi q
  let unit : Int := ((2 ^ (piCertBits - 50) : Nat) : Int)
  let margin : Int := ((2 ^ (piCertBits - 55) : Nat) : Int)
  let k := aLo / unit
  decide (aHi / unit = k) &&
  decide (k * unit + margin ≤ aLo) &&
  decide (aHi + margin ≤ (k + 1) * unit)

private theorem smallQGrid_ok :
    checkSmallQGrid (-3) = true ∧ checkSmallQGrid (-2) = true ∧ checkSmallQGrid (-1) = true ∧
    checkSmallQGrid 1 = true ∧ checkSmallQGrid 2 = true ∧ checkSmallQGrid 3 = true := by
  decide +kernel

private theorem smallQGrid_sound (q : Int) (hok : checkSmallQGrid q = true) :
    let unit : Int := ((2 ^ (piCertBits - 50) : Nat) : Int)
    let margin : Int := ((2 ^ (piCertBits - 55) : Nat) : Int)
    ∃ kq : Int,
      kq * unit + margin ≤ twoPiProdLo q ∧
      twoPiProdHi q + margin ≤ (kq + 1) * unit := by
  unfold checkSmallQGrid at hok
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨twoPiProdLo q / ((2 ^ (piCertBits - 50) : Nat) : Int), hok.1.2, hok.2⟩

/-- From `ExactDownQ x q` and `1025 ≤ x.expField`, `rLo` and `rHi` satisfy
`2^(-60) < rLo ≤ rHi < twoPiHi - 2^(-60) < 7`. -/
private theorem exactDownQ_r_bounds (x : F64) (q : Int)
    (hx : x.isfinite = true) (heL : 1025 ≤ x.expField) (hq : ExactDownQ x q) :
    let rLo := x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)
    let rHi := x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)
    ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) < rLo ∧
    rLo ≤ rHi ∧
    rHi + ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) < twoPiHi * (x.toRat.2 : Int) ∧
    rHi < 7 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
  change 0 < x.toRat.2 ∧ PiLinNonneg x.toRat.1 (-2 * q * (x.toRat.2 : Int)) ∧
    ¬ PiLinNonneg x.toRat.1 (-2 * (q + 1) * (x.toRat.2 : Int)) at hq
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
  have hle_prod := twoPiProd_le q
  have hr_le : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hle_prod (Int.le_of_lt hdx); omega
  have hlo : ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) <
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) := by
    rcases no_near_twoPi_multiple_f64 x q hx heL with h1 | h2
    · exact h1
    · exfalso
      have hneg_r : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) < 0 := by
        have : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
        omega
      by_cases hq0 : q = 0
      · subst hq0
        have h0 : twoPiProdLo 0 = 0 := by unfold twoPiProdLo; simp
        rw [h0, Int.zero_mul, Int.sub_zero] at hneg_r
        have hxn : x.toRat.1 < 0 := by
          by_cases h : x.toRat.1 < 0; · exact h
          · exfalso; have := Int.mul_nonneg (show 0 ≤ x.toRat.1 by omega) (Int.natCast_nonneg (2 ^ piCertBits)); omega
        have hp := hq.2.1; unfold PiLinNonneg at hp
        rw [Int.mul_zero, Int.zero_mul, if_pos rfl] at hp; omega
      · have hnot : ¬ PiLinNonneg x.toRat.1 (-2 * q * (x.toRat.2 : Int)) := by
          apply not_piLinNonneg_of_piCert x.toRat.1 (-2 * q * (x.toRat.2 : Int))
            (by have := Int.mul_ne_zero (Int.mul_ne_zero (by decide : (-2 : Int) ≠ 0) hq0) (Int.ne_of_gt hdx); exact this)
          by_cases hqp : 0 < q
          · have hbn : ¬ 0 < -2 * q * (x.toRat.2 : Int) := by
              have := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hqp) hdx
              rw [Int.neg_mul, Int.neg_mul]; omega
            rw [if_neg hbn]
            have htp : twoPiProdLo q = q * (2 * piCertLo) := by
              unfold twoPiProdLo twoPiLo; rw [if_pos (by omega : 0 ≤ q)]
            rw [htp] at hneg_r
            have s1 : -2 * q * (x.toRat.2 : Int) * piCertLo = -(q * (2 * piCertLo) * (x.toRat.2 : Int)) := by
              rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
              exact congrArg Neg.neg ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = b * (a * d) * c) _ _ _ _)
            rw [s1]; omega
          · have hbp : 0 < -2 * q * (x.toRat.2 : Int) := by
              have := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) (show 0 < -q by omega)) hdx
              have : -2 * q * (x.toRat.2 : Int) = 2 * (-q) * (x.toRat.2 : Int) := by
                rw [Int.neg_mul, Int.mul_neg, Int.neg_mul]
              omega
            rw [if_pos hbp]
            have htp : twoPiProdLo q = q * (2 * piCertHi) := by
              unfold twoPiProdLo twoPiHi; rw [if_neg (by omega : ¬ 0 ≤ q)]
            rw [htp] at hneg_r
            have s1 : -2 * q * (x.toRat.2 : Int) * piCertHi = -(q * (2 * piCertHi) * (x.toRat.2 : Int)) := by
              rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
              exact congrArg Neg.neg ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = b * (a * d) * c) _ _ _ _)
            rw [s1]; omega
        exact hnot hq.2.1
  have hhi_next : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo (q + 1) * (x.toRat.2 : Int) <
      -((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) := by
    rcases no_near_twoPi_multiple_f64 x (q + 1) hx heL with h1 | h2
    · exfalso
      have hpos_r : 0 < x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi (q + 1) * (x.toRat.2 : Int) := by
        have : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
        omega
      have hlin : PiLinNonneg x.toRat.1 (-2 * (q + 1) * (x.toRat.2 : Int)) := by
        apply piLinNonneg_of_piCert
        by_cases hq1 : q + 1 = 0
        · rw [hq1, Int.mul_zero, Int.zero_mul, if_pos rfl]
          have h0 : twoPiProdHi (q + 1) = 0 := by rw [hq1]; unfold twoPiProdHi; rw [if_pos (by omega : (0 : Int) ≤ 0), Int.zero_mul]
          rw [h0, Int.zero_mul, Int.sub_zero] at hpos_r
          by_cases hx0 : 0 ≤ x.toRat.1; · exact hx0
          · exfalso; have := Int.mul_neg_of_neg_of_pos (show x.toRat.1 < 0 by omega) (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits)); omega
        · have hbne : -2 * (q + 1) * (x.toRat.2 : Int) ≠ 0 :=
            Int.mul_ne_zero (Int.mul_ne_zero (by decide : (-2 : Int) ≠ 0) hq1) (Int.ne_of_gt hdx)
          rw [if_neg hbne]
          by_cases hqp : 0 < q + 1
          · have hbn : ¬ 0 < -2 * (q + 1) * (x.toRat.2 : Int) := by
              have := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hqp) hdx
              rw [Int.neg_mul, Int.neg_mul]; omega
            rw [if_neg hbn]
            have htp : twoPiProdHi (q + 1) = (q + 1) * (2 * piCertHi) := by
              unfold twoPiProdHi twoPiHi; rw [if_pos (by omega : 0 ≤ q + 1)]
            rw [htp] at hpos_r
            have s1 : -2 * (q + 1) * (x.toRat.2 : Int) * piCertHi = -((q + 1) * (2 * piCertHi) * (x.toRat.2 : Int)) := by
              rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
              exact congrArg Neg.neg ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = b * (a * d) * c) _ _ _ _)
            rw [s1]; omega
          · have hbp : 0 < -2 * (q + 1) * (x.toRat.2 : Int) := by
              have := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) (show 0 < -(q + 1) by omega)) hdx
              have : -2 * (q + 1) * (x.toRat.2 : Int) = 2 * (-(q + 1)) * (x.toRat.2 : Int) := by
                rw [Int.neg_mul, Int.mul_neg, Int.neg_mul]
              omega
            rw [if_pos hbp]
            have htp : twoPiProdHi (q + 1) = (q + 1) * (2 * piCertLo) := by
              unfold twoPiProdHi twoPiLo; rw [if_neg (by omega : ¬ 0 ≤ q + 1)]
            rw [htp] at hpos_r
            have s1 : -2 * (q + 1) * (x.toRat.2 : Int) * piCertLo = -((q + 1) * (2 * piCertLo) * (x.toRat.2 : Int)) := by
              rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
              exact congrArg Neg.neg ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = b * (a * d) * c) _ _ _ _)
            rw [s1]; omega
      exact hq.2.2 hlin
    · exact h2
  have hadd := (twoPiProd_add_one q).1
  have hhi_tp : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) +
      ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) < twoPiHi * (x.toRat.2 : Int) := by
    have hm := Int.mul_le_mul_of_nonneg_right hadd (Int.le_of_lt hdx)
    rw [Int.add_mul] at hm; omega
  have htp7 : twoPiHi < 7 * ((2 ^ piCertBits : Nat) : Int) := by decide +kernel
  have hhi7 : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) <
      7 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
    have hm := Int.mul_lt_mul_of_pos_right htp7 hdx
    have s1 : 7 * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) = 7 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
      rw [Int.natCast_mul]; ac_rfl
    have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
      Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
    rw [s1] at hm; omega
  exact ⟨hlo, hr_le, hhi_tp, hhi7⟩

/-- Global enclosure width bound: for any finite `x` (`|x| < 2^1024`) and `ExactDownQ x q`,
`twoPiProdHi q - twoPiProdLo q ≤ 2^(piCertBits - 190)`. -/
private theorem twoPiProd_gap_le (x : F64) (q : Int) (hx : x.isfinite = true) (heL : 1025 ≤ x.expField)
    (hq : ExactDownQ x q) :
    twoPiProdHi q - twoPiProdLo q ≤ ((2 ^ (piCertBits - 190) : Nat) : Int) := by
  have hrb := exactDownQ_r_bounds x q hx heL hq
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
  have hx_lt1024 : x.toRat.1.natAbs < x.toRat.2 * 2 ^ 1024 := by
    have hu := finite_scale_upper x hx
    dsimp only at hu
    have heU : x.expField ≤ 2046 := by
      have hlt : x.expField < 2048 := Nat.mod_lt _ (by decide : 0 < 2048)
      unfold Fl.isfinite at hx; simp only [bne_iff_ne] at hx; change x.expField ≠ 2047 at hx; omega
    have hk : decodedScale x ≤ 971 := by
      unfold decodedScale; change (if x.expField = 0 then 1 else (x.expField : Int)) - 1023 - 52 ≤ 971; split <;> omega
    have h1 := Int.toNat_sub_toNat_neg (decodedScale x)
    have hpow_le : (decodedScale x).toNat ≤ 971 + (-decodedScale x).toNat := by omega
    have h2 : x.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale x).toNat) ≤ (x.toRat.2 * 2 ^ 1024) * 2 ^ (-decodedScale x).toNat := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hpow_le
      have s1 : (x.toRat.2 * 2 ^ 1024) * 2 ^ (-decodedScale x).toNat = x.toRat.2 * (2 ^ 53 * 2 ^ (971 + (-decodedScale x).toNat)) := by
        rw [Nat.pow_add, show (2 ^ 1024 : Nat) = 2 ^ 53 * 2 ^ 971 by rw [← Nat.pow_add]]
        exact (fun a b c d : Nat => by ac_rfl : ∀ a b c d : Nat, a * (b * c) * d = a * (b * (c * d))) _ _ _ _
      rw [s1]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hu h2)
  have hx_absI := abs_lt_of_natAbs_lt hx_lt1024
  rw [Int.natCast_mul x.toRat.2] at hx_absI
  have hpi_ge1 : ((2 ^ piCertBits : Nat) : Int) ≤ twoPiHi := by decide +kernel
  have hpi_pos : (0 : Int) < twoPiHi := eps_d_pos.2.1
  have hq_abs : q.natAbs ≤ 2 ^ 1024 + 7 := by
    by_cases hqp : 0 ≤ q
    · have htp : twoPiProdHi q = q * twoPiHi := by unfold twoPiProdHi; rw [if_pos hqp]
      have hlo := hrb.1
      rw [htp] at hlo
      have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
        Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
      have h1 : q * twoPiHi * (x.toRat.2 : Int) < x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) := by omega
      have h2 := Int.mul_lt_mul_of_pos_right hx_absI.2 (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))
      have h3 : (x.toRat.2 : Int) * ((2 ^ 1024 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) ≤
          ((2 ^ 1024 : Nat) : Int) * twoPiHi * (x.toRat.2 : Int) := by
        have hm := Int.mul_le_mul_of_nonneg_left hpi_ge1 (Int.mul_nonneg (Int.natCast_nonneg (2 ^ 1024)) (Int.le_of_lt hdx))
        have s1 : (x.toRat.2 : Int) * ((2 ^ 1024 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) =
            ((2 ^ 1024 : Nat) : Int) * (x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int) :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = b * a * c) _ _ _
        have s2 : ((2 ^ 1024 : Nat) : Int) * (x.toRat.2 : Int) * twoPiHi =
            ((2 ^ 1024 : Nat) : Int) * twoPiHi * (x.toRat.2 : Int) :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        rw [s1, ← s2]; exact hm
      have h4 := Int.lt_of_lt_of_le (Int.lt_trans h1 h2) h3
      rw [Int.mul_assoc q, Int.mul_assoc ((2 ^ 1024 : Nat) : Int)] at h4
      have h5 := Int.lt_of_mul_lt_mul_right h4 (Int.le_of_lt (Int.mul_pos hpi_pos hdx))
      exact Nat.le_trans (natAbs_le_of_lt_nat hqp h5) (Nat.le_add_right _ 7)
    · have htp : twoPiProdLo q = q * twoPiHi := by unfold twoPiProdLo; rw [if_neg hqp]
      have hhi := hrb.2.2.2
      rw [htp] at hhi
      have h1 : (-q) * twoPiHi * (x.toRat.2 : Int) < 7 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) := by
        rw [Int.neg_mul, Int.neg_mul]; omega
      have h2 := Int.mul_lt_mul_of_pos_right hx_absI.1 (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))
      rw [Int.neg_mul] at h2
      have h12 : (-q) * twoPiHi * (x.toRat.2 : Int) <
          7 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) + (x.toRat.2 : Int) * ((2 ^ 1024 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) := by
        omega
      have h3 : 7 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) + (x.toRat.2 : Int) * ((2 ^ 1024 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) =
          ((2 ^ 1024 + 7 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) := by
        rw [Int.natCast_mul x.toRat.2, Int.natCast_add (2 ^ 1024) 7, Int.add_mul, Int.add_mul, show ((7 : Nat) : Int) = 7 from rfl,
          Int.add_comm (7 * _)]
        exact add_eq_add
          ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = b * c * a) _ _ _)
          ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = a * c * b) _ _ _)
      have h4 : ((2 ^ 1024 + 7 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) ≤
          ((2 ^ 1024 + 7 : Nat) : Int) * twoPiHi * (x.toRat.2 : Int) :=
        Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hpi_ge1 (Int.natCast_nonneg (2 ^ 1024 + 7))) (Int.le_of_lt hdx)
      rw [h3] at h12
      have h5 := Int.lt_of_lt_of_le h12 h4
      rw [Int.mul_assoc (-q), Int.mul_assoc ((2 ^ 1024 + 7 : Nat) : Int)] at h5
      have h6 := Int.lt_of_mul_lt_mul_right h5 (Int.le_of_lt (Int.mul_pos hpi_pos hdx))
      exact natAbs_le_of_neg_lt_nat hqp h6
  have hgap_eq : twoPiProdHi q - twoPiProdLo q = (q.natAbs : Int) * (twoPiHi - twoPiLo) := by
    unfold twoPiProdHi twoPiProdLo
    by_cases hqp : 0 ≤ q
    · rw [if_pos hqp, if_pos hqp, Int.ofNat_natAbs_of_nonneg hqp, Int.mul_sub]
    · rw [if_neg hqp, if_neg hqp, Int.ofNat_natAbs_of_nonpos (show q ≤ 0 by omega), Int.neg_mul, Int.mul_sub]; omega
  rw [hgap_eq]
  have h1 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hq_abs)
    (Int.sub_nonneg.mpr (Int.le_of_lt twoPiLo_lt_twoPiHi))
  exact Int.le_trans h1 twoPiHi_sub_lo_cap

/-- Rounding error bound for `z = mod_AbstractFloat x pi4o2.1` against its exact value
`z_ex = (x.1 * 2^47 - k * pi4hNum * x.2) / (x.2 * 2^47)` when `0 ≤ z_ex < 2^eZ` (`1 ≤ eZ ≤ 3`). -/
private theorem mod_z_err_bound (x z : F64) (k : Int) (eZ : Nat)
    (hx : x.isfinite = true) (hz : z.isfinite = true) (heZ1 : 1 ≤ eZ) (heZ3 : eZ ≤ 3)
    (hge0 : 0 ≤ x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int))
    (hlt : x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) <
      ((x.toRat.2 * 2 ^ (47 + eZ) : Nat) : Int))
    (hspec : (z.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) =
        (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) ∨
      (x.toRat.1 < 0 ∧ ∃ sz : Bool, z = Fl.roundRat
        (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int))
        (x.toRat.2 * 2 ^ 47) sz)) :
    let zExS := (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) *
      ((2 ^ (piCertBits - 47) : Nat) : Int)
    (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)).natAbs ≤
      2 ^ (piCertBits + eZ - 54) * x.toRat.2 * z.toRat.2 := by
  have hp47 : (2 ^ piCertBits : Nat) = 2 ^ 47 * 2 ^ (piCertBits - 47) := pow_47_piCert
  rcases hspec with hex | ⟨_, sz, hrr⟩
  · have h0' : z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
        ((x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) *
          ((2 ^ (piCertBits - 47) : Nat) : Int)) * (z.toRat.2 : Int) := by
      calc z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
            (z.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int)) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
              rw [hp47, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ 47), Int.natCast_mul x.toRat.2]
              exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * (b * (c * d)) = a * (b * c) * d) _ _ _ _
        _ = ((x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) *
            ((2 ^ (piCertBits - 47) : Nat) : Int) := by rw [hex]
        _ = _ := (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
    dsimp only; rw [h0', Int.sub_self, Int.natAbs_zero]; exact Nat.zero_le _
  · have hd47 : 0 < x.toRat.2 * 2 ^ 47 := Nat.mul_pos (den_pos x hx) (by decide)
    have hcap : (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)).natAbs <
        (x.toRat.2 * 2 ^ 47) * 2 ^ eZ := by
      have h1 : (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)).natAbs <
          x.toRat.2 * 2 ^ (47 + eZ) := by omega
      rw [Nat.pow_add] at h1
      have s1 : x.toRat.2 * (2 ^ 47 * 2 ^ eZ) = x.toRat.2 * 2 ^ 47 * 2 ^ eZ := (Nat.mul_assoc _ _ _).symm
      rw [s1] at h1; exact h1
    have herr := round64_err_int
      (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int))
      (x.toRat.2 * 2 ^ 47) sz (eZ : Int) hd47 (by omega) (by omega)
      (by rw [show (-(eZ : Int)).toNat = 0 by omega, show ((eZ : Int)).toNat = eZ by omega, Nat.pow_zero, Nat.mul_one]; exact hcap)
    rw [← hrr] at herr
    have he := herr.2
    rw [show (54 - (eZ : Int)).toNat = 54 - eZ by omega, show ((eZ : Int) - 54).toNat = 0 by omega,
      Nat.pow_zero, Nat.mul_one] at he
    -- Multiply `he` by `2^(piCertBits + eZ - 54)` and cancel `2^47`!
    have hm := Nat.mul_le_mul_right (2 ^ (piCertBits + eZ - 54)) he
    have hpc54 : 54 ≤ piCertBits := by decide
    have hp_e : 2 ^ (54 - eZ) * 2 ^ (piCertBits + eZ - 54) = 2 ^ piCertBits := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hL : (z.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) -
          (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * (z.toRat.2 : Int)).natAbs *
          2 ^ (54 - eZ) * 2 ^ (piCertBits + eZ - 54) =
        (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
          ((x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) *
            ((2 ^ (piCertBits - 47) : Nat) : Int)) * (z.toRat.2 : Int)).natAbs * 2 ^ 47 := by
      have hmul_id : (z.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) -
            (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) *
            ((2 ^ (piCertBits - 47) : Nat) : Int) =
          z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
            ((x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) *
              ((2 ^ (piCertBits - 47) : Nat) : Int)) * (z.toRat.2 : Int) := by
        rw [Int.sub_mul, hp47, Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ 47)]
        exact sub_eq_sub
          ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * (b * c) * d = a * (b * (c * d))) _ _ _ _)
          ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _)
      have habs := congrArg Int.natAbs hmul_id
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
      calc _ = (z.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) -
              (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * (z.toRat.2 : Int)).natAbs *
              (2 ^ (54 - eZ) * 2 ^ (piCertBits + eZ - 54)) := Nat.mul_assoc _ _ _
        _ = (z.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) -
              (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * (z.toRat.2 : Int)).natAbs *
              2 ^ (piCertBits - 47) * 2 ^ 47 := by rw [hp_e, hp47]; exact nat_ac_3a _ _ _
        _ = _ := by rw [habs]
    have hR : x.toRat.2 * 2 ^ 47 * z.toRat.2 * 2 ^ (piCertBits + eZ - 54) =
        (2 ^ (piCertBits + eZ - 54) * x.toRat.2 * z.toRat.2) * 2 ^ 47 := nat_ac_4d _ _ _ _
    rw [hL, hR] at hm
    exact Nat.le_of_mul_le_mul_right hm (by decide : 0 < 2 ^ 47)

/-- Quotient upper bound when `x.expField ≤ 1079` (`|x| < 2^57`): `q.natAbs ≤ 22936644556890635`. -/
private theorem small_q_bound (x : F64) (q : Int)
    (hx : x.isfinite = true) (heL : 1025 ≤ x.expField) (heU : x.expField ≤ 1079)
    (hq : ExactDownQ x q) :
    q.natAbs ≤ 22936644556890635 := by
  have hrb := exactDownQ_r_bounds x q hx heL hq
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr (den_pos x hx)
  -- `|x| < 2^57`, i.e., `x.1.natAbs < x.2 * 2^57`
  have hx_lt57 : x.toRat.1.natAbs < x.toRat.2 * 2 ^ 57 := by
    have hu := finite_scale_upper x hx
    dsimp only at hu
    have hk : decodedScale x ≤ 4 := by
      unfold decodedScale; change (if x.expField = 0 then 1 else (x.expField : Int)) - 1023 - 52 ≤ 4; split <;> omega
    have h1 := Int.toNat_sub_toNat_neg (decodedScale x)
    have hpow_le : (decodedScale x).toNat ≤ 4 + (-decodedScale x).toNat := by omega
    have h2 : x.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale x).toNat) ≤ (x.toRat.2 * 2 ^ 57) * 2 ^ (-decodedScale x).toNat := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hpow_le
      have s1 : (x.toRat.2 * 2 ^ 57) * 2 ^ (-decodedScale x).toNat = x.toRat.2 * (2 ^ 53 * 2 ^ (4 + (-decodedScale x).toNat)) := by
        rw [Nat.pow_add, show (2 ^ 57 : Nat) = 2 ^ 53 * 2 ^ 4 by decide]; ac_rfl
      rw [s1]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hu h2)
  have hx_absI : -(x.toRat.2 * ((2 ^ 57 : Nat) : Int)) < x.toRat.1 ∧ x.toRat.1 < x.toRat.2 * ((2 ^ 57 : Nat) : Int) := by
    have hI := Int.ofNat_lt.mpr hx_lt57; rw [Int.natCast_mul] at hI; omega
  have hbound : 22936644556890636 * twoPiLo > (2 ^ 57 + 7) * ((2 ^ piCertBits : Nat) : Int) := by decide +kernel
  by_cases hq_le : q.natAbs ≤ 22936644556890635
  · exact hq_le
  · exfalso
    have hq_ge : 22936644556890636 ≤ q.natAbs := by omega
    by_cases hqp : 0 ≤ q
    · have hqI : 22936644556890636 ≤ q := by omega
      have htp : twoPiProdHi q = q * twoPiHi := by unfold twoPiProdHi; rw [if_pos hqp]
      have h1 : 22936644556890636 * twoPiLo ≤ twoPiProdHi q := by
        rw [htp]
        exact Int.mul_le_mul hqI (Int.le_of_lt twoPiLo_lt_twoPiHi) twoPiLo_nonneg_acc (by omega)
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdx)
      have h3 := Int.mul_lt_mul_of_pos_right hx_absI.2 (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))
      have h4 := Int.mul_lt_mul_of_pos_right hbound hdx
      have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
        Int.natCast_pos.mpr (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos _))
      have hlo := hrb.1
      rw [Int.add_mul (2 ^ 57) 7, Int.add_mul] at h4
      have s1 : (x.toRat.2 : Int) * ((2 ^ 57 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) =
          (2 ^ 57 : Int) * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) := by
        rw [show ((2 ^ 57 : Nat) : Int) = (2 ^ 57 : Int) by decide]
        exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = b * c * a) _ _ _
      have hpos7 : (0 : Int) < 7 * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) :=
        Int.mul_pos (Int.mul_pos (by decide) (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))) hdx
      rw [s1] at h3; omega
    · have hqI : 22936644556890636 ≤ -q := by omega
      have htp : twoPiProdLo q = q * twoPiHi := by unfold twoPiProdLo; rw [if_neg hqp]
      have h1 : 22936644556890636 * twoPiLo ≤ -twoPiProdLo q := by
        rw [htp, ← Int.neg_mul]
        exact Int.mul_le_mul hqI (Int.le_of_lt twoPiLo_lt_twoPiHi) twoPiLo_nonneg_acc (by omega)
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdx)
      have h3 := Int.mul_lt_mul_of_pos_right hx_absI.1 (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))
      have h4 := Int.mul_lt_mul_of_pos_right hbound hdx
      have hhi := hrb.2.2.2
      rw [Int.neg_mul] at h2 h3
      rw [Int.add_mul (2 ^ 57) 7, Int.add_mul] at h4
      have s1 : (x.toRat.2 : Int) * ((2 ^ 57 : Nat) : Int) * ((2 ^ piCertBits : Nat) : Int) =
          (2 ^ 57 : Int) * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) := by
        rw [show ((2 ^ 57 : Nat) : Int) = (2 ^ 57 : Int) by decide]
        exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = b * c * a) _ _ _
      have s2 : 7 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) = 7 * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) := by
        rw [Int.natCast_mul x.toRat.2]
        exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = a * c * b) _ _ _
      rw [s1] at h3; rw [s2] at hhi; omega

/-- Payne-Hanek CF trigger + midpoint-cell optimality (Region C: `1080 ≤ x.expField ≤ 2046`).
When some `r ∈ [rLo, rHi]` lies within `2^(-51) + 2^(-71)` of `z = mod_AbstractFloat x pi4o2.1`,
the 967-row CF table `paynehanek_cf_sound` certifies that `y = Fl.roundRat N D s` lands on
the unique nearest Float64 to `r_ex`, proving `NoWorseErr x y z q`. -/
private theorem cf_cell_of_close (x z : F64) (q k : Int) (N : Int) (D : Nat) (s : Bool)
    (hx : x.isfinite = true) (hz : z.isfinite = true) (hD : 0 < D)
    (heL : 1080 ≤ x.expField)
    (hq : ExactDownQ x q)
    (hk1 : 0 ≤ x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int))
    (hk2 : x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) <
      (pi4hNum : Int) * (x.toRat.2 : Int))
    (hz_spec : (z.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int) =
        (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) ∨
      (x.toRat.1 < 0 ∧ ∃ sz : Bool, z = Fl.roundRat
        (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int))
        (x.toRat.2 * 2 ^ 47) sz))
    (hN_lo : (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (D : Int) -
        N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
      ((D * x.toRat.2 * 2 ^ (piCertBits - 72) : Nat) : Int))
    (hN_hi : N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (D : Int) ≤
      ((D * x.toRat.2 * 2 ^ (piCertBits - 72) : Nat) : Int))
    (r : Int)
    (hr1 : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤ r)
    (hr2 : r ≤ x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int))
    (hclose : (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)).natAbs <
      (2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 71)) * x.toRat.2 * z.toRat.2) :
    NoWorseErr x (Fl.roundRat N D s) z q := by
  have heU : x.expField ≤ 2046 := by
    have hlt : x.expField < 2048 := Nat.mod_lt _ (by decide : 0 < 2048)
    unfold Fl.isfinite at hx; simp only [bne_iff_ne] at hx; change x.expField ≠ 2047 at hx; omega
  have hdxN := den_pos x hx
  have hdzN := den_pos z hz
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr hdxN
  have hdz : (0 : Int) < (z.toRat.2 : Int) := Int.natCast_pos.mpr hdzN
  have hrb := exactDownQ_r_bounds x q hx (by omega) hq
  -- Step 1: `|zExS - r| < (2^(piCertBits - 50) + 2^(piCertBits - 71)) * x.2`
  let zExS : Int := (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) *
    ((2 ^ (piCertBits - 47) : Nat) : Int)
  have hz_err : (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)).natAbs ≤
      2 ^ (piCertBits - 51) * x.toRat.2 * z.toRat.2 := by
    have hlt8 : x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) <
        ((x.toRat.2 * 2 ^ (47 + 3) : Nat) : Int) := by
      have hp : (pi4hNum : Int) < ((2 ^ (47 + 3) : Nat) : Int) := by decide
      have hm := Int.mul_lt_mul_of_pos_right hp hdx
      rw [Int.natCast_mul, Int.mul_comm (x.toRat.2 : Int)]; omega
    have h := mod_z_err_bound x z k 3 hx hz (by decide) (by decide) hk1 hlt8 hz_spec
    simpa only [show piCertBits + 3 - 54 = piCertBits - 51 by decide] using h
  have hzEx_close : (zExS - r).natAbs < (2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71)) * x.toRat.2 := by
    have htri := Int.natAbs_add_le
      (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int))
      (-(z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)))
    have hsum : (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)) +
        -(z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)) =
        (zExS - r) * (z.toRat.2 : Int) := by rw [Int.sub_mul]; omega
    rw [hsum, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at htri
    have hpow : (2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71)) * x.toRat.2 * z.toRat.2 =
        (2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 71)) * x.toRat.2 * z.toRat.2 +
        2 ^ (piCertBits - 51) * x.toRat.2 * z.toRat.2 := by
      have h50 : (2 ^ (piCertBits - 50) : Nat) = 2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 51) := by
        rw [show piCertBits - 50 = (piCertBits - 51) + 1 by decide, Nat.pow_succ, Nat.mul_two]
      rw [h50]; simp only [Nat.add_mul]; omega
    exact Nat.lt_of_mul_lt_mul_right (by omega : (zExS - r).natAbs * z.toRat.2 < ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71)) * x.toRat.2) * z.toRat.2)
  -- Step 2: Set `e, M, K` and verify `hLo, hHi` for `paynehanek_cf_sound e M K`!
  let e : Nat := x.expField - 1023
  let M : Nat := 2 ^ 52 + x.frac
  let xS : Nat := M * 2 ^ (piCertBits + e - 52)
  let K : Int := if x.signbit then q - k else k - q
  have hM1 : cfMMin ≤ M := by dsimp [cfMMin, M]; omega
  have hM2 : M < cfMMax := by
    have hfr : x.frac < 2 ^ 52 := Nat.mod_lt _ (by decide : 0 < 2 ^ 52)
    dsimp [cfMMax, M]; omega
  have hxt : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) = signedMantissa x.signbit xS * (x.toRat.2 : Int) :=
    normal_toRat_piCertBits x hx (by omega)
  have heps := eps_d_pos
  have hp47 : (2 ^ piCertBits : Nat) = 2 ^ 47 * 2 ^ (piCertBits - 47) := pow_47_piCert
  let P4 : Int := (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int)
  have hzEx_eq : zExS = x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - k * P4 * (x.toRat.2 : Int) := by
    dsimp only [zExS, P4]
    rw [Int.sub_mul, hp47, Int.natCast_mul (2 ^ 47)]
    exact sub_eq_sub
      ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (b * c)) _ _ _)
      ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = a * (b * d) * c) _ _ _ _)
  have hP4_pos : 0 < P4 := P4_pos
  have hP4_lo : twoPiLo = P4 + (epsLoNat : Int) := twoPiLo_eq_P4
  have hP4_hi : twoPiHi = P4 + (epsHiNat : Int) := twoPiHi_eq_P4
  have hzEx_nn : 0 ≤ zExS := Int.mul_nonneg hk1 (Int.natCast_nonneg _)
  have hzEx_lt : zExS < P4 * (x.toRat.2 : Int) := by
    have hm := Int.mul_lt_mul_of_pos_right hk2 (Int.natCast_pos.mpr (Nat.two_pow_pos (piCertBits - 47)))
    dsimp only [zExS, P4]
    have s1 : (pi4hNum : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) =
        (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) :=
      (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
    rw [s1] at hm; exact hm
  -- `xS ≥ 2^(piCertBits + 57) > 2 * twoPiHi`, so `q > 0` when `x.signbit = false` and `q < 0` when `x.signbit = true`!
  have hxS_big : 2 * twoPiHi < (xS : Int) := by
    have h1 : 2 ^ (piCertBits + 57) ≤ xS := by
      dsimp only [xS]
      have hp1 : 2 ^ (piCertBits + 57) = 2 ^ 52 * 2 ^ (piCertBits + 5) := by
        rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide)
      rw [hp1]
      have hpc52 : 52 ≤ piCertBits := by decide
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 2 * twoPiHi < ((2 ^ (piCertBits + 57) : Nat) : Int) := by decide +kernel
    omega
  have hpow_e5 : xS = M * 2 ^ (e - 5) * 2 ^ (piCertBits - 47) := by
    dsimp only [xS]; rw [Nat.mul_assoc, ← Nat.pow_add]
    have hpc52 : 52 ≤ piCertBits := by decide
    exact congrArg (M * 2 ^ ·) (by omega)
  have hthLo_le : (thetaLo e : Int) * (dLoNat : Int) ≤ (epsLoNat : Int) * ((2 ^ (e - 5 + cfShiftBits) : Nat) : Int) := by
    have h := Nat.div_mul_le_self (epsLoNat * 2 ^ (e - 5 + cfShiftBits)) dLoNat
    have hI := Int.ofNat_le.mpr h; simp only [Int.natCast_mul] at hI; exact hI
  have hthHi_ge : (epsHiNat : Int) * ((2 ^ (e - 5 + cfShiftBits) : Nat) : Int) ≤ (thetaHi e : Int) * (dHiNat : Int) := by
    have hdpos : 0 < dHiNat := heps.2.2.2.2.2.2.2.2.2.2.2
    have hdm := Nat.div_add_mod (epsHiNat * 2 ^ (e - 5 + cfShiftBits) + dHiNat - 1) dHiNat
    have hmlt := Nat.mod_lt (epsHiNat * 2 ^ (e - 5 + cfShiftBits) + dHiNat - 1) hdpos
    have hN : epsHiNat * 2 ^ (e - 5 + cfShiftBits) ≤ thetaHi e * dHiNat := by
      unfold thetaHi; rw [Nat.mul_comm] at hdm; omega
    have hI := Int.ofNat_le.mpr hN; simp only [Int.natCast_mul] at hI; exact hI
  have htol_lo : (((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71)) : Nat) + epsLoNat) * cfInvTol ≤ twoPiLoNat := by
    decide +kernel
  have htol_hi : (((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71)) : Nat) + epsHiNat) * cfInvTol ≤ twoPiHiNat := by
    decide +kernel
  have hcf_bounds :
      (M : Int) * (thetaLo e : Int) * (cfInvTol : Int) - K * ((cfScale * cfInvTol : Nat) : Int) ≤ (cfScale : Int) ∧
      K * ((cfScale * cfInvTol : Nat) : Int) - (M : Int) * (thetaHi e : Int) * (cfInvTol : Int) ≤ (cfScale : Int) := by
    have hdiff_I : -(((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (x.toRat.2 : Int)) ≤ zExS - r ∧
        zExS - r ≤ ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (x.toRat.2 : Int) := by
      have hI := Int.ofNat_lt.mpr hzEx_close; rw [Int.natCast_mul] at hI; omega
    have hpow_cf : ((2 ^ (e - 5 + cfShiftBits) : Nat) : Int) = ((2 ^ (e - 5) : Nat) : Int) * (cfScale : Int) := by
      unfold cfScale; rw [Nat.pow_add, Int.natCast_mul]
    have h_pos_dLo : (0 : Int) < (dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) :=
      Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr heps.2.2.2.2.2.2.2.2.2.2.1) (Int.natCast_pos.mpr (Nat.two_pow_pos _))) hdx
    have h_pos_dHi : (0 : Int) < (dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) :=
      Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr heps.2.2.2.2.2.2.2.2.2.2.2) (Int.natCast_pos.mpr (Nat.two_pow_pos _))) hdx
    cases hs : x.signbit
    · -- Positive `x`: `x.1 * 2^piCertBits = xS * x.2`, `q > 0`, `K = k - q`
      rw [hs] at hxt; simp only [signedMantissa, Bool.false_eq_true, ite_false] at hxt
      have hK_eq : K = k - q := by simp [K, hs]
      have hq_pos : 0 ≤ q := by
        by_cases h : 0 ≤ q; · exact h
        · exfalso
          have htp : twoPiProdLo q ≤ 0 := by
            unfold twoPiProdLo; rw [if_neg h]
            exact Int.mul_nonpos_of_nonpos_of_nonneg (show q ≤ 0 by omega) (Int.le_of_lt heps.2.1)
          have hhi := hrb.2.2.1
          rw [hxt] at hhi
          have : twoPiProdLo q * (x.toRat.2 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg htp (Int.le_of_lt hdx)
          have hmul := Int.mul_lt_mul_of_pos_right hxS_big hdx
          rw [Int.mul_assoc 2 twoPiHi] at hmul
          have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
            Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
          have htp_pos : 0 < twoPiHi * (x.toRat.2 : Int) := Int.mul_pos heps.2.1 hdx
          omega
      have htpLo : twoPiProdLo q = q * twoPiLo := by unfold twoPiProdLo; rw [if_pos hq_pos]
      have htpHi : twoPiProdHi q = q * twoPiHi := by unfold twoPiProdHi; rw [if_pos hq_pos]
      rw [hxt, htpHi] at hr1; rw [hxt, htpLo] at hr2
      rw [hxt] at hzEx_eq
      -- `q * twoPiLo * x.2 ≤ xS * x.2 - r ≤ q * twoPiHi * x.2` and `k * P4 * x.2 = xS * x.2 - zExS`
      have hK_lo_raw : ((xS : Int) * (epsLoNat : Int) * (x.toRat.2 : Int)) -
          ((zExS - r) * P4 + zExS * (epsLoNat : Int)) ≤ K * P4 * twoPiLo * (x.toRat.2 : Int) := by
        have h1 := Int.mul_le_mul_of_nonneg_right (show q * twoPiLo * (x.toRat.2 : Int) ≤ (xS : Int) * (x.toRat.2 : Int) - r by omega) (Int.le_of_lt hP4_pos)
        have h2 : k * P4 * (x.toRat.2 : Int) * twoPiLo = ((xS : Int) * (x.toRat.2 : Int) - zExS) * twoPiLo :=
          congrArg (· * twoPiLo) (by omega)
        rw [hK_eq, Int.sub_mul k q, Int.sub_mul (k * P4), Int.sub_mul (k * P4 * twoPiLo)]
        have a1 : k * P4 * twoPiLo * (x.toRat.2 : Int) = k * P4 * (x.toRat.2 : Int) * twoPiLo :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        have a2 : q * P4 * twoPiLo * (x.toRat.2 : Int) = q * twoPiLo * (x.toRat.2 : Int) * P4 :=
          (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = a * c * d * b) _ _ _ _
        rw [a1, a2, h2]
        rw [Int.sub_mul, hP4_lo] at h1
        rw [Int.sub_mul ((xS : Int) * (x.toRat.2 : Int)) zExS, Int.sub_mul zExS r, hP4_lo,
          Int.mul_add ((xS : Int) * (x.toRat.2 : Int)), Int.mul_add zExS]
        have a3 : (xS : Int) * (x.toRat.2 : Int) * (epsLoNat : Int) = (xS : Int) * (epsLoNat : Int) * (x.toRat.2 : Int) :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        rw [a3]; omega
      have hK_hi_raw : K * P4 * twoPiHi * (x.toRat.2 : Int) ≤
          (xS : Int) * (epsHiNat : Int) * (x.toRat.2 : Int) + (r - zExS) * P4 := by
        have h1 := Int.mul_le_mul_of_nonneg_right (show (xS : Int) * (x.toRat.2 : Int) - r ≤ q * twoPiHi * (x.toRat.2 : Int) by omega) (Int.le_of_lt hP4_pos)
        have h2 : k * P4 * (x.toRat.2 : Int) * twoPiHi = ((xS : Int) * (x.toRat.2 : Int) - zExS) * twoPiHi :=
          congrArg (· * twoPiHi) (by omega)
        rw [hK_eq, Int.sub_mul k q, Int.sub_mul (k * P4), Int.sub_mul (k * P4 * twoPiHi)]
        have a1 : k * P4 * twoPiHi * (x.toRat.2 : Int) = k * P4 * (x.toRat.2 : Int) * twoPiHi :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        have a2 : q * P4 * twoPiHi * (x.toRat.2 : Int) = q * twoPiHi * (x.toRat.2 : Int) * P4 :=
          (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = a * c * d * b) _ _ _ _
        rw [a1, a2, h2]
        rw [Int.sub_mul, hP4_hi] at h1
        rw [Int.sub_mul ((xS : Int) * (x.toRat.2 : Int)) zExS, Int.sub_mul r zExS, hP4_hi,
          Int.mul_add ((xS : Int) * (x.toRat.2 : Int)), Int.mul_add zExS]
        have hznn : 0 ≤ zExS * (epsHiNat : Int) := Int.mul_nonneg hzEx_nn (Int.natCast_nonneg _)
        have a3 : (xS : Int) * (x.toRat.2 : Int) * (epsHiNat : Int) = (xS : Int) * (epsHiNat : Int) * (x.toRat.2 : Int) :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        rw [a3]; omega
      constructor
      · -- `hLo`: multiply by `dLoNat * 2^(piCertBits - 47) * x.2`
        apply Int.le_of_mul_le_mul_right _ h_pos_dLo
        have hP4d : P4 * twoPiLo = (dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
          dsimp only [P4]; rw [heps.2.2.2.2.2.2.2.2.1]
          exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        have hM_le : (M : Int) * (thetaLo e : Int) * (cfInvTol : Int) * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) ≤
            (xS : Int) * (epsLoNat : Int) * (x.toRat.2 : Int) * ((cfScale * cfInvTol : Nat) : Int) := by
          have hm := Int.mul_le_mul_of_nonneg_left hthLo_le (Int.natCast_nonneg (M * cfInvTol * 2 ^ (piCertBits - 47) * x.toRat.2))
          rw [hpow_e5]
          rw [hpow_cf] at hm
          simp only [Int.natCast_mul] at hm ⊢
          have s1 : (M : Int) * (cfInvTol : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) * ((thetaLo e : Int) * (dLoNat : Int)) =
              (M : Int) * (thetaLo e : Int) * (cfInvTol : Int) * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) :=
            (fun a b c d e f : Int => by ac_rfl : ∀ a b c d e f : Int, a * b * c * d * (e * f) = a * e * b * (f * c * d)) _ _ _ _ _ _
          have s2 : (M : Int) * (cfInvTol : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) * ((epsLoNat : Int) * (((2 ^ (e - 5) : Nat) : Int) * (cfScale : Int))) =
              (M : Int) * ((2 ^ (e - 5) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (epsLoNat : Int) * (x.toRat.2 : Int) * ((cfScale : Int) * (cfInvTol : Int)) :=
            (fun a b c d e f g : Int => by ac_rfl : ∀ a b c d e f g : Int, a * b * c * d * (e * (f * g)) = a * f * c * e * d * (g * b)) _ _ _ _ _ _ _
          rw [s1, s2] at hm; exact hm
        have hK_sc := Int.mul_le_mul_of_nonneg_right hK_lo_raw (Int.natCast_nonneg (cfScale * cfInvTol))
        rw [Int.mul_assoc K P4, hP4d] at hK_sc
        have herr_le : ((zExS - r) * P4 + zExS * (epsLoNat : Int)) * ((cfScale * cfInvTol : Nat) : Int) ≤
            (cfScale : Int) * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) := by
          have h1 : (zExS - r) * P4 ≤ ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (x.toRat.2 : Int) * P4 :=
            Int.mul_le_mul_of_nonneg_right hdiff_I.2 (Int.le_of_lt hP4_pos)
          have h2 : zExS * (epsLoNat : Int) ≤ P4 * (x.toRat.2 : Int) * (epsLoNat : Int) :=
            Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hzEx_lt) (Int.natCast_nonneg _)
          have h3 : (zExS - r) * P4 + zExS * (epsLoNat : Int) ≤
              ((((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) + epsLoNat : Nat) : Int)) * (P4 * (x.toRat.2 : Int)) := by
            rw [Int.natCast_add, Int.add_mul]
            have a1 : ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (x.toRat.2 : Int) * P4 =
                ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (P4 * (x.toRat.2 : Int)) :=
              (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (c * b)) _ _ _
            have a2 : P4 * (x.toRat.2 : Int) * (epsLoNat : Int) = (epsLoNat : Int) * (P4 * (x.toRat.2 : Int)) := Int.mul_comm _ _
            rw [a1] at h1; rw [a2] at h2; omega
          have h4 := Int.mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg (cfScale * cfInvTol))
          have htolI := Int.ofNat_le.mpr htol_lo
          rw [Int.natCast_mul, heps.2.2.1] at htolI
          have h5 := Int.mul_le_mul_of_nonneg_right htolI (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hP4_pos) (Int.le_of_lt hdx)) (Int.natCast_nonneg cfScale))
          have sL : (((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) + epsLoNat : Nat) : Int) * (P4 * (x.toRat.2 : Int)) * ((cfScale * cfInvTol : Nat) : Int) =
              ((((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) + epsLoNat : Nat) : Int) * (cfInvTol : Int)) * (P4 * (x.toRat.2 : Int) * (cfScale : Int)) := by
            rw [Int.natCast_mul cfScale]
            exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = a * d * (b * c)) _ _ _ _
          have sR : twoPiLo * (P4 * (x.toRat.2 : Int) * (cfScale : Int)) =
              (cfScale : Int) * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) := by
            rw [← hP4d]
            exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * (b * c * d) = d * (b * a * c)) _ _ _ _
          rw [sL] at h4; rw [sR] at h5; exact Int.le_trans h4 h5
        have hK_a : K * ((cfScale * cfInvTol : Nat) : Int) * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) =
            K * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int)) * (x.toRat.2 : Int) * ((cfScale * cfInvTol : Nat) : Int) :=
          (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = a * c * d * b) _ _ _ _
        rw [Int.sub_mul, hK_a]; rw [Int.sub_mul] at hK_sc; omega
      · -- `hHi`: multiply by `dHiNat * 2^(piCertBits - 47) * x.2`
        apply Int.le_of_mul_le_mul_right _ h_pos_dHi
        have hP4d : P4 * twoPiHi = (dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
          dsimp only [P4]; rw [heps.2.2.2.2.2.2.2.2.2.1]
          exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        have hM_ge : (xS : Int) * (epsHiNat : Int) * (x.toRat.2 : Int) * ((cfScale * cfInvTol : Nat) : Int) ≤
            (M : Int) * (thetaHi e : Int) * (cfInvTol : Int) * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) := by
          have hm := Int.mul_le_mul_of_nonneg_left hthHi_ge (Int.natCast_nonneg (M * cfInvTol * 2 ^ (piCertBits - 47) * x.toRat.2))
          rw [hpow_e5]
          rw [hpow_cf] at hm
          simp only [Int.natCast_mul] at hm ⊢
          have s1 : (M : Int) * (cfInvTol : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) * ((thetaHi e : Int) * (dHiNat : Int)) =
              (M : Int) * (thetaHi e : Int) * (cfInvTol : Int) * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) :=
            (fun a b c d e f : Int => by ac_rfl : ∀ a b c d e f : Int, a * b * c * d * (e * f) = a * e * b * (f * c * d)) _ _ _ _ _ _
          have s2 : (M : Int) * (cfInvTol : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) * ((epsHiNat : Int) * (((2 ^ (e - 5) : Nat) : Int) * (cfScale : Int))) =
              (M : Int) * ((2 ^ (e - 5) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (epsHiNat : Int) * (x.toRat.2 : Int) * ((cfScale : Int) * (cfInvTol : Int)) :=
            (fun a b c d e f g : Int => by ac_rfl : ∀ a b c d e f g : Int, a * b * c * d * (e * (f * g)) = a * f * c * e * d * (g * b)) _ _ _ _ _ _ _
          rw [s1, s2] at hm; exact hm
        have hK_sc := Int.mul_le_mul_of_nonneg_right hK_hi_raw (Int.natCast_nonneg (cfScale * cfInvTol))
        rw [Int.mul_assoc K P4, hP4d] at hK_sc
        have herr_le : ((r - zExS) * P4) * ((cfScale * cfInvTol : Nat) : Int) ≤
            (cfScale : Int) * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) := by
          have h1 : (r - zExS) * P4 ≤ ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (x.toRat.2 : Int) * P4 :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hP4_pos)
          have h4 := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg (cfScale * cfInvTol))
          have htolI : ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (cfInvTol : Int) ≤ twoPiHi := by
            have hnn : (0 : Int) ≤ (epsHiNat : Int) * (cfInvTol : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            have := Int.ofNat_le.mpr htol_hi; rw [Int.natCast_mul, Int.natCast_add, Int.add_mul, heps.2.2.2.1] at this; omega
          have h5 := Int.mul_le_mul_of_nonneg_right htolI (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hP4_pos) (Int.le_of_lt hdx)) (Int.natCast_nonneg cfScale))
          have sL : ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (x.toRat.2 : Int) * P4 * ((cfScale * cfInvTol : Nat) : Int) =
              (((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (cfInvTol : Int)) * (P4 * (x.toRat.2 : Int) * (cfScale : Int)) := by
            rw [Int.natCast_mul cfScale]
            exact (fun a b c d e : Int => by ac_rfl : ∀ a b c d e : Int, a * b * c * (d * e) = a * e * (c * b * d)) _ _ _ _ _
          have sR : twoPiHi * (P4 * (x.toRat.2 : Int) * (cfScale : Int)) =
              (cfScale : Int) * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) := by
            rw [← hP4d]
            exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * (b * c * d) = d * (b * a * c)) _ _ _ _
          rw [sL] at h4; rw [sR] at h5; exact Int.le_trans h4 h5
        have hK_a : K * ((cfScale * cfInvTol : Nat) : Int) * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) =
            K * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int)) * (x.toRat.2 : Int) * ((cfScale * cfInvTol : Nat) : Int) :=
          (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = a * c * d * b) _ _ _ _
        rw [Int.sub_mul, hK_a]; rw [Int.add_mul] at hK_sc; omega
    · -- Negative `x`: `x.1 * 2^piCertBits = -xS * x.2`, `q < 0`, `K = q - k = (-k) - (-q)`
      rw [hs] at hxt; simp only [signedMantissa, ite_true, Int.neg_mul] at hxt
      have hK_eq : K = (-k) - (-q) := by simp [K, hs]; omega
      have hq_neg : ¬ 0 ≤ q := by
        intro hqp
        have htp : 0 ≤ twoPiProdHi q := by
          unfold twoPiProdHi; rw [if_pos hqp]
          exact Int.mul_nonneg hqp (Int.le_of_lt heps.2.1)
        have hlo := hrb.1
        rw [hxt] at hlo
        have : 0 ≤ twoPiProdHi q * (x.toRat.2 : Int) := Int.mul_nonneg htp (Int.le_of_lt hdx)
        have htp_pos : 0 < twoPiHi := heps.2.1
        have : (0 : Int) < (xS : Int) * (x.toRat.2 : Int) := Int.mul_pos (by omega) hdx
        have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
        omega
      have htpLo : twoPiProdLo q = q * twoPiHi := by unfold twoPiProdLo; rw [if_neg hq_neg]
      have htpHi : twoPiProdHi q = q * twoPiLo := by unfold twoPiProdHi; rw [if_neg hq_neg]
      rw [hxt, htpHi] at hr1; rw [hxt, htpLo] at hr2
      rw [hxt] at hzEx_eq
      -- `(-q) * twoPiLo * x.2 ≤ xS * x.2 + r ≤ (-q) * twoPiHi * x.2` and `(-k) * P4 * x.2 = xS * x.2 + zExS`
      have hK_lo_raw : (xS : Int) * (epsLoNat : Int) * (x.toRat.2 : Int) - (r - zExS) * P4 ≤
          K * P4 * twoPiLo * (x.toRat.2 : Int) := by
        have h1 := Int.mul_le_mul_of_nonneg_right
          (show (-q) * twoPiLo * (x.toRat.2 : Int) ≤ (xS : Int) * (x.toRat.2 : Int) + r by rw [Int.neg_mul, Int.neg_mul]; omega)
          (Int.le_of_lt hP4_pos)
        have h2 : (-k) * P4 * (x.toRat.2 : Int) * twoPiLo = ((xS : Int) * (x.toRat.2 : Int) + zExS) * twoPiLo :=
          congrArg (· * twoPiLo) (by rw [Int.neg_mul, Int.neg_mul]; omega)
        rw [hK_eq, Int.sub_mul (-k) (-q), Int.sub_mul ((-k) * P4), Int.sub_mul ((-k) * P4 * twoPiLo)]
        have a1 : (-k) * P4 * twoPiLo * (x.toRat.2 : Int) = (-k) * P4 * (x.toRat.2 : Int) * twoPiLo :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        have a2 : (-q) * P4 * twoPiLo * (x.toRat.2 : Int) = (-q) * twoPiLo * (x.toRat.2 : Int) * P4 :=
          (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = a * c * d * b) _ _ _ _
        rw [a1, a2, h2]
        rw [Int.add_mul, hP4_lo] at h1
        rw [Int.add_mul ((xS : Int) * (x.toRat.2 : Int)) zExS, Int.sub_mul r zExS, hP4_lo,
          Int.mul_add ((xS : Int) * (x.toRat.2 : Int)), Int.mul_add zExS]
        have hznn : 0 ≤ zExS * (epsLoNat : Int) := Int.mul_nonneg hzEx_nn (Int.natCast_nonneg _)
        have a3 : (xS : Int) * (x.toRat.2 : Int) * (epsLoNat : Int) = (xS : Int) * (epsLoNat : Int) * (x.toRat.2 : Int) :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        rw [a3]; omega
      have hK_hi_raw : K * P4 * twoPiHi * (x.toRat.2 : Int) ≤
          (xS : Int) * (epsHiNat : Int) * (x.toRat.2 : Int) + ((zExS - r) * P4 + zExS * (epsHiNat : Int)) := by
        have h1 := Int.mul_le_mul_of_nonneg_right
          (show (xS : Int) * (x.toRat.2 : Int) + r ≤ (-q) * twoPiHi * (x.toRat.2 : Int) by rw [Int.neg_mul, Int.neg_mul]; omega)
          (Int.le_of_lt hP4_pos)
        have h2 : (-k) * P4 * (x.toRat.2 : Int) * twoPiHi = ((xS : Int) * (x.toRat.2 : Int) + zExS) * twoPiHi :=
          congrArg (· * twoPiHi) (by rw [Int.neg_mul, Int.neg_mul]; omega)
        rw [hK_eq, Int.sub_mul (-k) (-q), Int.sub_mul ((-k) * P4), Int.sub_mul ((-k) * P4 * twoPiHi)]
        have a1 : (-k) * P4 * twoPiHi * (x.toRat.2 : Int) = (-k) * P4 * (x.toRat.2 : Int) * twoPiHi :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        have a2 : (-q) * P4 * twoPiHi * (x.toRat.2 : Int) = (-q) * twoPiHi * (x.toRat.2 : Int) * P4 :=
          (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = a * c * d * b) _ _ _ _
        rw [a1, a2, h2]
        rw [Int.add_mul, hP4_hi] at h1
        rw [Int.add_mul ((xS : Int) * (x.toRat.2 : Int)) zExS, Int.sub_mul zExS r, hP4_hi,
          Int.mul_add ((xS : Int) * (x.toRat.2 : Int)), Int.mul_add zExS]
        have a3 : (xS : Int) * (x.toRat.2 : Int) * (epsHiNat : Int) = (xS : Int) * (epsHiNat : Int) * (x.toRat.2 : Int) :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        rw [a3]; omega
      constructor
      · apply Int.le_of_mul_le_mul_right _ h_pos_dLo
        have hP4d : P4 * twoPiLo = (dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
          dsimp only [P4]; rw [heps.2.2.2.2.2.2.2.2.1]
          exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        have hM_le : (M : Int) * (thetaLo e : Int) * (cfInvTol : Int) * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) ≤
            (xS : Int) * (epsLoNat : Int) * (x.toRat.2 : Int) * ((cfScale * cfInvTol : Nat) : Int) := by
          have hm := Int.mul_le_mul_of_nonneg_left hthLo_le (Int.natCast_nonneg (M * cfInvTol * 2 ^ (piCertBits - 47) * x.toRat.2))
          rw [hpow_e5]
          rw [hpow_cf] at hm
          simp only [Int.natCast_mul] at hm ⊢
          have s1 : (M : Int) * (cfInvTol : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) * ((thetaLo e : Int) * (dLoNat : Int)) =
              (M : Int) * (thetaLo e : Int) * (cfInvTol : Int) * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) :=
            (fun a b c d e f : Int => by ac_rfl : ∀ a b c d e f : Int, a * b * c * d * (e * f) = a * e * b * (f * c * d)) _ _ _ _ _ _
          have s2 : (M : Int) * (cfInvTol : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) * ((epsLoNat : Int) * (((2 ^ (e - 5) : Nat) : Int) * (cfScale : Int))) =
              (M : Int) * ((2 ^ (e - 5) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (epsLoNat : Int) * (x.toRat.2 : Int) * ((cfScale : Int) * (cfInvTol : Int)) :=
            (fun a b c d e f g : Int => by ac_rfl : ∀ a b c d e f g : Int, a * b * c * d * (e * (f * g)) = a * f * c * e * d * (g * b)) _ _ _ _ _ _ _
          rw [s1, s2] at hm; exact hm
        have hK_sc := Int.mul_le_mul_of_nonneg_right hK_lo_raw (Int.natCast_nonneg (cfScale * cfInvTol))
        rw [Int.mul_assoc K P4, hP4d] at hK_sc
        have herr_le : ((r - zExS) * P4) * ((cfScale * cfInvTol : Nat) : Int) ≤
            (cfScale : Int) * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) := by
          have h1 : (r - zExS) * P4 ≤ ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (x.toRat.2 : Int) * P4 :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hP4_pos)
          have h4 := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg (cfScale * cfInvTol))
          have htolI : ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (cfInvTol : Int) ≤ twoPiLo := by
            have hnn : (0 : Int) ≤ (epsLoNat : Int) * (cfInvTol : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            have := Int.ofNat_le.mpr htol_lo; rw [Int.natCast_mul, Int.natCast_add, Int.add_mul, heps.2.2.1] at this; omega
          have h5 := Int.mul_le_mul_of_nonneg_right htolI (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hP4_pos) (Int.le_of_lt hdx)) (Int.natCast_nonneg cfScale))
          have sL : ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (x.toRat.2 : Int) * P4 * ((cfScale * cfInvTol : Nat) : Int) =
              (((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (cfInvTol : Int)) * (P4 * (x.toRat.2 : Int) * (cfScale : Int)) := by
            rw [Int.natCast_mul cfScale]
            exact (fun a b c d e : Int => by ac_rfl : ∀ a b c d e : Int, a * b * c * (d * e) = a * e * (c * b * d)) _ _ _ _ _
          have sR : twoPiLo * (P4 * (x.toRat.2 : Int) * (cfScale : Int)) =
              (cfScale : Int) * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) := by
            rw [← hP4d]
            exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * (b * c * d) = d * (b * a * c)) _ _ _ _
          rw [sL] at h4; rw [sR] at h5; exact Int.le_trans h4 h5
        have hK_a : K * ((cfScale * cfInvTol : Nat) : Int) * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) =
            K * ((dLoNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int)) * (x.toRat.2 : Int) * ((cfScale * cfInvTol : Nat) : Int) :=
          (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = a * c * d * b) _ _ _ _
        rw [Int.sub_mul, hK_a]; rw [Int.sub_mul] at hK_sc; omega
      · apply Int.le_of_mul_le_mul_right _ h_pos_dHi
        have hP4d : P4 * twoPiHi = (dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
          dsimp only [P4]; rw [heps.2.2.2.2.2.2.2.2.2.1]
          exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        have hM_ge : (xS : Int) * (epsHiNat : Int) * (x.toRat.2 : Int) * ((cfScale * cfInvTol : Nat) : Int) ≤
            (M : Int) * (thetaHi e : Int) * (cfInvTol : Int) * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) := by
          have hm := Int.mul_le_mul_of_nonneg_left hthHi_ge (Int.natCast_nonneg (M * cfInvTol * 2 ^ (piCertBits - 47) * x.toRat.2))
          rw [hpow_e5]
          rw [hpow_cf] at hm
          simp only [Int.natCast_mul] at hm ⊢
          have s1 : (M : Int) * (cfInvTol : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) * ((thetaHi e : Int) * (dHiNat : Int)) =
              (M : Int) * (thetaHi e : Int) * (cfInvTol : Int) * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) :=
            (fun a b c d e f : Int => by ac_rfl : ∀ a b c d e f : Int, a * b * c * d * (e * f) = a * e * b * (f * c * d)) _ _ _ _ _ _
          have s2 : (M : Int) * (cfInvTol : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) * ((epsHiNat : Int) * (((2 ^ (e - 5) : Nat) : Int) * (cfScale : Int))) =
              (M : Int) * ((2 ^ (e - 5) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (epsHiNat : Int) * (x.toRat.2 : Int) * ((cfScale : Int) * (cfInvTol : Int)) :=
            (fun a b c d e f g : Int => by ac_rfl : ∀ a b c d e f g : Int, a * b * c * d * (e * (f * g)) = a * f * c * e * d * (g * b)) _ _ _ _ _ _ _
          rw [s1, s2] at hm; exact hm
        have hK_sc := Int.mul_le_mul_of_nonneg_right hK_hi_raw (Int.natCast_nonneg (cfScale * cfInvTol))
        rw [Int.mul_assoc K P4, hP4d] at hK_sc
        have herr_le : ((zExS - r) * P4 + zExS * (epsHiNat : Int)) * ((cfScale * cfInvTol : Nat) : Int) ≤
            (cfScale : Int) * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) := by
          have h1 : (zExS - r) * P4 ≤ ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (x.toRat.2 : Int) * P4 :=
            Int.mul_le_mul_of_nonneg_right hdiff_I.2 (Int.le_of_lt hP4_pos)
          have h2 : zExS * (epsHiNat : Int) ≤ P4 * (x.toRat.2 : Int) * (epsHiNat : Int) :=
            Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hzEx_lt) (Int.natCast_nonneg _)
          have h3 : (zExS - r) * P4 + zExS * (epsHiNat : Int) ≤
              ((((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) + epsHiNat : Nat) : Int)) * (P4 * (x.toRat.2 : Int)) := by
            rw [Int.natCast_add, Int.add_mul]
            have a1 : ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (x.toRat.2 : Int) * P4 =
                ((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) : Int) * (P4 * (x.toRat.2 : Int)) :=
              (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (c * b)) _ _ _
            have a2 : P4 * (x.toRat.2 : Int) * (epsHiNat : Int) = (epsHiNat : Int) * (P4 * (x.toRat.2 : Int)) := Int.mul_comm _ _
            rw [a1] at h1; rw [a2] at h2; omega
          have h4 := Int.mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg (cfScale * cfInvTol))
          have htolI := Int.ofNat_le.mpr htol_hi
          rw [Int.natCast_mul, heps.2.2.2.1] at htolI
          have h5 := Int.mul_le_mul_of_nonneg_right htolI (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hP4_pos) (Int.le_of_lt hdx)) (Int.natCast_nonneg cfScale))
          have sL : (((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) + epsHiNat : Nat) : Int) * (P4 * (x.toRat.2 : Int)) * ((cfScale * cfInvTol : Nat) : Int) =
              ((((2 ^ (piCertBits - 50) + 2 ^ (piCertBits - 71) : Nat) + epsHiNat : Nat) : Int) * (cfInvTol : Int)) * (P4 * (x.toRat.2 : Int) * (cfScale : Int)) := by
            rw [Int.natCast_mul cfScale]
            exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = a * d * (b * c)) _ _ _ _
          have sR : twoPiHi * (P4 * (x.toRat.2 : Int) * (cfScale : Int)) =
              (cfScale : Int) * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) := by
            rw [← hP4d]
            exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * (b * c * d) = d * (b * a * c)) _ _ _ _
          rw [sL] at h4; rw [sR] at h5; exact Int.le_trans h4 h5
        have hK_a : K * ((cfScale * cfInvTol : Nat) : Int) * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int)) =
            K * ((dHiNat : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int)) * (x.toRat.2 : Int) * ((cfScale * cfInvTol : Nat) : Int) :=
          (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = a * c * d * b) _ _ _ _
        rw [Int.sub_mul, hK_a]; rw [Int.add_mul] at hK_sc; omega
  -- Step 3: Invoke the 967-row Payne-Hanek CF certificate!
  have hpair := paynehanek_cf_sound e M K (by omega) (by omega) hM1 hM2 hcf_bounds.1 hcf_bounds.2
  obtain ⟨qPos, hq1, hq2, hq3, hhalfPos, hhalfNeg⟩ := checkMidpointPair_sound e M hpair
  -- Helper: unpack `checkMidpointHalf aLo aHi = true` with `rLo = aLo * x.2, rHi = aHi * x.2, aHi < 2^1235`
  have apply_half : ∀ (aLo aHi : Nat),
      checkMidpointHalf aLo aHi = true →
      aHi < 2 ^ 1235 →
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) = (aLo : Int) * (x.toRat.2 : Int) →
      x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) = (aHi : Int) * (x.toRat.2 : Int) →
      NoWorseErr x (Fl.roundRat N D s) z q := by
    intro aLo aHi hhalf haHi_lt hrLo_eq hrHi_eq
    obtain ⟨b, kCell, hbL, hb_lo, ha_le, hb_hi, hk_lo, hk_hi, hsep_n⟩ := checkMidpointHalf_sound aLo aHi hhalf
    have hbU : b ≤ 1234 := by
      by_cases h : b ≤ 1234; · exact h
      · exfalso
        have : 2 ^ 1235 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    let t : Nat := piCertBits + 52 - b
    have ht_eq : piCertBits - t = b - 52 := by dsimp only [t]; change 1232 - (1232 + 52 - b) = b - 52; omega
    have hkCell1 : 2 ^ 52 ≤ kCell := by
      have h1 : 2 ^ 52 * 2 ^ (b - 52) = 2 ^ b := by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      have h2 : 2 ^ 52 * 2 ^ (b - 52) < (kCell + 1) * 2 ^ (b - 52) := by omega
      have := Nat.lt_of_mul_lt_mul_right h2; omega
    have hkCell2 : kCell < 2 ^ 53 := by
      have h1 : 2 ^ (b + 1) = 2 ^ 53 * 2 ^ (b - 52) := by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      have h2 : kCell * 2 ^ (b - 52) < 2 ^ 53 * 2 ^ (b - 52) := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
    apply noWorseErr_of_approx_cell_pos x z q N D s kCell t 68 72 hx hz hD
      hkCell1 hkCell2 (by dsimp only [t]; change 1 ≤ 1232 + 52 - b; omega) (by dsimp only [t]; change 1232 + 52 - b ≤ 62; omega)
      (by decide) (by dsimp only [t]; change 1232 + 52 - b + 2 < 72; omega) (by decide)
    · rw [hrLo_eq, ht_eq]
      have h1 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk_lo) (Int.le_of_lt hdx)
      rw [Int.natCast_mul kCell] at h1; rw [Int.natCast_mul x.toRat.2]
      have s1 : (kCell : Int) * ((2 ^ (b - 52) : Nat) : Int) * (x.toRat.2 : Int) =
          (kCell : Int) * ((x.toRat.2 : Int) * ((2 ^ (b - 52) : Nat) : Int)) :=
        (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (c * b)) _ _ _
      rw [s1] at h1; exact h1
    · rw [hrHi_eq, ht_eq]
      have h1 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.le_of_lt hk_hi)) (Int.le_of_lt hdx)
      rw [Int.natCast_mul (kCell + 1)] at h1; rw [Int.natCast_mul x.toRat.2]
      have s1 : ((kCell + 1 : Nat) : Int) * ((2 ^ (b - 52) : Nat) : Int) * (x.toRat.2 : Int) =
          ((kCell + 1 : Nat) : Int) * ((x.toRat.2 : Int) * ((2 ^ (b - 52) : Nat) : Int)) :=
        (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (c * b)) _ _ _
      rw [s1] at h1; exact h1
    · rw [hrLo_eq, hrHi_eq, ht_eq]
      have h2m : 2 * (kCell * 2 ^ (b - 52) + 2 ^ (b - 53)) = (2 * kCell + 1) * 2 ^ (b - 52) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
        have hp : 2 * 2 ^ (b - 53) = 2 ^ (b - 52) := by
          rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
        rw [hp, Nat.mul_assoc]
      rcases hsep_n with hL | hR
      · left
        have h1 := Nat.mul_le_mul_left 2 hL
        rw [h2m] at h1
        have h2 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h1) (Int.le_of_lt hdx)
        rw [Int.natCast_mul 2, show ((2 : Nat) : Int) = 2 from rfl, Int.natCast_add aHi,
          Int.natCast_mul (2 * kCell + 1)] at h2
        rw [Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2]
        have s1 : 2 * ((aHi : Int) + ((2 ^ (piCertBits - 68) : Nat) : Int)) * (x.toRat.2 : Int) =
            ((aHi : Int) * (x.toRat.2 : Int) + (x.toRat.2 : Int) * ((2 ^ (piCertBits - 68) : Nat) : Int)) * 2 := by
          rw [Int.mul_add, Int.add_mul, Int.add_mul]
          exact add_eq_add
            ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = b * c * a) _ _ _)
            ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = c * b * a) _ _ _)
        have s2 : ((2 * kCell + 1 : Nat) : Int) * ((2 ^ (b - 52) : Nat) : Int) * (x.toRat.2 : Int) =
            ((2 * kCell + 1 : Nat) : Int) * ((x.toRat.2 : Int) * ((2 ^ (b - 52) : Nat) : Int)) :=
          (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (c * b)) _ _ _
        rw [s1, s2] at h2; exact h2
      · right
        have h1 := Nat.mul_le_mul_left 2 hR
        rw [Nat.mul_add, h2m] at h1
        have h2 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h1) (Int.le_of_lt hdx)
        rw [Int.natCast_add ((2 * kCell + 1) * 2 ^ (b - 52)), Int.natCast_mul (2 * kCell + 1),
          Int.natCast_mul 2, Int.natCast_mul 2, show ((2 : Nat) : Int) = 2 from rfl] at h2
        rw [Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2]
        have s1 : (((2 * kCell + 1 : Nat) : Int) * ((2 ^ (b - 52) : Nat) : Int) + 2 * ((2 ^ (piCertBits - 68) : Nat) : Int)) * (x.toRat.2 : Int) =
            ((2 * kCell + 1 : Nat) : Int) * ((x.toRat.2 : Int) * ((2 ^ (b - 52) : Nat) : Int)) +
              2 * ((x.toRat.2 : Int) * ((2 ^ (piCertBits - 68) : Nat) : Int)) := by
          rw [Int.add_mul]
          exact add_eq_add
            ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (c * b)) _ _ _)
            ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (c * b)) _ _ _)
        have s2 : 2 * (aLo : Int) * (x.toRat.2 : Int) = 2 * ((aLo : Int) * (x.toRat.2 : Int)) := Int.mul_assoc _ _ _
        rw [s1, s2] at h2; exact h2
    · exact hN_lo
    · exact hN_hi
  have htp_lt1235 : twoPiHiNat < 2 ^ 1235 := by decide +kernel
  have htp_le_nat : twoPiLoNat ≤ twoPiHiNat := twoPiLoNat_le_twoPiHiNat
  cases hs : x.signbit
  · rw [hs] at hxt; simp only [signedMantissa, Bool.false_eq_true, ite_false] at hxt
    -- Identify `q = (qPos : Int)`!
    have hq_eq : q = (qPos : Int) := by
      have hlo := hrb.1; have hhi := hrb.2.2.1; rw [hxt] at hlo hhi
      have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
        Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
      have hq_lt1 : twoPiProdHi q < (xS : Int) := by
        by_cases h : twoPiProdHi q < (xS : Int); · exact h
        · exfalso; have := Int.mul_le_mul_of_nonneg_right (show (xS : Int) ≤ twoPiProdHi q by omega) (Int.le_of_lt hdx); omega
      have hq_gt1 : (xS : Int) < twoPiProdLo q + twoPiHi := by
        by_cases h : (xS : Int) < twoPiProdLo q + twoPiHi; · exact h
        · exfalso; have := Int.mul_le_mul_of_nonneg_right (show twoPiProdLo q + twoPiHi ≤ (xS : Int) by omega) (Int.le_of_lt hdx)
          rw [Int.add_mul] at this; omega
      have hq1I : (qPos : Int) * twoPiHi < (xS : Int) := by
        have := Int.ofNat_lt.mpr hq1; rw [Int.natCast_mul qPos twoPiHiNat, heps.2.2.2.1] at this; exact this
      have hq2I : (xS : Int) < ((qPos : Int) + 1) * twoPiLo := by
        have hN : xS < (qPos + 1) * twoPiLoNat := by rw [Nat.add_mul, Nat.one_mul]; omega
        have := Int.ofNat_lt.mpr hN
        rw [Int.natCast_mul (qPos + 1) twoPiLoNat, Int.natCast_add qPos 1, show ((1 : Nat) : Int) = 1 from rfl, heps.2.2.1] at this; exact this
      have hq_nn : 0 ≤ q := by
        by_cases h : 0 ≤ q; · exact h
        · exfalso
          have : twoPiProdLo q ≤ 0 := by
            unfold twoPiProdLo; rw [if_neg h]
            exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt heps.2.1)
          omega
      have htpLo : twoPiProdLo q = q * twoPiLo := by unfold twoPiProdLo; rw [if_pos hq_nn]
      have htpHi : twoPiProdHi q = q * twoPiHi := by unfold twoPiProdHi; rw [if_pos hq_nn]
      rw [htpHi] at hq_lt1; rw [htpLo] at hq_gt1
      have h1 : q < (qPos : Int) + 1 := by
        by_cases h : q < (qPos : Int) + 1; · exact h
        · exfalso
          have := Int.mul_le_mul_of_nonneg_right (show (qPos : Int) + 1 ≤ q by omega) (Int.le_of_lt heps.1)
          have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt twoPiLo_lt_twoPiHi) hq_nn
          omega
      have h2 : (qPos : Int) ≤ q := by
        by_cases h : (qPos : Int) ≤ q; · exact h
        · exfalso
          have := Int.mul_le_mul_of_nonneg_right (show q + 1 ≤ (qPos : Int) by omega) (Int.le_of_lt heps.2.1)
          rw [Int.add_mul, Int.one_mul] at this
          have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt twoPiLo_lt_twoPiHi) hq_nn
          omega
      omega
    apply apply_half (xS - qPos * twoPiHiNat) (xS - qPos * twoPiLoNat) hhalfPos (by omega)
    · rw [hxt, hq_eq]; unfold twoPiProdHi
      rw [if_pos (Int.natCast_nonneg qPos), Int.ofNat_sub (Nat.le_of_lt hq1), Int.natCast_mul qPos twoPiHiNat, heps.2.2.2.1, Int.sub_mul]
    · rw [hxt, hq_eq]; unfold twoPiProdLo
      rw [if_pos (Int.natCast_nonneg qPos), Int.ofNat_sub hq3, Int.natCast_mul qPos twoPiLoNat, heps.2.2.1, Int.sub_mul]
  · rw [hs] at hxt; simp only [signedMantissa, ite_true, Int.neg_mul] at hxt
    -- Identify `q = -((qPos + 1 : Nat) : Int)`!
    have hq_eq : q = -((qPos + 1 : Nat) : Int) := by
      have hlo := hrb.1; have hhi := hrb.2.2.1; rw [hxt] at hlo hhi
      have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
        Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
      have hq_lt1 : twoPiProdHi q < -(xS : Int) := by
        by_cases h : twoPiProdHi q < -(xS : Int); · exact h
        · exfalso; have := Int.mul_le_mul_of_nonneg_right (show -(xS : Int) ≤ twoPiProdHi q by omega) (Int.le_of_lt hdx)
          rw [Int.neg_mul] at this; omega
      have hq_gt1 : -(xS : Int) < twoPiProdLo q + twoPiHi := by
        by_cases h : -(xS : Int) < twoPiProdLo q + twoPiHi; · exact h
        · exfalso; have := Int.mul_le_mul_of_nonneg_right (show twoPiProdLo q + twoPiHi ≤ -(xS : Int) by omega) (Int.le_of_lt hdx)
          rw [Int.add_mul, Int.neg_mul] at this; omega
      have hq1I : (qPos : Int) * twoPiHi < (xS : Int) := by
        have := Int.ofNat_lt.mpr hq1; rw [Int.natCast_mul qPos twoPiHiNat, heps.2.2.2.1] at this; exact this
      have hq2I : (xS : Int) < ((qPos : Int) + 1) * twoPiLo := by
        have hN : xS < (qPos + 1) * twoPiLoNat := by rw [Nat.add_mul, Nat.one_mul]; omega
        have := Int.ofNat_lt.mpr hN
        rw [Int.natCast_mul (qPos + 1) twoPiLoNat, Int.natCast_add qPos 1, show ((1 : Nat) : Int) = 1 from rfl, heps.2.2.1] at this; exact this
      have hq_neg : ¬ 0 ≤ q := by
        intro hqp
        have : 0 ≤ twoPiProdHi q := by
          unfold twoPiProdHi; rw [if_pos hqp]
          exact Int.mul_nonneg hqp (Int.le_of_lt heps.2.1)
        omega
      have htpLo : twoPiProdLo q = q * twoPiHi := by unfold twoPiProdLo; rw [if_neg hq_neg]
      have htpHi : twoPiProdHi q = q * twoPiLo := by unfold twoPiProdHi; rw [if_neg hq_neg]
      rw [htpHi] at hq_lt1; rw [htpLo] at hq_gt1
      have h1 : (qPos : Int) + 1 ≤ -q := by
        by_cases h : (qPos : Int) + 1 ≤ -q; · exact h
        · exfalso
          have := Int.mul_le_mul_of_nonneg_right (show -q ≤ (qPos : Int) by omega) (Int.le_of_lt heps.2.1)
          have h3 : (-q) * twoPiLo ≤ (-q) * twoPiHi := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt twoPiLo_lt_twoPiHi) (by omega)
          rw [Int.neg_mul] at this; rw [Int.neg_mul, Int.neg_mul] at h3; omega
      have h2 : -q < (qPos : Int) + 2 := by
        by_cases h : -q < (qPos : Int) + 2; · exact h
        · exfalso
          have := Int.mul_le_mul_of_nonneg_right (show (qPos : Int) + 1 ≤ -q - 1 by omega) (Int.le_of_lt heps.1)
          have h3 : (-q - 1) * twoPiLo ≤ (-q - 1) * twoPiHi := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt twoPiLo_lt_twoPiHi) (by omega)
          rw [Int.sub_mul, Int.one_mul, Int.neg_mul] at this
          rw [Int.sub_mul, Int.one_mul, Int.neg_mul, Int.sub_mul, Int.one_mul, Int.neg_mul] at h3; omega
      omega
    have hsub1 : xS - qPos * twoPiHiNat ≤ twoPiHiNat := by
      have : qPos * twoPiLoNat ≤ qPos * twoPiHiNat := Nat.mul_le_mul_left qPos htp_le_nat
      omega
    apply apply_half (twoPiLoNat - (xS - qPos * twoPiLoNat)) (twoPiHiNat - (xS - qPos * twoPiHiNat)) hhalfNeg (by omega)
    · rw [hxt, hq_eq]; unfold twoPiProdHi
      have hxS_rfl : ((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) = (xS : Int) := rfl
      rw [if_neg (show ¬ (0 : Int) ≤ -((qPos + 1 : Nat) : Int) by omega),
        Int.ofNat_sub (Nat.le_of_lt hq2), Int.ofNat_sub hq3, Int.natCast_mul qPos twoPiLoNat, heps.2.2.1,
        Int.neg_mul, Int.natCast_add qPos 1, show ((1 : Nat) : Int) = 1 from rfl,
        Int.add_mul, Int.one_mul, Int.sub_mul, Int.sub_mul, Int.neg_mul, Int.add_mul, hxS_rfl]
      omega
    · rw [hxt, hq_eq]; unfold twoPiProdLo
      have hxS_rfl : ((M * 2 ^ (piCertBits + e - 52) : Nat) : Int) = (xS : Int) := rfl
      rw [if_neg (show ¬ (0 : Int) ≤ -((qPos + 1 : Nat) : Int) by omega),
        Int.ofNat_sub hsub1, Int.ofNat_sub (Nat.le_of_lt hq1), Int.natCast_mul qPos twoPiHiNat, heps.2.2.2.1,
        Int.neg_mul, Int.natCast_add qPos 1, show ((1 : Nat) : Int) = 1 from rfl,
        Int.add_mul, Int.one_mul, Int.sub_mul, Int.sub_mul, Int.neg_mul, Int.add_mul, hxS_rfl]
      omega

/-- Unified reduction-branch accuracy theorem for any `x` with `|x| ≥ pi4o2.1` and any
`(q, N, D, s)` satisfying `ExactDownQ x q` and `errBits`-accurate rational approximation. -/
private theorem reduction_accuracy_core (x : F64) (q : Int) (N : Int) (D : Nat) (s : Bool) (errBits : Nat)
    (hx : x.isfinite = true) (hmag : pi4o2.1.magnitude ≤ x.magnitude) (hD : 0 < D)
    (herr62 : 62 ≤ errBits) (herr72 : 1080 ≤ x.expField → 72 ≤ errBits) (herrLe : errBits ≤ piCertBits)
    (hq : ExactDownQ x q)
    (hN_lo : (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (D : Int) -
        N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
      ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int))
    (hN_hi : N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
        (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (D : Int) ≤
      ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int)) :
    let y : F64 := Fl.roundRat N D s
    let z : F64 := mod_AbstractFloat x pi4o2.1
    y.isfinite = true ∧ z.isfinite = true ∧ NoWorseErr x y z q := by
  have hpi := pi4o2_const
  have heL : 1025 ≤ x.expField := by
    rw [← hpi.2.2.2.2.1]; exact expField_le_of_mag_le pi4o2.1 x hmag
  have hdxN := den_pos x hx
  have hdx : (0 : Int) < (x.toRat.2 : Int) := Int.natCast_pos.mpr hdxN
  have hDI : (0 : Int) < (D : Int) := Int.natCast_pos.mpr hD
  have hrb := exactDownQ_r_bounds x q hx heL hq
  -- Global `|N/D| < 8` (`eY = 3`), giving `y.isfinite = true` and `|y - r| ≤ 2^(-51) + 2^(-errBits)`!
  have hN_cap3 : N.natAbs < D * 2 ^ 3 := by
    have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
      Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
    have hpow_le : 2 ^ (piCertBits - errBits) < 2 ^ (piCertBits - 60) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have h1 := Int.mul_lt_mul_of_pos_right hrb.1 hDI
    have h2 := Int.mul_lt_mul_of_pos_right hrb.2.2.2 hDI
    have herr_lt : ((D * x.toRat.2 * 2 ^ (piCertBits - errBits) : Nat) : Int) <
        ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) * (D : Int) := by
      have hm := Nat.mul_lt_mul_of_pos_left hpow_le (Nat.mul_pos hD hdxN)
      have hI := Int.ofNat_lt.mpr hm
      simp only [Int.natCast_mul] at hI ⊢
      have s1 : (D : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - 60) : Nat) : Int) =
          (x.toRat.2 : Int) * ((2 ^ (piCertBits - 60) : Nat) : Int) * (D : Int) := by ac_rfl
      rw [s1] at hI; exact hI
    have hN_pos : 0 < N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by omega
    have hN_lt8 : N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) <
        (D : Int) * 8 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
      have hlt1 : ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) * (D : Int) <
          ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * (D : Int) := by
        have hm := Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : piCertBits - 60 < piCertBits)) hdxN) hD
        have hI := Int.ofNat_lt.mpr hm; rw [Int.natCast_mul] at hI; exact hI
      have s1 : 7 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * (D : Int) + ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * (D : Int) =
          (D : Int) * 8 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
        have : 7 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * (D : Int) =
            7 * (((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * (D : Int)) := by ac_rfl
        have : (D : Int) * 8 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
            8 * (((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * (D : Int)) := by ac_rfl
        omega
      omega
    have hscale : (0 : Int) < ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) :=
      Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
    have hN1 : 0 < N := by
      by_cases h : 0 < N; · exact h
      · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show N ≤ 0 by omega) (Int.le_of_lt hscale); omega
    have hN2 : N < (D : Int) * 8 := Int.lt_of_mul_lt_mul_right hN_lt8 (Int.le_of_lt hscale)
    omega
  have hq_gap := twoPiProd_gap_le x q hx heL hq
  have hy3 := round_y_err_bound x q N D s 3 errBits hx hD (by decide) (by decide) herrLe hq_gap hN_cap3 hN_lo hN_hi
  let y : F64 := Fl.roundRat N D s
  let z : F64 := mod_AbstractFloat x pi4o2.1
  have hy_fin : y.isfinite = true := hy3.1
  have hmod := mod_down_exact_spec x hx
  have hz_fin : z.isfinite = true := hmod.1
  obtain ⟨k, hk1, hk2, hz_spec⟩ := hmod.2
  have hdzN := den_pos z hz_fin
  have hdz : (0 : Int) < (z.toRat.2 : Int) := Int.natCast_pos.mpr hdzN
  refine ⟨hy_fin, hz_fin, ?_⟩
  let zExS : Int := (x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) *
    ((2 ^ (piCertBits - 47) : Nat) : Int)
  have hp47 : (2 ^ piCertBits : Nat) = 2 ^ 47 * 2 ^ (piCertBits - 47) := pow_47_piCert
  let P4 : Int := (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int)
  have hzEx_eq : zExS = x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - k * P4 * (x.toRat.2 : Int) := by
    dsimp only [zExS, P4]; rw [Int.sub_mul, hp47, Int.natCast_mul (2 ^ 47)]
    exact sub_eq_sub
      ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (b * c)) _ _ _)
      ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = a * (b * d) * c) _ _ _ _)
  have heps := eps_d_pos
  have hP4_lo : twoPiLo = P4 + (epsLoNat : Int) := twoPiLo_eq_P4
  have hP4_hi : twoPiHi = P4 + (epsHiNat : Int) := twoPiHi_eq_P4
  have hz_err3 : (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)).natAbs ≤
      2 ^ (piCertBits - 51) * x.toRat.2 * z.toRat.2 := by
    have hlt8 : x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) <
        ((x.toRat.2 * 2 ^ (47 + 3) : Nat) : Int) := by
      have hp : (pi4hNum : Int) < ((2 ^ (47 + 3) : Nat) : Int) := by decide
      have hm := Int.mul_lt_mul_of_pos_right hp hdx
      rw [Int.natCast_mul, Int.mul_comm (x.toRat.2 : Int)]; omega
    have h := mod_z_err_bound x z k 3 hx hz_fin (by decide) (by decide) hk1 hlt8 hz_spec
    simpa only [show piCertBits + 3 - 54 = piCertBits - 51 by decide] using h
  -- Helper: from `|zExS - r| ≥ E_ex * x.2` and `|z - zEx| ≤ E_z * x.2 * z.2`, get `|z - r| ≥ (E_ex - E_z) * x.2 * z.2`
  have z_dist_from_ex : ∀ (r : Int) (E_ex E_z : Nat),
      E_ex * x.toRat.2 ≤ (zExS - r).natAbs →
      (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)).natAbs ≤
        E_z * x.toRat.2 * z.toRat.2 →
      (E_ex - E_z) * x.toRat.2 * z.toRat.2 ≤
        (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)).natAbs := by
    intro r E_ex E_z h1 h2
    have htri := Int.natAbs_add_le
      (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int))
      (-(z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)))
    have hsum : (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)) +
        -(z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)) =
        (zExS - r) * (z.toRat.2 : Int) := by rw [Int.sub_mul]; omega
    rw [hsum, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at htri
    have hm1 := Nat.mul_le_mul_right z.toRat.2 h1
    by_cases hle : E_z ≤ E_ex
    · have hsub : (E_ex - E_z) * x.toRat.2 * z.toRat.2 + E_z * x.toRat.2 * z.toRat.2 = E_ex * x.toRat.2 * z.toRat.2 := by
        rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hle]
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_mul, Nat.zero_mul]; exact Nat.zero_le _
  -- Helper: weaken `hN_lo, hN_hi` from `errBits` to any `e' ≤ errBits`
  have weaken_N : ∀ (e' : Nat), e' ≤ errBits →
      (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int)) * (D : Int) -
          N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) ≤
        ((D * x.toRat.2 * 2 ^ (piCertBits - e') : Nat) : Int) ∧
      N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) -
          (x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int)) * (D : Int) ≤
        ((D * x.toRat.2 * 2 ^ (piCertBits - e') : Nat) : Int) := by
    intro e' he'
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show piCertBits - errBits ≤ piCertBits - e' by omega)
    have hm := Int.ofNat_le.mpr (Nat.mul_le_mul_left (D * x.toRat.2) hpow)
    exact ⟨Int.le_trans hN_lo hm, Int.le_trans hN_hi hm⟩
  -- Split 0: `q = 0` (`x ≥ pi4o2.1`, `r_ex = x > 6`, while `z_ex < 2^(-50)`, so `|z - r| > 5 > 1 > |y - r|`)!
  by_cases hq0 : q = 0
  · subst hq0
    have hr_lo_eq : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi 0 * (x.toRat.2 : Int) =
        x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) := by unfold twoPiProdHi; simp
    have hr_hi_eq : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo 0 * (x.toRat.2 : Int) =
        x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) := by unfold twoPiProdLo; simp
    have hx_ge_pi : P4 * (x.toRat.2 : Int) ≤ x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) := by
      have hnn : 0 ≤ x.toRat.1 := by
        have h := hrb.1; rw [hr_lo_eq] at h
        have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
        by_cases hp : 0 ≤ x.toRat.1; · exact hp
        · exfalso; have := Int.mul_neg_of_neg_of_pos (show x.toRat.1 < 0 by omega) (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits)); omega
      have hm := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 pi4o2.1 x hpi.1 hx hmag
      rw [hpi.2.2.1] at hm; dsimp only at hm
      change 7074237752028440 * x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 50 at hm
      have hmI := Int.ofNat_le.mpr hm
      rw [Int.natCast_mul 7074237752028440, show ((7074237752028440 : Nat) : Int) = 7074237752028440 from rfl,
        Int.natCast_mul x.toRat.1.natAbs, Int.ofNat_natAbs_of_nonneg hnn] at hmI
      have hm2 := Int.mul_le_mul_of_nonneg_right hmI (Int.natCast_nonneg (2 ^ (piCertBits - 50)))
      have s1 : (7074237752028440 : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int) = P4 * (x.toRat.2 : Int) := by
        dsimp only [P4]; rw [← P4_eq_7074]
        exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
      rw [s1, Int.mul_assoc x.toRat.1, pow_50_piCert] at hm2; exact hm2
    -- Since `P4 ≤ x < twoPiHi < 2 * P4`, `k = 1`, so `zExS = x - P4 < epsHiNat * x.2`, so `|zExS - x| = P4 * x.2 > 6 * 2^piCertBits * x.2`!
    have hk_ge1 : 1 ≤ k := by
      by_cases h : 1 ≤ k; · exact h
      · exfalso
        have h1 : k * P4 * (x.toRat.2 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg
          (Int.mul_nonpos_of_nonpos_of_nonneg (show k ≤ 0 by omega) (Int.le_of_lt P4_pos)) (Int.le_of_lt hdx)
        have h2 : zExS < P4 * (x.toRat.2 : Int) := by
          have := Int.mul_lt_mul_of_pos_right hk2 (Int.natCast_pos.mpr (Nat.two_pow_pos (piCertBits - 47)))
          dsimp only [zExS, P4]
          have s1 : (pi4hNum : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) =
              (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) * (x.toRat.2 : Int) :=
            (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
          rw [s1] at this; exact this
        rw [hzEx_eq] at h2; omega
    apply dist_lt_of_y_le_z_gt x y z 0 (2 ^ (piCertBits - 51) + 2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190)) (2 ^ piCertBits) hx hy_fin hz_fin
      (by have : 2 ^ (piCertBits - 51) + 2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190) ≤
              2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 62) + 2 ^ (piCertBits - 190) :=
            Nat.add_le_add_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _) _
          have : 2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 62) + 2 ^ (piCertBits - 190) < 2 ^ piCertBits := by decide +kernel
          omega)
    · intro r hr1 hr2
      have := hy3.2 r hr1 hr2
      simpa only [show piCertBits + 3 - 54 = piCertBits - 51 by decide] using this
    · intro r hr1 hr2
      rw [hr_lo_eq] at hr1; rw [hr_hi_eq] at hr2
      have hreq : r = x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) := by omega
      have hP4_gt : (2 ^ piCertBits + 2 ^ (piCertBits - 51) : Nat) ≤ (pi4hNum * 2 ^ (piCertBits - 47) : Nat) := by decide +kernel
      have hdiff_ge : (2 ^ piCertBits + 2 ^ (piCertBits - 51)) * x.toRat.2 ≤ (zExS - r).natAbs := by
        rw [hzEx_eq, hreq]
        have hsub : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - k * P4 * (x.toRat.2 : Int) - x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) =
            -(k * P4 * (x.toRat.2 : Int)) := by omega
        rw [hsub, Int.natAbs_neg]
        have h1 : P4 * (x.toRat.2 : Int) ≤ k * P4 * (x.toRat.2 : Int) := by
          have hP4p : 0 < P4 := P4_pos
          have := Int.mul_le_mul_of_nonneg_right hk_ge1 (Int.mul_nonneg (Int.le_of_lt hP4p) (Int.le_of_lt hdx))
          rw [Int.one_mul, ← Int.mul_assoc] at this; exact this
        have h2 := Nat.mul_le_mul_right x.toRat.2 hP4_gt
        have hP4N : P4 = ((pi4hNum * 2 ^ (piCertBits - 47) : Nat) : Int) := (Int.natCast_mul _ _).symm
        rw [hP4N, ← Int.natCast_mul] at h1
        exact Nat.le_trans h2 (natAbs_ge_of_pos h1)
      have hz_d := z_dist_from_ex r (2 ^ piCertBits + 2 ^ (piCertBits - 51)) (2 ^ (piCertBits - 51)) hdiff_ge hz_err3
      simpa only [Nat.add_sub_cancel] using hz_d
  -- Now `q ≠ 0`! Split on `1080 ≤ x.expField` (Region C) vs `x.expField ≤ 1079` (Regions A & B)!
  by_cases hePH : 1080 ≤ x.expField
  · -- REGION C (`1080 ≤ x.expField ≤ 2046`, `72 ≤ errBits`)
    have herr72' := herr72 hePH
    have hN72 := weaken_N 72 herr72'
    by_cases hall : ∀ r : Int,
        x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤ r →
        r ≤ x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) →
        (2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 71)) * x.toRat.2 * z.toRat.2 ≤
          (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)).natAbs
    · apply dist_lt_of_y_le_z_gt x y z q
        (2 ^ (piCertBits - 51) + 2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190))
        (2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 71)) hx hy_fin hz_fin
        (by have h1 : 2 ^ (piCertBits - errBits) ≤ 2 ^ (piCertBits - 72) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 2 ^ (piCertBits - 72) + 2 ^ (piCertBits - 190) < 2 ^ (piCertBits - 71) := by decide +kernel
            omega)
      · intro r hr1 hr2
        have := hy3.2 r hr1 hr2
        simpa only [show piCertBits + 3 - 54 = piCertBits - 51 by decide] using this
      · exact hall
    · have hex : ∃ r : Int,
          x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤ r ∧
          r ≤ x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) ∧
          (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)).natAbs <
            (2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 71)) * x.toRat.2 * z.toRat.2 := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro r hr1 hr2
        by_cases hlt : (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - r * (z.toRat.2 : Int)).natAbs <
            (2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 71)) * x.toRat.2 * z.toRat.2
        · exact absurd ⟨r, hr1, hr2, hlt⟩ hno
        · omega
      obtain ⟨r, hr1, hr2, hclose⟩ := hex
      exact cf_cell_of_close x z q k N D s hx hz_fin hD hePH hq hk1 hk2 hz_spec hN72.1 hN72.2 r hr1 hr2 hclose
  · -- `x.expField ≤ 1079` (`62 ≤ errBits`): Regions A (`q.natAbs ≤ 3`) & B (`4 ≤ q.natAbs`)!
    have heU : x.expField ≤ 1079 := by omega
    have hN62 := weaken_N 62 herr62
    have hq_max := small_q_bound x q hx heL heU hq
    -- General lower bound on `|zExS - r|` when `k ≠ q` vs `k = q`!
    have hzEx_sep_k_ne : k ≠ q → ∀ r : Int,
        x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤ r →
        r ≤ x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) →
        (4 * epsLoNat) * x.toRat.2 ≤ (zExS - r).natAbs := by
      intro hne r hr1 hr2
      -- `twoPiProdLo q - k * P4 ≤ (zExS - r) / x.2 ≤ twoPiProdHi q - k * P4`
      have hlo_d : (twoPiProdLo q - k * P4) * (x.toRat.2 : Int) ≤ zExS - r := by
        rw [hzEx_eq, Int.sub_mul]; omega
      have hhi_d : zExS - r ≤ (twoPiProdHi q - k * P4) * (x.toRat.2 : Int) := by
        rw [hzEx_eq, Int.sub_mul]; omega
      have hgap : ((4 * epsLoNat : Nat) : Int) ≤ P4 - 22936644556890635 * (epsHiNat : Int) := by dsimp only [P4]; decide +kernel
      have hq_eps : -(22936644556890635 * (epsHiNat : Int)) ≤ twoPiProdLo q - q * P4 ∧
          twoPiProdHi q - q * P4 ≤ 22936644556890635 * (epsHiNat : Int) := by
        by_cases hqp : 0 ≤ q
        · have h1 : twoPiProdLo q - q * P4 = q * (epsLoNat : Int) := by
            unfold twoPiProdLo; rw [if_pos hqp, hP4_lo, Int.mul_add]; omega
          have h2 : twoPiProdHi q - q * P4 = q * (epsHiNat : Int) := by
            unfold twoPiProdHi; rw [if_pos hqp, hP4_hi, Int.mul_add]; omega
          have h3 := Int.mul_le_mul_of_nonneg_right (show q ≤ 22936644556890635 by omega) (Int.natCast_nonneg epsHiNat)
          have h4 : 0 ≤ q * (epsLoNat : Int) := Int.mul_nonneg hqp (Int.natCast_nonneg _)
          omega
        · have h1 : twoPiProdLo q - q * P4 = q * (epsHiNat : Int) := by
            unfold twoPiProdLo; rw [if_neg hqp, hP4_hi, Int.mul_add]; omega
          have h2 : twoPiProdHi q - q * P4 = q * (epsLoNat : Int) := by
            unfold twoPiProdHi; rw [if_neg hqp, hP4_lo, Int.mul_add]; omega
          have h3 := Int.mul_le_mul_of_nonneg_right (show -q ≤ 22936644556890635 by omega) (Int.natCast_nonneg epsHiNat)
          rw [Int.neg_mul] at h3
          have h4 : q * (epsLoNat : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
          omega
      by_cases hlt : k < q
      · have h1 : P4 ≤ (q - k) * P4 := by
          have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ q - k by omega) (Int.le_of_lt P4_pos)
          rw [Int.one_mul] at this; exact this
        have h2 : ((4 * epsLoNat : Nat) : Int) ≤ twoPiProdLo q - k * P4 := by
          rw [Int.sub_mul] at h1; omega
        have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hdx)
        rw [← Int.natCast_mul] at h3; exact natAbs_ge_of_pos (Int.le_trans h3 hlo_d)
      · have h1 : P4 ≤ (k - q) * P4 := by
          have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k - q by omega) (Int.le_of_lt P4_pos)
          rw [Int.one_mul] at this; exact this
        have h2 : twoPiProdHi q - k * P4 ≤ -((4 * epsLoNat : Nat) : Int) := by
          rw [Int.sub_mul] at h1; omega
        have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hdx)
        rw [Int.neg_mul, ← Int.natCast_mul] at h3; exact natAbs_ge_of_neg (Int.le_trans hhi_d h3)
    have hzEx_sep_k_eq : k = q → ∀ r : Int,
        x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) ≤ r →
        r ≤ x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) →
        (q.natAbs * epsLoNat) * x.toRat.2 ≤ (zExS - r).natAbs := by
      intro hkeq r hr1 hr2
      have hlo_d : (twoPiProdLo q - q * P4) * (x.toRat.2 : Int) ≤ zExS - r := by
        rw [hzEx_eq, hkeq, Int.sub_mul]; omega
      have hhi_d : zExS - r ≤ (twoPiProdHi q - q * P4) * (x.toRat.2 : Int) := by
        rw [hzEx_eq, hkeq, Int.sub_mul]; omega
      by_cases hqp : 0 ≤ q
      · have h1 : twoPiProdLo q - q * P4 = ((q.natAbs * epsLoNat : Nat) : Int) := by
          unfold twoPiProdLo; rw [if_pos hqp, hP4_lo, Int.mul_add, Int.natCast_mul q.natAbs, Int.ofNat_natAbs_of_nonneg hqp]; omega
        rw [h1, ← Int.natCast_mul] at hlo_d; exact natAbs_ge_of_pos hlo_d
      · have h1 : twoPiProdHi q - q * P4 = -((q.natAbs * epsLoNat : Nat) : Int) := by
          unfold twoPiProdHi; rw [if_neg hqp, hP4_lo, Int.mul_add, Int.natCast_mul q.natAbs,
            Int.ofNat_natAbs_of_nonpos (show q ≤ 0 by omega), Int.neg_mul]; omega
        rw [h1, Int.neg_mul, ← Int.natCast_mul] at hhi_d; exact natAbs_ge_of_neg hhi_d
    -- Split on Region B (`4 ≤ q.natAbs`) vs Region A (`q.natAbs ≤ 3`)!
    by_cases hqB : 4 ≤ q.natAbs
    · -- REGION B (`|q| ≥ 4, x.expField ≤ 1079`): `|y - r| ≤ 2^(-51) + 2^(-62) < 4*ε₀ - 2^(-51) ≤ |z - r|`!
      apply dist_lt_of_y_le_z_gt x y z q
        (2 ^ (piCertBits - 51) + 2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190))
        (4 * epsLoNat - 2 ^ (piCertBits - 51)) hx hy_fin hz_fin
        (by have h1 : 2 ^ (piCertBits - errBits) ≤ 2 ^ (piCertBits - 62) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 62) + 2 ^ (piCertBits - 190) < 4 * epsLoNat - 2 ^ (piCertBits - 51) := by decide +kernel
            omega)
      · intro r hr1 hr2
        have := hy3.2 r hr1 hr2
        simpa only [show piCertBits + 3 - 54 = piCertBits - 51 by decide] using this
      · intro r hr1 hr2
        have hsep : (4 * epsLoNat) * x.toRat.2 ≤ (zExS - r).natAbs := by
          by_cases hk_eq : k = q
          · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqB)) (hzEx_sep_k_eq hk_eq r hr1 hr2)
          · exact hzEx_sep_k_ne hk_eq r hr1 hr2
        exact z_dist_from_ex r (4 * epsLoNat) (2 ^ (piCertBits - 51)) hsep hz_err3
    · -- REGION A (`q.natAbs ∈ {1, 2, 3}`):
      have hq_mem : q = -3 ∨ q = -2 ∨ q = -1 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      have hgrid_ok : checkSmallQGrid q = true := by
        rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl
        · exact smallQGrid_ok.1
        · exact smallQGrid_ok.2.1
        · exact smallQGrid_ok.2.2.1
        · exact smallQGrid_ok.2.2.2.1
        · exact smallQGrid_ok.2.2.2.2.1
        · exact smallQGrid_ok.2.2.2.2.2
      have hmid_ok : checkSmallQMid q = true := by
        rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl
        · exact smallQMid_ok.1
        · exact smallQMid_ok.2.1
        · exact smallQMid_ok.2.2.1
        · exact smallQMid_ok.2.2.2.1
        · exact smallQMid_ok.2.2.2.2.1
        · exact smallQMid_ok.2.2.2.2.2
      -- First handle `k ≠ q` immediately (`|zExS - r| ≥ 4*epsLoNat` works for ALL `q`!)
      by_cases hk_ne : k ≠ q
      · apply dist_lt_of_y_le_z_gt x y z q
          (2 ^ (piCertBits - 51) + 2 ^ (piCertBits - errBits) + 2 ^ (piCertBits - 190))
          (4 * epsLoNat - 2 ^ (piCertBits - 51)) hx hy_fin hz_fin
          (by have h1 : 2 ^ (piCertBits - errBits) ≤ 2 ^ (piCertBits - 62) :=
                Nat.pow_le_pow_right (by decide) (by omega)
              have h2 : 2 ^ (piCertBits - 51) + 2 ^ (piCertBits - 62) + 2 ^ (piCertBits - 190) < 4 * epsLoNat - 2 ^ (piCertBits - 51) := by decide +kernel
              omega)
        · intro r hr1 hr2
          have := hy3.2 r hr1 hr2
          simpa only [show piCertBits + 3 - 54 = piCertBits - 51 by decide] using this
        · intro r hr1 hr2
          exact z_dist_from_ex r (4 * epsLoNat) (2 ^ (piCertBits - 51)) (hzEx_sep_k_ne hk_ne r hr1 hr2) hz_err3
      · have hk_eq : k = q := Classical.not_not.mp hk_ne
        -- Since `1025 ≤ x.expField`, `decodedScale x ≥ -50`, so `x = mx * 2^(-50)`!
        have hsc50 : -50 ≤ decodedScale x := by
          unfold decodedScale; change -50 ≤ (if x.expField = 0 then 1 else (x.expField : Int)) - 1023 - 52; split <;> omega
        have hx50 := toRat_on_coarser_scale x (-50) hx hsc50
        let mx : Int := signedMantissa x.signbit (decodedSignificand x * 2 ^ (decodedScale x - (-50)).toNat)
        have hx_grid : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) = mx * ((2 ^ (piCertBits - 50) : Nat) : Int) * (x.toRat.2 : Int) := by
          have h0 : (-50 : Int).toNat = 0 := by decide
          have h50 : (-(-50 : Int)).toNat = 50 := by decide
          rw [h0, h50, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hx50
          rw [← pow_50_piCert, ← Int.mul_assoc, hx50]
          exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
        obtain ⟨kq, hkq_lo, hkq_hi⟩ := smallQGrid_sound q hgrid_ok
        let unit50 : Int := ((2 ^ (piCertBits - 50) : Nat) : Int)
        let marg55 : Int := ((2 ^ (piCertBits - 55) : Nat) : Int)
        change kq * unit50 + marg55 ≤ twoPiProdLo q at hkq_lo
        change twoPiProdHi q + marg55 ≤ (kq + 1) * unit50 at hkq_hi
        let kCellI : Int := mx - kq - 1
        -- `rLo, rHi` lie strictly inside `[kCellI * 2^(-50) + 2^(-55), (kCellI + 1) * 2^(-50) - 2^(-55)]`!
        have hcell_lo : (kCellI * unit50 + marg55) * (x.toRat.2 : Int) ≤
            x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdHi q * (x.toRat.2 : Int) := by
          rw [hx_grid]
          have h1 : kCellI * unit50 + marg55 ≤ mx * unit50 - twoPiProdHi q := by
            have hk : kCellI * unit50 = mx * unit50 - kq * unit50 - unit50 := by
              dsimp only [kCellI]; rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
            rw [Int.add_mul kq 1, Int.one_mul] at hkq_hi; omega
          have hm := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdx)
          rw [Int.sub_mul (mx * unit50)] at hm; exact hm
        have hcell_hi : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) +
            marg55 * (x.toRat.2 : Int) ≤ ((kCellI + 1) * unit50) * (x.toRat.2 : Int) := by
          rw [hx_grid]
          have h1 : mx * unit50 - twoPiProdLo q + marg55 ≤ (kCellI + 1) * unit50 := by
            have hk : (kCellI + 1) * unit50 = mx * unit50 - kq * unit50 := by
              dsimp only [kCellI]; rw [show mx - kq - 1 + 1 = mx - kq by omega, Int.sub_mul]
            omega
          have hm := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdx)
          rw [Int.add_mul (mx * unit50 - twoPiProdLo q), Int.sub_mul (mx * unit50)] at hm; exact hm
        -- Split on `2^52 ≤ kCellI` (`r ≥ 4`) vs `kCellI < 2^52` (`r ≤ 4 - 2^(-55)`)!
        by_cases hk4 : ((2 ^ 52 : Nat) : Int) ≤ kCellI
        · -- `r ∈ [4, 2π)` -> `2^52 ≤ kCell < 2^53`, `smallQMid_sound q` -> `noWorseErr_of_approx_cell_pos`!
          have hkCell_nn : 0 ≤ kCellI := by omega
          let kCell : Nat := kCellI.toNat
          have hkCell_eq : (kCell : Int) = kCellI := Int.toNat_of_nonneg hkCell_nn
          have hkCell1 : 2 ^ 52 ≤ kCell := by omega
          have hkCell2 : kCell < 2 ^ 53 := by
            by_cases h : kCell < 2 ^ 53; · exact h
            · exfalso
              have h1 : 8 * ((2 ^ piCertBits : Nat) : Int) ≤ kCellI * unit50 := by
                have h2 : ((2 ^ 53 : Nat) : Int) ≤ kCellI := by omega
                have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg (2 ^ (piCertBits - 50)))
                have h4 : ((2 ^ 53 : Nat) : Int) * unit50 = 8 * ((2 ^ piCertBits : Nat) : Int) := by
                  dsimp only [unit50]; rw [← Int.natCast_mul, show (8 : Int) = ((2 ^ 3 : Nat) : Int) by decide,
                    ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
                  exact congrArg (fun k => ((2 ^ k : Nat) : Int)) (by decide)
                rw [h4] at h3; exact h3
              have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdx)
              have h3 : 7 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) < 8 * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) := by
                rw [Int.natCast_mul x.toRat.2]
                have s1 : 8 * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) =
                    8 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) :=
                  (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (c * b)) _ _ _
                have hpos : (0 : Int) < (x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int) :=
                  Int.mul_pos hdx (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits))
                rw [s1]; omega
              have h4 : (0 : Int) < marg55 * (x.toRat.2 : Int) := Int.mul_pos (Int.natCast_pos.mpr (Nat.two_pow_pos _)) hdx
              rw [Int.add_mul] at hcell_lo; have := hrb.2.1; have := hrb.2.2.2; omega
          have hmid := smallQMid_sound q hmid_ok (mx - kCellI - 1)
          have haLo_eq : (if q ≥ 0 then q * twoPiLo else q * twoPiHi) = twoPiProdLo q := by
            unfold twoPiProdLo; rfl
          have haHi_eq : (if q ≥ 0 then q * twoPiHi else q * twoPiLo) = twoPiProdHi q := by
            unfold twoPiProdHi; rfl
          rw [haLo_eq, haHi_eq] at hmid
          apply noWorseErr_of_approx_cell_pos x z q N D s kCell 50 55 62 hx hz_fin hD
            hkCell1 hkCell2 (by decide) (by decide) (by decide) (by decide) (by decide)
          · have h1 : (0 : Int) ≤ marg55 * (x.toRat.2 : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt hdx)
            rw [Int.add_mul] at hcell_lo
            have s1 : (kCell : Int) * ((x.toRat.2 * 2 ^ (piCertBits - 50) : Nat) : Int) = kCellI * unit50 * (x.toRat.2 : Int) := by
              rw [hkCell_eq]; dsimp only [unit50]; rw [Int.natCast_mul x.toRat.2]
              exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = a * c * b) _ _ _
            rw [s1]; omega
          · have h1 : (0 : Int) ≤ marg55 * (x.toRat.2 : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt hdx)
            have s1 : ((kCell + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - 50) : Nat) : Int) = (kCellI + 1) * unit50 * (x.toRat.2 : Int) := by
              rw [Int.natCast_add kCell 1, show ((1 : Nat) : Int) = 1 from rfl, hkCell_eq]
              dsimp only [unit50]; rw [Int.natCast_mul x.toRat.2]
              exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = a * c * b) _ _ _
            rw [s1]; omega
          · have h2half : 2 * ((2 ^ (piCertBits - 51) : Nat) : Int) = unit50 := by
              dsimp only [unit50]
              rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_mul, Nat.mul_comm, ← Nat.pow_succ]
              exact congrArg (fun k => ((2 ^ k : Nat) : Int)) (by decide)
            have h2k : 2 * ((mx - kCellI - 1) * unit50 + ((2 ^ (piCertBits - 51) : Nat) : Int)) =
                2 * mx * unit50 - ((2 * kCell + 1 : Nat) : Int) * unit50 := by
              rw [Int.mul_add, h2half, Int.natCast_add (2 * kCell) 1, Int.natCast_mul 2 kCell,
                show ((2 : Nat) : Int) = 2 from rfl, show ((1 : Nat) : Int) = 1 from rfl, hkCell_eq]
              simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_sub]
              have s1 : 2 * (mx * unit50) = 2 * mx * unit50 := (Int.mul_assoc _ _ _).symm
              have s2 : 2 * (kCellI * unit50) = 2 * kCellI * unit50 := (Int.mul_assoc _ _ _).symm
              rw [s1, s2]; omega
            rcases hmid with hM1 | hM2
            · right
              have h1 := Int.mul_le_mul_of_nonneg_left hM1 (by decide : (0 : Int) ≤ 2)
              rw [h2k, Int.mul_add] at h1
              have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdx)
              rw [hx_grid]
              have s1 : ((2 * kCell + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - 50) : Nat) : Int) =
                  ((2 * kCell + 1 : Nat) : Int) * unit50 * (x.toRat.2 : Int) := by
                dsimp only [unit50]; rw [Int.natCast_mul x.toRat.2]
                exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = a * c * b) _ _ _
              have s2 : 2 * ((x.toRat.2 * 2 ^ (piCertBits - 55) : Nat) : Int) =
                  2 * ((2 ^ (piCertBits - 55) : Nat) : Int) * (x.toRat.2 : Int) := by
                rw [Int.natCast_mul x.toRat.2]
                exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = a * c * b) _ _ _
              have s3 : 2 * (mx * ((2 ^ (piCertBits - 50) : Nat) : Int) * (x.toRat.2 : Int) - twoPiProdHi q * (x.toRat.2 : Int)) =
                  2 * mx * unit50 * (x.toRat.2 : Int) - 2 * twoPiProdHi q * (x.toRat.2 : Int) := by
                dsimp only [unit50]; rw [Int.mul_sub]
                exact sub_eq_sub
                  ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * (b * c * d) = a * b * c * d) _ _ _ _)
                  ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = a * b * c) _ _ _)
              rw [Int.add_mul, Int.sub_mul] at h2
              rw [s1, s2, s3]; omega
            · left
              have h1 := Int.mul_le_mul_of_nonneg_left hM2 (by decide : (0 : Int) ≤ 2)
              rw [Int.mul_add, h2k] at h1
              have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdx)
              rw [hx_grid]
              have s1 : ((2 * kCell + 1 : Nat) : Int) * ((x.toRat.2 * 2 ^ (piCertBits - 50) : Nat) : Int) =
                  ((2 * kCell + 1 : Nat) : Int) * unit50 * (x.toRat.2 : Int) := by
                dsimp only [unit50]; rw [Int.natCast_mul x.toRat.2]
                exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = a * c * b) _ _ _
              have s2 : (mx * ((2 ^ (piCertBits - 50) : Nat) : Int) * (x.toRat.2 : Int) - twoPiProdLo q * (x.toRat.2 : Int) +
                  ((x.toRat.2 * 2 ^ (piCertBits - 55) : Nat) : Int)) * 2 =
                  2 * mx * unit50 * (x.toRat.2 : Int) - 2 * twoPiProdLo q * (x.toRat.2 : Int) +
                  2 * ((2 ^ (piCertBits - 55) : Nat) : Int) * (x.toRat.2 : Int) := by
                dsimp only [unit50]; rw [Int.add_mul, Int.sub_mul, Int.natCast_mul x.toRat.2]
                exact add_eq_add
                  (sub_eq_sub
                    ((fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * c * d = d * a * b * c) _ _ _ _)
                    ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = c * a * b) _ _ _))
                  ((fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = c * b * a) _ _ _)
              rw [Int.add_mul, Int.sub_mul] at h2
              rw [s1, s2]; omega
          · exact hN62.1
          · exact hN62.2
        · -- `kCellI < 2^52`, so `rHi + 2^(-55) ≤ 4` -> `|N/D| < 4` (`eY = 2`), so `|y - r| ≤ 2^(-52) + 2^(-62)`!
          have hrHi_le4 : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) +
              marg55 * (x.toRat.2 : Int) ≤ 4 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
            have h1 : (kCellI + 1) * unit50 ≤ 4 * ((2 ^ piCertBits : Nat) : Int) := by
              have h2 := Int.mul_le_mul_of_nonneg_right (show kCellI + 1 ≤ ((2 ^ 52 : Nat) : Int) by omega) (show (0 : Int) ≤ unit50 from Int.natCast_nonneg _)
              have h3 : ((2 ^ 52 : Nat) : Int) * unit50 = 4 * ((2 ^ piCertBits : Nat) : Int) := by
                dsimp only [unit50]; rw [← Int.natCast_mul, show (4 : Int) = ((2 ^ 2 : Nat) : Int) by decide,
                  ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
                exact congrArg (fun k => ((2 ^ k : Nat) : Int)) (by decide)
              rw [h3] at h2; exact h2
            have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdx)
            have s1 : 4 * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) = 4 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
              rw [Int.natCast_mul x.toRat.2]
              exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * (c * b)) _ _ _
            rw [s1] at h2; exact Int.le_trans hcell_hi h2
          have hN_cap2 : N.natAbs < D * 2 ^ 2 := by
            have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
              Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
            have hpow62_60 : 2 ^ (piCertBits - 62) < 2 ^ (piCertBits - 60) :=
              Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
            have hpow62_55 : 2 ^ (piCertBits - 62) < 2 ^ (piCertBits - 55) :=
              Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
            have h1 := Int.mul_lt_mul_of_pos_right hrb.1 hDI
            have h2 := Int.mul_le_mul_of_nonneg_right hrHi_le4 (Int.le_of_lt hDI)
            rw [Int.add_mul] at h2
            have herr60 : ((D * x.toRat.2 * 2 ^ (piCertBits - 62) : Nat) : Int) <
                ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) * (D : Int) := by
              have hm := Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_left hpow62_60 (Nat.mul_pos hD hdxN))
              have s1 : ((D * x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) =
                  ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) * (D : Int) := by
                rw [Int.natCast_mul (D * x.toRat.2), Int.natCast_mul D x.toRat.2, Int.natCast_mul x.toRat.2]
                exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = b * c * a) _ _ _
              rw [s1] at hm; exact hm
            have herr55 : ((D * x.toRat.2 * 2 ^ (piCertBits - 62) : Nat) : Int) < marg55 * (x.toRat.2 : Int) * (D : Int) := by
              have hm := Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_left hpow62_55 (Nat.mul_pos hD hdxN))
              have s1 : ((D * x.toRat.2 * 2 ^ (piCertBits - 55) : Nat) : Int) = marg55 * (x.toRat.2 : Int) * (D : Int) := by
                dsimp only [marg55]
                rw [Int.natCast_mul (D * x.toRat.2), Int.natCast_mul D x.toRat.2]
                exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = c * b * a) _ _ _
              rw [s1] at hm; exact hm
            have hN_pos : 0 < N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by omega
            have hN_lt4 : N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) <
                (D : Int) * 4 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
              have s1 : 4 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) * (D : Int) =
                  (D : Int) * 4 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) :=
                (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = c * a * b) _ _ _
              rw [s1] at h2; omega
            have hscale : (0 : Int) < ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) :=
              Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
            have hN1 : 0 < N := by
              by_cases h : 0 < N; · exact h
              · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show N ≤ 0 by omega) (Int.le_of_lt hscale); omega
            have hN2 : N < (D : Int) * 4 := Int.lt_of_mul_lt_mul_right hN_lt4 (Int.le_of_lt hscale)
            omega
          have hy2 := round_y_err_bound x q N D s 2 62 hx hD (by decide) (by decide) (by decide) hq_gap hN_cap2 hN62.1 hN62.2
          -- Now split on `q > 0` (`z = z_ex` EXACT!), `q = -1` (`r < 2`, `eY = eZ = 1`), and `q ∈ {-3, -2}` (`z_ex < r < 4`, `eZ = 2`)!
          by_cases hqp : 0 < q
          · -- `q ∈ {1, 2, 3}`: `x > 0`, so `z = z_ex` EXACT (`|z - z_ex| = 0`), `|z - r| ≥ epsLoNat > 2^(-52) + 2^(-62)`!
            have hx_pos : 0 ≤ x.toRat.1 := by
              have h1 := hrb.1
              have htp : 0 ≤ twoPiProdHi q := by
                unfold twoPiProdHi; rw [if_pos (show 0 ≤ q by omega)]
                exact Int.mul_nonneg (by omega) (Int.le_of_lt heps.2.1)
              have h2 : 0 ≤ twoPiProdHi q * (x.toRat.2 : Int) := Int.mul_nonneg htp (Int.le_of_lt hdx)
              have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
                Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
              by_cases h : 0 ≤ x.toRat.1; · exact h
              · exfalso; have := Int.mul_neg_of_neg_of_pos (show x.toRat.1 < 0 by omega) (Int.natCast_pos.mpr (Nat.two_pow_pos piCertBits)); omega
            have hz_exact : z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) = zExS * (z.toRat.2 : Int) := by
              rcases hz_spec with hex | ⟨hxn, _⟩
              · calc z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
                      (z.toRat.1 * ((x.toRat.2 * 2 ^ 47 : Nat) : Int)) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
                        rw [hp47, Int.natCast_mul x.toRat.2, Int.natCast_mul (2 ^ 47), Int.natCast_mul x.toRat.2]
                        exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * (b * (c * d)) = a * (b * c) * d) _ _ _ _
                  _ = ((x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int)) * (z.toRat.2 : Int)) *
                      ((2 ^ (piCertBits - 47) : Nat) : Int) := by rw [hex]
                  _ = zExS * (z.toRat.2 : Int) := by
                        dsimp only [zExS]; exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
              · omega
            apply dist_lt_of_y_le_z_gt x y z q
              (2 ^ (piCertBits - 52) + 2 ^ (piCertBits - 62) + 2 ^ (piCertBits - 190)) epsLoNat hx hy_fin hz_fin
              (by decide +kernel)
            · intro r hr1 hr2
              have := hy2.2 r hr1 hr2
              simpa only [show piCertBits + 2 - 54 = piCertBits - 52 by decide] using this
            · intro r hr1 hr2
              have hsep := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left epsLoNat (by omega : 0 < q.natAbs)))
                (hzEx_sep_k_eq hk_eq r hr1 hr2)
              have h0 : (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)).natAbs ≤
                  0 * x.toRat.2 * z.toRat.2 := by rw [hz_exact, Int.sub_self, Int.natAbs_zero]; simp
              have hd := z_dist_from_ex r epsLoNat 0 hsep h0
              simpa only [Nat.sub_zero] using hd
          · -- `q ∈ {-3, -2, -1}` (`k = q < 0`): `zExS < rHi`!
            have hzEx_lt_rHi : zExS < x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) := by
              rw [hzEx_eq, hk_eq]
              have htp : twoPiProdLo q = q * twoPiHi := by unfold twoPiProdLo; rw [if_neg (show ¬ 0 ≤ q by omega)]
              rw [htp, hP4_hi, Int.mul_add]
              have hneg : q * (epsHiNat : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) epsHiNat_pos_acc
              have hm := Int.mul_neg_of_neg_of_pos hneg hdx
              rw [Int.add_mul]; omega
            by_cases hqm1 : q = -1
            · -- `q = -1`: since `|x| ≥ pi4o2.1` and `x < 0`, `x ≤ -pi4o2.1`, so `rHi ≤ epsHiNat < 2^(-51) < 2 - 2^(-55)`!
              have hx_neg : x.toRat.1 < 0 := by
                have hhi := hrb.2.2.1; rw [hqm1] at hhi
                have htp : twoPiProdLo (-1) = -twoPiHi := by unfold twoPiProdLo; decide
                rw [htp, Int.neg_mul] at hhi
                have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
                  Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
                by_cases h : x.toRat.1 < 0; · exact h
                · exfalso; have := Int.mul_nonneg (show 0 ≤ x.toRat.1 by omega) (Int.natCast_nonneg (2 ^ piCertBits)); omega
              have hx_le_npi : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) ≤ -P4 * (x.toRat.2 : Int) := by
                have hm := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 pi4o2.1 x hpi.1 hx hmag
                rw [hpi.2.2.1] at hm; dsimp only at hm
                change 7074237752028440 * x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 50 at hm
                have hmI := Int.ofNat_le.mpr hm
                rw [Int.natCast_mul 7074237752028440, show ((7074237752028440 : Nat) : Int) = 7074237752028440 from rfl,
                  Int.natCast_mul x.toRat.1.natAbs, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hx_neg), Int.neg_mul] at hmI
                have hm2 := Int.mul_le_mul_of_nonneg_right hmI (Int.natCast_nonneg (2 ^ (piCertBits - 50)))
                have s1 : (7074237752028440 : Int) * (x.toRat.2 : Int) * ((2 ^ (piCertBits - 50) : Nat) : Int) = P4 * (x.toRat.2 : Int) := by
                  dsimp only [P4]; rw [← P4_eq_7074]
                  exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = a * c * b) _ _ _
                rw [s1, Int.neg_mul, Int.mul_assoc x.toRat.1, pow_50_piCert] at hm2; rw [Int.neg_mul]; omega
              have hrHi_lt1 : x.toRat.1 * ((2 ^ piCertBits : Nat) : Int) - twoPiProdLo q * (x.toRat.2 : Int) ≤
                  (epsHiNat : Int) * (x.toRat.2 : Int) := by
                rw [hqm1]; have htp : twoPiProdLo (-1) = -twoPiHi := by unfold twoPiProdLo; decide
                rw [Int.neg_mul] at hx_le_npi
                rw [htp, Int.neg_mul, hP4_hi, Int.add_mul]; omega
              have hN_cap1 : N.natAbs < D * 2 ^ 1 := by
                have hpos60 : (0 : Int) < ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) :=
                  Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
                have hpow62_60 : 2 ^ (piCertBits - 62) < 2 ^ (piCertBits - 60) :=
                  Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
                have h1 := Int.mul_lt_mul_of_pos_right hrb.1 hDI
                have h2 := Int.mul_le_mul_of_nonneg_right hrHi_lt1 (Int.le_of_lt hDI)
                have herr60 : ((D * x.toRat.2 * 2 ^ (piCertBits - 62) : Nat) : Int) <
                    ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) * (D : Int) := by
                  have hm := Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_left hpow62_60 (Nat.mul_pos hD hdxN))
                  have s1 : ((D * x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) =
                      ((x.toRat.2 * 2 ^ (piCertBits - 60) : Nat) : Int) * (D : Int) := by
                    rw [Int.natCast_mul (D * x.toRat.2), Int.natCast_mul D x.toRat.2, Int.natCast_mul x.toRat.2]
                    exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = b * c * a) _ _ _
                  rw [s1] at hm; exact hm
                have hsmall : (epsHiNat : Int) + ((2 ^ (piCertBits - 62) : Nat) : Int) < 2 * ((2 ^ piCertBits : Nat) : Int) := by decide +kernel
                have h3 := Int.mul_lt_mul_of_pos_right hsmall (Int.mul_pos hdx hDI)
                rw [Int.add_mul] at h3
                have s1 : (epsHiNat : Int) * ((x.toRat.2 : Int) * (D : Int)) = (epsHiNat : Int) * (x.toRat.2 : Int) * (D : Int) := (Int.mul_assoc _ _ _).symm
                have s2 : ((2 ^ (piCertBits - 62) : Nat) : Int) * ((x.toRat.2 : Int) * (D : Int)) =
                    ((D * x.toRat.2 * 2 ^ (piCertBits - 62) : Nat) : Int) := by
                  rw [Int.natCast_mul (D * x.toRat.2), Int.natCast_mul D x.toRat.2]
                  exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = c * b * a) _ _ _
                have s3 : 2 * ((2 ^ piCertBits : Nat) : Int) * ((x.toRat.2 : Int) * (D : Int)) =
                    (D : Int) * 2 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by
                  rw [Int.natCast_mul x.toRat.2]
                  exact (fun a b c d : Int => by ac_rfl : ∀ a b c d : Int, a * b * (c * d) = d * a * (c * b)) _ _ _ _
                rw [s1, s2, s3] at h3
                have hN_pos : 0 < N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by omega
                have hN_lt2 : N * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) < (D : Int) * 2 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) := by omega
                have hscale : (0 : Int) < ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) :=
                  Int.natCast_pos.mpr (Nat.mul_pos hdxN (Nat.two_pow_pos _))
                have hN1 : 0 < N := by
                  by_cases h : 0 < N; · exact h
                  · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show N ≤ 0 by omega) (Int.le_of_lt hscale); omega
                have hN2 : N < (D : Int) * 2 := Int.lt_of_mul_lt_mul_right hN_lt2 (Int.le_of_lt hscale)
                omega
              have hy1 := round_y_err_bound x q N D s 1 62 hx hD (by decide) (by decide) (by decide) hq_gap hN_cap1 hN62.1 hN62.2
              have hz_err1 : (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)).natAbs ≤
                  2 ^ (piCertBits - 53) * x.toRat.2 * z.toRat.2 := by
                have hlt2 : x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) <
                    ((x.toRat.2 * 2 ^ (47 + 1) : Nat) : Int) := by
                  have h1 : zExS < ((x.toRat.2 * 2 ^ (47 + 1) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
                    have h2 : (epsHiNat : Int) < 2 * ((2 ^ piCertBits : Nat) : Int) := by decide +kernel
                    have hm := Int.mul_lt_mul_of_pos_right h2 hdx
                    have s1 : 2 * ((2 ^ piCertBits : Nat) : Int) * (x.toRat.2 : Int) =
                        ((x.toRat.2 * 2 ^ (47 + 1) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
                      rw [Int.natCast_mul x.toRat.2]
                      have hp : 2 * ((2 ^ piCertBits : Nat) : Int) =
                          ((2 ^ (47 + 1) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
                        rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_mul, ← Int.natCast_mul]
                        apply congrArg Int.ofNat
                        rw [Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide)
                      rw [hp]
                      exact (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * b * c = c * a * b) _ _ _
                    rw [s1] at hm; exact Int.lt_trans hzEx_lt_rHi (Int.lt_of_le_of_lt hrHi_lt1 hm)
                  exact Int.lt_of_mul_lt_mul_right h1 (Int.natCast_nonneg _)
                have h := mod_z_err_bound x z k 1 hx hz_fin (by decide) (by decide) hk1 hlt2 hz_spec
                simpa only [show piCertBits + 1 - 54 = piCertBits - 53 by decide] using h
              apply dist_lt_of_y_le_z_gt x y z q
                (2 ^ (piCertBits - 53) + 2 ^ (piCertBits - 62) + 2 ^ (piCertBits - 190)) (epsLoNat - 2 ^ (piCertBits - 53)) hx hy_fin hz_fin
                (by decide +kernel)
              · intro r hr1 hr2
                have := hy1.2 r hr1 hr2
                simpa only [show piCertBits + 1 - 54 = piCertBits - 53 by decide] using this
              · intro r hr1 hr2
                have hsep := hzEx_sep_k_eq hk_eq r hr1 hr2
                rw [hqm1, show (-1 : Int).natAbs = 1 by decide, Nat.one_mul] at hsep
                exact z_dist_from_ex r epsLoNat (2 ^ (piCertBits - 53)) hsep hz_err1
            · -- `q ∈ {-3, -2}`: `2 ≤ q.natAbs`, `zExS < rHi < 4` -> `eZ = 2`, `|y - r| ≤ 2^(-52) + 2^(-62) < 2*ε₀ - 2^(-52) ≤ |z - r|`!
              have hq_ge2 : 2 ≤ q.natAbs := by omega
              have hz_err2 : (z.toRat.1 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) - zExS * (z.toRat.2 : Int)).natAbs ≤
                  2 ^ (piCertBits - 52) * x.toRat.2 * z.toRat.2 := by
                have hlt4 : x.toRat.1 * ((2 ^ 47 : Nat) : Int) - k * (pi4hNum : Int) * (x.toRat.2 : Int) <
                    ((x.toRat.2 * 2 ^ (47 + 2) : Nat) : Int) := by
                  have h1 : zExS < ((x.toRat.2 * 2 ^ (47 + 2) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
                    have hpos55 : (0 : Int) < marg55 * (x.toRat.2 : Int) := Int.mul_pos (Int.natCast_pos.mpr (Nat.two_pow_pos _)) hdx
                    have s1 : 4 * ((x.toRat.2 * 2 ^ piCertBits : Nat) : Int) =
                        ((x.toRat.2 * 2 ^ (47 + 2) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
                      rw [Int.natCast_mul x.toRat.2, Int.natCast_mul x.toRat.2]
                      have hp : 4 * ((2 ^ piCertBits : Nat) : Int) = ((2 ^ (47 + 2) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) := by
                        rw [show (4 : Int) = ((2 ^ 2 : Nat) : Int) by decide, ← Int.natCast_mul, ← Int.natCast_mul]
                        apply congrArg Int.ofNat
                        rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by decide)
                      calc 4 * ((x.toRat.2 : Int) * ((2 ^ piCertBits : Nat) : Int)) =
                            (x.toRat.2 : Int) * (4 * ((2 ^ piCertBits : Nat) : Int)) :=
                              (fun a b c : Int => by ac_rfl : ∀ a b c : Int, a * (b * c) = b * (a * c)) _ _ _
                        _ = (x.toRat.2 : Int) * (((2 ^ (47 + 2) : Nat) : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int)) := by rw [hp]
                        _ = _ := (Int.mul_assoc _ _ _).symm
                    rw [s1] at hrHi_le4; omega
                  exact Int.lt_of_mul_lt_mul_right h1 (Int.natCast_nonneg _)
                have h := mod_z_err_bound x z k 2 hx hz_fin (by decide) (by decide) hk1 hlt4 hz_spec
                simpa only [show piCertBits + 2 - 54 = piCertBits - 52 by decide] using h
              apply dist_lt_of_y_le_z_gt x y z q
                (2 ^ (piCertBits - 52) + 2 ^ (piCertBits - 62) + 2 ^ (piCertBits - 190)) (2 * epsLoNat - 2 ^ (piCertBits - 52)) hx hy_fin hz_fin
                (by decide +kernel)
              · intro r hr1 hr2
                have := hy2.2 r hr1 hr2
                simpa only [show piCertBits + 2 - 54 = piCertBits - 52 by decide] using this
              · intro r hr1 hr2
                have hsep := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq_ge2))
                  (hzEx_sep_k_eq hk_eq r hr1 hr2)
                exact z_dist_from_ex r (2 * epsLoNat) (2 ^ (piCertBits - 52)) hsep hz_err2

private theorem errBits_ph_of_expField (x : F64) (he : 1080 ≤ x.expField) :
    72 ≤ (if (poshighword64 x).val < 0x413921fb then 62 else 72) := by
  have hexp : x.expField = x.magnitude / 2 ^ 52 := by
    unfold Fl.expField Fl.magnitude; change (x.toBits / 2 ^ 52) % 2048 = (x.toBits % 2 ^ 63) / 2 ^ 52
    rw [show (2 : Nat) ^ 63 = 2 ^ 52 * 2048 by decide, Nat.mod_mul_right_div_self]
  have hmag : 1080 * 2 ^ 52 ≤ x.magnitude := by omega
  have hdiv : 1080 * 2 ^ 20 ≤ x.magnitude / 2 ^ 32 := by
    have : 1080 * 2 ^ 52 = (1080 * 2 ^ 20) * 2 ^ 32 := by decide
    omega
  have hnot : ¬ (poshighword64 x).val < 0x413921fb := by rw [poshighword64_val x]; omega
  simp only [hnot, ite_false]; exact Nat.le_refl _

/-- Full accuracy proof on the reduction domain `|x| ≥ pi4o2.1` for `rem2piDown`. -/
theorem rem2piDown_reduction_accuracy (x : F64) (hx : x.isfinite = true)
    (hmag : pi4o2.1.magnitude ≤ x.magnitude) :
    let y := rem2piDown x
    let z := mod_AbstractFloat x pi4o2.1
    y.isfinite = true ∧ z.isfinite = true ∧
    ∃ q : Int, ExactDownQ x q ∧ NoWorseErr x y z q := by
  obtain ⟨q, N, D, s, hD, hq, hrr, hlo, hhi⟩ := rem2piDown_reduction_approx x hx hmag
  generalize herr_def : (if (poshighword64 x).val < 0x413921fb then 62 else 72) = errBits at hlo hhi
  have herr_lo : 62 ≤ errBits := by rw [← herr_def]; split <;> decide
  have herr_hi : errBits ≤ 75 := by rw [← herr_def]; split <;> decide
  have herr_ph : 1080 ≤ x.expField → 72 ≤ errBits := fun he => by
    rw [← herr_def]; exact errBits_ph_of_expField x he
  clear herr_def
  have hcore := reduction_accuracy_core x q N D s errBits hx hmag hD
    herr_lo herr_ph (Nat.le_trans herr_hi (by decide)) hq hlo hhi
  dsimp only at hcore ⊢
  rw [hrr]
  exact ⟨hcore.1, hcore.2.1, q, hq, hcore.2.2⟩

/-- Full accuracy proof on the reduction domain `|x| ≥ pi4o2.1` for `rem2piUp`,
via exact negation duality into `reduction_accuracy_core`. -/
theorem rem2piUp_reduction_accuracy (x : F64) (hx : x.isfinite = true)
    (hmag : pi4o2.1.magnitude ≤ x.magnitude) :
    let y := rem2piUp x
    let z := mod_AbstractFloat x (neg_float pi4o2.1)
    y.isfinite = true ∧ z.isfinite = true ∧
    ∃ q : Int, ExactUpQ x q ∧ NoWorseErr x y z q := by
  have hpi := pi4o2_const
  obtain ⟨q, N, D, s, hD, hq, hrr, hlo, hhi⟩ := rem2piUp_reduction_approx x hx hmag
  have hnx : x.neg.isfinite = true := (DivisionZero.neg_finite .f64 x).trans hx
  have hxr := RemainderSigned.neg_toRat .f64 x hx
  have hnx_mag : x.neg.magnitude = x.magnitude := by
    rw [NaNEncoding.magnitude_parts, NaNEncoding.magnitude_parts,
      (DivisionZero.neg_fields .f64 x).1, (DivisionZero.neg_fields .f64 x).2.1]
  have hnx_exp : x.neg.expField = x.expField := (DivisionZero.neg_fields .f64 x).1
  generalize herr_def : (if (poshighword64 x).val < 0x413921fb then 62 else 72) = errBits at hlo hhi
  have herr_lo : 62 ≤ errBits := by rw [← herr_def]; split <;> decide
  have herr_hi : errBits ≤ 75 := by rw [← herr_def]; split <;> decide
  have herr_ph : 1080 ≤ x.neg.expField → 72 ≤ errBits := fun he => by
    rw [← herr_def]; exact errBits_ph_of_expField x (by rw [← hnx_exp]; exact he)
  clear herr_def
  have hq_dn : ExactDownQ x.neg (-q) := by
    unfold ExactDownQ; unfold ExactUpQ at hq
    rw [hxr]; dsimp only at hq ⊢
    refine ⟨hq.1, ?_, ?_⟩
    · have s1 : -2 * -q * (x.toRat.2 : Int) = 2 * q * (x.toRat.2 : Int) := by
        rw [show (-2 : Int) = -(2 : Int) from rfl, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [s1]; exact hq.2.1
    · have s1 : -2 * (-q + 1) * (x.toRat.2 : Int) = 2 * (q - 1) * (x.toRat.2 : Int) := by
        rw [show -q + 1 = -(q - 1) by omega, show (-2 : Int) = -(2 : Int) from rfl, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [s1]; exact hq.2.2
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
  have hcore := reduction_accuracy_core x.neg (-q) (-N) D (!s) errBits hnx
    (by rw [hnx_mag]; exact hmag) hD
    herr_lo herr_ph (Nat.le_trans herr_hi (by decide)) hq_dn
    (by
      rw [hxr, htHi_neg]; dsimp only
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
      rw [Int.sub_mul] at hhi ⊢
      rw [Int.neg_mul, Int.neg_mul]; omega)
    (by
      rw [hxr, htLo_neg]; dsimp only
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
      rw [Int.sub_mul] at hlo ⊢
      rw [Int.neg_mul, Int.neg_mul]; omega)
  have hnr := round64_neg_toRat N D s (!s) hD
  have hmn := mod_neg_toRat x pi4o2.1 hx hpi.1 hpi.2.2.2.2.2.2.1
  dsimp only at hcore hnr hmn ⊢
  rw [hrr]
  refine ⟨by rw [← hnr.1]; exact hcore.1, hmn.1, q, hq, ?_⟩
  apply noWorseErr_of_neg_toRat x (Fl.roundRat N D s) (mod_AbstractFloat x (neg_float pi4o2.1))
    x.neg (Fl.roundRat (-N) D (!s)) (mod_AbstractFloat x.neg pi4o2.1) q
    hxr hnr.2 (by rw [hmn.2]; simp) hcore.2.2

end JuliaLean.Proofs.base.special.rem2pi.Accuracy
