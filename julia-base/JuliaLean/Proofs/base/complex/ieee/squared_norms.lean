import JuliaLean.Proofs.base.complex.binary64
import JuliaLean.Proofs.base.complex.ieee.specifications

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- FloatNumericPart
namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

theorem floatCheckNearestQuotientIntervalNat (n d lo hi : Nat) (hd : 0 < d)
    (hlo : lo * d ≤ n) (hhi : n ≤ hi * d) :
    let q := n / d
    let r := n % d
    let rounded := if decide (d < 2 * r) || (2 * r == d && q % 2 == 1)
      then q + 1 else q
    lo ≤ rounded ∧ rounded ≤ hi := by
  have hlq : lo ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr hlo
  have huq : n / d ≤ hi := Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm d hi]
    exact hhi)
  have hdecomp := Nat.div_add_mod n d
  rw [Nat.mul_comm d (n / d)] at hdecomp
  dsimp only
  cases hg : decide (d < 2 * (n % d)) || (2 * (n % d) == d && (n / d) % 2 == 1) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hlq, huq⟩
  | true =>
    simp only [↓reduceIte]
    have hstrict : n / d < hi := by
      by_cases hq : n / d = hi
      · have hr : n % d = 0 := by
          rw [hq] at hdecomp
          omega
        rcases Bool.or_eq_true_iff.mp hg with hgt | heq
        · have ht : d < 2 * (n % d) := decide_eq_true_iff.mp hgt
          rw [hr, Nat.mul_zero] at ht
          omega
        · have ht : 2 * (n % d) = d :=
            beq_iff_eq.mp (Bool.and_eq_true_iff.mp heq).1
          rw [hr, Nat.mul_zero] at ht
          omega
      · omega
    exact ⟨by omega, by omega⟩


theorem floatCheckLog2ScaleBracketNat (n d shift : Nat) (hn : n ≠ 0) (hd : d ≠ 0)
    (hlog : n.log2 = d.log2 + shift) :
    d * 2 ^ shift < 2 * n ∧ n < 2 * (d * 2 ^ shift) := by
  have hnlo := Nat.log2_self_le hn
  have hdlo := Nat.log2_self_le hd
  have hnhi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hdhi : d < 2 ^ (d.log2 + 1) := Nat.lt_log2_self
  have hpowlo : 2 ^ (d.log2 + 1) * 2 ^ shift = 2 ^ n.log2 * 2 := by
    rw [← Nat.pow_add, ← Nat.pow_succ]
    congr 1
    omega
  have hpowhi : 2 ^ (n.log2 + 1) = 2 * (2 ^ d.log2 * 2 ^ shift) := by
    rw [hlog, Nat.pow_succ, Nat.pow_add, Nat.mul_comm (2 ^ d.log2 * 2 ^ shift) 2]
  constructor
  · calc
      d * 2 ^ shift < 2 ^ (d.log2 + 1) * 2 ^ shift :=
        Nat.mul_lt_mul_of_pos_right hdhi (Nat.two_pow_pos _)
      _ = 2 ^ n.log2 * 2 := hpowlo
      _ ≤ n * 2 := Nat.mul_le_mul_right 2 hnlo
      _ = 2 * n := Nat.mul_comm n 2
  · calc
      n < 2 ^ (n.log2 + 1) := hnhi
      _ = 2 * (2 ^ d.log2 * 2 ^ shift) := hpowhi
      _ ≤ 2 * (d * 2 ^ shift) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ shift) hdlo)

theorem floatCheckLog2RatioBracketNat (n d : Nat) (hn : n ≠ 0) (hd : d ≠ 0) :
    let e : Int := (n.log2 : Int) - (d.log2 : Int)
    if e ≥ 0 then
      d * 2 ^ e.toNat < 2 * n ∧ n < 2 * (d * 2 ^ e.toNat)
    else
      d < 2 * (n * 2 ^ (-e).toNat) ∧ n * 2 ^ (-e).toNat < 2 * d := by
  dsimp only
  split
  next hge =>
    exact floatCheckLog2ScaleBracketNat n d ((n.log2 : Int) - d.log2).toNat hn hd (by omega)
  next hlt =>
    have h := floatCheckLog2ScaleBracketNat d n (-((n.log2 : Int) - d.log2)).toNat hd hn (by omega)
    exact ⟨h.2, h.1⟩

theorem floatCheckFloorLog2NormalizedNat (n d : Nat) (hn : n ≠ 0) (hd : d ≠ 0) :
    let e : Int := (n.log2 : Int) - (d.log2 : Int)
    let below := if e ≥ 0 then n < d * 2 ^ e.toNat else n * 2 ^ (-e).toNat < d
    let k := if below then e - 1 else e
    if k ≥ 0 then
      d * 2 ^ k.toNat ≤ n ∧ n < 2 * (d * 2 ^ k.toNat)
    else
      d ≤ n * 2 ^ (-k).toNat ∧ n * 2 ^ (-k).toNat < 2 * d := by
  have hbracket := floatCheckLog2RatioBracketNat n d hn hd
  dsimp only at hbracket ⊢
  generalize (n.log2 : Int) - (d.log2 : Int) = e at hbracket ⊢
  by_cases he : 0 ≤ e
  · have hb : d * 2 ^ e.toNat < 2 * n ∧ n < 2 * (d * 2 ^ e.toNat) := by
      simpa only [he, ↓reduceIte] using hbracket
    simp only [he, ↓reduceIte]
    by_cases hbelow : n < d * 2 ^ e.toNat
    · simp only [hbelow, ↓reduceIte]
      by_cases hk : 0 ≤ e - 1
      · simp only [hk, ↓reduceIte]
        have hshift : e.toNat = (e - 1).toNat + 1 := by omega
        have hp : d * 2 ^ e.toNat = 2 * (d * 2 ^ (e - 1).toNat) := by
          calc
            d * 2 ^ e.toNat = d * (2 ^ (e - 1).toNat * 2) := by
              rw [hshift, Nat.pow_succ]
            _ = (d * 2 ^ (e - 1).toNat) * 2 := (Nat.mul_assoc _ _ _).symm
            _ = 2 * (d * 2 ^ (e - 1).toNat) := Nat.mul_comm _ _
        rw [hp] at hb hbelow
        exact ⟨by omega, hbelow⟩
      · simp only [hk, ↓reduceIte]
        have he0 : e = 0 := by omega
        have heN : e.toNat = 0 := by omega
        have hkN : (-(e - 1)).toNat = 1 := by omega
        have hc : d * 2 ^ e.toNat = d := by
          rw [heN, Nat.pow_zero, Nat.mul_one]
        rw [hc] at hb hbelow
        rw [hkN, Nat.pow_one]
        constructor <;> omega
    · simp only [hbelow, ↓reduceIte, he]
      exact ⟨by omega, hb.2⟩
  · have hb : d < 2 * (n * 2 ^ (-e).toNat) ∧ n * 2 ^ (-e).toNat < 2 * d := by
      simpa only [he, ↓reduceIte] using hbracket
    simp only [he, ↓reduceIte]
    by_cases hbelow : n * 2 ^ (-e).toNat < d
    · simp only [hbelow, ↓reduceIte]
      have hk : ¬ 0 ≤ e - 1 := by omega
      simp only [hk, ↓reduceIte]
      have hshift : (-(e - 1)).toNat = (-e).toNat + 1 := by omega
      have hp : n * 2 ^ (-(e - 1)).toNat = 2 * (n * 2 ^ (-e).toNat) := by
        calc
          n * 2 ^ (-(e - 1)).toNat = n * (2 ^ (-e).toNat * 2) := by
            rw [hshift, Nat.pow_succ]
          _ = (n * 2 ^ (-e).toNat) * 2 := (Nat.mul_assoc _ _ _).symm
          _ = 2 * (n * 2 ^ (-e).toNat) := Nat.mul_comm _ _
      rw [hp]
      constructor <;> omega
    · simp only [hbelow, ↓reduceIte, he]
      exact ⟨by omega, hb.2⟩

theorem floatCheckRescaleUpper (n d precision : Nat) (e k : Int)
    (bound : if e ≥ 0 then n < 2 * (d * 2 ^ e.toNat)
      else n * 2 ^ (-e).toNat < 2 * d)
    (scale : e - precision ≤ k) :
    if k ≥ 0 then n < 2 ^ (precision + 1) * (d * 2 ^ k.toNat)
    else n * 2 ^ (-k).toNat < 2 ^ (precision + 1) * d := by
  have ht : 2 ≤ 2 ^ (precision + 1) := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ precision + 1 by omega)
    simpa only [Nat.pow_one] using h
  by_cases he : 0 ≤ e
  · simp only [he, ↓reduceIte] at bound
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]
      calc
        n < 2 * (d * 2 ^ e.toNat) := bound
        _ = d * 2 ^ (e.toNat + 1) := by
          simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ d * 2 ^ (precision + 1 + k.toNat) :=
          Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (precision + 1) * (d * 2 ^ k.toNat) := by
          simp only [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · simp only [hk, ↓reduceIte]
      calc
        n * 2 ^ (-k).toNat < (2 * (d * 2 ^ e.toNat)) * 2 ^ (-k).toNat :=
          Nat.mul_lt_mul_of_pos_right bound (Nat.two_pow_pos _)
        _ = d * 2 ^ (e.toNat + 1 + (-k).toNat) := by
          simp only [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ d * 2 ^ (precision + 1) :=
          Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (precision + 1) * d := Nat.mul_comm _ _
  · simp only [he, ↓reduceIte] at bound
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]
      have hn : n ≤ n * 2 ^ (-e).toNat := by
        have h := Nat.mul_le_mul_left n (Nat.two_pow_pos (-e).toNat)
        simpa only [Nat.mul_one] using h
      have hd : d ≤ d * 2 ^ k.toNat := by
        have h := Nat.mul_le_mul_left d (Nat.two_pow_pos k.toNat)
        simpa only [Nat.mul_one] using h
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hn bound) (Nat.mul_le_mul ht hd)
    · simp only [hk, ↓reduceIte]
      by_cases hek : e ≤ k
      · calc
          n * 2 ^ (-k).toNat ≤ n * 2 ^ (-e).toNat :=
            Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) (by omega))
          _ < 2 * d := bound
          _ ≤ 2 ^ (precision + 1) * d := Nat.mul_le_mul_right d ht
      · have hexp : (-k).toNat = (-e).toNat + (e - k).toNat := by omega
        calc
          n * 2 ^ (-k).toNat = (n * 2 ^ (-e).toNat) * 2 ^ (e - k).toNat := by
            rw [hexp, Nat.pow_add, Nat.mul_assoc]
          _ < (2 * d) * 2 ^ (e - k).toNat :=
            Nat.mul_lt_mul_of_pos_right bound (Nat.two_pow_pos _)
          _ = d * 2 ^ ((e - k).toNat + 1) := by
            simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ d * 2 ^ (precision + 1) :=
            Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (by omega))
          _ = 2 ^ (precision + 1) * d := Nat.mul_comm _ _

/-- The actual scaled quotient in roundRat has at most one rounding carry bit. -/
theorem floatCheckScaledRoundedBound (n d precision : Nat) (hn : n ≠ 0) (hd : d ≠ 0)
    (k : Int) (hk : f64Fl2 n d - precision ≤ k) :
    let scaled := if k ≥ 0 then (n, d * 2 ^ k.toNat) else (n * 2 ^ (-k).toNat, d)
    f64Rq scaled.1 scaled.2 ≤ 2 ^ (precision + 1) := by
  have normalized := floatCheckFloorLog2NormalizedNat n d hn hd
  change (if f64Fl2 n d ≥ 0 then
    d * 2 ^ (f64Fl2 n d).toNat ≤ n ∧
      n < 2 * (d * 2 ^ (f64Fl2 n d).toNat)
    else d ≤ n * 2 ^ (-f64Fl2 n d).toNat ∧
      n * 2 ^ (-f64Fl2 n d).toNat < 2 * d) at normalized
  have upper : if f64Fl2 n d ≥ 0 then
      n < 2 * (d * 2 ^ (f64Fl2 n d).toNat)
      else n * 2 ^ (-f64Fl2 n d).toNat < 2 * d := by
    by_cases he : 0 ≤ f64Fl2 n d
    · simp only [he, ↓reduceIte] at normalized ⊢
      exact normalized.2
    · simp only [he, ↓reduceIte] at normalized ⊢
      exact normalized.2
  have scaledBound := floatCheckRescaleUpper n d precision (f64Fl2 n d) k upper hk
  dsimp only
  by_cases hk0 : 0 ≤ k
  · simp only [hk0, ↓reduceIte] at scaledBound ⊢
    have hp := Nat.mul_pos (show 0 < d by omega) (Nat.two_pow_pos k.toNat)
    have h := floatCheckNearestQuotientIntervalNat n (d * 2 ^ k.toNat) 0
      (2 ^ (precision + 1)) hp (by simp only [Nat.zero_mul, Nat.zero_le])
      (Nat.le_of_lt scaledBound)
    exact h.2
  · simp only [hk0, ↓reduceIte] at scaledBound ⊢
    have h := floatCheckNearestQuotientIntervalNat (n * 2 ^ (-k).toNat) d 0
      (2 ^ (precision + 1)) (by omega) (by simp only [Nat.zero_mul, Nat.zero_le])
      (Nat.le_of_lt scaledBound)
    exact h.2


theorem floatCheckMagnitudeClass (s : Bool) (m : Nat)
    (hm : m ≤ 0x7ff0000000000000) :
    F64.signbit (F64.ofBits ((if s then 2^63 else 0) + m)) = s ∧
      F64.isnan (F64.ofBits ((if s then 2^63 else 0) + m)) = false := by
  unfold F64.signbit F64.isnan F64.exponentField F64.fraction F64.toBits F64.ofBits
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
    BitVec.toNat_ofNat, decide_eq_false_iff_not, decide_eq_true_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] <;>
    constructor <;> omega

theorem floatCheckPackClass (s : Bool) (q : Nat) (k : Int) (hq : q ≤ 2^53) :
    F64.signbit (f64Pack s q k) = s ∧ F64.isnan (f64Pack s q k) = false := by
  unfold f64Pack
  by_cases hz : q = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte]
    cases s <;> decide
  · simp only [beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ↓reduceIte]
    by_cases he : (if q ≥ 2^53 then k + 1 else k) + 1075 ≥ 2047
    · simp only [he, ↓reduceIte]
      cases s <;> decide
    · simp only [he, ↓reduceIte]
      apply floatCheckMagnitudeClass
      have hm : (if q ≥ 2^53 then q / 2 else q) < 2^53 := by split <;> omega
      have hx : ((if q ≥ 2^53 then k + 1 else k) + 1075).toNat ≤ 2046 := by omega
      by_cases hsmall : (if q ≥ 2^53 then q / 2 else q) < 2^52
      · simp only [hsmall, ↓reduceIte]
        omega
      · simp only [hsmall, ↓reduceIte]
        omega

theorem floatCheckRoundRatClass (n : Int) (d : Nat) (s : Bool) (hd : d ≠ 0) :
    F64.isnan (F64.roundRat n d s) = false ∧
      F64.signbit (F64.roundRat n d s) = (if n = 0 then s else decide (n < 0)) := by
  rw [f64_roundRat_eq]
  simp only [beq_eq_false_iff_ne.mpr hd, Bool.false_eq_true, ↓reduceIte]
  by_cases hn : n = 0
  · simp only [hn, beq_self_eq_true, ↓reduceIte]
    cases s <;> decide
  · simp only [hn, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte]
    split
    next he => cases decide (n < 0) <;> decide
    next he =>
      split
      next hu => cases decide (n < 0) <;> decide
      next hu =>
        have hq := floatCheckScaledRoundedBound n.natAbs d 52 (by omega) hd
          (max (f64Fl2 n.natAbs d - 52) (-1074)) (Int.le_max_left _ _)
        exact (floatCheckPackClass _ _ _ hq).symm

theorem floatCheckQuietNan (x : F64) (hx : F64.isnan x = true) :
    F64.isnan (f64QuietNaN x) = true := by
  unfold f64QuietNaN
  split
  next hsmall =>
    have hxBound := x.isLt
    simp only [F64.isnan, F64.exponentField, F64.fraction, F64.toBits,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hx
    simp only [F64.fraction, F64.toBits] at hsmall
    simp only [F64.isnan, F64.exponentField, F64.fraction, F64.toBits,
      F64.ofBits, BitVec.toNat_ofNat, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    constructor <;> omega
  next _ => exact hx

theorem floatCheckInfNonzero (x : F64) (hi : F64.isinf x = true) :
    F64.iszero x = false := by
  unfold F64.isinf at hi
  simp only [beq_iff_eq] at hi
  simp only [F64.iszero, hi]
  decide

theorem floatCheckSquareClass (x : F64) :
    F64.isnan (F64.mul x x) = F64.isnan x ∧
      (F64.isnan x = false → F64.signbit (F64.mul x x) = false) := by
  by_cases hn : F64.isnan x = true
  · have hm : F64.mul x x = f64QuietNaN x := by
      simp only [F64.mul, hn, ↓reduceIte]
      rfl
    rw [hm, floatCheckQuietNan x hn, hn]
    exact ⟨rfl, by intro h; cases h⟩
  · have hnf : F64.isnan x = false := Bool.eq_false_iff.mpr hn
    by_cases hi : F64.isinf x = true
    · have hz := floatCheckInfNonzero x hi
      have hm : F64.mul x x = F64.inf false := by
        simp only [F64.mul, hnf, hi, hz, bne_self_eq_false, Bool.false_eq_true,
          Bool.true_or, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false,
          Bool.false_or, ↓reduceIte]
      rw [hm, hnf]
      exact ⟨by decide, fun _ => by decide⟩
    · have hif : F64.isinf x = false := Bool.eq_false_iff.mpr hi
      have hf : F64.isfinite x = true := by
        rw [isfinite_iff_not_nan_not_inf, hnf, hif]
        rfl
      have hd : (F64.toRat x).2 * (F64.toRat x).2 ≠ 0 :=
        Nat.ne_of_gt (Nat.mul_pos (toRat_snd_pos x hf) (toRat_snd_pos x hf))
      have hsq : 0 ≤ (F64.toRat x).1 * (F64.toRat x).1 := by
        by_cases hsign : 0 ≤ (F64.toRat x).1
        · exact Int.mul_nonneg hsign hsign
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have hc := floatCheckRoundRatClass
        ((F64.toRat x).1 * (F64.toRat x).1) ((F64.toRat x).2 * (F64.toRat x).2) false hd
      have hs : F64.signbit (F64.roundRat
          ((F64.toRat x).1 * (F64.toRat x).1) ((F64.toRat x).2 * (F64.toRat x).2) false) = false := by
        rw [hc.2]
        split
        · rfl
        · exact decide_eq_false_iff_not.mpr (by omega)
      simp only [F64.mul, hnf, hif, bne_self_eq_false, Bool.false_and,
        Bool.and_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hc.1, fun _ => hs⟩

theorem floatCheckPositiveNumerator (x : F64) (hs : F64.signbit x = false) :
    0 ≤ (F64.toRat x).1 := by
  unfold F64.toRat
  cases hf : F64.isfinite x <;>
    simp only [hf, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact Int.le_refl _
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : (if F64.exponentField x == 0 then (-1074 : Int) else
        (F64.exponentField x : Int) - 1075) ≥ 0
    · simp only [hp, ↓reduceIte]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · simp only [hp, ↓reduceIte]
      exact Int.natCast_nonneg _

theorem floatCheckAddPositive (x y : F64)
    (hnx : F64.isnan x = false) (hny : F64.isnan y = false)
    (hsx : F64.signbit x = false) (hsy : F64.signbit y = false) :
    F64.isnan (F64.add x y) = false ∧ F64.signbit (F64.add x y) = false := by
  by_cases hi : F64.isinf x = true
  · simp only [F64.add, hnx, hny, hi, hsx, hsy, bne_self_eq_false,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨True.intro, True.intro⟩
  · have hix : F64.isinf x = false := Bool.eq_false_iff.mpr hi
    by_cases hj : F64.isinf y = true
    · simp only [F64.add, hnx, hny, hix, hj, Bool.false_eq_true, ↓reduceIte]
      exact ⟨True.intro, hsy⟩
    · have hiy : F64.isinf y = false := Bool.eq_false_iff.mpr hj
      have hfx : F64.isfinite x = true := by
        rw [isfinite_iff_not_nan_not_inf, hnx, hix]
        rfl
      have hfy : F64.isfinite y = true := by
        rw [isfinite_iff_not_nan_not_inf, hny, hiy]
        rfl
      have hd : (F64.toRat x).2 * (F64.toRat y).2 ≠ 0 :=
        Nat.ne_of_gt (Nat.mul_pos (toRat_snd_pos x hfx) (toRat_snd_pos y hfy))
      have hn : 0 ≤ (F64.toRat x).1 * ((F64.toRat y).2 : Int) +
          (F64.toRat y).1 * ((F64.toRat x).2 : Int) :=
        Int.add_nonneg
          (Int.mul_nonneg (floatCheckPositiveNumerator x hsx) (Int.natCast_nonneg _))
          (Int.mul_nonneg (floatCheckPositiveNumerator y hsy) (Int.natCast_nonneg _))
      simp only [F64.add, hnx, hny, hix, hiy, hsx, hsy, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
      have hc := floatCheckRoundRatClass
        ((F64.toRat x).1 * ((F64.toRat y).2 : Int) +
          (F64.toRat y).1 * ((F64.toRat x).2 : Int))
        ((F64.toRat x).2 * (F64.toRat y).2) false hd
      refine ⟨hc.1, ?_⟩
      rw [hc.2]
      split
      · rfl
      · exact decide_eq_false_iff_not.mpr (by omega)

theorem floatCheckNanAdd (x y : F64)
    (hn : F64.isnan x = true ∨ F64.isnan y = true) :
    F64.isnan (F64.add x y) = true := by
  by_cases hx : F64.isnan x = true
  · have h : F64.add x y = f64QuietNaN x := by
      simp only [F64.add, hx, ↓reduceIte]
      rfl
    rw [h]
    exact floatCheckQuietNan x hx
  · have hxf : F64.isnan x = false := Bool.eq_false_iff.mpr hx
    have hy : F64.isnan y = true := hn.resolve_left hx
    have h : F64.add x y = f64QuietNaN y := by
      simp only [F64.add, hxf, hy, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [h]
    exact floatCheckQuietNan y hy

theorem floatCheckNaNSpec (x : F64) : NaN64 x ↔ F64.isnan x = true := by
  simp only [NaN64, F64.isnan, F64.exponentField, F64.fraction,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne]

theorem floatCheckSquaredNormFloat (z : ComplexF64) :
    (NaN64 (abs2F64 z) ↔ NaN64 z.re ∨ NaN64 z.im) ∧
      (¬ NaN64 (abs2F64 z) → F64.signbit (abs2F64 z) = false) := by
  simp only [floatCheckNaNSpec]
  change (F64.isnan (F64.add (F64.mul z.re z.re) (F64.mul z.im z.im)) = true ↔
      F64.isnan z.re = true ∨ F64.isnan z.im = true) ∧
    (¬ F64.isnan (F64.add (F64.mul z.re z.re) (F64.mul z.im z.im)) = true →
      F64.signbit (F64.add (F64.mul z.re z.re) (F64.mul z.im z.im)) = false)
  have hr := floatCheckSquareClass z.re
  have hi := floatCheckSquareClass z.im
  by_cases hnan : F64.isnan z.re = true ∨ F64.isnan z.im = true
  · have hsum : F64.isnan (F64.add (F64.mul z.re z.re) (F64.mul z.im z.im)) = true :=
      floatCheckNanAdd _ _ (by simpa only [hr.1, hi.1] using hnan)
    exact ⟨⟨fun _ => hnan, fun _ => hsum⟩, fun h => False.elim (h hsum)⟩
  · have hrn : F64.isnan z.re = false := Bool.eq_false_iff.mpr
      (fun h => hnan (Or.inl h))
    have hin : F64.isnan z.im = false := Bool.eq_false_iff.mpr
      (fun h => hnan (Or.inr h))
    have hsum := floatCheckAddPositive _ _ (hr.1.trans hrn) (hi.1.trans hin)
      (hr.2 hrn) (hi.2 hin)
    exact ⟨⟨fun h => False.elim (by rw [hsum.1] at h; cases h),
      fun h => False.elim (hnan h)⟩, fun _ => hsum.2⟩

theorem floatCheckSquaredNormInteger (t : IntTy) (z : Complex (JInt t)) :
    ((abs2Int z).val - (z.re.val ^ 2 + z.im.val ^ 2)) % (2 ^ t.bits : Int) = 0 := by
  have h := wrapInt_emod_self t (z.re.val * z.re.val + z.im.val * z.im.val)
  have hm : (2 ^ t.bits : Int) = ((2 ^ t.bits : Nat) : Int) := by
    exact (Int.natCast_pow 2 t.bits).symm
  rw [hm]
  change (wrapInt t (wrapInt t (z.re.val * z.re.val) + wrapInt t (z.im.val * z.im.val)) -
    (z.re.val ^ 2 + z.im.val ^ 2)) % ((2 ^ t.bits : Nat) : Int) = 0
  rw [wrapInt_add_left, wrapInt_add_right]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]

theorem Models1G19SquaredNorms_proven :
    JuliaLean.Proofs.base.complex.Models1Group19.SquaredNorms :=
  ⟨floatCheckSquaredNormInteger, floatCheckSquaredNormFloat⟩



end JuliaLean.Derived.Topic10.Group1

end
