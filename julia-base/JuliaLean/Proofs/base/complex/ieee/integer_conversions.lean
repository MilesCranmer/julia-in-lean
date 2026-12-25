import JuliaLean.Proofs.base.complex.ieee.specifications
import JuliaLean.Proofs.base.complex.ieee.binary64_bits

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- ConstructorRanges
namespace JuliaLean.Derived.Topic10.Group1.Scalar

open JuliaLean JuliaLean.Float JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits

namespace ProofTrunc

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

def mantissa (x : F64) : Nat :=
  F64.fraction x + if F64.exponentField x = 0 then 0 else 2^52

def numerator (x : F64) : Nat := mantissa x * 2^(F64.exponentField x - 1075)

def denominator (x : F64) : Nat :=
  2^(if F64.exponentField x = 0 then 1074 else 1075 - F64.exponentField x)

def quotient (x : F64) : Nat := numerator x / denominator x

theorem rat_parts (x : F64) (hfin : F64.isfinite x = true) :
    F64.toRat x =
      (if F64.signbit x then -(numerator x : Int) else (numerator x : Int), denominator x) := by
  have he : F64.exponentField x < 2047 := by
    have := Nat.mod_lt (F64.toBits x / 2^52) (by decide : 0 < 2048)
    simp only [F64.isfinite, bne_iff_ne] at hfin
    unfold F64.exponentField at *
    omega
  by_cases hz : F64.exponentField x = 0
  · rw [toRat_subn x hz]
    simp [numerator, mantissa, denominator, hz, F64.fraction, Nat.mul_one]
  · by_cases hs : F64.exponentField x ≤ 1074
    · rw [toRat_norm x (by exact Nat.one_le_iff_ne_zero.mpr hz) hs]
      change (if F64.signbit x then -((F64.fraction x + 2^52 : Nat) : Int)
        else ((F64.fraction x + 2^52 : Nat) : Int), 2^(1075 - F64.exponentField x)) = _
      simp only [numerator, mantissa, denominator, hz, ↓reduceIte,
        Nat.sub_eq_zero_of_le (by omega : F64.exponentField x ≤ 1075),
        Nat.pow_zero, Nat.mul_one]
    · rw [toRat_big x (by change 1075 ≤ F64.exponentField x; omega)
        (by change F64.exponentField x ≤ 2046; omega)]
      change ((if F64.signbit x then -((F64.fraction x + 2^52 : Nat) : Int)
        else ((F64.fraction x + 2^52 : Nat) : Int)) *
          ((2^(F64.exponentField x - 1075) : Nat) : Int), 1) = _
      simp only [numerator, mantissa, denominator, hz, ↓reduceIte,
        Nat.sub_eq_zero_of_le (by omega : 1075 ≤ F64.exponentField x), Nat.pow_zero,
        Int.natCast_mul]
      split <;> simp [Int.neg_mul]

theorem tdiv_parts (x : F64) (hfin : F64.isfinite x = true) :
    (F64.toRat x).1.tdiv (F64.toRat x).2 =
      if F64.signbit x then -(quotient x : Int) else (quotient x : Int) := by
  rw [rat_parts x hfin]
  cases F64.signbit x <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_tdiv, ← Int.ofNat_tdiv, quotient]

theorem quotient_small (x : F64) (he : F64.exponentField x < 1023) :
    quotient x = 0 := by
  have hf : F64.fraction x < 2^52 := Nat.mod_lt _ (by decide)
  have hshift : F64.exponentField x - 1075 = 0 := by omega
  have hm : mantissa x < 2^53 := by
    unfold mantissa
    split <;> omega
  have hd : 2^53 ≤ denominator x := by
    unfold denominator
    apply Nat.pow_le_pow_right (by decide)
    split <;> omega
  unfold quotient numerator
  rw [hshift]
  simp only [Nat.pow_zero, Nat.mul_one]
  exact Nat.div_eq_of_lt (by omega)

theorem quotient_binade (x : F64) (he : 1023 ≤ F64.exponentField x) :
    2^(F64.exponentField x - 1023) ≤ quotient x ∧
      quotient x < 2^(F64.exponentField x - 1022) := by
  have hf : F64.fraction x < 2^52 := Nat.mod_lt _ (by decide)
  have hz : F64.exponentField x ≠ 0 := by omega
  have hm1 : 2^52 ≤ mantissa x := by simp [mantissa, hz]
  have hm2 : mantissa x < 2^53 := by simp only [mantissa, hz, ↓reduceIte]; omega
  by_cases hs : F64.exponentField x ≤ 1074
  · have hd : 0 < 2^(1075 - F64.exponentField x) := Nat.two_pow_pos _
    have h1 : 2^(F64.exponentField x - 1023) * 2^(1075 - F64.exponentField x) = 2^52 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have h2 : 2^(F64.exponentField x - 1022) * 2^(1075 - F64.exponentField x) = 2^53 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    simp only [quotient, numerator, denominator, hz, ↓reduceIte,
      Nat.sub_eq_zero_of_le (by omega : F64.exponentField x ≤ 1075),
      Nat.pow_zero, Nat.mul_one]
    constructor
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [h1]; exact hm1)
    · exact (Nat.div_lt_iff_lt_mul hd).mpr (by rw [h2]; exact hm2)
  · have h1 : 2^52 * 2^(F64.exponentField x - 1075) = 2^(F64.exponentField x - 1023) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have h2 : 2^53 * 2^(F64.exponentField x - 1075) = 2^(F64.exponentField x - 1022) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    simp only [quotient, numerator, denominator, hz, ↓reduceIte,
      Nat.sub_eq_zero_of_le (by omega : 1075 ≤ F64.exponentField x),
      Nat.pow_zero, Nat.div_one]
    constructor
    · rw [← h1]
      exact Nat.mul_le_mul_right _ hm1
    · rw [← h2]
      exact Nat.mul_lt_mul_of_pos_right hm2 (Nat.two_pow_pos _)

theorem quotient_lt_pow (x : F64) (b : Nat) :
    quotient x < 2^b ↔ F64.exponentField x < 1023 + b := by
  by_cases he : F64.exponentField x < 1023
  · rw [quotient_small x he]
    exact iff_of_true (Nat.two_pow_pos _) (by omega)
  · obtain ⟨h1, h2⟩ := quotient_binade x (by omega)
    constructor
    · intro h
      have hp : 2^(F64.exponentField x - 1023) < 2^b := by omega
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
      omega
    · intro h
      have hp : 2^(F64.exponentField x - 1022) ≤ 2^b :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega


theorem quotient_le_pow_small (x : F64) (b : Nat) (hb : b ≤ 51) :
    quotient x ≤ 2^b ↔
      F64.toBits x % 2^63 < (1023 + b) * 2^52 + 2^(52 - b) := by
  have ht := tb_lt x
  have hf : F64.fraction x < 2^52 := Nat.mod_lt _ (by decide)
  have he : F64.exponentField x < 2048 := Nat.mod_lt _ (by decide)
  by_cases hc : F64.exponentField x = 1023 + b
  · have hz : F64.exponentField x ≠ 0 := by omega
    have hs : F64.exponentField x - 1075 = 0 := by omega
    have hd : 1075 - F64.exponentField x = 52 - b := by omega
    have hp : 2^b * 2^(52 - b) = 2^52 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hd0 := Nat.two_pow_pos (52 - b)
    have hn : quotient x ≤ 2^b ↔ F64.fraction x < 2^(52 - b) := by
      simp only [quotient, numerator, denominator, mantissa, hz, ↓reduceIte,
        hs, hd, Nat.pow_zero, Nat.mul_one]
      rw [Nat.lt_succ_iff.symm, Nat.div_lt_iff_lt_mul hd0, Nat.succ_mul, hp]
      omega
    rw [hn]
    unfold F64.fraction F64.exponentField at *
    omega
  · have hl := quotient_lt_pow x b
    by_cases hlow : F64.exponentField x < 1023 + b
    · have hq := hl.mpr hlow
      have hr : F64.toBits x % 2^63 < (1023 + b) * 2^52 := by
        unfold F64.exponentField at hlow
        omega
      exact iff_of_true (Nat.le_of_lt hq) (Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _))
    · obtain ⟨h1, -⟩ := quotient_binade x (by omega)
      have hp : 2^b < 2^(F64.exponentField x - 1023) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      have hd : 2^(52 - b) ≤ 2^52 := Nat.pow_le_pow_right (by decide) (by omega)
      have hr : (1023 + b + 1) * 2^52 ≤ F64.toBits x % 2^63 := by
        unfold F64.exponentField at hlow hc
        omega
      exact iff_of_false (by omega) (by omega)

theorem quotient_le_pow_big (x : F64) (b : Nat) (hb : 52 ≤ b) (hb' : b < 1024) :
    quotient x ≤ 2^b ↔ F64.toBits x % 2^63 ≤ (1023 + b) * 2^52 := by
  have ht := tb_lt x
  have hf : F64.fraction x < 2^52 := Nat.mod_lt _ (by decide)
  by_cases hc : F64.exponentField x = 1023 + b
  · have hz : F64.exponentField x ≠ 0 := by omega
    have hs : 1075 - F64.exponentField x = 0 := by omega
    have hd : F64.exponentField x - 1075 = b - 52 := by omega
    have hp : 2^52 * 2^(b - 52) = 2^b := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hd0 := Nat.two_pow_pos (b - 52)
    have hn : quotient x ≤ 2^b ↔ F64.fraction x = 0 := by
      simp only [quotient, numerator, denominator, mantissa, hz, ↓reduceIte,
        hs, hd, Nat.pow_zero, Nat.div_one, Nat.add_mul, hp]
      constructor
      · intro h
        have hmul : F64.fraction x * 2^(b - 52) = 0 := by omega
        exact (Nat.mul_eq_zero.mp hmul).resolve_right (by omega)
      · intro h
        simp [h]
    rw [hn]
    unfold F64.fraction F64.exponentField at *
    omega
  · have hl := quotient_lt_pow x b
    by_cases hlow : F64.exponentField x < 1023 + b
    · have hq := hl.mpr hlow
      have hr : F64.toBits x % 2^63 < (1023 + b) * 2^52 := by
        unfold F64.exponentField at hlow
        omega
      exact iff_of_true (by omega) (by omega)
    · obtain ⟨h1, -⟩ := quotient_binade x (by omega)
      have hp : 2^b < 2^(F64.exponentField x - 1023) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      have hr : (1023 + b + 1) * 2^52 ≤ F64.toBits x % 2^63 := by
        unfold F64.exponentField at hlow hc
        omega
      exact iff_of_false (by omega) (by omega)

theorem quotient_lt_pow_bits (x : F64) (b : Nat) :
    quotient x < 2^b ↔ F64.toBits x % 2^63 < (1023 + b) * 2^52 := by
  rw [quotient_lt_pow]
  have ht := tb_lt x
  unfold F64.exponentField
  omega

theorem quotient_zero_bits (x : F64) :
    quotient x = 0 ↔ F64.toBits x % 2^63 < 1023 * 2^52 := by
  have h := quotient_lt_pow_bits x 0
  simp only [Nat.pow_zero, Nat.add_zero] at h
  omega


def width (t : IntTy) : Nat := if t.signed then t.bits - 1 else t.bits

def upperBits (t : IntTy) : Nat := (1023 + width t) * 2^52


theorem min_eq (t : IntTy) :
    t.min = if t.signed then -((2^(width t) : Nat) : Int) else 0 := by
  cases t <;> decide

theorem max_eq (t : IntTy) : t.max = ((2^(width t) : Nat) : Int) - 1 := by
  cases t <;> decide

theorem width_bounds (t : IntTy) :
    0 < width t ∧ width t < 1024 ∧ (t.bits < 64 ↔ width t ≤ 51) := by
  cases t <;> decide


theorem upper_constant (t : IntTy) :
    (if !t.signed || t.bits < 64 then F64.add (F64.ofJInt (JInt.typemax t)) F64.one
     else F64.ofJInt (JInt.typemax t)) = F64.ofBits (upperBits t) := by
  cases t <;> decide


theorem signed_mod_zero (a d : Nat) (s : Bool) (hd : 0 < d) :
    ((if s then -(a : Int) else (a : Int)) % (d : Int) == 0) = (a % d == 0) := by
  have hr := Nat.mod_lt a hd
  apply Bool.eq_iff_iff.mpr
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, ← Int.natCast_emod,
      Int.natCast_eq_zero]
  · simp only [↓reduceIte, beq_iff_eq, Int.neg_emod, ← Int.natCast_emod]
    omega

theorem integral_parts (x : F64) (hfin : F64.isfinite x = true) :
    (F64.toRat x).1 % ((F64.toRat x).2 : Int) = 0 ↔
      numerator x % denominator x = 0 := by
  rw [rat_parts x hfin]
  have h := Bool.eq_iff_iff.mp
    (signed_mod_zero (numerator x) (denominator x) (F64.signbit x) (Nat.two_pow_pos _))
  simpa only [beq_iff_eq] using h

theorem numerator_exact (x : F64) (hi : numerator x % denominator x = 0) :
    numerator x = quotient x * denominator x := by
  have h := Nat.mod_add_div (numerator x) (denominator x)
  rw [hi, Nat.zero_add] at h
  simpa only [quotient, Nat.mul_comm] using h.symm

theorem quotient_zero_integral (x : F64) (hi : numerator x % denominator x = 0) :
    quotient x = 0 ↔ F64.toBits x % 2^63 = 0 := by
  have ht := tb_lt x
  constructor
  · intro hq
    have hn := numerator_exact x hi
    rw [hq, Nat.zero_mul] at hn
    have hm : mantissa x = 0 := by
      exact (Nat.mul_eq_zero.mp hn).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos _))
    unfold mantissa at hm
    have he : F64.exponentField x = 0 := by
      by_cases h : F64.exponentField x = 0
      · exact h
      · simp only [h, ↓reduceIte] at hm
        omega
    simp only [he, ↓reduceIte, Nat.add_zero] at hm
    unfold F64.fraction at hm
    unfold F64.exponentField at he
    omega
  · intro h
    exact (quotient_zero_bits x).mpr (by omega)

theorem quotient_le_pow_integral (x : F64) (b : Nat) (hb : b < 1024)
    (hi : numerator x % denominator x = 0) :
    quotient x ≤ 2^b ↔ F64.toBits x % 2^63 ≤ (1023 + b) * 2^52 := by
  have ht := tb_lt x
  have hf : F64.fraction x < 2^52 := Nat.mod_lt _ (by decide)
  have hlt := quotient_lt_pow_bits x b
  constructor
  · intro hq
    by_cases hstrict : quotient x < 2^b
    · have := hlt.mp hstrict
      omega
    have hqe : quotient x = 2^b := by omega
    have hnext := quotient_lt_pow x (b + 1)
    have hprev := quotient_lt_pow x b
    have hp : 2^b < 2^(b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have he : F64.exponentField x = 1023 + b := by
      have := hnext.mp (by omega)
      omega
    have hz : F64.exponentField x ≠ 0 := by omega
    have hn := numerator_exact x hi
    have hfrac : F64.fraction x = 0 := by
      by_cases hs : b ≤ 51
      · have hp : 2^b * 2^(52 - b) = 2^52 := by
          rw [← Nat.pow_add]
          congr 1
          omega
        simp only [numerator, mantissa, denominator, hz, ↓reduceIte,
          Nat.sub_eq_zero_of_le (by omega : F64.exponentField x ≤ 1075),
          Nat.pow_zero, Nat.mul_one, hqe,
          show 1075 - F64.exponentField x = 52 - b by omega, hp] at hn
        omega
      · have hp : 2^52 * 2^(b - 52) = 2^b := by
          rw [← Nat.pow_add]
          congr 1
          omega
        simp only [numerator, mantissa, denominator, hz, ↓reduceIte,
          Nat.sub_eq_zero_of_le (by omega : 1075 ≤ F64.exponentField x),
          Nat.pow_zero, Nat.mul_one, hqe,
          show F64.exponentField x - 1075 = b - 52 by omega, Nat.add_mul, hp] at hn
        have hmul : F64.fraction x * 2^(b - 52) = 0 := by omega
        exact (Nat.mul_eq_zero.mp hmul).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos _))
    unfold F64.fraction at hfrac
    unfold F64.exponentField at he
    omega
  · intro h
    by_cases hs : b ≤ 51
    · apply (quotient_le_pow_small x b hs).mpr
      have := Nat.two_pow_pos (52 - b)
      omega
    · exact (quotient_le_pow_big x b (by omega) hb).mpr h

def bitIntValid (t : IntTy) (x : F64) : Prop :=
  if F64.signbit x then
    if t.signed then F64.toBits x % 2^63 ≤ upperBits t
    else F64.toBits x % 2^63 = 0
  else F64.toBits x % 2^63 < upperBits t

theorem min_constant (t : IntTy) :
    F64.ofJInt (JInt.typemin t) =
      F64.ofBits (if t.signed then 2^63 + upperBits t else 0) := by
  cases t <;> decide

theorem int_checks (t : IntTy) (x : F64) :
    (F64.le (F64.ofJInt (JInt.typemin t)) x &&
      F64.lt x (if !t.signed || t.bits < 64 then
        F64.add (F64.ofJInt (JInt.typemax t)) F64.one
        else F64.ofJInt (JInt.typemax t))) = true ↔ bitIntValid t x := by
  rw [min_constant, upper_constant, Bool.and_eq_true, F64.le, Bool.or_eq_true,
    lt_iff, eq_iff, lt_iff]
  have ht := tb_lt x
  cases t <;> cases sx : F64.signbit x <;>
    simp only [bitIntValid, sx, width, upperBits, IntTy.signed, IntTy.bits,
      Bool.false_eq_true, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd, Nat.reducePow,
      Nat.reduceMul, tb_ofBits] <;>
    simp only [signbit_iff, signbit_f] at sx <;> simp_all <;> omega

theorem int_valid_finite (t : IntTy) (x : F64) (h : bitIntValid t x) :
    F64.isfinite x = true := by
  have ht := tb_lt x
  have hm : F64.toBits x % 2^63 < 2047 * 2^52 := by
    cases t <;> cases hs : F64.signbit x <;>
      simp only [bitIntValid, hs, width, upperBits, IntTy.signed, IntTy.bits,
        Bool.false_eq_true, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd, Nat.reducePow,
        Nat.reduceMul] at h <;> omega
  simp only [F64.isfinite, F64.exponentField, bne_iff_ne]
  omega

theorem finite_int_range (t : IntTy) (x : F64) (hfin : F64.isfinite x = true)
    (hi : (F64.toRat x).1 % ((F64.toRat x).2 : Int) = 0) :
    bitIntValid t x ↔
      t.min ≤ (F64.toRat x).1 / ((F64.toRat x).2 : Int) ∧
      (F64.toRat x).1 / ((F64.toRat x).2 : Int) ≤ t.max := by
  have hdiv := Int.tdiv_eq_ediv_of_dvd (Int.dvd_iff_emod_eq_zero.mpr hi)
  rw [← hdiv, tdiv_parts x hfin, min_eq, max_eq]
  have hir := (integral_parts x hfin).mp hi
  have hu := quotient_lt_pow_bits x (width t)
  have hl := quotient_le_pow_integral x (width t) (width_bounds t).2.1 hir
  have hz := quotient_zero_integral x hir
  have hp := Nat.two_pow_pos (width t)
  unfold bitIntValid upperBits
  cases hs : F64.signbit x <;> cases ht : t.signed <;>
    simp only [hs, ht, Bool.false_eq_true, ↓reduceIte] <;> omega


theorem integer_condition (t : IntTy) (x : F64) :
    bitIntValid t x ∧ F64.isinteger x = true ↔
      F64.isfinite x = true ∧ (F64.toRat x).1 % ((F64.toRat x).2 : Int) = 0 ∧
      t.min ≤ (F64.toRat x).1 / ((F64.toRat x).2 : Int) ∧
      (F64.toRat x).1 / ((F64.toRat x).2 : Int) ≤ t.max := by
  constructor
  · rintro ⟨hv, hi⟩
    have hf := int_valid_finite t x hv
    have hm : (F64.toRat x).1 % ((F64.toRat x).2 : Int) = 0 := by
      simpa only [isintegerExact_proven x, hf, Bool.true_and, beq_iff_eq] using hi
    exact ⟨hf, hm, (finite_int_range t x hf hm).mp hv⟩
  · rintro ⟨hf, hm, hr⟩
    refine ⟨(finite_int_range t x hf hm).mpr hr, ?_⟩
    simp only [isintegerExact_proven x, hf, Bool.true_and, beq_iff_eq, hm]

theorem int_conversion (t : IntTy) (x : F64) :
    F64.int t x =
      (if F64.isfinite x = true ∧ (F64.toRat x).1 % ((F64.toRat x).2 : Int) = 0 ∧
          t.min ≤ (F64.toRat x).1 / ((F64.toRat x).2 : Int) ∧
          (F64.toRat x).1 / ((F64.toRat x).2 : Int) ≤ t.max
        then .ok (JInt.wrap t ((F64.toRat x).1 / ((F64.toRat x).2 : Int)))
        else .error (.inexactError t.name)) := by
  change (if (F64.le (F64.ofJInt (JInt.typemin t)) x &&
      F64.lt x (if !t.signed || t.bits < 64 then
        F64.add (F64.ofJInt (JInt.typemax t)) F64.one
        else F64.ofJInt (JInt.typemax t)) && F64.isinteger x) = true
    then Except.ok (JInt.wrap t ((F64.toRat x).1.tdiv (F64.toRat x).2))
    else Except.error (JlError.inexactError t.name)) = _
  have hchecks :
      (F64.le (F64.ofJInt (JInt.typemin t)) x &&
        F64.lt x (if !t.signed || t.bits < 64 then
          F64.add (F64.ofJInt (JInt.typemax t)) F64.one
          else F64.ofJInt (JInt.typemax t)) && F64.isinteger x) = true ↔
        bitIntValid t x ∧ F64.isinteger x = true := by
    rw [Bool.and_eq_true, int_checks]
  simp only [hchecks, integer_condition t x]
  split
  · rename_i h
    rw [Int.tdiv_eq_ediv_of_dvd (Int.dvd_iff_emod_eq_zero.mpr h.2.1)]
  · rfl

end ProofTrunc

end JuliaLean.Derived.Topic10.Group1.Scalar

-- ConstructorsPart
namespace JuliaLean.Derived.Topic10.Group1

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19

theorem ctorCheckedPair (t : IntTy) (a b : Int) :
    IntPairObservation a b (do
      let x ← JInt.convert t.name t a
      let y ← JInt.convert t.name t b
      pure (⟨x, y⟩ : Complex (JInt t))) := by
  by_cases ha : t.min ≤ a ∧ a ≤ t.max
  · by_cases hb : t.min ≤ b ∧ b ≤ t.max
    · simp only [JInt.convert, ha, hb, dite_true, Bind.bind, Pure.pure,
        Except.bind, Except.pure, IntPairObservation, and_self]
    · simp only [JInt.convert, ha, hb, dite_true, dite_false, Bind.bind,
        Except.bind, IntPairObservation, FitsInt, true_and,
        not_false_eq_true]
  · simp only [JInt.convert, ha, dite_false, Bind.bind,
      Except.bind, IntPairObservation, FitsInt, false_and,
      not_false_eq_true]

theorem ctorZeroValue (t : IntTy) : (JInt.lit t 0).val = 0 := by
  cases t <;> rfl

theorem ctorIntegerPair (t s : IntTy) (x : JInt t) (y : JInt s) :
    IntPairObservation x.val y.val (complexIntPair x y) := by
  cases t <;> cases s <;>
    simp only [complexIntPair, Complex_Real_Real, promoteInts, bind_assoc, pure_bind]
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact ctorCheckedPair _ _ _

theorem Models1G19IntegerConstructors_proven : JuliaLean.Proofs.base.complex.Models1Group19.IntegerConstructors := by
  refine ⟨ctorIntegerPair, ?_, ?_, ?_⟩
  · intro t x
    change x.val = x.val ∧ (JInt.lit t 0).val = 0
    exact ⟨rfl, ctorZeroValue t⟩
  · intro t s x
    exact ctorCheckedPair t x.val 0
  · intro t s z
    exact ctorCheckedPair t z.re.val z.im.val

theorem ctorF64IntResult (t : IntTy) (x : F64) :
    (∃ a : JInt t, F64.int t x = .ok a ∧ FloatIntegerValue t x a.val) ∨
      (F64.int t x = .error (.inexactError t.name) ∧
        ¬ ∃ n : Int, FloatIntegerValue t x n) := by
  have hc := Scalar.ProofTrunc.int_conversion t x
  by_cases h : F64.isfinite x = true ∧
      (F64.toRat x).1 % ((F64.toRat x).2 : Int) = 0 ∧
      t.min ≤ (F64.toRat x).1 / ((F64.toRat x).2 : Int) ∧
      (F64.toRat x).1 / ((F64.toRat x).2 : Int) ≤ t.max
  · rw [ite_eq_left h] at hc
    refine Or.inl ⟨_, hc, ?_⟩
    have hv : (JInt.wrap t ((F64.toRat x).1 / ((F64.toRat x).2 : Int))).val =
        (F64.toRat x).1 / ((F64.toRat x).2 : Int) :=
      wrapInt_of_inRange t _ h.2.2
    unfold FloatIntegerValue
    rw [hv]
    refine ⟨h.1, h.2.2, ?_⟩
    have hm := Int.mul_ediv_cancel_of_emod_eq_zero h.2.1
    rw [Int.mul_comm] at hm
    exact hm.symm
  · rw [ite_eq_right h] at hc
    refine Or.inr ⟨hc, ?_⟩
    rintro ⟨n, hfin, hfit, hrat⟩
    apply h
    have hd : ((F64.toRat x).2 : Int) ≠ 0 := by
      have := JuliaLean.Proofs.base.complex.toRat_snd_pos x hfin
      omega
    refine ⟨hfin, ?_, ?_⟩
    · rw [hrat]
      exact Int.mul_emod_left n _
    · rw [hrat, Int.mul_ediv_cancel n hd]
      exact hfit

theorem ctorF64Pair (t : IntTy) (x y : F64) :
    FloatIntPairObservation t x y
      (constructTypedComplex (F64.int t) (F64.int t) x y) := by
  rcases ctorF64IntResult t x with ⟨a, ha, hax⟩ | ⟨ha, hax⟩
  · rcases ctorF64IntResult t y with ⟨b, hb, hby⟩ | ⟨hb, hby⟩
    · simp only [constructTypedComplex, ha, hb, Bind.bind, Pure.pure,
        Except.bind, Except.pure, FloatIntPairObservation]
      exact ⟨hax, hby⟩
    · simp only [constructTypedComplex, ha, hb, Bind.bind, Except.bind,
        FloatIntPairObservation]
      exact fun h => hby h.2
  · simp only [constructTypedComplex, ha, Bind.bind, Except.bind,
      FloatIntPairObservation]
    exact fun h => hax h.1

theorem ctorFloatZeroInteger (t : IntTy) :
    FloatIntegerValue t (F64.zero false) 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold FitsInt
    cases t <;> decide
  · rw [JuliaLean.Proofs.base.complex.toRat_zero_fst, Int.zero_mul]

theorem Models1G19FloatToIntConstructors_proven : JuliaLean.Proofs.base.complex.Models1Group19.FloatToIntConstructors := by
  constructor
  · intro t x
    rcases ctorF64IntResult t x with ⟨a, ha, hax⟩ | ⟨ha, hax⟩
    · have hz : JInt.convert t.name t (JInt.lit .i64 0).val = .ok (JInt.lit t 0) := by
        cases t <;> rfl
      simp only [complexF64AsInt, Complex_T_Real, constructTypedComplex,
        ha, hz, Bind.bind, Pure.pure, Except.bind, Except.pure,
        FloatIntPairObservation]
      exact ⟨hax, by rw [ctorZeroValue]; exact ctorFloatZeroInteger t⟩
    · simp only [complexF64AsInt, Complex_T_Real, constructTypedComplex,
        ha, Bind.bind, Except.bind, FloatIntPairObservation]
      exact fun h => hax h.1
  · intro t z
    exact ctorF64Pair t z.re z.im

theorem Models1G19ComplexToInteger_proven : JuliaLean.Proofs.base.complex.Models1Group19.ComplexToInteger := by
  constructor
  · intro t s z
    by_cases hz : z.im.val = 0
    · simp only [realIntAsInt, Type_T_Complex, isreal_Complex, iszero_JInt,
        imag_Complex, hz, beq_self_eq_true, ite_true]
      unfold JInt.convert
      by_cases hfit : t.min ≤ z.re.val ∧ z.re.val ≤ t.max
      · rw [dite_eq_left hfit]
        exact ⟨True.intro, rfl⟩
      · rw [dite_eq_right hfit]
        exact fun h => hfit h.2
    · simp only [realIntAsInt, Type_T_Complex, isreal_Complex, iszero_JInt,
        imag_Complex, beq_iff_eq, hz, ite_false]
      exact fun h => h.1
  · intro t z
    cases hz : F64.iszero z.im
    · simp only [realF64AsInt, Type_T_Complex, isreal_Complex, imag_Complex,
        hz, Bool.false_eq_true, ite_false, false_and, not_false_eq_true]
    · rcases ctorF64IntResult t z.re with ⟨a, ha, hax⟩ | ⟨ha, hax⟩
      · simp only [realF64AsInt, Type_T_Complex, isreal_Complex, imag_Complex,
          hz, ite_true, ha]
        exact ⟨True.intro, hax⟩
      · simp only [realF64AsInt, Type_T_Complex, isreal_Complex, imag_Complex,
          hz, ite_true, ha, true_and]
        exact hax

theorem Models1G19IdentityConstructors_proven : JuliaLean.Proofs.base.complex.Models1Group19.IdentityConstructors := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rfl
  · intro x
    exact ⟨rfl, rfl⟩
  · intro z
    rfl
  · intro x y
    rfl
  · intro x
    rfl

theorem Models1G19IntegerTypeTransforms_proven : JuliaLean.Proofs.base.complex.Models1Group19.IntegerTypeTransforms := by
  refine ⟨?_, ?_, ?_⟩
  · intro t s
    dsimp only [promoteComplexIntRealType, promoteComplexIntType,
      promote_rule_Complex_Real, promote_rule_Complex_Complex]
    cases t <;> cases s <;> decide
  · intro t
    cases t <;> dsimp only [widenComplexIntType, widen_Type_Complex,
      widenedIntegerType] <;> decide
  · intro t
    rfl

theorem Models1G19PartsRoundTrip_proven : JuliaLean.Proofs.base.complex.Models1Group19.PartsRoundTrip := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T z
    rfl
  · intro t x
    refine ⟨rfl, ?_, ?_⟩ <;> cases t <;> rfl
  · intro x
    exact ⟨rfl, rfl, rfl⟩
  · intro R t
    rfl

theorem Models1G19IntegerPredicates_proven : JuliaLean.Proofs.base.complex.Models1Group19.IntegerPredicates := by
  intro t z
  simp only [integerInt, finiteInt, nanInt, infiniteInt, zeroInt, oneInt,
    isinteger_Complex, isfinite_Complex, isnan_Complex, isinf_Complex,
    iszero_Complex, isone_Complex, isreal_Complex, iszero_JInt, isone_JInt,
    isinteger_JInt, isfinite_JInt, isnan_JInt, isinf_JInt,
    real_Complex, imag_Complex, Bool.and_true,
    Bool.false_or, Bool.and_eq_true, beq_iff_eq, iff_self, true_and]

theorem Models1G19BooleanPowers_proven : JuliaLean.Proofs.base.complex.Models1Group19.BooleanPowers := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z b
    cases b
    · exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩
  · intro k z b
    cases b
    · refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      simp only [powerSmallBool, pow_ComplexFloat_Bool, Bool.false_eq_true, ite_false]
      cases k <;> decide
    · exact ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩
  · intro t z b
    cases b
    · simp only [BoolInteger, pow_ComplexInteger_Bool, Bool.false_eq_true, ite_false,
        Int.zero_mul, Int.sub_zero, Int.add_zero]
      cases t <;> exact ⟨rfl, rfl⟩
    · simp only [BoolInteger, pow_ComplexInteger_Bool, ite_true,
        ModularCoordinates, Int.sub_self, Int.one_mul, Int.zero_add,
        Int.zero_emod, and_self]
  · intro z b
    cases z with
    | mk zr zi =>
      cases b <;> cases zr <;> cases zi <;> decide

theorem Models1G19IntegralComplexRounding_proven : JuliaLean.Proofs.base.complex.Models1Group19.IntegralComplexRounding := by
  constructor
  · intro t z rr ri
    exact ⟨rfl, rfl, rfl⟩
  · intro z rr ri
    exact ⟨rfl, rfl, rfl⟩

theorem Models1G19PrimitiveBigComponentTypes_proven : JuliaLean.Proofs.base.complex.Models1Group19.PrimitiveBigComponentTypes := by
  exact ⟨fun _ => rfl, rfl, rfl, fun _ => rfl⟩

theorem Models1G19IdentityConversions_proven : JuliaLean.Proofs.base.complex.Models1Group19.IdentityConversions := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end JuliaLean.Derived.Topic10.Group1

end
