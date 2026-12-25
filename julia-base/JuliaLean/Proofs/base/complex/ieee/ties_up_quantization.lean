import JuliaLean.Proofs.base.complex.ieee.ties_up_special_ranges

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

namespace JuliaLean.Derived.Topic10.Group1.Scalar

open JuliaLean JuliaLean.Float
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

namespace ProofRound

theorem rq_gt_iff (n d k : Nat) (hd : 0 < d) :
    k < rq n d ↔
      (2*k+1)*d < 2*n ∨ (2*n = (2*k+1)*d ∧ k%2 = 1) := by
  have hr := Nat.mod_lt n hd
  have hn := Nat.div_add_mod n d
  rw [Nat.mul_comm d (n/d)] at hn
  have ht : (2*k+1)*d = 2*(k*d)+d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [ht]
  rcases Nat.lt_trichotomy (n/d) k with hlt | heq | hgt
  · have hp := Nat.mul_le_mul_right d (by omega : n/d+1 ≤ k)
    rw [Nat.add_mul, Nat.one_mul] at hp
    have hl : 2*n < 2*(k*d)+d := by omega
    unfold rq
    dsimp only
    split <;> omega
  · rw [heq] at hn
    unfold rq
    rw [heq]
    dsimp only
    split
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      omega
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      omega
  · have hp := Nat.mul_le_mul_right d (by omega : k+1 ≤ n/d)
    rw [Nat.add_mul, Nat.one_mul] at hp
    have hl : 2*(k*d)+d < 2*n := by omega
    unfold rq
    dsimp only
    split <;> omega

theorem cross_threshold_le (a b c d t : Nat) (hc : 0 < c)
    (hab : a*d ≤ b*c) (ha : t*c ≤ a) : t*d ≤ b := by
  by_cases hb : t*d ≤ b
  · exact hb
  · have hh := Nat.mul_lt_mul_of_pos_right (by omega : b < t*d) hc
    have hl := Nat.mul_le_mul_right d ha
    have he : (t*d)*c = (t*c)*d := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [he] at hh
    have hbad := Nat.lt_of_lt_of_le hh (Nat.le_trans hl hab)
    exact False.elim (Nat.lt_irrefl _ hbad)

theorem cross_threshold_lt (a b c d t : Nat) (hc : 0 < c) (hd : 0 < d)
    (hab : a*d ≤ b*c) (ha : t*c < a) : t*d < b := by
  have hh := Nat.mul_lt_mul_of_pos_right ha hd
  have he : (t*d)*c = (t*c)*d := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have ht : (t*d)*c < b*c := by
    rw [he]
    exact Nat.lt_of_lt_of_le hh hab
  exact (Nat.mul_lt_mul_right hc).mp ht

theorem rq_rational_monotone (n₁ d₁ n₂ d₂ : Nat) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hn : n₁*d₂ ≤ n₂*d₁) : rq n₁ d₁ ≤ rq n₂ d₂ := by
  by_cases hq : rq n₁ d₁ ≤ rq n₂ d₂
  · exact hq
  · let k := rq n₂ d₂
    have hq₁ : k < rq n₁ d₁ := by omega
    have hq₂ : ¬ k < rq n₂ d₂ := Nat.lt_irrefl _
    rw [rq_gt_iff _ _ _ hd₁] at hq₁
    rw [rq_gt_iff _ _ _ hd₂] at hq₂
    have hn₂ : (2*n₁)*d₂ ≤ (2*n₂)*d₁ := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hn
    rcases hq₁ with hs | ⟨he, hk⟩
    · have ht := cross_threshold_lt (2*n₁) (2*n₂) d₁ d₂ (2*k+1) hd₁ hd₂ hn₂ hs
      exact False.elim (hq₂ (Or.inl ht))
    · have ht := cross_threshold_le (2*n₁) (2*n₂) d₁ d₂ (2*k+1) hd₁ hn₂ (by omega)
      by_cases hl : (2*k+1)*d₂ < 2*n₂
      · exact False.elim (hq₂ (Or.inl hl))
      · have hEq : 2*n₂ = (2*k+1)*d₂ := by omega
        exact False.elim (hq₂ (Or.inr ⟨hEq, hk⟩))

theorem rq_monotone (n m d : Nat) (hd : 0 < d) (hnm : n ≤ m) :
    rq n d ≤ rq m d :=
  rq_rational_monotone n d m d hd hd (Nat.mul_le_mul_right d hnm)

theorem rq_scale (n d c : Nat) (hd : 0 < d) (hc : 0 < c) :
    rq (n*c) (d*c) = rq n d := by
  apply Nat.le_antisymm
  · apply rq_rational_monotone _ _ _ _ (Nat.mul_pos hd hc) hd
    simp only [Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.le_refl _
  · apply rq_rational_monotone _ _ _ _ hd (Nat.mul_pos hd hc)
    simp only [Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.le_refl _

theorem rq_upper_bound (n d q : Nat) (hd : 0 < d) (hn : n < q*d) :
    rq n d ≤ q := by
  have hh : n/d < q := (Nat.div_lt_iff_lt_mul hd).mpr hn
  unfold rq
  dsimp only
  split <;> omega

theorem rq_lower_bound (n d q : Nat) (hd : 0 < d) (hn : q*d ≤ n) :
    q ≤ rq n d := by
  have hh : q ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr hn
  unfold rq
  dsimp only
  split <;> omega

def quantizeKey (n d k : Nat) : Nat := rq n (d*2^k)*2^k

theorem dyadic_grid_gap (k l : Nat) (hkl : k < l) : 2*2^k ≤ 2^l := by
  calc
    2*2^k = 2^(k+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ 2^l := Nat.pow_le_pow_right (by decide) (by omega)

theorem quantize_normalized_monotone (n₁ d₁ k₁ n₂ d₂ k₂ : Nat)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hn : n₁*d₂ ≤ n₂*d₁)
    (hu₁ : n₁ < (2^53*2^k₁)*d₁) (hu₂ : n₂ < (2^53*2^k₂)*d₂)
    (hl₁ : 0 < k₁ → (2^52*2^k₁)*d₁ ≤ n₁)
    (hl₂ : 0 < k₂ → (2^52*2^k₂)*d₂ ≤ n₂) :
    quantizeKey n₁ d₁ k₁ ≤ quantizeKey n₂ d₂ k₂ := by
  have hdu₁ := Nat.mul_pos hd₁ (Nat.two_pow_pos k₁)
  have hdu₂ := Nat.mul_pos hd₂ (Nat.two_pow_pos k₂)
  have hq₁ : rq n₁ (d₁*2^k₁) ≤ 2^53 := by
    apply rq_upper_bound _ _ _ hdu₁
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hu₁
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hq₂ : 2^52 ≤ rq n₂ (d₂*2^k₂) := by
      apply rq_lower_bound _ _ _ hdu₂
      have hh := hl₂ (by omega)
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh
    unfold quantizeKey
    calc
      _ ≤ 2^53*2^k₁ := Nat.mul_le_mul_right _ hq₁
      _ = 2^52*(2*2^k₁) := by rw [← Nat.mul_assoc]
      _ ≤ 2^52*2^k₂ := Nat.mul_le_mul_left _ (dyadic_grid_gap _ _ hlt)
      _ ≤ _ := Nat.mul_le_mul_right _ hq₂
  · subst k₂
    have hc : n₁*(d₂*2^k₁) ≤ n₂*(d₁*2^k₁) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^k₁) hn
    exact Nat.mul_le_mul_right _ (rq_rational_monotone _ _ _ _ hdu₁ hdu₂ hc)
  · have hgap : 2^53*2^k₂ ≤ 2^52*2^k₁ := by
      calc
        _ = 2^52*(2*2^k₂) := by rw [← Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (dyadic_grid_gap _ _ hgt)
    have hbound := Nat.mul_le_mul_right d₂ hgap
    have htransfer := cross_threshold_le n₁ n₂ d₁ d₂ (2^52*2^k₁) hd₁ hn (hl₁ (by omega))
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans hbound htransfer)) hu₂)

def quantizeNat (n : Nat) : Nat := quantizeKey n 1 (n.log2-52)

theorem quantize_nat_bounds (n : Nat) :
    n < 2^53*2^(n.log2-52) ∧
    (0 < n.log2-52 → 2^52*2^(n.log2-52) ≤ n) := by
  by_cases hn : n = 0
  · subst n
    decide
  by_cases hl : 52 ≤ n.log2
  · have hu : 2^53*2^(n.log2-52) = 2^(n.log2+1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hd : 2^52*2^(n.log2-52) = 2^n.log2 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    exact ⟨by rw [hu]; exact Nat.lt_log2_self,
      fun _ => by rw [hd]; exact Nat.log2_self_le hn⟩
  · have hk : n.log2-52 = 0 := by omega
    have hs : n < 2^52 := (Nat.log2_lt hn).mp (by omega)
    rw [hk]
    simp only [Nat.pow_zero, Nat.mul_one]
    constructor <;> omega

theorem quantize_nat_monotone (n m : Nat) (hnm : n ≤ m) :
    quantizeNat n ≤ quantizeNat m := by
  obtain ⟨hu₁, hl₁⟩ := quantize_nat_bounds n
  obtain ⟨hu₂, hl₂⟩ := quantize_nat_bounds m
  apply quantize_normalized_monotone n 1 (n.log2-52) m 1 (m.log2-52)
    (by decide) (by decide)
  · simpa only [Nat.mul_one] using hnm
  · simpa only [Nat.mul_one] using hu₁
  · simpa only [Nat.mul_one] using hu₂
  · simpa only [Nat.mul_one] using hl₁
  · simpa only [Nat.mul_one] using hl₂

def magKey64 (x : F64) : Nat :=
  (F64.fraction x + if F64.exponentField x == 0 then 0 else 2^52) *
    2^(F64.exponentField x-1)

def key64 (x : F64) : Int :=
  if F64.signbit x then -(magKey64 x : Int) else (magKey64 x : Int)

theorem key64_rat (x : F64) (hx : F64.isfinite x = true) :
    (F64.toRat x).1 * ((2^1074 : Nat) : Int) =
      key64 x * ((F64.toRat x).2 : Int) := by
  let E := F64.toBits x / 2^52 % 2048
  let M := F64.toBits x % 2^52 + 2^52
  have he : E ≤ 2046 := by
    have ht := tb_lt x
    have hh : E ≠ 2047 := by
      simpa only [F64.isfinite, F64.exponentField, bne_iff_ne] using hx
    dsimp only [E] at *
    omega
  by_cases hz : E = 0
  · rw [toRat_subn x hz]
    change F64.toBits x / 2^52 % 2048 = 0 at hz
    simp only [key64, magKey64, F64.fraction, F64.exponentField, hz,
      beq_iff_eq, ↓reduceIte, Nat.zero_sub, Nat.pow_zero, Nat.mul_one,
      Nat.add_zero]
  have hb : (F64.exponentField x == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    exact hz
  have hk : key64 x =
      if F64.signbit x then -((M*2^(E-1) : Nat) : Int)
      else ((M*2^(E-1) : Nat) : Int) := by
    simp only [key64, magKey64, hb, Bool.false_eq_true, ↓reduceIte]
    rfl
  by_cases hs : E ≤ 1074
  · have hp : 2^(E-1)*2^(1075-E) = (2^1074 : Nat) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hp' : ((2^(E-1) : Nat) : Int) * ((2^(1075-E) : Nat) : Int) =
        ((2^1074 : Nat) : Int) := by rw [← Int.natCast_mul, hp]
    rw [toRat_norm x (by omega) hs, hk]
    change (if F64.signbit x then -(M : Int) else (M : Int)) * ((2^1074 : Nat) : Int) =
      (if F64.signbit x then -((M*2^(E-1) : Nat) : Int)
        else ((M*2^(E-1) : Nat) : Int)) * ((2^(1075-E) : Nat) : Int)
    cases F64.signbit x <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.neg_mul,
        Int.mul_assoc, hp']
  · have hp : 2^(E-1075)*2^1074 = (2^(E-1) : Nat) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hp' : ((2^(E-1075) : Nat) : Int) * ((2^1074 : Nat) : Int) =
        ((2^(E-1) : Nat) : Int) := by rw [← Int.natCast_mul, hp]
    rw [toRat_big x (by omega) he, hk]
    change ((if F64.signbit x then -(M : Int) else (M : Int)) *
        ((2^(E-1075) : Nat) : Int)) * ((2^1074 : Nat) : Int) =
      (if F64.signbit x then -((M*2^(E-1) : Nat) : Int)
        else ((M*2^(E-1) : Nat) : Int)) * 1
    cases F64.signbit x <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.neg_mul,
        Int.mul_one, Int.mul_assoc, hp']

theorem int_le_cancel_positive {a b c : Int} (hc : 0 < c) :
    a*c ≤ b*c ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    have hh := Int.mul_le_mul_of_nonneg_right (show b+1 ≤ a by omega) (Int.le_of_lt hc)
    rw [Int.add_mul, Int.one_mul] at hh
    omega
  · intro h
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc)

theorem key64_order (x y : F64)
    (hx : F64.isfinite x = true) (hy : F64.isfinite y = true) :
    (F64.toRat x).1 * ((F64.toRat y).2 : Int) ≤
      (F64.toRat y).1 * ((F64.toRat x).2 : Int) ↔ key64 x ≤ key64 y := by
  have hG : (0 : Int) < ((2^1074 : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hd : (0 : Int) <
      ((F64.toRat x).2 : Int) * ((F64.toRat y).2 : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr (toRat_den_pos x hx))
      (Int.natCast_pos.mpr (toRat_den_pos y hy))
  have he₁ : ((F64.toRat x).1 * ((F64.toRat y).2 : Int)) *
      ((2^1074 : Nat) : Int) =
      key64 x * (((F64.toRat x).2 : Int) * ((F64.toRat y).2 : Int)) := by
    rw [Int.mul_right_comm, key64_rat x hx, Int.mul_assoc]
  have he₂ : ((F64.toRat y).1 * ((F64.toRat x).2 : Int)) *
      ((2^1074 : Nat) : Int) =
      key64 y * (((F64.toRat x).2 : Int) * ((F64.toRat y).2 : Int)) := by
    rw [Int.mul_right_comm, key64_rat y hy]
    simp only [Int.mul_assoc, Int.mul_comm]
  calc
    _ ↔ ((F64.toRat x).1 * ((F64.toRat y).2 : Int)) *
          ((2^1074 : Nat) : Int) ≤
        ((F64.toRat y).1 * ((F64.toRat x).2 : Int)) *
          ((2^1074 : Nat) : Int) := (int_le_cancel_positive hG).symm
    _ ↔ key64 x * (((F64.toRat x).2 : Int) * ((F64.toRat y).2 : Int)) ≤
        key64 y * (((F64.toRat x).2 : Int) * ((F64.toRat y).2 : Int)) := by rw [he₁, he₂]
    _ ↔ key64 x ≤ key64 y := int_le_cancel_positive hd

theorem quantize_nat_pow (j : Nat) : quantizeNat (2^j) = 2^j := by
  have hd : 2^(j-52) ∣ (2^j : Nat) := Nat.pow_dvd_pow 2 (by omega)
  unfold quantizeNat quantizeKey
  rw [Nat.log2_two_pow, Nat.one_mul,
    rq_exact _ _ (Nat.two_pow_pos _) (Nat.mod_eq_zero_of_dvd hd)]
  exact Nat.div_mul_cancel hd

def quantizeSigned (t : Int) : Int :=
  if t < 0 then -(quantizeNat t.natAbs : Int) else (quantizeNat t.natAbs : Int)

theorem quantize_signed_monotone (t u : Int) (htu : t ≤ u) :
    quantizeSigned t ≤ quantizeSigned u := by
  cases t with
  | ofNat a =>
    cases u with
    | ofNat b =>
      change (a : Int) ≤ (b : Int) at htu
      have hh := quantize_nat_monotone a b (by omega)
      have hc : (quantizeNat a : Int) ≤ (quantizeNat b : Int) := by omega
      simpa only [quantizeSigned, Int.ofNat_eq_natCast, Int.natAbs_natCast,
        show ¬(a : Int) < 0 by omega, show ¬(b : Int) < 0 by omega, ↓reduceIte] using hc
    | negSucc b =>
      change (a : Int) ≤ Int.negSucc b at htu
      omega
  | negSucc a =>
    cases u with
    | ofNat b => simp [quantizeSigned] <;> omega
    | negSucc b =>
      have hh := quantize_nat_monotone (b+1) (a+1) (by omega)
      have hc : -(quantizeNat (a+1) : Int) ≤ -(quantizeNat (b+1) : Int) := by omega
      simpa [quantizeSigned] using hc

theorem key64_sub (s : Bool) (q : Nat) (hq : q < 2^52) :
    let y := F64.ofBits ((if s then 2^63 else 0)+q)
    F64.isfinite y = true ∧
      key64 y = if s then -(q : Int) else (q : Int) := by
  dsimp only
  have hf :
      F64.toBits (F64.ofBits ((if s then 2^63 else 0)+q)) / 2^52 % 2048 = 0 ∧
      F64.toBits (F64.ofBits ((if s then 2^63 else 0)+q)) % 2^52 = q ∧
      F64.signbit (F64.ofBits ((if s then 2^63 else 0)+q)) = s := by
    simp only [F64.signbit, tb_ofBits]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;>
      constructor <;> try omega
    all_goals constructor <;> try omega
    all_goals simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  constructor
  · simp only [F64.isfinite, F64.exponentField, hf.1]
    decide
  · simp only [key64, magKey64, F64.exponentField, F64.fraction,
      hf.1, hf.2.1, hf.2.2, beq_iff_eq, ↓reduceIte, Nat.zero_sub, Nat.pow_zero,
      Nat.mul_one, Nat.add_zero]

theorem key64_norm (s : Bool) (E M : Nat) (he₀ : 1 ≤ E) (he₁ : E ≤ 2046)
    (hm₀ : 2^52 ≤ M) (hm₁ : M < 2^53) :
    let y := F64.ofBits ((if s then 2^63 else 0)+E*2^52+(M-2^52))
    F64.isfinite y = true ∧
      key64 y = if s then -((M*2^(E-1) : Nat) : Int)
        else ((M*2^(E-1) : Nat) : Int) := by
  obtain ⟨hE, hF, hS, hfin⟩ := ProofMisc.norm_fields s E M he₀ he₁ hm₀ hm₁
  dsimp only
  refine ⟨hfin, ?_⟩
  have hz : ¬E = 0 := by omega
  have hM : M-2^52+2^52 = M := Nat.sub_add_cancel hm₀
  simp only [key64, magKey64, F64.exponentField, F64.fraction, hE, hF, hS,
    beq_iff_eq, hz, ↓reduceIte, hM]

theorem pk_key64 (s : Bool) (q K : Nat) (hq : q ≤ 2^53) (hK : K ≤ 1073)
    (hlo : 0 < K → 2^52 ≤ q) :
    F64.isfinite (pk s q ((K : Int)-1074)) = true ∧
      key64 (pk s q ((K : Int)-1074)) =
        if s then -((q*2^K : Nat) : Int) else ((q*2^K : Nat) : Int) := by
  by_cases hz : q = 0
  · subst q
    simpa only [pk, beq_iff_eq, ↓reduceIte, Nat.zero_mul, Nat.add_zero, F64.zero]
      using key64_sub s 0 (by decide)
  by_cases ht : q = 2^53
  · subst q
    have hp : pk s (2^53) ((K : Int)-1074) =
        F64.ofBits ((if s then 2^63 else 0)+(K+2)*2^52+((2^52 : Nat)-2^52)) := by
      unfold pk
      rw [ite_f (by decide : ¬((2^53 : Nat) == 0) = true)]
      simp only [show (2^53 : Nat) ≥ 2^53 by decide, ↓reduceIte,
        show (2^53 : Nat) / 2 = 2^52 by decide]
      have he : (K : Int)-1074+1+1075 = (K : Int)+2 := by omega
      rw [he, ite_f (by omega : ¬((K : Int)+2 ≥ 2047)),
        ite_f (by decide : ¬((2^52 : Nat) < 2^52)),
        show ((K : Int)+2).toNat = K+2 by omega, ← Nat.add_assoc]
    rw [hp]
    have hk := key64_norm s (K+2) (2^52) (by omega) (by omega) (by decide) (by decide)
    have hh : 2^52*2^(K+2-1) = (2^53 : Nat)*2^K := by
      rw [show K+2-1 = K+1 by omega, Nat.pow_succ 2 K, ← Nat.mul_assoc,
        Nat.mul_right_comm (2^52) (2^K) 2, show (2^52 : Nat)*2 = 2^53 by decide]
    simpa only [hh] using hk
  by_cases hl : 2^52 ≤ q
  · rw [pk_norm s q ((K : Int)-1074) hl (by omega) (by omega) (by omega),
      show ((K : Int)-1074+1075).toNat = K+1 by omega]
    simpa only [Nat.add_assoc, Nat.add_sub_cancel] using
      key64_norm s (K+1) q (by omega) (by omega) hl (by omega)
  · have hzero : K = 0 := by
      by_cases hh : 0 < K
      · have hb := hlo hh
        omega
      · omega
    subst K
    rw [show ((0 : Nat) : Int)-1074 = -1074 by decide, pk_sub s q (by omega) (by omega)]
    simpa only [Nat.pow_zero, Nat.mul_one] using key64_sub s q (by omega)

theorem rq_cross_eq (a b c d : Nat) (hb : 0 < b) (hd : 0 < d)
    (h : a*d = c*b) : rq a b = rq c d := by
  apply Nat.le_antisymm
  · exact rq_rational_monotone _ _ _ _ hb hd (Nat.le_of_eq h)
  · exact rq_rational_monotone _ _ _ _ hd hb (Nat.le_of_eq h.symm)

theorem roundRat_small_key (n t : Int) (j : Nat) (zs : Bool)
    (hc : n*((2^1074 : Nat) : Int) = t*((2^j : Nat) : Int))
    (ht : t.natAbs < 2^1126) :
    F64.isfinite (F64.roundRat n (2^j) zs) = true ∧
      key64 (F64.roundRat n (2^j) zs) = quantizeSigned t := by
  have hG : (0 : Int) < ((2^1074 : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hD : (0 : Int) < ((2^j : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hd₀ : ¬(2^j == 0) = true := by
    simp only [beq_iff_eq]
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  by_cases ht₀ : t = 0
  · have hn : n = 0 :=
      (Int.mul_eq_zero.mp (by simpa only [ht₀, Int.zero_mul] using hc)).resolve_right
        (by omega)
    rw [hn, ht₀, roundRat_eq, ite_f hd₀]
    change F64.isfinite (F64.zero zs) = true ∧ key64 (F64.zero zs) = quantizeSigned 0
    refine ⟨finite_zero zs, ?_⟩
    have hz : key64 (F64.zero zs) = 0 := by cases zs <;> decide
    rw [hz]
    rfl
  have hn : n ≠ 0 := by
    intro hz
    rw [hz, Int.zero_mul] at hc
    have hz' : t = 0 := (Int.mul_eq_zero.mp hc.symm).resolve_right (by omega)
    exact ht₀ hz'
  have hn₀ : ¬(n == 0) = true := by simpa only [beq_iff_eq] using hn
  have hnAbs : 0 < n.natAbs := by omega
  have htAbs : 0 < t.natAbs := by omega
  have ha : n.natAbs*2^1074 = t.natAbs*2^j := by
    have hh := congrArg Int.natAbs hc
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hh
  have hlogs := congrArg Nat.log2 ha
  rw [log2_mul_pow 1074 hnAbs, log2_mul_pow j htAbs] at hlogs
  have hL : t.natAbs.log2 ≤ 1125 := by
    have hh := (Nat.log2_lt (by omega : t.natAbs ≠ 0)).mpr ht
    omega
  let K := t.natAbs.log2-52
  have hK : K ≤ 1073 := by dsimp only [K]; omega
  have hfl : fl2 n.natAbs (2^j) = (t.natAbs.log2 : Int)-1074 := by
    have hh := fl2_pow n.natAbs 0 j hnAbs
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hh
    rw [hh]
    omega
  have hk : max (((t.natAbs.log2 : Int)-1074)-52) (-1074) = (K : Int)-1074 := by
    dsimp only [K]
    omega
  have hround : F64.roundRat n (2^j) zs =
      pk (decide (n < 0)) (rq (n.natAbs*2^(1074-K)) (2^j)) ((K : Int)-1074) := by
    rw [roundRat_eq, ite_f hd₀, ite_f hn₀, hfl, ite_f (by omega), ite_f (by omega),
      hk, ite_f (by omega),
      show (-((K : Int)-1074)).toNat = 1074-K by omega]
  have hscale : (n.natAbs*2^(1074-K))*2^K = t.natAbs*2^j := by
    rw [Nat.mul_assoc, ← Nat.pow_add, show 1074-K+K = 1074 by omega]
    exact ha
  have hq := rq_cross_eq (n.natAbs*2^(1074-K)) (2^j) t.natAbs (2^K)
    (Nat.two_pow_pos _) (Nat.two_pow_pos _) hscale
  have hs : decide (n < 0) = decide (t < 0) := by
    apply decide_eq_decide.mpr
    constructor
    · intro hh
      have hp : t*((2^j : Nat) : Int) < 0*((2^j : Nat) : Int) := by
        rw [Int.zero_mul, ← hc]
        exact Int.mul_neg_of_neg_of_pos hh hG
      exact Int.lt_of_mul_lt_mul_right hp (Int.le_of_lt hD)
    · intro hh
      have hp : n*((2^1074 : Nat) : Int) < 0*((2^1074 : Nat) : Int) := by
        rw [Int.zero_mul, hc]
        exact Int.mul_neg_of_neg_of_pos hh hD
      exact Int.lt_of_mul_lt_mul_right hp (Int.le_of_lt hG)
  have hu : rq t.natAbs (2^K) ≤ 2^53 :=
    rq_upper_bound _ _ _ (Nat.two_pow_pos _) (quantize_nat_bounds _).1
  have hl : 0 < K → 2^52 ≤ rq t.natAbs (2^K) := by
    intro hh
    exact rq_lower_bound _ _ _ (Nat.two_pow_pos _) ((quantize_nat_bounds _).2 hh)
  rw [hround, hq, hs]
  obtain ⟨hfin, hkey⟩ := pk_key64 (decide (t < 0)) (rq t.natAbs (2^K)) K hu hK hl
  refine ⟨hfin, ?_⟩
  simpa only [quantizeSigned, quantizeNat, quantizeKey, Nat.one_mul,
    decide_eq_true_eq, K] using hkey

theorem quantize_signed_abs (t : Int) :
    (quantizeSigned t).natAbs = quantizeNat t.natAbs := by
  unfold quantizeSigned
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

theorem quantize_nat_dyadic (a j : Nat) (ha : a < 2^53) :
    quantizeNat (a*2^j) = a*2^j := by
  by_cases hz : a = 0
  · subst a
    rw [Nat.zero_mul]
    rfl
  have hL : a.log2 ≤ 52 := by
    have hh := (Nat.log2_lt hz).mpr ha
    omega
  let K := (a*2^j).log2-52
  have hK : K ≤ j := by
    dsimp only [K]
    rw [log2_mul_pow j (by omega)]
    omega
  have hp : 2^j = (2^K : Nat)*2^(j-K) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hd : 2^K ∣ a*2^j :=
    ⟨a*2^(j-K), by rw [hp]; simp only [Nat.mul_left_comm]⟩
  change rq (a*2^j) (1*2^K)*2^K = a*2^j
  rw [Nat.one_mul, rq_exact _ _ (Nat.two_pow_pos _) (Nat.mod_eq_zero_of_dvd hd)]
  exact Nat.div_mul_cancel hd

theorem quantize_signed_bound (t : Int) (j : Nat) (ht : t.natAbs ≤ 2^j) :
    (quantizeSigned t).natAbs ≤ 2^j := by
  rw [quantize_signed_abs]
  calc
    _ ≤ quantizeNat (2^j) := quantize_nat_monotone _ _ ht
    _ = _ := quantize_nat_pow j

theorem add_small_key (x y : F64) (hx : F64.isfinite x = true)
    (hy : F64.isfinite y = true) (hs : (key64 x+key64 y).natAbs < 2^1126) :
    F64.isfinite (F64.add x y) = true ∧
      key64 (F64.add x y) = quantizeSigned (key64 x+key64 y) := by
  obtain ⟨u, _, hdx⟩ := ProofMisc.finite_den_pow x hx
  obtain ⟨v, _, hdy⟩ := ProofMisc.finite_den_pow y hy
  have hcross :
      ((F64.toRat x).1*((F64.toRat y).2 : Int) +
        (F64.toRat y).1*((F64.toRat x).2 : Int)) * ((2^1074 : Nat) : Int) =
      (key64 x+key64 y) * (((F64.toRat x).2*(F64.toRat y).2 : Nat) : Int) := by
    rw [Int.add_mul]
    rw [Int.mul_right_comm (F64.toRat x).1, Int.mul_right_comm (F64.toRat y).1,
      key64_rat x hx, key64_rat y hy, Int.natCast_mul, Int.add_mul]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [hdx, hdy, ← Nat.pow_add] at hcross
  rw [add_finite x y hx hy, hdx, hdy, ← Nat.pow_add]
  exact roundRat_small_key _ _ _ _ hcross hs

def quarterDownKey : Int := ((2^1072 : Nat) : Int)-((2^1021 : Nat) : Int)
def quarterUpKey : Int := ((2^1072 : Nat) : Int)+((2^1021 : Nat) : Int)

def tiesUpKey (t : Int) : Int :=
  quantizeSigned (quantizeSigned (t+quarterDownKey)+quarterUpKey)

theorem tiesUp_key_monotone (t u : Int) (htu : t ≤ u) :
    tiesUpKey t ≤ tiesUpKey u := by
  unfold tiesUpKey
  apply quantize_signed_monotone
  have hh := quantize_signed_monotone (t+quarterDownKey) (u+quarterDownKey) (by omega)
  omega

theorem tiesUp_key_small (x : F64) (hx : F64.isfinite x = true)
    (hs : (key64 x).natAbs ≤ 2^1125) :
    F64.isfinite (tiesUpSum x) = true ∧ key64 (tiesUpSum x) = tiesUpKey (key64 x) := by
  let c₁ := F64.ofBits 0x3fcffffffffffffc
  let c₂ := F64.ofBits 0x3fd0000000000002
  have hc₁ : F64.isfinite c₁ = true := by decide
  have hc₂ : F64.isfinite c₂ = true := by decide
  have hk₁ : key64 c₁ = quarterDownKey := by decide
  have hk₂ : key64 c₂ = quarterUpKey := by decide
  have hs₁ : (key64 x+key64 c₁).natAbs ≤ 3*2^1124 := by
    rw [hk₁]
    dsimp only [quarterDownKey]
    omega
  have hlt₁ : (key64 x+key64 c₁).natAbs < 2^1126 := by omega
  obtain ⟨hfin₁, hkey₁⟩ := add_small_key x c₁ hx hc₁ hlt₁
  have hb₁ : (key64 (F64.add x c₁)).natAbs ≤ 3*2^1124 := by
    rw [hkey₁, quantize_signed_abs]
    calc
      _ ≤ quantizeNat (3*2^1124) := quantize_nat_monotone _ _ hs₁
      _ = _ := quantize_nat_dyadic 3 1124 (by decide)
  have hs₂ : (key64 (F64.add x c₁)+key64 c₂).natAbs < 2^1126 := by
    rw [hk₂]
    dsimp only [quarterUpKey]
    omega
  obtain ⟨hfin₂, hkey₂⟩ := add_small_key (F64.add x c₁) c₂ hfin₁ hc₂ hs₂
  change F64.isfinite (F64.add (F64.add x c₁) c₂) = true ∧
    key64 (F64.add (F64.add x c₁) c₂) = tiesUpKey (key64 x)
  refine ⟨hfin₂, ?_⟩
  rw [hkey₂, hkey₁, hk₁, hk₂]
  rfl

theorem int_cross_div (n t d G : Int) (hd : 0 < d) (hG : 0 < G)
    (h : n*G = t*d) : n/d = t/G := by
  calc
    _ = (n*G)/(d*G) := (Int.mul_ediv_mul_of_pos_left n d hG).symm
    _ = (t*d)/(G*d) := by rw [h, Int.mul_comm d G]
    _ = _ := Int.mul_ediv_mul_of_pos_left t G hd

theorem key64_floor (x : F64) (hx : F64.isfinite x = true) :
    (F64.toRat x).1 / ((F64.toRat x).2 : Int) =
      key64 x / ((2^1074 : Nat) : Int) :=
  int_cross_div _ _ _ _ (Int.natCast_pos.mpr (toRat_den_pos x hx))
    (Int.natCast_pos.mpr (Nat.two_pow_pos _)) (key64_rat x hx)

theorem exactRound_tiesUp_key (x : F64) (hx : F64.isfinite x = true) :
    exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp =
      (2*key64 x+((2^1074 : Nat) : Int))/(2*((2^1074 : Nat) : Int)) := by
  have hd : (0 : Int) < ((F64.toRat x).2 : Int) :=
    Int.natCast_pos.mpr (toRat_den_pos x hx)
  have hG : (0 : Int) < ((2^1074 : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hh :
      (2*(F64.toRat x).1+((F64.toRat x).2 : Int))*((2^1074 : Nat) : Int) =
      (2*key64 x+((2^1074 : Nat) : Int))*((F64.toRat x).2 : Int) := by
    rw [Int.add_mul, Int.mul_assoc, key64_rat x hx, Int.add_mul]
    simp only [Int.mul_comm, Int.mul_left_comm]
  have hc :
      (2*(F64.toRat x).1+((F64.toRat x).2 : Int))*(2*((2^1074 : Nat) : Int)) =
      (2*key64 x+((2^1074 : Nat) : Int))*(2*((F64.toRat x).2 : Int)) := by
    have hm := congrArg (fun z : Int => z*2) hh
    simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hm
  rw [exactRound_tiesUp_floor _ _ (toRat_den_pos x hx)]
  exact int_cross_div _ _ _ _ (by omega) (by omega) hc

theorem key64_abs (x : F64) : (key64 x).natAbs = magKey64 x := by
  unfold key64
  cases F64.signbit x <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Int.natAbs_neg, Int.natAbs_natCast]

theorem magKey64_small_bound (x : F64)
    (he : F64.toBits x / 2^52 % 2048 ≤ 1021) :
    magKey64 x ≤ (2^53-1)*2^1020 := by
  have hf : F64.toBits x % 2^52 < 2^52 := Nat.mod_lt _ (by decide)
  unfold magKey64
  by_cases hz : F64.exponentField x = 0
  · simp only [hz, beq_iff_eq, ↓reduceIte, Nat.zero_sub, Nat.pow_zero, Nat.mul_one,
      Nat.add_zero, F64.fraction]
    omega
  · have hp : 2^(F64.exponentField x-1) ≤ (2^1020 : Nat) :=
      Nat.pow_le_pow_right (by decide) (by change F64.toBits x / 2^52 % 2048-1 ≤ 1020; omega)
    simp only [beq_iff_eq, hz, ↓reduceIte, F64.fraction]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hp)

theorem tiesUp_key_under_half :
    tiesUpKey (-((2^1073 : Nat) : Int)) = 0 ∧
      tiesUpKey (((2^53-1)*2^1020 : Nat) : Int) =
        ((2^1074 : Nat) : Int)-((2^1021 : Nat) : Int) := by decide

theorem tiesUp_below_half_exact (x : F64) (hx : F64.isfinite x = true)
    (he : F64.toBits x / 2^52 % 2048 ≤ 1021) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
        (F64.toRat (roundF x .NearestTiesUp)).1 =
          exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
            ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  have hm := magKey64_small_bound x he
  have ha : (key64 x).natAbs ≤ (2^53-1)*2^1020 := by rwa [key64_abs]
  obtain ⟨hfin, hkey⟩ := tiesUp_key_small x hx (by omega)
  have hlo := tiesUp_key_monotone (-((2^1073 : Nat) : Int)) (key64 x) (by omega)
  have hhi := tiesUp_key_monotone (key64 x) (((2^53-1)*2^1020 : Nat) : Int) (by omega)
  rw [tiesUp_key_under_half.1] at hlo
  rw [tiesUp_key_under_half.2] at hhi
  have hfloor : (F64.toRat (tiesUpSum x)).1 /
      ((F64.toRat (tiesUpSum x)).2 : Int) = 0 := by
    rw [key64_floor _ hfin, hkey]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hexact : exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp = 0 := by
    rw [exactRound_tiesUp_key x hx]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  exact tiesUp_exact_of_sum_floor x hx hfin (by rw [hfloor, hexact])

theorem magKey64_eq (x : F64) :
    magKey64 x = KeyOrder.magKey Promotion.double (F64.toBits x % 2^63) := by
  have hf : (F64.toBits x % 2^63) % 2^52 = F64.toBits x % 2^52 := by omega
  have he : (F64.toBits x % 2^63) / 2^52 = F64.toBits x / 2^52 % 2048 := by omega
  change (F64.toBits x % 2^52 +
      if F64.toBits x / 2^52 % 2048 == 0 then 0 else 2^52) *
      2^(F64.toBits x / 2^52 % 2048-1) =
    ((F64.toBits x % 2^63) % 2^52 +
      if (F64.toBits x % 2^63) / 2^52 = 0 then 0 else 2^52) *
      2^((F64.toBits x % 2^63) / 2^52-1)
  rw [hf, he]
  simp only [beq_iff_eq]

def code64 (x : F64) : Int :=
  if F64.signbit x then -((F64.toBits x % 2^63 : Nat) : Int)
  else ((F64.toBits x % 2^63 : Nat) : Int)

theorem key64_code_order (x y : F64) : key64 x ≤ key64 y ↔ code64 x ≤ code64 y := by
  unfold key64 code64
  rw [magKey64_eq x, magKey64_eq y]
  generalize F64.toBits x % 2^63 = a
  generalize F64.toBits y % 2^63 = b
  generalize F64.signbit x = s
  generalize F64.signbit y = t
  have pa := KeyOrder.magKey_cases Promotion.double a
  have pb := KeyOrder.magKey_cases Promotion.double b
  rcases Nat.lt_trichotomy a b with h | h | h
  · have hh := KeyOrder.magKey_strictMono Promotion.double h
    cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · subst b
    cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · have hh := KeyOrder.magKey_strictMono Promotion.double h
    cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem key64_gap_of_code (H P x : F64) (hp : code64 P = code64 H-1)
    (hx : key64 x < key64 H) : key64 x ≤ key64 P := by
  have hh : code64 x < code64 H := by
    by_cases hc : code64 H ≤ code64 x
    · have hb := (key64_code_order H x).mpr hc
      omega
    · omega
  exact (key64_code_order x P).mpr (by omega)

theorem code64_norm (s : Bool) (E M : Nat) (he₀ : 1 ≤ E) (he₁ : E ≤ 2046)
    (hm₀ : 2^52 ≤ M) (hm₁ : M < 2^53) :
    code64 (F64.ofBits ((if s then 2^63 else 0)+E*2^52+(M-2^52))) =
      if s then -((E*2^52+(M-2^52) : Nat) : Int)
        else ((E*2^52+(M-2^52) : Nat) : Int) := by
  have hS := (ProofMisc.norm_fields s E M he₀ he₁ hm₀ hm₁).2.2.1
  have hbits :
      F64.toBits (F64.ofBits ((if s then 2^63 else 0)+E*2^52+(M-2^52))) % 2^63 =
        E*2^52+(M-2^52) := by
    rw [tb_ofBits]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  simp only [code64, hS, hbits]

theorem normal_key_gap (s : Bool) (E M : Nat) (he₀ : 1 ≤ E) (he₁ : E ≤ 2046)
    (hm₀ : 2^52 < M) (hm₁ : M+1 < 2^53) (x : F64)
    (hx : key64 x <
      (if s then -((M*2^(E-1) : Nat) : Int) else ((M*2^(E-1) : Nat) : Int))) :
    key64 x ≤
      (if s then -((M*2^(E-1) : Nat) : Int) else ((M*2^(E-1) : Nat) : Int)) -
        ((2^(E-1) : Nat) : Int) := by
  let N := if s then M+1 else M-1
  let H := F64.ofBits ((if s then 2^63 else 0)+E*2^52+(M-2^52))
  let P := F64.ofBits ((if s then 2^63 else 0)+E*2^52+(N-2^52))
  have hn₀ : 2^52 ≤ N := by cases s <;> simp only [N, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hn₁ : N < 2^53 := by cases s <;> simp only [N, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hH := (key64_norm s E M he₀ he₁ (by omega) (by omega)).2
  have hP := (key64_norm s E N he₀ he₁ hn₀ hn₁).2
  have hCH := code64_norm s E M he₀ he₁ (by omega) (by omega)
  have hCP := code64_norm s E N he₀ he₁ hn₀ hn₁
  have hc : code64 P = code64 H-1 := by
    rw [hCP, hCH]
    cases s <;> simp only [N, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hpkey : key64 P =
      (if s then -((M*2^(E-1) : Nat) : Int) else ((M*2^(E-1) : Nat) : Int)) -
        ((2^(E-1) : Nat) : Int) := by
    rw [hP]
    cases s <;> simp only [N, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul,
      Int.natCast_add, Int.natCast_sub (by omega : 1 ≤ M), Int.add_mul, Int.sub_mul,
      Int.neg_add]
    all_goals omega
  have hh : key64 x < key64 H := by rw [hH]; exact hx
  have hg := key64_gap_of_code H P x hc hh
  rwa [hpkey] at hg

theorem quantize_signed_ofNat (n : Nat) :
    quantizeSigned (n : Int) = (quantizeNat n : Int) := by
  unfold quantizeSigned
  rw [ite_f (by omega : ¬(n : Int) < 0), Int.natAbs_natCast]

theorem quantize_signed_neg (t : Int) :
    quantizeSigned (-t) = -quantizeSigned t := by
  by_cases hz : t = 0
  · subst t
    rfl
  by_cases hn : t < 0
  · simp only [quantizeSigned, hn, show ¬ -t < 0 by omega, ↓reduceIte,
      Int.natAbs_neg, Int.neg_neg]
  · simp only [quantizeSigned, hn, show -t < 0 by omega, ↓reduceIte,
      Int.natAbs_neg]

theorem quantize_signed_int_dyadic (z : Int) (j : Nat) (hz : z.natAbs < 2^53) :
    quantizeSigned (z*((2^j : Nat) : Int)) = z*((2^j : Nat) : Int) := by
  cases z with
  | ofNat a =>
    change a < 2^53 at hz
    change quantizeSigned ((a : Int)*((2^j : Nat) : Int)) = (a : Int)*((2^j : Nat) : Int)
    rw [← Int.natCast_mul, quantize_signed_ofNat, quantize_nat_dyadic a j hz]
  | negSucc a =>
    have he : Int.negSucc a = -((a+1 : Nat) : Int) := by omega
    rw [he] at hz ⊢
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hz
    rw [Int.neg_mul, quantize_signed_neg, ← Int.natCast_mul, quantize_signed_ofNat,
      quantize_nat_dyadic (a+1) j hz]

theorem quantize_nat_near_plus (q K r : Nat) (hq₀ : 2^52 ≤ q) (hq₁ : q < 2^53)
    (hr : 2*r < 2^K) : quantizeNat (q*2^K+r) = q*2^K := by
  have hp₀ : (2^52 : Nat)*2^K = 2^(K+52) := by
    rw [← Nat.pow_add, Nat.add_comm]
  have hp₁ : (2^53 : Nat)*2^K = 2^(K+52+1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hl := Nat.mul_le_mul_right (2^K) hq₀
  have hu := Nat.mul_le_mul_right (2^K) (show q+1 ≤ 2^53 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hu
  have hlog : (q*2^K+r).log2 = K+52 := log2_of_interval _ _
    (by rw [← hp₀]; omega) (by rw [← hp₁]; omega)
  unfold quantizeNat quantizeKey
  rw [hlog, show K+52-52 = K by omega, Nat.one_mul,
    rq_near_upper q (2^K) r (Nat.two_pow_pos _) hr]

theorem quantize_nat_near_minus (q K r : Nat) (hq₀ : 2^52 < q) (hq₁ : q ≤ 2^53)
    (hr₀ : 0 < r) (hr : 2*r < 2^K) : quantizeNat (q*2^K-r) = q*2^K := by
  have hp₀ : (2^52 : Nat)*2^K = 2^(K+52) := by
    rw [← Nat.pow_add, Nat.add_comm]
  have hp₁ : (2^53 : Nat)*2^K = 2^(K+52+1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hl := Nat.mul_le_mul_right (2^K) (show 2^52+1 ≤ q by omega)
  rw [Nat.add_mul, Nat.one_mul] at hl
  have hu := Nat.mul_le_mul_right (2^K) hq₁
  have hlog : (q*2^K-r).log2 = K+52 := log2_of_interval _ _
    (by rw [← hp₀]; omega) (by rw [← hp₁]; omega)
  unfold quantizeNat quantizeKey
  rw [hlog, show K+52-52 = K by omega, Nat.one_mul,
    rq_near_lower q (2^K) r (by omega) (Nat.two_pow_pos _) hr]

theorem quantize_epsilon_plus (q K : Nat) (hq₀ : 2^52 ≤ q) (hq₁ : q < 2^53)
    (hr : 2*(2^1021 : Nat) < 2^K) :
    quantizeSigned (((q*2^K : Nat) : Int)+((2^1021 : Nat) : Int)) =
      ((q*2^K : Nat) : Int) := by
  rw [← Int.natCast_add, quantize_signed_ofNat, quantize_nat_near_plus q K _ hq₀ hq₁ hr]

theorem quantize_epsilon_minus (q K : Nat) (hq₀ : 2^52 < q) (hq₁ : q ≤ 2^53)
    (hr : 2*(2^1021 : Nat) < 2^K) :
    quantizeSigned (((q*2^K : Nat) : Int)-((2^1021 : Nat) : Int)) =
      ((q*2^K : Nat) : Int) := by
  have hh := Nat.mul_le_mul_right (2^K) (show 1 ≤ q by omega)
  simp only [Nat.one_mul] at hh
  have hb : 2^1021 ≤ q*2^K := by omega
  rw [← Int.natCast_sub hb, quantize_signed_ofNat,
    quantize_nat_near_minus q K _ hq₀ hq₁ (Nat.two_pow_pos _) hr]

def HalfBoundary (h : Int) : Prop :=
  ∃ g : Nat, 0 < g ∧
    (∀ x : F64, key64 x < h → key64 x ≤ h-(g : Int)) ∧
    h+((2^1073 : Nat) : Int) ≤ tiesUpKey h ∧
    tiesUpKey (h-(g : Int)) < h+((2^1073 : Nat) : Int)

theorem half_boundary_bits (h : Int) (g b p : Nat) (hg : 0 < g)
    (hH : key64 (F64.ofBits b) = h) (hP : key64 (F64.ofBits p) = h-(g : Int))
    (hc : code64 (F64.ofBits p) = code64 (F64.ofBits b)-1)
    (hlo : h+((2^1073 : Nat) : Int) ≤ tiesUpKey h)
    (hhi : tiesUpKey (h-(g : Int)) < h+((2^1073 : Nat) : Int)) :
    HalfBoundary h := by
  refine ⟨g, hg, ?_, hlo, hhi⟩
  intro x hx
  have hh : key64 x < key64 (F64.ofBits b) := by rwa [hH]
  have hp := key64_gap_of_code (F64.ofBits b) (F64.ofBits p) x hc hh
  rwa [hP] at hp

theorem half_boundary_small (s : Bool) (q : Nat)
    (hq : q = 1 ∨ q = 3 ∨ q = 2^52+1) :
    HalfBoundary (if s then -((q*2^1073 : Nat) : Int) else ((q*2^1073 : Nat) : Int)) := by
  rcases hq with h | h | h <;> subst q <;> cases s
  · apply half_boundary_bits _ (2^1020) 0x3fe0000000000000 0x3fdfffffffffffff <;> decide
  · apply half_boundary_bits _ (2^1021) 0xbfe0000000000000 0xbfe0000000000001 <;> decide
  · apply half_boundary_bits _ (2^1022) 0x3ff8000000000000 0x3ff7ffffffffffff <;> decide
  · apply half_boundary_bits _ (2^1022) 0xbff8000000000000 0xbff8000000000001 <;> decide
  · apply half_boundary_bits _ (2^1073) 0x4320000000000001 0x4320000000000000 <;> decide
  · apply half_boundary_bits _ (2^1073) 0xc320000000000001 0xc320000000000002 <;> decide

theorem quantize_epsilon_near (z : Int) (K : Nat) (hz₀ : 2^52 < z.natAbs)
    (hz₁ : z.natAbs < 2^53) (hr : 2*(2^1021 : Nat) < 2^K) :
    quantizeSigned (z*((2^K : Nat) : Int)+((2^1021 : Nat) : Int)) =
      z*((2^K : Nat) : Int) ∧
    quantizeSigned (z*((2^K : Nat) : Int)-((2^1021 : Nat) : Int)) =
      z*((2^K : Nat) : Int) := by
  cases z with
  | ofNat a =>
    change 2^52 < a at hz₀
    change a < 2^53 at hz₁
    constructor
    · simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using
        quantize_epsilon_plus a K (by omega) hz₁ hr
    · simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using
        quantize_epsilon_minus a K hz₀ (by omega) hr
  | negSucc a =>
    have he : Int.negSucc a = -((a+1 : Nat) : Int) := by omega
    rw [he] at hz₀ hz₁ ⊢
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hz₀ hz₁
    constructor
    · calc
        _ = quantizeSigned (-(((a+1)*2^K : Nat) : Int)+((2^1021 : Nat) : Int)) := by
          rw [Int.natCast_mul, Int.neg_mul]
        _ = quantizeSigned (-((((a+1)*2^K : Nat) : Int)-((2^1021 : Nat) : Int))) := by
          congr 1
          omega
        _ = -quantizeSigned ((((a+1)*2^K : Nat) : Int)-((2^1021 : Nat) : Int)) :=
          quantize_signed_neg _
        _ = -(((a+1)*2^K : Nat) : Int) := by
          rw [quantize_epsilon_minus _ _ hz₀ (by omega) hr]
        _ = _ := by rw [Int.natCast_mul, Int.neg_mul]
    · calc
        _ = quantizeSigned (-(((a+1)*2^K : Nat) : Int)-((2^1021 : Nat) : Int)) := by
          rw [Int.natCast_mul, Int.neg_mul]
        _ = quantizeSigned (-((((a+1)*2^K : Nat) : Int)+((2^1021 : Nat) : Int))) := by
          congr 1
          omega
        _ = -quantizeSigned ((((a+1)*2^K : Nat) : Int)+((2^1021 : Nat) : Int)) :=
          quantize_signed_neg _
        _ = -(((a+1)*2^K : Nat) : Int) := by
          rw [quantize_epsilon_plus _ _ (by omega) hz₁ hr]
        _ = _ := by rw [Int.natCast_mul, Int.neg_mul]

theorem tiesUp_grid_boundary (z : Int) (a K : Nat)
    (hC : a*2^K = 2^1072) (hr : 2*(2^1021 : Nat) < 2^K)
    (h₁ : 2^52 < (z+(a : Int)).natAbs ∧ (z+(a : Int)).natAbs < 2^53)
    (h₂ : 2^52 < (z+(a : Int)-1).natAbs ∧ (z+(a : Int)-1).natAbs < 2^53)
    (h₃ : 2^52 < (z+2*(a : Int)-1).natAbs ∧ (z+2*(a : Int)-1).natAbs < 2^53)
    (hf : quantizeSigned (z*((2^K : Nat) : Int)+((2^1073 : Nat) : Int)) =
      z*((2^K : Nat) : Int)+((2^1073 : Nat) : Int)) :
    z*((2^K : Nat) : Int)+((2^1073 : Nat) : Int) ≤
        tiesUpKey (z*((2^K : Nat) : Int)) ∧
      tiesUpKey (z*((2^K : Nat) : Int)-((2^K : Nat) : Int)) =
        z*((2^K : Nat) : Int)+((2^1073 : Nat) : Int)-((2^K : Nat) : Int) := by
  let g := ((2^K : Nat) : Int)
  let ε := ((2^1021 : Nat) : Int)
  have hc : (a : Int)*g = ((2^1072 : Nat) : Int) := by
    dsimp only [g]
    rw [← Int.natCast_mul, hC]
  have harg₁ : z*g+quarterDownKey = (z+(a : Int))*g-ε := by
    simp only [quarterDownKey, Int.add_mul, hc]
    omega
  have harg₂ : z*g-g+quarterDownKey = (z+(a : Int)-1)*g-ε := by
    simp only [quarterDownKey, Int.sub_mul, Int.add_mul, Int.one_mul, hc]
    omega
  have harg₃ : (z+(a : Int))*g+quarterUpKey =
      z*g+((2^1073 : Nat) : Int)+ε := by
    simp only [quarterUpKey, Int.add_mul, hc]
    omega
  have harg₄ : (z+(a : Int)-1)*g+quarterUpKey = (z+2*(a : Int)-1)*g+ε := by
    simp only [quarterUpKey, Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_assoc, hc]
    omega
  have hvalue : (z+2*(a : Int)-1)*g =
      z*g+((2^1073 : Nat) : Int)-g := by
    simp only [Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_assoc, hc]
    omega
  constructor
  · change z*g+((2^1073 : Nat) : Int) ≤ tiesUpKey (z*g)
    unfold tiesUpKey
    rw [harg₁, (quantize_epsilon_near _ _ h₁.1 h₁.2 hr).2, harg₃]
    have hh := quantize_signed_monotone (z*g+((2^1073 : Nat) : Int))
      (z*g+((2^1073 : Nat) : Int)+ε) (by dsimp only [ε]; omega)
    rwa [hf] at hh
  · change tiesUpKey (z*g-g) = z*g+((2^1073 : Nat) : Int)-g
    unfold tiesUpKey
    rw [harg₂, (quantize_epsilon_near _ _ h₂.1 h₂.2 hr).2, harg₄,
      (quantize_epsilon_near _ _ h₃.1 h₃.2 hr).1, hvalue]

theorem half_boundary_normal (s : Bool) (q : Nat) (hq₀ : 5 ≤ q) (hq₁ : q < 2^52)
    (hqOdd : q%2 = 1) :
    HalfBoundary (if s then -((q*2^1073 : Nat) : Int) else ((q*2^1073 : Nat) : Int)) := by
  let L := q.log2
  have hL₀ : 2 ≤ L := by
    by_cases hh : q.log2 < 2
    · have hb := (Nat.log2_lt (by omega : q ≠ 0)).mp hh
      omega
    · exact Nat.le_of_not_gt hh
  have hL₁ : L ≤ 51 := by
    have hh := (Nat.log2_lt (by omega : q ≠ 0)).mpr hq₁
    omega
  let P := 2^L
  let a := 2^(51-L)
  let K := L+1021
  let M := q*(2*a)
  let z := if s then -(M : Int) else (M : Int)
  let H := if s then -((q*2^1073 : Nat) : Int) else ((q*2^1073 : Nat) : Int)
  have ha : 0 < a := Nat.two_pow_pos _
  have hK : 1023 ≤ K ∧ K ≤ 1072 := by dsimp only [K]; omega
  have hP₀ : P ≤ q := Nat.log2_self_le (by omega)
  have hP₁ : q < P*2 := by
    have hh : q < 2^(L+1) := Nat.lt_log2_self
    rwa [Nat.pow_succ 2 L] at hh
  have hPtwo : P = 2^(L-1)*2 := by
    dsimp only [P]
    rw [← Nat.pow_succ 2 (L-1)]
    congr 1
    omega
  have hPparity : P%2 = 0 := by rw [hPtwo]; omega
  have hqLow : P+1 ≤ q := by omega
  have hqHigh : q+1 ≤ 2*P := by omega
  have haPow : 2*a = 2^(52-L) := by
    dsimp only [a]
    rw [show 52-L = (51-L)+1 by omega, Nat.pow_succ 2 (51-L),
      Nat.mul_comm 2 (2^(51-L))]
  have hPscale : P*(2*a) = 2^52 := by
    dsimp only [P]
    rw [haPow, ← Nat.pow_add]
    congr 1
    omega
  have hPscale₂ : (2*P)*(2*a) = 2^53 := by
    rw [Nat.mul_assoc, hPscale] <;> decide
  have hM₀ : 2^52+2*a ≤ M := by
    have hh := Nat.mul_le_mul_right (2*a) hqLow
    rwa [Nat.add_mul, Nat.one_mul, hPscale] at hh
  have hM₁ : M+2*a ≤ 2^53 := by
    have hh := Nat.mul_le_mul_right (2*a) hqHigh
    rwa [Nat.add_mul, Nat.one_mul, hPscale₂] at hh
  have hC : a*2^K = 2^1072 := by
    dsimp only [a, K]
    rw [← Nat.pow_add]
    congr 1
    omega
  have htwoC : (2*a)*2^K = 2^1073 := by
    rw [Nat.mul_assoc, hC] <;> decide
  have hMg : M*2^K = q*2^1073 := by
    dsimp only [M]
    rw [Nat.mul_assoc, htwoC]
  have hr : 2*(2^1021 : Nat) < 2^K := by
    have hh : (2^1023 : Nat) ≤ 2^K := Nat.pow_le_pow_right (by decide) hK.1
    omega
  have hz : z*((2^K : Nat) : Int) = H := by
    cases s <;> simp only [z, H, Bool.false_eq_true, ↓reduceIte, Int.neg_mul,
      ← Int.natCast_mul, hMg]
  let n : Int := if s then -((q/2 : Nat) : Int) else ((q/2+1 : Nat) : Int)
  have hqDiv := Nat.div_add_mod q 2
  have hn : n.natAbs < 2^53 := by
    cases s <;> simp only [n, Bool.false_eq_true, ↓reduceIte,
      Int.natAbs_neg, Int.natAbs_natCast] <;> omega
  have hN : H+((2^1073 : Nat) : Int) = n*((2^1074 : Nat) : Int) := by
    cases s <;> simp only [H, n, Bool.false_eq_true, ↓reduceIte,
      Int.natCast_mul, Int.natCast_add] <;> omega
  have hf : quantizeSigned (z*((2^K : Nat) : Int)+((2^1073 : Nat) : Int)) =
      z*((2^K : Nat) : Int)+((2^1073 : Nat) : Int) := by
    rw [hz, hN]
    exact quantize_signed_int_dyadic n 1074 hn
  have h₁ : 2^52 < (z+(a : Int)).natAbs ∧ (z+(a : Int)).natAbs < 2^53 := by
    cases s <;> simp only [z, Bool.false_eq_true, ↓reduceIte] <;> omega
  have h₂ : 2^52 < (z+(a : Int)-1).natAbs ∧ (z+(a : Int)-1).natAbs < 2^53 := by
    cases s <;> simp only [z, Bool.false_eq_true, ↓reduceIte] <;> omega
  have h₃ : 2^52 < (z+2*(a : Int)-1).natAbs ∧ (z+2*(a : Int)-1).natAbs < 2^53 := by
    cases s <;> simp only [z, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hb := tiesUp_grid_boundary z a K hC hr h₁ h₂ h₃ hf
  rw [hz] at hb
  refine ⟨2^K, Nat.two_pow_pos _, ?_, hb.1, ?_⟩
  · intro x hx
    have heq :
        (if s then -((M*2^(K+1-1) : Nat) : Int) else ((M*2^(K+1-1) : Nat) : Int)) = H := by
      rw [Nat.add_sub_cancel]
      cases s <;> simp only [H, Bool.false_eq_true, ↓reduceIte, hMg]
    have hh := normal_key_gap s (K+1) M (by omega) (by omega) (by omega) (by omega)
      x (by rwa [heq])
    rwa [heq, Nat.add_sub_cancel] at hh
  · rw [hb.2]
    have hh : (0 : Int) < ((2^K : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
    omega

theorem half_boundary_all (s : Bool) (q : Nat) (hq₀ : 0 < q) (hq₁ : q ≤ 2^52+1)
    (hqOdd : q%2 = 1) :
    HalfBoundary (if s then -((q*2^1073 : Nat) : Int) else ((q*2^1073 : Nat) : Int)) := by
  by_cases hs : q = 1 ∨ q = 3 ∨ q = 2^52+1
  · exact half_boundary_small s q hs
  · exact half_boundary_normal s q (by omega) (by omega) hqOdd

theorem half_boundary_odd (k : Int) (hk : k.natAbs ≤ 2^52+1) (ho : k%2 = 1) :
    HalfBoundary (k*((2^1073 : Nat) : Int)) := by
  cases k with
  | ofNat a =>
    change a ≤ 2^52+1 at hk
    change (a : Int)%2 = 1 at ho
    have hh := half_boundary_all false a (by omega) hk (by omega)
    simpa only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.ofNat_eq_natCast] using hh
  | negSucc a =>
    have he : Int.negSucc a = -((a+1 : Nat) : Int) := by omega
    rw [he] at hk ho ⊢
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hk
    have hh := half_boundary_all true (a+1) (by omega) hk (by omega)
    simpa only [↓reduceIte, Int.natCast_mul, Int.neg_mul] using hh

theorem tiesUp_small_floor (x : F64) (hx : F64.isfinite x = true)
    (hs : (key64 x).natAbs < 2^1125) :
    F64.isfinite (tiesUpSum x) = true ∧
      (F64.toRat (tiesUpSum x)).1 / ((F64.toRat (tiesUpSum x)).2 : Int) =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp := by
  obtain ⟨hfin, hkey⟩ := tiesUp_key_small x hx (Nat.le_of_lt hs)
  refine ⟨hfin, ?_⟩
  rw [key64_floor _ hfin, hkey, exactRound_tiesUp_key x hx]
  let t := key64 x
  let G := ((2^1074 : Nat) : Int)
  let R := ((2^1073 : Nat) : Int)
  let N := (2*t+G)/(2*G)
  have hG : 0 < G := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hN : N*(2*G) ≤ 2*t+G ∧ 2*t+G < N*(2*G)+2*G :=
    (Int.ediv_eq_iff_of_pos (by omega : 0 < 2*G)).mp rfl
  have hnb : -((2^51 : Nat) : Int) ≤ N ∧ N ≤ ((2^51 : Nat) : Int) := by
    dsimp only [t, G] at *
    omega
  have hl : (2*N-1)*R ≤ t := by dsimp only [G, R] at *; omega
  have hu : t < (2*N+1)*R := by dsimp only [G, R] at *; omega
  have hbl := half_boundary_odd (2*N-1) (by omega) (by omega)
  have hbu := half_boundary_odd (2*N+1) (by omega) (by omega)
  obtain ⟨_, _, _, hlow, _⟩ := hbl
  obtain ⟨g, hg, hgap, _, hhigh⟩ := hbu
  have hlow' := tiesUp_key_monotone ((2*N-1)*R) t hl
  have hgap' : t ≤ (2*N+1)*R-(g : Int) := hgap x hu
  have hhigh' := tiesUp_key_monotone t ((2*N+1)*R-(g : Int)) hgap'
  change tiesUpKey t/G = N
  apply (Int.ediv_eq_iff_of_pos hG).mpr
  dsimp only [G, R] at *
  constructor <;> omega

theorem key64_under_2pow51 (x : F64) (he : F64.toBits x / 2^52 % 2048 ≤ 1073) :
    (key64 x).natAbs < 2^1125 := by
  rw [key64_abs]
  have hf : F64.toBits x % 2^52 < 2^52 := Nat.mod_lt _ (by decide)
  unfold magKey64
  by_cases hz : F64.exponentField x = 0
  · simp only [hz, beq_iff_eq, ↓reduceIte, Nat.zero_sub, Nat.pow_zero, Nat.mul_one,
      Nat.add_zero, F64.fraction]
    omega
  · have hp : 2^(F64.exponentField x-1) ≤ (2^1072 : Nat) :=
      Nat.pow_le_pow_right (by decide) (by change F64.toBits x / 2^52 % 2048-1 ≤ 1072; omega)
    simp only [beq_iff_eq, hz, ↓reduceIte, F64.fraction]
    calc
      _ < (2^53 : Nat)*2^(F64.exponentField x-1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ ≤ 2^53*2^1072 := Nat.mul_le_mul_left _ hp
      _ = _ := by rw [← Nat.pow_add]

end ProofRound

theorem roundModesExact_proven : ∀ (x : F64) (m : Mode), F64.isfinite x = true →
  F64.isfinite (roundF x m) = true ∧ F64.signbit (roundF x m) = F64.signbit x ∧
  (F64.toRat (roundF x m)).1 = exactRound (F64.toRat x).1 (F64.toRat x).2 m * ((F64.toRat (roundF x m)).2 : Int) := by
  intro x m hx
  by_cases hm : m = .NearestTiesUp
  · subst m
    by_cases he : 1074 ≤ F64.toBits x / 2^52 % 2048
    · exact ProofRound.tiesUp_top_exact x hx he
    · obtain ⟨hfin, hfloor⟩ := ProofRound.tiesUp_small_floor x hx
        (ProofRound.key64_under_2pow51 x (by omega))
      exact ProofRound.tiesUp_exact_of_sum_floor x hx hfin hfloor
  · exact ProofRound.roundF_exact_except_tiesUp x m hm hx



end JuliaLean.Derived.Topic10.Group1.Scalar

end
