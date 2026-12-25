import JuliaLean.Proofs.base.complex.foundations

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

/-! ## Binary64 bit-level lemmas -/

theorem neg_neg_f64 (x : F64) : F64.neg (F64.neg x) = x := by
  have hx : x.toNat < 2^64 := x.isLt
  by_cases h : x.toNat ≥ 2^63
  · have h1 : F64.neg x = BitVec.ofNat 64 (x.toNat - 2^63) := by
      simp [F64.neg, F64.signbit, F64.toBits, F64.ofBits, h]
    have h2 : ¬ ((BitVec.ofNat 64 (x.toNat - 2^63)).toNat ≥ 2^63) := by
      rw [BitVec.toNat_ofNat]; omega
    rw [h1]
    simp only [F64.neg, F64.signbit, F64.toBits, F64.ofBits, h2, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · have h1 : F64.neg x = BitVec.ofNat 64 (x.toNat + 2^63) := by
      simp [F64.neg, F64.signbit, F64.toBits, F64.ofBits, h]
    have h2 : (BitVec.ofNat 64 (x.toNat + 2^63)).toNat ≥ 2^63 := by
      rw [BitVec.toNat_ofNat]; omega
    rw [h1]
    simp only [F64.neg, F64.signbit, F64.toBits, F64.ofBits, h2, decide_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem abs_neg_f64 (x : F64) : F64.abs (F64.neg x) = F64.abs x := by
  have hx : x.toNat < 2^64 := x.isLt
  unfold F64.abs F64.neg F64.signbit F64.toBits F64.ofBits
  apply BitVec.eq_of_toNat_eq
  by_cases h : x.toNat ≥ 2^63
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]; omega

theorem exponentField_neg (x : F64) : F64.exponentField (F64.neg x) = F64.exponentField x := by
  have hx : x.toNat < 2^64 := x.isLt
  unfold F64.exponentField F64.neg F64.signbit F64.toBits F64.ofBits
  by_cases h : x.toNat ≥ 2^63
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]; omega

theorem fraction_neg (x : F64) : F64.fraction (F64.neg x) = F64.fraction x := by
  have hx : x.toNat < 2^64 := x.isLt
  unfold F64.fraction F64.neg F64.signbit F64.toBits F64.ofBits
  by_cases h : x.toNat ≥ 2^63
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]; omega

theorem signbit_neg (x : F64) : F64.signbit (F64.neg x) = !F64.signbit x := by
  have hx : x.toNat < 2^64 := x.isLt
  unfold F64.neg F64.signbit F64.toBits F64.ofBits
  by_cases h : x.toNat ≥ 2^63
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_ofNat, Bool.not_true, decide_eq_false_iff_not]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Bool.not_false, decide_eq_true_eq]; omega

theorem isnan_neg (x : F64) : F64.isnan (F64.neg x) = F64.isnan x := by
  simp [F64.isnan, exponentField_neg, fraction_neg]

theorem isinf_neg (x : F64) : F64.isinf (F64.neg x) = F64.isinf x := by
  simp [F64.isinf, abs_neg_f64]

theorem isfinite_neg (x : F64) : F64.isfinite (F64.neg x) = F64.isfinite x := by
  simp [F64.isfinite, exponentField_neg]

theorem iszero_neg (x : F64) : F64.iszero (F64.neg x) = F64.iszero x := by
  simp [F64.iszero, abs_neg_f64]

theorem isfinite_iff_not_nan_not_inf (x : F64) :
    F64.isfinite x = (!F64.isnan x && !F64.isinf x) := by
  have hx : x.toNat < 2^64 := x.isLt
  unfold F64.isfinite F64.isnan F64.isinf F64.exponentField F64.fraction F64.abs F64.toBits F64.ofBits
  simp only [BitVec.toNat_ofNat]
  by_cases he : x.toNat / 2^52 % 2048 = 2047
  · by_cases hf : x.toNat % 2^52 = 0
    · have hinf : x.toNat % 2^63 % 2^64 = 0x7ff0000000000000 := by omega
      simp [he, hf, hinf]
    · have hinf : x.toNat % 2^63 % 2^64 ≠ 0x7ff0000000000000 := by omega
      simp [he, hf, hinf]
  · have h1 : (x.toNat / 2^52 % 2048 != 2047) = true := bne_iff_ne.mpr he
    have h2 : (x.toNat / 2^52 % 2048 == 2047) = false := beq_eq_false_iff_ne.mpr he
    have h3 : (x.toNat % 2^63 % 2^64 == 0x7ff0000000000000) = false := by
      rw [beq_eq_false_iff_ne]; omega
    simp [h1, h2, h3]

theorem isfinite_Complex_iff (z : ComplexF64) :
    isfinite_Complex F64.isfinite z = (!isnan_Complex F64.isnan z && !isinf_Complex F64.isinf z) := by
  simp only [isfinite_Complex, isnan_Complex, isinf_Complex, real_Complex, imag_Complex,
    isfinite_iff_not_nan_not_inf]
  cases F64.isnan z.re <;> cases F64.isnan z.im <;> cases F64.isinf z.re <;> cases F64.isinf z.im <;> rfl

theorem toRat_neg (x : F64) : F64.toRat (F64.neg x) = (-(F64.toRat x).1, (F64.toRat x).2) := by
  unfold F64.toRat
  rw [isfinite_neg, exponentField_neg, fraction_neg, signbit_neg]
  by_cases hf : F64.isfinite x = true
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize F64.exponentField x = e
    generalize (F64.fraction x + if e == 0 then 0 else 2^52) = m
    generalize (if e == 0 then (-1074 : Int) else (e : Int) - 1075) = p
    cases F64.signbit x <;> split <;> simp [Int.neg_mul]
  · simp [hf]

theorem mul_neg_neg_of_not_nan (x y : F64) (hx : F64.isnan x = false) (hy : F64.isnan y = false) :
    F64.mul (F64.neg x) (F64.neg y) = F64.mul x y := by
  unfold F64.mul
  rw [isnan_neg, isnan_neg, hx, hy, isinf_neg, isinf_neg, iszero_neg, iszero_neg,
    signbit_neg, signbit_neg, toRat_neg, toRat_neg]
  have hb : ((!F64.signbit x) != (!F64.signbit y)) = (F64.signbit x != F64.signbit y) := by
    cases F64.signbit x <;> cases F64.signbit y <;> rfl
  have hm : (-(F64.toRat x).1) * (-(F64.toRat y).1) = (F64.toRat x).1 * (F64.toRat y).1 := by grind
  simp only [hb, hm, Bool.false_eq_true, ↓reduceIte]

theorem muladd_neg_neg_of_not_nan (x y z : F64) (hx : F64.isnan x = false) (hy : F64.isnan y = false) :
    F64.muladd (F64.neg x) (F64.neg y) z = F64.muladd x y z := by
  unfold F64.muladd F64.fma
  rw [isnan_neg, isnan_neg, hx, hy, isinf_neg, isinf_neg, iszero_neg, iszero_neg,
    signbit_neg, signbit_neg, toRat_neg, toRat_neg]
  have hb : ((!F64.signbit x) != (!F64.signbit y)) = (F64.signbit x != F64.signbit y) := by
    cases F64.signbit x <;> cases F64.signbit y <;> rfl
  have hm : (-(F64.toRat x).1) * (-(F64.toRat y).1) = (F64.toRat x).1 * (F64.toRat y).1 := by grind
  simp only [hb, hm, Bool.false_eq_true, ↓reduceIte]


theorem mul_neg_right_eq_mul_neg_left (x y : F64) (hx : F64.isnan x = false) (hy : F64.isnan y = false) :
    F64.mul x (F64.neg y) = F64.mul (F64.neg x) y := by
  unfold F64.mul
  rw [isnan_neg, isnan_neg, hx, hy, isinf_neg, isinf_neg, iszero_neg, iszero_neg,
    signbit_neg, signbit_neg, toRat_neg, toRat_neg]
  have hb : (F64.signbit x != (!F64.signbit y)) = ((!F64.signbit x) != F64.signbit y) := by
    cases F64.signbit x <;> cases F64.signbit y <;> rfl
  have hm : (F64.toRat x).1 * (-(F64.toRat y).1) = (-(F64.toRat x).1) * (F64.toRat y).1 := by grind
  simp only [hb, hm, Bool.false_eq_true, ↓reduceIte]

theorem toRat_zero_fst (s : Bool) : (F64.toRat (F64.zero s)).1 = 0 := by
  unfold F64.toRat
  have hf : F64.isfinite (F64.zero s) = true := by cases s <;> decide
  have he : F64.exponentField (F64.zero s) = 0 := by cases s <;> decide
  have hfr : F64.fraction (F64.zero s) = 0 := by cases s <;> decide
  simp [hf, he, hfr]

theorem toRat_snd_pos (x : F64) (hfin : F64.isfinite x = true) : 0 < (F64.toRat x).2 := by
  unfold F64.toRat
  simp only [hfin, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hp : (if F64.exponentField x == 0 then (-1074 : Int) else (F64.exponentField x : Int) - 1075) ≥ 0
  · simp only [hp, ↓reduceIte]; decide
  · simp only [hp, ↓reduceIte]; exact Nat.two_pow_pos _
theorem mul_zero_f64 (x : F64) (s : Bool) (hfin : F64.isfinite x = true) :
    F64.mul x (F64.zero s) = F64.zero (F64.signbit x != s) := by
  have hnx : F64.isnan x = false := by
    rw [isfinite_iff_not_nan_not_inf] at hfin
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfin; exact hfin.1
  have hix : F64.isinf x = false := by
    rw [isfinite_iff_not_nan_not_inf] at hfin
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfin; exact hfin.2
  have hn0 : F64.isnan (F64.zero s) = false := by cases s <;> decide
  have hi0 : F64.isinf (F64.zero s) = false := by cases s <;> decide
  have hsb0 : F64.signbit (F64.zero s) = s := by cases s <;> decide
  have hd : ((F64.toRat x).2 * (F64.toRat (F64.zero s)).2 == 0) = false := by
    have h1 := toRat_snd_pos x hfin
    have h2 := toRat_snd_pos (F64.zero s) (by cases s <;> decide)
    have hpos := Nat.mul_pos h1 h2
    rw [beq_eq_false_iff_ne]; omega
  unfold F64.mul F64.roundRat
  simp [hnx, hix, hn0, hi0, hsb0, toRat_zero_fst, hd]

theorem zero_mul_f64 (x : F64) (s : Bool) (hfin : F64.isfinite x = true) :
    F64.mul (F64.zero s) x = F64.zero (s != F64.signbit x) := by
  have hnx : F64.isnan x = false := by
    rw [isfinite_iff_not_nan_not_inf] at hfin
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfin; exact hfin.1
  have hix : F64.isinf x = false := by
    rw [isfinite_iff_not_nan_not_inf] at hfin
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfin; exact hfin.2
  have hn0 : F64.isnan (F64.zero s) = false := by cases s <;> decide
  have hi0 : F64.isinf (F64.zero s) = false := by cases s <;> decide
  have hsb0 : F64.signbit (F64.zero s) = s := by cases s <;> decide
  have hd : ((F64.toRat (F64.zero s)).2 * (F64.toRat x).2 == 0) = false := by
    have h1 := toRat_snd_pos (F64.zero s) (by cases s <;> decide)
    have h2 := toRat_snd_pos x hfin
    have hpos := Nat.mul_pos h1 h2
    rw [beq_eq_false_iff_ne]; omega
  unfold F64.mul F64.roundRat
  simp [hnx, hix, hn0, hi0, hsb0, toRat_zero_fst, hd]

def f64Fl2 (n d : Nat) : Int :=
  let e : Int := (n.log2 : Int) - (d.log2 : Int)
  let below := if e ≥ 0 then n < d * 2^e.toNat else n * 2^(-e).toNat < d
  if below then e - 1 else e

def f64Rq (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2*r > d || (2*r == d && q % 2 == 1) then q + 1 else q

def f64Pack (negative : Bool) (q : Nat) (k : Int) : F64 :=
  if q == 0 then F64.zero negative
  else
    let carry := q ≥ 2^53
    let m := if carry then q / 2 else q
    let p := if carry then k + 1 else k
    let exponent := p + 1075
    if exponent ≥ 2047 then F64.inf negative
    else
      let magnitude :=
        if m < 2^52 then m
        else exponent.toNat * 2^52 + (m - 2^52)
      F64.ofBits ((if negative then 2^63 else 0) + magnitude)

theorem f64_roundRat_eq (n : Int) (d : Nat) (z : Bool) : F64.roundRat n d z =
    if d == 0 then if n == 0 then F64.nan else F64.inf (decide (n < 0))
    else if n == 0 then F64.zero z
    else
      let negative := decide (n < 0)
      let a := n.natAbs
      let e := f64Fl2 a d
      if e ≥ 1024 then F64.inf negative
      else if e < -1075 then F64.zero negative
      else
        let k := max (e - 52) (-1074)
        let scaled :=
          if k ≥ 0 then (a, d * 2^k.toNat)
          else (a * 2^(-k).toNat, d)
        f64Pack negative (f64Rq scaled.1 scaled.2) k := rfl

theorem neg_ofBits_sign (b : Bool) (mag : Nat) :
    F64.neg (F64.ofBits ((if b then 2^63 else 0) + mag)) =
      F64.ofBits ((if !b then 2^63 else 0) + mag) := by
  unfold F64.neg F64.signbit F64.ofBits F64.toBits
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
  · by_cases h : (BitVec.ofNat 64 (0 + mag)).toNat ≥ 2^63
    · simp only [h, decide_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat] at h ⊢; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat] at h ⊢; omega
  · by_cases h : (BitVec.ofNat 64 (2^63 + mag)).toNat ≥ 2^63
    · simp only [h, decide_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat] at h ⊢; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat] at h ⊢; omega

theorem f64Pack_neg (b : Bool) (q : Nat) (k : Int) :
    f64Pack (!b) q k = F64.neg (f64Pack b q k) := by
  have hz : F64.zero (!b) = F64.neg (F64.zero b) := by cases b <;> decide
  have hi : F64.inf (!b) = F64.neg (F64.inf b) := by cases b <;> decide
  unfold f64Pack
  by_cases hq : (q == 0) = true
  · simp [hq, hz]
  · simp only [hq, Bool.false_eq_true, ↓reduceIte]
    by_cases hexp : (if q ≥ 2^53 then k + 1 else k) + 1075 ≥ 2047
    · simp only [hexp, ↓reduceIte]; exact hi
    · simp only [hexp, ↓reduceIte]; exact (neg_ofBits_sign b _).symm

theorem roundRat_neg_of_den_ne_zero (n : Int) (d : Nat) (z : Bool) (hd : (d == 0) = false) :
    F64.roundRat (-n) d (!z) = F64.neg (F64.roundRat n d z) := by
  have hz : ∀ b : Bool, F64.zero (!b) = F64.neg (F64.zero b) := by intro b; cases b <;> decide
  have hi : ∀ b : Bool, F64.inf (!b) = F64.neg (F64.inf b) := by intro b; cases b <;> decide
  rw [f64_roundRat_eq (-n) d (!z), f64_roundRat_eq n d z]
  simp only [hd, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg]
  by_cases hn : n = 0
  · subst hn; simp [hz]
  · have hn1 : ((-n == 0) = true) ↔ False := by simp [hn]
    have hn2 : ((n == 0) = true) ↔ False := by simp [hn]
    have hdec : decide (-n < 0) = !decide (n < 0) := by
      by_cases hlt : n < 0
      · rw [decide_eq_false (by omega), decide_eq_true hlt]; rfl
      · rw [decide_eq_true (by omega), decide_eq_false hlt]; rfl
    simp only [hn1, hn2, ↓reduceIte, hdec]
    generalize f64Fl2 n.natAbs d = e
    by_cases he1 : e ≥ 1024
    · simp only [he1, ↓reduceIte]; exact hi _
    · simp only [he1, ↓reduceIte]
      by_cases he2 : e < -1075
      · simp only [he2, ↓reduceIte]; exact hz _
      · simp only [he2, ↓reduceIte]; exact f64Pack_neg _ _ _
theorem toRat_fst_ne_zero (y : F64) (hfin : F64.isfinite y = true) (hnz : F64.iszero y = false) :
    (F64.toRat y).1 ≠ 0 := by
  have hm : F64.fraction y + (if F64.exponentField y == 0 then 0 else 2^52) > 0 := by
    by_cases he : (F64.exponentField y == 0) = true
    · simp only [he, ↓reduceIte, Nat.add_zero]
      unfold F64.exponentField F64.toBits at he
      unfold F64.iszero F64.abs F64.toBits F64.ofBits at hnz
      unfold F64.fraction F64.toBits
      simp only [BitVec.toNat_ofNat, beq_iff_eq, beq_eq_false_iff_ne] at he hnz
      omega
    · simp only [he, Bool.false_eq_true, ↓reduceIte]; omega
  unfold F64.toRat
  simp only [hfin, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize F64.fraction y + (if F64.exponentField y == 0 then 0 else 2^52) = m at hm
  generalize (if F64.exponentField y == 0 then (-1074 : Int) else (F64.exponentField y : Int) - 1075) = p
  have hs : (if F64.signbit y = true then -(m : Int) else (m : Int)) ≠ 0 := by
    cases F64.signbit y <;> simp <;> omega
  by_cases hp : p ≥ 0
  · simp only [hp, ↓reduceIte]
    have h2 : (2 ^ p.toNat : Nat) > 0 := Nat.two_pow_pos _
    intro hmul
    rcases Int.mul_eq_zero.mp hmul with h1 | h1
    · exact hs h1
    · omega
  · simp only [hp, ↓reduceIte]; exact hs

def f64QuietNaN (x : F64) : F64 :=
  if F64.fraction x < 2^51 then F64.ofBits (F64.toBits x + 2^51) else x

def f64InvalidNaN : F64 := F64.ofBits 0xfff8000000000000

theorem f64_div_eq (x y : F64) : F64.div x y =
    let negative := F64.signbit x != F64.signbit y
    if F64.isnan x then f64QuietNaN x
    else if F64.isnan y then f64QuietNaN y
    else if (F64.isinf x && F64.isinf y) || (F64.iszero x && F64.iszero y) then f64InvalidNaN
    else if F64.isinf x then F64.inf negative
    else if F64.isinf y then F64.zero negative
    else if F64.iszero y then F64.inf negative
    else
      let a := F64.toRat x
      let b := F64.toRat y
      let numerator := a.1 * (b.2 : Int)
      F64.roundRat (if b.1 < 0 then -numerator else numerator)
        (a.2 * b.1.natAbs) negative := rfl

theorem f64QuietNaN_neg (x : F64) : f64QuietNaN (F64.neg x) = F64.neg (f64QuietNaN x) := by
  have hx : x.toNat < 2^64 := x.isLt
  unfold f64QuietNaN
  rw [fraction_neg]
  by_cases hf : F64.fraction x < 2^51
  · simp only [hf, ↓reduceIte]
    have hfrac : x.toNat % 2^52 < 2^51 := hf
    unfold F64.neg F64.signbit F64.toBits F64.ofBits
    by_cases hs : x.toNat ≥ 2^63
    · have hs2 : (BitVec.ofNat 64 (x.toNat + 2^51)).toNat ≥ 2^63 := by
        rw [BitVec.toNat_ofNat]; omega
      simp only [hs, hs2, decide_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    · have hs2 : ¬ ((BitVec.ofNat 64 (x.toNat + 2^51)).toNat ≥ 2^63) := by
        rw [BitVec.toNat_ofNat]; omega
      simp only [hs, hs2, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · simp [hf]

theorem div_neg_left_of_not_inf_zero (x y : F64)
    (hinf : (F64.isinf x && F64.isinf y) = false)
    (hzero : (F64.iszero x && F64.iszero y) = false)
    (hy_nan : F64.isnan y = false) :
    F64.div (F64.neg x) y = F64.neg (F64.div x y) := by
  have hz : ∀ b : Bool, F64.zero (!b) = F64.neg (F64.zero b) := by intro b; cases b <;> decide
  have hi : ∀ b : Bool, F64.inf (!b) = F64.neg (F64.inf b) := by intro b; cases b <;> decide
  have hb : ((!F64.signbit x) != F64.signbit y) = !(F64.signbit x != F64.signbit y) := by
    cases F64.signbit x <;> cases F64.signbit y <;> rfl
  rw [f64_div_eq (F64.neg x) y, f64_div_eq x y]
  simp only [isnan_neg, isinf_neg, iszero_neg, signbit_neg, toRat_neg,
    hy_nan, hinf, hzero, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hnx : F64.isnan x = true
  · simp [hnx, f64QuietNaN_neg]
  · simp only [hnx, Bool.false_eq_true, ↓reduceIte]
    by_cases hix : F64.isinf x = true
    · simp [hix, hi]
    · simp only [hix, Bool.false_eq_true, ↓reduceIte]
      by_cases hiy : F64.isinf y = true
      · simp [hiy, hz]
      · simp only [hiy, Bool.false_eq_true, ↓reduceIte]
        by_cases hzy : F64.iszero y = true
        · simp [hzy, hi]
        · simp only [hzy, Bool.false_eq_true, ↓reduceIte]
          have hfx : F64.isfinite x = true := by
            rw [isfinite_iff_not_nan_not_inf]; simp [hnx, hix]
          have hfy : F64.isfinite y = true := by
            rw [isfinite_iff_not_nan_not_inf]; simp [hy_nan, hiy]
          have hzy' : F64.iszero y = false := Bool.eq_false_iff.mpr hzy
          have hb1 : (F64.toRat y).1 ≠ 0 := toRat_fst_ne_zero y hfy hzy'
          have hd : ((F64.toRat x).2 * (F64.toRat y).1.natAbs == 0) = false := by
            have h1 := toRat_snd_pos x hfx
            have h2 : (F64.toRat y).1.natAbs > 0 := Int.natAbs_pos.mpr hb1
            have hpos := Nat.mul_pos h1 h2
            rw [beq_eq_false_iff_ne]; omega
          have hnum : (if (F64.toRat y).1 < 0 then -(-((F64.toRat x).1) * ((F64.toRat y).2 : Int))
              else -((F64.toRat x).1) * ((F64.toRat y).2 : Int)) =
              -(if (F64.toRat y).1 < 0 then -((F64.toRat x).1 * ((F64.toRat y).2 : Int))
                else (F64.toRat x).1 * ((F64.toRat y).2 : Int)) := by
            split <;> simp only [Int.neg_mul]
          rw [hnum]
          exact roundRat_neg_of_den_ne_zero _ _ _ hd

theorem div_two_neg (x : F64) : F64.div (F64.neg x) Fl64.two = F64.neg (F64.div x Fl64.two) := by
  have hi2 : F64.isinf Fl64.two = false := by decide
  have hz2 : F64.iszero Fl64.two = false := by decide
  have hn2 : F64.isnan Fl64.two = false := by decide
  exact div_neg_left_of_not_inf_zero x Fl64.two (by simp [hi2]) (by simp [hz2]) hn2

theorem mul_neg_left_of_finite (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true) :
    F64.mul (F64.neg x) y = F64.neg (F64.mul x y) := by
  have hnx : F64.isnan x = false := by
    rw [isfinite_iff_not_nan_not_inf] at hx; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx; exact hx.1
  have hix : F64.isinf x = false := by
    rw [isfinite_iff_not_nan_not_inf] at hx; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx; exact hx.2
  have hny : F64.isnan y = false := by
    rw [isfinite_iff_not_nan_not_inf] at hy; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy; exact hy.1
  have hiy : F64.isinf y = false := by
    rw [isfinite_iff_not_nan_not_inf] at hy; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy; exact hy.2
  have hd : ((F64.toRat x).2 * (F64.toRat y).2 == 0) = false := by
    have hpos := Nat.mul_pos (toRat_snd_pos x hx) (toRat_snd_pos y hy)
    rw [beq_eq_false_iff_ne]; omega
  have hb : ((!F64.signbit x) != F64.signbit y) = !(F64.signbit x != F64.signbit y) := by
    cases F64.signbit x <;> cases F64.signbit y <;> rfl
  unfold F64.mul
  simp only [isnan_neg, isinf_neg, signbit_neg, toRat_neg, hnx, hix, hny, hiy,
    Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Int.neg_mul, hb]
  exact roundRat_neg_of_den_ne_zero _ _ _ hd

theorem mul_neg_right_of_finite (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true) :
    F64.mul x (F64.neg y) = F64.neg (F64.mul x y) := by
  have hnx : F64.isnan x = false := by
    rw [isfinite_iff_not_nan_not_inf] at hx; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx; exact hx.1
  have hix : F64.isinf x = false := by
    rw [isfinite_iff_not_nan_not_inf] at hx; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx; exact hx.2
  have hny : F64.isnan y = false := by
    rw [isfinite_iff_not_nan_not_inf] at hy; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy; exact hy.1
  have hiy : F64.isinf y = false := by
    rw [isfinite_iff_not_nan_not_inf] at hy; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy; exact hy.2
  have hd : ((F64.toRat x).2 * (F64.toRat y).2 == 0) = false := by
    have hpos := Nat.mul_pos (toRat_snd_pos x hx) (toRat_snd_pos y hy)
    rw [beq_eq_false_iff_ne]; omega
  have hb : (F64.signbit x != (!F64.signbit y)) = !(F64.signbit x != F64.signbit y) := by
    cases F64.signbit x <;> cases F64.signbit y <;> rfl
  unfold F64.mul
  simp only [isnan_neg, isinf_neg, signbit_neg, toRat_neg, hnx, hix, hny, hiy,
    Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Int.mul_neg, hb]
  exact roundRat_neg_of_den_ne_zero _ _ _ hd

theorem eq_inf_false_of_isinf_false (x y : F64) (hx : F64.isinf x = false)
    (hy_inf : F64.isinf y = true) (hy_nz : F64.iszero y = false) :
    F64.eq x y = false := by
  unfold F64.eq
  simp only [hy_nz, Bool.and_false, Bool.or_false]
  by_cases hb : (F64.toBits x == F64.toBits y) = true
  · have heq : x = y := by
      apply BitVec.eq_of_toNat_eq
      exact beq_iff_eq.mp hb
    subst heq; rw [hx] at hy_inf; contradiction
  · simp [hb]

theorem abs_ofBits_sign (b : Bool) (mag : Nat) :
    F64.abs (F64.ofBits ((if b then 2^63 else 0) + mag)) = F64.abs (F64.ofBits mag) := by
  unfold F64.abs F64.ofBits F64.toBits
  apply BitVec.eq_of_toNat_eq
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, BitVec.toNat_ofNat] <;> omega

theorem abs_f64Pack (b1 b2 : Bool) (q : Nat) (k : Int) :
    F64.abs (f64Pack b1 q k) = F64.abs (f64Pack b2 q k) := by
  have hz : F64.abs (F64.zero b1) = F64.abs (F64.zero b2) := by cases b1 <;> cases b2 <;> decide
  have hi : F64.abs (F64.inf b1) = F64.abs (F64.inf b2) := by cases b1 <;> cases b2 <;> decide
  unfold f64Pack
  by_cases hq : (q == 0) = true
  · simp [hq, hz]
  · simp only [hq, Bool.false_eq_true, ↓reduceIte]
    by_cases hexp : (if q ≥ 2^53 then k + 1 else k) + 1075 ≥ 2047
    · simp only [hexp, ↓reduceIte]; exact hi
    · simp only [hexp, ↓reduceIte]; rw [abs_ofBits_sign b1, abs_ofBits_sign b2]

theorem abs_roundRat_neg (n : Int) (d : Nat) (s1 s2 : Bool) :
    F64.abs (F64.roundRat (-n) d s1) = F64.abs (F64.roundRat n d s2) := by
  have hz : ∀ a b : Bool, F64.abs (F64.zero a) = F64.abs (F64.zero b) := by intro a b; cases a <;> cases b <;> decide
  have hi : ∀ a b : Bool, F64.abs (F64.inf a) = F64.abs (F64.inf b) := by intro a b; cases a <;> cases b <;> decide
  rw [f64_roundRat_eq (-n) d s1, f64_roundRat_eq n d s2]
  simp only [Int.natAbs_neg]
  by_cases hd : (d == 0) = true
  · by_cases hn : n = 0
    · subst hn; simp [hd]
    · have hn1 : ((-n == 0) = true) ↔ False := by simp [hn]
      have hn2 : ((n == 0) = true) ↔ False := by simp [hn]
      simp only [hd, hn1, hn2, ↓reduceIte]
      exact hi _ _
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    by_cases hn : n = 0
    · subst hn; simp only [BEq.rfl, ↓reduceIte]; exact hz _ _
    · have hn1 : ((-n == 0) = true) ↔ False := by simp [hn]
      have hn2 : ((n == 0) = true) ↔ False := by simp [hn]
      simp only [hn1, hn2, ↓reduceIte]
      generalize f64Fl2 n.natAbs d = e
      by_cases he1 : e ≥ 1024
      · simp only [he1, ↓reduceIte]; exact hi _ _
      · simp only [he1, ↓reduceIte]
        by_cases he2 : e < -1075
        · simp only [he2, ↓reduceIte]; exact hz _ _
        · simp only [he2, ↓reduceIte]; exact abs_f64Pack _ _ _ _
theorem abs_add_neg_neg_of_finite (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true) :
    F64.abs (F64.add (F64.neg x) (F64.neg y)) = F64.abs (F64.add x y) := by
  have hnx : F64.isnan x = false := by
    rw [isfinite_iff_not_nan_not_inf] at hx; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx; exact hx.1
  have hix : F64.isinf x = false := by
    rw [isfinite_iff_not_nan_not_inf] at hx; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx; exact hx.2
  have hny : F64.isnan y = false := by
    rw [isfinite_iff_not_nan_not_inf] at hy; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy; exact hy.1
  have hiy : F64.isinf y = false := by
    rw [isfinite_iff_not_nan_not_inf] at hy; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy; exact hy.2
  unfold F64.add
  simp only [isnan_neg, isinf_neg, signbit_neg, toRat_neg, hnx, hix, hny, hiy,
    Bool.false_eq_true, ↓reduceIte]
  have hnum : -((F64.toRat x).1) * ((F64.toRat y).2 : Int) + -((F64.toRat y).1) * ((F64.toRat x).2 : Int) =
      -((F64.toRat x).1 * ((F64.toRat y).2 : Int) + (F64.toRat y).1 * ((F64.toRat x).2 : Int)) := by
    simp only [Int.neg_mul]; omega
  rw [hnum]
  exact abs_roundRat_neg _ _ _ _

theorem copysign_eq_of_abs_eq (x1 x2 y : F64) (h : F64.abs x1 = F64.abs x2) :
    Fl64.copysign x1 y = Fl64.copysign x2 y := by
  unfold Fl64.copysign; rw [h]
theorem hypot_neg_right (x y : F64) : Fl64.hypot x (F64.neg y) = Fl64.hypot x y := by
  unfold Fl64.hypot
  rw [abs_neg_f64]

theorem hypot_neg_left (x y : F64) : Fl64.hypot (F64.neg x) y = Fl64.hypot x y := by
  unfold Fl64.hypot
  rw [abs_neg_f64]

theorem signbit_copysign (x y : F64) : F64.signbit (Fl64.copysign x y) = F64.signbit y := by
  have hy : y.toNat < 2^64 := y.isLt
  have habs : (F64.abs x).toNat < 2^63 := by
    simp only [F64.abs, F64.ofBits, F64.toBits, BitVec.toNat_ofNat]; omega
  unfold Fl64.copysign F64.signbit F64.toBits F64.ofBits
  by_cases hs : y.toNat ≥ 2^63
  · simp [hs]; omega
  · simp [hs]; omega

theorem neg_copysign_neg (x y : F64) : F64.neg (Fl64.copysign x (F64.neg y)) = Fl64.copysign x y := by
  have habs : (F64.abs x).toNat < 2^63 := by
    simp only [F64.abs, F64.ofBits, F64.toBits, BitVec.toNat_ofNat]; omega
  by_cases hs : F64.signbit y = true
  · have h1 : Fl64.copysign x (F64.neg y) = BitVec.ofNat 64 (F64.abs x).toNat := by
      simp [Fl64.copysign, signbit_neg, hs, F64.toBits, F64.ofBits]
    have h2 : Fl64.copysign x y = BitVec.ofNat 64 ((F64.abs x).toNat + 2^63) := by
      simp [Fl64.copysign, hs, F64.toBits, F64.ofBits]
    have h3 : ¬ ((BitVec.ofNat 64 (F64.abs x).toNat).toNat ≥ 2^63) := by
      rw [BitVec.toNat_ofNat]; omega
    rw [h1, h2]
    simp only [F64.neg, F64.signbit, F64.toBits, F64.ofBits, h3, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega
  · have h1 : Fl64.copysign x (F64.neg y) = BitVec.ofNat 64 ((F64.abs x).toNat + 2^63) := by
      simp [Fl64.copysign, signbit_neg, hs, F64.toBits, F64.ofBits]
    have h2 : Fl64.copysign x y = BitVec.ofNat 64 (F64.abs x).toNat := by
      simp [Fl64.copysign, hs, F64.toBits, F64.ofBits]
    have h3 : (BitVec.ofNat 64 ((F64.abs x).toNat + 2^63)).toNat ≥ 2^63 := by
      rw [BitVec.toNat_ofNat]; omega
    rw [h1, h2]
    simp only [F64.neg, F64.signbit, F64.toBits, F64.ofBits, h3, decide_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega
theorem eq_self_of_not_nan (x : F64) (h : F64.isnan x = false) : F64.eq x x = true := by
  simp [F64.eq, h]


end JuliaLean.Proofs.base.complex
