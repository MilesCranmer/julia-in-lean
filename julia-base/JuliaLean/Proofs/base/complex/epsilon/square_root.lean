import JuliaLean.Proofs.base.complex.epsilon.hypot_scaling

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- EpsilonSqrtPart
namespace JuliaLean.Derived.Topic10.Group1.EpsilonSqrt
open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.Derived.Topic10.Group1
open Scalar.ProofsBits
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

def search (n d : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if hi ≤ lo+1 then lo
    else let mid := (lo+hi)/2
      if mid*mid*d ≤ n then search n d fuel mid hi
      else search n d fuel lo mid

def roundedRoot (n d : Nat) : Nat :=
  let q := search n d 54 0 (2^53+1)
  if 4*n > (2*q+1)*(2*q+1)*d ||
      (4*n == (2*q+1)*(2*q+1)*d && q%2 == 1) then q+1 else q

theorem mul_compare (a b d : Nat) (hd : 0 < d) : a*d ≤ b*d ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_mul_le_mul_right h hd, fun h => Nat.mul_le_mul_right d h⟩

theorem search_scale (r d f lo hi : Nat) (hd : 0 < d) :
    search (r*d) d f lo hi = search r 1 f lo hi := by
  induction f generalizing lo hi with
  | zero => rfl
  | succ f ih =>
    simp only [search, Nat.mul_one]
    simp only [mul_compare _ _ _ hd]
    split
    · rfl
    · split <;> exact ih _ _

theorem roundedRoot_scale (r d : Nat) (hd : 0 < d) :
    roundedRoot (r*d) d = roundedRoot r 1 := by
  unfold roundedRoot
  rw [search_scale r d 54 0 (2^53+1) hd]
  let q := search r 1 54 0 (2^53+1)
  have heq : 4*(r*d) = (2*q+1)*(2*q+1)*d ↔ 4*r = (2*q+1)*(2*q+1) := by
    rw [← Nat.mul_assoc]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hd h, fun h => congrArg (·*d) h⟩
  have hlt : (2*q+1)*(2*q+1)*d < 4*(r*d) ↔ (2*q+1)*(2*q+1) < 4*r := by
    rw [← Nat.mul_assoc]
    exact ⟨Nat.lt_of_mul_lt_mul_right, fun h => Nat.mul_lt_mul_of_pos_right h hd⟩
  simp only [Nat.mul_one]
  change (if decide ((2*q+1)*(2*q+1)*d < 4*(r*d)) ||
      (decide (4*(r*d) = (2*q+1)*(2*q+1)*d) && q%2 == 1) then q+1 else q) = _
  simp only [hlt, heq, beq_iff_eq]
  rfl

theorem sqrt_formula (x : F64) (hlt : F64.lt x (F64.zero false) = false)
    (hn : F64.isnan x = false) (hi : F64.isinf x = false) (hz : F64.iszero x = false) :
    F64.sqrt x = .ok (let a := F64.toRat x
      let k := fl2 a.1.natAbs a.2 / 2 - 52
      let scaled := if 2*k ≥ 0 then (a.1.natAbs,a.2*2^(2*k).toNat)
        else (a.1.natAbs*2^(-(2*k)).toNat,a.2)
      pk false (roundedRoot scaled.1 scaled.2) k) := by
  unfold F64.sqrt
  rw [hlt, hn, hi, hz]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold roundedRoot
  let k := fl2 (F64.toRat x).1.natAbs (F64.toRat x).2 / 2 - 52
  let sc := if 2*k ≥ 0 then ((F64.toRat x).1.natAbs,(F64.toRat x).2*2^(2*k).toNat)
    else ((F64.toRat x).1.natAbs*2^(-(2*k)).toNat,(F64.toRat x).2)
  generalize (54 : Nat) = fuel
  apply congrArg (fun q : Nat => (Except.ok (pk false
    (if 4*sc.1 > (2*q+1)*(2*q+1)*sc.2 ||
      (4*sc.1 == (2*q+1)*(2*q+1)*sc.2 && q%2 == 1) then q+1 else q) k) : Jl F64))
  generalize (0 : Nat) = lo
  generalize (2^53+1 : Nat) = hi
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    change (if hi ≤ lo+1 then lo else
      if ((lo+hi)/2)*((lo+hi)/2)*sc.2 ≤ sc.1 then _ else _) = search sc.1 sc.2 (fuel+1) lo hi
    rw [search]
    dsimp only []
    by_cases hstop : hi ≤ lo+1
    · simp only [hstop, ↓reduceIte]
    · simp only [hstop, ↓reduceIte]
      by_cases hmid : ((lo+hi)/2)*((lo+hi)/2)*sc.2 ≤ sc.1
      · simp only [hmid, ↓reduceIte]
        exact ih _ _
      · simp only [hmid, ↓reduceIte]
        exact ih _ _

theorem sqrt_dyadic (x : F64) (m a b : Nat) (p : Int) (δ : Nat)
    (hm : 2^52 ≤ m) (hmhi : m < 2^53) (hδ : δ ≤ 1)
    (hs : (a : Int)-(b : Int) = 2*p+(δ : Int)-52)
    (hlt : F64.lt x (F64.zero false) = false)
    (hn : F64.isnan x = false) (hi : F64.isinf x = false) (hz : F64.iszero x = false)
    (hr : F64.toRat x = (((m*2^a : Nat) : Int),2^b)) :
    F64.sqrt x = .ok (pk false (roundedRoot (m*2^(52+δ)) 1) (p-52)) := by
  have hm0 : 0 < m := by omega
  have hlog : m.log2 = 52 := by
    have hlow := Nat.log2_self_le (by omega : m ≠ 0)
    have hhigh := Nat.lt_log2_self (n := m)
    have hltlog := (Nat.log2_lt (by omega : m ≠ 0)).mpr hmhi
    have hgelog : ¬ m.log2 < 52 := by
      intro h
      exact (Nat.not_lt_of_ge hm) ((Nat.log2_lt (by omega : m ≠ 0)).mp h)
    omega
  rw [sqrt_formula x hlt hn hi hz, hr]
  simp only [Int.natAbs_natCast]
  rw [fl2_pow m a b hm0, hlog]
  have hk : (((52+a : Nat) : Int)-(b : Int))/2-52 = p-52 := by omega
  rw [hk]
  by_cases he : 2*(p-52) ≥ 0
  · rw [ite_t he]
    have hpow : a = (52+δ)+ (b+(2*(p-52)).toNat) := by omega
    have hc : m*2^a = (m*2^(52+δ))*(2^b*2^(2*(p-52)).toNat) := by
      rw [hpow]
      simp only [Nat.pow_add, Nat.mul_assoc]
    rw [hc, roundedRoot_scale _ _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))]
  · rw [ite_f he]
    have hpow : a+(-(2*(p-52))).toNat = (52+δ)+b := by omega
    have hc : m*2^a*2^(-(2*(p-52))).toNat = (m*2^(52+δ))*2^b := by
      rw [Nat.mul_assoc, ← Nat.pow_add, hpow, Nat.pow_add, ← Nat.mul_assoc]
    rw [hc, roundedRoot_scale _ _ (Nat.two_pow_pos _)]

theorem sqrt_normal (p : Int) (δ m : Nat) (hplo : -511 ≤ p) (hphi : p ≤ 511)
    (hδ : δ ≤ 1) (hm : 2^52 ≤ m) (hmhi : m < 2^53) :
    F64.sqrt (F64.ofBits ((2*p+1023+(δ : Int)).toNat*2^52+(m-2^52))) =
      .ok (pk false (roundedRoot (m*2^(52+δ)) 1) (p-52)) := by
  let e := (2*p+1023+(δ : Int)).toNat
  let x := F64.ofBits (e*2^52+(m-2^52))
  have he1 : 1 ≤ e := by dsimp only [e]; omega
  have he2 : e ≤ 2046 := by dsimp only [e]; omega
  have heI : (e : Int) = 2*p+1023+(δ : Int) := by dsimp only [e]; omega
  have hb : F64.toBits x = e*2^52+(m-2^52) := by
    change F64.toBits (F64.ofBits _) = _
    rw [tb_ofBits, Nat.mod_eq_of_lt (by omega)]
  have hE : F64.toBits x / 2^52 % 2048 = e := by rw [hb]; omega
  have hM : F64.toBits x % 2^52+2^52 = m := by rw [hb]; omega
  have hs : F64.signbit x = false := by rw [signbit_f, hb]; omega
  have hf : F64.isfinite x = true := by
    simp only [F64.isfinite, F64.exponentField, hE, bne_iff_ne]; omega
  have hn := Scalar.ProofMisc.finite_not_nan x hf
  have hi := Scalar.ProofMisc.finite_not_inf x hf
  have hz : F64.iszero x = false := by rw [iszero_f, hb]; omega
  have hlt : F64.lt x (F64.zero false) = false := by
    unfold F64.lt
    simp only [hn, hz, hs, show F64.isnan (F64.zero false) = false from rfl,
      show F64.signbit (F64.zero false) = false from rfl,
      Bool.false_or, Bool.false_and, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    change decide (F64.toBits x < 0) = false
    exact decide_eq_false (Nat.not_lt_zero _)
  change F64.sqrt x = _
  by_cases hsmall : e ≤ 1074
  · have hr : F64.toRat x = (((m*2^0 : Nat) : Int),2^(1075-e)) := by
      rw [toRat_norm x (by rw [hE]; exact he1) (by rw [hE]; exact hsmall), hM, hE, hs]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
    exact sqrt_dyadic x m 0 (1075-e) p δ hm hmhi hδ (by omega) hlt hn hi hz hr
  · have hr : F64.toRat x = (((m*2^(e-1075) : Nat) : Int),2^0) := by
      rw [toRat_big x (by rw [hE]; omega) (by rw [hE]; omega), hM, hE, hs]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Nat.pow_zero]
    exact sqrt_dyadic x m (e-1075) 0 p δ hm hmhi hδ (by omega) hlt hn hi hz hr

def coefficient (d : Nat) : Nat :=
  roundedRoot (if d=0 then 2^105 else 2^104+2^(104-2*d)) 1

def sumBits (p : Int) (d : Nat) : F64 :=
  if d=0 then F64.ofBits ((2*p+1024).toNat*2^52)
  else F64.ofBits ((2*p+1023).toNat*2^52+2^(52-2*d))

theorem sqrt_sum_pack (p : Int) (d : Nat) (hplo : -511 ≤ p) (hphi : p ≤ 511)
    (hd : d ≤ 26) :
    F64.sqrt (sumBits p d) = .ok (pk false (coefficient d) (p-52)) := by
  by_cases hz : d=0
  · rw [sumBits, ite_t hz]
    have h := sqrt_normal p 1 (2^52) hplo hphi (by decide) (by decide) (by decide)
    have hbits : (2*p+1023+(1 : Int)) = 2*p+1024 := by omega
    have hm : (2^52 : Nat)*2^(52+1) = 2^105 := by decide
    rw [coefficient, ite_t hz]
    simp only [Int.natCast_one] at h
    rw [hbits, hm, Nat.sub_self, Nat.add_zero] at h
    exact h
  · rw [sumBits, ite_f hz]
    have hp : (2 : Nat)^(52-2*d) < 2^52 := by
      apply Nat.pow_lt_pow_right (by decide)
      omega
    have hpos := Nat.zero_le ((2 : Nat)^(52-2*d))
    have h := sqrt_normal p 0 (2^52+2^(52-2*d)) hplo hphi (by decide) (by omega) (by omega)
    have he : (2*p+1023+(0 : Int)) = 2*p+1023 := by omega
    have hepow : (52-2*d)+(52+0) = 104-2*d := by omega
    have hm : ((2 : Nat)^52+2^(52-2*d))*2^(52+0) = 2^104+2^(104-2*d) := by
      rw [Nat.add_mul, ← Nat.pow_add, ← Nat.pow_add, hepow]
    have hs : (2 : Nat)^52+2^(52-2*d)-2^52 = 2^(52-2*d) := by omega
    rw [coefficient, ite_f hz]
    simp only [Int.natCast_zero] at h
    rw [he, hm, hs] at h
    exact h

end JuliaLean.Derived.Topic10.Group1.EpsilonSqrt

-- EpsilonCoefficientPart
namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.base.complex
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

theorem floatCheckEpsilonCoefficient0 : EpsilonSqrt.coefficient 0 = 6369051672525773 := by decide

theorem floatCheckEpsilonCoefficient1 : EpsilonSqrt.coefficient 1 = 5035177455121576 := by decide

theorem floatCheckEpsilonCoefficient2 : EpsilonSqrt.coefficient 2 = 4642204239785223 := by decide

theorem floatCheckEpsilonCoefficient3 : EpsilonSqrt.coefficient 3 = 4538647623875280 := by decide

theorem floatCheckEpsilonCoefficient4 : EpsilonSqrt.coefficient 4 = 4512387147194480 := by decide

theorem floatCheckEpsilonCoefficient5 : EpsilonSqrt.coefficient 5 = 4505798114017120 := by decide

theorem floatCheckEpsilonCoefficient6 : EpsilonSqrt.coefficient 6 = 4504149349634047 := by decide

theorem floatCheckEpsilonCoefficient7 : EpsilonSqrt.coefficient 7 = 4503737064226880 := by decide

theorem floatCheckEpsilonCoefficient8 : EpsilonSqrt.coefficient 8 = 4503633986977793 := by decide

theorem floatCheckEpsilonCoefficient9 : EpsilonSqrt.coefficient 9 = 4503608217296896 := by decide

theorem floatCheckEpsilonCoefficient10 : EpsilonSqrt.coefficient 10 = 4503601774853632 := by decide

theorem floatCheckEpsilonCoefficient11 : EpsilonSqrt.coefficient 11 = 4503600164241376 := by decide

theorem floatCheckEpsilonCoefficient12 : EpsilonSqrt.coefficient 12 = 4503599761588222 := by decide

theorem floatCheckEpsilonCoefficient13 : EpsilonSqrt.coefficient 13 = 4503599660924928 := by decide

theorem floatCheckEpsilonCoefficient14 : EpsilonSqrt.coefficient 14 = 4503599635759104 := by decide

theorem floatCheckEpsilonCoefficient15 : EpsilonSqrt.coefficient 15 = 4503599629467648 := by decide

theorem floatCheckEpsilonCoefficient16 : EpsilonSqrt.coefficient 16 = 4503599627894784 := by decide

theorem floatCheckEpsilonCoefficient17 : EpsilonSqrt.coefficient 17 = 4503599627501568 := by decide

theorem floatCheckEpsilonCoefficient18 : EpsilonSqrt.coefficient 18 = 4503599627403264 := by decide

theorem floatCheckEpsilonCoefficient19 : EpsilonSqrt.coefficient 19 = 4503599627378688 := by decide

theorem floatCheckEpsilonCoefficient20 : EpsilonSqrt.coefficient 20 = 4503599627372544 := by decide

theorem floatCheckEpsilonCoefficient21 : EpsilonSqrt.coefficient 21 = 4503599627371008 := by decide

theorem floatCheckEpsilonCoefficient22 : EpsilonSqrt.coefficient 22 = 4503599627370624 := by decide

theorem floatCheckEpsilonCoefficient23 : EpsilonSqrt.coefficient 23 = 4503599627370528 := by decide

theorem floatCheckEpsilonCoefficient24 : EpsilonSqrt.coefficient 24 = 4503599627370504 := by decide

theorem floatCheckEpsilonCoefficient25 : EpsilonSqrt.coefficient 25 = 4503599627370498 := by decide

theorem floatCheckEpsilonCoefficient26 : EpsilonSqrt.coefficient 26 = 4503599627370496 := by decide

end JuliaLean.Derived.Topic10.Group1

-- EpsilonSqrtFinishPart
namespace JuliaLean.Derived.Topic10.Group1.EpsilonSqrt
open JuliaLean JuliaLean.Float JuliaLean.Derived.Topic10.Group1 Scalar.ProofsBits
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000
theorem coefficient_bounds (d : Nat) (hd : d ≤ 26) :
    2^52 ≤ coefficient d ∧ coefficient d < 2^53 ∧
      coefficient d ≤ 2^52+2^(52-d) := by
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst d
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide
  · rw [floatCheckEpsilonCoefficient17]
    decide
  · rw [floatCheckEpsilonCoefficient18]
    decide
  · rw [floatCheckEpsilonCoefficient19]
    decide
  · rw [floatCheckEpsilonCoefficient20]
    decide
  · rw [floatCheckEpsilonCoefficient21]
    decide
  · rw [floatCheckEpsilonCoefficient22]
    decide
  · rw [floatCheckEpsilonCoefficient23]
    decide
  · rw [floatCheckEpsilonCoefficient24]
    decide
  · rw [floatCheckEpsilonCoefficient25]
    decide
  · rw [floatCheckEpsilonCoefficient26]
    decide

theorem sqrt_sum (p : Int) (d : Nat) (hplo : -511 ≤ p) (hphi : p ≤ 511)
    (hd : d ≤ 26) : F64.sqrt (sumBits p d) =
      .ok (F64.ofBits ((p+1023).toNat*2^52+(coefficient d-2^52))) := by
  rw [sqrt_sum_pack p d hplo hphi hd]
  have hb := coefficient_bounds d hd
  rw [pk_norm false (coefficient d) (p-52) hb.1 hb.2.1 (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  have he : p-52+1075 = p+1023 := by omega
  rw [he]

end JuliaLean.Derived.Topic10.Group1.EpsilonSqrt

end
