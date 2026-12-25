import JuliaLean.Proofs.base.complex.ieee.scaled_squares
import JuliaLean.Proofs.base.complex.ieee.small_float_exactness

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- EpsilonFastPart
namespace JuliaLean.Derived.Topic10.Group1.Epsilon

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

theorem rq_scale (a b c : Nat) (hc : 0 < c) :
    f64Rq (a*c) (b*c) = f64Rq a b := floatCheckRoundQuotientScale a b c hc

theorem round_scale (n : Int) (d k : Nat) (s : Bool) (hd : d ≠ 0) :
    F64.roundRat (n * ((2^k : Nat) : Int)) (d*2^k) s = F64.roundRat n d s := by
  have hp : 0 < 2^k := Nat.two_pow_pos k
  have hpi : (0 : Int) < ((2^k : Nat) : Int) := by omega
  have hdp : d*2^k ≠ 0 := Nat.mul_ne_zero hd (by omega)
  by_cases hn : n = 0
  · simp only [hn, Int.zero_mul, f64_roundRat_eq, beq_eq_false_iff_ne.mpr hd,
      beq_eq_false_iff_ne.mpr hdp, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · have hnp : n*((2^k : Nat) : Int) ≠ 0 := Int.mul_ne_zero hn (by omega)
    have ha : n.natAbs ≠ 0 := by omega
    have hneg : n*((2^k : Nat) : Int) < 0 ↔ n < 0 := by
      have h := Int.mul_lt_mul_right (b := n) (c := 0) hpi
      simpa only [Int.zero_mul] using h
    have hfloor : f64Fl2 (n.natAbs * 2^k) (d*2^k) = f64Fl2 n.natAbs d :=
      floatCheckFloorLogScale n.natAbs d k ha hd
    simp only [f64_roundRat_eq, beq_eq_false_iff_ne.mpr hd, beq_eq_false_iff_ne.mpr hdp,
      beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr hnp, Bool.false_eq_true, ↓reduceIte,
      Int.natAbs_mul, Int.natAbs_natCast, hneg, hfloor]
    by_cases ho : f64Fl2 n.natAbs d ≥ 1024
    · simp only [ho, ↓reduceIte]
    · simp only [ho, ↓reduceIte]
      by_cases hu : f64Fl2 n.natAbs d < -1075
      · simp only [hu, ↓reduceIte]
      · simp only [hu, ↓reduceIte]
        generalize max (f64Fl2 n.natAbs d - 52) (-1074) = p
        by_cases hge : p ≥ 0
        · simp only [hge, ↓reduceIte]
          rw [Nat.mul_right_comm d (2^k), rq_scale _ _ _ hp]
        · simp only [hge, ↓reduceIte]
          rw [Nat.mul_right_comm n.natAbs (2^k), rq_scale _ _ _ hp]

theorem div_one (x : F64) (hx : F64.isfinite x = true) : F64.div x F64.one = x := by
  have hxn := Scale.finite_not_nan x hx
  have hxi := Scale.finite_not_inf x hx
  have h1n : F64.isnan F64.one = false := rfl
  have h1i : F64.isinf F64.one = false := rfl
  have h1z : F64.iszero F64.one = false := rfl
  simp only [F64.div, hxn, hxi, h1n, h1i, h1z, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.false_or, ite_false]
  change F64.roundRat ((F64.toRat x).1 * ((2^52 : Nat) : Int))
    ((F64.toRat x).2 * 2^52) (F64.signbit x != false) = x
  have hs : (F64.signbit x != false) = F64.signbit x := by cases F64.signbit x <;> rfl
  rw [hs, round_scale _ _ _ _ (Nat.ne_of_gt (toRat_den_pos x hx)), roundRat_toRat x hx]

def correction (ax ay h : F64) : F64 :=
  let hsquared := F64.mul h h
  let axsquared := F64.mul ax ax
  let corr := F64.sub
    (F64.add (F64.fma (F64.neg ay) ay (F64.sub hsquared axsquared))
      (F64.fma h h (F64.neg hsquared)))
    (F64.fma ax ax (F64.neg axsquared))
  F64.sub h (F64.div corr (F64.mul Fl64.two h))

def fastRoot : F64 := F64.ofBits 0x3e46a09e667f3bcd

theorem fastRoot_source : F64.sqrt (F64.div Fl64.eps Fl64.two) = .ok fastRoot := by
  decide

theorem abs_id (x : F64) (hs : F64.signbit x = false) : F64.abs x = x := by
  apply f64_ext
  rw [tb_abs]
  exact Nat.mod_eq_of_lt ((signbit_f x).mp hs)

def tail (ax ay scale : F64) : Jl F64 := do
  let h ← F64.sqrt (F64.muladd ax ax (F64.mul ay ay))
  return F64.mul (F64.mul (correction ax ay h) scale) F64.one

def scaled (ax ay : F64) : Jl F64 := do
  let sfm ← F64.sqrt F64.floatmin
  let shm ← F64.sqrt (F64.div F64.floatmax Fl64.two)
  let scale := F64.mul Fl64.eps sfm
  let (ax, ay, scale) :=
    if F64.lt shm ax then (F64.mul ax scale, F64.mul ay scale, F64.div F64.one scale)
    else if F64.lt ay sfm then (F64.div ax scale, F64.div ay scale, scale)
    else (ax, ay, F64.one)
  tail ax ay scale

def ordered (axu ax ay : F64) : Jl F64 := do
  let r ← F64.sqrt (F64.div Fl64.eps Fl64.two)
  if F64.le ay (F64.mul ax r) then return axu
  scaled ax ay

def prepared (axu ayu ax ay : F64) : Jl F64 := do
  if F64.isinf ax || F64.isinf ay then return Fl64.inf
  let (axu, ax, ay) := if F64.lt ax ay then (ayu, ay, ax) else (axu, ax, ay)
  ordered axu ax ay

theorem hypot_form (x y : F64) : Fl64.hypot x y =
    prepared (F64.abs x) (F64.abs y) (F64.div (F64.abs x) F64.one)
      (F64.div (F64.abs y) F64.one) := rfl

theorem hypot_fast_left (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (horder : F64.lt (F64.abs x) (F64.abs y) = false)
    (hsmall : F64.le (F64.abs y) (F64.mul (F64.abs x) fastRoot) = true) :
    Fl64.hypot x y = .ok (F64.abs x) := by
  have hax := Scale.abs_finite x hx
  have hay := Scale.abs_finite y hy
  rw [hypot_form, div_one _ hax, div_one _ hay]
  simp only [prepared, Scale.finite_not_inf _ hax, Scale.finite_not_inf _ hay,
    Bool.false_or, Bool.false_eq_true, horder, ite_false, ordered, fastRoot_source,
    Bind.bind, Pure.pure, Except.bind, Except.pure, hsmall, ite_true]

theorem hypot_fast_right (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (horder : F64.lt (F64.abs x) (F64.abs y) = true)
    (hsmall : F64.le (F64.abs x) (F64.mul (F64.abs y) fastRoot) = true) :
    Fl64.hypot x y = .ok (F64.abs y) := by
  have hax := Scale.abs_finite x hx
  have hay := Scale.abs_finite y hy
  rw [hypot_form, div_one _ hax, div_one _ hay]
  simp only [prepared, Scale.finite_not_inf _ hax, Scale.finite_not_inf _ hay,
    Bool.false_or, Bool.false_eq_true, horder, ite_false, ite_true, ordered, fastRoot_source,
    Bind.bind, Pure.pure, Except.bind, Except.pure, hsmall, ite_true]

end JuliaLean.Derived.Topic10.Group1.Epsilon

end
