import JuliaLean.Core
import JuliaLean.Proofs.base.int
import JuliaLean.Proofs.base.checked
import JuliaLean.Proofs.base.float
import JuliaLean.Proofs.base.math
import JuliaLean.Proofs.base.intfuncs
import JuliaLean.base.operators
import JuliaLean.Registry.Types
import JuliaLean.base.rational
import JuliaLean.base.intfuncs
import JuliaLean.base.math
import JuliaLean.base.hashing
import JuliaLean.base.number
import JuliaLean.base.div
import JuliaLean.base.floatfuncs
import JuliaLean.base.complex
import JuliaLean.base.promotion
import JuliaLean.base.strings.io
import JuliaLean.Proofs.base.strings.util
import JuliaLean.base.iobuffer
import JuliaLean.base.bool
import JuliaLean.base.checked
import JuliaLean.base.essentials


/-!
# Properties of `base/rational.jl`

Each property states a documented rational-number contract or a previously
classified real Base behavior. Counterexamples use the source-mirrored models
in `JuliaLean.base.rational`.
-/

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational

@[simp] private theorem unsafeRationalTypeSource_id (T : Type) (n d : T) :
    unsafeRationalTypeSource (m := Id) T id id n d = (⟨n,d⟩ : Rational T) := rfl

@[simp] private theorem unsafeRationalSameSource_pair {T : Type} (n d : T) :
    unsafeRationalSameSource n d = (⟨n,d⟩ : Rational T) := rfl

local instance instDecidableEqExceptTJlErrorOption {α : Type} [DecidableEq α] : DecidableEq (ExceptT JlError Option α) :=
  inferInstanceAs (DecidableEq (Option (Except JlError α)))

namespace CoreLemmas

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.int

set_option maxRecDepth 4096

/-! ## Basic `IntTy`, `JInt`, and `uabs` Lemmas -/

theorem min_le_zero (t : IntTy) : t.min ≤ 0 := by
  cases t <;> decide

theorem zero_le_max (t : IntTy) : 0 ≤ t.max := by
  cases t <;> decide

theorem one_le_max (t : IntTy) : 1 ≤ t.max := by
  cases t <;> decide

theorem min_eq_zero_of_unsigned {t : IntTy} (hu : t.signed = false) : t.min = 0 := by
  cases t <;> simp_all [IntTy.signed, IntTy.min]

theorem neg_one_ge_min_of_signed {t : IntTy} (hs : t.signed = true) : t.min ≤ -1 := by
  cases t <;> simp_all [IntTy.signed, IntTy.min, IntTy.bits] <;> decide

theorem max_lt_neg_min_of_signed {t : IntTy} (hs : t.signed = true) : t.min = -(t.max + 1) := by
  cases t <;> simp_all [IntTy.signed, IntTy.min, IntTy.max, IntTy.bits]

theorem toUnsigned_signed (t : IntTy) : t.toUnsigned.signed = false := by
  cases t <;> rfl

theorem toUnsigned_min (t : IntTy) : t.toUnsigned.min = 0 := by
  cases t <;> decide

theorem natAbs_le_toUnsigned_max {t : IntTy} (x : JInt t) :
    (x.val.natAbs : Int) ≤ t.toUnsigned.max := by
  have hx := x.property
  cases t <;> simp_all [IntTy.min, IntTy.max, IntTy.toUnsigned, IntTy.bits, IntTy.signed] <;> omega

theorem promote_unsigned {t s : IntTy} (ht : t.signed = false) (hs : s.signed = false) :
    (t.promote s).signed = false := by
  cases t <;> cases s <;> simp_all [IntTy.signed, IntTy.promote, IntTy.bits]

theorem max_le_promote_left (t s : IntTy) : t.max ≤ (t.promote s).max := by
  cases t <;> cases s <;> decide

theorem max_le_promote_right (t s : IntTy) : s.max ≤ (t.promote s).max := by
  cases t <;> cases s <;> decide

theorem min_ge_promote_same_sign {t s : IntTy} (h : t.signed = s.signed) :
    (t.promote s).min ≤ t.min ∧ (t.promote s).min ≤ s.min := by
  cases t <;> cases s <;> simp_all [IntTy.signed, IntTy.promote, IntTy.min, IntTy.bits] <;> decide

theorem uabs_val {t : IntTy} (x : JInt t) :
    (JuliaLean.base.float.uabs x).val = (x.val.natAbs : Int) := by
  unfold JuliaLean.base.float.uabs
  by_cases hs : t.signed = true
  · simp only [hs, ↓reduceIte, JuliaLean.base.float.uabs_BitSigned]
    exact unsigned_abs_val hs x
  · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
    simp only [hu, Bool.false_eq_true, ↓reduceIte, JuliaLean.base.float.uabs_Integer]
    rw [remT_val, abs_val]
    have hx0 : 0 ≤ x.val := nonneg_of_unsigned hu x
    have hnot : ¬ (t.signed = true ∧ x.val = t.min) := by simp [hu]
    simp only [hnot, ↓reduceIte]
    have hrange : t.toUnsigned.min ≤ (x.val.natAbs : Int) ∧ (x.val.natAbs : Int) ≤ t.toUnsigned.max :=
      ⟨by rw [toUnsigned_min]; exact Int.natCast_nonneg _, natAbs_le_toUnsigned_max x⟩
    exact wrapInt_of_inRange t.toUnsigned (x.val.natAbs : Int) hrange

theorem convert_eq_ok_iff {t : IntTy} (n : Int) (z : JInt t) :
    JInt.convert (t.name) t n = .ok z ↔ (t.min ≤ n ∧ n ≤ t.max) ∧ z.val = n := by
  unfold JInt.convert
  by_cases h : t.min ≤ n ∧ n ≤ t.max
  · simp only [dif_pos h, Except.ok.injEq]
    constructor
    · intro hz; subst hz; exact ⟨h, rfl⟩
    · rintro ⟨_, rfl⟩; exact Subtype.ext rfl
  · simp only [dif_neg h, reduceCtorEq, false_iff]
    exact fun ⟨hc, _⟩ => h hc

theorem convert_of_fits {functionName : String} {t : IntTy} {n : Int} (h : t.min ≤ n ∧ n ≤ t.max) :
    JInt.convert functionName t n = .ok ⟨n, h⟩ := by
  simp [JInt.convert, dif_pos h]

theorem convert_of_not_fits {functionName : String} {t : IntTy} {n : Int} (h : ¬ (t.min ≤ n ∧ n ≤ t.max)) :
    JInt.convert functionName t n = .error (.inexactError functionName) := by
  simp [JInt.convert, dif_neg h]

theorem convert_val_self {t : IntTy} (x : JInt t) :
    JInt.convert (t.name) t x.val = .ok x := by
  simp [JInt.convert, dif_pos x.property]

/-! ## 2-adic Valuation (`cttz_int`) and `binaryGcd` / `gcd_BitInteger` / `lcmBits` -/

private theorem find?_map_succ_testBit (l : List Nat) (p : Nat) :
    (l.map Nat.succ).find? (fun i => p.testBit i) =
      (l.find? (fun i => (p / 2).testBit i)).map Nat.succ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.find?_cons, Nat.testBit_succ]
    cases (p / 2).testBit a <;> simp [ih]

private theorem find?_range_testBit (w : Nat) : ∀ (p : Nat), 0 < p → p < 2 ^ w →
    ∃ tz < w, (List.range w).find? (fun i => p.testBit i) = some tz ∧
      p = 2 ^ tz * (1 + 2 * (p / 2 ^ (tz + 1))) := by
  induction w with
  | zero => intro p hp0 hpw; simp at hpw; omega
  | succ w ih =>
    intro p hp0 hpw
    rw [List.range_succ_eq_map, List.find?_cons, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · simp only [h, Nat.zero_ne_one, decide_false, find?_map_succ_testBit]
      have hp2_pos : 0 < p / 2 := by omega
      have hp2_lt : p / 2 < 2 ^ w := by rw [Nat.pow_succ] at hpw; omega
      obtain ⟨tz, htz_lt, hfind, heq⟩ := ih (p / 2) hp2_pos hp2_lt
      rw [hfind]
      refine ⟨tz + 1, by omega, rfl, ?_⟩
      have hdiv : (p / 2) / 2 ^ (tz + 1) = p / 2 ^ (tz + 2) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2, ← Nat.pow_succ]
      rw [hdiv] at heq
      have hp_eq : p = 2 * (p / 2) := by omega
      have hpow_mul : 2 * (2 ^ tz * (1 + 2 * (p / 2 ^ (tz + 2)))) =
          2 ^ (tz + 1) * (1 + 2 * (p / 2 ^ (tz + 2))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ tz), ← Nat.pow_succ]
      conv => lhs; rw [hp_eq, heq, hpow_mul]
    · simp only [h, decide_true]
      refine ⟨0, by omega, rfl, ?_⟩
      simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one, Nat.one_mul]
      omega
private theorem cttz_int_eq_trailing_zeros {t : IntTy} (x : JInt t) :
    (JuliaLean.base.int.cttz_int x).val = (JuliaLean.base.int.trailing_zeros x).val := by
  have hval := trailing_zeros_val x
  have hle : ((List.range t.bits).find? (fun i => (pattern x).testBit i)).getD t.bits ≤ t.bits :=
    (trailing_spec x).1
  have hc : (JuliaLean.base.int.cttz_int x).val =
      (((List.range t.bits).find? (fun i => (pattern x).testBit i)).getD t.bits : Nat) := by
    unfold JuliaLean.base.int.cttz_int JuliaLean.C.jlCttzInt
    rw [← pattern_fromJInt]
    have hf : (fun i => pattern x / 2 ^ i % 2 == 1) = (fun i => (pattern x).testBit i) := by
      funext i
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases h : (pattern x / 2 ^ i % 2 == 1) <;> simp_all
    rw [hf, toJInt_ofNat_val]
    cases t <;> simp only [IntTy.bits] at hle <;> simp [wrapInt, IntTy.signed, IntTy.bits] <;> omega
  rw [hc, hval]

theorem cttz_factorization {t : IntTy} (x : JInt t) (hx : x.val ≠ 0) :
    let tz := (JuliaLean.base.int.cttz_int x).val.toNat
    tz < t.bits ∧
    ∃ q : Nat, x.val.natAbs = 2 ^ tz * q ∧ 0 < q ∧ q % 2 = 1 ∧
      (JuliaLean.base.int.shr_Int x (JuliaLean.base.int.lit .i64 tz)).val =
        if x.val < 0 then -(q : Int) else (q : Int) := by
  have hp_pos : 0 < pattern x := Decidable.byContradiction fun hle => by
    have hp0 : pattern x = 0 := by omega
    have hval := val_eq_wrap_pattern x
    rw [hp0] at hval
    have hw0 : wrapInt t 0 = 0 := by cases t <;> decide
    exact hx (hval.trans hw0)
  obtain ⟨tz, htz_lt, hfind, hpeq⟩ := find?_range_testBit t.bits (pattern x) hp_pos (pattern_lt x)
  have htz_eq : (JuliaLean.base.int.cttz_int x).val.toNat = tz := by
    rw [cttz_int_eq_trailing_zeros, trailing_zeros_val, hfind]
    rfl
  dsimp only
  rw [htz_eq]
  have hbits128 : t.bits ≤ 128 := by cases t <;> decide
  have hlit_tz : (JuliaLean.base.int.lit .i64 (tz : Int)).val = (tz : Int) := by
    rw [lit_val]
    exact wrapInt_of_inRange .i64 (tz : Int) (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  have hshr_val : (JuliaLean.base.int.shr_Int x (JuliaLean.base.int.lit .i64 (tz : Int))).val =
      x.val / ((2 ^ tz : Nat) : Int) := by
    have hsh := (shiftIntCount_proven t x (JuliaLean.base.int.lit .i64 (tz : Int))).1
    simp only [hlit_tz, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Int.natCast_pow] at hsh ⊢
    exact hsh
  refine ⟨htz_lt, ?_⟩
  let m := pattern x / 2 ^ (tz + 1)
  have hpeq' : pattern x = 2 ^ tz * (1 + 2 * m) := hpeq
  by_cases hneg : x.val < 0
  · have hpat_int : (pattern x : Int) = x.val + ((2 ^ t.bits : Nat) : Int) := by
      have hc := pattern_cast x
      have hbounds := val_bounds x
      cases t <;> simp only [IntTy.bits, IntTy.min, IntTy.max, IntTy.signed] at hc hbounds ⊢ <;> omega
    have hnatAbs_eq : x.val.natAbs + pattern x = 2 ^ t.bits := by omega
    have hpow_split : 2 ^ t.bits = 2 ^ tz * 2 ^ (t.bits - tz) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt htz_lt)]
    have hlt_rem : 1 + 2 * m < 2 ^ (t.bits - tz) := by
      have hlt := pattern_lt x
      rw [hpeq', hpow_split] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    let q := 2 ^ (t.bits - tz) - (1 + 2 * m)
    have hq_pos : 0 < q := by omega
    have h2_even : 2 ^ (t.bits - tz) % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, t.bits - tz = k + 1 := ⟨t.bits - tz - 1, by omega⟩
      rw [hk, Nat.pow_succ]
      omega
    have hq_odd : q % 2 = 1 := by omega
    have hx_abs : x.val.natAbs = 2 ^ tz * q := by
      dsimp only [q]
      rw [Nat.mul_sub_left_distrib, ← hpow_split, ← hpeq']
      omega
    refine ⟨q, hx_abs, hq_pos, hq_odd, ?_⟩
    rw [hshr_val, if_pos hneg]
    have hx_val : x.val = ((2 ^ tz : Nat) : Int) * (-(q : Int)) := by
      have h1 : (x.val.natAbs : Int) = -x.val := Int.ofNat_natAbs_of_nonpos (by omega)
      have h2 : (x.val.natAbs : Int) = ((2 ^ tz : Nat) : Int) * (q : Int) := by
        exact_mod_cast hx_abs
      rw [Int.mul_neg]
      omega
    rw [hx_val, Int.mul_ediv_cancel_left _ (by have := Nat.two_pow_pos tz; omega)]
  · have hx_nonneg : 0 ≤ x.val := by omega
    have hpat : pattern x = x.val.natAbs := by
      rw [pattern_of_nonneg x hx_nonneg]
      omega
    let q := 1 + 2 * m
    have hx_abs : x.val.natAbs = 2 ^ tz * q := by rw [← hpat, hpeq']
    refine ⟨q, hx_abs, by omega, by omega, ?_⟩
    rw [hshr_val, if_neg hneg]
    have hx_val : x.val = ((2 ^ tz : Nat) : Int) * (q : Int) := by
      have h1 : (x.val.natAbs : Int) = x.val := Int.natAbs_of_nonneg hx_nonneg
      have h2 : (x.val.natAbs : Int) = ((2 ^ tz : Nat) : Int) * (q : Int) := by
        exact_mod_cast hx_abs
      omega
    rw [hx_val, Int.mul_ediv_cancel_left _ (by have := Nat.two_pow_pos tz; omega)]

private theorem min_natAbs_even {t : IntTy} (hs : t.signed = true) :
    t.min.natAbs % 2 = 0 := by
  cases t <;> simp_all [IntTy.signed, IntTy.min, IntTy.bits] <;> decide

private theorem minBits_val {t : IntTy} (a b : JInt t) :
    (JuliaLean.base.intfuncs.minBits a b).val = min a.val b.val := by
  unfold JuliaLean.base.intfuncs.minBits JuliaLean.base.operators.min JuliaLean.base.int.ifelse
  rw [ltSame_eq]
  by_cases h : b.val < a.val <;> simp [h] <;> omega

private theorem coprime_two_pow_of_odd {q : Nat} (hq : q % 2 = 1) (k : Nat) :
    Nat.Coprime (2 ^ k) q := by
  apply Nat.Coprime.pow_left
  change Nat.gcd 2 q = 1
  rw [Nat.gcd_rec 2 q, hq, Nat.gcd_one_left]

private theorem gcd_two_pow_mul_odd (k a b : Nat) (hb : b % 2 = 1) :
    Nat.gcd (2 ^ k * a) b = Nat.gcd a b := by
  rw [Nat.gcd_comm, (coprime_two_pow_of_odd hb k).gcd_mul_left_cancel_right, Nat.gcd_comm]

private theorem gcd_odd_two_pow_mul (a k b : Nat) (ha : a % 2 = 1) :
    Nat.gcd a (2 ^ k * b) = Nat.gcd a b :=
  (coprime_two_pow_of_odd ha k).gcd_mul_left_cancel_right b

private theorem gcd_add_self_right (k m : Nat) : Nat.gcd (k + m) m = Nat.gcd k m := by
  rw [Nat.gcd_comm (k + m) m, Nat.gcd_rec m (k + m), Nat.add_mod_right, ← Nat.gcd_rec m k, Nat.gcd_comm]

private theorem gcd_absdiff_min (a b : Nat) :
    Nat.gcd (if a ≥ b then a - b else b - a) (min a b) = Nat.gcd a b := by
  by_cases h : a ≥ b
  · have hmin : min a b = b := Nat.min_eq_right h
    rw [if_pos h, hmin]
    have ha : a = (a - b) + b := (Nat.sub_add_cancel h).symm
    conv => rhs; rw [ha]
    exact (gcd_add_self_right (a - b) b).symm
  · have hle : a ≤ b := by omega
    have hmin : min a b = a := Nat.min_eq_left hle
    rw [if_neg h, hmin]
    have hb : b = (b - a) + a := (Nat.sub_add_cancel hle).symm
    rw [Nat.gcd_comm a b]
    conv => rhs; rw [hb]
    exact (gcd_add_self_right (b - a) a).symm

private theorem natAbs_sub_of_pos (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y).natAbs = if x.natAbs ≥ y.natAbs then x.natAbs - y.natAbs else y.natAbs - x.natAbs := by
  split <;> omega

private theorem min_natAbs_of_nonneg (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (min x y).natAbs = min x.natAbs y.natAbs := by
  rw [Int.min_def, Nat.min_def]; split <;> split <;> omega

private theorem absdiff_plus_min_lt (x y : Nat) (hx : 0 < x) (hy : 0 < y) :
    (if x ≥ y then x - y else y - x) + min x y < x + y := by
  rw [Nat.min_def]; split <;> split <;> omega
private theorem absdiff_branch_spec {t : IntTy} (a' b : JInt t)
    (ha'_pos : 0 < a'.val) (hb_pos : 0 < b.val) :
    let pair := if t.signed then
        JuliaLean.base.intfuncs.absdiff_Signed JuliaLean.base.int.sub JuliaLean.base.int.abs a' b
      else
        JuliaLean.base.intfuncs.absdiff_Unsigned JuliaLean.base.intfuncs.maxBits
          JuliaLean.base.intfuncs.minBits JuliaLean.base.int.sub a' b
    pair.1.val = ((a'.val - b.val).natAbs : Int) ∧
      (pair.1.val ≠ 0 → pair.2.val ≠ 0 ∧ pair.2.val.natAbs = pair.1.val.natAbs) := by
  dsimp only
  by_cases hs : t.signed = true
  · simp only [hs, ↓reduceIte]
    have ha'_prop := a'.property
    have hb_prop := b.property
    have hmin0 := min_le_zero t
    have hsub_fits : JuliaLean.Proofs.base.intfuncs.fits t (a'.val - b.val) :=
      ⟨by have := max_lt_neg_min_of_signed hs; omega, by omega⟩
    have habs_fits : JuliaLean.Proofs.base.intfuncs.fits t ((a'.val - b.val).natAbs : Int) :=
      ⟨by omega, by omega⟩
    obtain ⟨h1, h2⟩ := (JuliaLean.Proofs.base.intfuncs.absDifferenceExact_proven).2.1
      t a' b hs hsub_fits habs_fits
    refine ⟨h1, fun hnz => ?_⟩
    rw [h1, h2] at *
    exact ⟨by omega, rfl⟩
  · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
    simp only [hu, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, h2⟩ := (JuliaLean.Proofs.base.intfuncs.absDifferenceExact_proven).1 t a' b hu
    refine ⟨h1, fun hnz => ?_⟩
    rw [h1, h2] at *
    exact ⟨hnz, rfl⟩

private theorem shr_cttz_of_nonneg {t : IntTy} (absd d : JInt t)
    (habsd_nonneg : 0 ≤ absd.val) (habsd_nz : absd.val ≠ 0)
    (hd_nz : d.val ≠ 0) (hd_abs : d.val.natAbs = absd.val.natAbs) :
    let za' := (JuliaLean.base.int.cttz_int d).val.toNat
    za' < t.bits ∧ ∃ qa' : Nat, absd.val.natAbs = 2 ^ za' * qa' ∧
      0 < qa' ∧ qa' % 2 = 1 ∧
      (JuliaLean.base.int.shr_Int absd (JuliaLean.base.int.lit .i64 za')).val = (qa' : Int) := by
  dsimp only
  let za' := (JuliaLean.base.int.cttz_int d).val.toNat
  obtain ⟨htz_lt, qd, hqd_abs, hqd_pos, hqd_odd, _⟩ := cttz_factorization d hd_nz
  have habsd_fact : absd.val.natAbs = 2 ^ za' * qd := by rw [← hd_abs]; exact hqd_abs
  refine ⟨htz_lt, qd, habsd_fact, hqd_pos, hqd_odd, ?_⟩
  have hbits128 : t.bits ≤ 128 := by cases t <;> decide
  have hlit_za' : (JuliaLean.base.int.lit .i64 (za' : Int)).val = (za' : Int) := by
    rw [lit_val]
    exact wrapInt_of_inRange .i64 (za' : Int)
      (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  have hshr_val : (JuliaLean.base.int.shr_Int absd (JuliaLean.base.int.lit .i64 (za' : Int))).val =
      absd.val / ((2 ^ za' : Nat) : Int) := by
    have hsh := (shiftIntCount_proven t absd (JuliaLean.base.int.lit .i64 (za' : Int))).1
    simp only [hlit_za', Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Int.natCast_pow] at hsh ⊢
    exact hsh
  rw [hshr_val]
  have habsd_val : absd.val = ((2 ^ za' : Nat) : Int) * (qd : Int) := by
    rw [← Int.natAbs_of_nonneg habsd_nonneg]
    exact_mod_cast habsd_fact
  rw [habsd_val, Int.mul_ediv_cancel_left _ (by have := Nat.two_pow_pos za'; omega)]
private theorem binaryGcdLoop_spec {t : IntTy} (fuel : Nat) :
    ∀ (a b : JInt t) (za : Nat),
      0 ≤ a.val →
      0 < b.val →
      b.val.natAbs % 2 = 1 →
      a.val.natAbs + b.val.natAbs < fuel →
      (a.val ≠ 0 → za < t.bits ∧ ∃ qa : Nat, a.val.natAbs = 2 ^ za * qa ∧ 0 < qa ∧ qa % 2 = 1 ∧
        (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)).val = (qa : Int)) →
      (JuliaLean.base.intfuncs.binaryGcdLoop fuel a b za).val =
        (Nat.gcd a.val.natAbs b.val.natAbs : Int) := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ hfuel _
    exact absurd hfuel (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro a b za ha0 hb0 hodd_b hfuel hza
    unfold JuliaLean.base.intfuncs.binaryGcdLoop
    by_cases haz : a.val = 0
    · clear hza
      simp only [haz, ↓reduceIte, Int.natAbs_zero, Nat.gcd_zero_left]
      exact (Int.natAbs_of_nonneg (by omega)).symm
    · simp only [haz, ↓reduceIte]
      obtain ⟨hza_lt, qa, ha_abs, hqa_pos, hqa_odd, hshr⟩ := hza haz
      clear hza
      generalize ha'_eq : JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za) = a'
      rw [ha'_eq] at hshr
      have ha'_pos : 0 < a'.val := by omega
      have ha'_abs : a'.val.natAbs = qa := by omega
      have ha'_le : a'.val.natAbs ≤ a.val.natAbs := by
        rw [ha_abs, ha'_abs]
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos za)
      have hpair := absdiff_branch_spec a' b ha'_pos hb0
      generalize hpair_eq : (if t.signed then
          JuliaLean.base.intfuncs.absdiff_Signed JuliaLean.base.int.sub JuliaLean.base.int.abs a' b
        else
          JuliaLean.base.intfuncs.absdiff_Unsigned JuliaLean.base.intfuncs.maxBits
            JuliaLean.base.intfuncs.minBits JuliaLean.base.int.sub a' b) = pair at hpair ⊢
      rcases pair with ⟨absd, d⟩
      dsimp only at hpair ⊢
      generalize hb'_eq : JuliaLean.base.intfuncs.minBits a' b = b'
      have hb'_val : b'.val = min a'.val b.val := by rw [← hb'_eq]; exact minBits_val a' b
      have hb'_pos : 0 < b'.val := by rw [hb'_val]; omega
      have hb'_odd : b'.val.natAbs % 2 = 1 := by
        rw [hb'_val, Int.min_def]
        by_cases hle : a'.val ≤ b.val
        · simp only [if_pos hle, ha'_abs]; exact hqa_odd
        · simp only [if_neg hle]; exact hodd_b
      have habsd_nonneg : 0 ≤ absd.val := by rw [hpair.1]; exact Int.natCast_nonneg _
      have habsd_abs : absd.val.natAbs =
          if a'.val.natAbs ≥ b.val.natAbs then a'.val.natAbs - b.val.natAbs
          else b.val.natAbs - a'.val.natAbs := by
        have h1 : absd.val.natAbs = (a'.val - b.val).natAbs := by
          have := hpair.1; omega
        rw [h1]
        exact natAbs_sub_of_pos a'.val b.val (by omega) (by omega)
      have hb'_abs : b'.val.natAbs = min a'.val.natAbs b.val.natAbs := by
        rw [hb'_val]
        exact min_natAbs_of_nonneg a'.val b.val (by omega) (by omega)
      have hsum_lt : absd.val.natAbs + b'.val.natAbs < a.val.natAbs + b.val.natAbs := by
        rw [habsd_abs, hb'_abs]
        have hlt1 := absdiff_plus_min_lt a'.val.natAbs b.val.natAbs (by omega) (by omega)
        omega
      have hgcd_eq : Nat.gcd absd.val.natAbs b'.val.natAbs = Nat.gcd a.val.natAbs b.val.natAbs := by
        rw [habsd_abs, hb'_abs, gcd_absdiff_min, ha_abs, ← ha'_abs,
          gcd_two_pow_mul_odd za a'.val.natAbs b.val.natAbs hodd_b]
      have hza' : absd.val ≠ 0 → (JuliaLean.base.int.cttz_int d).val.toNat < t.bits ∧
          ∃ qa' : Nat, absd.val.natAbs = 2 ^ (JuliaLean.base.int.cttz_int d).val.toNat * qa' ∧
          0 < qa' ∧ qa' % 2 = 1 ∧
          (JuliaLean.base.int.shr_Int absd
            (JuliaLean.base.int.lit .i64 (JuliaLean.base.int.cttz_int d).val.toNat)).val = (qa' : Int) :=
        fun habsd_nz => shr_cttz_of_nonneg absd d habsd_nonneg habsd_nz
          (hpair.2 habsd_nz).1 (hpair.2 habsd_nz).2
      rw [ih absd b' (JuliaLean.base.int.cttz_int d).val.toNat habsd_nonneg hb'_pos hb'_odd
        (by omega) hza', hgcd_eq]

theorem binaryGcd_val {t : IntTy} (ain bin : JInt t)
    (ha0 : ain.val ≠ 0) (hb0 : bin.val ≠ 0)
    (hmin : t.signed = true → ain.val ≠ t.min) :
    (JuliaLean.base.intfuncs.binaryGcd ain bin hb0 hmin).val =
      (Nat.gcd ain.val.natAbs bin.val.natAbs : Int) := by
  unfold JuliaLean.base.intfuncs.binaryGcd
  dsimp only
  obtain ⟨hza_lt, qa, hqa_abs, hqa_pos, hqa_odd, _⟩ := cttz_factorization ain ha0
  obtain ⟨hzb_lt, qb, hqb_abs, hqb_pos, hqb_odd, hshr_b⟩ := cttz_factorization bin hb0
  generalize hza_eq : (JuliaLean.base.int.cttz_int ain).val.toNat = za at hza_lt hqa_abs ⊢
  generalize hzb_eq : (JuliaLean.base.int.cttz_int bin).val.toNat = zb at hzb_lt hqb_abs hshr_b ⊢
  generalize ha_eq : JuliaLean.base.int.abs ain = a
  generalize hs_eq : JuliaLean.base.int.shr_Int bin (JuliaLean.base.int.lit .i64 zb) = s at hshr_b ⊢
  generalize hb_eq : JuliaLean.base.int.abs s = b
  have ha_val : a.val = (ain.val.natAbs : Int) := by
    rw [← ha_eq, abs_val, if_neg (fun ⟨hs, hm⟩ => hmin hs hm)]
  have ha_pos : 0 < a.val := by
    rw [ha_val]
    exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha0)
  have ha_abs : a.val.natAbs = ain.val.natAbs := by omega
  have hs_abs : s.val.natAbs = qb := by
    by_cases hbn : bin.val < 0 <;> simp [hbn] at hshr_b <;> omega
  have hs_not_min : ¬ (t.signed = true ∧ s.val = t.min) := by
    rintro ⟨hs, hsm⟩
    have heven := min_natAbs_even hs
    rw [← hsm, hs_abs] at heven
    omega
  have hb_val : b.val = (qb : Int) := by
    rw [← hb_eq, abs_val, if_neg hs_not_min, hs_abs]
  have hb_pos : 0 < b.val := by omega
  have hb_abs : b.val.natAbs = qb := by omega
  have hb_odd : b.val.natAbs % 2 = 1 := by rw [hb_abs]; exact hqb_odd
  have hb_le : b.val.natAbs ≤ bin.val.natAbs := by
    rw [hb_abs, hqb_abs]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos zb)
  have hza_a : a.val ≠ 0 → za < t.bits ∧ ∃ qa' : Nat, a.val.natAbs = 2 ^ za * qa' ∧
      0 < qa' ∧ qa' % 2 = 1 ∧
      (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)).val = (qa' : Int) := by
    intro _
    refine ⟨hza_lt, qa, by rw [ha_abs]; exact hqa_abs, hqa_pos, hqa_odd, ?_⟩
    have hbits128 : t.bits ≤ 128 := by cases t <;> decide
    have hlit_za : (JuliaLean.base.int.lit .i64 (za : Int)).val = (za : Int) := by
      rw [lit_val]
      exact wrapInt_of_inRange .i64 (za : Int)
        (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
    have hshr_val : (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 (za : Int))).val =
        a.val / ((2 ^ za : Nat) : Int) := by
      have hsh := (shiftIntCount_proven t a (JuliaLean.base.int.lit .i64 (za : Int))).1
      simp only [hlit_za, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Int.natCast_pow] at hsh ⊢
      exact hsh
    rw [hshr_val]
    have ha_eq2 : a.val = ((2 ^ za : Nat) : Int) * (qa : Int) := by
      rw [ha_val]
      exact_mod_cast hqa_abs
    rw [ha_eq2, Int.mul_ediv_cancel_left _ (by have := Nat.two_pow_pos za; omega)]
  have hloop := binaryGcdLoop_spec (ain.val.natAbs + bin.val.natAbs + 1) a b za
    (by omega) hb_pos hb_odd (by omega) hza_a
  have hgcd_loop : Nat.gcd a.val.natAbs b.val.natAbs = Nat.gcd qa qb := by
    rw [ha_abs, hqa_abs, hb_abs, gcd_two_pow_mul_odd za qa qb hqb_odd]
  generalize hk_eq : min za zb = k
  generalize hbout_eq : JuliaLean.base.intfuncs.binaryGcdLoop (ain.val.natAbs + bin.val.natAbs + 1) a b za = b_out at hloop ⊢
  have hb_out_val : b_out.val = (Nat.gcd qa qb : Int) := by
    rw [hloop, hgcd_loop]
  have hk_lt : k < t.bits := by rw [← hk_eq]; exact Nat.lt_of_le_of_lt (Nat.min_le_left za zb) hza_lt
  have hpat_k : pattern (JuliaLean.base.int.lit .i64 (k : Int)) = k := by
    have hbits128 : t.bits ≤ 128 := by cases t <;> decide
    have hlit_k : (JuliaLean.base.int.lit .i64 (k : Int)).val = (k : Int) := by
      rw [lit_val]
      exact wrapInt_of_inRange .i64 (k : Int)
        (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
    rw [pattern_of_nonneg _ (by rw [hlit_k]; exact Int.natCast_nonneg _), hlit_k, Int.toNat_natCast]
  have hgcd_total : 2 ^ k * Nat.gcd qa qb = Nat.gcd ain.val.natAbs bin.val.natAbs := by
    rw [hqa_abs, hqb_abs]
    by_cases hle : za ≤ zb
    · have hk : k = za := by rw [← hk_eq]; exact Nat.min_eq_left hle
      have hzb_split : 2 ^ zb * qb = 2 ^ za * (2 ^ (zb - za) * qb) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hle]
      rw [hk, hzb_split, Nat.gcd_mul_left, gcd_odd_two_pow_mul qa (zb - za) qb hqa_odd]
    · have hle' : zb ≤ za := by omega
      have hk : k = zb := by rw [← hk_eq]; exact Nat.min_eq_right hle'
      have hza_split : 2 ^ za * qa = 2 ^ zb * (2 ^ (za - zb) * qa) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hle']
      rw [hk, hza_split, Nat.gcd_mul_left, gcd_two_pow_mul_odd (za - zb) qa qb hqb_odd]
  have hgcd_le_max : (Nat.gcd ain.val.natAbs bin.val.natAbs : Int) ≤ t.max := by
    have hdvd : Nat.gcd ain.val.natAbs bin.val.natAbs ≤ ain.val.natAbs :=
      Nat.gcd_le_left bin.val.natAbs (Int.natAbs_pos.mpr ha0)
    have hain_prop := ain.property
    by_cases hs : t.signed = true
    · have hne_min := hmin hs
      have hmax_eq := max_lt_neg_min_of_signed hs
      omega
    · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
      have := nonneg_of_unsigned hu ain
      omega
  change (JuliaLean.base.int.remT t (JuliaLean.base.int.shl_int b_out (JuliaLean.base.int.lit .i64 k))).val = _
  rw [remT_val, shl_int_val, wrapInt_wrapInt, hpat_k, hb_out_val]
  have hprod_eq : (Nat.gcd qa qb : Int) * (2 : Int) ^ k =
      (Nat.gcd ain.val.natAbs bin.val.natAbs : Int) := by
    rw [Int.mul_comm]
    exact_mod_cast hgcd_total
  rw [hprod_eq]
  exact wrapInt_of_inRange t _ ⟨Int.le_trans (min_le_zero t) (Int.natCast_nonneg _), hgcd_le_max⟩

theorem gcd_BitInteger_exact {t : IntTy} (a b : JInt t) :
    let g : Int := Nat.gcd a.val.natAbs b.val.natAbs
    (t.min ≤ g ∧ g ≤ t.max →
      ∃ r, JuliaLean.base.intfuncs.gcd_BitInteger a b = .ok r ∧ r.val = g) ∧
    (¬ (t.min ≤ g ∧ g ≤ t.max) →
      ∃ msg, JuliaLean.base.intfuncs.gcd_BitInteger a b = .error (.overflowError msg)) := by
  intro g
  unfold JuliaLean.base.intfuncs.gcd_BitInteger
  by_cases ha : a.val = 0
  · rw [dif_pos ha]
    have hg : g = if b.val < 0 then -b.val else b.val := by
      dsimp only [g]
      rw [ha, Int.natAbs_zero, Nat.gcd_zero_left]
      omega
    have habs := JuliaLean.Proofs.base.checked.absExact t b
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at habs
    rw [← hg] at habs
    by_cases hfit : t.min ≤ g ∧ g ≤ t.max
    · simp only [if_pos hfit] at habs
      exact ⟨fun _ => habs, fun h => absurd hfit h⟩
    · simp only [if_neg hfit] at habs
      refine ⟨fun h => absurd h hfit, fun _ => ?_⟩
      cases hcall : JuliaLean.base.checked.checkedAbsBits b with
      | ok _ => rw [hcall] at habs; contradiction
      | error e =>
        rw [hcall] at habs
        cases e <;> first | contradiction | exact ⟨_, rfl⟩
  · rw [dif_neg ha]
    by_cases hb : b.val = 0
    · rw [dif_pos hb]
      have hg : g = if a.val < 0 then -a.val else a.val := by
        dsimp only [g]
        rw [hb, Int.natAbs_zero, Nat.gcd_zero_right]
        omega
      have habs := JuliaLean.Proofs.base.checked.absExact t a
      unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at habs
      rw [← hg] at habs
      by_cases hfit : t.min ≤ g ∧ g ≤ t.max
      · simp only [if_pos hfit] at habs
        exact ⟨fun _ => habs, fun h => absurd hfit h⟩
      · simp only [if_neg hfit] at habs
        refine ⟨fun h => absurd h hfit, fun _ => ?_⟩
        cases hcall : JuliaLean.base.checked.checkedAbsBits a with
        | ok _ => rw [hcall] at habs; contradiction
        | error e =>
          rw [hcall] at habs
          cases e <;> first | contradiction | exact ⟨_, rfl⟩
    · rw [dif_neg hb]
      by_cases hm : t.signed = true ∧ a.val = t.min
      · rw [dif_pos hm]
        by_cases he : a.val = b.val
        · rw [dif_pos he]
          have hnot_fit : ¬ (t.min ≤ g ∧ g ≤ t.max) := by
            dsimp only [g]
            rw [← he, Nat.gcd_self, hm.2]
            have := max_lt_neg_min_of_signed hm.1
            have := min_le_zero t
            omega
          exact ⟨fun h => absurd h hnot_fit, fun _ => ⟨"", rfl⟩⟩
        · rw [dif_neg he]
          have hb_not_min : t.signed = true → b.val ≠ t.min :=
            fun _ h => he (hm.2.trans h.symm)
          have hval := binaryGcd_val b a hb ha hb_not_min
          rw [Nat.gcd_comm] at hval
          let r := JuliaLean.base.intfuncs.binaryGcd b a ha hb_not_min
          have hfit : t.min ≤ g ∧ g ≤ t.max := by
            dsimp only [g]
            rw [← hval]
            exact r.property
          exact ⟨fun _ => ⟨r, rfl, hval⟩, fun h => absurd hfit h⟩
      · rw [dif_neg hm]
        have ha_not_min : t.signed = true → a.val ≠ t.min :=
          fun hs h => hm ⟨hs, h⟩
        have hval := binaryGcd_val a b ha hb ha_not_min
        let r := JuliaLean.base.intfuncs.binaryGcd a b hb ha_not_min
        have hfit : t.min ≤ g ∧ g ≤ t.max := by
          dsimp only [g]
          rw [← hval]
          exact r.property
        exact ⟨fun _ => ⟨r, rfl, hval⟩, fun h => absurd hfit h⟩

theorem lcmBits_exact {t : IntTy} (a b : JInt t) :
    let l : Int := Nat.lcm a.val.natAbs b.val.natAbs
    (t.min ≤ l ∧ l ≤ t.max →
      ∃ r, JuliaLean.base.intfuncs.lcmBits a b = .ok r ∧ r.val = l) ∧
    (¬ (t.min ≤ l ∧ l ≤ t.max) →
      ∃ msg, JuliaLean.base.intfuncs.lcmBits a b = .error (.overflowError msg)) := by
  intro l
  unfold JuliaLean.base.intfuncs.lcmBits JuliaLean.base.intfuncs.lcm_Integer
    JuliaLean.base.intfuncs.bitsOps JuliaLean.base.intfuncs.bitOps
  dsimp only
  by_cases h0 : a.val = 0 ∨ b.val = 0
  · simp only [h0, ↓reduceIte]
    have hl0 : l = 0 := by
      dsimp only [l]
      rcases h0 with ha | hb
      · rw [ha, Int.natAbs_zero, Nat.lcm_zero_left]; rfl
      · rw [hb, Int.natAbs_zero, Nat.lcm_zero_right]; rfl
    have hfit0 : t.min ≤ l ∧ l ≤ t.max := by
      rw [hl0]; exact ⟨min_le_zero t, zero_le_max t⟩
    have hlit0 : (JuliaLean.base.int.lit t 0).val = 0 := by
      rw [lit_val]; exact wrapInt_of_inRange t 0 ⟨min_le_zero t, zero_le_max t⟩
    exact ⟨fun _ => ⟨JuliaLean.base.int.lit t 0, rfl, hlit0.trans hl0.symm⟩,
      fun h => absurd hfit0 h⟩
  · simp only [h0, ↓reduceIte]
    have ha0 : a.val ≠ 0 := fun h => h0 (Or.inl h)
    have hb0 : b.val ≠ 0 := fun h => h0 (Or.inr h)
    have hgcd := gcd_BitInteger_exact b a
    let gNat := Nat.gcd b.val.natAbs a.val.natAbs
    have hg_pos : 0 < gNat := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hb0)
    by_cases hg_fit : t.min ≤ (gNat : Int) ∧ (gNat : Int) ≤ t.max
    · obtain ⟨d, hd_ok, hd_val⟩ := hgcd.1 hg_fit
      simp only [hd_ok, Bind.bind, Except.bind]
      have hd_pos : 0 < d.val := by rw [hd_val]; exact Int.natCast_pos.mpr hg_pos
      have hdiv_no_err : ¬ (d.val = 0 ∨ (t.signed = true ∧ b.val = t.min ∧ d.val = -1)) := by omega
      have hdiv_eq := divSame_eq b d
      rw [if_neg hdiv_no_err] at hdiv_eq
      simp only [hdiv_eq, Bind.bind, Except.bind]
      generalize hq_eq : JuliaLean.base.int.lit t (b.val.tdiv d.val) = q
      have hq_val : q.val = b.val.tdiv (gNat : Int) := by
        rw [← hq_eq, lit_of_fits (tdiv_fits b d (by omega) (by omega)), hd_val]
      have hq_abs : q.val.natAbs = b.val.natAbs / gNat := by
        rw [hq_val, Int.natAbs_tdiv, Int.natAbs_natCast]
        rfl
      have hl_abs : (a.val * q.val).natAbs = Nat.lcm a.val.natAbs b.val.natAbs := by
        rw [Int.natAbs_mul, hq_abs, Nat.lcm]
        have hdvd : gNat ∣ b.val.natAbs := Nat.gcd_dvd_left b.val.natAbs a.val.natAbs
        have hmul_div : a.val.natAbs * (b.val.natAbs / gNat) =
            (a.val.natAbs * b.val.natAbs) / gNat :=
          (Nat.mul_div_assoc a.val.natAbs hdvd).symm
        rw [hmul_div]
        congr 1
        exact Nat.gcd_comm b.val.natAbs a.val.natAbs
      have hmul := JuliaLean.Proofs.base.checked.mulExact t a q
      unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmul
      by_cases hmul_fit : t.min ≤ a.val * q.val ∧ a.val * q.val ≤ t.max
      · simp only [if_pos hmul_fit] at hmul
        obtain ⟨prod, hprod_ok, hprod_val⟩ := hmul
        rw [hprod_ok]; dsimp only
        have habs := JuliaLean.Proofs.base.checked.absExact t prod
        unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at habs
        have habs_eq : (if prod.val < 0 then -prod.val else prod.val) = l := by
          dsimp only [l]
          rw [← hl_abs, ← hprod_val]
          omega
        rw [habs_eq] at habs
        by_cases hl_fit : t.min ≤ l ∧ l ≤ t.max
        · simp only [if_pos hl_fit] at habs
          exact ⟨fun _ => habs, fun h => absurd hl_fit h⟩
        · simp only [if_neg hl_fit] at habs
          refine ⟨fun h => absurd h hl_fit, fun _ => ?_⟩
          cases hcall : JuliaLean.base.checked.checkedAbsBits prod with
          | ok _ => rw [hcall] at habs; contradiction
          | error e =>
            rw [hcall] at habs
            cases e <;> first | contradiction | exact ⟨_, rfl⟩
      · simp only [if_neg hmul_fit] at hmul
        have hnot_l_fit : ¬ (t.min ≤ l ∧ l ≤ t.max) := by
          intro ⟨_, hl_max⟩
          apply hmul_fit
          have hl_eq : l = ((a.val * q.val).natAbs : Int) := by
            dsimp only [l]; rw [← hl_abs]
          by_cases hs : t.signed = true
          · have hmin_eq := max_lt_neg_min_of_signed hs
            omega
          · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
            have hmin0 := min_eq_zero_of_unsigned hu
            have ha_nn := nonneg_of_unsigned hu a
            have hq_nn := nonneg_of_unsigned hu q
            have hprod_nn : 0 ≤ a.val * q.val := Int.mul_nonneg ha_nn hq_nn
            omega
        refine ⟨fun h => absurd h hnot_l_fit, fun _ => ?_⟩
        cases hcall : JuliaLean.base.checked.checkedMulBits a q with
        | ok _ => rw [hcall] at hmul; contradiction
        | error e =>
          rw [hcall] at hmul
          cases e <;> first | contradiction | exact ⟨_, rfl⟩
    · obtain ⟨msg, hd_err⟩ := hgcd.2 hg_fit
      simp only [hd_err, Bind.bind, Except.bind]
      have hnot_l_fit : ¬ (t.min ≤ l ∧ l ≤ t.max) := by
        intro ⟨_, hl_max⟩
        apply hg_fit
        refine ⟨Int.le_trans (min_le_zero t) (Int.natCast_nonneg _), ?_⟩
        have hdvd_lcm : gNat ∣ Nat.lcm a.val.natAbs b.val.natAbs :=
          Nat.dvd_trans (Nat.gcd_dvd_right b.val.natAbs a.val.natAbs)
            (Nat.dvd_lcm_left a.val.natAbs b.val.natAbs)
        have hpos_lcm : 0 < Nat.lcm a.val.natAbs b.val.natAbs :=
          Nat.lcm_pos (Int.natAbs_pos.mpr ha0) (Int.natAbs_pos.mpr hb0)
        have hle_lcm : gNat ≤ Nat.lcm a.val.natAbs b.val.natAbs :=
          Nat.le_of_dvd hpos_lcm hdvd_lcm
        dsimp only [l] at hl_max
        omega
      exact ⟨fun h => absurd h hnot_l_fit, fun _ => ⟨msg, rfl⟩⟩

end CoreLemmas

end JuliaLean.Proofs.base.rational
