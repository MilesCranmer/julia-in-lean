import JuliaLean.base.floatfuncs
import JuliaLean.Proofs.base.floatfuncs.Round

/-!
Float64 slice of the integer-rounding sandwich and monotonicity rows.  The
`MathCov` integer-rounding operator `roundM` on `Float64` is identified with
the shared binary64 `roundF`, whose exact value in every mode is the existing
theorem `JuliaLean.FloatFuncs.roundModesExact_proven`.  The remaining work is
pure integer arithmetic on `exactRound` and the exact order of finite floats.
-/

namespace JuliaLean.Proofs.Search.roundints.Rounding.SandwichPart2

open JuliaLean JuliaLean.Float JuliaLean.Promotion
open JuliaLean.FloatFuncs (Mode)

set_option maxRecDepth 32768

/-! ## Exact integer rounding -/

theorem sw_exactRound_sandwich (n : Int) (d : Nat) (m : Mode) :
    JuliaLean.FloatFuncs.exactRound n d .Down ≤ JuliaLean.FloatFuncs.exactRound n d m ∧
    JuliaLean.FloatFuncs.exactRound n d m ≤ JuliaLean.FloatFuncs.exactRound n d .Up := by
  cases m <;> simp only [JuliaLean.FloatFuncs.exactRound] <;> refine ⟨?_, ?_⟩ <;>
    (repeat' split) <;> omega

theorem sw_exactRound_mono (n1 n2 : Int) (d : Nat) (m : Mode) (hd : 0 < d)
    (h : n1 ≤ n2) :
    JuliaLean.FloatFuncs.exactRound n1 d m ≤ JuliaLean.FloatFuncs.exactRound n2 d m := by
  have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have e1 := Int.mul_ediv_add_emod n1 (d : Int)
  have e2 := Int.mul_ediv_add_emod n2 (d : Int)
  have a1 := Int.emod_nonneg n1 (show (d : Int) ≠ 0 by omega)
  have a2 := Int.emod_nonneg n2 (show (d : Int) ≠ 0 by omega)
  have b1 := Int.emod_lt_of_pos n1 hdI
  have b2 := Int.emod_lt_of_pos n2 hdI
  have hq : n1 / (d : Int) ≤ n2 / (d : Int) := Int.ediv_le_ediv hdI h
  have hs : (0 ≤ n1 / (d : Int) ∧ 0 ≤ (d : Int) * (n1 / (d : Int))) ∨
      (n1 / (d : Int) < 0 ∧ (d : Int) * (n1 / (d : Int)) ≤ -(d : Int)) := by
    by_cases h0 : 0 ≤ n1 / (d : Int)
    · exact Or.inl ⟨h0, Int.mul_nonneg (Int.le_of_lt hdI) h0⟩
    · refine Or.inr ⟨by omega, ?_⟩
      have hm := Int.mul_le_mul_of_nonneg_left
        (show n1 / (d : Int) ≤ -1 by omega) (Int.le_of_lt hdI)
      omega
  rcases (show n1 / (d : Int) = n2 / (d : Int) ∨ n1 / (d : Int) + 1 ≤ n2 / (d : Int) by
      omega) with heq | hlt
  · have hP : (d : Int) * (n1 / (d : Int)) = (d : Int) * (n2 / (d : Int)) := by
      rw [heq]
    cases m <;> simp only [JuliaLean.FloatFuncs.exactRound] <;> (repeat' split) <;> omega
  · cases m <;> simp only [JuliaLean.FloatFuncs.exactRound] <;> (repeat' split) <;> omega

theorem sw_exactRound_scale (n : Int) (d c : Nat) (hd : 0 < d) (hc : 0 < c) (m : Mode) :
    JuliaLean.FloatFuncs.exactRound (n * (c : Int)) (d * c) m =
      JuliaLean.FloatFuncs.exactRound n d m := by
  have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have hcI : (0 : Int) < (c : Int) := Int.natCast_pos.mpr hc
  have hcast : ((d * c : Nat) : Int) = (d : Int) * (c : Int) := Int.natCast_mul d c
  have hdm := Int.mul_ediv_add_emod n (d : Int)
  have hr0 : 0 ≤ n % (d : Int) := Int.emod_nonneg n (show (d : Int) ≠ 0 by omega)
  have hr1 : n % (d : Int) < (d : Int) := Int.emod_lt_of_pos n hdI
  have hqr : n * (c : Int) / ((d : Int) * (c : Int)) = n / (d : Int) ∧
      n * (c : Int) % ((d : Int) * (c : Int)) = n % (d : Int) * (c : Int) := by
    apply (Int.ediv_emod_unique (Int.mul_pos hdI hcI)).mpr
    refine ⟨?_, Int.mul_nonneg hr0 (Int.le_of_lt hcI),
      Int.mul_lt_mul_of_pos_right hr1 hcI⟩
    have he : ((d : Int) * (n / (d : Int)) + n % (d : Int)) * (c : Int) = n * (c : Int) := by
      rw [hdm]
    rw [Int.add_mul] at he
    rw [Int.mul_right_comm (d : Int) (c : Int) (n / (d : Int))]
    omega
  have c1 : (n % (d : Int) * (c : Int) = 0) ↔ (n % (d : Int) = 0) := by
    constructor
    · intro hz
      rcases Int.mul_eq_zero.mp hz with h' | h'
      · exact h'
      · omega
    · intro hz
      rw [hz, Int.zero_mul]
  have c2 : (2 * (n % (d : Int) * (c : Int)) < (d : Int) * (c : Int)) ↔
      (2 * (n % (d : Int)) < (d : Int)) := by
    rw [← Int.mul_assoc]
    exact Int.mul_lt_mul_right hcI
  have c3 : ((d : Int) * (c : Int) < 2 * (n % (d : Int) * (c : Int))) ↔
      ((d : Int) < 2 * (n % (d : Int))) := by
    rw [← Int.mul_assoc]
    exact Int.mul_lt_mul_right hcI
  have c4 : (n * (c : Int) < 0) ↔ (n < 0) := by
    constructor
    · intro hn
      by_cases hneg : n < 0
      · exact hneg
      · have := Int.mul_nonneg (show 0 ≤ n by omega) (Int.le_of_lt hcI)
        omega
    · intro hn
      have := Int.mul_lt_mul_of_pos_right hn hcI
      omega
  cases m <;>
    simp only [JuliaLean.FloatFuncs.exactRound, hcast, hqr.1, hqr.2, gt_iff_lt,
      c1, c2, c3, c4]

theorem sw_exactRound_cross_mono (n1 n2 : Int) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2)
    (h : n1 * (d2 : Int) ≤ n2 * (d1 : Int)) (m : Mode) :
    JuliaLean.FloatFuncs.exactRound n1 d1 m ≤ JuliaLean.FloatFuncs.exactRound n2 d2 m := by
  rw [← sw_exactRound_scale n1 d1 d2 h1 h2 m, ← sw_exactRound_scale n2 d2 d1 h2 h1 m,
    Nat.mul_comm d2 d1]
  exact sw_exactRound_mono _ _ (d1 * d2) m (Nat.mul_pos h1 h2) h

/-! ## Exact order of finite floats -/

theorem sw_good (T : FTy) : T.fmt.Good := by
  cases T
  · exact JuliaLean.Promotion.good_half
  · exact JuliaLean.Promotion.good_single
  · exact JuliaLean.Promotion.good_double

theorem sw_int_le_cancel_positive {a b c : Int} (hc : 0 < c) :
    a * c ≤ b * c ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    have hh := Int.mul_le_mul_of_nonneg_right (show b + 1 ≤ a by omega) (Int.le_of_lt hc)
    rw [Int.add_mul, Int.one_mul] at hh
    omega
  · intro h
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc)

theorem sw_key_of_integral {T : FTy} (a : FV T) (ha : a.isfinite = true) (z : Int)
    (hz : a.toRat.1 = z * (a.toRat.2 : Int)) : a.key = z * (T.fmt.den : Int) := by
  obtain ⟨hp, hk⟩ := Fl.toRat_key (sw_good T) a ha
  rw [hz, Int.mul_right_comm z (a.toRat.2 : Int) (T.fmt.den : Int)] at hk
  have hp' : (a.toRat.2 : Int) ≠ 0 := by
    have := Int.natCast_pos.mpr hp
    omega
  exact ((Int.mul_eq_mul_right_iff hp').mp hk).symm

theorem sw_le_of_integral {T : FTy} (a b : FV T) (ha : a.isfinite = true)
    (hb : b.isfinite = true) (za zb : Int)
    (hza : a.toRat.1 = za * (a.toRat.2 : Int)) (hzb : b.toRat.1 = zb * (b.toRat.2 : Int))
    (h : za ≤ zb) : MathCov.FP.le a b = true := by
  have hle : a.key ≤ b.key := by
    rw [sw_key_of_integral a ha za hza, sw_key_of_integral b hb zb hzb]
    exact Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)
  change (Fl.lt a b || Fl.eq a b) = true
  rw [Fl.lt_key (Fl.isnan_of_finite ha) (Fl.isnan_of_finite hb),
    Fl.eq_key (Fl.isnan_of_finite ha) (Fl.isnan_of_finite hb)]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem sw_rat_le_of_le {T : FTy} (a b : FV T) (ha : a.isfinite = true)
    (hb : b.isfinite = true) (h : MathCov.FP.le a b = true) :
    a.toRat.1 * (b.toRat.2 : Int) ≤ b.toRat.1 * (a.toRat.2 : Int) := by
  have hk : a.key ≤ b.key := by
    change (Fl.lt a b || Fl.eq a b) = true at h
    rw [Fl.lt_key (Fl.isnan_of_finite ha) (Fl.isnan_of_finite hb),
      Fl.eq_key (Fl.isnan_of_finite ha) (Fl.isnan_of_finite hb)] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  obtain ⟨_, hka⟩ := Fl.toRat_key (sw_good T) a ha
  obtain ⟨_, hkb⟩ := Fl.toRat_key (sw_good T) b hb
  have hD : (0 : Int) < (T.fmt.den : Int) := Int.natCast_pos.mpr (Fmt.den_pos T.fmt)
  have hP : (0 : Int) ≤ (a.toRat.2 : Int) * (b.toRat.2 : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h1 : a.toRat.1 * (b.toRat.2 : Int) * (T.fmt.den : Int) =
      a.key * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by
    rw [Int.mul_right_comm a.toRat.1 (b.toRat.2 : Int) (T.fmt.den : Int), hka,
      Int.mul_assoc]
  have h2 : b.toRat.1 * (a.toRat.2 : Int) * (T.fmt.den : Int) =
      b.key * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by
    rw [Int.mul_right_comm b.toRat.1 (a.toRat.2 : Int) (T.fmt.den : Int), hkb,
      Int.mul_assoc, Int.mul_comm (b.toRat.2 : Int) (a.toRat.2 : Int)]
  have h3 : a.key * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) ≤
      b.key * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) :=
    Int.mul_le_mul_of_nonneg_right hk hP
  rw [← h1, ← h2] at h3
  exact (sw_int_le_cancel_positive hD).mp h3

/-! ## Float64 bridge between `FV .f64` and the shared binary64 model -/

theorem sw_ofF64_bits (x : Float.F64) : (Fl.ofF64 x).toBits = Float.F64.toBits x := by
  simp [Fl.ofF64, Fl.ofBits, Fl.toBits, Float.F64.toBits,
    double, Fmt.width, Nat.mod_eq_of_lt x.isLt]

theorem sw_ofF64_ofBits (n : Nat) :
    Fl.ofF64 (Float.F64.ofBits n) = (Fl.ofBits n : FV .f64) := by
  simp [Fl.ofF64, Float.F64.ofBits, Float.F64.toBits, Fl.ofBits,
    FTy.fmt, double, Fmt.width]

theorem sw_ofF64_isnan (x : Float.F64) :
    (Fl.ofF64 x).isnan = Float.F64.isnan x := by
  simp [Fl.ofF64, Fl.isnan, Fl.expField, Fl.frac, Fl.ofBits, Fl.toBits,
    Float.F64.isnan, Float.F64.exponentField, Float.F64.fraction, Float.F64.toBits,
    double, Fmt.width, Fmt.emax, Nat.mod_eq_of_lt x.isLt]

theorem sw_ofF64_signbit (x : Float.F64) :
    (Fl.ofF64 x).signbit = Float.F64.signbit x := by
  simp [Fl.ofF64, Fl.signbit, Fl.ofBits, Fl.toBits, Float.F64.signbit,
    Float.F64.toBits, double, Fmt.width, Nat.mod_eq_of_lt x.isLt]

theorem sw_ofF64_isfinite (x : Float.F64) :
    (Fl.ofF64 x).isfinite = Float.F64.isfinite x := by
  simp [Fl.ofF64, Fl.isfinite, Fl.expField, Fl.ofBits, Fl.toBits,
    Float.F64.isfinite, Float.F64.exponentField, Float.F64.toBits,
    double, Fmt.width, Fmt.emax, Nat.mod_eq_of_lt x.isLt]

theorem sw_ofF64_expField (x : Float.F64) :
    (Fl.ofF64 x).expField = Float.F64.exponentField x := by
  simp only [Fl.expField, sw_ofF64_bits]
  rfl

theorem sw_ofF64_frac (x : Float.F64) :
    (Fl.ofF64 x).frac = Float.F64.fraction x := by
  simp only [Fl.frac, sw_ofF64_bits]
  rfl

theorem sw_ofF64_toRat (x : Float.F64) : (Fl.ofF64 x).toRat = Float.F64.toRat x := by
  simp only [Fl.toRat, sw_ofF64_isfinite, sw_ofF64_expField, sw_ofF64_frac, sw_ofF64_signbit]
  simp [Float.F64.toRat, double, Fmt.bias, Int.sub_sub]

theorem sw_raw_abs_bits (x : Float.F64) :
    Float.F64.toBits (Float.F64.abs x) = Float.F64.toBits x % 2 ^ 63 := by
  change (Float.F64.toBits x % 2 ^ 63) % 2 ^ 64 = Float.F64.toBits x % 2 ^ 63
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem sw_ofF64_iszero (x : Float.F64) :
    (Fl.ofF64 x).iszero = Float.F64.iszero x := by
  simp only [Fl.iszero, Fl.magnitude, sw_ofF64_bits, Float.F64.iszero, sw_raw_abs_bits]
  rfl

theorem sw_ofF64_eq (x y : Float.F64) :
    Fl.eq (Fl.ofF64 x) (Fl.ofF64 y) = Float.F64.eq x y := by
  simp only [Fl.eq, Float.F64.eq, sw_ofF64_isnan, sw_ofF64_iszero, sw_ofF64_bits]

theorem sw_ofF64_toF64 (x : FV .f64) : Fl.ofF64 (Fl.toF64 x) = x := by
  change Fl.ofF64 (Float.F64.ofBits x.toBits) = x
  exact (sw_ofF64_ofBits x.toBits).trans (Fl.ofBits_toBits x)

theorem sw_toF64_ofF64 (x : JuliaLean.Float.F64) :
    JuliaLean.Promotion.Fl.toF64 (JuliaLean.Promotion.Fl.ofF64 x) = x := by
  cases x with
  | ofFin bits =>
    have hbits : bits.val % 2 ^ 64 = bits.val := by
      apply Nat.mod_eq_of_lt
      simpa using bits.isLt
    apply BitVec.eq_of_toNat_eq
    simp [JuliaLean.Promotion.Fl.toF64, JuliaLean.Promotion.Fl.ofF64,
      JuliaLean.Promotion.Fl.toBits, JuliaLean.Promotion.Fl.ofBits,
      JuliaLean.Float.F64.ofBits, JuliaLean.Float.F64.toBits,
      JuliaLean.Promotion.double, JuliaLean.Promotion.Fmt.width, hbits]

theorem sw_toF64_isfinite (x : FV .f64) :
    Float.F64.isfinite (Fl.toF64 x) = x.isfinite := by
  rw [← sw_ofF64_isfinite, sw_ofF64_toF64]
  rfl

theorem sw_toF64_toRat (x : FV .f64) : Float.F64.toRat (Fl.toF64 x) = x.toRat := by
  rw [← sw_ofF64_toRat, sw_ofF64_toF64] <;> rfl

theorem sw_convert_same {f : Fmt} (x : Fl f) : (Fl.convert x : Fl f) = x := by
  simp only [Fl.convert, BEq.rfl, ite_true, Fl.ofBits_toBits]

theorem sw_toD (x : FV .f64) : MathCov.FP.toD x = Fl.toF64 x := by
  unfold MathCov.FP.toD
  erw [sw_convert_same x]

private theorem sw_toD_ofF64 (x : Float.F64) :
    MathCov.FP.toD (T := .f64) (Fl.ofF64 x) = x :=
  (sw_toD (Fl.ofF64 x)).trans (sw_toF64_ofF64 x)

theorem sw_ofD (y : Float.F64) : (MathCov.FP.ofD y : FV .f64) = Fl.ofF64 y := by
  unfold MathCov.FP.ofD
  erw [sw_convert_same (Fl.ofF64 y : FV .f64)]

theorem sw_roundI (X : Float.F64) (mode : Rounding) :
    MathCov.FP.roundI (T := .f64) (Fl.ofF64 X) mode = Fl.ofF64 (Float.F64.round X mode) := by
  unfold MathCov.FP.roundI
  simp only [sw_toD_ofF64, sw_ofD] <;> rfl

theorem sw_trunc (X : Float.F64) :
    MathCov.FP.trunc (T := .f64) (Fl.ofF64 X) = Fl.ofF64 (Float.F64.round X .RoundToZero) :=
  sw_roundI X .RoundToZero

theorem sw_floor (X : Float.F64) :
    MathCov.FP.floor (T := .f64) (Fl.ofF64 X) = Fl.ofF64 (Float.F64.floor X) :=
  sw_roundI X .RoundDown

theorem sw_add (A B : Float.F64) :
    MathCov.FP.add (T := .f64) (Fl.ofF64 A) (Fl.ofF64 B) = Fl.ofF64 (Float.F64.add A B) := by
  unfold MathCov.FP.add
  simp only [sw_toD_ofF64, sw_ofD] <;> rfl

theorem sw_sub (A B : Float.F64) :
    MathCov.FP.sub (T := .f64) (Fl.ofF64 A) (Fl.ofF64 B) = Fl.ofF64 (Float.F64.sub A B) := by
  unfold MathCov.FP.sub
  simp only [sw_toD_ofF64, sw_ofD] <;> rfl

theorem sw_mul (A B : Float.F64) :
    MathCov.FP.mul (T := .f64) (Fl.ofF64 A) (Fl.ofF64 B) = Fl.ofF64 (Float.F64.mul A B) := by
  unfold MathCov.FP.mul
  simp only [sw_toD_ofF64, sw_ofD] <;> rfl

theorem sw_eq (A B : Float.F64) :
    MathCov.FP.eq (T := .f64) (Fl.ofF64 A) (Fl.ofF64 B) = Float.F64.eq A B :=
  sw_ofF64_eq A B

theorem sw_copysign (A B : Float.F64) :
    MathCov.FP.copysign (T := .f64) (Fl.ofF64 A) (Fl.ofF64 B) =
      Fl.ofF64 (JuliaLean.MathFuncs.copysign A B) := by
  have hb : @Fl.toBits (FTy.fmt .f64) (Fl.ofF64 A) = Float.F64.toBits A := sw_ofF64_bits A
  have hs : @Fl.signbit (FTy.fmt .f64) (Fl.ofF64 B) = Float.F64.signbit B :=
    sw_ofF64_signbit B
  unfold MathCov.FP.copysign JuliaLean.MathFuncs.copysign
  rw [sw_ofF64_ofBits]
  simp only [Fl.magnitude, hb, hs] <;> rfl

theorem sw_two : (MathCov.FP.ofInt .f64 2 : FV .f64) = Fl.ofF64 (Float.F64.ofInt 2) := by
  first
  | decide +kernel
  | rfl

theorem sw_quarter :
    MathCov.FP.div (JuliaLean.Promotion.one .f64) (MathCov.FP.ofInt .f64 4) =
      (Fl.ofF64 (Float.F64.ofBits 0x3fd0000000000000) : FV .f64) := by
  first
  | decide +kernel
  | rfl

theorem sw_halfEps :
    MathCov.FP.epsOf (MathCov.FP.div (JuliaLean.Promotion.one .f64) (MathCov.FP.ofInt .f64 2)) =
      (Fl.ofF64 (Float.F64.eps (Float.F64.ofBits 0x3fe0000000000000)) : FV .f64) := by
  first
  | decide +kernel
  | rfl

/-- On `Float64`, every `MathCov` integer-rounding mode is the shared binary64
`roundF` of the same bits. -/
theorem sw_roundM (X : Float.F64) (m : Mode) :
    MathCov.FloatFuncs.roundM (T := .f64) (Fl.ofF64 X) m =
      Fl.ofF64 (JuliaLean.FloatFuncs.roundF X m) := by
  cases m with
  | Nearest => exact sw_roundI X .RoundNearest
  | ToZero => exact sw_roundI X .RoundToZero
  | Up => exact sw_roundI X .RoundUp
  | Down => exact sw_roundI X .RoundDown
  | FromZero =>
    show (if (Fl.ofF64 X).signbit = true then MathCov.FP.floor (T := .f64) (Fl.ofF64 X)
        else MathCov.FP.ceil (T := .f64) (Fl.ofF64 X)) =
      Fl.ofF64 (if Float.F64.signbit X = true then Float.F64.round X .RoundDown
        else Float.F64.round X .RoundUp)
    rw [sw_ofF64_signbit]
    cases Float.F64.signbit X
    · exact sw_roundI X .RoundUp
    · exact sw_roundI X .RoundDown
  | NearestTiesAway =>
    show (if MathCov.FP.eq (T := .f64) (Fl.ofF64 X) (MathCov.FP.trunc (T := .f64) (Fl.ofF64 X)) = true
        then MathCov.FP.trunc (T := .f64) (Fl.ofF64 X)
        else MathCov.FP.trunc (T := .f64) (MathCov.FP.sub
          (MathCov.FP.mul (MathCov.FP.ofInt .f64 2) (Fl.ofF64 X))
          (MathCov.FP.trunc (T := .f64) (Fl.ofF64 X)))) =
      Fl.ofF64 (if Float.F64.eq X (Float.F64.round X .RoundToZero) = true
        then Float.F64.round X .RoundToZero
        else Float.F64.round (Float.F64.sub (Float.F64.mul (Float.F64.ofInt 2) X)
          (Float.F64.round X .RoundToZero)) .RoundToZero)
    simp only [sw_trunc, sw_two, sw_mul, sw_sub, sw_eq]
    cases Float.F64.eq X (Float.F64.round X .RoundToZero) <;> rfl
  | NearestTiesUp =>
    show MathCov.FP.copysign (MathCov.FP.floor (MathCov.FP.add
        (MathCov.FP.add (T := .f64) (Fl.ofF64 X)
          (MathCov.FP.sub (MathCov.FP.div (JuliaLean.Promotion.one .f64) (MathCov.FP.ofInt .f64 4))
            (MathCov.FP.epsOf (MathCov.FP.div (JuliaLean.Promotion.one .f64)
              (MathCov.FP.ofInt .f64 2)))))
        (MathCov.FP.add (MathCov.FP.div (JuliaLean.Promotion.one .f64) (MathCov.FP.ofInt .f64 4))
          (MathCov.FP.epsOf (MathCov.FP.div (JuliaLean.Promotion.one .f64)
            (MathCov.FP.ofInt .f64 2)))))) (Fl.ofF64 X : FV .f64) =
      Fl.ofF64 (JuliaLean.MathFuncs.copysign (Float.F64.floor (Float.F64.add
        (Float.F64.add X (Float.F64.sub (Float.F64.ofBits 0x3fd0000000000000)
          (Float.F64.eps (Float.F64.ofBits 0x3fe0000000000000))))
        (Float.F64.add (Float.F64.ofBits 0x3fd0000000000000)
          (Float.F64.eps (Float.F64.ofBits 0x3fe0000000000000))))) X)
    rw [sw_quarter, sw_halfEps]
    simp only [sw_sub, sw_add, sw_floor, sw_copysign]
    rfl

/-- Exact value of every `MathCov` integer-rounding mode on finite `Float64`. -/
theorem sw_roundM_exact (x : FV .f64) (m : Mode) (hx : x.isfinite = true) :
    (MathCov.FloatFuncs.roundM x m).isfinite = true ∧
    (MathCov.FloatFuncs.roundM x m).toRat.1 =
      JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 m *
        ((MathCov.FloatFuncs.roundM x m).toRat.2 : Int) := by
  have hXf : Float.F64.isfinite (Fl.toF64 x) = true := (sw_toF64_isfinite x).trans hx
  obtain ⟨hf, -, hv⟩ := JuliaLean.FloatFuncs.roundModesExact_proven (Fl.toF64 x) m hXf
  rw [sw_toF64_toRat] at hv
  have hr : MathCov.FloatFuncs.roundM x m =
      Fl.ofF64 (JuliaLean.FloatFuncs.roundF (Fl.toF64 x) m) := by
    have h := sw_roundM (Fl.toF64 x) m
    rwa [sw_ofF64_toF64] at h
  rw [hr]
  constructor
  · exact (sw_ofF64_isfinite _).trans hf
  · erw [sw_ofF64_toRat]
    exact hv

/-! ## Float64 instances of the two rows -/

/-- `IntegerRoundSandwich` at `T = Float64`. -/
def IntegerRoundSandwichF64 : Prop :=
  ∀ (x : FV .f64) (mode : Mode), x.isfinite = true →
    MathCov.FP.le (MathCov.FloatFuncs.roundM x .Down) (MathCov.FloatFuncs.roundM x mode) = true ∧
    MathCov.FP.le (MathCov.FloatFuncs.roundM x mode) (MathCov.FloatFuncs.roundM x .Up) = true

/-- `IntegerRoundMonotone` at `T = Float64`. -/
def IntegerRoundMonotoneF64 : Prop :=
  ∀ (x y : FV .f64) (mode : Mode),
    x.isfinite = true → y.isfinite = true → MathCov.FP.le x y = true →
    MathCov.FP.le (MathCov.FloatFuncs.roundM x mode) (MathCov.FloatFuncs.roundM y mode) = true

theorem integerRoundSandwichF64_proven : IntegerRoundSandwichF64 := by
  intro x mode hx
  obtain ⟨hdf, hdv⟩ := sw_roundM_exact x .Down hx
  obtain ⟨hmf, hmv⟩ := sw_roundM_exact x mode hx
  obtain ⟨huf, huv⟩ := sw_roundM_exact x .Up hx
  have hs := sw_exactRound_sandwich x.toRat.1 x.toRat.2 mode
  exact ⟨sw_le_of_integral _ _ hdf hmf _ _ hdv hmv hs.1,
    sw_le_of_integral _ _ hmf huf _ _ hmv huv hs.2⟩

theorem integerRoundMonotoneF64_proven : IntegerRoundMonotoneF64 := by
  intro x y mode hx hy hxy
  obtain ⟨hxf, hxv⟩ := sw_roundM_exact x mode hx
  obtain ⟨hyf, hyv⟩ := sw_roundM_exact y mode hy
  have hc := sw_rat_le_of_le x y hx hy hxy
  have hdx := (Fl.toRat_key (sw_good .f64) x hx).1
  have hdy := (Fl.toRat_key (sw_good .f64) y hy).1
  exact sw_le_of_integral _ _ hxf hyf _ _ hxv hyv
    (sw_exactRound_cross_mono _ _ _ _ hdx hdy hc mode)

end JuliaLean.Proofs.Search.roundints.Rounding.SandwichPart2
