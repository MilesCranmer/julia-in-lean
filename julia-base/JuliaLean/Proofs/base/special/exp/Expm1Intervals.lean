import JuliaLean.Proofs.base.special.exp.Expm1Arithmetic

namespace JuliaLean.Proofs.base.special.exp.Expm1Intervals

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.Proofs.RemainingGaps
open scoped Rat

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

abbrev value {f : Fmt} (x : Fl f) : Rat := x.toRat.1 /. (x.toRat.2 : Int)

theorem div_le {a b c d : Int} (hb : 0 < b) (hd : 0 < d) :
    a /. b ≤ c /. d ↔ a*d ≤ c*b := by
  rw [Rat.le_iff_sub_nonneg, Rat.divInt_sub_divInt _ _ (by omega) (by omega),
    Rat.divInt_nonneg_iff_of_pos_right (Int.mul_pos hd hb)]
  omega

theorem div_lt {a b c d : Int} (hb : 0 < b) (hd : 0 < d) :
    a /. b < c /. d ↔ a*d < c*b := by
  rw [← Rat.not_le, div_le hd hb]
  omega

theorem round_near_pow (T : FTy) (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (e : Nat) (he : e ≤ T.fmt.sb) (hcap : n.natAbs < d*2^e) :
    let r : FV T := Fl.roundRat n d s
    let eps : Rat := 1 /. ((2^(T.fmt.sb + 2 - e) : Nat) : Int)
    r.isfinite = true ∧ -(eps) ≤ value r - n /. (d : Int) ∧
      value r - n /. (d : Int) ≤ eps := by
  let r : FV T := Fl.roundRat n d s
  let S : Nat := 2^(T.fmt.sb + 2 - e)
  let A := r.toRat.1
  let D := r.toRat.2
  have hdI : 0 < (d : Int) := Int.natCast_pos.mpr hd
  obtain ⟨hf, herr⟩ := RoundBound.round_error_below_pow T n d s e hd he hcap
  refine ⟨hf, ?_⟩
  have hD : 0 < D := finite_denominator_positive r hf
  have hS : 0 < (S : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hdD : 0 < (d : Int)*(D : Int) := Int.mul_pos hdI (Int.natCast_pos.mpr hD)
  change S*(A*(d : Int)-n*D).natAbs ≤ d*D at herr
  have hbI : (S : Int)*((A*(d : Int)-n*D).natAbs : Int) ≤ (d : Int)*D := by
    simpa only [Int.natCast_mul] using Int.ofNat_le.mpr herr
  have hi := Int.mul_le_mul_of_nonneg_left
    (show A*(d : Int)-n*D ≤ ((A*(d : Int)-n*D).natAbs : Int) by omega) (Int.le_of_lt hS)
  have lo := Int.mul_le_mul_of_nonneg_left
    (show -((A*(d : Int)-n*D).natAbs : Int) ≤ A*(d : Int)-n*D by omega) (Int.le_of_lt hS)
  change -(1 /. (S : Int)) ≤ (A /. (D : Int)) - n /. (d : Int) ∧
    (A /. (D : Int)) - n /. (d : Int) ≤ 1 /. (S : Int)
  rw [Rat.neg_divInt, Rat.divInt_sub_divInt _ _ (by omega) (by omega)]
  rw [div_le hS _, div_le _ hS]
  · simp only [Int.mul_comm (D : Int) d, Int.neg_mul, Int.one_mul,
      Int.mul_comm (A*(d : Int)-n*D) (S : Int)]
    rw [Int.mul_neg] at lo
    constructor <;> omega
  all_goals simpa only [Int.mul_comm] using hdD

theorem round_near (T : FTy) (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (hL : -4 < n /. (d : Int)) (hU : n /. (d : Int) < 4) :
    let r : FV T := Fl.roundRat n d s
    let eps : Rat := 1 /. ((2^T.fmt.sb : Nat) : Int)
    r.isfinite = true ∧ -(eps) ≤ value r - n /. (d : Int) ∧
      value r - n /. (d : Int) ≤ eps := by
  have hdI : 0 < (d : Int) := Int.natCast_pos.mpr hd
  have hfour : ((-4 : Int) /. 1) = (-4 : Rat) := by decide
  have h' : (-4 : Int) /. 1 < n /. (d : Int) := hfour ▸ hL
  have hL := (div_lt (show (0 : Int) < 1 by decide) hdI).mp h'
  have hU := (div_lt (a := n) (c := 4) hdI (show (0 : Int) < 1 by decide)).mp hU
  have he : 2 ≤ T.fmt.sb := by cases T <;> decide
  simpa only [Nat.add_sub_cancel] using round_near_pow T n d s hd 2 he (by omega)

theorem mul64_near_256 (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hl : -256 < value x * value y) (hu : value x * value y < 256) :
    let r := FP.mul x y
    r.isfinite = true ∧ -(1 /. 70368744177664) ≤ value r - value x * value y ∧
      value r - value x * value y ≤ 1 /. 70368744177664 := by
  let n := x.toRat.1*y.toRat.1
  let d := x.toRat.2*y.toRat.2
  have hd := Nat.mul_pos (finite_denominator_positive x hx) (finite_denominator_positive y hy)
  have hdI : 0 < (d : Int) := Int.natCast_pos.mpr hd
  have hmul : value x * value y = n /. (d : Int) := by
    simp only [value, Rat.divInt_mul_divInt, Int.natCast_mul, n, d]
  rw [hmul] at hl hu
  have hneg : ((-256 : Int) /. 1) = (-256 : Rat) := by decide
  rw [← hneg] at hl
  have hL := (div_lt (show (0 : Int) < 1 by decide) hdI).mp hl
  have hU := (div_lt (a := n) (c := 256) hdI (show (0 : Int) < 1 by decide)).mp hu
  rw [Expm1Arithmetic.mul64_eq_roundRat x y hx hy, hmul]
  exact round_near_pow .f64 n d _ hd 8 (by decide) (by omega)

def Near {f : Fmt} (x : Fl f) (v e : Rat) : Prop :=
  x.isfinite = true ∧ -e ≤ value x - v ∧ value x - v ≤ e

abbrev eps32 : Rat := 1 /. 8388608
abbrev eps64 : Rat := 1 /. 4503599627370496

theorem mul_ideal {f : Fmt} (x y : Fl f) :
    value x * value y = (x.toRat.1*y.toRat.1) /. ((x.toRat.2*y.toRat.2 : Nat) : Int) := by
  simp only [value, Rat.divInt_mul_divInt, Int.natCast_mul]

theorem div64_near (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hyn : 0 < y.toRat.1) (hl : -4 < value x / value y) (hu : value x / value y < 4) :
    Near (FP.div x y) (value x / value y) eps64 := by
  let n := x.toRat.1*(y.toRat.2 : Int)
  let d := x.toRat.2*y.toRat.1.natAbs
  have hd := Nat.mul_pos (finite_denominator_positive x hx) (show 0 < y.toRat.1.natAbs by omega)
  have hi : value x / value y = n /. (d : Int) := by
    simp only [value, Rat.div_def, Rat.inv_divInt, Rat.divInt_mul_divInt, n, d, Int.natCast_mul,
      Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hyn)]
  rw [hi, Expm1Arithmetic.div64_eq_roundRat_positive x y hx hy hyn]
  exact round_near .f64 n d _ hd (hi ▸ hl) (hi ▸ hu)

theorem add_ideal {f : Fmt} (x y : Fl f) (hx : x.isfinite = true)
    (hy : y.isfinite = true) :
    value x + value y = (x.toRat.1*(y.toRat.2 : Int) + y.toRat.1*(x.toRat.2 : Int)) /.
      ((x.toRat.2*y.toRat.2 : Nat) : Int) := by
  have hd := finite_denominator_positive x hx
  have he := finite_denominator_positive y hy
  simp only [value, Rat.divInt_add_divInt _ _ (by omega : (x.toRat.2 : Int) ≠ 0)
    (by omega : (y.toRat.2 : Int) ≠ 0), Int.natCast_mul]

theorem mul32_near (x y : FV .f32) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hl : -4 < value x * value y) (hu : value x * value y < 4) :
    Near (FP.mul x y) (value x * value y) eps32 := by
  rw [RoundBound.mul32_eq_roundRat x y hx hy, mul_ideal]
  rw [mul_ideal] at hl hu
  exact round_near .f32 _ _ _ (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)) hl hu

theorem mul64_near (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hl : -4 < value x * value y) (hu : value x * value y < 4) :
    Near (FP.mul x y) (value x * value y) eps64 := by
  rw [Expm1Arithmetic.mul64_eq_roundRat x y hx hy, mul_ideal]
  rw [mul_ideal] at hl hu
  exact round_near .f64 _ _ _ (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)) hl hu

theorem add64_near (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hl : -4 < value x + value y) (hu : value x + value y < 4) :
    Near (FP.add x y) (value x + value y) eps64 := by
  rw [Expm1Arithmetic.add64_eq_roundRat x y hx hy, add_ideal x y hx hy]
  rw [add_ideal x y hx hy] at hl hu
  exact round_near .f64 _ _ _ (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)) hl hu

theorem fma_ideal {f : Fmt} (x y z : Fl f) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (hz : z.isfinite = true) :
    value x * value y + value z =
      (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) + z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)) /.
        ((x.toRat.2*y.toRat.2*z.toRat.2 : Nat) : Int) := by
  have hd := Nat.mul_pos (finite_denominator_positive x hx) (finite_denominator_positive y hy)
  have he := finite_denominator_positive z hz
  rw [mul_ideal]
  unfold value
  rw [Rat.divInt_add_divInt _ _ (by omega) (by omega)]
  simp only [Int.natCast_mul]

theorem fma32_near (x y z : FV .f32) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hl : -4 < value x * value y + value z)
    (hu : value x * value y + value z < 4) :
    Near (FP.fma x y z) (value x * value y + value z) eps32 := by
  obtain ⟨s, hs⟩ := RoundBound.fma32_eq_roundRat x y z hx hy hz
  rw [hs, fma_ideal x y z hx hy hz]
  rw [fma_ideal x y z hx hy hz] at hl hu
  exact round_near .f32 _ _ s (Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)) (finite_denominator_positive z hz)) hl hu

open RoundTrip in
theorem widen16_value (x : FV .f16) (hx : x.isfinite = true) :
    (FP.conv x : FV .f32).isfinite = true ∧ value (FP.conv x : FV .f32) = value x := by
  let y : FV .f32 := FP.conv x
  have hs := (decodedSignificand_bounds x).1
  have hk := decodedScale_bounds .f16 x hx
  change decodedSignificand x < 2^11 at hs
  change -24 ≤ decodedScale x ∧ decodedScale x+15+10 < 31 at hk
  have h := RoundBound.round_dyadic_exact .f32 x.signbit (decodedSignificand x) (decodedScale x)
    (by change decodedSignificand x < 2^24; omega)
    (by change -149 ≤ decodedScale x; omega)
    (by change decodedScale x+23+1 < 128; omega)
  simp only [← toRat_dyadic x hx] at h
  have hy : y = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
    have hfmt : single ≠ half := by decide
    have hn : Fl.isnan (f := half) x = false := DivisionZero.finite_not_nan x hx
    have hi : Fl.isinf (f := half) x = false := DivisionZero.finite_not_inf x hx
    change Fl.convert (f := single) (g := half) x = _
    simp only [Fl.convert, beq_iff_eq, hfmt, hn, hi, Bool.false_eq_true, ite_false]
    rfl
  rw [← hy] at h
  have hd : (y.toRat.2 : Int) ≠ 0 :=
    Int.ne_of_gt (Int.natCast_pos.mpr (finite_denominator_positive y h.1))
  have he : (x.toRat.2 : Int) ≠ 0 :=
    Int.ne_of_gt (Int.natCast_pos.mpr (finite_denominator_positive x hx))
  exact ⟨h.1, (Rat.divInt_eq_divInt_iff hd he).mpr h.2⟩

theorem widen32_value (x : FV .f32) (hx : x.isfinite = true) :
    (FP.conv x : FV .f64).isfinite = true ∧ value (FP.conv x : FV .f64) = value x := by
  let y : FV .f64 := FP.conv x
  have h := RoundBound.widen32_exact x hx
  change (Fl.toF64 y).isfinite = true ∧
    (Fl.toF64 y).toRat.1*(x.toRat.2 : Int) = x.toRat.1*((Fl.toF64 y).toRat.2 : Int) at h
  rw [Binary64Rounding.toF64_isfinite, ← UnitValue.ofF64_toRat,
    Binary64Rounding.ofF64_toF64] at h
  have hd : (y.toRat.2 : Int) ≠ 0 :=
    Int.ne_of_gt (Int.natCast_pos.mpr (finite_denominator_positive y h.1))
  have he : (x.toRat.2 : Int) ≠ 0 :=
    Int.ne_of_gt (Int.natCast_pos.mpr (finite_denominator_positive x hx))
  exact ⟨h.1, (Rat.divInt_eq_divInt_iff hd he).mpr h.2⟩

theorem narrow32_near (x : FV .f64) (hx : x.isfinite = true)
    (hl : -4 < value x) (hu : value x < 4) :
    Near (FP.conv x : FV .f32) (value x) eps32 := by
  have hh : (FP.conv x : FV .f32) = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
    have hfmt : single ≠ double := by decide
    have hn : Fl.isnan (f := double) x = false := DivisionZero.finite_not_nan x hx
    have hi : Fl.isinf (f := double) x = false := DivisionZero.finite_not_inf x hx
    change Fl.convert (f := single) (g := double) x = _
    simp only [Fl.convert, beq_iff_eq, hfmt, hn, hi, Bool.false_eq_true, ite_false]
    rfl
  rw [hh]
  exact round_near .f32 _ _ _ (finite_denominator_positive x hx) hl hu

theorem add32_near (x y : FV .f32) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hl : -3 ≤ value x + value y) (hu : value x + value y ≤ 3) :
    Near (FP.add x y) (value x + value y) (eps32 + eps64) := by
  let a : FV .f64 := FP.conv x
  let b : FV .f64 := FP.conv y
  have ha := widen32_value x hx
  have hb := widen32_value y hy
  have h := add64_near a b ha.1 hb.1 (by rw [ha.2, hb.2]; grind)
    (by rw [ha.2, hb.2]; grind)
  rw [ha.2, hb.2] at h
  obtain ⟨hf, heL, heU⟩ := h
  have he : eps64 < 1 := by decide
  obtain ⟨hr, hl', hu'⟩ := narrow32_near _ hf (by grind) (by grind)
  rw [Expm1Arithmetic.add32_widen]
  exact ⟨hr, by grind, by grind⟩

theorem neg_value (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    (FP.neg x).isfinite = true ∧ value (FP.neg x) = -value x := by
  have aux (S : JuliaLean.base.float.FTy) (y : JuliaLean.base.float.FV S)
      (hy : y.isfinite = true) : y.neg.isfinite = true ∧ value y.neg = -value y := by
    refine ⟨(DivisionZero.neg_finite S y).trans hy, ?_⟩
    simp only [value, RemainderSigned.neg_toRat S y hy, Rat.neg_divInt]
  cases T
  · exact aux .f16 x hx
  · exact aux .f32 x hx
  · exact aux .f64 x hx

theorem sub64_near (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hl : -4 < value x - value y) (hu : value x - value y < 4) :
    Near (FP.sub x y) (value x - value y) eps64 := by
  obtain ⟨hf, he⟩ := neg_value .f64 y hy
  have h : value x + value (FP.neg y) = value x - value y := by
    rw [he, Rat.sub_eq_add_neg]
  rw [Expm1Arithmetic.sub64_eq_add_neg x y hx hy, ← h]
  exact add64_near _ _ hx hf (h ▸ hl) (h ▸ hu)

theorem sub32_near (x y : FV .f32) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hl : -3 ≤ value x - value y) (hu : value x - value y ≤ 3) :
    Near (FP.sub x y) (value x - value y) (eps32 + eps64) := by
  let a : FV .f64 := FP.conv x
  let b : FV .f64 := FP.conv y
  have ha := widen32_value x hx
  have hb := widen32_value y hy
  have h := sub64_near a b ha.1 hb.1 (by rw [ha.2, hb.2]; grind)
    (by rw [ha.2, hb.2]; grind)
  rw [ha.2, hb.2] at h
  obtain ⟨hf, heL, heU⟩ := h
  have he : eps64 < 1 := by decide
  obtain ⟨hr, hl', hu'⟩ := narrow32_near _ hf (by grind) (by grind)
  rw [Expm1Arithmetic.sub32_widen]
  exact ⟨hr, by grind, by grind⟩

theorem box32_value {l u : Int} {x : FV .f32} (h : RoundBound.Box32 l u x) :
    l /. 8388608 ≤ value x ∧ value x ≤ u /. 8388608 := by
  have hd : 0 < (x.toRat.2 : Int) := Int.natCast_pos.mpr (finite_denominator_positive x h.1)
  constructor
  · apply (div_le (by decide) hd).mpr
    simpa only [Int.mul_comm] using h.2.1
  · apply (div_le hd (by decide)).mpr
    simpa only [Int.mul_comm] using h.2.2

private theorem finish_value (T : FTy)
    (mul_exact : ∀ x y : FV T, x.isfinite = true → y.isfinite = true →
      FP.mul x y = Fl.roundRat (x.toRat.1*y.toRat.1) (x.toRat.2*y.toRat.2)
        (x.signbit != y.signbit))
    (fma_exact : ∀ x y z : FV T, x.isfinite = true → y.isfinite = true → z.isfinite = true →
      ∃ s : Bool, FP.fma x y z = Fl.roundRat
        (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) + z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int))
        (x.toRat.2*y.toRat.2*z.toRat.2) s)
    (x hi lo : FV T) (hx : x.isfinite = true)
    (hh : hi.isfinite = true) (hl : lo.isfinite = true)
    (hx0 : x.toRat.1 ≠ 0) (hxL : (-1) /. 1 ≤ value x) (hxU : value x ≤ 1 /. 1)
    (hhL : 3 /. 4 ≤ value hi) (hhU : value hi ≤ 2 /. 1)
    (hlL : (-1) /. 8 ≤ value lo) (hlU : value lo ≤ 1 /. 8) :
    (FP.fma x hi (FP.mul x lo)).isfinite = true ∧
      (FP.fma x hi (FP.mul x lo)).signbit = x.signbit := by
  have hd (z : FV T) (h : z.isfinite = true) : 0 < (z.toRat.2 : Int) :=
    Int.natCast_pos.mpr (finite_denominator_positive z h)
  have h1 := (div_le (by decide) (hd x hx)).mp hxL
  have h2 := (div_le (hd x hx) (by decide)).mp hxU
  have h3 := (div_le (by decide) (hd hi hh)).mp hhL
  have h4 := (div_le (hd hi hh) (by decide)).mp hhU
  have h5 := (div_le (by decide) (hd lo hl)).mp hlL
  have h6 := (div_le (hd lo hl) (by decide)).mp hlU
  apply Expm1Bounds.finish T mul_exact fma_exact x hi lo hx hh hl hx0
  all_goals omega

abbrev finish32_value := finish_value .f32 RoundBound.mul32_eq_roundRat RoundBound.fma32_eq_roundRat

abbrev finish64_value := finish_value .f64 Expm1Arithmetic.mul64_eq_roundRat
  (fun x y z hx hy hz => ⟨_, Expm1Arithmetic.fma64_eq_roundRat x y z hx hy hz⟩)

theorem fma64_near (x y z : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hl : -4 < value x * value y + value z)
    (hu : value x * value y + value z < 4) :
    Near (FP.fma x y z) (value x * value y + value z) eps64 := by
  rw [Expm1Arithmetic.fma64_eq_roundRat x y z hx hy hz, fma_ideal x y z hx hy hz]
  rw [fma_ideal x y z hx hy hz] at hl hu
  exact round_near .f64 _ _ _ (Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)) (finite_denominator_positive z hz)) hl hu

theorem box64_value {l u : Int} {x : FV .f64} (h : Float64Reduction.Box64 l u x) :
    l /. 4503599627370496 ≤ value x ∧ value x ≤ u /. 4503599627370496 := by
  have hd : 0 < (x.toRat.2 : Int) := Int.natCast_pos.mpr (finite_denominator_positive x h.1)
  constructor
  · apply (div_le (by decide) hd).mpr
    simpa only [Int.mul_comm] using h.2.1
  · apply (div_le hd (by decide)).mpr
    simpa only [Int.mul_comm] using h.2.2

theorem magnitude_value_le {f : Fmt} (x y : Fl f) (hx : x.isfinite = true)
    (hy : y.isfinite = true)
    (h : x.toRat.1.natAbs*y.toRat.2 ≤ y.toRat.1.natAbs*x.toRat.2) :
    (value x).abs ≤ (value y).abs := by
  have hAbs (a d : Int) (hd : 0 < d) : (a /. d).abs = (a.natAbs : Int) /. d := by
    by_cases h : 0 ≤ a
    · rw [Rat.abs_of_nonneg ((Rat.divInt_nonneg_iff_of_pos_right hd).mpr h),
        Int.ofNat_natAbs_of_nonneg h]
    · have hn : (a /. d) ≤ 0 := by
        have hp := (Rat.divInt_nonneg_iff_of_pos_right hd).mpr (show 0 ≤ -a by omega)
        rw [← Rat.neg_divInt] at hp
        grind
      rw [Rat.abs_of_nonpos hn, Rat.neg_divInt, Int.ofNat_natAbs_of_nonpos (by omega)]
  have hd := Int.natCast_pos.mpr (finite_denominator_positive x hx)
  have he := Int.natCast_pos.mpr (finite_denominator_positive y hy)
  unfold value
  rw [hAbs _ _ hd, hAbs _ _ he, div_le hd he]
  exact Int.ofNat_le.mpr h

theorem mul_bound (a b A B : Rat) (haL : -A ≤ a) (haU : a ≤ A)
    (hbL : -B ≤ b) (hbU : b ≤ B) : -(A*B) ≤ a*b ∧ a*b ≤ A*B := by
  have hA : 0 ≤ A := by grind
  have bound (c : Rat) (hcL : 0 ≤ c) (hcU : c ≤ B) : -(A*B) ≤ a*c ∧ a*c ≤ A*B := by
    have h := Rat.mul_le_mul_of_nonneg_left hcU hA
    have hl := Rat.mul_le_mul_of_nonneg_right haL hcL
    have hu := Rat.mul_le_mul_of_nonneg_right haU hcL
    exact ⟨by grind, by grind⟩
  by_cases hb : 0 ≤ b
  · exact bound b hb hbU
  · have h := bound (-b) (by grind) (by grind)
    exact ⟨by grind, by grind⟩

macro "interval" : tactic => `(tactic| (simp only [Rat.divInt_eq_div] at *; grind))

theorem nonnegative_at_least_neg_one (T : FTy) (x : FV T)
    (hn : x.isnan = false) (hs : x.signbit = false) :
    FP.le (FP.ofInt T (-1)) x = true := by
  let a := FP.ofInt T (-1)
  have h : a.isnan = false ∧ a.iszero = false ∧ a.signbit = true := by
    cases T <;> decide
  change Fl.le a x = true
  simp [Fl.le, Fl.lt, hn, hs, h.1, h.2.1, h.2.2]

theorem finite_at_least_neg_one (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hV : (-1 : Rat) ≤ value x) :
    FP.le (FP.ofInt T (-1)) x = true := by
  have hn := UnitValue.finite_not_nan x hf
  cases hs : x.signbit
  · exact nonnegative_at_least_neg_one T x hn hs
  let y := FP.neg x
  have hy := neg_value T x hf
  have hys : y.signbit = false := by
    change x.neg.signbit = false
    rw [RemainderSigned.neg_signbit, hs]
    rfl
  have hden : (0 : Int) < y.toRat.2 := Int.natCast_pos.mpr (finite_denominator_positive y hy.1)
  have hlim : value y ≤ 1 /. 1 := by rw [hy.2]; interval
  have hrat := (div_le hden (show (0 : Int) < 1 by decide)).mp hlim
  have hle := (UnitValue.le_one_iff T y hy.1 hys).mpr (by omega)
  have ho := UnitValue.one_class T
  have hb := (FloatOrdering.nonnegative_le_iff y (Promotion.one T)
    (UnitValue.finite_not_nan y hy.1) ho.1 hys ho.2).mp hle
  let s := 2^(T.fmt.eb + T.fmt.sb)
  let a := FP.ofInt T (-1)
  have ha : a.toBits = s + (Promotion.one T).toBits ∧
      a.signbit = true ∧ a.isnan = false ∧ a.iszero = false := by cases T <;> decide
  have hsx : s ≤ x.toBits := of_decide_eq_true hs
  have hwidth : 2^T.fmt.width = s+s := by cases T <;> decide
  have hxB : x.toBits < s+s := hwidth ▸ x.bits.isLt
  have hyB : y.toBits = x.toBits-s := by
    change x.neg.toBits = _
    simp only [Fl.neg, hs, ite_true]
    change (x.toBits-s)%2^T.fmt.width = _
    rw [hwidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hle' : x.toBits ≤ a.toBits := by rw [hyB] at hb; rw [ha.1]; omega
  change Fl.le a x = true
  simp only [Fl.le, Fl.lt, Fl.eq, ha.2.1, ha.2.2.1, ha.2.2.2, hn, hs,
    Bool.false_or, Bool.false_and, Bool.true_and, Bool.not_false, bne_self_eq_false,
    Bool.false_eq_true, ite_false, ite_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

end JuliaLean.Proofs.base.special.exp.Expm1Intervals
