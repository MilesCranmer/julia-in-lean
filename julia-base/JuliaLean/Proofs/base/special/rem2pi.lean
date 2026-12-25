import JuliaLean.Registry.Types
import JuliaLean.base.special.rem2pi
import JuliaLean.Bindings.base.math
import JuliaLean.base.div
import JuliaLean.Spec.Pi
import JuliaLean.Reasonable
import JuliaLean.Proofs.RemainingGaps.Division.ModulusBounds
import JuliaLean.Proofs.base.float
import JuliaLean.Proofs.base.special.rem2pi.Range
import JuliaLean.Proofs.base.special.rem2pi.Accuracy

/-!
Only source-bound public rounding methods are used below. The input `x` covers all
Float64 bit patterns, including every NaN encoding and both signs of zero/infinity.
No hypothesis assumes an algorithm outcome or the correctness of its reduction.
The installed Nearest/ToZero callee binding is acknowledged in the inventory.
Its unrestricted MPFR load context and the closed generic rounding-mode tags
are separate model gaps; neither is needed by the Down/Up statements below.
-/

namespace JuliaLean.Proofs.base.special.rem2pi

open JuliaLean JuliaLean.base.float

/-- The Float32 wrapper's RoundDown specialization. Neither widening nor
the installed Float64 RoundDown method reads a runtime machine field. -/
def down32Value (x : FV .f32) : FV .f32 :=
  convertFloat .f32 (JuliaLean.base.special.rem2pi.rem2piDown (convertFloat .f64 x))

theorem rem2piFloat32_down_eq (machine : JuliaLean.Bindings.base.math.Machine) (x : FV .f32) :
    JuliaLean.base.special.rem2pi.rem2piFloat32
      (JuliaLean.Bindings.base.math.rem2pi64 machine) x .Down = .ok (down32Value x) := rfl

/-- The ordinary binary64 approximation to 2π, also the pinned source's
`pi4o2_h` literal (base/special/rem2pi.jl:11). It is the comparison call's
ordinary divisor; it is not supplied to the rem2pi implementation. -/
def OrdinaryTwoPi64 : FV .f64 :=
  JuliaLean.Promotion.Fl.ofBits 0x401921fb54442d18

/-- Exact specification of 0 ≤ a + bπ through the installed mathematical
Dedekind cuts. For b ≠ 0, irrationality makes equality to the rational -a/b
impossible, so the strict cuts express the non-strict comparison exactly.
This helper is mathematical observation only; no π implementation is replaced. -/
def PiLinearNonnegative (a b : Int) : Prop :=
  if b = 0 then 0 ≤ a
  else if 0 < b then JuliaLean.Spec.Pi.rationalBelowPi (-a) b.natAbs
  else JuliaLean.Spec.Pi.piBelowRational a b.natAbs

/-- q is floor(x/(2π)): 2qπ ≤ x < 2(q+1)π, with x interpreted exactly. -/
def ExactDownPiQuotient (x : FV .f64) (q : Int) : Prop :=
  let (n, d) := x.toRat
  0 < d ∧
    PiLinearNonnegative n (-2 * q * (d : Int)) ∧
    ¬ PiLinearNonnegative n (-2 * (q + 1) * (d : Int))

/-- q is ceil(x/(2π)): 2(q-1)π < x ≤ 2qπ, with x interpreted exactly. -/
def ExactUpPiQuotient (x : FV .f64) (q : Int) : Prop :=
  let (n, d) := x.toRat
  0 < d ∧
    PiLinearNonnegative (-n) (2 * q * (d : Int)) ∧
    ¬ PiLinearNonnegative (-n) (2 * (q - 1) * (d : Int))

/-- For r = x - 2qπ, the finite exact values satisfy |y-r| ≤ |z-r|.
The difference of squared errors is (z-y)(z+y-2x+4qπ). Clearing only positive
rational denominators leaves a linear form in π; no floating arithmetic or
numerical tolerance is used in this independent specification. -/
def NoWorseExactRemainderError (x y z : FV .f64) (q : Int) : Prop :=
  let (xn, xd) := x.toRat
  let (yn, yd) := y.toRat
  let (zn, zd) := z.toRat
  let a := zn * (yd : Int) - yn * (zd : Int)
  let b := (zn * (yd : Int) + yn * (zd : Int)) * (xd : Int) -
    2 * xn * (yd : Int) * (zd : Int)
  let c := 4 * q * (xd : Int) * (yd : Int) * (zd : Int)
  0 < xd ∧ 0 < yd ∧ 0 < zd ∧ PiLinearNonnegative (a * b) (a * c)

end JuliaLean.Proofs.base.special.rem2pi

namespace JuliaLean.Proofs.base.special.rem2piArchiveSectionA

open JuliaLean.Proofs.base.special.rem2pi
open JuliaLean JuliaLean.base.float

/-- The downward remainder lies in the documented nonnegative interval for every finite Float64, and is NaN exactly on nonfinite inputs.
Julia source: base/special/rem2pi.jl:68-98 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/math.jl:1188-1207; doc/src/base/math.md:19-25 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
The largest Float64 not exceeding mathematical 2π is 0x401921fb54442d18,
the source's pi4o2_h (base/special/rem2pi.jl:11). The same bound stated on a
Float64 result is equivalent to result ≤ 2π, not a replacement modulus.
-/
def DownRangeAndNonfinite : Prop :=
  ∀ x : FV .f64,
    let y := JuliaLean.base.special.rem2pi.rem2piDown x
    if isfinite_IEEEFloat x then
      isfinite_IEEEFloat y = true ∧
      le_IEEEFloat (zero_float .f64) y = true ∧
      le_IEEEFloat y (JuliaLean.Promotion.Fl.ofBits 0x401921fb54442d18) = true
    else isnan_IEEEFloat y = true

/-- The upward remainder lies in the documented nonpositive interval for every finite Float64, and is NaN exactly on nonfinite inputs.
Julia source: base/special/rem2pi.jl:100-132 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/math.jl:1188-1207; doc/src/base/math.md:19-25 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
0xc01921fb54442d18 is the least Float64 not below mathematical -2π. Thus the
machine comparison expresses the documented lower bound without rounding x or
replacing the true modulus by an ordinary Float64 divisor.
-/
def UpRangeAndNonfinite : Prop :=
  ∀ x : FV .f64,
    let y := JuliaLean.base.special.rem2pi.rem2piUp x
    if isfinite_IEEEFloat x then
      isfinite_IEEEFloat y = true ∧
      le_IEEEFloat (JuliaLean.Promotion.Fl.ofBits 0xc01921fb54442d18) y = true ∧
      le_IEEEFloat y (zero_float .f64) = true
    else isnan_IEEEFloat y = true

/-- The public Float32 mod2pi result is in [0,2π) for every finite input, and NaN
for nonfinite inputs; the exclusive upper bound preserves the reported Julia bug.
Julia source: base/math.jl:1241; base/special/rem2pi.jl:68-98,133 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/math.jl:1221-1233; doc/src/base/math.md:23 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
0x40c90fda is the largest Float32 strictly below mathematical 2π. This result
comparison does not substitute a rounded divisor in the implementation.
Registry ID: mathfuncs-rem2pi-float32-range
-/
def Mod2piFloat32Range : Prop :=
  ∀ x : FV .f32,
    let y := JuliaLean.base.math.mod2pi (fun value _ => down32Value value) x
    if isfinite_IEEEFloat x then
      isfinite_IEEEFloat y = true ∧
      le_IEEEFloat (zero_float .f32) y = true ∧
      le_IEEEFloat y (JuliaLean.Promotion.Fl.ofBits 0x40c90fda) = true
    else isnan_IEEEFloat y = true

open JuliaLean.Reasonable in
def Mod2piFloat32RangeReasonable : Prop :=
  ∀ x : FV .f32, ReasonableFl x →
    let y := JuliaLean.base.math.mod2pi (fun value _ => down32Value value) x
    if isfinite_IEEEFloat x then
      isfinite_IEEEFloat y = true ∧
      le_IEEEFloat (zero_float .f32) y = true ∧
      le_IEEEFloat y (JuliaLean.Promotion.Fl.ofBits 0x40c90fda) = true
    else isnan_IEEEFloat y = true

theorem Mod2piFloat32RangeReasonable_weaken :
    Mod2piFloat32Range → Mod2piFloat32RangeReasonable :=
  fun h x _ => h x

/-- For every finite binary64 input, rem2pi with RoundDown is at least as accurate
in absolute error against the exact-2π remainder as ordinary rem with the binary64
2π approximation; every nonfinite input returns NaN.
The documentation's "more accurate" is interpreted non-strictly because exact
cases, including zero, tie. No correct-rounding or ULP guarantee is asserted.
Julia source: base/special/rem2pi.jl:68-99; base/div.jl:128;
base/float.jl:590-613 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/math.jl:1188-1207,1221-1234;
doc/src/base/math.md:20-24 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-/
def DownHighPrecisionAccuracy : Prop :=
  ∀ x : FV .f64,
    let y := JuliaLean.base.special.rem2pi.rem2piDown x
    if JuliaLean.base.float.isfinite_IEEEFloat x then
      ∃ z : FV .f64,
        JuliaLean.base.div.rem_Down
          (fun a b => .ok (JuliaLean.base.float.mod_AbstractFloat a b))
          x OrdinaryTwoPi64 = .ok z ∧
        JuliaLean.base.float.isfinite_IEEEFloat y = true ∧
        JuliaLean.base.float.isfinite_IEEEFloat z = true ∧
        ∃ q : Int, ExactDownPiQuotient x q ∧ NoWorseExactRemainderError x y z q
    else JuliaLean.base.float.isnan_IEEEFloat y = true

/-- For every finite binary64 input, rem2pi with RoundUp is at least as accurate
in absolute error against the exact-2π remainder as ordinary rem with the binary64
2π approximation; every nonfinite input returns NaN.
The documentation's "more accurate" is interpreted non-strictly because exact
cases, including zero, tie. No correct-rounding or ULP guarantee is asserted.
Julia source: base/special/rem2pi.jl:100-132; base/div.jl:129;
base/float.jl:590-613 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/math.jl:1188-1207,1221-1234;
doc/src/base/math.md:20-24 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-/
def UpHighPrecisionAccuracy : Prop :=
  ∀ x : FV .f64,
    let y := JuliaLean.base.special.rem2pi.rem2piUp x
    if JuliaLean.base.float.isfinite_IEEEFloat x then
      ∃ z : FV .f64,
        JuliaLean.base.div.rem_Up
          (fun a b => .ok (JuliaLean.base.float.mod_AbstractFloat a b))
          JuliaLean.base.float.neg_IEEEFloat x OrdinaryTwoPi64 = .ok z ∧
        JuliaLean.base.float.isfinite_IEEEFloat y = true ∧
        JuliaLean.base.float.isfinite_IEEEFloat z = true ∧
        ∃ q : Int, ExactUpPiQuotient x q ∧ NoWorseExactRemainderError x y z q
    else JuliaLean.base.float.isnan_IEEEFloat y = true

open JuliaLean.Reasonable

def DownRangeAndNonfiniteReasonable : Prop :=
  ∀ x : FV .f64, ReasonableFl x →
    let y := JuliaLean.base.special.rem2pi.rem2piDown x
    if isfinite_IEEEFloat x then
      isfinite_IEEEFloat y = true ∧
      le_IEEEFloat (zero_float .f64) y = true ∧
      le_IEEEFloat y (JuliaLean.Promotion.Fl.ofBits 0x401921fb54442d18) = true
    else isnan_IEEEFloat y = true

theorem DownRangeAndNonfiniteReasonable_weaken :
    DownRangeAndNonfinite → DownRangeAndNonfiniteReasonable :=
  fun h x _ => h x

def UpRangeAndNonfiniteReasonable : Prop :=
  ∀ x : FV .f64, ReasonableFl x →
    let y := JuliaLean.base.special.rem2pi.rem2piUp x
    if isfinite_IEEEFloat x then
      isfinite_IEEEFloat y = true ∧
      le_IEEEFloat (JuliaLean.Promotion.Fl.ofBits 0xc01921fb54442d18) y = true ∧
      le_IEEEFloat y (zero_float .f64) = true
    else isnan_IEEEFloat y = true

theorem UpRangeAndNonfiniteReasonable_weaken :
    UpRangeAndNonfinite → UpRangeAndNonfiniteReasonable :=
  fun h x _ => h x

def DownHighPrecisionAccuracyReasonable : Prop :=
  ∀ x : FV .f64, ReasonableFl x →
    let y := JuliaLean.base.special.rem2pi.rem2piDown x
    if isfinite_IEEEFloat x then
      ∃ z : FV .f64,
        JuliaLean.base.div.rem_Down (fun a b => .ok (mod_AbstractFloat a b))
          x OrdinaryTwoPi64 = .ok z ∧
        isfinite_IEEEFloat y = true ∧ isfinite_IEEEFloat z = true ∧
        ∃ q : Int, ExactDownPiQuotient x q ∧ NoWorseExactRemainderError x y z q
    else isnan_IEEEFloat y = true

theorem DownHighPrecisionAccuracyReasonable_weaken :
    DownHighPrecisionAccuracy → DownHighPrecisionAccuracyReasonable :=
  fun h x _ => h x

def UpHighPrecisionAccuracyReasonable : Prop :=
  ∀ x : FV .f64, ReasonableFl x →
    let y := JuliaLean.base.special.rem2pi.rem2piUp x
    if isfinite_IEEEFloat x then
      ∃ z : FV .f64,
        JuliaLean.base.div.rem_Up (fun a b => .ok (mod_AbstractFloat a b))
          neg_IEEEFloat x OrdinaryTwoPi64 = .ok z ∧
        isfinite_IEEEFloat y = true ∧ isfinite_IEEEFloat z = true ∧
        ∃ q : Int, ExactUpPiQuotient x q ∧ NoWorseExactRemainderError x y z q
    else isnan_IEEEFloat y = true

theorem UpHighPrecisionAccuracyReasonable_weaken :
    UpHighPrecisionAccuracy → UpHighPrecisionAccuracyReasonable :=
  fun h x _ => h x

end JuliaLean.Proofs.base.special.rem2piArchiveSectionA

namespace JuliaLean.Proofs.base.special.rem2pi

open JuliaLean.Registry

end JuliaLean.Proofs.base.special.rem2pi

/-! Partial proofs over the unchanged rem2pi subjects. -/
namespace JuliaLean.Derived.Topic4.Group18
open JuliaLean JuliaLean.base.float
open JuliaLean.C
open JuliaLean.Promotion (Fl Fmt half)
open JuliaLean.base.special.rem2pi
open JuliaLean.Proofs.base.special.rem2pi
open JuliaLean.Proofs.base.special.rem2piArchiveSectionA

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

theorem remIEEEWidth (f : Fmt) : 2 ^ f.width = 2 * 2 ^ (f.eb + f.sb) := by
  rw [Fmt.width, show 1 + f.eb + f.sb = f.eb + f.sb + 1 by omega,
    Nat.pow_succ, Nat.mul_comm]

theorem remIEEEBitsOfBits {f : Fmt} (v : Nat) :
    (Fl.ofBits v : Fl f).toBits = v % 2 ^ f.width := rfl

theorem remIEEEOfBits {f : Fmt} (x : Fl f) : Fl.ofBits x.toBits = x := by
  obtain ⟨⟨v, hv⟩⟩ := x
  simp only [Fl.ofBits, Fl.toBits, Nat.mod_eq_of_lt hv]

theorem remIEEEExt {f : Fmt} {x y : Fl f} (h : x.toBits = y.toBits) : x = y := by
  rw [← remIEEEOfBits x, ← remIEEEOfBits y, h]

theorem remIEEESplit {f : Fmt} (x : Fl f) :
    x.toBits = (if x.signbit then 2 ^ (f.eb + f.sb) else 0) + x.magnitude ∧
    x.magnitude < 2 ^ (f.eb + f.sb) := by
  have h : x.toBits < 2 * 2 ^ (f.eb + f.sb) := by
    have h1 := x.bits.isLt
    have h2 := remIEEEWidth f
    have h3 : x.toBits = x.bits.val := rfl
    omega
  have hW := Nat.two_pow_pos (f.eb + f.sb)
  refine ⟨?_, Nat.mod_lt _ hW⟩
  unfold Fl.signbit Fl.magnitude
  by_cases hs : x.toBits ≥ 2 ^ (f.eb + f.sb)
  · rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)]
    simp only [hs, decide_true, ↓reduceIte]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem remIEEEExponent {f : Fmt} (x : Fl f) :
    x.expField = x.magnitude / 2 ^ f.sb := by
  unfold Fl.expField Fl.magnitude
  rw [Nat.add_comm f.eb f.sb, Nat.pow_add, Nat.mod_mul_right_div_self]

theorem remIEEEFraction {f : Fmt} (x : Fl f) :
    x.frac = x.magnitude % 2 ^ f.sb := by
  unfold Fl.frac Fl.magnitude
  rw [Nat.add_comm f.eb f.sb, Nat.pow_add, Nat.mod_mul_right_mod]

theorem remIEEEFiniteNotNan {f : Fmt} {x : Fl f} (h : x.isfinite = true) :
    x.isnan = false := by
  simp only [Fl.isfinite, bne_iff_ne] at h
  simp only [Fl.isnan, beq_eq_false_iff_ne.mpr h, Bool.false_and]

theorem remIEEEFiniteNotInf {f : Fmt} {x : Fl f} (h : x.isfinite = true) :
    x.isinf = false := by
  simp only [Fl.isfinite, bne_iff_ne] at h
  simp only [Fl.isinf, beq_eq_false_iff_ne.mpr h, Bool.false_and]

theorem remIEEEFinish {T : FTy} (v : FV T) : finishFloat v = v := by
  unfold finishFloat
  have : (T.fmt == bfloat) = false := by cases T <;> decide
  rw [this]
  rfl

theorem remIEEEIsnan {T : FTy} (x : FV T) : isnan_IEEEFloat x = x.isnan := by
  unfold isnan_IEEEFloat isnan_AbstractFloat eq_IEEEFloat eq_float jlEqFloat Fl.eq
  simp only [beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.and_self, Bool.not_not]

theorem remIEEENegParts {T : FTy} (x : FV T) :
    (Fl.neg x).magnitude = x.magnitude ∧ (Fl.neg x).signbit = !x.signbit := by
  obtain ⟨hbx, hmx⟩ := remIEEESplit x
  have h2 := remIEEEWidth T.fmt
  have hpos : 0 < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.two_pow_pos _
  unfold Fl.neg
  cases hs : x.signbit
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [hs] at hbx
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbx
    have hlt : x.toBits + 2 ^ (T.fmt.eb + T.fmt.sb) < 2 ^ T.fmt.width := by omega
    unfold Fl.magnitude Fl.signbit
    rw [remIEEEBitsOfBits, Nat.mod_eq_of_lt hlt]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mod_left]
    · rw [decide_eq_true_iff]
      omega
  · simp only [↓reduceIte, Bool.not_true]
    rw [hs] at hbx
    simp only [↓reduceIte] at hbx
    have hlt : x.toBits - 2 ^ (T.fmt.eb + T.fmt.sb) < 2 ^ T.fmt.width := by omega
    have hsub : x.toBits - 2 ^ (T.fmt.eb + T.fmt.sb) = x.magnitude := by omega
    unfold Fl.magnitude Fl.signbit
    rw [remIEEEBitsOfBits, Nat.mod_eq_of_lt hlt, hsub]
    refine ⟨Nat.mod_eq_of_lt hmx, ?_⟩
    rw [decide_eq_false_iff_not]
    omega

theorem remIEEENegRat {T : FTy} (x : FV T) :
    (Fl.neg x).isfinite = x.isfinite ∧
    (Fl.neg x).toRat = (-x.toRat.1, x.toRat.2) := by
  obtain ⟨hm, hs⟩ := remIEEENegParts x
  have he : (Fl.neg x).expField = x.expField := by
    rw [remIEEEExponent, hm, ← remIEEEExponent]
  have hfr : (Fl.neg x).frac = x.frac := by
    rw [remIEEEFraction, hm, ← remIEEEFraction]
  have hfn : (Fl.neg x).isfinite = x.isfinite := by
    simp only [Fl.isfinite, he]
  refine ⟨hfn, ?_⟩
  unfold Fl.toRat
  simp only [hfn, he, hfr, hs]
  cases hf : x.isfinite <;> cases hx : x.signbit <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals first | rfl | (split <;> split <;> simp only [Prod.fst, Prod.snd, Int.neg_mul, Int.neg_neg])

theorem remIEEEDenominator {f : Fmt} (x : Fl f) (hf : x.isfinite = true) :
    0 < x.toRat.2 := by
  unfold Fl.toRat
  simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> split
  all_goals first | exact Nat.zero_lt_one | exact Nat.two_pow_pos _

theorem remIEEESubRat {T : FTy} (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    sub_IEEEFloat x y = Fl.roundRat
      (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int))
      (x.toRat.2 * y.toRat.2) (x.signbit && !y.signbit) := by
  have hn := remIEEENegRat y
  have hnf : (Fl.neg y).isfinite = true := hn.1.trans hy
  have hsg := (remIEEENegParts y).2
  unfold sub_IEEEFloat sub_float jlSubFloat floatSub floatAdd
  simp only [remIEEEFinish, remIEEEFiniteNotNan hx, remIEEEFiniteNotNan hy,
    remIEEEFiniteNotNan hnf, remIEEEFiniteNotInf hx, remIEEEFiniteNotInf hy,
    remIEEEFiniteNotInf hnf, Bool.false_eq_true, ↓reduceIte, hn.2, hsg]
  congr 1
  simp only [Int.neg_mul, Int.sub_eq_add_neg]

theorem remIEEENaNMag {T : FTy} (x : FV T) :
    x.isnan = true ↔ T.fmt.emax * 2 ^ T.fmt.sb < x.magnitude := by
  have hM := (remIEEESplit x).2
  have hE : T.fmt.emax + 1 = 2 ^ T.fmt.eb := by cases T <;> decide
  have hP := Nat.two_pow_pos T.fmt.sb
  have hdiv : x.expField < 2 ^ T.fmt.eb := by
    rw [remIEEEExponent]
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, Nat.add_comm]
    exact hM
  have hm : x.magnitude = x.expField * 2 ^ T.fmt.sb + x.frac := by
    rw [remIEEEExponent, remIEEEFraction]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod x.magnitude (2 ^ T.fmt.sb)).symm
  have hf : x.frac < 2 ^ T.fmt.sb := by
    rw [remIEEEFraction]
    exact Nat.mod_lt _ hP
  simp only [Fl.isnan, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨he, hfr⟩
    rw [hm, he]
    omega
  · intro hgt
    have he : x.expField = T.fmt.emax := by
      rcases Nat.lt_or_ge x.expField T.fmt.emax with hlt | hge
      · have : (x.expField + 1) * 2 ^ T.fmt.sb ≤ T.fmt.emax * 2 ^ T.fmt.sb :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.succ_mul] at this
        omega
      · omega
    exact ⟨he, by rw [hm, he] at hgt; omega⟩

theorem remIEEEQuietMag {T : FTy} (x : FV T) :
    (quietFloat x).magnitude = x.magnitude ||| 2 ^ (T.fmt.sb - 1) := by
  have hq : 2 ^ (T.fmt.sb - 1) < 2 ^ (T.fmt.eb + T.fmt.sb) := by
    cases T <;> decide
  have hqw : 2 ^ (T.fmt.sb - 1) < 2 ^ T.fmt.width := by
    rw [remIEEEWidth]
    omega
  unfold quietFloat Fl.magnitude
  change ((x.toBits ||| 2 ^ (T.fmt.sb - 1)) % 2 ^ T.fmt.width) %
    2 ^ (T.fmt.eb + T.fmt.sb) = x.toBits % 2 ^ (T.fmt.eb + T.fmt.sb) ||| 2 ^ (T.fmt.sb - 1)
  have hor : (x.toBits ||| 2 ^ (T.fmt.sb - 1)) < 2 ^ T.fmt.width :=
    Nat.or_lt_two_pow x.bits.isLt hqw
  rw [Nat.mod_eq_of_lt hor, Nat.or_mod_two_pow, Nat.mod_eq_of_lt hq]

theorem remIEEEQuietNan {T : FTy} (x : FV T) (hx : x.isnan = true) :
    (quietFloat x).isnan = true := by
  rw [remIEEENaNMag] at hx ⊢
  rw [remIEEEQuietMag]
  exact Nat.lt_of_lt_of_le hx Nat.left_le_or

theorem remIEEEFinite {T : FTy} (x : FV T) : isfinite_IEEEFloat x = x.isfinite := by
  unfold isfinite_IEEEFloat isfinite_AbstractFloat sub_IEEEFloat sub_float jlSubFloat
  rw [remIEEEIsnan, remIEEEFinish]
  unfold floatSub floatAdd
  obtain ⟨hneg_mag, hneg_sign⟩ := remIEEENegParts x
  have hneg_exp : (Fl.neg x).expField = x.expField := by
    rw [remIEEEExponent, remIEEEExponent, hneg_mag]
  have hneg_frac : (Fl.neg x).frac = x.frac := by
    rw [remIEEEFraction, remIEEEFraction, hneg_mag]
  have hneg_nan : (Fl.neg x).isnan = x.isnan := by
    unfold Fl.isnan
    rw [hneg_exp, hneg_frac]
  have hneg_inf : (Fl.neg x).isinf = x.isinf := by
    unfold Fl.isinf
    rw [hneg_exp, hneg_frac]
  rw [hneg_nan, hneg_inf, hneg_sign, (remIEEENegRat x).2]
  have hinv_nan : (invalidFloat T.fmt).isnan = true := by cases T <;> decide
  have hzero_nan : (Fl.zero false : FV T).isnan = false := by cases T <;> decide
  by_cases hfin : x.isfinite = true
  · simp only [hfin, remIEEEFiniteNotNan hfin, remIEEEFiniteNotInf hfin,
      Bool.false_eq_true, ↓reduceIte]
    have hd_pos : 0 < x.toRat.2 := remIEEEDenominator x hfin
    have hd_ne : (x.toRat.2 * x.toRat.2 == 0) = false :=
      beq_eq_false_iff_ne.mpr (by have := Nat.mul_pos hd_pos hd_pos; omega)
    have h0 : x.toRat.1 * (x.toRat.2 : Int) + -x.toRat.1 * (x.toRat.2 : Int) = 0 := by
      rw [Int.neg_mul, Int.add_right_neg]
    have hs : (x.signbit && !x.signbit) = false := by cases x.signbit <;> rfl
    rw [h0, hs]
    simp only [Fl.roundRat, hd_ne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      hzero_nan, Bool.not_false]
  · have hnf : x.isfinite = false := Bool.eq_false_iff.mpr hfin
    rw [hnf]
    cases hn : x.isnan
    · have hi : x.isinf = true := by
        unfold Fl.isfinite at hnf
        unfold Fl.isnan at hn
        unfold Fl.isinf
        simp only [bne_eq_false_iff_eq] at hnf
        simp only [hnf, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq] at hn
        simp only [hnf, hn, beq_self_eq_true, Bool.and_self]
      have hne_s : (x.signbit != !x.signbit) = true := by cases x.signbit <;> rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hi, hne_s,
        Bool.and_self, hinv_nan, Bool.not_true]
    · simp only [↓reduceIte, remIEEEQuietNan x hn, Bool.not_true]


/-- The source's NaN branch returns the input unchanged for every NaN encoding. -/
theorem rem2pi_down_nan (x : FV .f64) (h : isnan_IEEEFloat x = true) :
    rem2piDown x = x := by
  simp only [rem2piDown, h, ↓reduceIte, Id.run_pure]

/-- The corresponding NaN branch for upward rounding. -/
theorem rem2pi_up_nan (x : FV .f64) (h : isnan_IEEEFloat x = true) :
    rem2piUp x = x := by
  simp only [rem2piUp, h, ↓reduceIte, Id.run_pure]

/-- Infinite non-NaN inputs are rejected by the source before argument reduction. -/
theorem rem2pi_down_infinite (x : FV .f64)
    (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = true) :
    rem2piDown x = nan_float .f64 := by
  simp only [rem2piDown, hn, hi, Bool.false_eq_true, ↓reduceIte, Id.run_pure]

theorem rem2pi_up_infinite (x : FV .f64)
    (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = true) :
    rem2piUp x = nan_float .f64 := by
  simp only [rem2piUp, hn, hi, Bool.false_eq_true, ↓reduceIte, Id.run_pure]

/-- Positive inputs strictly below the stored 2π high part take the exact identity branch. -/
theorem rem2pi_down_small_nonnegative (x : FV .f64)
    (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false)
    (hu : lt_float x pi4o2.1 = true)
    (hl : le_float (zero_float .f64) x = true) :
    rem2piDown x = x := by
  simp only [rem2piDown, hn, hi, hu, hl, Bool.false_eq_true, ↓reduceIte, Id.run_pure]

/-- Negative inputs above the negative high part take the exact identity branch. -/
theorem rem2pi_up_small_nonpositive (x : FV .f64)
    (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false)
    (hl : lt_float (neg_float pi4o2.1) x = true)
    (hu : le_float x (zero_float .f64) = true) :
    rem2piUp x = x := by
  simp only [rem2piUp, hn, hi, hl, hu, Bool.false_eq_true, ↓reduceIte, Id.run_pure]

/-- A constructible Float32 input whose remainder rounds above mathematical 2π. -/
def rem2pi32_counterexample : FV .f32 := Fl.ofBits 0x80000001

/-- Kernel reduction of the actual installed Float32 public subject. -/
theorem rem2pi32_counterexample_value :
    JuliaLean.base.math.mod2pi (fun value _ => down32Value value)
        rem2pi32_counterexample = (Fl.ofBits 0x40c90fdb : FV .f32) := by
  rfl

theorem rem2pi32_range_refuted : ¬ Mod2piFloat32Range := by
  intro claim
  have h := claim rem2pi32_counterexample
  change (if isfinite_IEEEFloat rem2pi32_counterexample then _ else _) at h
  have hf : isfinite_IEEEFloat rem2pi32_counterexample = true := by decide
  rw [hf, ite_eq_left rfl, rem2pi32_counterexample_value] at h
  have hupper : le_IEEEFloat (Fl.ofBits 0x40c90fdb : FV .f32)
      (Fl.ofBits 0x40c90fda) = false := by decide
  rw [hupper] at h
  exact Bool.false_ne_true h.2.2

theorem Mod2piFloat32RangeReasonable_refuted : ¬ Mod2piFloat32RangeReasonable := by
  intro claim
  let x : FV .f32 := Fl.ofBits 0xb2800000
  have h := claim x (by decide +kernel)
  change (if isfinite_IEEEFloat x then _ else _) at h
  have hf : isfinite_IEEEFloat x = true := by decide
  have hy : JuliaLean.base.math.mod2pi (fun value _ => down32Value value) x =
      (Fl.ofBits 0x40c90fdb : FV .f32) := by decide +kernel
  rw [hf, ite_eq_left rfl, hy] at h
  exact absurd h.2.2 (by decide)


/-- The Float64 public infinity test agrees with the encoding classification. -/
theorem remIEEEInf64 (x : FV .f64) : isinf_IEEEFloat x = x.isinf := by
  unfold isinf_IEEEFloat egal_float abs_IEEEFloat abs_float jlAbsFloat unaryFloat
    oftype_float inf_float
  rw [remIEEEFinish]
  have hhalf : (FTy.f64.fmt == half) = false := by decide
  simp only [hhalf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hbound : x.magnitude < 2 ^ FTy.f64.fmt.width := by
    have hm := (remIEEESplit x).2
    have hw := remIEEEWidth FTy.f64.fmt
    omega
  rw [remIEEEBitsOfBits, Nat.mod_eq_of_lt hbound]
  change (x.magnitude == 0x7ff0000000000000) = x.isinf
  unfold Fl.isinf
  rw [remIEEEExponent, remIEEEFraction]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  change (x.magnitude = 0x7ff0000000000000) ↔
    (x.magnitude / 2^52 = 2047 ∧ x.magnitude % 2^52 = 0)
  omega

/-- Every nonfinite Float64 encoding is classified by the public NaN/infinity tests. -/
theorem remIEEE_nonfinite_cases (x : FV .f64)
    (hf : isfinite_IEEEFloat x = false) :
    isnan_IEEEFloat x = true ∨
      (isnan_IEEEFloat x = false ∧ isinf_IEEEFloat x = true) := by
  rw [remIEEEFinite] at hf
  by_cases hn : isnan_IEEEFloat x = true
  · exact Or.inl hn
  · have hnf : isnan_IEEEFloat x = false := Bool.eq_false_iff.mpr hn
    refine Or.inr ⟨hnf, ?_⟩
    rw [remIEEEInf64]
    have hexp : x.expField = FTy.f64.fmt.emax := by
      simpa only [Fl.isfinite, bne_eq_false_iff_eq] using hf
    have hfrac : x.frac = 0 := by
      rw [remIEEEIsnan] at hnf
      simpa only [Fl.isnan, hexp, beq_self_eq_true, Bool.true_and,
        bne_eq_false_iff_eq] using hnf
    simp only [Fl.isinf, hexp, hfrac, beq_self_eq_true, Bool.true_and]

/-- The complete nonfinite branches of both range and both accuracy targets. -/
theorem rem2pi_nonfinite (x : FV .f64) (hf : isfinite_IEEEFloat x = false) :
    isnan_IEEEFloat (rem2piDown x) = true ∧
      isnan_IEEEFloat (rem2piUp x) = true := by
  rcases remIEEE_nonfinite_cases x hf with hn | ⟨hn, hi⟩
  · rw [rem2pi_down_nan x hn, rem2pi_up_nan x hn]
    exact ⟨hn, hn⟩
  · rw [rem2pi_down_infinite x hn hi, rem2pi_up_infinite x hn hi]
    constructor <;> decide

/-- The full downward interval result for inputs in the source's positive fast interval. -/
theorem rem2pi_down_fast_range (x : FV .f64)
    (hf : isfinite_IEEEFloat x = true)
    (hl : le_float (zero_float .f64) x = true)
    (hu : lt_float x pi4o2.1 = true) :
    isfinite_IEEEFloat (rem2piDown x) = true ∧
      le_IEEEFloat (zero_float .f64) (rem2piDown x) = true ∧
      le_IEEEFloat (rem2piDown x) (Fl.ofBits 0x401921fb54442d18) = true := by
  have hraw : x.isfinite = true := (remIEEEFinite x).symm.trans hf
  have hn : isnan_IEEEFloat x = false := (remIEEEIsnan x).trans (remIEEEFiniteNotNan hraw)
  have hi : isinf_IEEEFloat x = false := (remIEEEInf64 x).trans (remIEEEFiniteNotInf hraw)
  rw [rem2pi_down_small_nonnegative x hn hi hu hl]
  refine ⟨hf, hl, ?_⟩
  change (Fl.lt x pi4o2.1 || Fl.eq x pi4o2.1) = true
  change Fl.lt x pi4o2.1 = true at hu
  rw [hu, Bool.true_or]

/-- The full upward interval result for inputs in the source's negative fast interval. -/
theorem rem2pi_up_fast_range (x : FV .f64)
    (hf : isfinite_IEEEFloat x = true)
    (hl : lt_float (neg_float pi4o2.1) x = true)
    (hu : le_float x (zero_float .f64) = true) :
    isfinite_IEEEFloat (rem2piUp x) = true ∧
      le_IEEEFloat (Fl.ofBits 0xc01921fb54442d18) (rem2piUp x) = true ∧
      le_IEEEFloat (rem2piUp x) (zero_float .f64) = true := by
  have hraw : x.isfinite = true := (remIEEEFinite x).symm.trans hf
  have hn : isnan_IEEEFloat x = false := (remIEEEIsnan x).trans (remIEEEFiniteNotNan hraw)
  have hi : isinf_IEEEFloat x = false := (remIEEEInf64 x).trans (remIEEEFiniteNotInf hraw)
  rw [rem2pi_up_small_nonpositive x hn hi hl hu]
  refine ⟨hf, ?_, hu⟩
  change (Fl.lt (neg_float pi4o2.1) x || Fl.eq (neg_float pi4o2.1) x) = true
  change Fl.lt (neg_float pi4o2.1) x = true at hl
  rw [hl, Bool.true_or]

private theorem selectRemWrap {α : Type} (isNaN isInf inBand keepsInput wraps : Bool)
    (x nan wrapped : α) (reduce : Id α) (hn : isNaN = false) (hi : isInf = false)
    (hb : inBand = true) (hk : keepsInput = false) (hw : wraps = true) :
    (Id.run do
      if isNaN then return x
      if isInf then return nan
      if inBand then
        if keepsInput then return x
        else if wraps then return wrapped
      reduce) = wrapped := by
  simp only [hn, hi, hb, hk, hw, Bool.false_eq_true, ite_false, ite_true, Id.run_pure]

/-- Inside the negative wrap interval, downward rounding adds the split constant. -/
theorem rem2pi_down_wrap (x : FV .f64) (hf : isfinite_IEEEFloat x = true)
    (hneg : le_float (zero_float .f64) x = false)
    (hlo : lt_float (neg_float pi4o2.1) x = true) (hhi : lt_float x pi4o2.1 = true) :
    rem2piDown x = JuliaLean.base.math.add22condh x (zero_float .f64) pi4o2.1 pi4o2.2 := by
  have raw := (remIEEEFinite x).symm.trans hf
  have hn := (remIEEEIsnan x).trans (remIEEEFiniteNotNan raw)
  have hi := (remIEEEInf64 x).trans (remIEEEFiniteNotInf raw)
  unfold rem2piDown
  exact selectRemWrap _ _ _ _ _ _ _ _ _ hn hi hhi hneg hlo

/-- Inside the positive wrap interval, upward rounding subtracts the split constant. -/
theorem rem2pi_up_wrap (x : FV .f64) (hf : isfinite_IEEEFloat x = true)
    (hpos : le_float x (zero_float .f64) = false)
    (hlo : lt_float (neg_float pi4o2.1) x = true) (hhi : lt_float x pi4o2.1 = true) :
    rem2piUp x = JuliaLean.base.math.add22condh x (zero_float .f64)
      (neg_float pi4o2.1) (neg_float pi4o2.2) := by
  have raw := (remIEEEFinite x).symm.trans hf
  have hn := (remIEEEIsnan x).trans (remIEEEFiniteNotNan raw)
  have hi := (remIEEEInf64 x).trans (remIEEEFiniteNotInf raw)
  unfold rem2piUp
  exact selectRemWrap _ _ _ _ _ _ _ _ _ hn hi hlo hpos hhi

theorem rem2pi_error_square (n d m e : Int) :
    (m*d-n*e)*((m*d+n*e)*d-2*n*d*e) =
      d*((m*d-n*e)*(m*d-n*e)) := by
  have htwo : 2*n = n+n := by omega
  have hmd : m*d*d = d*(m*d) := by ac_rfl
  have hned : n*e*d = d*(n*e) := by ac_rfl
  have hnde : n*d*e = d*(n*e) := by ac_rfl
  have hb : (m*d+n*e)*d-2*n*d*e = d*(m*d-n*e) := by
    calc
      _ = m*d*d+n*e*d-(n*d*e+n*d*e) := by
        rw [Int.add_mul, htwo, Int.add_mul, Int.add_mul]
      _ = d*(m*d)-d*(n*e) := by rw [hmd, hned, hnde]; omega
      _ = _ := by rw [Int.mul_sub]
  rw [hb]
  ac_rfl

theorem rem2pi_square_nonnegative (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Equal computed answers have equal exact-remainder error for every quotient. -/
theorem rem2pi_error_tie (x y : FV .f64) (q : Int)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    NoWorseExactRemainderError x y y q := by
  change 0 < x.toRat.2 ∧ 0 < y.toRat.2 ∧ 0 < y.toRat.2 ∧ _
  refine ⟨remIEEEDenominator x hx, remIEEEDenominator y hy,
    remIEEEDenominator y hy, ?_⟩
  simp only [Int.sub_self, Int.zero_mul]
  exact Int.le_refl 0

/-- Returning the input is optimal in the zero-quotient exact-remainder comparison. -/
theorem rem2pi_identity_error (x z : FV .f64)
    (hx : x.isfinite = true) (hz : z.isfinite = true) :
    NoWorseExactRemainderError x x z 0 := by
  change 0 < x.toRat.2 ∧ 0 < x.toRat.2 ∧ 0 < z.toRat.2 ∧ _
  refine ⟨remIEEEDenominator x hx, remIEEEDenominator x hx,
    remIEEEDenominator z hz, ?_⟩
  simp only [Int.mul_zero, Int.zero_mul, PiLinearNonnegative, ↓reduceIte]
  rw [rem2pi_error_square]
  exact Int.mul_nonneg (Int.ofNat_nonneg _) (rem2pi_square_nonnegative _)

/-- The downward identity interval satisfies the zero-quotient error comparison. -/
theorem rem2pi_down_fast_zero_quotient_error (x z : FV .f64)
    (hx : isfinite_IEEEFloat x = true) (hz : isfinite_IEEEFloat z = true)
    (hl : le_float (zero_float .f64) x = true) (hu : lt_float x pi4o2.1 = true) :
    NoWorseExactRemainderError x (rem2piDown x) z 0 := by
  have hraw := (remIEEEFinite x).symm.trans hx
  have hn := (remIEEEIsnan x).trans (remIEEEFiniteNotNan hraw)
  have hi := (remIEEEInf64 x).trans (remIEEEFiniteNotInf hraw)
  rw [rem2pi_down_small_nonnegative x hn hi hu hl]
  exact rem2pi_identity_error x z hraw ((remIEEEFinite z).symm.trans hz)

/-- The upward identity interval satisfies the zero-quotient error comparison. -/
theorem rem2pi_up_fast_zero_quotient_error (x z : FV .f64)
    (hx : isfinite_IEEEFloat x = true) (hz : isfinite_IEEEFloat z = true)
    (hl : lt_float (neg_float pi4o2.1) x = true) (hu : le_float x (zero_float .f64) = true) :
    NoWorseExactRemainderError x (rem2piUp x) z 0 := by
  have hraw := (remIEEEFinite x).symm.trans hx
  have hn := (remIEEEIsnan x).trans (remIEEEFiniteNotNan hraw)
  have hi := (remIEEEInf64 x).trans (remIEEEFiniteNotInf hraw)
  rw [rem2pi_up_small_nonpositive x hn hi hl hu]
  exact rem2pi_identity_error x z hraw ((remIEEEFinite z).symm.trans hz)

open JuliaLean.Proofs.RemainingGaps

/-- Finiteness of the ordinary comparison call, including signed-zero dividends. -/
private theorem rem2pi_comparison_mod_finite (x y : FV .f64)
    (hx : isfinite_IEEEFloat x = true) (hy : y.isfinite = true)
    (hyz : y.iszero = false) :
    isfinite_IEEEFloat (mod_AbstractFloat x y) = true := by
  rw [remIEEEFinite] at hx ⊢
  cases hz : x.iszero
  · exact (RemainderLoop.mod_finite_sign .f64 x y hx hy hz hyz).1
  · have hxz : iszero_float x = true := (RemainderLoop.source_eq_zero .f64 x).trans hz
    have hyz' : iszero_float y = false := (RemainderLoop.source_eq_zero .f64 y).trans hyz
    have hxi : isinf_callee x = false := RemainderSigned.source_isinf_finite .f64 x hx
    have hyn : isnan_callee y = false := (remIEEEIsnan y).trans (remIEEEFiniteNotNan hy)
    have hr : rem_IEEEFloat x y = x := by
      simp only [rem_IEEEFloat, hxz, hyz', hxi, hyn, Bool.not_true,
        Bool.and_false, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hrf : (rem_IEEEFloat x y).isfinite = true := by rw [hr, hx]
    rw [RemainderLoop.mod_branches .f64 x y hy hyz hrf]
    simpa only [hr, hz, ↓reduceIte] using DivisionZero.zero_finite .f64 y.signbit

private def atanTerm (q scale k : Nat) : Int :=
  (scale / ((2 * k + 1) * q ^ (2 * k + 1)) : Nat)

private def atanPrefix (q scale terms : Nat) : Int × Int :=
  (List.range terms).foldl (fun b k =>
    let t := atanTerm q scale k
    if k % 2 = 0 then (b.1 + t, b.2 + t + 1)
    else (b.1 - t - 1, b.2 - t)) (0, 0)

private theorem atanPrefix_succ (q scale k : Nat) :
    atanPrefix q scale (k + 1) =
      let b := atanPrefix q scale k
      let t := atanTerm q scale k
      if k % 2 = 0 then (b.1 + t, b.2 + t + 1)
      else (b.1 - t - 1, b.2 - t) := by
  unfold atanPrefix
  rw [List.range_succ, List.foldl_append] <;> rfl

private theorem atanBounds_prefix (q bits n : Nat) :
    JuliaLean.Spec.Pi.atanBounds q bits n =
      let b := atanPrefix q (2 ^ bits) n
      let t := atanTerm q (2 ^ bits) n
      if n % 2 = 0 then (b.1, b.2 + (t + 1))
      else (b.1 - (t + 1), b.2) := by
  let step (k : Nat) (b : Int × Int) :=
    let t := atanTerm q (2 ^ bits) k
    if k % 2 = 0 then (b.1 + t, b.2 + t + 1) else (b.1 - t - 1, b.2 - t)
  have hstep (k : Nat) (b : Int × Int) :
      (if k % 2 = 0 then pure (.yield (b.1 + atanTerm q (2 ^ bits) k,
        b.2 + atanTerm q (2 ^ bits) k + 1)) else pure
        (.yield (b.1 - atanTerm q (2 ^ bits) k - 1, b.2 - atanTerm q (2 ^ bits) k))) =
      (pure (ForInStep.yield (step k b)) : Id (ForInStep (Int × Int))) := by
    by_cases h : k % 2 = 0 <;> simp only [step, h, ite_true, ite_false]
  simp only [atanTerm] at hstep
  unfold JuliaLean.Spec.Pi.atanBounds
  by_cases h : n % 2 = 0 <;>
    simp only [hstep, List.forIn_pure_yield_eq_foldl, pure_bind, h, ite_true,
      ite_false, Id.run_pure] <;> rfl

private theorem atanTerm_step (q scale k : Nat) (hq : 0 < q) :
    atanTerm q scale (k + 1) ≤ atanTerm q scale k := by
  apply Int.ofNat_le.mpr
  apply Nat.div_le_div_left
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hq (by omega))
  · exact Nat.mul_pos (by omega) (Nat.pow_pos hq)

private theorem atanPrefix_upper (q scale e n : Nat) (hq : 0 < q)
    (he : e % 2 = 0) (hen : e ≤ n) :
    (atanPrefix q scale e).2 ≤ (atanPrefix q scale n).2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = e
    · simp [h]
    · by_cases hp : (n - 1) % 2 = 0
      · have hs := ih (n - 1) (by omega) (by omega)
        have ht : 0 ≤ atanTerm q scale (n - 1) := Int.natCast_nonneg _
        conv => rhs; rw [show n = (n - 1) + 1 by omega]
        simp only [atanPrefix_succ, ite_eq_left hp]
        omega
      · have hs := ih (n - 2) (by omega) (by omega)
        have h0 : (n - 2) % 2 = 0 := by omega
        have h1 : ((n - 2) + 1) % 2 ≠ 0 := by omega
        have ht := atanTerm_step q scale (n - 2) hq
        conv => rhs; rw [show n = (n - 2) + 1 + 1 by omega]
        simp only [atanPrefix_succ, ite_eq_left h0, ite_eq_right h1]
        omega

private theorem atanPrefix_lower (q scale e n : Nat) (hq : 0 < q)
    (he : e % 2 = 1) (hen : e ≤ n) :
    (atanPrefix q scale n).1 ≤ (atanPrefix q scale e).1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = e
    · simp [h]
    · by_cases hp : (n - 1) % 2 = 0
      · have hs := ih (n - 2) (by omega) (by omega)
        have h0 : (n - 2) % 2 ≠ 0 := by omega
        have h1 : ((n - 2) + 1) % 2 = 0 := by omega
        have ht := atanTerm_step q scale (n - 2) hq
        conv => lhs; rw [show n = (n - 2) + 1 + 1 by omega]
        simp only [atanPrefix_succ, ite_eq_right h0, ite_eq_left h1]
        omega
      · have hs := ih (n - 1) (by omega) (by omega)
        have ht : 0 ≤ atanTerm q scale (n - 1) := Int.natCast_nonneg _
        conv => lhs; rw [show n = (n - 1) + 1 by omega]
        simp only [atanPrefix_succ, ite_eq_right hp]
        omega

private theorem atanPrefix_scale (q scale m n : Nat) (hq : 0 < q) (hm : 0 < m) :
    (m : Int) * (atanPrefix q scale n).1 ≤ (atanPrefix q (m * scale) n).2 ∧
    (atanPrefix q (m * scale) n).1 ≤ (m : Int) * (atanPrefix q scale n).2 := by
  induction n with
  | zero => simp [atanPrefix]
  | succ n ih =>
    let d := (2 * n + 1) * q ^ (2 * n + 1)
    have hd : 0 < d := Nat.mul_pos (by omega) (Nat.pow_pos hq)
    have hlo : (m : Int) * atanTerm q scale n ≤ atanTerm q (m * scale) n := by
      change (m : Int) * (↑(scale / d) : Int) ≤ (↑((m * scale) / d) : Int)
      rw [← Int.natCast_mul, Int.ofNat_le]
      exact Nat.mul_div_le_mul_div_assoc m scale d
    have hhi : atanTerm q (m * scale) n ≤ (m : Int) * (atanTerm q scale n + 1) := by
      have ht : scale < (scale / d + 1) * d :=
        (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
      have ht' := Nat.mul_lt_mul_of_pos_left ht hm
      rw [← Nat.mul_assoc] at ht'
      change (↑((m * scale) / d) : Int) ≤ (m : Int) * ((↑(scale / d) : Int) + 1)
      rw [← Int.natCast_one, ← Int.natCast_add, ← Int.natCast_mul, Int.ofNat_le]
      exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hd).mpr ht')
    obtain ⟨il, iu⟩ := ih
    have hpos : 0 ≤ (m : Int) := Int.natCast_nonneg _
    by_cases he : n % 2 = 0 <;>
      simp only [atanPrefix_succ, he, ite_true, ite_false, Int.mul_add, Int.mul_sub, Int.mul_one] at * <;>
      constructor <;> omega

private theorem atanBounds_encloses_prefix (q bits n : Nat) :
    (JuliaLean.Spec.Pi.atanBounds q bits n).1 ≤ (atanPrefix q (2 ^ bits) n).1 ∧
    (atanPrefix q (2 ^ bits) n).2 ≤ (JuliaLean.Spec.Pi.atanBounds q bits n).2 := by
  have ht : 0 ≤ atanTerm q (2 ^ bits) n := Int.natCast_nonneg _
  by_cases he : n % 2 = 0 <;> simp only [atanBounds_prefix, he, ite_true, ite_false] <;>
    constructor <;> omega

private theorem twoPi_exact_parts :
    OrdinaryTwoPi64.toRat = (7074237752028440, 1125899906842624) := rfl

open JuliaLean.Spec.Pi (piBounds) in
/-- The stored high part divided by two is below the upper endpoint at every
depth. An even prefix for atan(1/5) and an odd prefix for atan(1/239) bound
the remaining terms. -/
private theorem twoPi_high_bound :
    ∀ depth, OrdinaryTwoPi64.toRat.1 * (piBounds depth).2.2 <
      (piBounds depth).2.1 * (2 * OrdinaryTwoPi64.toRat.2 : Nat) := by
  intro depth
  by_cases h : depth < 13
  · have hsmall : ∀ i : Fin 13, OrdinaryTwoPi64.toRat.1 * (piBounds i.val).2.2 <
        (piBounds i.val).2.1 * (2 * OrdinaryTwoPi64.toRat.2 : Nat) := by decide +kernel
    exact hsmall ⟨depth, h⟩
  · let m := 2 ^ (4 * (depth - 13))
    let base := 2 ^ 84
    have hm : 0 < m := Nat.two_pow_pos _
    have hscale : 2 ^ (4 * depth + 32) = m * base := by
      calc
        _ = (2 : Nat) ^ (4 * (depth - 13) + 84) := by
          congr 1
          omega
        _ = m * base := Nat.pow_add _ _ _
    have ha := (atanPrefix_scale 5 base m 14 (by decide) hm).1
    have hb := (atanPrefix_scale 239 base m 3 (by decide) hm).2
    have h5 := atanPrefix_upper 5 (2 ^ (4 * depth + 32)) 14 (depth + 1)
      (by decide) (by decide) (by omega)
    have h239 := atanPrefix_lower 239 (2 ^ (4 * depth + 32)) 3 (depth + 1)
      (by decide) (by decide) (by omega)
    have h5' := (atanBounds_encloses_prefix 5 (4 * depth + 32) (depth + 1)).2
    have h239' := (atanBounds_encloses_prefix 239 (4 * depth + 32) (depth + 1)).1
    rw [← hscale] at ha hb
    have ha' := Int.le_trans (Int.le_trans ha h5) h5'
    have hb' := Int.le_trans (Int.le_trans h239' h239) hb
    have hcert : (7074237752028440 : Int) * (base : Int) <
        (16 * (atanPrefix 5 base 14).1 - 4 * (atanPrefix 239 base 3).2) *
          2251799813685248 := by decide +kernel
    have hscaled := Int.mul_lt_mul_of_pos_left hcert (Int.ofNat_lt.mpr hm)
    rw [Int.mul_left_comm (m : Int) 7074237752028440, ← Int.natCast_mul,
      ← Int.mul_assoc, Int.mul_sub, Int.mul_left_comm (m : Int) 16,
      Int.mul_left_comm (m : Int) 4] at hscaled
    rw [twoPi_exact_parts]
    change (7074237752028440 : Int) * ((2 ^ (4 * depth + 32) : Nat) : Int) <
      (16 * (JuliaLean.Spec.Pi.atanBounds 5 (4 * depth + 32) (depth + 1)).2 -
        4 * (JuliaLean.Spec.Pi.atanBounds 239 (4 * depth + 32) (depth + 1)).1) *
        2251799813685248
    rw [hscale]
    apply Int.lt_of_lt_of_le hscaled
    apply Int.mul_le_mul_of_nonneg_right _ (by decide)
    exact Int.sub_le_sub (Int.mul_le_mul_of_nonneg_left ha' (by decide))
      (Int.mul_le_mul_of_nonneg_left hb' (by decide))

open JuliaLean.Proofs.base.float (good_fty) in
open JuliaLean.Proofs.base.float.FloatRoundDirections (le_key rational_order_scale) in
private theorem rem2pi_le_exact_iff (x y : FV .f64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) :
    Fl.le x y = true ↔ x.toRat.1 * (y.toRat.2 : Int) ≤ y.toRat.1 * (x.toRat.2 : Int) := by
  rw [le_key x y (remIEEEFiniteNotNan hx) (remIEEEFiniteNotNan hy), decide_eq_true_eq]
  obtain ⟨hd, hr⟩ := Fl.toRat_key (good_fty .f64) x hx
  obtain ⟨he, hs⟩ := Fl.toRat_key (good_fty .f64) y hy
  exact rational_order_scale _ _ _ _ _ _ _ (Int.ofNat_lt.mpr hd) (Int.ofNat_lt.mpr he)
    (Int.ofNat_lt.mpr (Nat.two_pow_pos _)) hr.symm hs.symm

private theorem rem2pi_le_exact (x y : FV .f64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (h : Fl.le x y = true) :
    x.toRat.1 * (y.toRat.2 : Int) ≤ y.toRat.1 * (x.toRat.2 : Int) :=
  (rem2pi_le_exact_iff x y hx hy).mp h

private theorem rem2pi_cross_lt (n d m e s u : Int) (hd : 0 < d) (he : 0 < e)
    (hs : 0 ≤ s) (h : n * e ≤ m * d) (hl : m * s < u * (2 * e)) :
    n * s < u * (2 * d) := by
  have h0 := Int.mul_le_mul_of_nonneg_right h hs
  have h1 := Int.mul_lt_mul_of_pos_right hl hd
  rw [show n * e * s = n * s * e by ac_rfl] at h0
  rw [show m * s * d = m * d * s by ac_rfl,
    show u * (2 * e) * d = u * (2 * d) * e by ac_rfl] at h1
  exact (Int.mul_lt_mul_right he).mp (Int.lt_of_le_of_lt h0 h1)

private theorem rem2pi_cross_cut (n d m e s u : Int) (hd : 0 < d) (he : 0 < e)
    (hs : 0 ≤ s) (h : n * e ≤ m * d) (hl : m * s < u * (2 * e))
    (hu : u * (2 * d) < n * s) : False :=
  Int.not_lt.mpr (Int.le_of_lt (rem2pi_cross_lt n d m e s u hd he hs h hl)) hu

private theorem rem2pi_not_above_pi (n : Int) (d : Nat) (hd : 0 < d)
    (h : n * (OrdinaryTwoPi64.toRat.2 : Int) ≤ OrdinaryTwoPi64.toRat.1 * d) :
    ¬ JuliaLean.Spec.Pi.piBelowRational n (2 * d) := by
  intro hc
  obtain ⟨_, depth, hupper⟩ := hc
  let s : Int := (JuliaLean.Spec.Pi.piBounds depth).2.2
  let u := (JuliaLean.Spec.Pi.piBounds depth).2.1
  let e : Int := OrdinaryTwoPi64.toRat.2
  let m := OrdinaryTwoPi64.toRat.1
  have hs : 0 ≤ s := Int.natCast_nonneg _
  have he : 0 < e := by decide +kernel
  have htwo : ((2 : Nat) : Int) = (2 : Int) := rfl
  apply rem2pi_cross_cut n (d : Int) m e s u (Int.ofNat_lt.mpr hd) he hs h
  · simpa only [Int.natCast_mul, htwo, m, s, u, e] using twoPi_high_bound depth
  · simpa only [Int.natCast_mul, htwo, u, s] using hupper

open JuliaLean.Spec.Pi (piBounds rationalBelowPi) in
private theorem rem2pi_below_pi_of_le_high (n : Int) (d : Nat) (hd : 0 < d)
    (h : n * (OrdinaryTwoPi64.toRat.2 : Int) ≤ OrdinaryTwoPi64.toRat.1 * d) :
    rationalBelowPi n (2 * d) := by
  let s : Int := (piBounds 14).2.2
  let l := (piBounds 14).1
  let e : Int := OrdinaryTwoPi64.toRat.2
  let m := OrdinaryTwoPi64.toRat.1
  have hcert : m * s < l * (2 * e) := by decide +kernel
  have htwo : ((2 : Nat) : Int) = (2 : Int) := rfl
  refine ⟨Nat.mul_pos (by decide) hd, 14, ?_⟩
  simpa only [Int.natCast_mul, htwo, s, l] using
    rem2pi_cross_lt n (d : Int) m e s l (Int.ofNat_lt.mpr hd) (by decide +kernel)
      (Int.natCast_nonneg _) h hcert

private theorem rem2pi_neg_le_high (x : FV .f64) (hf : x.isfinite = true)
    (hl : lt_float (neg_float pi4o2.1) x = true) :
    -x.toRat.1 * (OrdinaryTwoPi64.toRat.2 : Int) ≤ OrdinaryTwoPi64.toRat.1 * x.toRat.2 := by
  let m := neg_float pi4o2.1
  have hlt : Fl.le m x = true := by
    change Fl.lt m x = true at hl
    simp only [Fl.le, hl, Bool.true_or]
  have hbound := rem2pi_le_exact m x (by decide) hf hlt
  have hm : m = Fl.neg OrdinaryTwoPi64 := by decide +kernel
  rw [hm, (remIEEENegRat (T := .f64) OrdinaryTwoPi64).2,
    Prod.fst, Prod.snd, Int.neg_mul] at hbound
  rw [Int.neg_mul]
  simpa only [Int.neg_neg] using Int.neg_le_neg hbound

private theorem rem2pi_down_zero_quotient (x : FV .f64)
    (hx : isfinite_IEEEFloat x = true)
    (hl : le_float (zero_float .f64) x = true) (hu : Fl.le x OrdinaryTwoPi64 = true) :
    ExactDownPiQuotient x 0 := by
  have hf := (remIEEEFinite x).symm.trans hx
  have hn := rem2pi_le_exact (zero_float .f64) x (by decide) hf hl
  have hz : (zero_float .f64).toRat.1 = 0 := rfl
  have hd : 0 < ((zero_float .f64).toRat.2 : Int) := by decide +kernel
  rw [hz, Int.zero_mul] at hn
  have hnonneg : 0 ≤ x.toRat.1 := (Int.mul_le_mul_right hd).mp (by simpa only [Int.zero_mul] using hn)
  have hbound := rem2pi_le_exact x OrdinaryTwoPi64 hf (by decide) hu
  have hxden := remIEEEDenominator x hf
  change 0 < x.toRat.2 ∧ PiLinearNonnegative x.toRat.1 (0 * (x.toRat.2 : Int)) ∧
    ¬ PiLinearNonnegative x.toRat.1 (-2 * (x.toRat.2 : Int))
  refine ⟨hxden, ?_, ?_⟩
  · simpa only [Int.zero_mul, PiLinearNonnegative, ↓reduceIte] using hnonneg
  · have hneg : -2 * (x.toRat.2 : Int) < 0 :=
      Int.mul_neg_of_neg_of_pos (by decide) (Int.ofNat_lt.mpr hxden)
    have hmag : (-2 * (x.toRat.2 : Int)).natAbs = 2 * x.toRat.2 := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      rfl
    simpa only [PiLinearNonnegative, ite_eq_right (Int.ne_of_lt hneg),
      ite_eq_right (Int.not_lt.mpr (Int.le_of_lt hneg)), hmag] using
      rem2pi_not_above_pi x.toRat.1 x.toRat.2 hxden hbound

/-- The source's nonnegative identity interval has the exact floor quotient zero. -/
theorem rem2pi_down_fast_quotient (x : FV .f64)
    (hx : isfinite_IEEEFloat x = true)
    (hl : le_float (zero_float .f64) x = true) (hu : lt_float x pi4o2.1 = true) :
    ExactDownPiQuotient x 0 := by
  apply rem2pi_down_zero_quotient x hx hl
  change Fl.lt x OrdinaryTwoPi64 = true at hu
  simp only [Fl.le, hu, Bool.true_or]

/-- Reversing the dividend negates the exact floor quotient into a ceiling quotient. -/
theorem rem2pi_neg_up_quotient (x : FV .f64) (q : Int) :
    ExactUpPiQuotient (Fl.neg x) (-q) ↔ ExactDownPiQuotient x q := by
  unfold ExactUpPiQuotient ExactDownPiQuotient
  rw [(remIEEENegRat (T := .f64) x).2]
  dsimp only
  have hfirst : 2 * -q = -2 * q := by rw [Int.mul_neg, Int.neg_mul]
  have hsecond : 2 * (-q - 1) = -2 * (q + 1) := by
    rw [Int.mul_sub, Int.mul_neg, Int.mul_add, Int.neg_mul]
    omega
  rw [Int.neg_neg, hfirst, hsecond]

/-- Negating the dividend, both candidate remainders, and the quotient
preserves the exact absolute-error comparison. -/
theorem rem2pi_neg_accuracy (x y z : FV .f64) (q : Int) :
    NoWorseExactRemainderError (Fl.neg x) (Fl.neg y) (Fl.neg z) (-q) ↔
      NoWorseExactRemainderError x y z q := by
  unfold NoWorseExactRemainderError
  rw [(remIEEENegRat (T := .f64) x).2, (remIEEENegRat (T := .f64) y).2,
    (remIEEENegRat (T := .f64) z).2]
  dsimp only
  have negDiff (a b : Int) : -a - -b = -(a - b) := by omega
  simp only [Int.neg_mul, Int.mul_neg, ← Int.neg_add, negDiff, Int.neg_neg]

/-- The source's nonpositive identity interval has the exact ceiling quotient zero. -/
theorem rem2pi_up_fast_quotient (x : FV .f64)
    (hx : isfinite_IEEEFloat x = true)
    (hl : lt_float (neg_float pi4o2.1) x = true) (hu : le_float x (zero_float .f64) = true) :
    ExactUpPiQuotient x 0 := by
  have hf := (remIEEEFinite x).symm.trans hx
  have hn := rem2pi_le_exact x (zero_float .f64) hf (by decide) hu
  have hz : (zero_float .f64).toRat.1 = 0 := rfl
  have hd : 0 < ((zero_float .f64).toRat.2 : Int) := by decide +kernel
  rw [hz, Int.zero_mul] at hn
  have hnonpos : x.toRat.1 ≤ 0 := (Int.mul_le_mul_right hd).mp (by simpa only [Int.zero_mul] using hn)
  have hr := rem2pi_neg_le_high x hf hl
  have hxden := remIEEEDenominator x hf
  change 0 < x.toRat.2 ∧ PiLinearNonnegative (-x.toRat.1) (0 * (x.toRat.2 : Int)) ∧
    ¬ PiLinearNonnegative (-x.toRat.1) (-2 * (x.toRat.2 : Int))
  refine ⟨hxden, ?_, ?_⟩
  · simp only [Int.zero_mul, PiLinearNonnegative, ↓reduceIte]
    omega
  · have hneg : -2 * (x.toRat.2 : Int) < 0 :=
      Int.mul_neg_of_neg_of_pos (by decide) (Int.ofNat_lt.mpr hxden)
    have hmag : (-2 * (x.toRat.2 : Int)).natAbs = 2 * x.toRat.2 := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      rfl
    simpa only [PiLinearNonnegative, ite_eq_right (Int.ne_of_lt hneg),
      ite_eq_right (Int.not_lt.mpr (Int.le_of_lt hneg)), hmag] using
      rem2pi_not_above_pi (-x.toRat.1) x.toRat.2 hxden hr

/-- The downward branch that adds the high and low parts of 2π has floor quotient −1. -/
theorem rem2pi_down_wrap_quotient (x : FV .f64)
    (hx : isfinite_IEEEFloat x = true)
    (hs : le_float (zero_float .f64) x = false)
    (hl : lt_float (neg_float pi4o2.1) x = true) :
    ExactDownPiQuotient x (-1) := by
  have hf := (remIEEEFinite x).symm.trans hx
  have hxd := remIEEEDenominator x hf
  change 0 < x.toRat.2 ∧ PiLinearNonnegative x.toRat.1 (2 * (x.toRat.2 : Int)) ∧
    ¬ PiLinearNonnegative x.toRat.1 (0 * (x.toRat.2 : Int))
  refine ⟨hxd, ?_, ?_⟩
  · have hpos : 0 < 2 * (x.toRat.2 : Int) :=
      Int.mul_pos (by decide) (Int.ofNat_lt.mpr hxd)
    have hmag : (2 * (x.toRat.2 : Int)).natAbs = 2 * x.toRat.2 := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      rfl
    rw [PiLinearNonnegative, ite_eq_right (Int.ne_of_gt hpos), ite_eq_left hpos, hmag]
    exact rem2pi_below_pi_of_le_high (-x.toRat.1) x.toRat.2 hxd (rem2pi_neg_le_high x hf hl)
  · simp only [Int.zero_mul, PiLinearNonnegative, ↓reduceIte]
    intro hnonneg
    have hz : (zero_float .f64).toRat.1 = 0 := rfl
    have hle := (rem2pi_le_exact_iff (zero_float .f64) x (by decide) hf).mpr (by
      rw [hz, Int.zero_mul]
      exact Int.mul_nonneg hnonneg (Int.natCast_nonneg _))
    change Fl.le (zero_float .f64) x = false at hs
    exact Bool.false_ne_true (hs.symm.trans hle)

/-- The positive branch that subtracts the two parts of 2π has ceiling quotient one. -/
theorem rem2pi_up_wrap_quotient (x : FV .f64)
    (hx : isfinite_IEEEFloat x = true)
    (hs : le_float x (zero_float .f64) = false)
    (hu : lt_float x pi4o2.1 = true) :
    ExactUpPiQuotient x 1 := by
  have hf := (remIEEEFinite x).symm.trans hx
  have hxd := remIEEEDenominator x hf
  change 0 < x.toRat.2 ∧ PiLinearNonnegative (-x.toRat.1) (2 * (x.toRat.2 : Int)) ∧
    ¬ PiLinearNonnegative (-x.toRat.1) (0 * (x.toRat.2 : Int))
  refine ⟨hxd, ?_, ?_⟩
  · have hpos : 0 < 2 * (x.toRat.2 : Int) :=
      Int.mul_pos (by decide) (Int.ofNat_lt.mpr hxd)
    have hmag : (2 * (x.toRat.2 : Int)).natAbs = 2 * x.toRat.2 := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      rfl
    have hle : Fl.le x OrdinaryTwoPi64 = true := by
      change Fl.lt x OrdinaryTwoPi64 = true at hu
      simp only [Fl.le, hu, Bool.true_or]
    have hbound := rem2pi_le_exact x OrdinaryTwoPi64 hf (by decide) hle
    rw [PiLinearNonnegative, ite_eq_right (Int.ne_of_gt hpos), ite_eq_left hpos,
      hmag, Int.neg_neg]
    exact rem2pi_below_pi_of_le_high x.toRat.1 x.toRat.2 hxd hbound
  · simp only [Int.zero_mul, PiLinearNonnegative, ↓reduceIte]
    intro hnonpos
    have hz : (zero_float .f64).toRat.1 = 0 := rfl
    have hle := (rem2pi_le_exact_iff x (zero_float .f64) hf (by decide)).mpr (by
      rw [hz, Int.zero_mul]
      exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _))
    change Fl.le x (zero_float .f64) = false at hs
    exact Bool.false_ne_true (hs.symm.trans hle)

/-- The downward endpoint takes the reduction branch even though its exact
floor quotient is zero. -/
theorem rem2pi_down_high_endpoint : rem2piDown OrdinaryTwoPi64 = OrdinaryTwoPi64 := by
  decide +kernel

/-- The upward endpoint takes the reduction branch at the negative high part. -/
theorem rem2pi_up_low_endpoint :
    rem2piUp (neg_float OrdinaryTwoPi64) = neg_float OrdinaryTwoPi64 := by
  decide +kernel

/-- At the two stored endpoints the exact quotient is zero, so returning
the input is optimal against the ordinary comparison remainder. -/
theorem rem2pi_endpoints_accuracy :
    (ExactDownPiQuotient OrdinaryTwoPi64 0 ∧
      ∃ z, JuliaLean.base.div.rem_Down (fun a b => .ok (mod_AbstractFloat a b))
        OrdinaryTwoPi64 OrdinaryTwoPi64 = .ok z ∧
        NoWorseExactRemainderError OrdinaryTwoPi64 (rem2piDown OrdinaryTwoPi64) z 0) ∧
    (ExactUpPiQuotient (neg_float OrdinaryTwoPi64) 0 ∧
      ∃ z, JuliaLean.base.div.rem_Up (fun a b => .ok (mod_AbstractFloat a b))
        neg_IEEEFloat (neg_float OrdinaryTwoPi64) OrdinaryTwoPi64 = .ok z ∧
        NoWorseExactRemainderError (neg_float OrdinaryTwoPi64)
          (rem2piUp (neg_float OrdinaryTwoPi64)) z 0) := by
  have hq : ExactDownPiQuotient OrdinaryTwoPi64 0 :=
    rem2pi_down_zero_quotient _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hup : ExactUpPiQuotient (neg_float OrdinaryTwoPi64) 0 :=
    (rem2pi_neg_up_quotient OrdinaryTwoPi64 0).mpr hq
  have hfinite : isfinite_IEEEFloat OrdinaryTwoPi64 = true := by decide +kernel
  have hneg : isfinite_IEEEFloat (neg_float OrdinaryTwoPi64) = true := by decide +kernel
  have hd := rem2pi_comparison_mod_finite OrdinaryTwoPi64 OrdinaryTwoPi64
    hfinite hfinite (by decide +kernel)
  have hu := rem2pi_comparison_mod_finite (neg_float OrdinaryTwoPi64) (neg_float OrdinaryTwoPi64)
    hneg hneg (by decide +kernel)
  rw [rem2pi_down_high_endpoint, rem2pi_up_low_endpoint]
  exact ⟨⟨hq, _, rfl, rem2pi_identity_error _ _ (by decide +kernel)
      ((remIEEEFinite _).symm.trans hd)⟩,
    ⟨hup, _, rfl, rem2pi_identity_error _ _ (by decide +kernel)
      ((remIEEEFinite _).symm.trans hu)⟩⟩

/-- In the downward identity branch, the ordinary remainder exists and
cannot be more accurate than the returned input. -/
theorem rem2pi_down_fast_accuracy (x : FV .f64)
    (hx : isfinite_IEEEFloat x = true)
    (hl : le_float (zero_float .f64) x = true) (hu : lt_float x pi4o2.1 = true) :
    ∃ z : FV .f64,
      JuliaLean.base.div.rem_Down (fun a b => .ok (mod_AbstractFloat a b))
        x OrdinaryTwoPi64 = .ok z ∧
      isfinite_IEEEFloat (rem2piDown x) = true ∧ isfinite_IEEEFloat z = true ∧
      ∃ q : Int, ExactDownPiQuotient x q ∧ NoWorseExactRemainderError x (rem2piDown x) z q := by
  have hz := rem2pi_comparison_mod_finite x OrdinaryTwoPi64 hx (by decide) (by decide)
  exact ⟨_, rfl, (rem2pi_down_fast_range x hx hl hu).1, hz, 0,
    rem2pi_down_fast_quotient x hx hl hu,
    rem2pi_down_fast_zero_quotient_error x _ hx hz hl hu⟩

/-- The upward identity branch has the same comparison with a negative divisor. -/
theorem rem2pi_up_fast_accuracy (x : FV .f64)
    (hx : isfinite_IEEEFloat x = true)
    (hl : lt_float (neg_float pi4o2.1) x = true) (hu : le_float x (zero_float .f64) = true) :
    ∃ z : FV .f64,
      JuliaLean.base.div.rem_Up (fun a b => .ok (mod_AbstractFloat a b))
        neg_IEEEFloat x OrdinaryTwoPi64 = .ok z ∧
      isfinite_IEEEFloat (rem2piUp x) = true ∧ isfinite_IEEEFloat z = true ∧
      ∃ q : Int, ExactUpPiQuotient x q ∧ NoWorseExactRemainderError x (rem2piUp x) z q := by
  have hz := rem2pi_comparison_mod_finite x (neg_IEEEFloat OrdinaryTwoPi64) hx
    (by decide) (by decide)
  exact ⟨_, rfl, (rem2pi_up_fast_range x hx hl hu).1, hz, 0,
    rem2pi_up_fast_quotient x hx hl hu,
    rem2pi_up_fast_zero_quotient_error x _ hx hz hl hu⟩

/-- Full downward range and nonfinite specification over every Float64 bit pattern. -/
theorem DownRangeAndNonfinite_proven : DownRangeAndNonfinite := by
  intro x
  dsimp only
  cases hx : isfinite_IEEEFloat x
  · simp only [Bool.false_eq_true, ite_false]
    exact (rem2pi_nonfinite x hx).1
  · simp only [ite_true]
    have hfin : x.isfinite = true := (remIEEEFinite x).symm.trans hx
    have hr := JuliaLean.Proofs.base.special.rem2pi.Range.rem2piDown_range_finite x hfin
    refine ⟨(remIEEEFinite _).trans hr.1, hr.2.1, hr.2.2⟩

theorem DownRangeAndNonfiniteReasonable_proven : DownRangeAndNonfiniteReasonable :=
  DownRangeAndNonfiniteReasonable_weaken DownRangeAndNonfinite_proven

/-- Full upward range and nonfinite specification over every Float64 bit pattern. -/
theorem UpRangeAndNonfinite_proven : UpRangeAndNonfinite := by
  intro x
  dsimp only
  cases hx : isfinite_IEEEFloat x
  · simp only [Bool.false_eq_true, ite_false]
    exact (rem2pi_nonfinite x hx).2
  · simp only [ite_true]
    have hfin : x.isfinite = true := (remIEEEFinite x).symm.trans hx
    have hr := JuliaLean.Proofs.base.special.rem2pi.Range.rem2piUp_range_finite x hfin
    refine ⟨(remIEEEFinite _).trans hr.1, hr.2.1, hr.2.2⟩

theorem UpRangeAndNonfiniteReasonable_proven : UpRangeAndNonfiniteReasonable :=
  UpRangeAndNonfiniteReasonable_weaken UpRangeAndNonfinite_proven

/-- Full downward high-precision remainder accuracy specification over every Float64 bit pattern. -/
theorem DownHighPrecisionAccuracy_proven : DownHighPrecisionAccuracy := by
  intro x
  dsimp only
  cases hx : isfinite_IEEEFloat x
  · simp only [Bool.false_eq_true, ite_false]
    exact (rem2pi_nonfinite x hx).1
  · simp only [ite_true]
    have hfin : x.isfinite = true := (remIEEEFinite x).symm.trans hx
    by_cases hlt : lt_float x pi4o2.1 = true
    · by_cases hge0 : le_float (zero_float .f64) x = true
      · exact rem2pi_down_fast_accuracy x hx hge0 hlt
      · have hneg := Bool.eq_false_iff.mpr hge0
        by_cases hgt : lt_float (neg_float pi4o2.1) x = true
        · have h := JuliaLean.Proofs.base.special.rem2pi.Accuracy.rem2piDown_wrap_accuracy x hfin hneg hgt
          exact ⟨_, rfl, (remIEEEFinite _).trans h.1, (remIEEEFinite _).trans h.2.1, -1, h.2.2.1, h.2.2.2⟩
        · have hmag := JuliaLean.Proofs.base.special.rem2pi.Range.mag_ge_of_not_gt_npi4o2 x hfin (Bool.eq_false_iff.mpr hgt)
          have h := JuliaLean.Proofs.base.special.rem2pi.Accuracy.rem2piDown_reduction_accuracy x hfin hmag
          exact ⟨_, rfl, (remIEEEFinite _).trans h.1, (remIEEEFinite _).trans h.2.1, h.2.2⟩
    · have hmag := JuliaLean.Proofs.base.special.rem2pi.Range.mag_ge_of_not_lt_pi4o2 x hfin (Bool.eq_false_iff.mpr hlt)
      have h := JuliaLean.Proofs.base.special.rem2pi.Accuracy.rem2piDown_reduction_accuracy x hfin hmag
      exact ⟨_, rfl, (remIEEEFinite _).trans h.1, (remIEEEFinite _).trans h.2.1, h.2.2⟩

theorem DownHighPrecisionAccuracyReasonable_proven : DownHighPrecisionAccuracyReasonable :=
  DownHighPrecisionAccuracyReasonable_weaken DownHighPrecisionAccuracy_proven

/-- Full upward high-precision remainder accuracy specification over every Float64 bit pattern. -/
theorem UpHighPrecisionAccuracy_proven : UpHighPrecisionAccuracy := by
  intro x
  dsimp only
  cases hx : isfinite_IEEEFloat x
  · simp only [Bool.false_eq_true, ite_false]
    exact (rem2pi_nonfinite x hx).2
  · simp only [ite_true]
    have hfin : x.isfinite = true := (remIEEEFinite x).symm.trans hx
    by_cases hgt : lt_float (neg_float pi4o2.1) x = true
    · by_cases hle0 : le_float x (zero_float .f64) = true
      · exact rem2pi_up_fast_accuracy x hx hgt hle0
      · have hpos := Bool.eq_false_iff.mpr hle0
        by_cases hlt : lt_float x pi4o2.1 = true
        · have h := JuliaLean.Proofs.base.special.rem2pi.Accuracy.rem2piUp_wrap_accuracy x hfin hpos hlt
          exact ⟨_, rfl, (remIEEEFinite _).trans h.1, (remIEEEFinite _).trans h.2.1, 1, h.2.2.1, h.2.2.2⟩
        · have hmag := JuliaLean.Proofs.base.special.rem2pi.Range.mag_ge_of_not_lt_pi4o2 x hfin (Bool.eq_false_iff.mpr hlt)
          have h := JuliaLean.Proofs.base.special.rem2pi.Accuracy.rem2piUp_reduction_accuracy x hfin hmag
          exact ⟨_, rfl, (remIEEEFinite _).trans h.1, (remIEEEFinite _).trans h.2.1, h.2.2⟩
    · have hmag := JuliaLean.Proofs.base.special.rem2pi.Range.mag_ge_of_not_gt_npi4o2 x hfin (Bool.eq_false_iff.mpr hgt)
      have h := JuliaLean.Proofs.base.special.rem2pi.Accuracy.rem2piUp_reduction_accuracy x hfin hmag
      exact ⟨_, rfl, (remIEEEFinite _).trans h.1, (remIEEEFinite _).trans h.2.1, h.2.2⟩

theorem UpHighPrecisionAccuracyReasonable_proven : UpHighPrecisionAccuracyReasonable :=
  UpHighPrecisionAccuracyReasonable_weaken UpHighPrecisionAccuracy_proven

end JuliaLean.Derived.Topic4.Group18

namespace JuliaLean.Proofs.base.special.rem2pi

open JuliaLean.Registry
open JuliaLean.Proofs.base.special.rem2piArchiveSectionA

def entries : List Entry := [
  { id := "mathfuncs-rem2pi-float32-range-v2", juliaFile := "base/special/rem2pi.jl",
    juliaFns := ["mod2pi", "rem2pi"],
    statement := "For every Float32 input encoding, mod2pi returns a finite value within [0,2π) on finite inputs and returns NaN on nonfinite inputs.",
    source := "base/math.jl:1221-1241; base/special/rem2pi.jl:68-98,133 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .refuted,
    prop := ``JuliaLean.Proofs.base.special.rem2piArchiveSectionA.Mod2piFloat32Range,
    thm := some ``JuliaLean.Derived.Topic4.Group18.rem2pi32_range_refuted,
    rprop := some ``JuliaLean.Proofs.base.special.rem2piArchiveSectionA.Mod2piFloat32RangeReasonable,
    rweaken := some ``JuliaLean.Proofs.base.special.rem2piArchiveSectionA.Mod2piFloat32RangeReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.Derived.Topic4.Group18.Mod2piFloat32RangeReasonable_refuted,
    issue := "No direct duplicate found; #5537 (closed, related); PR #33853 (merged, related). See bugs/mathfuncs-mod2pi-ieee-range.yaml and bugs/mathfuncs-rem2pi-float32-range.yaml.",
    notes := "The negative smallest Float32 subnormal returns bits 0x40c90fdb, above exact 2π. See bugs/mathfuncs-mod2pi-ieee-range.yaml." },
  { id := "mathcov-special-rem2pi-l68-v2", juliaFile := "base/special/rem2pi.jl",
    juliaFns := ["rem2pi"],
    statement := "For every Float64 input, rem2pi with RoundDown returns a finite value within [0,2π] on finite inputs and returns NaN on nonfinite inputs.",
    source := "base/special/rem2pi.jl:68-98; base/math.jl:1188-1207 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.special.rem2piArchiveSectionA.DownRangeAndNonfinite,
    thm := some ``JuliaLean.Derived.Topic4.Group18.DownRangeAndNonfinite_proven,
    rprop := some ``DownRangeAndNonfiniteReasonable, rweaken := some ``DownRangeAndNonfiniteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Derived.Topic4.Group18.DownRangeAndNonfiniteReasonable_proven,
    notes := "Proved across all Float64 bit patterns via FloatArith, CodyWaite, PayneHanek, and Range." },
  { id := "mathcov-special-rem2pi-l100-v2", juliaFile := "base/special/rem2pi.jl",
    juliaFns := ["rem2pi"],
    statement := "For every Float64 input, rem2pi with RoundUp returns a finite value within [-2π,0] on finite inputs and returns NaN on nonfinite inputs.",
    source := "base/special/rem2pi.jl:100-132; base/math.jl:1188-1207 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.special.rem2piArchiveSectionA.UpRangeAndNonfinite,
    thm := some ``JuliaLean.Derived.Topic4.Group18.UpRangeAndNonfinite_proven,
    rprop := some ``UpRangeAndNonfiniteReasonable, rweaken := some ``UpRangeAndNonfiniteReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Derived.Topic4.Group18.UpRangeAndNonfiniteReasonable_proven,
    notes := "Proved across all Float64 bit patterns via FloatArith, CodyWaite, PayneHanek, and Range." },
  { id := "rem2pi-down-high-precision-remainder", juliaFile := "base/special/rem2pi.jl",
    juliaFns := ["rem2pi", "rem"],
    statement := "For every finite Float64 input, rem2pi with RoundDown returns a finite result whose absolute error from the exact-2π remainder is no greater than ordinary rem with the Float64 approximation to 2π. Nonfinite inputs return NaN.",
    source := "base/special/rem2pi.jl:68-99; base/div.jl:128; base/math.jl:1188-1207 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.special.rem2piArchiveSectionA.DownHighPrecisionAccuracy,
    thm := some ``JuliaLean.Derived.Topic4.Group18.DownHighPrecisionAccuracy_proven,
    rprop := some ``DownHighPrecisionAccuracyReasonable, rweaken := some ``DownHighPrecisionAccuracyReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Derived.Topic4.Group18.DownHighPrecisionAccuracyReasonable_proven,
    notes := "Proved across all Float64 bit patterns via PiCert, KernelAccuracy, and Accuracy (fast identity, wrap interval, and Cody-Waite / Payne-Hanek reduction)." },
  { id := "rem2pi-up-high-precision-remainder", juliaFile := "base/special/rem2pi.jl",
    juliaFns := ["rem2pi", "rem"],
    statement := "For every finite Float64 input, rem2pi with RoundUp returns a finite result whose absolute error from the exact-2π remainder is no greater than ordinary rem with the Float64 approximation to 2π. Nonfinite inputs return NaN.",
    source := "base/special/rem2pi.jl:100-132; base/div.jl:129; base/math.jl:1188-1207 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.special.rem2piArchiveSectionA.UpHighPrecisionAccuracy,
    thm := some ``JuliaLean.Derived.Topic4.Group18.UpHighPrecisionAccuracy_proven,
    rprop := some ``UpHighPrecisionAccuracyReasonable, rweaken := some ``UpHighPrecisionAccuracyReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Derived.Topic4.Group18.UpHighPrecisionAccuracyReasonable_proven,
    notes := "Proved across all Float64 bit patterns via PiCert, KernelAccuracy, and Accuracy (fast identity, wrap interval, and Cody-Waite / Payne-Hanek reduction)." }
]

end JuliaLean.Proofs.base.special.rem2pi
