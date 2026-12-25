import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.floatfuncs
import JuliaLean.Bindings.base.floatfuncs
import JuliaLean.Bindings.base.math
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip
import JuliaLean.Proofs.base.complex.ieee.small_float_exactness
import JuliaLean.Proofs.base.math

namespace JuliaLean.Proofs.base.floatfuncsArchiveSectionA

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl)

/-!
The public subjects below are the installed `base.floatfuncs` definitions.
The existing binding modules supply their concrete callees. No arbitrary
operation record, correctness assumption, or copy of an algorithm is introduced.
IEEE classifications and exact rational observations describe the input/output
bit patterns; `Fl.roundRat` is the independent nearest-even value specification.
-/

/-- Keep the installed concrete IEEE callees and obtain the promoted operands
from the existing source same-type promotion method. Its two-element list
represents the source tuple, so both projections have statically valid indices.
Julia source: base/promotion.jl:441 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-/
def sourceNumberApproxOps (T : FTy) :
    JuliaLean.base.floatfuncs.NumberApproxOps (FV T) (FV T) (FV T) (FV T) :=
  { (JuliaLean.Bindings.base.floatfuncs.numberApproxOps T) with
    promote := fun x y =>
      let promoted := JuliaLean.base.promotion.promoteSameType x y []
      (promoted[0]'(by simp [promoted, JuliaLean.base.promotion.promoteSameType]),
       promoted[1]'(by simp [promoted, JuliaLean.base.promotion.promoteSameType])) }

/-- For every IEEE format and runtime FMA configuration, fma rounds the exact
product-plus-sum once, including signed zero, overflow, underflow, and all
nonfinite input combinations, without constraining NaN payloads.
Julia source: base/floatfuncs.jl:350-361,413-466 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/floatfuncs.jl:341-348; doc/src/base/math.md:13;
doc/src/manual/integers-and-floating-point-numbers.md:374-435,523-531 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Registry ID: floatfuncs-fma-exact
-/
def FmaSingleRounding : Prop :=
  ∀ (machine : JuliaLean.Bindings.base.math.Machine) (T : FTy) (x y z : FV T),
    let result := JuliaLean.base.floatfuncs.fma_IEEEFloat
      (JuliaLean.Bindings.base.math.floatFmaOps machine) x y z
    let productSign := x.signbit != y.signbit
    if x.isnan || y.isnan || z.isnan then
      result.isnan = true
    else if (x.isinf && y.iszero) || (x.iszero && y.isinf) then
      result.isnan = true
    else if x.isinf || y.isinf then
      if z.isinf && (productSign != z.signbit) then
        result.isnan = true
      else
        result = Fl.inf productSign
    else if z.isinf then
      result = z
    else
      let (xn, xd) := x.toRat
      let (yn, yd) := y.toRat
      let (zn, zd) := z.toRat
      let exactNumerator := xn * yn * (zd : Int) + zn * (xd : Int) * (yd : Int)
      let exactDenominator := xd * yd * zd
      let negativeZero := (x.iszero || y.iszero) && z.iszero && productSign && z.signbit
      result = Fl.roundRat exactNumerator exactDenominator negativeZero

/-- The single-rounding contract with reasonable IEEE inputs. -/
def FmaSingleRoundingReasonable : Prop :=
  ∀ (machine : JuliaLean.Bindings.base.math.Machine) (T : FTy) (x y z : FV T),
    JuliaLean.Reasonable.ReasonableFl x → JuliaLean.Reasonable.ReasonableFl y →
    JuliaLean.Reasonable.ReasonableFl z →
    let result := JuliaLean.base.floatfuncs.fma_IEEEFloat
      (JuliaLean.Bindings.base.math.floatFmaOps machine) x y z
    let productSign := x.signbit != y.signbit
    if x.isnan || y.isnan || z.isnan then
      result.isnan = true
    else if (x.isinf && y.iszero) || (x.iszero && y.isinf) then
      result.isnan = true
    else if x.isinf || y.isinf then
      if z.isinf && (productSign != z.signbit) then
        result.isnan = true
      else
        result = Fl.inf productSign
    else if z.isinf then
      result = z
    else
      let (xn, xd) := x.toRat
      let (yn, yd) := y.toRat
      let (zn, zd) := z.toRat
      let exactNumerator := xn * yn * (zd : Int) + zn * (xd : Int) * (yd : Int)
      let exactDenominator := xd * yd * zd
      let negativeZero := (x.iszero || y.iszero) && z.iszero && productSign && z.signbit
      result = Fl.roundRat exactNumerator exactDenominator negativeZero

theorem FmaSingleRoundingReasonable_weaken :
    FmaSingleRounding → FmaSingleRoundingReasonable :=
  fun h machine T x y z _ _ _ => h machine T x y z

theorem FmaSingleRounding_implies_FmaCorrectSourceBound :
    FmaSingleRounding → JuliaLean.Proofs.base.floatfuncs.FmaCorrectSourceBound := by
  intro h machine T x y z hx hy hz
  have ⟨hxn, hxi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags x hx
  have ⟨hyn, hyi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags y hy
  have ⟨hzn, hzi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags z hz
  have archive := h machine T x y z
  dsimp only at archive ⊢
  simpa only [hxn, hxi, hyn, hyi, hzn, hzi, Bool.false_or, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, ite_false] using archive

/-- With the documented default absolute-value norm, approximate equality is
symmetric for every IEEE format and all operand/tolerance bit patterns, including
negative or NaN tolerances, signed zeros, infinities, and either NaN policy.
Julia source: base/floatfuncs.jl:230-237 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/floatfuncs.jl:166-190; doc/src/base/math.md:46 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Registry ID: floatfuncs-isapprox-symmetric
-/
def IsapproxIEEESymmetric : Prop :=
  ∀ (T : FTy) (x y atol rtol : FV T) (nans : Bool),
    JuliaLean.base.floatfuncs.isapprox_Number
      (sourceNumberApproxOps T)
      (JuliaLean.base.float.abs_IEEEFloat (T := T))
      (JuliaLean.base.float.abs_IEEEFloat (T := T)) x y atol rtol nans =
    JuliaLean.base.floatfuncs.isapprox_Number
      (sourceNumberApproxOps T)
      (JuliaLean.base.float.abs_IEEEFloat (T := T))
      (JuliaLean.base.float.abs_IEEEFloat (T := T)) y x atol rtol nans

/-!
## Public forwarding methods with no independent registry promise

`isapprox(y; kwargs...)@315` constructs the closure `x -> isapprox(x,y;kwargs...)`.
Its documentation at base/floatfuncs.jl:305-314 describes exactly that forwarding.
Registering closure application equal to the same supplied isapprox callback
would repeat the definition. The underlying full Number
comparison contract is not covered here.

`≉(args...; kws...)@323` forwards all arguments and keywords to `≈` and negates
the resulting Boolean. Its documentation at base/floatfuncs.jl:318-322 describes
exactly that forwarding. A registry equality with the negated same callback
would again repeat the definition. This preserves every supported argument
and keyword shape without replacing the underlying comparison contract.

All source/documentation locations above are pinned at
f755f49a9e41380d7da126b3c1db9fe7f83dd027.
-/

end JuliaLean.Proofs.base.floatfuncsArchiveSectionA

namespace JuliaLean.Proofs.base.floatfuncsArchiveSectionA
open JuliaLean.Registry
end JuliaLean.Proofs.base.floatfuncsArchiveSectionA

namespace JuliaLean.Derived.Topic4.Group18

open JuliaLean JuliaLean.C JuliaLean.base.float
open JuliaLean.Promotion (Fl Fmt half)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

theorem approxWidth (f : Fmt) : 2 ^ f.width = 2 * 2 ^ (f.eb + f.sb) := by
  rw [Fmt.width, show 1 + f.eb + f.sb = f.eb + f.sb + 1 by omega,
    Nat.pow_succ, Nat.mul_comm]

theorem approxBitsOfBits {f : Fmt} (v : Nat) :
    (Fl.ofBits v : Fl f).toBits = v % 2 ^ f.width := rfl

theorem approxOfBits {f : Fmt} (x : Fl f) : Fl.ofBits x.toBits = x := by
  obtain ⟨⟨v, hv⟩⟩ := x
  simp only [Fl.ofBits, Fl.toBits, Nat.mod_eq_of_lt hv]

theorem approxExt {f : Fmt} {x y : Fl f} (h : x.toBits = y.toBits) : x = y := by
  rw [← approxOfBits x, ← approxOfBits y, h]

theorem approxSplit {f : Fmt} (x : Fl f) :
    x.toBits = (if x.signbit then 2 ^ (f.eb + f.sb) else 0) + x.magnitude ∧
    x.magnitude < 2 ^ (f.eb + f.sb) := by
  have h : x.toBits < 2 * 2 ^ (f.eb + f.sb) := by
    have h1 := x.bits.isLt
    have h2 := approxWidth f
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

theorem approxExponent {f : Fmt} (x : Fl f) :
    x.expField = x.magnitude / 2 ^ f.sb := by
  unfold Fl.expField Fl.magnitude
  rw [Nat.add_comm f.eb f.sb, Nat.pow_add, Nat.mod_mul_right_div_self]

theorem approxFraction {f : Fmt} (x : Fl f) :
    x.frac = x.magnitude % 2 ^ f.sb := by
  unfold Fl.frac Fl.magnitude
  rw [Nat.add_comm f.eb f.sb, Nat.pow_add, Nat.mod_mul_right_mod]

theorem approxFiniteNotNan {f : Fmt} {x : Fl f} (h : x.isfinite = true) :
    x.isnan = false := by
  simp only [Fl.isfinite, bne_iff_ne] at h
  simp only [Fl.isnan, beq_eq_false_iff_ne.mpr h, Bool.false_and]

theorem approxFiniteNotInf {f : Fmt} {x : Fl f} (h : x.isfinite = true) :
    x.isinf = false := by
  simp only [Fl.isfinite, bne_iff_ne] at h
  simp only [Fl.isinf, beq_eq_false_iff_ne.mpr h, Bool.false_and]

theorem approxFinish {T : FTy} (v : FV T) : finishFloat v = v := by
  unfold finishFloat
  have : (T.fmt == bfloat) = false := by cases T <;> decide
  rw [this]
  rfl

theorem approxIsnan {T : FTy} (x : FV T) : isnan_IEEEFloat x = x.isnan := by
  unfold isnan_IEEEFloat isnan_AbstractFloat eq_IEEEFloat eq_float jlEqFloat Fl.eq
  simp only [beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.and_self, Bool.not_not]

theorem approxNegParts {T : FTy} (x : FV T) :
    (Fl.neg x).magnitude = x.magnitude ∧ (Fl.neg x).signbit = !x.signbit := by
  obtain ⟨hbx, hmx⟩ := approxSplit x
  have h2 := approxWidth T.fmt
  have hpos : 0 < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.two_pow_pos _
  unfold Fl.neg
  cases hs : x.signbit
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [hs] at hbx
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbx
    have hlt : x.toBits + 2 ^ (T.fmt.eb + T.fmt.sb) < 2 ^ T.fmt.width := by omega
    unfold Fl.magnitude Fl.signbit
    rw [approxBitsOfBits, Nat.mod_eq_of_lt hlt]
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
    rw [approxBitsOfBits, Nat.mod_eq_of_lt hlt, hsub]
    refine ⟨Nat.mod_eq_of_lt hmx, ?_⟩
    rw [decide_eq_false_iff_not]
    omega

theorem approxNegRat {T : FTy} (x : FV T) :
    (Fl.neg x).isfinite = x.isfinite ∧
    (Fl.neg x).toRat = (-x.toRat.1, x.toRat.2) := by
  obtain ⟨hm, hs⟩ := approxNegParts x
  have he : (Fl.neg x).expField = x.expField := by
    rw [approxExponent, hm, ← approxExponent]
  have hfr : (Fl.neg x).frac = x.frac := by
    rw [approxFraction, hm, ← approxFraction]
  have hfn : (Fl.neg x).isfinite = x.isfinite := by
    simp only [Fl.isfinite, he]
  refine ⟨hfn, ?_⟩
  unfold Fl.toRat
  simp only [hfn, he, hfr, hs]
  cases hf : x.isfinite <;> cases hx : x.signbit <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals first | rfl | (split <;> split <;> simp only [Prod.fst, Prod.snd, Int.neg_mul, Int.neg_neg])

theorem approxDenominator {f : Fmt} (x : Fl f) (hf : x.isfinite = true) :
    0 < x.toRat.2 := by
  unfold Fl.toRat
  simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> split
  all_goals first | exact Nat.zero_lt_one | exact Nat.two_pow_pos _

theorem approxSubRat {T : FTy} (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    sub_IEEEFloat x y = Fl.roundRat
      (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int))
      (x.toRat.2 * y.toRat.2) (x.signbit && !y.signbit) := by
  have hn := approxNegRat y
  have hnf : (Fl.neg y).isfinite = true := hn.1.trans hy
  have hsg := (approxNegParts y).2
  unfold sub_IEEEFloat sub_float jlSubFloat floatSub floatAdd
  simp only [approxFinish, approxFiniteNotNan hx, approxFiniteNotNan hy,
    approxFiniteNotNan hnf, approxFiniteNotInf hx, approxFiniteNotInf hy,
    approxFiniteNotInf hnf, Bool.false_eq_true, ↓reduceIte, hn.2, hsg]
  congr 1
  simp only [Int.neg_mul, Int.sub_eq_add_neg]

theorem approxNaNMag {T : FTy} (x : FV T) :
    x.isnan = true ↔ T.fmt.emax * 2 ^ T.fmt.sb < x.magnitude := by
  have hM := (approxSplit x).2
  have hE : T.fmt.emax + 1 = 2 ^ T.fmt.eb := by cases T <;> decide
  have hP := Nat.two_pow_pos T.fmt.sb
  have hdiv : x.expField < 2 ^ T.fmt.eb := by
    rw [approxExponent]
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, Nat.add_comm]
    exact hM
  have hm : x.magnitude = x.expField * 2 ^ T.fmt.sb + x.frac := by
    rw [approxExponent, approxFraction]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod x.magnitude (2 ^ T.fmt.sb)).symm
  have hf : x.frac < 2 ^ T.fmt.sb := by
    rw [approxFraction]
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

theorem approxQuietMag {T : FTy} (x : FV T) :
    (quietFloat x).magnitude = x.magnitude ||| 2 ^ (T.fmt.sb - 1) := by
  have hq : 2 ^ (T.fmt.sb - 1) < 2 ^ (T.fmt.eb + T.fmt.sb) := by
    cases T <;> decide
  have hqw : 2 ^ (T.fmt.sb - 1) < 2 ^ T.fmt.width := by
    rw [approxWidth]
    omega
  unfold quietFloat Fl.magnitude
  change ((x.toBits ||| 2 ^ (T.fmt.sb - 1)) % 2 ^ T.fmt.width) %
    2 ^ (T.fmt.eb + T.fmt.sb) = x.toBits % 2 ^ (T.fmt.eb + T.fmt.sb) ||| 2 ^ (T.fmt.sb - 1)
  have hor : (x.toBits ||| 2 ^ (T.fmt.sb - 1)) < 2 ^ T.fmt.width :=
    Nat.or_lt_two_pow x.bits.isLt hqw
  rw [Nat.mod_eq_of_lt hor, Nat.or_mod_two_pow, Nat.mod_eq_of_lt hq]

theorem approxQuietNan {T : FTy} (x : FV T) (hx : x.isnan = true) :
    (quietFloat x).isnan = true := by
  rw [approxNaNMag] at hx ⊢
  rw [approxQuietMag]
  exact Nat.lt_of_lt_of_le hx Nat.left_le_or

theorem approxFinite {T : FTy} (x : FV T) : isfinite_IEEEFloat x = x.isfinite := by
  unfold isfinite_IEEEFloat isfinite_AbstractFloat sub_IEEEFloat sub_float jlSubFloat
  rw [approxIsnan, approxFinish]
  unfold floatSub floatAdd
  obtain ⟨hneg_mag, hneg_sign⟩ := approxNegParts x
  have hneg_exp : (Fl.neg x).expField = x.expField := by
    rw [approxExponent, approxExponent, hneg_mag]
  have hneg_frac : (Fl.neg x).frac = x.frac := by
    rw [approxFraction, approxFraction, hneg_mag]
  have hneg_nan : (Fl.neg x).isnan = x.isnan := by
    unfold Fl.isnan
    rw [hneg_exp, hneg_frac]
  have hneg_inf : (Fl.neg x).isinf = x.isinf := by
    unfold Fl.isinf
    rw [hneg_exp, hneg_frac]
  rw [hneg_nan, hneg_inf, hneg_sign, (approxNegRat x).2]
  have hinv_nan : (invalidFloat T.fmt).isnan = true := by cases T <;> decide
  have hzero_nan : (Fl.zero false : FV T).isnan = false := by cases T <;> decide
  by_cases hfin : x.isfinite = true
  · simp only [hfin, approxFiniteNotNan hfin, approxFiniteNotInf hfin,
      Bool.false_eq_true, ↓reduceIte]
    have hd_pos : 0 < x.toRat.2 := approxDenominator x hfin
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
    · simp only [↓reduceIte, approxQuietNan x hn, Bool.not_true]

theorem approxMagnitudeBits (f : Fmt) (s : Bool) (m : Nat) :
    (Fl.ofBits ((if s then 2 ^ (f.eb + f.sb) else 0) + m) : Fl f).magnitude =
      m % 2 ^ (f.eb + f.sb) := by
  unfold Fl.magnitude
  rw [approxBitsOfBits, approxWidth]
  rw [Nat.mod_mod_of_dvd _ (show 2 ^ (f.eb + f.sb) ∣ 2 * 2 ^ (f.eb + f.sb) from
    ⟨2, Nat.mul_comm _ _⟩)]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_mod_left]

theorem approxAbsMagnitude {T : FTy} {x y : FV T} (h : x.magnitude = y.magnitude) :
    abs_IEEEFloat x = abs_IEEEFloat y := by
  have hn : x.isnan = y.isnan := by
    simp only [Fl.isnan, approxExponent, approxFraction, h]
  unfold abs_IEEEFloat abs_float jlAbsFloat unaryFloat
  simp only [approxFinish, hn]
  split <;> simp only [approxQuietMag, h]

theorem approxPackMagnitude {f : Fmt} (s t : Bool) (q : Nat) (k : Int) :
    (Fl.packRounded s q k : Fl f).magnitude =
      (Fl.packRounded t q k : Fl f).magnitude := by
  have hz (u : Bool) : (Fl.zero u : Fl f).magnitude = 0 := by
    simpa only [Fl.zero, Nat.add_zero, Nat.zero_mod] using approxMagnitudeBits f u 0
  have hi (u : Bool) : (Fl.inf u : Fl f).magnitude = (f.emax * 2 ^ f.sb) % 2 ^ (f.eb + f.sb) :=
    approxMagnitudeBits f u _
  unfold Fl.packRounded
  split
  · rw [hz, hz]
  · dsimp only
    split <;> split
    all_goals first | exact (hi _).trans (hi _).symm |
      exact (approxMagnitudeBits f _ _).trans (approxMagnitudeBits f _ _).symm

theorem approxRoundMagnitude {f : Fmt} (n : Int) (d : Nat) (s t : Bool) (hd : d ≠ 0) :
    (Fl.roundRat n d s : Fl f).magnitude = (Fl.roundRat (-n) d t : Fl f).magnitude := by
  have hd' : (d == 0) = false := beq_eq_false_iff_ne.mpr hd
  have hneg : (-n == 0) = (n == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Int.neg_eq_zero]
  unfold Fl.roundRat
  simp only [hd', Bool.false_eq_true, ↓reduceIte, hneg, Int.natAbs_neg]
  split
  · have hz (u : Bool) : (Fl.zero u : Fl f).magnitude = 0 := by
      simpa only [Fl.zero, Nat.add_zero, Nat.zero_mod] using approxMagnitudeBits f u 0
    rw [hz, hz]
  · split
    · exact (approxMagnitudeBits f _ _).trans (approxMagnitudeBits f _ _).symm
    · split
      · have hz (u : Bool) : (Fl.zero u : Fl f).magnitude = 0 := by
          simpa only [Fl.zero, Nat.add_zero, Nat.zero_mod] using approxMagnitudeBits f u 0
        rw [hz, hz]
      · exact approxPackMagnitude _ _ _ _

theorem approxAbsSub {T : FTy} (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    abs_IEEEFloat (sub_IEEEFloat x y) = abs_IEEEFloat (sub_IEEEFloat y x) := by
  rw [approxSubRat x y hx hy, approxSubRat y x hy hx,
    Nat.mul_comm y.toRat.2 x.toRat.2]
  rw [show y.toRat.1 * (x.toRat.2 : Int) - x.toRat.1 * (y.toRat.2 : Int) =
      -(x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)) by omega]
  apply approxAbsMagnitude
  exact approxRoundMagnitude _ _ _ _
    (by have := Nat.mul_pos (approxDenominator x hx) (approxDenominator y hy); omega)

theorem approxSignFlipBits (T : FTy) (s : Bool) (m : Nat) :
    (Fl.ofBits ((if s then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + m) : FV T).signbit =
      !(Fl.ofBits ((if !s then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + m) : FV T).signbit := by
  apply Bool.eq_iff_iff.mpr
  cases T <;> cases s <;>
    simp only [Fl.signbit, approxBitsOfBits, FTy.fmt, JuliaLean.Promotion.half,
      JuliaLean.Promotion.single, JuliaLean.Promotion.double, Fmt.width,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Nat.reduceAdd, Nat.reducePow, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
  all_goals omega

theorem approxPackSignFlip (T : FTy) (s : Bool) (q : Nat) (k : Int) :
    (Fl.packRounded s q k : FV T).signbit =
      !(Fl.packRounded (!s) q k : FV T).signbit := by
  have hz (u : Bool) : (Fl.zero u : FV T).signbit = !(Fl.zero (!u) : FV T).signbit := by
    simpa only [Fl.zero, Nat.add_zero] using approxSignFlipBits T u 0
  unfold Fl.packRounded
  split
  · exact hz s
  · dsimp only
    split <;> split
    all_goals exact approxSignFlipBits T _ _

theorem approxRoundSignFlip (T : FTy) (n : Int) (d : Nat) (s t : Bool)
    (hn : n ≠ 0) (hd : d ≠ 0) :
    (Fl.roundRat n d s : FV T).signbit =
      !(Fl.roundRat (-n) d t : FV T).signbit := by
  have hd' : (d == 0) = false := beq_eq_false_iff_ne.mpr hd
  have hn' : (n == 0) = false := beq_eq_false_iff_ne.mpr hn
  have hneg : (-n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hsign : decide (-n < 0) = !decide (n < 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  unfold Fl.roundRat
  simp only [hd', hn', hneg, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, hsign]
  split
  · exact approxSignFlipBits T _ _
  · split
    · simpa only [Fl.zero, Nat.add_zero] using approxSignFlipBits T (decide (n < 0)) 0
    · exact approxPackSignFlip T _ _ _

theorem approxAbsParts {T : FTy} (x : FV T) (hx : x.isfinite = true) :
    (abs_IEEEFloat x).magnitude = x.magnitude ∧
    (abs_IEEEFloat x).signbit = false ∧ (abs_IEEEFloat x).isfinite = true := by
  have hn := approxFiniteNotNan hx
  have ha : abs_IEEEFloat x = Fl.ofBits x.magnitude := by
    simp only [abs_IEEEFloat, abs_float, jlAbsFloat, unaryFloat, approxFinish,
      hn, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hm := (approxSplit x).2
  have hmw : x.magnitude < 2 ^ T.fmt.width := by
    rw [approxWidth]
    omega
  have hmag : (abs_IEEEFloat x).magnitude = x.magnitude := by
    rw [ha]
    change x.magnitude % 2 ^ T.fmt.width % 2 ^ (T.fmt.eb + T.fmt.sb) = _
    rw [Nat.mod_eq_of_lt hmw, Nat.mod_eq_of_lt hm]
  refine ⟨hmag, ?_, ?_⟩
  · rw [ha]
    unfold Fl.signbit
    rw [approxBitsOfBits, Nat.mod_eq_of_lt hmw, decide_eq_false_iff_not]
    omega
  · change ((abs_IEEEFloat x).expField != T.fmt.emax) = true
    rw [approxExponent, hmag, ← approxExponent]
    exact hx

def approxKey (f : Fmt) (m : Nat) : Nat :=
  (m % 2 ^ f.sb + if m / 2 ^ f.sb = 0 then 0 else 2 ^ f.sb) * 2 ^ (m / 2 ^ f.sb - 1)

theorem approxKeyBound (f : Fmt) (m : Nat) :
    approxKey f m < 2 ^ f.sb * 2 ^ (m / 2 ^ f.sb) := by
  have hr := Nat.mod_lt m (Nat.two_pow_pos f.sb)
  unfold approxKey
  generalize m / 2 ^ f.sb = e
  generalize m % 2 ^ f.sb = r at hr
  generalize 2 ^ f.sb = P at *
  cases e with
  | zero => simpa only [Nat.zero_sub, ↓reduceIte, Nat.add_zero, Nat.pow_zero, Nat.mul_one] using hr
  | succ e =>
    have hq := Nat.two_pow_pos e
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.pow_succ]
    have h1 : (r + P) * 2 ^ e < (P + P) * 2 ^ e := (Nat.mul_lt_mul_right hq).2 (by omega)
    have h2 : (P + P) * 2 ^ e = P * (2 ^ e * 2) := by
      rw [← Nat.two_mul, Nat.mul_comm 2 P, Nat.mul_assoc, Nat.mul_comm 2]
    omega

theorem approxKeyLower (f : Fmt) (m : Nat) (h : m / 2 ^ f.sb ≠ 0) :
    2 ^ f.sb * 2 ^ (m / 2 ^ f.sb - 1) ≤ approxKey f m := by
  unfold approxKey
  rw [ite_eq_right h]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem approxKeyStrict (f : Fmt) {a b : Nat} (h : a < b) :
    approxKey f a < approxKey f b := by
  have hab : a / 2 ^ f.sb ≤ b / 2 ^ f.sb := Nat.div_le_div_right (Nat.le_of_lt h)
  rcases Nat.lt_or_eq_of_le hab with hlt | heq
  · have h1 := approxKeyBound f a
    have h2 := approxKeyLower f b (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
    have h3 : 2 ^ (a / 2 ^ f.sb) ≤ 2 ^ (b / 2 ^ f.sb - 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt hlt)
    have h4 := Nat.mul_le_mul_left (2 ^ f.sb) h3
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h4 h2)
  · have ha := Nat.div_add_mod a (2 ^ f.sb)
    have hb := Nat.div_add_mod b (2 ^ f.sb)
    rw [heq] at ha
    have hr : a % 2 ^ f.sb < b % 2 ^ f.sb := by omega
    unfold approxKey
    rw [heq]
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 (by omega)

theorem approxKeyInjective (f : Fmt) {a b : Nat} (h : approxKey f a = approxKey f b) : a = b := by
  rcases Nat.lt_trichotomy a b with hl | he | hr
  · have := approxKeyStrict f hl
    omega
  · exact he
  · have := approxKeyStrict f hr
    omega

theorem approxPositiveRatScale {T : FTy} (x : FV T)
    (hx : x.isfinite = true) (hs : x.signbit = false) :
    x.toRat.1 * ((2 ^ (T.fmt.bias + T.fmt.sb - 1) : Nat) : Int) =
      (approxKey T.fmt x.magnitude : Int) * (x.toRat.2 : Int) := by
  have htotal : 1 < T.fmt.bias + T.fmt.sb := by cases T <;> decide
  have hk : approxKey T.fmt x.magnitude =
      (x.frac + if x.expField = 0 then 0 else 2 ^ T.fmt.sb) * 2 ^ (x.expField - 1) := by
    simp only [approxKey, ← approxExponent, ← approxFraction]
  rw [hk]
  unfold Fl.toRat
  simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, beq_iff_eq]
  by_cases he : x.expField = 0
  · have hp : ¬ (1 - (T.fmt.bias : Int) - T.fmt.sb ≥ 0) := by omega
    have hpow : (-(1 - (T.fmt.bias : Int) - T.fmt.sb)).toNat = T.fmt.bias + T.fmt.sb - 1 := by omega
    simp only [he, ↓reduceIte, hp, hpow, Nat.add_zero, Nat.zero_sub, Nat.pow_zero, Nat.mul_one]
  · simp only [he, ↓reduceIte]
    by_cases hp : (x.expField : Int) - T.fmt.bias - T.fmt.sb ≥ 0
    · have hpow : ((x.expField : Int) - T.fmt.bias - T.fmt.sb).toNat +
          (T.fmt.bias + T.fmt.sb - 1) = x.expField - 1 := by omega
      simp only [hp, ↓reduceIte, Int.natCast_one, Int.mul_one]
      have hnat : (x.frac + 2 ^ T.fmt.sb) *
            2 ^ ((x.expField : Int) - T.fmt.bias - T.fmt.sb).toNat *
            2 ^ (T.fmt.bias + T.fmt.sb - 1) =
          (x.frac + 2 ^ T.fmt.sb) * 2 ^ (x.expField - 1) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, hpow]
      simpa only [Int.natCast_mul] using congrArg (fun n : Nat => (n : Int)) hnat
    · have hpow : (x.expField - 1) +
          (-((x.expField : Int) - T.fmt.bias - T.fmt.sb)).toNat =
          T.fmt.bias + T.fmt.sb - 1 := by omega
      simp only [hp, ↓reduceIte]
      have hnat : (x.frac + 2 ^ T.fmt.sb) * 2 ^ (T.fmt.bias + T.fmt.sb - 1) =
          ((x.frac + 2 ^ T.fmt.sb) * 2 ^ (x.expField - 1)) *
            2 ^ (-((x.expField : Int) - T.fmt.bias - T.fmt.sb)).toNat := by
        rw [Nat.mul_assoc, ← Nat.pow_add, hpow]
      simpa only [Int.natCast_mul] using congrArg (fun n : Nat => (n : Int)) hnat

theorem approxPositiveRatInjective {T : FTy} (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hsx : x.signbit = false) (hsy : y.signbit = false)
    (hcross : x.toRat.1 * (y.toRat.2 : Int) = y.toRat.1 * (x.toRat.2 : Int)) : x = y := by
  have hxs := approxPositiveRatScale x hx hsx
  have hys := approxPositiveRatScale y hy hsy
  have hk : (approxKey T.fmt x.magnitude : Int) * ((x.toRat.2 : Int) * y.toRat.2) =
      (approxKey T.fmt y.magnitude : Int) * ((x.toRat.2 : Int) * y.toRat.2) := by
    calc
      (approxKey T.fmt x.magnitude : Int) * ((x.toRat.2 : Int) * y.toRat.2) =
          (x.toRat.1 * ((2 ^ (T.fmt.bias + T.fmt.sb - 1) : Nat) : Int)) * y.toRat.2 := by
        rw [← Int.mul_assoc, ← hxs]
      _ = (y.toRat.1 * ((2 ^ (T.fmt.bias + T.fmt.sb - 1) : Nat) : Int)) * x.toRat.2 := by
        rw [Int.mul_right_comm, hcross, Int.mul_right_comm]
      _ = (approxKey T.fmt y.magnitude : Int) * ((x.toRat.2 : Int) * y.toRat.2) := by
        rw [hys]
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hden : ((x.toRat.2 : Int) * y.toRat.2) ≠ 0 := by
    apply Int.ne_of_gt
    exact Int.mul_pos (Int.natCast_pos.mpr (approxDenominator x hx))
      (Int.natCast_pos.mpr (approxDenominator y hy))
  have hk' : approxKey T.fmt x.magnitude = approxKey T.fmt y.magnitude :=
    Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_right hden hk)
  have hm := approxKeyInjective T.fmt hk'
  apply approxExt
  rw [(approxSplit x).1, (approxSplit y).1, hsx, hsy, hm]

theorem approxPositiveMax {T : FTy} (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hsx : x.signbit = false) (hsy : y.signbit = false) :
    jlMaxFloat x y = jlMaxFloat y x := by
  have hxy : floatSub x y = Fl.roundRat
      (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int))
      (x.toRat.2 * y.toRat.2) (x.signbit && !y.signbit) := by
    simpa only [sub_IEEEFloat, sub_float, jlSubFloat, approxFinish] using approxSubRat x y hx hy
  have hyx : floatSub y x = Fl.roundRat
      (-(x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)))
      (x.toRat.2 * y.toRat.2) (y.signbit && !x.signbit) := by
    have h := approxSubRat y x hy hx
    simp only [sub_IEEEFloat, sub_float, jlSubFloat, approxFinish] at h
    rw [Nat.mul_comm y.toRat.2 x.toRat.2] at h
    rw [h]
    congr 1
    omega
  by_cases hn : x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int) = 0
  · have heq := approxPositiveRatInjective x y hx hy hsx hsy (by omega)
    rw [heq]
  · have hd : x.toRat.2 * y.toRat.2 ≠ 0 := by
      have := Nat.mul_pos (approxDenominator x hx) (approxDenominator y hy)
      omega
    have hflip : (floatSub y x).signbit = !(floatSub x y).signbit := by
      rw [hxy, hyx]
      have h := congrArg Bool.not (approxRoundSignFlip T _ _
        (x.signbit && !y.signbit) (y.signbit && !x.signbit) hn hd)
      simp only [Bool.not_not] at h
      exact h.symm
    unfold jlMaxFloat
    simp only [approxFinish, approxFiniteNotNan hx, approxFiniteNotNan hy,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, hflip]
    cases (floatSub x y).signbit <;> rfl

theorem approxMaxAbs {T : FTy} (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    jlMaxFloat (abs_IEEEFloat x) (abs_IEEEFloat y) =
      jlMaxFloat (abs_IEEEFloat y) (abs_IEEEFloat x) := by
  exact approxPositiveMax _ _ (approxAbsParts x hx).2.2 (approxAbsParts y hy).2.2
    (approxAbsParts x hx).2.1 (approxAbsParts y hy).2.1

theorem approxEqualSymmetry {T : FTy} (x y : FV T) :
    eq_IEEEFloat x y = eq_IEEEFloat y x := by
  unfold eq_IEEEFloat eq_float jlEqFloat Fl.eq
  rw [Bool.and_comm (!x.isnan) (!y.isnan),
    (show (x.toBits == y.toBits) = (y.toBits == x.toBits) from BEq.comm),
    Bool.and_comm x.iszero y.iszero]

theorem approxExpansion (T : FTy) (x y atol rtol : FV T) (nans : Bool) :
    JuliaLean.base.floatfuncs.isapprox_Number
      (JuliaLean.Proofs.base.floatfuncsArchiveSectionA.sourceNumberApproxOps T)
      (abs_IEEEFloat (T := T)) (abs_IEEEFloat (T := T)) x y atol rtol nans =
      (eq_IEEEFloat x y ||
        (isfinite_IEEEFloat x && isfinite_IEEEFloat y &&
          le_IEEEFloat (abs_IEEEFloat (sub_IEEEFloat x y))
            (jlMaxFloat atol (mul_IEEEFloat rtol
              (jlMaxFloat (abs_IEEEFloat x) (abs_IEEEFloat y))))) ||
        (nans && isnan_IEEEFloat x && isnan_IEEEFloat y)) := rfl

theorem FloatfuncsIsapproxSymmetricV2_proven :
    JuliaLean.Proofs.base.floatfuncsArchiveSectionA.IsapproxIEEESymmetric := by
  intro T x y atol rtol nans
  rw [approxExpansion, approxExpansion, approxEqualSymmetry x y,
    approxFinite, approxFinite]
  cases hx : x.isfinite <;> cases hy : y.isfinite
  all_goals simp only [hx, hy, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.or_false, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  rw [approxAbsSub x y hx hy, approxMaxAbs x y hx hy]

end JuliaLean.Derived.Topic4.Group18

namespace JuliaLean.Derived.Topic4.Group18

open JuliaLean JuliaLean.C JuliaLean.base.float
open JuliaLean.Promotion (Fl Fmt half)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

def fmaResultSpec (T : FTy) (x y z result : FV T) : Prop :=
  let productSign := x.signbit != y.signbit
  if x.isnan || y.isnan || z.isnan then result.isnan = true
  else if (x.isinf && y.iszero) || (x.iszero && y.isinf) then result.isnan = true
  else if x.isinf || y.isinf then
    if z.isinf && (productSign != z.signbit) then result.isnan = true
    else result = Fl.inf productSign
  else if z.isinf then result = z
  else
    let (xn, xd) := x.toRat
    let (yn, yd) := y.toRat
    let (zn, zd) := z.toRat
    let numerator := xn * yn * (zd : Int) + zn * (xd : Int) * (yd : Int)
    let denominator := xd * yd * zd
    let negativeZero := (x.iszero || y.iszero) && z.iszero && productSign && z.signbit
    result = Fl.roundRat numerator denominator negativeZero

theorem fmaFiniteOfCases {f : Fmt} (x : Fl f)
    (hn : x.isnan = false) (hi : x.isinf = false) : x.isfinite = true := by
  by_cases he : x.expField = f.emax
  · simp only [Fl.isnan, he, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq] at hn
    simp only [Fl.isinf, he, hn, beq_self_eq_true, Bool.and_self, Bool.true_eq_false] at hi
  · simp only [Fl.isfinite, bne_iff_ne]
    exact he

theorem fmaRatNumeratorForm {f : Fmt} (x : Fl f) :
    ∃ n : Nat, x.toRat.1 = if x.signbit then -(n : Int) else (n : Int) := by
  by_cases hx : x.isfinite = true
  · let m := x.frac + if x.expField == 0 then 0 else 2 ^ f.sb
    let p : Int := if x.expField == 0 then 1 - (f.bias : Int) - f.sb else (x.expField : Int) - f.bias - f.sb
    refine ⟨if p ≥ 0 then m * 2 ^ p.toNat else m, ?_⟩
    unfold Fl.toRat
    simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if p ≥ 0 then ((if x.signbit then -(m : Int) else (m : Int)) *
      ((2 ^ p.toNat : Nat) : Int), 1) else (if x.signbit then -(m : Int) else (m : Int),
      2 ^ (-p).toNat)).1 = _
    cases hs : x.signbit <;> split <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.neg_mul]
  · have hfalse : x.isfinite = false := Bool.eq_false_iff.mpr hx
    refine ⟨0, ?_⟩
    simp only [Fl.toRat, hfalse, Bool.not_false, ↓reduceIte, Int.natCast_zero,
      Int.neg_zero, ite_self]

theorem fmaRatZero {f : Fmt} (x : Fl f) (hx : x.isfinite = true) :
    x.toRat.1 = 0 ↔ x.iszero = true := by
  let m := x.frac + if x.expField == 0 then 0 else 2 ^ f.sb
  let p : Int := if x.expField == 0 then 1 - (f.bias : Int) - f.sb else (x.expField : Int) - f.bias - f.sb
  have hnum : x.toRat.1 = 0 ↔ m = 0 := by
    unfold Fl.toRat
    simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if p ≥ 0 then ((if x.signbit then -(m : Int) else (m : Int)) *
      ((2 ^ p.toNat : Nat) : Int), 1) else (if x.signbit then -(m : Int) else (m : Int),
      2 ^ (-p).toNat)).1 = 0 ↔ m = 0
    have hp : ((2 ^ p.toNat : Nat) : Int) ≠ 0 := by
      have := Nat.two_pow_pos p.toNat
      omega
    cases hs : x.signbit <;> split <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_eq_zero, hp,
        or_false, Int.neg_eq_zero, Int.natCast_eq_zero]
  rw [hnum]
  change m = 0 ↔ (x.magnitude == 0) = true
  rw [beq_iff_eq]
  have hm : m = 0 ↔ x.frac = 0 ∧ x.expField = 0 := by
    dsimp only [m]
    have hp := Nat.two_pow_pos f.sb
    by_cases he : x.expField = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte, Nat.add_zero, and_true]
    · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte, he,
        and_false]
      simp only [Nat.add_eq_zero, Nat.ne_of_gt hp, and_false]
  rw [hm, approxFraction, approxExponent]
  have hp := Nat.two_pow_pos f.sb
  have hdiv := Nat.mod_add_div x.magnitude (2 ^ f.sb)
  constructor
  · rintro ⟨hf, he⟩
    rw [hf, he, Nat.mul_zero, Nat.zero_add] at hdiv
    exact hdiv.symm
  · intro hzero
    simp only [hzero, Nat.zero_mod, Nat.zero_div, and_self]

theorem fmaRoundZeroSign (T : FTy) (x y z : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true) :
    let n := x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (x.toRat.2 : Int) * y.toRat.2
    let d := x.toRat.2 * y.toRat.2 * z.toRat.2
    (Fl.roundRat n d ((x.signbit != y.signbit) && z.signbit) : FV T) =
      Fl.roundRat n d ((x.iszero || y.iszero) && z.iszero && (x.signbit != y.signbit) && z.signbit) := by
  dsimp only
  by_cases hsum : x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
      z.toRat.1 * (x.toRat.2 : Int) * y.toRat.2 = 0
  · by_cases hsign : ((x.signbit != y.signbit) && z.signbit) = true
    · have hzsign : z.signbit = true := (Bool.and_eq_true_iff.mp hsign).2
      have hprod : (x.signbit != y.signbit) = true := (Bool.and_eq_true_iff.mp hsign).1
      obtain ⟨nx, hnx⟩ := fmaRatNumeratorForm x
      obtain ⟨ny, hny⟩ := fmaRatNumeratorForm y
      obtain ⟨nz, hnz⟩ := fmaRatNumeratorForm z
      have hxy : x.toRat.1 * y.toRat.1 ≤ 0 := by
        rw [hnx, hny]
        cases hsx : x.signbit <;> cases hsy : y.signbit <;>
          simp only [hsx, hsy, Bool.false_eq_true, ↓reduceIte,
            Bool.false_bne, Bool.true_bne, Bool.not_true,
            Bool.not_false] at hprod ⊢
        all_goals first | contradiction | (
          simp only [Int.neg_mul, Int.mul_neg, ← Int.natCast_mul]
          have := Int.natCast_nonneg (nx * ny)
          omega)
      have hzneg : z.toRat.1 ≤ 0 := by
        rw [hnz, hzsign]
        simp only [↓reduceIte]
        have := Int.natCast_nonneg nz
        omega
      have hdX := Int.natCast_pos.mpr (approxDenominator x hx)
      have hdY := Int.natCast_pos.mpr (approxDenominator y hy)
      have hdZ := Int.natCast_pos.mpr (approxDenominator z hz)
      have ht1 : x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hxy (Int.le_of_lt hdZ)
      have ht2 : z.toRat.1 * (x.toRat.2 : Int) * y.toRat.2 ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg
          (Int.mul_nonpos_of_nonpos_of_nonneg hzneg (Int.le_of_lt hdX)) (Int.le_of_lt hdY)
      have ht1z : x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) = 0 := by omega
      have ht2z : z.toRat.1 * (x.toRat.2 : Int) * y.toRat.2 = 0 := by omega
      have hxyz : x.toRat.1 = 0 ∨ y.toRat.1 = 0 := by
        have hxy0 : x.toRat.1 * y.toRat.1 = 0 :=
          (Int.mul_eq_zero.mp ht1z).resolve_right (by omega)
        exact Int.mul_eq_zero.mp hxy0
      have hz0 : z.toRat.1 = 0 := by
        have hzdx : z.toRat.1 * (x.toRat.2 : Int) = 0 :=
          (Int.mul_eq_zero.mp ht2z).resolve_right (by omega)
        exact (Int.mul_eq_zero.mp hzdx).resolve_right (by omega)
      have hxyzero : (x.iszero || y.iszero) = true := by
        rcases hxyz with h | h
        · simp only [(fmaRatZero x hx).mp h, Bool.true_or]
        · simp only [(fmaRatZero y hy).mp h, Bool.or_true]
      rw [hxyzero, (fmaRatZero z hz).mp hz0]
      rfl
    · have hfalse : ((x.signbit != y.signbit) && z.signbit) = false := Bool.eq_false_iff.mpr hsign
      have hrequested : ((x.iszero || y.iszero) && z.iszero &&
          (x.signbit != y.signbit) && z.signbit) = false := by
        rw [Bool.and_assoc, Bool.and_assoc, hfalse, Bool.and_false, Bool.and_false]
      rw [hfalse, hrequested]
  · unfold Fl.roundRat
    simp only [beq_eq_false_iff_ne.mpr hsum, Bool.false_eq_true, ↓reduceIte]

theorem fmaRawSpec (T : FTy) (x y z : FV T) :
    fmaResultSpec T x y z (floatFma x y z) := by
  have hinvalid : (invalidFloat T.fmt).isnan = true := by cases T <;> decide
  by_cases hx : x.isnan = true
  · simp only [fmaResultSpec, floatFma, hx, Bool.true_or, ↓reduceIte, approxQuietNan x hx]
  have hnx : x.isnan = false := Bool.eq_false_iff.mpr hx
  by_cases hy : y.isnan = true
  · simp only [fmaResultSpec, floatFma, hnx, hy, Bool.false_or, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte, approxQuietNan y hy]
  have hny : y.isnan = false := Bool.eq_false_iff.mpr hy
  by_cases hz : z.isnan = true
  · simp only [fmaResultSpec, floatFma, hnx, hny, hz, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, approxQuietNan z hz]
  have hnz : z.isnan = false := Bool.eq_false_iff.mpr hz
  have hinvalid_eq : ((x.isinf && y.iszero) || (y.isinf && x.iszero)) =
      ((x.isinf && y.iszero) || (x.iszero && y.isinf)) := by
    rw [Bool.and_comm y.isinf x.iszero]
  by_cases hb : ((x.isinf && y.iszero) || (x.iszero && y.isinf)) = true
  · simp only [fmaResultSpec, floatFma, hnx, hny, hnz, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, hinvalid_eq, hb, hinvalid]
  have hnb : ((x.isinf && y.iszero) || (x.iszero && y.isinf)) = false := Bool.eq_false_iff.mpr hb
  by_cases hi : (x.isinf || y.isinf) = true
  · by_cases hbad : (z.isinf && ((x.signbit != y.signbit) != z.signbit)) = true
    · simp only [fmaResultSpec, floatFma, hnx, hny, hnz, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, hinvalid_eq, hnb, hi, hbad, hinvalid]
    · have hbad0 : (z.isinf && ((x.signbit != y.signbit) != z.signbit)) = false := Bool.eq_false_iff.mpr hbad
      simp only [fmaResultSpec, floatFma, hnx, hny, hnz, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, hinvalid_eq, hnb, hi, hbad0]
  have hni : (x.isinf || y.isinf) = false := Bool.eq_false_iff.mpr hi
  by_cases hzi : z.isinf = true
  · simp only [fmaResultSpec, floatFma, hnx, hny, hnz, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, hinvalid_eq, hnb, hni, hzi]
  have hnzi : z.isinf = false := Bool.eq_false_iff.mpr hzi
  have hnxi : x.isinf = false := by
    cases h : x.isinf <;> simp only [h, Bool.true_or, Bool.true_eq_false] at hni ⊢
  have hnyi : y.isinf = false := by
    cases h : y.isinf <;> simp only [h, Bool.or_true, Bool.true_eq_false] at hni ⊢
  have hxf := fmaFiniteOfCases x hnx hnxi
  have hyf := fmaFiniteOfCases y hny hnyi
  have hzf := fmaFiniteOfCases z hnz hnzi
  simp only [fmaResultSpec, floatFma, hnx, hny, hnz, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, hinvalid_eq, hnb, hni, hnzi]
  simpa only [Int.natCast_mul, Int.mul_assoc] using fmaRoundZeroSign T x y z hxf hyf hzf

theorem fmaResultSwap (T : FTy) (x y z result : FV T) :
    fmaResultSpec T x y z result = fmaResultSpec T y x z result := by
  simp only [fmaResultSpec, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc,
    Bool.and_comm, Bool.and_left_comm, Bool.and_assoc, bne, BEq.comm,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem fmaIntrinsicSpec (T : FTy) (x y z : FV T) :
    fmaResultSpec T x y z (jlFmaFloat x y z) := by
  unfold jlFmaFloat
  rw [approxFinish]
  split
  · rw [fmaResultSwap T x y z]
    exact fmaRawSpec T y x z
  · exact fmaRawSpec T x y z

theorem fmaHardwareSingleRounding (machine : JuliaLean.Bindings.base.math.Machine)
    (T : FTy) (x y z : FV T)
    (hardware : JuliaLean.Bindings.base.math.haveFma machine T = true) :
    fmaResultSpec T x y z
      (JuliaLean.base.floatfuncs.fma_IEEEFloat
        (JuliaLean.Bindings.base.math.floatFmaOps machine) x y z) := by
  simp only [JuliaLean.base.floatfuncs.fma_IEEEFloat,
    JuliaLean.Bindings.base.math.floatFmaOps, hardware, ↓reduceIte]
  exact fmaIntrinsicSpec T x y z

theorem fmaNaNNotFinite {f : Fmt} (x : Fl f) (h : x.isnan = true) : x.isfinite = false := by
  simp only [Fl.isnan, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  simp only [Fl.isfinite, h.1, bne_self_eq_false]

theorem fmaInfNotFinite {f : Fmt} (x : Fl f) (h : x.isinf = true) : x.isfinite = false := by
  simp only [Fl.isinf, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Fl.isfinite, h.1, bne_self_eq_false]

theorem fmaInfParts (T : FTy) (s : Bool) :
    (Fl.inf s : FV T).isnan = false ∧ (Fl.inf s : FV T).isinf = true ∧
    (Fl.inf s : FV T).isfinite = false ∧ (Fl.inf s : FV T).signbit = s := by
  cases T <;> cases s <;> decide

theorem fmaAddNaNLeft (T : FTy) (x y : FV T) (h : x.isnan = true) :
    (floatAdd x y).isnan = true := by
  simp only [floatAdd, h, ↓reduceIte, approxQuietNan x h]

theorem fmaAddNaNRight (T : FTy) (x y : FV T) (h : y.isnan = true) :
    (floatAdd x y).isnan = true := by
  by_cases hx : x.isnan = true
  · exact fmaAddNaNLeft T x y hx
  · have hnx : x.isnan = false := Bool.eq_false_iff.mpr hx
    simp only [floatAdd, hnx, Bool.false_eq_true, ↓reduceIte, h, approxQuietNan y h]

theorem fmaAddNonfinite (T : FTy) (x y : FV T)
    (h : x.isfinite = false ∨ y.isfinite = false) : (floatAdd x y).isfinite = false := by
  by_cases hnx : x.isnan = true
  · exact fmaNaNNotFinite _ (fmaAddNaNLeft T x y hnx)
  have hxnan : x.isnan = false := Bool.eq_false_iff.mpr hnx
  by_cases hny : y.isnan = true
  · exact fmaNaNNotFinite _ (fmaAddNaNRight T x y hny)
  have hynan : y.isnan = false := Bool.eq_false_iff.mpr hny
  by_cases hix : x.isinf = true
  · have hinvalid : (invalidFloat T.fmt).isfinite = false := by cases T <;> decide
    simp only [floatAdd, hxnan, hynan, Bool.false_eq_true, ↓reduceIte, hix]
    split
    · exact hinvalid
    · exact fmaInfNotFinite x hix
  have hxinf : x.isinf = false := Bool.eq_false_iff.mpr hix
  by_cases hiy : y.isinf = true
  · simp only [floatAdd, hxnan, hynan, hxinf, Bool.false_eq_true, ↓reduceIte,
      hiy, fmaInfNotFinite y hiy]
  have hyinf : y.isinf = false := Bool.eq_false_iff.mpr hiy
  have hfx := fmaFiniteOfCases x hxnan hxinf
  have hfy := fmaFiniteOfCases y hynan hyinf
  rcases h with h | h <;> simp only [hfx, hfy, Bool.true_eq_false] at h

theorem fmaMulNonfinite (T : FTy) (x y : FV T)
    (h : x.isfinite = false ∨ y.isfinite = false) : (floatMul x y).isfinite = false := by
  by_cases hnx : x.isnan = true
  · simp only [floatMul, hnx, ↓reduceIte]
    exact fmaNaNNotFinite _ (approxQuietNan x hnx)
  have hxnan : x.isnan = false := Bool.eq_false_iff.mpr hnx
  by_cases hny : y.isnan = true
  · simp only [floatMul, hxnan, Bool.false_eq_true, ↓reduceIte, hny]
    exact fmaNaNNotFinite _ (approxQuietNan y hny)
  have hynan : y.isnan = false := Bool.eq_false_iff.mpr hny
  have hinvalid : (invalidFloat T.fmt).isfinite = false := by cases T <;> decide
  have hi : (x.isinf || y.isinf) = true := by
    by_cases hix : x.isinf = true
    · simp only [hix, Bool.true_or]
    have hxinf : x.isinf = false := Bool.eq_false_iff.mpr hix
    by_cases hiy : y.isinf = true
    · simp only [hiy, Bool.or_true]
    have hyinf : y.isinf = false := Bool.eq_false_iff.mpr hiy
    have hfx := fmaFiniteOfCases x hxnan hxinf
    have hfy := fmaFiniteOfCases y hynan hyinf
    rcases h with h | h <;> simp only [hfx, hfy, Bool.true_eq_false] at h
  simp only [floatMul, hxnan, hynan, Bool.false_eq_true, ↓reduceIte, hi]
  split
  · exact hinvalid
  · exact (fmaInfParts T _).2.2.1

theorem fmaNonfiniteProductFlags (T : FTy) (x y : FV T)
    (hi : (x.isinf || y.isinf) = true) : (x.isfinite && y.isfinite) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hf := Bool.and_eq_true_iff.mp h
  rw [approxFiniteNotInf hf.1, approxFiniteNotInf hf.2] at hi
  contradiction

theorem fmaNonfiniteChoiceSpec (T : FTy) (x y z : FV T)
    (h : (x.isfinite && y.isfinite && z.isfinite) = false) :
    fmaResultSpec T x y z
      (if x.isfinite && y.isfinite then z else floatAdd (floatMul x y) z) := by
  have hinvalid : (invalidFloat T.fmt).isnan = true := by cases T <;> decide
  by_cases hx : x.isnan = true
  · simp only [fmaResultSpec, hx, Bool.true_or, ↓reduceIte, fmaNaNNotFinite x hx,
      Bool.false_and, Bool.false_eq_true, floatMul]
    exact fmaAddNaNLeft T _ z (approxQuietNan x hx)
  have hnx : x.isnan = false := Bool.eq_false_iff.mpr hx
  by_cases hy : y.isnan = true
  · simp only [fmaResultSpec, hnx, hy, Bool.false_or, Bool.true_or, ↓reduceIte,
      fmaNaNNotFinite y hy, Bool.and_false, Bool.false_eq_true, floatMul]
    exact fmaAddNaNLeft T _ z (approxQuietNan y hy)
  have hny : y.isnan = false := Bool.eq_false_iff.mpr hy
  by_cases hz : z.isnan = true
  · simp only [fmaResultSpec, hnx, hny, hz, Bool.false_or, ↓reduceIte]
    split
    · exact hz
    · exact fmaAddNaNRight T _ z hz
  have hnz : z.isnan = false := Bool.eq_false_iff.mpr hz
  have hinvalid_eq : ((x.isinf && y.iszero) || (y.isinf && x.iszero)) =
      ((x.isinf && y.iszero) || (x.iszero && y.isinf)) := by
    rw [Bool.and_comm y.isinf x.iszero]
  by_cases hb : ((x.isinf && y.iszero) || (x.iszero && y.isinf)) = true
  · have hiprod : (x.isinf || y.isinf) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hb ⊢
      rcases hb with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    have hflags := fmaNonfiniteProductFlags T x y hiprod
    simp only [fmaResultSpec, hnx, hny, hnz, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, hb, hflags, floatMul, hinvalid_eq]
    exact fmaAddNaNLeft T _ z hinvalid
  have hnb : ((x.isinf && y.iszero) || (x.iszero && y.isinf)) = false := Bool.eq_false_iff.mpr hb
  by_cases hi : (x.isinf || y.isinf) = true
  · have hflags := fmaNonfiniteProductFlags T x y hi
    have hresult : (if x.isfinite && y.isfinite then z else floatAdd (floatMul x y) z) =
        floatFma x y z := by
      simp only [hflags, Bool.false_eq_true, ↓reduceIte, floatMul, floatFma, floatAdd,
        hinvalid_eq, hnx, hny, hnz, hnb, hi, (fmaInfParts T _).1,
        (fmaInfParts T _).2.1, (fmaInfParts T _).2.2.2]
    rw [hresult]
    exact fmaRawSpec T x y z
  have hni : (x.isinf || y.isinf) = false := Bool.eq_false_iff.mpr hi
  have hnxi : x.isinf = false := by
    cases h : x.isinf <;> simp only [h, Bool.true_or, Bool.true_eq_false] at hni ⊢
  have hnyi : y.isinf = false := by
    cases h : y.isinf <;> simp only [h, Bool.or_true, Bool.true_eq_false] at hni ⊢
  have hxf := fmaFiniteOfCases x hnx hnxi
  have hyf := fmaFiniteOfCases y hny hnyi
  have hzf : z.isfinite = false := by
    simpa only [hxf, hyf, Bool.true_and] using h
  have hzi : z.isinf = true := by
    by_cases hi : z.isinf = true
    · exact hi
    have hnzi : z.isinf = false := Bool.eq_false_iff.mpr hi
    have := fmaFiniteOfCases z hnz hnzi
    simp only [hzf, Bool.false_eq_true] at this
  simp only [fmaResultSpec, hnx, hny, hnz, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, hnb, hni, hzi, hxf, hyf, Bool.true_and]

theorem fmaTwoMulHigh (ops : JuliaLean.base.floatfuncs.Float64FmaOps) (a b : FV .f64) :
    (JuliaLean.base.floatfuncs.two_mul_Float64 ops a b).1 = ops.mul a b := by
  unfold JuliaLean.base.floatfuncs.two_mul_Float64 JuliaLean.base.floatfuncs.twoMulFloat64Source
  split <;> rfl

theorem fmaEmulated64Fast (ops : JuliaLean.base.floatfuncs.Float64FmaOps) (a b c : FV .f64)
    (hsum : ops.isfinite (ops.add (ops.mul a b) c) = false)
    (hinput : (ops.isfinite c && (ops.isfinite a && ops.isfinite b)) = false) :
    JuliaLean.base.floatfuncs.fma_emulated_Float64 ops a b c =
      if ops.isfinite a && ops.isfinite b then c else ops.add (ops.mul a b) c := by
  generalize hp : JuliaLean.base.floatfuncs.two_mul_Float64 ops a b = pair
  have hh : pair.1 = ops.mul a b := by
    rw [← hp, fmaTwoMulHigh]
  unfold JuliaLean.base.floatfuncs.fma_emulated_Float64
  rw [hp]
  simp only [hh, hsum, Bool.not_false, Bool.true_or, ↓reduceIte, hinput]
  rfl

theorem fmaEmulated64Nonfinite (machine : JuliaLean.Bindings.base.math.Machine)
    (x y z : FV .f64) (h : (x.isfinite && y.isfinite && z.isfinite) = false) :
    fmaResultSpec .f64 x y z
      (JuliaLean.base.floatfuncs.fma_emulated_Float64
        (JuliaLean.Bindings.base.math.fma64Ops machine) x y z) := by
  have hsum : (floatAdd (floatMul x y) z).isfinite = false := by
    by_cases hxy : (x.isfinite && y.isfinite) = true
    · have hzf : z.isfinite = false := by simpa only [hxy, Bool.true_and] using h
      exact fmaAddNonfinite .f64 _ z (Or.inr hzf)
    · have hxy' : (x.isfinite && y.isfinite) = false := Bool.eq_false_iff.mpr hxy
      have hp : x.isfinite = false ∨ y.isfinite = false := by
        cases hx : x.isfinite <;> cases hy : y.isfinite <;>
          simp only [hx, hy, Bool.and_self, Bool.false_and, Bool.and_false,
            Bool.true_eq_false, true_or, or_true] at hxy' ⊢
      exact fmaAddNonfinite .f64 _ z (Or.inl (fmaMulNonfinite .f64 x y hp))
  have hsum' : (JuliaLean.Bindings.base.math.fma64Ops machine).isfinite
      ((JuliaLean.Bindings.base.math.fma64Ops machine).add
        ((JuliaLean.Bindings.base.math.fma64Ops machine).mul x y) z) = false := by
    simpa only [JuliaLean.Bindings.base.math.fma64Ops, add_IEEEFloat, add_float,
      mul_IEEEFloat, mul_float, jlAddFloat, jlMulFloat, approxFinish, approxFinite] using hsum
  have hinput : ((JuliaLean.Bindings.base.math.fma64Ops machine).isfinite z &&
      ((JuliaLean.Bindings.base.math.fma64Ops machine).isfinite x &&
        (JuliaLean.Bindings.base.math.fma64Ops machine).isfinite y)) = false := by
    simpa only [JuliaLean.Bindings.base.math.fma64Ops, approxFinite,
      Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using h
  rw [fmaEmulated64Fast _ x y z hsum' hinput]
  simpa only [JuliaLean.Bindings.base.math.fma64Ops, add_IEEEFloat, add_float,
    mul_IEEEFloat, mul_float, jlAddFloat, jlMulFloat, approxFinish, approxFinite]
    using fmaNonfiniteChoiceSpec .f64 x y z h

theorem fmaFloat64Nonfinite (machine : JuliaLean.Bindings.base.math.Machine)
    (x y z : FV .f64) (h : (x.isfinite && y.isfinite && z.isfinite) = false) :
    fmaResultSpec .f64 x y z
      (JuliaLean.base.floatfuncs.fma_IEEEFloat
        (JuliaLean.Bindings.base.math.floatFmaOps machine) x y z) := by
  by_cases hardware : JuliaLean.Bindings.base.math.haveFma machine .f64 = true
  · exact fmaHardwareSingleRounding machine .f64 x y z hardware
  · simp only [JuliaLean.base.floatfuncs.fma_IEEEFloat,
      JuliaLean.Bindings.base.math.floatFmaOps, hardware, ↓reduceIte]
    exact fmaEmulated64Nonfinite machine x y z h

theorem fmaConvertFloatEq (T S : FTy) (x : FV S) :
    convertFloat T x = Fl.convert x := by
  cases T <;> cases S
  all_goals first | rfl | exact (approxOfBits x).symm

theorem fmaConvertNan (T S : FTy) (x : FV S) (hx : x.isnan = true) :
    (Fl.convert x : FV T).isnan = true := by
  by_cases heq : (T.fmt == S.fmt) = true
  · have he : T.fmt = S.fmt := beq_iff_eq.mp heq
    cases T <;> cases S <;> try contradiction
    all_goals simpa only [Fl.convert, beq_self_eq_true, ↓reduceIte, approxOfBits] using hx
  · have hneq : (T.fmt == S.fmt) = false := Bool.eq_false_iff.mpr heq
    let payload := if T.fmt.sb ≥ S.fmt.sb then x.frac * 2 ^ (T.fmt.sb - S.fmt.sb)
      else x.frac / 2 ^ (S.fmt.sb - T.fmt.sb)
    have hpay : payload < 2 ^ T.fmt.sb := by
      dsimp only [payload]
      have hfr : x.frac < 2 ^ S.fmt.sb := Nat.mod_lt _ (Nat.two_pow_pos _)
      split
      · rename_i hle
        calc x.frac * 2 ^ (T.fmt.sb-S.fmt.sb) < 2 ^ S.fmt.sb * 2 ^ (T.fmt.sb-S.fmt.sb) :=
            (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).mpr hfr
          _ = 2 ^ T.fmt.sb := by rw [← Nat.pow_add]; congr 1; omega
      · rename_i hlt
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        calc x.frac < 2 ^ S.fmt.sb := hfr
          _ = 2 ^ T.fmt.sb * 2 ^ (S.fmt.sb-T.fmt.sb) := by rw [← Nat.pow_add]; congr 1; omega
    have hhalf : 2 ^ (T.fmt.sb - 1) < 2 ^ T.fmt.sb := by cases T <;> decide
    have hlor := Nat.or_lt_two_pow hpay hhalf
    change Nat.lor payload (2 ^ (T.fmt.sb - 1)) < 2 ^ T.fmt.sb at hlor
    have hpos : 0 < Nat.lor payload (2 ^ (T.fmt.sb - 1)) :=
      Nat.lt_of_lt_of_le (Nat.two_pow_pos _) Nat.right_le_or
    have hlimit : T.fmt.emax * 2 ^ T.fmt.sb + 2 ^ T.fmt.sb =
        2 ^ (T.fmt.eb + T.fmt.sb) := by cases T <;> decide
    have hmag : T.fmt.emax * 2 ^ T.fmt.sb + Nat.lor payload (2 ^ (T.fmt.sb - 1)) <
        2 ^ (T.fmt.eb + T.fmt.sb) := by omega
    simp only [Fl.convert, hneq, hx, Bool.false_eq_true, ↓reduceIte]
    rw [approxNaNMag]
    change T.fmt.emax * 2 ^ T.fmt.sb <
      (Fl.ofBits ((if x.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) +
        T.fmt.emax * 2 ^ T.fmt.sb + Nat.lor payload (2 ^ (T.fmt.sb - 1))) : FV T).magnitude
    rw [Nat.add_assoc, approxMagnitudeBits, Nat.mod_eq_of_lt hmag]
    omega

theorem fmaConvertFloatNan (T S : FTy) (x : FV S) (hx : x.isnan = true) :
    (convertFloat T x).isnan = true := by
  rw [fmaConvertFloatEq]
  exact fmaConvertNan T S x hx

theorem fmaSubNaNLeft (T : FTy) (x y : FV T) (h : x.isnan = true) :
    (floatSub x y).isnan = true := by
  simp only [floatSub, h, ↓reduceIte, approxQuietNan x h]

theorem fmaSubNaNRight (T : FTy) (x y : FV T) (h : y.isnan = true) :
    (floatSub x y).isnan = true := by
  by_cases hx : x.isnan = true
  · exact fmaSubNaNLeft T x y hx
  · have hnx : x.isnan = false := Bool.eq_false_iff.mpr hx
    simp only [floatSub, hnx, Bool.false_eq_true, ↓reduceIte, h, approxQuietNan y h]

theorem fmaAbsNaN (T : FTy) (x : FV T) (h : x.isnan = true) :
    (abs_float x).isnan = true := by
  have hbits (y : FV T) : (Fl.ofBits y.magnitude : FV T).magnitude = y.magnitude := by
    simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      Nat.mod_eq_of_lt (approxSplit y).2] using approxMagnitudeBits T.fmt false y.magnitude
  unfold abs_float jlAbsFloat unaryFloat
  rw [approxFinish]
  split
  · rw [approxNaNMag, hbits]
    exact (approxNaNMag _).mp (approxQuietNan x h)
  · rw [approxNaNMag, hbits]
    exact (approxNaNMag _).mp h

theorem fmaUnsignedToFrom (T : FTy) (b : BitVec T.uintTy.bits) :
    fromJInt (toJInt T.uintTy b) = b := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  have hu : T.uintTy.signed = false := by cases T <;> rfl
  simp only [fromJInt, toJInt, hu, Bool.false_eq_true, ↓reduceIte, JInt.wrap,
    wrapInt, BitVec.toNat_ofInt]
  change (b.toNat % 2 ^ T.uintTy.bits) % 2 ^ T.uintTy.bits = b.toNat
  rw [Nat.mod_mod, Nat.mod_eq_of_lt hb]

theorem fmaBitcastRoundtrip (T : FTy) (x : FV T) :
    bitcast_to_float T (bitcast_from_float T.uintTy x) = x := by
  unfold bitcast_to_float bitcast_from_float JuliaLean.base.int.bitcastFloat jlBitcast
  rw [fmaUnsignedToFrom, BitVec.toNat_ofNat]
  have hw : T.uintTy.bits = T.fmt.width := by cases T <;> rfl
  have hb : x.toBits < 2 ^ T.fmt.width := x.bits.isLt
  rw [hw, Nat.mod_eq_of_lt hb, approxOfBits]

theorem fmaUnsignedFromTo (T : FTy) (x : JInt T.uintTy) :
    toJInt T.uintTy (fromJInt x) = x := by
  apply Subtype.ext
  have hu : T.uintTy.signed = false := by cases T <;> rfl
  have hbounds : 0 ≤ x.val ∧ x.val < ((2 ^ T.uintTy.bits : Nat) : Int) := by
    have hx := x.property
    cases T <;> simp only [FTy.uintTy, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits,
      Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;> omega
  have hm := Int.emod_eq_of_lt hbounds.1 hbounds.2
  simp only [toJInt, fromJInt, hu, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt,
    JInt.wrap, hm, Int.toNat_of_nonneg hbounds.1]
  exact wrapInt_of_inRange _ _ x.property

theorem fmaUnsignedAddZero (T : FTy) (x : JInt T.uintTy) :
    JuliaLean.base.int.add_int x (JuliaLean.base.int.lit T.uintTy 0) = x := by
  have hz : fromJInt (JuliaLean.base.int.lit T.uintTy 0) = 0 := by cases T <;> rfl
  unfold JuliaLean.base.int.add_int jlAddInt
  rw [hz]
  have hadd : fromJInt x + (0 : BitVec T.uintTy.bits) = fromJInt x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt (fromJInt x).isLt]
  rw [hadd]
  exact fmaUnsignedFromTo T x


theorem fmaNegClasses (T : FTy) (x : FV T) :
    x.neg.isnan = x.isnan ∧ x.neg.isinf = x.isinf ∧ x.neg.iszero = x.iszero := by
  obtain ⟨hm, hs⟩ := approxNegParts x
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fl.isnan, approxExponent, approxFraction, hm]
  · simp only [Fl.isinf, approxExponent, approxFraction, hm]
  · simp only [Fl.iszero, hm]

theorem fmaZeroParts (T : FTy) (s : Bool) :
    (Fl.zero s : FV T).isnan = false ∧ (Fl.zero s : FV T).isinf = false ∧
    (Fl.zero s : FV T).isfinite = true ∧ (Fl.zero s : FV T).iszero = true ∧
    (Fl.zero s : FV T).signbit = s := by
  cases T <;> cases s <;> decide

def fmaConcreteSmallOps (S : FTy) : JuliaLean.base.floatfuncs.SmallFmaOps S where
  widen := convertFloat (JuliaLean.base.floatfuncs.smallWidenedType S)
  narrow := convertFloat S

theorem fmaRoundExactZero {f : Fmt} (d : Nat) (s : Bool) (hd : 0 < d) :
    (Fl.roundRat 0 d s : Fl f) = Fl.zero s := by
  have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [Fl.roundRat, hd0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

theorem fmaZeroNumerator (T : FTy) (s : Bool) : (Fl.zero s : FV T).toRat.1 = 0 :=
  (fmaRatZero (Fl.zero s : FV T) (fmaZeroParts T s).2.2.1).mpr (fmaZeroParts T s).2.2.2.1

theorem fmaZeroRepr (T : FTy) (x : FV T) (h : x.iszero = true) : x = Fl.zero x.signbit := by
  have hm : x.magnitude = 0 := beq_iff_eq.mp h
  have hb := (approxSplit x).1
  rw [hm, Nat.add_zero] at hb
  have hbound : (if x.signbit then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) < 2 ^ T.fmt.width := by
    rw [← hb]
    exact x.bits.isLt
  apply approxExt
  unfold Fl.zero
  rw [approxBitsOfBits, Nat.mod_eq_of_lt hbound]
  exact hb

theorem fmaConvertZero (T S : FTy) (s : Bool) :
    convertFloat T (Fl.zero s : FV S) = Fl.zero s := by
  by_cases heq : T = S
  · subst S
    simpa only [fmaConvertFloatEq, Fl.convert, beq_self_eq_true, ↓reduceIte] using
      approxOfBits (Fl.zero s : FV T)
  · have hfmt : (T.fmt == S.fmt) = false := by
      cases T <;> cases S <;> first | contradiction | decide
    simp only [fmaConvertFloatEq, Fl.convert, hfmt, (fmaZeroParts S s).1,
      (fmaZeroParts S s).2.1, Bool.false_eq_true, ↓reduceIte,
      (fmaZeroParts S s).2.2.2.2, fmaZeroNumerator]
    exact fmaRoundExactZero _ s (approxDenominator _ (fmaZeroParts S s).2.2.1)

theorem fmaMulZeros (T : FTy) (sx sy : Bool) :
    floatMul (Fl.zero sx : FV T) (Fl.zero sy) = Fl.zero (sx != sy) := by
  have hd := Nat.mul_pos
    (approxDenominator (Fl.zero sx : FV T) (fmaZeroParts T sx).2.2.1)
    (approxDenominator (Fl.zero sy : FV T) (fmaZeroParts T sy).2.2.1)
  simp only [floatMul, (fmaZeroParts T sx).1, (fmaZeroParts T sy).1,
    (fmaZeroParts T sx).2.1, (fmaZeroParts T sy).2.1,
    (fmaZeroParts T sx).2.2.2.2, (fmaZeroParts T sy).2.2.2.2,
    Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or,
    fmaZeroNumerator, Int.zero_mul]
  exact fmaRoundExactZero _ _ hd

theorem fmaAddZeros (T : FTy) (sx sy : Bool) :
    floatAdd (Fl.zero sx : FV T) (Fl.zero sy) = Fl.zero (sx && sy) := by
  have hd := Nat.mul_pos
    (approxDenominator (Fl.zero sx : FV T) (fmaZeroParts T sx).2.2.1)
    (approxDenominator (Fl.zero sy : FV T) (fmaZeroParts T sy).2.2.1)
  simp only [floatAdd, (fmaZeroParts T sx).1, (fmaZeroParts T sy).1,
    (fmaZeroParts T sx).2.1, (fmaZeroParts T sy).2.1,
    (fmaZeroParts T sx).2.2.2.2, (fmaZeroParts T sy).2.2.2.2,
    Bool.false_eq_true, ↓reduceIte, fmaZeroNumerator, Int.zero_mul, Int.add_zero]
  exact fmaRoundExactZero _ _ hd

theorem fmaNegZero (T : FTy) (s : Bool) : (Fl.zero s : FV T).neg = Fl.zero (!s) := by
  have hz : (Fl.zero s : FV T).neg.iszero = true :=
    (fmaNegClasses T (Fl.zero s)).2.2.trans (fmaZeroParts T s).2.2.2.1
  rw [fmaZeroRepr T _ hz, (approxNegParts (Fl.zero s : FV T)).2,
    (fmaZeroParts T s).2.2.2.2]

theorem fmaSubZeros (T : FTy) (sx sy : Bool) :
    floatSub (Fl.zero sx : FV T) (Fl.zero sy) = Fl.zero (sx && !sy) := by
  simp only [floatSub, (fmaZeroParts T sx).1, (fmaZeroParts T sy).1,
    Bool.false_eq_true, ↓reduceIte, fmaNegZero, fmaAddZeros]

theorem fmaAbsZeroFloat (T : FTy) (s : Bool) : abs_float (Fl.zero s : FV T) = Fl.zero false := by
  have hm : (Fl.zero s : FV T).magnitude = 0 := beq_iff_eq.mp (fmaZeroParts T s).2.2.2.1
  unfold abs_float jlAbsFloat unaryFloat
  simp only [approxFinish, (fmaZeroParts T s).1, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hm] <;> rfl

theorem fmaZeroLess (T : FTy) (sx sy : Bool) : lt_float (Fl.zero sx : FV T) (Fl.zero sy) = false := by
  simp only [lt_float, jlLtFloat, Fl.lt, (fmaZeroParts T sx).1, (fmaZeroParts T sy).1,
    (fmaZeroParts T sx).2.2.2.1, (fmaZeroParts T sy).2.2.2.1,
    Bool.false_or, Bool.true_and, ↓reduceIte]

theorem fmaSmallNanSum (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (ops : JuliaLean.base.floatfuncs.SmallFmaOps T) (x y z : FV T)
    (nanSum : (add_float (mul_float (ops.widen x) (ops.widen y)) (ops.widen z)).isnan = true) :
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z =
      ops.narrow (add_float (mul_float (ops.widen x) (ops.widen y)) (ops.widen z)) := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let product : FV W := mul_float (ops.widen x) (ops.widen y)
  let result : FV W := add_float product (ops.widen z)
  let bb := sub_float result product
  let err := add_float (sub_float product (sub_float result bb)) (sub_float (ops.widen z) bb)
  have bbNan : bb.isnan = true := by
    simpa only [bb, sub_float, jlSubFloat, approxFinish] using
      fmaSubNaNLeft W result product nanSum
  have tailNan : (sub_float (ops.widen z) bb).isnan = true := by
    simpa only [sub_float, jlSubFloat, approxFinish] using
      fmaSubNaNRight W (ops.widen z) bb bbNan
  have errNan : err.isnan = true := by
    simpa only [err, add_float, jlAddFloat, approxFinish] using
      fmaAddNaNRight W (sub_float product (sub_float result bb)) (sub_float (ops.widen z) bb) tailNan
  have noBump : lt_float (zero_float W) (abs_float err) = false := by
    simp only [lt_float, jlLtFloat, Fl.lt, fmaAbsNaN W err errNan, Bool.or_true,
      Bool.true_or, ↓reduceIte]
  dsimp only [W, err, bb, result, product] at noBump
  unfold JuliaLean.base.floatfuncs.fmaEmulatedSmall
  simp only [noBump, Bool.false_and, Bool.false_eq_true, ↓reduceIte, fmaUnsignedAddZero,
    fmaBitcastRoundtrip] <;> rfl

theorem fmaRawZeros (T : FTy) (sx sy sz : Bool) :
    floatFma (Fl.zero sx : FV T) (Fl.zero sy) (Fl.zero sz) = Fl.zero ((sx != sy) && sz) := by
  have hd := Nat.mul_pos (Nat.mul_pos
    (approxDenominator (Fl.zero sx : FV T) (fmaZeroParts T sx).2.2.1)
    (approxDenominator (Fl.zero sy : FV T) (fmaZeroParts T sy).2.2.1))
    (approxDenominator (Fl.zero sz : FV T) (fmaZeroParts T sz).2.2.1)
  simp only [floatFma, (fmaZeroParts T sx).1, (fmaZeroParts T sy).1, (fmaZeroParts T sz).1,
    (fmaZeroParts T sx).2.1, (fmaZeroParts T sy).2.1, (fmaZeroParts T sz).2.1,
    (fmaZeroParts T sx).2.2.2.2, (fmaZeroParts T sy).2.2.2.2, (fmaZeroParts T sz).2.2.2.2,
    Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or, fmaZeroNumerator,
    Int.zero_mul, Int.add_zero]
  exact fmaRoundExactZero _ _ hd

/-- The requested result predicate specializes to the same signed zero. -/
theorem fmaZeroResultSpec (T : FTy) (sx sy sz : Bool) :
    fmaResultSpec T (Fl.zero sx) (Fl.zero sy) (Fl.zero sz)
      (Fl.zero ((sx != sy) && sz)) := by
  have hd := Nat.mul_pos (Nat.mul_pos
    (approxDenominator (Fl.zero sx : FV T) (fmaZeroParts T sx).2.2.1)
    (approxDenominator (Fl.zero sy : FV T) (fmaZeroParts T sy).2.2.1))
    (approxDenominator (Fl.zero sz : FV T) (fmaZeroParts T sz).2.2.1)
  simpa only [fmaResultSpec, (fmaZeroParts T sx).1, (fmaZeroParts T sy).1,
    (fmaZeroParts T sz).1, (fmaZeroParts T sx).2.1, (fmaZeroParts T sy).2.1,
    (fmaZeroParts T sz).2.1, (fmaZeroParts T sx).2.2.2.1,
    (fmaZeroParts T sy).2.2.2.1, (fmaZeroParts T sz).2.2.2.1,
    (fmaZeroParts T sx).2.2.2.2, (fmaZeroParts T sy).2.2.2.2,
    (fmaZeroParts T sz).2.2.2.2, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or, Bool.false_and, Bool.or_self, Bool.and_self, Bool.true_and,
    fmaZeroNumerator, Int.zero_mul, Int.add_zero] using
      (fmaRoundExactZero (f := T.fmt) _ ((sx != sy) && sz) hd).symm

theorem fmaSmallZeros (T : FTy) (hT : T = .f16 ∨ T = .f32) (sx sy sz : Bool) :
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT (fmaConcreteSmallOps T)
      (Fl.zero sx) (Fl.zero sy) (Fl.zero sz) = Fl.zero ((sx != sy) && sz) := by
  unfold JuliaLean.base.floatfuncs.fmaEmulatedSmall
  simp only [fmaConcreteSmallOps, fmaConvertZero, mul_float, add_float, sub_float,
    jlMulFloat, jlAddFloat, jlSubFloat, approxFinish, fmaMulZeros, fmaAddZeros,
    fmaSubZeros, fmaAbsZeroFloat, zero_float, fmaZeroLess, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, fmaUnsignedAddZero, fmaBitcastRoundtrip] <;> rfl

/-- The actual small-format emulation satisfies the specification on all signed zeros. -/
theorem fmaSmallZerosSpec (T : FTy) (hT : T = .f16 ∨ T = .f32) (sx sy sz : Bool) :
    fmaResultSpec T (Fl.zero sx) (Fl.zero sy) (Fl.zero sz)
      (JuliaLean.base.floatfuncs.fmaEmulatedSmall hT (fmaConcreteSmallOps T)
        (Fl.zero sx) (Fl.zero sy) (Fl.zero sz)) := by
  rw [fmaSmallZeros T hT sx sy sz]
  exact fmaZeroResultSpec T sx sy sz

theorem fmaEmulated64ZeroFast (ops : JuliaLean.base.floatfuncs.Float64FmaOps)
    (a b c : FV .f64)
    (hsmall : ops.isless (ops.abs (ops.mul a b))
      (ops.nextfloat ops.pow2_neg969 (JuliaLean.base.int.lit .i64 1)) = true)
    (hinput : (ops.isfinite c && (ops.isfinite a && ops.isfinite b)) = true)
    (hzero : (ops.iszero a || ops.iszero b) = true) :
    JuliaLean.base.floatfuncs.fma_emulated_Float64 ops a b c = ops.add (ops.mul a b) c := by
  generalize hp : JuliaLean.base.floatfuncs.two_mul_Float64 ops a b = pair
  have hh : pair.1 = ops.mul a b := by rw [← hp, fmaTwoMulHigh]
  unfold JuliaLean.base.floatfuncs.fma_emulated_Float64
  rw [hp]
  simp only [hh, hsmall, Bool.or_true, Bool.true_or, ↓reduceIte, hinput,
    Bool.not_true, Bool.false_eq_true, hzero] <;> rfl

theorem fmaSourceZero (T : FTy) (s : Bool) : iszero_float (Fl.zero s : FV T) = true := by
  cases T <;> cases s <;> decide

private theorem fmaProductZero (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hzero : (x.iszero || y.iszero) = true) :
    floatMul x y = Fl.zero (x.signbit != y.signbit) := by
  obtain ⟨hxn, hxi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags x hx
  obtain ⟨hyn, hyi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags y hy
  have hxy : x.toRat.1 * y.toRat.1 = 0 := by
    rcases Bool.or_eq_true_iff.mp hzero with h | h
    · rw [(fmaRatZero x hx).mpr h, Int.zero_mul]
    · rw [(fmaRatZero y hy).mpr h, Int.mul_zero]
  simp only [floatMul, hxn, hxi, hyn, hyi, Bool.false_and, Bool.false_or, ↓reduceIte, hxy]
  exact fmaRoundExactZero _ _ (Nat.mul_pos (approxDenominator x hx) (approxDenominator y hy))

private theorem fmaAddSignedZero (T : FTy) (z : FV T) (s : Bool) (hz : z.isfinite = true) :
    floatAdd (Fl.zero s : FV T) z =
      Fl.roundRat z.toRat.1 z.toRat.2 (s && z.signbit) := by
  obtain ⟨hzn, hzi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags z hz
  have hf : (Fl.zero s : FV T).isfinite = true := (fmaZeroParts T s).2.2.1
  simp only [floatAdd, (fmaZeroParts T s).1, hzn, hzi, (fmaZeroParts T s).2.1,
    ↓reduceIte, fmaZeroNumerator, Int.zero_mul, Int.zero_add, (fmaZeroParts T s).2.2.2.2]
  rw [Nat.mul_comm (Fl.zero s : FV T).toRat.2 z.toRat.2]
  exact JuliaLean.Proofs.RemainingGaps.RoundTrip.roundRat_common_factor _ _ _ _
    (approxDenominator z hz) (approxDenominator _ hf)

theorem fmaZeroProductSpec (T : FTy) (x y z : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
    (hzero : (x.iszero || y.iszero) = true) :
    fmaResultSpec T x y z (floatAdd (floatMul x y) z) := by
  have hmul := fmaProductZero T x y hx hy hzero
  obtain ⟨hxn, hxi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags x hx
  obtain ⟨hyn, hyi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags y hy
  obtain ⟨hzn, hzi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags z hz
  have hxy : x.toRat.1 * y.toRat.1 = 0 := by
    rcases Bool.or_eq_true_iff.mp hzero with h | h
    · rw [(fmaRatZero x hx).mpr h, Int.zero_mul]
    · rw [(fmaRatZero y hy).mpr h, Int.mul_zero]
  have hsign := fmaRoundZeroSign T x y z hx hy hz
  dsimp only at hsign
  unfold fmaResultSpec
  simp only [hxn, hyn, hzn, hxi, hyi, hzi, Bool.false_or, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, ite_false]
  rw [← hsign]
  simp only [hxy, Int.zero_mul, Int.zero_add]
  rw [hmul, fmaAddSignedZero T z _ hz, Int.mul_assoc, ← Int.natCast_mul,
    Nat.mul_comm (x.toRat.2*y.toRat.2) z.toRat.2]
  exact (JuliaLean.Proofs.RemainingGaps.RoundTrip.roundRat_common_factor _ _ _ _
    (approxDenominator z hz) (Nat.mul_pos (approxDenominator x hx) (approxDenominator y hy))).symm

theorem fmaFloat64ZeroProduct (machine : JuliaLean.Bindings.base.math.Machine)
    (x y z : FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
    (hzero : (x.iszero || y.iszero) = true) :
    fmaResultSpec .f64 x y z
      (JuliaLean.base.floatfuncs.fma_IEEEFloat (JuliaLean.Bindings.base.math.floatFmaOps machine) x y z) := by
  by_cases huse : JuliaLean.Bindings.base.math.haveFma machine .f64 = true
  · exact fmaHardwareSingleRounding machine .f64 x y z huse
  let ops := JuliaLean.Bindings.base.math.fma64Ops machine
  have hp : ops.mul x y = Fl.zero (x.signbit != y.signbit) := by
    change jlMulFloat x y = _
    rw [jlMulFloat, approxFinish]
    exact fmaProductZero _ x y hx hy hzero
  have hs : ops.isless (ops.abs (ops.mul x y))
      (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = true := by
    rw [hp]
    simp only [ops, JuliaLean.Bindings.base.math.fma64Ops]
    cases (x.signbit != y.signbit) <;> decide
  have hf : (ops.isfinite z && (ops.isfinite x && ops.isfinite y)) = true := by
    change (isfinite_IEEEFloat z && (isfinite_IEEEFloat x && isfinite_IEEEFloat y)) = true
    simp only [approxFinite, hx, hy, hz, Bool.and_self]
  have hzEq (a : FV .f64) : iszero_float a = a.iszero := by
    cases ha : a.iszero
    · have hbits : a.toBits ≠ 0 := by
        intro h
        simp [Fl.iszero, Fl.magnitude, h] at ha
      simp [iszero_float, eq_float, jlEqFloat, Fl.eq, zero_float, ha,
        show (Fl.zero false : FV .f64).toBits = 0 from rfl, hbits]
    · rw [fmaZeroRepr .f64 a ha]
      exact fmaSourceZero .f64 _
  have hz' : (ops.iszero x || ops.iszero y) = true := by
    change (iszero_float x || iszero_float y) = true
    simpa only [hzEq] using hzero
  simp only [JuliaLean.base.floatfuncs.fma_IEEEFloat, JuliaLean.Bindings.base.math.floatFmaOps,
    huse, Bool.false_eq_true, ite_false]
  change fmaResultSpec .f64 x y z (JuliaLean.base.floatfuncs.fma_emulated_Float64 ops x y z)
  rw [fmaEmulated64ZeroFast ops x y z hs hf hz']
  change fmaResultSpec .f64 x y z (jlAddFloat (jlMulFloat x y) z)
  simp only [jlAddFloat, jlMulFloat, approxFinish]
  exact fmaZeroProductSpec .f64 x y z hx hy hz hzero

private theorem fmaSubInfSelf (T : FTy) (s : Bool) :
    (sub_float (Fl.inf s : FV T) (Fl.inf s)).isnan = true := by
  cases T <;> cases s <;> decide

private theorem fmaSubFiniteFromInf (T : FTy) (s : Bool) (x : FV T) (hx : x.isfinite = true) :
    sub_float (Fl.inf s : FV T) x = Fl.inf s := by
  obtain ⟨hn, hi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags x hx
  obtain ⟨hn', hi', _⟩ := fmaNegClasses T x
  simp only [sub_float, jlSubFloat, approxFinish, floatSub, floatAdd, hn, hi, hn', hi',
    (fmaInfParts T s).1, (fmaInfParts T s).2.1, Bool.false_eq_true, Bool.false_and, ↓reduceIte]

theorem fmaSmallInfiniteSum (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (ops : JuliaLean.base.floatfuncs.SmallFmaOps T) (x y z : FV T) (s : Bool)
    (hsum : add_float (mul_float (ops.widen x) (ops.widen y)) (ops.widen z) = Fl.inf s)
    (hprod : let p := mul_float (ops.widen x) (ops.widen y)
      p.isfinite = true ∨ p = Fl.inf s) :
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = ops.narrow (Fl.inf s) := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let product : FV W := mul_float (ops.widen x) (ops.widen y)
  let result : FV W := add_float product (ops.widen z)
  let bb := sub_float result product
  let head := sub_float product (sub_float result bb)
  let tail := sub_float (ops.widen z) bb
  let err := add_float head tail
  have errNan : err.isnan = true := by
    rcases hprod with hfin | hinf
    · have hbb : bb = Fl.inf s := by
        change sub_float result product = _
        rw [show result = Fl.inf s from hsum]
        exact fmaSubFiniteFromInf W _ product hfin
      have hs : (sub_float result bb).isnan = true := by
        rw [show result = Fl.inf s from hsum, hbb]
        exact fmaSubInfSelf W s
      have hhead : head.isnan = true := by
        simpa only [head, sub_float, jlSubFloat, approxFinish] using
          fmaSubNaNRight W product (sub_float result bb) hs
      simpa only [err, add_float, jlAddFloat, approxFinish] using fmaAddNaNLeft W head tail hhead
    · have hbb : bb.isnan = true := by
        change (sub_float result product).isnan = true
        rw [show result = Fl.inf s from hsum, show product = Fl.inf s from hinf]
        exact fmaSubInfSelf W s
      have htail : tail.isnan = true := by
        simpa only [tail, sub_float, jlSubFloat, approxFinish] using
          fmaSubNaNRight W (ops.widen z) bb hbb
      simpa only [err, add_float, jlAddFloat, approxFinish] using fmaAddNaNRight W head tail htail
  have noBump : lt_float (zero_float W) (abs_float err) = false := by
    simp only [lt_float, jlLtFloat, Fl.lt, fmaAbsNaN W err errNan, Bool.or_true,
      Bool.true_or, ↓reduceIte]
  dsimp only [W, err, head, tail, bb, result, product] at noBump
  unfold JuliaLean.base.floatfuncs.fmaEmulatedSmall
  simp only [noBump, Bool.false_and, Bool.false_eq_true, ↓reduceIte, fmaUnsignedAddZero,
    fmaBitcastRoundtrip]
  exact congrArg ops.narrow hsum

theorem fmaConcreteSmallNaN (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hn : (x.isnan || y.isnan || z.isnan) = true) :
    (JuliaLean.base.floatfuncs.fmaEmulatedSmall hT (fmaConcreteSmallOps T) x y z).isnan = true := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let x' : FV W := convertFloat W x
  let y' : FV W := convertFloat W y
  let z' : FV W := convertFloat W z
  have mulNan : (x'.isnan || y'.isnan) = true → (mul_float x' y').isnan = true := by
    intro h
    rw [mul_float, jlMulFloat, approxFinish]
    by_cases hx : x'.isnan = true
    · simp only [floatMul, hx, ↓reduceIte, approxQuietNan x' hx]
    · have hy := (Bool.or_eq_true_iff.mp h).resolve_left hx
      simp only [floatMul, Bool.eq_false_iff.mpr hx, hy, Bool.false_eq_true, ↓reduceIte,
        approxQuietNan y' hy]
  have hsum : (add_float (mul_float x' y') z').isnan = true := by
    rw [add_float, jlAddFloat, approxFinish]
    rcases Bool.or_eq_true_iff.mp hn with h | h
    · apply fmaAddNaNLeft W
      apply mulNan
      rcases Bool.or_eq_true_iff.mp h with hx | hy
      · exact Bool.or_eq_true_iff.mpr (.inl (fmaConvertFloatNan W T x hx))
      · exact Bool.or_eq_true_iff.mpr (.inr (fmaConvertFloatNan W T y hy))
    · exact fmaAddNaNRight W _ _ (fmaConvertFloatNan W T z h)
  rw [fmaSmallNanSum T hT (fmaConcreteSmallOps T) x y z hsum]
  exact fmaConvertFloatNan T W _ hsum

private theorem fmaConvertInf (S T : FTy) (s : Bool) :
    convertFloat T (Fl.inf s : FV S) = (Fl.inf s : FV T) := by
  cases S <;> cases T <;> cases s <;> decide

private theorem fmaInfRepr (T : FTy) (x : FV T) (h : x.isinf = true) :
    x = Fl.inf x.signbit := by
  exact JuliaLean.Proofs.base.float.FloatRoundDirections.nonfinite_eq_inf x
    (by
      have hfrac : x.frac = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
      simp only [Fl.isnan, hfrac, bne_self_eq_false, Bool.and_false])
    (fmaInfNotFinite x h)

open JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem widenedDyadicProduct {f g : Fmt} (hf : Good f) (hg : Good g)
    (hprec : 2*(f.sb+1) ≤ g.sb+1) (hmin : 2*(f.bias+f.sb) ≤ g.bias)
    (hmax : 2*f.bias+1+g.bias < g.emax) (x y : Fl f)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    let n := x.toRat.1*y.toRat.1
    let d := x.toRat.2*y.toRat.2
    let r : Fl g := Fl.roundRat n d (x.signbit != y.signbit)
    r.isfinite = true ∧ r.toRat.1*(d : Int) = n*(r.toRat.2 : Int) := by
  let n := x.toRat.1*y.toRat.1
  let d := x.toRat.2*y.toRat.2
  let r : Fl g := Fl.roundRat n d (x.signbit != y.signbit)
  change r.isfinite = true ∧ r.toRat.1*(d : Int) = n*(r.toRat.2 : Int)
  obtain ⟨a, i, j, ha, hap, har⟩ := finite_dyadic hf x hx
  obtain ⟨b, k, l, hb, hbp, hbr⟩ := finite_dyadic hf y hy
  change x.toRat = (signed x.signbit (a*2^i), 2^j) at ha
  change y.toRat = (signed y.signbit (b*2^k), 2^l) at hb
  have hd : d = 2^(j+l) := by unfold d; rw [ha, hb, Nat.pow_add]
  have hnp : n.natAbs = (a*b)*2^(i+k) := by
    unfold n
    rw [ha, hb, Int.natAbs_mul, signed_natAbs, signed_natAbs, Nat.pow_add]
    ac_rfl
  by_cases hn : n = 0
  · have hr : r = Fl.zero (x.signbit != y.signbit) := by
      unfold r
      rw [hn, hd]
      exact fmaRoundExactZero _ _ (Nat.two_pow_pos _)
    have hz := JuliaLean.Derived.Topic10.Group1.floatCheckFlZeroBasics g
      (by have := hg.emax_eq; have := hg.bias_pos; omega) (x.signbit != y.signbit)
    rw [hr, hn, hz.2.2, Int.zero_mul, Int.zero_mul]
    exact ⟨hz.1, rfl⟩
  have hprod : a*b ≠ 0 := by
    intro h
    rw [h, Nat.zero_mul] at hnp
    exact hn (by omega)
  have ha0 : a ≠ 0 := by intro h; exact hprod (by simp [h])
  have hb0 : b ≠ 0 := by intro h; exact hprod (by simp [h])
  have hlogLo : a.log2+b.log2 ≤ (a*b).log2 := by
    apply (Nat.le_log2 hprod).mpr
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.log2_self_le ha0) (Nat.log2_self_le hb0)
  have hlogHi : (a*b).log2 < a.log2+b.log2+2 := by
    apply (Nat.log2_lt hprod).mpr
    rw [show a.log2+b.log2+2 = (a.log2+1)+(b.log2+1) by omega, Nat.pow_add]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := a)) (by omega : 0 < b))
      (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_log2_self (n := b))))
  have hcap : a*b < 2^(g.sb+1) := calc
    _ < 2^(f.sb+1)*2^(f.sb+1) :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hap (by omega : 0 < b))
        (Nat.mul_le_mul_left _ (Nat.le_of_lt hbp))
    _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hloA, hhiA⟩ := har ha0
  obtain ⟨hloB, hhiB⟩ := hbr hb0
  dsimp only [r]
  rw [hd]
  exact roundRat_normal_value hg n (a*b) (i+k) (j+l) _ hnp (by omega) hcap
    (by omega) (by omega)

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem widenedProductExact {f g : Fmt} (hf : Good f) (hg : Good g)
    (hne : (g == f) = false) (hprec : 2*(f.sb+1) ≤ g.sb+1)
    (hmin : 2*(f.bias+f.sb) ≤ g.bias) (hmax : 2*f.bias+1+g.bias < g.emax)
    (x y : Fl f) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    let product := floatMul (Fl.convert x : Fl g) (Fl.convert y)
    product.isfinite = true ∧
    product.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int) =
      x.toRat.1*y.toRat.1*(product.toRat.2 : Int) := by
  let X : Fl g := Fl.convert x
  let Y : Fl g := Fl.convert y
  obtain ⟨hX, hrx⟩ := widen_exact hf hg hne (by omega) (by omega) x hx
  obtain ⟨hY, hry⟩ := widen_exact hf hg hne (by omega) (by omega) y hy
  obtain ⟨hxn, hxi⟩ := floatCheckFlFiniteClasses g X hX
  obtain ⟨hyn, hyi⟩ := floatCheckFlFiniteClasses g Y hY
  have hsx : X.signbit = x.signbit :=
    floatCheckFlConvertSign g f (by have := hg.sb_pos; omega)
      (by have := hg.emax_eq; omega) x
  have hsy : Y.signbit = y.signbit :=
    floatCheckFlConvertSign g f (by have := hg.sb_pos; omega)
      (by have := hg.emax_eq; omega) y
  obtain ⟨a, _, j, ha, _, _⟩ := finite_dyadic hf x hx
  obtain ⟨b, _, l, hb, _, _⟩ := finite_dyadic hf y hy
  obtain ⟨A, _, J, hA, _, _⟩ := finite_dyadic hg X hX
  obtain ⟨B, _, L, hB, _, _⟩ := finite_dyadic hg Y hY
  have hd : x.toRat.2*y.toRat.2 = 2^(j+l) := by
    rw [congrArg Prod.snd ha, congrArg Prod.snd hb, Nat.pow_add]
  have hD : X.toRat.2*Y.toRat.2 = 2^(J+L) := by
    rw [congrArg Prod.snd hA, congrArg Prod.snd hB, Nat.pow_add]
  have hc : (X.toRat.1*Y.toRat.1)*((x.toRat.2*y.toRat.2 : Nat) : Int) =
      (x.toRat.1*y.toRat.1)*((X.toRat.2*Y.toRat.2 : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]
    calc
      _ = (X.toRat.1*(x.toRat.2 : Int))*(Y.toRat.1*(y.toRat.2 : Int)) := by ac_rfl
      _ = _ := by rw [show X.toRat.1*(x.toRat.2 : Int) = _ from hrx,
        show Y.toRat.1*(y.toRat.2 : Int) = _ from hry]; ac_rfl
  have hround : floatMul X Y =
      Fl.roundRat (x.toRat.1*y.toRat.1) (x.toRat.2*y.toRat.2) (x.signbit != y.signbit) := by
    rw [floatMul]
    simp only [hxn, hxi, hyn, hyi, Bool.false_and, Bool.false_or, ↓reduceIte, hsx, hsy]
    rw [hD, hd]
    exact floatCheckFlRoundRatDyadicEq g _ _ _ _ _ (by rwa [← hd, ← hD])
  change (floatMul X Y).isfinite = true ∧ _
  rw [hround]
  exact widenedDyadicProduct hf hg hprec hmin hmax x y hx hy

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaSmallWideOperands (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let p := mul_float (ops.widen x) (ops.widen y)
    let Z := ops.widen z
    (p.isfinite = true ∧ p.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) =
      x.toRat.1 * y.toRat.1 * (p.toRat.2 : Int)) ∧
    (Z.isfinite = true ∧ Z.toRat.1 * (z.toRat.2 : Int) =
      z.toRat.1 * (Z.toRat.2 : Int)) := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let p : FV W := mul_float (ops.widen x) (ops.widen y)
  let Z : FV W := ops.widen z
  have hcvt (a : FV T) : ops.widen a = Fl.convert a := fmaConvertFloatEq W T a
  have hP : p.isfinite = true ∧ p.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) =
      x.toRat.1 * y.toRat.1 * (p.toRat.2 : Int) := by
    dsimp only [p]
    simp only [mul_float, jlMulFloat, approxFinish, hcvt]
    rcases hT with rfl | rfl
    · exact widenedProductExact good_half good_single
        (by decide) (by decide) (by decide) (by decide) x y hx hy
    · exact widenedProductExact good_single good_double
        (by decide) (by decide) (by decide) (by decide) x y hx hy
  have hZ : Z.isfinite = true ∧ Z.toRat.1 * (z.toRat.2 : Int) =
      z.toRat.1 * (Z.toRat.2 : Int) := by
    dsimp only [Z]
    rw [hcvt]
    rcases hT with rfl | rfl
    · exact widen_exact good_half good_single (by decide) (by decide) (by decide) z hz
    · exact widen_exact good_single good_double (by decide) (by decide) (by decide) z hz
  exact ⟨hP, hZ⟩

private theorem fmaSumCross (P Z X Y C : Int) (Dp Dz Dxy Dc : Nat)
    (hp : P*(Dxy : Int) = X*Y*(Dp : Int))
    (hz : Z*(Dc : Int) = C*(Dz : Int)) :
    (P*(Dz : Int) + Z*(Dp : Int))*((Dxy*Dc : Nat) : Int) =
      (X*Y*(Dc : Int) + C*(Dxy : Int))*((Dp*Dz : Nat) : Int) := by
  simp only [Int.natCast_mul, Int.add_mul]
  calc
    _ = (P*(Dxy : Int))*((Dz : Int)*(Dc : Int)) +
        (Z*(Dc : Int))*((Dp : Int)*(Dxy : Int)) := by ac_rfl
    _ = _ := by rw [hp, hz]; ac_rfl

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaSmallWideSum (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let p := mul_float (ops.widen x) (ops.widen y)
    let Z := ops.widen z
    add_float p Z =
      Fl.roundRat (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
        z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
        (x.toRat.2 * y.toRat.2 * z.toRat.2) (p.signbit && Z.signbit) := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let p : FV W := mul_float (ops.widen x) (ops.widen y)
  let Z : FV W := ops.widen z
  obtain ⟨hP, hZ⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  have hg : Good T.fmt ∧ Good W.fmt := by
    rcases hT with rfl | rfl
    · exact ⟨good_half, good_single⟩
    · exact ⟨good_single, good_double⟩
  obtain ⟨_, _, i, hi, _, _⟩ := finite_dyadic hg.2 p hP.1
  obtain ⟨_, _, j, hj, _, _⟩ := finite_dyadic hg.2 Z hZ.1
  obtain ⟨_, _, ix, hix, _, _⟩ := finite_dyadic hg.1 x hx
  obtain ⟨_, _, iy, hiy, _, _⟩ := finite_dyadic hg.1 y hy
  obtain ⟨_, _, iz, hiz, _, _⟩ := finite_dyadic hg.1 z hz
  have hD : p.toRat.2 * Z.toRat.2 = 2^(i+j) := by
    rw [congrArg Prod.snd hi, congrArg Prod.snd hj, Nat.pow_add]
  have hd : x.toRat.2 * y.toRat.2 * z.toRat.2 = 2^(ix+iy+iz) := by
    rw [congrArg Prod.snd hix, congrArg Prod.snd hiy, congrArg Prod.snd hiz,
      Nat.pow_add, Nat.pow_add]
  obtain ⟨hpn, hpi⟩ := floatCheckFlFiniteClasses W.fmt p hP.1
  obtain ⟨hzn, hzi⟩ := floatCheckFlFiniteClasses W.fmt Z hZ.1
  change add_float p Z = _
  simp only [add_float, jlAddFloat, approxFinish, floatAdd, hpn, hpi, hzn, hzi,
    Bool.false_or, Bool.false_eq_true, ite_false, hD, hd]
  apply floatCheckFlRoundRatDyadicEq
  rw [← hD, ← hd]
  exact fmaSumCross _ _ _ _ _ _ _ _ _ hP.2 hZ.2

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Proofs.RemainingGaps.RoundTrip
  JuliaLean.Proofs.RemainingGaps.DecodedPacking in
private theorem fmaFiniteDenUpper (T : FTy) (x : FV T) (hx : x.isfinite = true) :
    x.toRat.2 ≤ 2^(T.fmt.bias + T.fmt.sb) := by
  have h : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ decodedScale x := by
    cases T
    · exact (decodedScale_bounds .f16 x hx).1
    · exact (decodedScale_bounds .f32 x hx).1
    · exact (decodedScale_bounds .f64 x hx).1
  rw [toRat_dyadic x hx, (dyadicPair_parts _ _ _).2]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open JuliaLean.Derived.Topic10.Group1 in
private theorem fmaSmallSumExponent (T : FTy)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let n := x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
      z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)
    let d := x.toRat.2 * y.toRat.2 * z.toRat.2
    n ≠ 0 →
    -(3 * (T.fmt.bias + T.fmt.sb) : Nat) - (1 : Int) ≤ Fl.floorLog2Rat n.natAbs d ∧
    Fl.floorLog2Rat n.natAbs d ≤ (2 * T.fmt.emax + 1 : Nat) := by
  dsimp only
  intro hn
  let f := T.fmt
  let D := x.toRat.2 * y.toRat.2
  let d := D * z.toRat.2
  let n := x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * (D : Int)
  change n ≠ 0 at hn
  have X := floatCheckFlInputBounds f x hx
  have Y := floatCheckFlInputBounds f y hy
  have Z := floatCheckFlInputBounds f z hz
  have P := floatCheckRatBoundsMul X.2 Y.2
  have hd : 0 < d := Nat.mul_pos P.1 Z.2.1
  have hdBound : d ≤ 2^(3*(f.bias+f.sb)) := by
    have h := Nat.mul_le_mul
      (Nat.mul_le_mul (fmaFiniteDenUpper T x hx) (fmaFiniteDenUpper T y hy))
      (fmaFiniteDenUpper T z hz)
    rw [← Nat.pow_add, ← Nat.pow_add] at h
    change d ≤ 2^(f.bias + f.sb + (f.bias+f.sb) + (f.bias+f.sb)) at h
    rwa [show f.bias + f.sb + (f.bias+f.sb) + (f.bias+f.sb) =
      3*(f.bias+f.sb) by omega] at h
  have hlow : d ≤ n.natAbs * 2^(3*(f.bias+f.sb)) :=
    Nat.le_trans hdBound (by
      have h := Nat.mul_le_mul_right (2^(3*(f.bias+f.sb))) (show 1 ≤ n.natAbs by omega)
      simpa only [Nat.one_mul] using h)
  have hp := Nat.mul_le_mul_right z.toRat.2 P.2.1
  have hz' := Nat.mul_le_mul_right D
    ((floatCheckRatBoundsWeaken Z.2 (Nat.le_refl _) (show f.emax ≤ f.emax+f.emax by omega)).2.1)
  have hu : n.natAbs ≤ d * 2^(2*f.emax+1) := by
    calc
      _ ≤ (x.toRat.1*y.toRat.1).natAbs*z.toRat.2 + z.toRat.1.natAbs*D := by
        simpa only [n, Int.natAbs_mul, Int.natAbs_natCast] using
          Int.natAbs_add_le (x.toRat.1*y.toRat.1*(z.toRat.2 : Int)) (z.toRat.1*(D : Int))
      _ ≤ d * 2^(f.emax+f.emax) + d * 2^(f.emax+f.emax) := by
        apply Nat.add_le_add
        · simpa only [d, D, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hp
        · simpa only [d, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hz'
      _ = _ := by rw [show 2*f.emax = f.emax+f.emax by omega, Nat.pow_succ, ← Nat.mul_assoc]; omega
  exact floatCheckFloorLogBounds n.natAbs d _ _ (by omega) (by omega) hlow hu

open JuliaLean.base.complex.Models1Group19 JuliaLean.Derived.Topic10.Group1
  JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaSmallWidenFinite (k : JuliaLean.base.complex.Models1Group19.SmallFloatKind)
    (x y : SmallValue k) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    (Fl.convert x : WideValue k).isfinite = true ∧
    (Fl.convert y : WideValue k).isfinite = true ∧
    (floatMul (Fl.convert x : WideValue k) (Fl.convert y)).isfinite = true := by
  refine ⟨(floatCheckWidenBounds k x hx).1.1, (floatCheckWidenBounds k y hy).1.1, ?_⟩
  cases k
  · exact (widenedProductExact good_half good_single
      (by decide) (by decide) (by decide) (by decide) x y hx hy).1
  · exact (widenedProductExact good_single good_double
      (by decide) (by decide) (by decide) (by decide) x y hx hy).1

open JuliaLean.base.complex.Models1Group19 JuliaLean.Derived.Topic10.Group1 in
private theorem fmaWidenClass (k : SmallFloatKind) (x : SmallValue k) (hn : x.isnan = false) :
    let y := (Fl.convert x : WideValue k)
    y.isnan = false ∧ y.isinf = x.isinf ∧ y.iszero = x.iszero ∧ y.signbit = x.signbit := by
  let y := (Fl.convert x : WideValue k)
  have hl : y.isnan = false ∧ y.signbit = x.signbit := by
    cases k
    · exact JuliaLean.Proofs.RemainingGaps.RationalRounding.convert_class .f16 .f32 x hn
    · exact JuliaLean.Proofs.RemainingGaps.RationalRounding.convert_class .f32 .f64 x hn
  refine ⟨hl.1, ?_, ?_, hl.2⟩
  · cases hi : x.isinf
    · have hf := fmaFiniteOfCases x hn hi
      exact (floatCheckFlFiniteClasses _ y (floatCheckWidenBounds k x hf).1.1).2
    · exact floatCheckFlConvertInfinite _ _ x hi
  · cases hi : x.isinf
    · have hf := fmaFiniteOfCases x hn hi
      exact Bool.eq_iff_iff.mpr (floatCheckWidenBounds k x hf).2
    · have hyi := floatCheckFlConvertInfinite (wideFormat k) _ x hi
      cases k
      · have hx := congrArg Fl.iszero (fmaInfRepr .f16 x hi)
        have hy := congrArg Fl.iszero (fmaInfRepr .f32 y hyi)
        have hx' (s : Bool) : (Fl.inf s : FV .f16).iszero = false := by cases s <;> decide
        have hy' (s : Bool) : (Fl.inf s : FV .f32).iszero = false := by cases s <;> decide
        exact (hy.trans (hy' _)).trans (hx.trans (hx' _)).symm
      · have hx := congrArg Fl.iszero (fmaInfRepr .f32 x hi)
        have hy := congrArg Fl.iszero (fmaInfRepr .f64 y hyi)
        have hx' (s : Bool) : (Fl.inf s : FV .f32).iszero = false := by cases s <;> decide
        have hy' (s : Bool) : (Fl.inf s : FV .f64).iszero = false := by cases s <;> decide
        exact (hy.trans (hy' _)).trans (hx.trans (hx' _)).symm

open JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaSmallAddZeroValue (T : FTy) (z : FV T) (s : Bool)
    (hf : z.isfinite = true) (hn : z.iszero = false) :
    floatAdd (Fl.zero s : FV T) z = z ∧ floatAdd z (Fl.zero s) = z := by
  have hg : Good T.fmt := by cases T <;> first | exact good_half | exact good_single | exact good_double
  have hnum : z.toRat.1 ≠ 0 := fun h => by rw [(fmaRatZero z hf).mp h] at hn; cases hn
  have hsign := JuliaLean.Derived.Topic10.Group1.floatCheckFlRoundRatZeroSign
    T.fmt z.toRat.1 z.toRat.2 (s && z.signbit) z.signbit hnum
  have hleft := (fmaAddSignedZero T z s hf).trans (hsign.trans (roundRat_toRat hg z hf))
  refine ⟨hleft, ?_⟩
  obtain ⟨hnan, hinf⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags z hf
  calc
    floatAdd z (Fl.zero s) = floatAdd (Fl.zero s) z := by
      simp only [floatAdd, hnan, hinf, (fmaZeroParts T s).1, (fmaZeroParts T s).2.1,
        Bool.false_eq_true, ite_false, Int.add_comm, Nat.mul_comm, Bool.and_comm]
    _ = z := hleft

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaNormalPackedBits {f : Fmt} (hf : Good f) (s : Bool)
    (q : Nat) (k : Int) (hlo : 2^f.sb ≤ q) (hhi : q < 2^(f.sb+1))
    (hexp : k + f.bias + f.sb < f.emax) :
    (Fl.packRounded s q k : Fl f).toBits =
      (if s then 2^(f.eb+f.sb) else 0) +
        (k+f.bias+f.sb).toNat*2^f.sb + (q-2^f.sb) := by
  rw [packRounded_normal s q k hlo hhi hexp]
  change (floatCheckFlPack s (k+f.bias+f.sb).toNat (q-2^f.sb) : Fl f).toBits = _
  unfold floatCheckFlPack
  rw [approxBitsOfBits, Nat.mod_eq_of_lt]
  · exact (Nat.add_assoc ..).symm
  · have hE : (k+f.bias+f.sb).toNat < 2^f.eb := by
      have := hf.emax_succ
      have := Nat.two_pow_pos f.eb
      omega
    have hq : q-2^f.sb < 2^f.sb := by rw [Nat.pow_succ] at hhi; omega
    have h := Nat.mul_le_mul_right (2^f.sb) (Nat.succ_le_of_lt hE)
    rw [Nat.succ_mul, ← Nat.pow_add] at h
    rw [floatCheckFlWidth f]
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add] <;> omega

open JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaNormalPackedStep {f : Fmt} (hf : Good f) (s : Bool) (q : Nat) (k : Int)
    (hlo : 2^f.sb ≤ q) (hhi : q+1 < 2^(f.sb+1))
    (hexp : k + f.bias + f.sb < f.emax) :
    (Fl.packRounded s (q+1) k : Fl f).toBits = (Fl.packRounded s q k : Fl f).toBits + 1 := by
  rw [fmaNormalPackedBits hf s (q+1) k (by omega) hhi hexp,
    fmaNormalPackedBits hf s q k hlo (by omega) hexp]
  omega

open JuliaLean.Proofs.base.int in
private theorem fmaBitcastAdd (T : FTy) (x : FV T) (a : Int) :
    bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy x)
      (JuliaLean.base.int.lit T.uintTy a)) =
      Fl.ofBits (((x.toBits : Int)+a) % ((2^T.fmt.width : Nat) : Int)).toNat := by
  have hw : T.uintTy.bits = T.fmt.width := by cases T <;> rfl
  have hb : x.toBits < 2^T.uintTy.bits := by rw [hw]; exact x.bits.isLt
  have hcast : pattern (bitcast_from_float T.uintTy x) = x.toBits := by
    unfold bitcast_from_float JuliaLean.base.int.bitcastFloat jlBitcast
    rw [pattern_toJInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hlit : pattern (JuliaLean.base.int.lit T.uintTy a) =
      (a % ((2^T.uintTy.bits : Nat) : Int)).toNat := pattern_of_cong _ _ rfl
  unfold bitcast_to_float jlBitcast
  rw [← pattern_fromJInt, pattern_add_int, hcast, hlit, hw]
  congr 1
  let m : Nat := 2^T.fmt.width
  have hm : (0 : Int) < m := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have ha := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega : (m : Int) ≠ 0))
  change (x.toBits+(a % (m : Int)).toNat)%m = (((x.toBits : Int)+a)%(m : Int)).toNat
  calc
    _ = ((((x.toBits+(a % (m : Int)).toNat)%m : Nat) : Int)).toNat := by
      rw [Int.toNat_natCast]
    _ = _ := congrArg Int.toNat (by
      rw [Int.natCast_emod, Int.natCast_add, ha,
        Int.add_emod (x.toBits : Int) (a % (m : Int)) (m : Int),
        Int.emod_emod, ← Int.add_emod])

open JuliaLean.Proofs.base.float in
private theorem fmaNextWordStep (T : FTy) (x : FV T) (d : Bool)
    (hx : x.isfinite = true) (hm : 0 < x.magnitude) :
    nextfloat_step x (JInt.lit .i64 (if d then -1 else 1)) =
      bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy x)
        (JuliaLean.base.int.lit T.uintTy (if d = x.signbit then 1 else -1))) := by
  have hk := (TruncProofs.isfinite_iff_mag x).1 hx
  change x.magnitude < NextProofs.infMag T at hk
  have hnan := approxFiniteNotNan hx
  have hnext : nextfloat_step x (JInt.lit .i64 (if d then -1 else 1)) =
      NextProofs.nextSpec x d 1 := by
    rw [NextProofs.nextfloat_step_eq]
    cases d <;> rfl
  let M := NextProofs.signMask T
  let b : Nat := if x.signbit then M else 0
  have hbits := (Fl.bits_split x).1
  change x.toBits = b+x.magnitude at hbits
  have hwidth : (2 : Nat)^T.fmt.width = 2*M := (NextProofs.signMask_mul_two T).symm
  have hM : 0 < M := Nat.two_pow_pos _
  have hb : b ≤ M := by dsimp only [b]; split <;> omega
  have hcap : x.magnitude+1 < M := Nat.lt_of_le_of_lt (by omega) (NextProofs.infMag_lt_signMask T)
  rw [hnext, fmaBitcastAdd]
  simp only [NextProofs.nextSpec, hnan, Bool.false_eq_true, ite_false]
  by_cases hd : d = x.signbit
  · subst d
    simp only [NextProofs.walk, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true,
      Nat.min_eq_left (show x.magnitude+1 ≤ NextProofs.infMag T by omega)]
    have hv : (x.toBits : Int)+1 = ((b+x.magnitude+1 : Nat) : Int) := by rw [hbits]; omega
    rw [hv, hwidth, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    unfold NextProofs.encode
    change Fl.ofBits (b+(x.magnitude+1)) = Fl.ofBits (b+x.magnitude+1)
    rw [Nat.add_assoc]
  · have hne : (x.signbit != d) = true := bne_iff_ne.mpr (Ne.symm hd)
    simp only [NextProofs.walk, hne, ite_true, if_neg (show ¬x.magnitude < 1 by omega), if_neg hd]
    have hv : (x.toBits : Int)+(-1) = ((b+(x.magnitude-1) : Nat) : Int) := by rw [hbits]; omega
    rw [hv, hwidth, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    rfl

open JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaNormalWordStep (T : FTy) (s : Bool) (q : Nat) (k : Int)
    (hlo : 2^T.fmt.sb ≤ q) (hhi : q+1 < 2^(T.fmt.sb+1))
    (hexp : k + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    let x : FV T := Fl.packRounded s q k
    let y : FV T := Fl.packRounded s (q+1) k
    bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy x)
      (JuliaLean.base.int.lit T.uintTy 1)) = y ∧
    bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy y)
      (JuliaLean.base.int.lit T.uintTy (-1))) = x := by
  let x : FV T := Fl.packRounded s q k
  let y : FV T := Fl.packRounded s (q+1) k
  have hg : Good T.fmt := by cases T <;> first | exact good_half | exact good_single | exact good_double
  have hstep : y.toBits = x.toBits+1 := fmaNormalPackedStep hg s q k hlo hhi hexp
  have hx : x.toBits < 2^T.fmt.width := x.bits.isLt
  have hy : y.toBits < 2^T.fmt.width := y.bits.isLt
  constructor
  · change bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy x)
      (JuliaLean.base.int.lit T.uintTy 1)) = y
    rw [fmaBitcastAdd, show (x.toBits : Int)+1 = (y.toBits : Int) by omega]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, approxOfBits]
  · change bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy y)
      (JuliaLean.base.int.lit T.uintTy (-1))) = x
    rw [fmaBitcastAdd, show (y.toBits : Int)+(-1) = (x.toBits : Int) by omega]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, approxOfBits]

open JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaNormalCarry (T : FTy) (s : Bool) (k : Int)
    (hlo : 0 ≤ k + T.fmt.bias + T.fmt.sb)
    (hhi : k + 1 + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    let b := 2^T.fmt.sb
    let x : FV T := Fl.packRounded s (2*b-1) k
    let y : FV T := Fl.packRounded s (2*b) k
    y = Fl.packRounded s b (k+1) ∧ y.toBits = x.toBits + 1 := by
  let b := 2^T.fmt.sb
  let x : FV T := Fl.packRounded s (2*b-1) k
  let y : FV T := Fl.packRounded s (2*b) k
  have hg : Good T.fmt := by cases T <;> first | exact good_half | exact good_single | exact good_double
  have hb : 0 < b := Nat.two_pow_pos _
  have hstep : 2^(T.fmt.sb+1) = 2*b := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
  have hcarry : y = Fl.packRounded s b (k+1) := by
    change (Fl.packRounded s (2*b) k : FV T) = Fl.packRounded s b (k+1)
    unfold Fl.packRounded
    simp only [hstep, beq_eq_false_iff_ne.mpr (show 2*b ≠ 0 by omega),
      beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hb), Bool.false_eq_true, ite_false,
      Nat.le_refl, ite_true, show ¬ 2*b ≤ b by omega,
      show 2*b / 2 = b by omega]
  refine ⟨hcarry, ?_⟩
  change y.toBits = x.toBits+1
  rw [hcarry]
  unfold x
  rw [fmaNormalPackedBits hg s b (k+1) (Nat.le_refl _) (by omega) hhi,
    fmaNormalPackedBits hg s (2*b-1) k (by omega) (by omega) (by omega)]
  have hnew : (k + 1 + T.fmt.bias + T.fmt.sb).toNat =
      (k + T.fmt.bias + T.fmt.sb).toNat + 1 := by omega
  rw [hnew, Nat.add_mul, Nat.one_mul]
  omega

open JuliaLean.Proofs.base.int in
private theorem fmaUnsignedFloatWord (T : FTy) (x : FV T) :
    (bitcast_from_float T.uintTy x).val = x.toBits := by
  have hw : T.uintTy.bits = T.fmt.width := by cases T <;> rfl
  have hu : T.uintTy.signed = false := by cases T <;> rfl
  have hx : x.toBits < 2^T.uintTy.bits := by rw [hw]; exact x.bits.isLt
  rw [← val_of_unsigned_pattern hu]
  unfold bitcast_from_float JuliaLean.base.int.bitcastFloat jlBitcast
  rw [pattern_toJInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

open JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaNormalWordEven (T : FTy) (s : Bool) (q : Nat) (k : Int)
    (hlo : 2^T.fmt.sb ≤ q) (hhi : q < 2^(T.fmt.sb+1))
    (hexp : k + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    let x : FV T := Fl.packRounded s q k
    (bitcast_from_float T.uintTy x).val % 2 = 0 ↔ q % 2 = 0 := by
  dsimp only
  rw [fmaUnsignedFloatWord]
  change ((Fl.packRounded s q k : FV T).toBits : Int) % ((2 : Nat) : Int) = 0 ↔ _
  rw [← Int.natCast_emod]
  have hg : Good T.fmt := by cases T <;> first | exact good_half | exact good_single | exact good_double
  rw [fmaNormalPackedBits hg s q k hlo hhi hexp]
  have hp : 2 ^ T.fmt.sb % 2 = 0 := by
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hg.sb_pos)
  have hs : 2 ^ (T.fmt.eb + T.fmt.sb) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ T.fmt.eb + T.fmt.sb by
      have := hg.sb_pos
      omega))
  have hsub : (q - 2^T.fmt.sb) % 2 = q % 2 := by
    have h : q - 2^T.fmt.sb + 2^T.fmt.sb = q := by omega
    have hc := congrArg (· % 2) h
    rw [Nat.add_mod, hp, Nat.add_zero, Nat.mod_mod] at hc
    exact hc
  cases s <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_mod, Nat.mul_mod,
      hp, hs, hsub, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.zero_mod, Nat.mod_mod,
      Int.natCast_eq_zero]

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Proofs.base.floatfuncs (roundAdjustedQuotient) in
private theorem fmaNormalWordRoundAdjusted (T : FTy) (s adjust : Bool)
    (parity n d : Nat) (k : Int)
    (hlo : 2^T.fmt.sb ≤ rq n d) (hhi : rq n d < 2^(T.fmt.sb+1))
    (hexp₀ : 0 ≤ k + T.fmt.bias + T.fmt.sb ∨ rq n d + 1 < 2^(T.fmt.sb+1))
    (hcarry : rq n d + 1 = 2^(T.fmt.sb+1) → k + 1 + T.fmt.bias + T.fmt.sb < T.fmt.emax)
    (hdown : n < rq n d*d → 2^T.fmt.sb < rq n d)
    (hexp : k + T.fmt.bias + T.fmt.sb < T.fmt.emax)
    (htest : adjust = true ↔ rq n d % 2 = parity) :
    let q := rq n d
    let x : FV T := Fl.packRounded s q k
    let step := if n < q*d then -1 else if q*d < n then 1 else 0
    let delta := if adjust then step else 0
    bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy x)
      (JuliaLean.base.int.lit T.uintTy delta)) =
      Fl.packRounded s (roundAdjustedQuotient parity n d) k := by
  let q := rq n d
  let x : FV T := Fl.packRounded s q k
  have up : bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy x)
      (JuliaLean.base.int.lit T.uintTy 1)) = Fl.packRounded s (q+1) k := by
    by_cases hb : q+1 = 2^(T.fmt.sb+1)
    · have h0 : 0 ≤ k + T.fmt.bias + T.fmt.sb := hexp₀.resolve_right (by change ¬q+1 < _; omega)
      let b := 2^T.fmt.sb
      have hp : 2^(T.fmt.sb+1) = 2*b := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
      have hc := (fmaNormalCarry T s k h0 (hcarry hb)).2
      change (Fl.packRounded s (2*b) k : FV T).toBits = (Fl.packRounded s (2*b-1) k : FV T).toBits+1 at hc
      have hq : q = 2*b-1 := by rw [hp] at hb; omega
      let w : FV T := Fl.packRounded s (q+1) k
      have hw : w.toBits = x.toBits+1 := by
        dsimp only [w, x]
        rw [hb, hp, hq]
        exact hc
      have hBits : w.toBits < 2^T.fmt.width := w.bits.isLt
      rw [fmaBitcastAdd, show (x.toBits : Int)+1 = (w.toBits : Int) by omega]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, approxOfBits]
    · exact (fmaNormalWordStep T s q k hlo (by change q+1 < _; omega) hexp).1
  change bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy x)
    (JuliaLean.base.int.lit T.uintTy
      (if adjust then
        if n < q*d then -1 else if q*d < n then 1 else 0 else 0))) = _
  change _ = Fl.packRounded s (if q%2 = parity then
    if n < q*d then q-1 else if q*d < n then q+1 else q else q) k
  by_cases he : q % 2 = parity
  · by_cases hl : n < q*d
    · have hlo' := hdown hl
      change 2^T.fmt.sb < q at hlo'
      have down := (fmaNormalWordStep T s (q-1) k (by omega) (by omega) hexp).2
      rw [show q-1+1 = q by omega] at down
      simpa only [if_pos (htest.mpr he), if_pos he, if_pos hl] using down
    · by_cases hg : q*d < n
      · simpa only [if_pos (htest.mpr he), if_pos he, if_neg hl, if_pos hg] using up
      · simp only [if_pos (htest.mpr he), if_pos he, if_neg hl, if_neg hg,
          fmaUnsignedAddZero, fmaBitcastRoundtrip, x]
  · simp only [if_neg (fun h => he (htest.mp h)), if_neg he, fmaUnsignedAddZero,
      fmaBitcastRoundtrip, x]

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
theorem fmaNormalWordRoundOdd (T : FTy) (s : Bool) (n d : Nat) (k : Int)
    (hlo : 2^T.fmt.sb < rq n d) (hhi : rq n d + 1 < 2^(T.fmt.sb+1))
    (hexp : k + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    let q := rq n d
    let x : FV T := Fl.packRounded s q k
    let step := if n < q*d then -1 else if q*d < n then 1 else 0
    let delta := if (bitcast_from_float T.uintTy x).val % 2 = 0 then step else 0
    bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy x)
      (JuliaLean.base.int.lit T.uintTy delta)) =
      Fl.packRounded s (JuliaLean.Proofs.base.floatfuncs.roundOddQuotient n d) k := by
  let q := rq n d
  let x : FV T := Fl.packRounded s q k
  have hp : (bitcast_from_float T.uintTy x).val % 2 = 0 ↔ q % 2 = 0 :=
    fmaNormalWordEven T s q k (by omega) (by omega) hexp
  have htest : decide ((bitcast_from_float T.uintTy x).val % 2 = 0) = true ↔ q % 2 = 0 := by
    rw [decide_eq_true_eq]
    exact hp
  simpa only [x, q, decide_eq_true_eq, JuliaLean.Proofs.base.floatfuncs.roundOddQuotient] using
    fmaNormalWordRoundAdjusted T s
    (decide ((bitcast_from_float T.uintTy x).val % 2 = 0)) 0 n d k (Nat.le_of_lt hlo)
      (by omega) (Or.inr hhi) (fun he => (Nat.ne_of_lt hhi he).elim) (fun _ => hlo) hexp htest

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound
  JuliaLean.Derived.Topic10.Group1.SmallExact JuliaLean.Proofs.base.floatfuncs in
theorem fmaBinadeWordRoundOdd (T : FTy) (s : Bool) (n d : Nat) (k : Int)
    (hd : 0 < d)
    (hlo : 2^T.fmt.sb*d ≤ n) (hhi : n < 2^(T.fmt.sb+1)*d)
    (hexp : 0 ≤ k + T.fmt.bias + T.fmt.sb)
    (hnext : k + 1 + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    let q := rq n d
    let x : FV T := Fl.packRounded s q k
    let step := if n < q*d then -1 else if q*d < n then 1 else 0
    let delta := if (bitcast_from_float T.uintTy x).val % 2 = 0 then step else 0
    bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy x)
      (JuliaLean.base.int.lit T.uintTy delta)) = Fl.packRounded s (roundOddQuotient n d) k := by
  let q := rq n d
  let b := 2^T.fmt.sb
  let x : FV T := Fl.packRounded s q k
  have hg : Good T.fmt := by cases T <;> first | exact good_half | exact good_single | exact good_double
  have hb : 0 < b := Nat.two_pow_pos _
  have hbpar : b%2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hg.sb_pos)
  have hpow : 2^(T.fmt.sb+1) = 2*b := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
  have hqlo : b ≤ q := rq_lower_bound n d b hd hlo
  have hqhi : q ≤ 2*b := rq_upper_bound n d (2*b) hd (by rw [← hpow]; exact hhi)
  have hcarry : (Fl.packRounded s (2*b) k : FV T) = Fl.packRounded s b (k+1) ∧
      (Fl.packRounded s (2*b) k : FV T).toBits =
        (Fl.packRounded s (2*b-1) k : FV T).toBits + 1 :=
    fmaNormalCarry T s k hexp hnext
  have hp : (bitcast_from_float T.uintTy x).val % 2 = 0 ↔ q%2 = 0 := by
    by_cases hc : q = 2*b
    · have hqeven : (2*b)%2 = 0 := by omega
      have h := fmaNormalWordEven T s b (k+1) (Nat.le_refl _) (by omega) hnext
      change (bitcast_from_float T.uintTy (Fl.packRounded s b (k+1) : FV T)).val % 2 = 0 ↔ b%2 = 0 at h
      simpa only [x, hc, hcarry.1, hqeven, hbpar] using h
    · exact fmaNormalWordEven T s q k hqlo (by omega) (by omega)
  have hinc (p : Nat) (hl : b ≤ p) (hu : p+1 ≤ 2*b) :
      (Fl.packRounded s (p+1) k : FV T).toBits = (Fl.packRounded s p k : FV T).toBits + 1 := by
    by_cases h : p+1 = 2*b
    · rw [h, show p = 2*b-1 by omega]
      exact hcarry.2
    · exact fmaNormalPackedStep hg s p k hl (by omega) (by omega)
  have hmove (v w : FV T) (a : Int) (h : (v.toBits : Int)+a = w.toBits) :
      bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy v)
        (JuliaLean.base.int.lit T.uintTy a)) = w := by
    have hbnd : w.toBits < 2^T.fmt.width := w.bits.isLt
    rw [fmaBitcastAdd, h, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, approxOfBits]
  change bitcast_to_float T (JuliaLean.base.int.add_int (bitcast_from_float T.uintTy x)
    (JuliaLean.base.int.lit T.uintTy (if (bitcast_from_float T.uintTy x).val % 2 = 0 then
      if n < q*d then -1 else if q*d < n then 1 else 0 else 0))) =
      Fl.packRounded s (if q%2 = 0 then
        if n < q*d then q-1 else if q*d < n then q+1 else q else q) k
  by_cases he : q%2 = 0
  · by_cases hdown : n < q*d
    · have hlt : b < q := by
        by_cases h : q = b
        · rw [h] at hdown
          have hbnd : b*d ≤ n := hlo
          omega
        · omega
      have h := hinc (q-1) (by omega) (by omega)
      rw [show q-1+1 = q by omega] at h
      simp only [if_pos (hp.mpr he), if_pos he, if_pos hdown]
      exact hmove x (Fl.packRounded s (q-1) k) (-1) (by dsimp only [x]; omega)
    · by_cases hup : q*d < n
      · have hlt : q < 2*b := by
          by_cases h : q = 2*b
          · rw [h, ← hpow] at hup
            omega
          · omega
        have h := hinc q hqlo (by omega)
        simp only [if_pos (hp.mpr he), if_pos he, if_neg hdown, if_pos hup]
        exact hmove x (Fl.packRounded s (q+1) k) 1 (by dsimp only [x]; omega)
      · simp only [if_pos (hp.mpr he), if_pos he, if_neg hdown, if_neg hup,
          fmaUnsignedAddZero, fmaBitcastRoundtrip, x]
  · simp only [if_neg (fun h => he (hp.mp h)), if_neg he, fmaUnsignedAddZero,
      fmaBitcastRoundtrip, x]

private theorem fmaAbsPositive (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    lt_float (zero_float T) (abs_float x) = !x.iszero := by
  have hn := approxFiniteNotNan hf
  have hm := (approxSplit x).2
  have hw := approxWidth T.fmt
  have ha : abs_float x = Fl.ofBits x.magnitude := by
    simp only [abs_float, jlAbsFloat, unaryFloat, hn, Bool.and_false,
      Bool.false_eq_true, ite_false, approxFinish]
  have hb : (abs_float x).toBits = x.magnitude := by
    rw [ha, approxBitsOfBits, Nat.mod_eq_of_lt (by omega)]
  have hs : (abs_float x).signbit = false := by
    unfold Fl.signbit
    rw [hb, decide_eq_false (by omega)]
  have hm' : (abs_float x).magnitude = x.magnitude := by
    change (abs_float x).toBits % 2 ^ (T.fmt.eb + T.fmt.sb) = x.magnitude
    rw [hb, Nat.mod_eq_of_lt hm]
  have hz : (abs_float x).iszero = x.iszero := by
    simp only [Fl.iszero, hm']
  have hn' : (abs_float x).isnan = false := by
    simp only [Fl.isnan, approxExponent, approxFraction, hm'] at hn ⊢
    exact hn
  have hbits : (Fl.zero false : FV T).toBits = 0 := by cases T <;> decide
  change Fl.lt (Fl.zero false : FV T) (abs_float x) = !x.iszero
  unfold Fl.lt
  simp only [(fmaZeroParts T false).1, (fmaZeroParts T false).2.2.2.1,
    (fmaZeroParts T false).2.2.2.2, hn', hz, hs, Bool.false_or, Bool.true_and,
    show (false != false) = false from rfl, Bool.false_eq_true, ite_false, hbits, hb]
  cases h : x.iszero
  · have hpos : 0 < x.magnitude := by
      have hne := beq_eq_false_iff_ne.mp (show (x.magnitude == 0) = false from h)
      omega
    simp only [Bool.false_eq_true, ite_false, Bool.not_false, decide_eq_true hpos]
  · rfl

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
private theorem fmaSmallRoundOddOfWord {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (ops : JuliaLean.base.floatfuncs.SmallFmaOps T) (a b c : FV T)
    (s : Bool) (n d : Nat) (k : Int) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let p := mul_float (ops.widen a) (ops.widen b)
    let res := add_float p (ops.widen c)
    let bb := sub_float res p
    let err := add_float (sub_float p (sub_float res bb)) (sub_float (ops.widen c) bb)
    let q := rq n d
    (let x : FV W := Fl.packRounded s q k
     let u := bitcast_from_float W.uintTy x
     let step : Int := if n < q*d then -1 else if q*d < n then 1 else 0
     bitcast_to_float W (JuliaLean.base.int.add_int u
       (JuliaLean.base.int.lit W.uintTy (if u.val % 2 = 0 then step else 0))) =
       Fl.packRounded s (JuliaLean.Proofs.base.floatfuncs.roundOddQuotient n d) k) →
    res = Fl.packRounded s q k → res.signbit = s →
    err.isfinite = true →
    (err.iszero = true ↔ n = q*d) →
    (err.iszero = false → (err.signbit = s ↔ q*d < n)) →
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops a b c =
      ops.narrow (Fl.packRounded s (JuliaLean.Proofs.base.floatfuncs.roundOddQuotient n d) k) := by
  dsimp only
  intro hword hres hrs hf hz hd
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let p := mul_float (ops.widen a) (ops.widen b)
  let res := add_float p (ops.widen c)
  let bb := sub_float res p
  let err := add_float (sub_float p (sub_float res bb)) (sub_float (ops.widen c) bb)
  let q := rq n d
  let u := bitcast_from_float W.uintTy res
  let step : Int := if n < q*d then -1 else if q*d < n then 1 else 0
  let one := JuliaLean.base.int.lit W.uintTy 1
  let delta := if lt_float (zero_float W) (abs_float err) && decide (u.val % 2 = 0) then
      if signbit_float err = signbit_float res then one else JuliaLean.base.int.neg_int one
    else JuliaLean.base.int.lit W.uintTy 0
  have hdelta : delta = JuliaLean.base.int.lit W.uintTy
      (if u.val % 2 = 0 then step else 0) := by
    have hneg : JuliaLean.base.int.neg_int one = JuliaLean.base.int.lit W.uintTy (-1) := by
      cases hT with
      | inl h => subst T; decide
      | inr h => subst T; decide
    unfold delta
    rw [fmaAbsPositive W err hf, JuliaLean.Proofs.base.float.signbit_float_eq,
      JuliaLean.Proofs.base.float.signbit_float_eq, show res.signbit = s from hrs]
    by_cases he : u.val % 2 = 0
    · cases h : err.iszero
      · have h' := hd h
        by_cases hu : q*d < n
        · have hn : ¬n < q*d := by omega
          have hsign : err.signbit = s := h'.mpr hu
          simp only [h, Bool.not_false, decide_eq_true he, Bool.and_self, ite_true,
            if_pos he, if_pos hsign, step, if_neg hn, if_pos hu, one]
        · have hl : n < q*d := by
            have hne : n ≠ q*d := fun heq => by
              have := hz.mpr heq
              exact Bool.noConfusion (h.symm.trans this)
            omega
          have hsign : err.signbit ≠ s := fun hs => hu (h'.mp hs)
          simp only [h, Bool.not_false, decide_eq_true he, Bool.and_self, ite_true,
            if_pos he, if_neg hsign, step, if_pos hl, hneg]
      · have heq : n = q*d := hz.mp h
        have hl : ¬n < q*d := by omega
        have hu : ¬q*d < n := by omega
        simp only [h, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
          if_pos he, step, if_neg hl, if_neg hu]
    · simp only [decide_eq_false he, Bool.and_false, Bool.false_eq_true, ite_false, if_neg he]
  change ops.narrow (bitcast_to_float W (JuliaLean.base.int.add_int u delta)) = _
  apply congrArg ops.narrow
  rw [hdelta]
  unfold u
  rw [show res = Fl.packRounded s q k from hres]
  exact hword

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
theorem fmaSmallNormalRoundOdd {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (ops : JuliaLean.base.floatfuncs.SmallFmaOps T) (a b c : FV T)
    (s : Bool) (n d : Nat) (k : Int) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let p := mul_float (ops.widen a) (ops.widen b)
    let res := add_float p (ops.widen c)
    let bb := sub_float res p
    let err := add_float (sub_float p (sub_float res bb)) (sub_float (ops.widen c) bb)
    let q := rq n d
    2^W.fmt.sb < q → q+1 < 2^(W.fmt.sb+1) →
    k + W.fmt.bias + W.fmt.sb < W.fmt.emax →
    res = Fl.packRounded s q k → res.signbit = s →
    err.isfinite = true →
    (err.iszero = true ↔ n = q*d) →
    (err.iszero = false → (err.signbit = s ↔ q*d < n)) →
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops a b c =
      ops.narrow (Fl.packRounded s (JuliaLean.Proofs.base.floatfuncs.roundOddQuotient n d) k) := by
  dsimp only
  intro hlo hhi hexp
  exact fmaSmallRoundOddOfWord hT ops a b c s n d k
    (fmaNormalWordRoundOdd _ s n d k hlo hhi hexp)

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open
  JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound
  JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaRoundRatOnCoarseGrid (f : Fmt) (s : Bool) (n d : Nat) (k : Int)
    (lost : Nat) (hn : 0 < n) (hd : 0 < d) :
    let a := n * 2^k.toNat
    let b := d * 2^(-k).toNat
    let e := Fl.floorLog2Rat a b
    e < (f.emax : Int) - f.bias →
    -((f.bias : Int) + f.sb) - 1 ≤ e →
    max (e - f.sb) (1 - (f.bias : Int) - f.sb) = k + (lost : Int) →
    (Fl.roundRat (signed s a) b s : Fl f) =
      Fl.packRounded s (rq n (d * 2^lost)) (k + (lost : Int)) := by
  dsimp only
  intro hhi hlo hk
  let a := n * 2^k.toNat
  let b := d * 2^(-k).toNat
  let K := k + (lost : Int)
  have ha : 0 < a := Nat.mul_pos hn (Nat.two_pow_pos _)
  have hb : 0 < b := Nat.mul_pos hd (Nat.two_pow_pos _)
  have hN : signed s a ≠ 0 := by
    intro h
    have h' := signed_natAbs s a
    rw [h, Int.natAbs_zero] at h'
    omega
  change (Fl.roundRat (signed s a) b s : Fl f) = _
  have hk' : max (Fl.floorLog2Rat a b - f.sb) (1 - (f.bias : Int) - f.sb) = K := hk
  unfold Fl.roundRat
  simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hb), beq_eq_false_iff_ne.mpr hN,
    Bool.false_eq_true, ite_false, signed_negative s a ha,
    JuliaLean.Derived.Topic10.Group1.SmallExact.signed_natAbs,
    if_neg (show ¬ (f.emax : Int) - f.bias ≤ Fl.floorLog2Rat a b by exact Int.not_le.mpr hhi),
    if_neg (show ¬ Fl.floorLog2Rat a b < -((f.bias : Int) + f.sb) - 1 by exact Int.not_lt.mpr hlo), hk']
  have he : k.toNat + (-K).toNat + lost = (-k).toNat + K.toNat := by
    have h₁ := Int.toNat_sub_toNat_neg k
    have h₂ := Int.toNat_sub_toNat_neg K
    dsimp only [K] at h₂
    omega
  congr 1
  by_cases hK : K ≥ 0
  · have hK0 : (-K).toNat = 0 := by omega
    simp only [if_pos hK, Prod.fst, Prod.snd]
    change rq a (b * 2^K.toNat) = _
    have h := rq_scale n (d*2^lost) (2^k.toNat) (Nat.mul_pos hd (Nat.two_pow_pos _))
      (Nat.two_pow_pos _)
    have hden : b * 2^K.toNat = d*2^lost*2^k.toNat := by
      unfold b
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
        show (-k).toNat + K.toNat = lost + k.toNat by omega]
    rw [hden]
    exact h
  · have hK0 : K.toNat = 0 := by omega
    simp only [if_neg hK, Prod.fst, Prod.snd]
    change rq (a * 2^(-K).toNat) b = _
    have h := rq_scale n (d*2^lost) (2^(k.toNat+(-K).toNat))
      (Nat.mul_pos hd (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    have hden : b = d*2^lost*2^(k.toNat+(-K).toNat) := by
      unfold b
      rw [Nat.mul_assoc, ← Nat.pow_add,
        show (-k).toNat = lost + (k.toNat + (-K).toNat) by omega]
    rw [hden]
    simpa only [a, Nat.mul_assoc, ← Nat.pow_add] using h

open JuliaLean.Proofs.RemainingGaps.DecodedPacking
  JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaNormalPackedRat {g : Fmt} (s : Bool) (q : Nat) (k : Int)
    (hqlo : 2^g.sb ≤ q) (hqhi : q < 2^(g.sb+1))
    (hklo : 0 < k + (g.bias : Int) + g.sb) (hkhi : k + g.bias + g.sb < g.emax) :
    let r : Fl g := Fl.packRounded s q k
    r.isfinite = true ∧ r.signbit = s ∧
      r.toRat = (signed s (q*2^k.toNat), 2^(-k).toNat) := by
  let E : Int := k + g.bias + g.sb
  let r : Fl g := Fl.packRounded s q k
  have hp := normal_bits_decode (f := g) s q E.toNat hqlo hqhi (by omega) (by omega)
  have hbits : r = Fl.ofBits ((if s then 2^(g.eb+g.sb) else 0) +
      E.toNat*2^g.sb + (q-2^g.sb)) := by
    change (Fl.packRounded s q k : Fl g) = _
    rw [packRounded_normal s q k hqlo hqhi hkhi]
    unfold pack JuliaLean.Derived.Topic10.Group1.floatCheckFlPack
    rw [Nat.add_assoc]
  have hr : r.isfinite = true ∧ r.signbit = s ∧ r.toRat = dyadicPair s q k := by
    have he : (E.toNat : Int) - g.bias - g.sb = k := by dsimp only [E] at *; omega
    simpa only [hbits, he] using hp
  refine ⟨hr.1, hr.2.1, ?_⟩
  rw [hr.2.2]
  by_cases h : 0 ≤ k
  · have hneg : (-k).toNat = 0 := by omega
    simp only [dyadicPair, h, ite_true, hneg, Nat.pow_zero,
      show signedMantissa s q = signed s q from rfl, signed_mul]
  · have hpos : k.toNat = 0 := by omega
    simp only [dyadicPair, h, ite_false, hpos, Nat.pow_zero, Nat.mul_one]
    rfl

open JuliaLean.Proofs.RemainingGaps.DecodedPacking
  JuliaLean.Derived.Topic10.Group1.SmallExact JuliaLean.Proofs.base.floatfuncs in
theorem fmaNarrowAdjustedGrid {f g : Fmt} (hg : Good g) (hne : (f == g) = false)
    (s : Bool) (n d : Nat) (k : Int) (lost : Nat)
    (hn : 0 < n) (hd : 0 < d) (hl : 0 < lost) :
    let q := roundAdjustedQuotient (if lost = 1 then 1 else 0) n d
    let exactExp := Fl.floorLog2Rat (n*2^k.toNat) (d*2^(-k).toNat)
    let adjustedExp := Fl.floorLog2Rat (q*2^k.toNat) (2^(-k).toNat)
    2^g.sb ≤ q → q < 2^(g.sb+1) →
    0 < k + (g.bias : Int) + g.sb → k + g.bias + g.sb < g.emax →
    exactExp < (f.emax : Int) - f.bias →
    -((f.bias : Int) + f.sb) - 1 ≤ exactExp →
    max (exactExp - f.sb) (1 - (f.bias : Int) - f.sb) = k + (lost : Int) →
    adjustedExp < (f.emax : Int) - f.bias →
    -((f.bias : Int) + f.sb) - 1 ≤ adjustedExp →
    max (adjustedExp - f.sb) (1 - (f.bias : Int) - f.sb) = k + (lost : Int) →
    (Fl.convert (Fl.packRounded s q k : Fl g) : Fl f) =
      Fl.roundRat (signed s (n*2^k.toNat)) (d*2^(-k).toNat) s := by
  dsimp only
  intro hqlo hqhi hklo hkhi hehi helo hek hahi halo hak
  let q := roundAdjustedQuotient (if lost = 1 then 1 else 0) n d
  have hre := fmaNormalPackedRat s q k hqlo hqhi hklo hkhi
  let r : Fl g := Fl.packRounded s q k
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hqlo
  have hr : r.isfinite = true ∧ r.signbit = s ∧
      r.toRat = (signed s (q*2^k.toNat), 2^(-k).toNat) := hre
  have hround₁ := fmaRoundRatOnCoarseGrid f s q 1 k lost hq (by decide)
  have hround₂ := fmaRoundRatOnCoarseGrid f s n d k lost hn hd
  obtain ⟨hrn, hri⟩ := JuliaLean.Derived.Topic10.Group1.floatCheckFlFiniteClasses g r hr.1
  change (Fl.convert r : Fl f) = _
  simp only [Fl.convert, hne, hrn, hri, Bool.false_eq_true, ite_false, hr.2.1, hr.2.2, Prod.fst, Prod.snd]
  rw [show (Fl.roundRat (signed s (q*2^k.toNat)) (2^(-k).toNat) s : Fl f) =
      Fl.packRounded s (JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits.rq q (2^lost))
        (k + (lost : Int)) by
    simp only [Nat.one_mul] at hround₁
    exact hround₁ hahi halo hak]
  rw [hround₂ hehi helo hek, roundAdjustedQuotient_lostBits n d lost hd hl]

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_gt_iff) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient roundAdjustedQuotient roundOddQuotient_nearest) in
theorem fmaRoundOneStepOffMidpoints (n d t u : Nat) (hd : 0 < d) (ht : 0 < t)
    (htEven : t%2 = 0) :
    let q := rq n d
    q%2 = 0 → u ≤ q+1 → q ≤ u+1 →
    (∀ k, q ≠ (2*k+1)*t) →
    rq u (2*t) = rq n (d*(2*t)) := by
  dsimp only
  intro hqEven hu₁ hu₂ hoff
  let q := rq n d
  let v := roundOddQuotient n d
  have hv : v ≤ q+1 ∧ q ≤ v+1 := by
    change (if q%2 = 0 then if n < q*d then q-1 else if q*d < n then q+1 else q else q) ≤ q+1 ∧
      q ≤ (if q%2 = 0 then if n < q*d then q-1 else if q*d < n then q+1 else q else q)+1
    split <;> try omega
    split <;> try omega
    split <;> omega
  rw [← roundOddQuotient_nearest n d t hd ht htEven]
  change rq u (2*t) = rq v (2*t)
  have compare (k : Nat) : k < rq u (2*t) ↔ k < rq v (2*t) := by
    have hg : 0 < 2*t := Nat.mul_pos (by decide) ht
    rw [rq_gt_iff _ _ _ hg, rq_gt_iff _ _ _ hg]
    let m := (2*k+1)*t
    have hm : m%2 = 0 := by
      dsimp only [m]
      rw [Nat.mul_mod, htEven, Nat.mul_zero, Nat.zero_mod]
    have htwo : (2*k+1)*(2*t) = 2*m := by dsimp only [m]; ac_rfl
    rw [htwo]
    have hneq : q ≠ m := hoff k
    change q%2 = 0 at hqEven
    change u ≤ q+1 at hu₁
    change q ≤ u+1 at hu₂
    obtain ⟨hv₁, hv₂⟩ := hv
    omega
  have h₁ := compare (rq u (2*t))
  have h₂ := compare (rq v (2*t))
  omega

private def fmaNarrowGridBits (f g : Fmt) (k : Int) : Nat :=
  (max (k+(g.sb : Int)-f.sb) (1-(f.bias : Int)-f.sb)-k).toNat

private theorem fmaNarrowGridBits_gt_one {f g : Fmt} (k : Int) (hprec : f.sb+1 < g.sb) :
    1 < fmaNarrowGridBits f g k := by
  unfold fmaNarrowGridBits
  have h := Int.le_max_left (k+(g.sb : Int)-f.sb) (1-(f.bias : Int)-f.sb)
  omega

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact JuliaLean.Proofs.base.floatfuncs
  JuliaLean.Proofs.RemainingGaps.RoundTrip JuliaLean.Proofs.RemainingGaps.RationalScale in
private theorem fmaNarrowAgreesOnGrid {f g : Fmt} (hg : Good g) (hne : (f == g) = false)
    (s : Bool) (n d q : Nat) (k : Int)
    (hd : 0 < d) (hprec : f.sb + 1 < g.sb)
    (hnlo : 2^g.sb*d ≤ n) (hnhi : n < 2^(g.sb+1)*d)
    (hglo : 1 ≤ k + g.sb + (g.bias : Int)) (hghi : k + g.sb + g.bias < g.emax)
    (hqlo : 2^g.sb ≤ q) (hqhi : q < 2^(g.sb+1))
    (hagree : let j := fmaNarrowGridBits f g k; rq q (2^j) = rq n (d*2^j)) :
    (Fl.convert (Fl.packRounded s q k : Fl g) : Fl f) =
      Fl.roundRat (signed s (n*2^k.toNat)) (d*2^(-k).toNat) s := by
  have hp : 0 < 2^g.sb := Nat.two_pow_pos _
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos hp hd) hnlo
  have hexact : Fl.floorLog2Rat (n*2^k.toNat) (d*2^(-k).toNat) = k + g.sb := by
    let a := n*2^k.toNat
    let b := d*2^(-k).toNat
    have ha : 0 < a := Nat.mul_pos hn (Nat.two_pow_pos _)
    have hb : 0 < b := Nat.mul_pos hd (Nat.two_pow_pos _)
    have hlow := exponent_ge_of_scaled a b g.sb k hb (by
      simpa only [a, b, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_right (2^k.toNat * 2^(-k).toNat) hnlo)
    have hhigh : Fl.floorLog2Rat a b < k + (g.sb+1 : Nat) := by
      apply Classical.byContradiction
      intro hh
      have he := scaled_numerator_ge a b (g.sb+1) k ha hb (Int.not_lt.mp hh)
      have he' : (2^(g.sb+1)*d) * (2^k.toNat * 2^(-k).toNat) ≤
          n * (2^k.toNat * 2^(-k).toNat) := by
        simpa only [a, b, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using he
      have := Nat.le_of_mul_le_mul_right he' (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
      omega
    change Fl.floorLog2Rat a b = _
    omega
  have hadjusted : Fl.floorLog2Rat (q*2^k.toNat) (2^(-k).toNat) = k + g.sb := by
    have hlo := dyadic_exponent_ge q g.sb k hqlo
    have hhi := dyadic_exponent_lt q (g.sb+1) k (Nat.lt_of_lt_of_le hp hqlo) hqhi
    omega
  let e : Int := k + g.sb
  let j := fmaNarrowGridBits f g k
  have hj := fmaNarrowGridBits_gt_one k hprec
  have hscale : max (e - f.sb) (1 - (f.bias : Int) - f.sb) = k + (j : Int) := by
    dsimp only [e, j, fmaNarrowGridBits]
    omega
  let r : Fl g := Fl.packRounded s q k
  have hr : r.isfinite = true ∧ r.signbit = s ∧
      r.toRat = (signed s (q*2^k.toNat), 2^(-k).toNat) :=
    fmaNormalPackedRat s q k hqlo hqhi (by omega) (by omega)
  have hroundAtExp (m b : Nat) (hm : 0 < m) (hb : 0 < b)
      (he : Fl.floorLog2Rat (m*2^k.toNat) (b*2^(-k).toNat) = e) :
      (e ≥ (f.emax : Int) - f.bias ∨ e < -((f.bias : Int)+f.sb)-1) →
      (Fl.roundRat (signed s (m*2^k.toNat)) (b*2^(-k).toNat) s : Fl f) =
        if e ≥ (f.emax : Int) - f.bias then Fl.inf s else Fl.zero s := by
    intro hout
    have ha := Nat.mul_pos hm (Nat.two_pow_pos k.toNat)
    have hd' := Nat.mul_pos hb (Nat.two_pow_pos (-k).toNat)
    have hnon : signed s (m*2^k.toNat) ≠ 0 := by
      intro hz
      have h := signed_natAbs s (m*2^k.toNat)
      rw [hz, Int.natAbs_zero] at h
      omega
    rcases hout with hi | lo
    · simp only [Fl.roundRat, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hd'), beq_eq_false_iff_ne.mpr hnon,
        Bool.false_eq_true, ite_false, signed_natAbs, signed_negative s _ ha, he, if_pos hi]
    · by_cases hi : e ≥ (f.emax : Int) - f.bias
      · simp only [Fl.roundRat, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hd'), beq_eq_false_iff_ne.mpr hnon,
          Bool.false_eq_true, ite_false, signed_natAbs, signed_negative s _ ha, he, if_pos hi]
      · simp only [Fl.roundRat, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hd'), beq_eq_false_iff_ne.mpr hnon,
          Bool.false_eq_true, ite_false, signed_natAbs, signed_negative s _ ha, he, if_neg hi, if_pos lo]
  by_cases hout : e ≥ (f.emax : Int) - f.bias ∨ e < -((f.bias : Int)+f.sb)-1
  · obtain ⟨hrn, hri⟩ := JuliaLean.Derived.Topic10.Group1.floatCheckFlFiniteClasses g r hr.1
    have ha := hroundAtExp q 1 (Nat.lt_of_lt_of_le hp hqlo) (by decide)
      (by simpa only [Nat.one_mul] using hadjusted) hout
    have hb := hroundAtExp n d hn hd hexact hout
    change (Fl.convert r : Fl f) = _
    simp only [Fl.convert, hne, hrn, hri, Bool.false_eq_true, ite_false, hr.2.1, hr.2.2, Prod.fst, Prod.snd]
    simp only [Nat.one_mul] at ha
    exact ha.trans hb.symm
  · obtain ⟨hrn, hri⟩ := JuliaLean.Derived.Topic10.Group1.floatCheckFlFiniteClasses g r hr.1
    change (Fl.convert r : Fl f) = _
    simp only [Fl.convert, hne, hrn, hri, Bool.false_eq_true, ite_false, hr.2.1, hr.2.2, Prod.fst, Prod.snd]
    have hq := fmaRoundRatOnCoarseGrid f s q 1 k j (Nat.lt_of_lt_of_le hp hqlo) (by decide)
    have hq' := hq (by simpa only [Nat.one_mul, hadjusted] using
      (show e < (f.emax : Int) - f.bias by omega))
      (by simpa only [Nat.one_mul, hadjusted] using
        (show -((f.bias : Int)+f.sb)-1 ≤ e by omega))
      (by simpa only [Nat.one_mul, hadjusted] using hscale)
    simp only [Nat.one_mul] at hq'
    rw [hq', fmaRoundRatOnCoarseGrid f s n d k j hn hd
      (by rw [hexact]; omega) (by rw [hexact]; omega) (by rw [hexact]; exact hscale),
      hagree]

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact JuliaLean.Proofs.base.floatfuncs in
theorem fmaNarrowOddBinade {f g : Fmt} (hg : Good g) (hne : (f == g) = false)
    (s : Bool) (n d : Nat) (k : Int)
    (hd : 0 < d) (hprec : f.sb + 1 < g.sb)
    (hnlo : 2^g.sb*d ≤ n) (hnhi : n < 2^(g.sb+1)*d)
    (hglo : 1 ≤ k + g.sb + (g.bias : Int)) (hghi : k + g.sb + g.bias < g.emax) :
    (Fl.convert (Fl.packRounded s (roundOddQuotient n d) k : Fl g) : Fl f) =
      Fl.roundRat (signed s (n*2^k.toNat)) (d*2^(-k).toNat) s := by
  have hpar (b : Nat) (hb : 1 ≤ b) : 2^b % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hb)
  have hl := (roundAdjusted_preservesCut 0 n d (2^g.sb) hd (hpar _ hg.sb_pos)).2
  have hh := (roundAdjusted_preservesCut 0 n d (2^(g.sb+1)) hd (hpar _ (by omega))).2
  have hqlo : 2^g.sb ≤ roundOddQuotient n d := Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge hnlo (hl.mp h))
  have hqhi : roundOddQuotient n d < 2^(g.sb+1) := hh.mpr hnhi
  apply fmaNarrowAgreesOnGrid hg hne s n d _ k hd hprec hnlo hnhi hglo hghi hqlo hqhi
  let j := fmaNarrowGridBits f g k
  change rq (roundOddQuotient n d) (2^j) = rq n (d*2^j)
  have hj : 1 < j := fmaNarrowGridBits_gt_one k hprec
  simpa only [if_neg (show j ≠ 1 by omega), roundOddQuotient] using
    roundAdjustedQuotient_lostBits n d j hd (by omega)

open JuliaLean.Derived.Topic10.Group1.SmallExact JuliaLean.Proofs.base.floatfuncs in
theorem fmaNarrowOddNormalBinade {f g : Fmt} (hg : Good g) (hne : (f == g) = false)
    (s : Bool) (n d : Nat) (k : Int)
    (hd : 0 < d) (hprec : f.sb + 1 < g.sb)
    (hnlo : 2^g.sb*d ≤ n) (hnhi : n < 2^(g.sb+1)*d)
    (hglo : 1 ≤ k + g.sb + (g.bias : Int)) (hghi : k + g.sb + g.bias < g.emax)
    (_hflo : 1 ≤ k + g.sb + (f.bias : Int)) (_hfhi : k + g.sb + f.bias < f.emax) :
    (Fl.convert (Fl.packRounded s (roundOddQuotient n d) k : Fl g) : Fl f) =
      Fl.roundRat (signed s (n*2^k.toNat)) (d*2^(-k).toNat) s :=
  fmaNarrowOddBinade hg hne s n d k hd hprec hnlo hnhi hglo hghi

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaSmallBinade {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (a b c : FV T) (s : Bool) (n d : Nat) (k : Int) (hd : 0 < d) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let p := mul_float (ops.widen a) (ops.widen b)
    let res := add_float p (ops.widen c)
    let bb := sub_float res p
    let err := add_float (sub_float p (sub_float res bb)) (sub_float (ops.widen c) bb)
    let q := rq n d
    2^W.fmt.sb*d ≤ n → n < 2^(W.fmt.sb+1)*d →
    0 < k + W.fmt.bias + W.fmt.sb → k + 1 + W.fmt.bias + W.fmt.sb < W.fmt.emax →
    res = Fl.packRounded s q k → res.signbit = s → err.isfinite = true →
    (err.iszero = true ↔ n = q*d) →
    (err.iszero = false → (err.signbit = s ↔ q*d < n)) →
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops a b c =
      Fl.roundRat (signed s (n*2^k.toNat)) (d*2^(-k).toNat) s := by
  dsimp only
  intro hlo hhi hwlo hwhi hr hrs hf hz hsign
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  change 0 < k + W.fmt.bias + W.fmt.sb at hwlo
  change k + 1 + W.fmt.bias + W.fmt.sb < W.fmt.emax at hwhi
  rw [fmaSmallRoundOddOfWord hT ops a b c s n d k
    (fmaBinadeWordRoundOdd W s n d k hd hlo hhi (by omega) hwhi) hr hrs hf hz hsign]
  change convertFloat T _ = _
  rw [fmaConvertFloatEq]
  have hg : Good W.fmt := by
    rcases hT with rfl | rfl
    · exact good_single
    · exact good_double
  have hne : (T.fmt == W.fmt) = false := by rcases hT with rfl | rfl <;> decide
  have hp : T.fmt.sb + 1 < W.fmt.sb := by rcases hT with rfl | rfl <;> decide
  exact fmaNarrowOddBinade hg hne s n d k hd hp hlo hhi (by omega) (by omega)

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallBinadeOffMidpoints {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (s : Bool) (n d : Nat) (k : Int) (hd : 0 < d) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let q := rq n d
    let res := add_float (mul_float (ops.widen x) (ops.widen y)) (ops.widen z)
    let j := fmaNarrowGridBits T.fmt W.fmt k
    2^W.fmt.sb*d ≤ n → n < 2^(W.fmt.sb+1)*d →
    0 < k + W.fmt.bias + W.fmt.sb → k + W.fmt.bias + W.fmt.sb < W.fmt.emax →
    2^W.fmt.sb < q → q+1 < 2^(W.fmt.sb+1) →
    res = Fl.packRounded s q k → q%2 = 0 →
    (∀ i, q ≠ (2*i+1)*2^(j-1)) →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat (signed s (n*2^k.toNat)) (d*2^(-k).toNat) s := by
  dsimp only
  intro hnlo hnhi hklo hkhi hqlo hqhi hr he hoff
  let W := smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let q := rq n d
  let j := fmaNarrowGridBits T.fmt W.fmt k
  change 0 < k + W.fmt.bias + W.fmt.sb at hklo
  change k + W.fmt.bias + W.fmt.sb < W.fmt.emax at hkhi
  change 2^W.fmt.sb < q at hqlo
  change q+1 < 2^(W.fmt.sb+1) at hqhi
  have hg : Good W.fmt := by
    rcases hT with rfl | rfl
    · exact good_single
    · exact good_double
  have hne : (T.fmt == W.fmt) = false := by rcases hT with rfl | rfl <;> decide
  have hprec : T.fmt.sb+1 < W.fmt.sb := by rcases hT with rfl | rfl <;> decide
  have hj : 1 < j := fmaNarrowGridBits_gt_one k hprec
  have half : 2*2^(j-1) = 2^j := by
    rw [← Nat.pow_succ', show (j-1).succ = j by omega]
  have heven : 2^(j-1) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ j-1 by omega))
  have narrow (u : Nat) (hu₁ : u ≤ q+1) (hu₂ : q ≤ u+1) :
      ops.narrow (Fl.packRounded s u k) =
        Fl.roundRat (signed s (n*2^k.toNat)) (d*2^(-k).toNat) s := by
    change convertFloat T _ = _
    rw [fmaConvertFloatEq]
    apply fmaNarrowAgreesOnGrid hg hne s n d u k hd hprec hnlo hnhi (by omega) (by omega)
      (by omega) (by omega)
    change rq u (2^j) = rq n (d*2^j)
    simpa only [half] using fmaRoundOneStepOffMidpoints n d (2^(j-1)) u hd
      (Nat.two_pow_pos _) heven he hu₁ hu₂ hoff
  have down := (fmaNormalWordStep W s (q-1) k (by omega) (by omega) hkhi).2
  rw [show q-1+1 = q by omega] at down
  have up := (fmaNormalWordStep W s q k (by omega) hqhi hkhi).1
  have hneg : JuliaLean.base.int.neg_int (JuliaLean.base.int.lit W.uintTy 1) =
      JuliaLean.base.int.lit W.uintTy (-1) := by rcases hT with rfl | rfl <;> decide
  unfold fmaEmulatedSmall
  dsimp only [Id.run]
  split
  · split
    · rw [hr, up]
      exact narrow (q+1) (by omega) (by omega)
    · rw [hneg, hr, down]
      exact narrow (q-1) (by omega) (by omega)
  · rw [fmaUnsignedAddZero, fmaBitcastRoundtrip, hr]
    exact narrow q (by omega) (by omega)

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1 in
open JuliaLean.Derived.Topic10.Group1.SmallExact JuliaLean.Proofs.RemainingGaps.RationalScale
  JuliaLean.Proofs.RemainingGaps.RoundTrip in
theorem fmaSmallWideSumBinade {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let p := mul_float (ops.widen x) (ops.widen y)
    let res := add_float p (ops.widen z)
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → ∃ s n d k, 0 < d ∧ 2^W.fmt.sb*d ≤ n ∧ n < 2^(W.fmt.sb+1)*d ∧
      0 < k + (W.fmt.bias : Int) + W.fmt.sb ∧ k + 1 + W.fmt.bias + W.fmt.sb < W.fmt.emax ∧
      res = Fl.packRounded s (rq n d) k ∧ res.signbit = s ∧ res.isfinite = true ∧
      (∃ c : Nat, 0 < c ∧ signed s (n*2^k.toNat) = S * (c : Int) ∧
        d*2^(-k).toNat = D*c) ∧
      (Fl.roundRat (signed s (n*2^k.toNat)) (d*2^(-k).toNat) s : FV T) =
        Fl.roundRat S D false := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let p : FV W := mul_float (ops.widen x) (ops.widen y)
  let res : FV W := add_float p (ops.widen z)
  let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
    z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
  let D := x.toRat.2*y.toRat.2*z.toRat.2
  dsimp only
  intro hS
  change S ≠ 0 at hS
  let e := Fl.floorLog2Rat S.natAbs D
  let k : Int := e - W.fmt.sb
  let n := S.natAbs * 2^(-k).toNat
  let d := D * 2^k.toNat
  let s := decide (S < 0)
  have hD : 0 < D := Nat.mul_pos
    (Nat.mul_pos (approxDenominator x hx) (approxDenominator y hy)) (approxDenominator z hz)
  have hn : 0 < S.natAbs := by omega
  have hd := Nat.mul_pos hD (Nat.two_pow_pos k.toNat)
  have hlo : 2^W.fmt.sb*d ≤ n := by
    simpa only [n, d, Nat.mul_comm] using
      scaled_numerator_ge S.natAbs D W.fmt.sb k hn hD (by dsimp only [k, e]; omega)
  have hhi : n < 2^(W.fmt.sb+1)*d := by
    simpa only [n, d, Nat.mul_comm] using
      scaled_numerator_lt S.natAbs D W.fmt.sb k hD (by dsimp only [k, e]; omega)
  have hb := fmaSmallSumExponent T x y z hx hy hz hS
  change -(3*(T.fmt.bias+T.fmt.sb) : Nat) - (1 : Int) ≤ e ∧
    e ≤ (2*T.fmt.emax+1 : Nat) at hb
  have hwlo : 0 < e + (W.fmt.bias : Int) := by
    rcases hT with rfl | rfl
    · change -(75 : Int) - 1 ≤ e ∧ e ≤ 63 at hb
      change 0 < e + 127
      omega
    · change -(450 : Int) - 1 ≤ e ∧ e ≤ 511 at hb
      change 0 < e + 1023
      omega
  have hwhi : e + 1 + W.fmt.bias < W.fmt.emax := by
    rcases hT with rfl | rfl
    · change -(75 : Int) - 1 ≤ e ∧ e ≤ 63 at hb
      change e + 1 + 127 < 255
      omega
    · change -(450 : Int) - 1 ≤ e ∧ e ≤ 511 at hb
      change e + 1 + 1023 < 2047
      omega
  have hres : res = Fl.roundRat S D false :=
    (fmaSmallWideSum T hT x y z hx hy hz).trans
      (floatCheckFlRoundRatZeroSign W.fmt S D _ _ hS)
  have hscale : max (e - W.fmt.sb) (1 - (W.fmt.bias : Int) - W.fmt.sb) = k := by
    rw [Int.max_def]
    dsimp only [k]
    split <;> omega
  have hpack : res = Fl.packRounded s (rq n d) k := by
    rw [hres, Fl.roundRat]
    have hn0 : (S == 0) = false := beq_eq_false_iff_ne.mpr hS
    have hd0 : (D == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hemax : ¬ e ≥ (W.fmt.emax : Int) - W.fmt.bias := by omega
    have hemin : ¬ e < -((W.fmt.bias : Int) + W.fmt.sb) - 1 := by
      have : 0 ≤ (W.fmt.sb : Int) := Int.natCast_nonneg _
      omega
    simp only [hd0, hn0, Bool.false_eq_true, ite_false,
      show Fl.floorLog2Rat S.natAbs D = e from rfl, hemax, hemin, hscale]
    by_cases hk : 0 ≤ k
    · have hneg : (-k).toNat = 0 := by omega
      simp only [hk, ite_true, s, n, d, hneg, Nat.pow_zero, Nat.mul_one, rq, Fl.roundQuotient]
    · have hpos : k.toNat = 0 := by omega
      simp only [hk, ite_false, s, n, d, hpos, Nat.pow_zero, Nat.mul_one, rq, Fl.roundQuotient]
  have hsign : res.signbit = s := by
    rw [hres]
    exact (floatCheckFlRoundRatNonzeroClass W.fmt
      (by rcases hT with rfl | rfl <;> decide) S D false hS (by omega)).1
  have hklo : 0 < k + (W.fmt.bias : Int) + W.fmt.sb := by dsimp only [k]; omega
  have hkhi : k + 1 + (W.fmt.bias : Int) + W.fmt.sb < W.fmt.emax := by dsimp only [k]; omega
  have hfinite : res.isfinite = true := by
    rw [hres]
    exact (floatCheckFlRoundRatNormal W.fmt S D false hS (by omega) (by omega) (by omega)).1
  refine ⟨s, n, d, k, hd, hlo, hhi, hklo, hkhi, hpack, hsign, hfinite, ?_⟩
  have hsg : signed s S.natAbs = S := (signed_abs S).symm
  let c := 2^k.toNat * 2^(-k).toNat
  have hn' : n*2^k.toNat = S.natAbs*c := by dsimp only [n, c]; ac_rfl
  have hd' : d*2^(-k).toNat = D*c := by dsimp only [d, c]; ac_rfl
  have hc : 0 < c := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hn'' : signed s (n*2^k.toNat) = S * (c : Int) := by
    rw [hn', ← signed_mul, hsg]
  refine ⟨⟨c, hc, hn'', hd'⟩, ?_⟩
  change (Fl.roundRat (signed s (n*2^k.toNat)) (d*2^(-k).toNat) s : FV T) =
    Fl.roundRat S D false
  rw [hn'', hd']
  rw [floatCheckFlRoundRatZeroSign T.fmt S D false s hS]
  exact roundRat_common_factor S D c s hD hc

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact JuliaLean.Proofs.base.floatfuncs in
theorem fmaSmallOfOddWideSum {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let res := add_float (mul_float (ops.widen x) (ops.widen y)) (ops.widen z)
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → (bitcast_from_float W.uintTy res).val % 2 ≠ 0 →
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hodd
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let res := add_float (mul_float (ops.widen x) (ops.widen y)) (ops.widen z)
  change (bitcast_from_float W.uintTy res).val % 2 ≠ 0 at hodd
  have hem : JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = ops.narrow res := by
    change JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z =
      ops.narrow (add_float (mul_float (ops.widen x) (ops.widen y)) (ops.widen z))
    unfold JuliaLean.base.floatfuncs.fmaEmulatedSmall
    dsimp only [W, res] at hodd
    simp only [decide_eq_false hodd, Bool.and_false, Bool.false_eq_true, ite_false,
      fmaUnsignedAddZero, fmaBitcastRoundtrip, Id.run] <;> rfl
  obtain ⟨s, n, d, k, hd, hlo, hhi, hklo, hkhi, hpack, _, _, _, hround⟩ :=
    fmaSmallWideSumBinade hT x y z hx hy hz hS
  change res = Fl.packRounded s (rq n d) k at hpack
  change 0 < k + (W.fmt.bias : Int) + W.fmt.sb at hklo
  change k + 1 + (W.fmt.bias : Int) + W.fmt.sb < W.fmt.emax at hkhi
  have hw := fmaBinadeWordRoundOdd W s n d k hd hlo hhi (by omega) hkhi
  change bitcast_to_float W (JuliaLean.base.int.add_int (bitcast_from_float W.uintTy
    (Fl.packRounded s (rq n d) k))
    (JuliaLean.base.int.lit W.uintTy
      (if (bitcast_from_float W.uintTy (Fl.packRounded s (rq n d) k)).val % 2 = 0
        then if n < rq n d*d then -1 else if rq n d*d < n then 1 else 0 else 0))) =
      Fl.packRounded s (roundOddQuotient n d) k at hw
  rw [← hpack, if_neg hodd, fmaUnsignedAddZero, fmaBitcastRoundtrip] at hw
  rw [hem, hw]
  change convertFloat T _ = _
  rw [fmaConvertFloatEq, ← hround]
  have hg : Good W.fmt := by
    rcases hT with rfl | rfl
    · exact good_single
    · exact good_double
  have hne : (T.fmt == W.fmt) = false := by rcases hT with rfl | rfl <;> decide
  have hp : T.fmt.sb + 1 < W.fmt.sb := by rcases hT with rfl | rfl <;> decide
  exact fmaNarrowOddBinade hg hne s n d k hd hp hlo hhi (by omega) (by omega)

open JuliaLean.base.floatfuncs (smallWidenedType) in
private def FmaSmallInteriorOffMidpoint (T : FTy) (r : FV (smallWidenedType T)) : Prop :=
  let W := smallWidenedType T
  let k : Int := r.expField - (W.fmt.bias : Int) - W.fmt.sb
  let j := fmaNarrowGridBits T.fmt W.fmt k
  0 < r.frac ∧ r.frac+1 < 2^W.fmt.sb ∧
    ∀ i, r.frac+2^W.fmt.sb ≠ (2*i+1)*2^(j-1)

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
private theorem fmaSmallOfInteriorOffMidpoint {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let r := add_float (mul_float (ops.widen x) (ops.widen y)) (ops.widen z)
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → (bitcast_from_float W.uintTy r).val % 2 = 0 → FmaSmallInteriorOffMidpoint T r →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS he hoff
  let W := smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let r := add_float (mul_float (ops.widen x) (ops.widen y)) (ops.widen z)
  obtain ⟨s, n, d, k, hd, hnlo, hnhi, hklo, hkhi, hpack, _, _, _, hround⟩ :=
    fmaSmallWideSumBinade hT x y z hx hy hz hS
  let q := rq n d
  let B : Nat := 2^W.fmt.sb
  have hp : 2^(W.fmt.sb+1) = 2*B := by dsimp only [B]; rw [Nat.pow_succ, Nat.mul_comm]
  have hg : Good W.fmt := by
    rcases hT with rfl | rfl
    · exact good_single
    · exact good_double
  change 0 < k + W.fmt.bias + W.fmt.sb at hklo
  change k+1+W.fmt.bias+W.fmt.sb < W.fmt.emax at hkhi
  change r = Fl.packRounded s q k at hpack
  have hqlo : B ≤ q := JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound.rq_lower_bound n d B hd hnlo
  have hqhi : q ≤ 2*B := JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound.rq_upper_bound n d (2*B)
    hd (by rw [← hp]; exact hnhi)
  have fields (u : Nat) (l : Int) (hlo : B ≤ u) (hhi : u < 2*B)
      (hE : l+W.fmt.bias+W.fmt.sb < W.fmt.emax) :
      (Fl.packRounded s u l : FV W).expField = (l+W.fmt.bias+W.fmt.sb).toNat ∧
      (Fl.packRounded s u l : FV W).frac = u-B := by
    rw [packRounded_normal s u l hlo (by rw [hp]; exact hhi) hE]
    have hmax := hg.emax_succ
    have hB : (l+W.fmt.bias+W.fmt.sb).toNat < 2^W.fmt.eb := by
      have hpos := Nat.two_pow_pos W.fmt.eb
      omega
    have hU : u-B < 2^W.fmt.sb := by change u-B < B; omega
    have h := Fl.pack_parts s _ _ hB hU
    exact ⟨h.2.1, h.2.2.1⟩
  rcases hoff with ⟨hpos, hfrac, hmid⟩
  change 0 < r.frac at hpos
  change r.frac+1 < B at hfrac
  have hlt : q < 2*B := by
    apply Nat.lt_of_le_of_ne hqhi
    intro hq
    have hc := (fmaNormalCarry W s k (by omega) hkhi).1
    rw [hpack, hq, hc, (fields B (k+1) (by omega)
      (by have hB : 0 < B := Nat.two_pow_pos _; omega) hkhi).2,
      Nat.sub_self] at hpos
    omega
  obtain ⟨hE, hfrac'⟩ := fields q k hqlo hlt (by omega)
  have hcoef : r.frac+B = q := by rw [hpack, hfrac']; omega
  have he' : q%2 = 0 := by
    change (bitcast_from_float W.uintTy r).val % 2 = 0 at he
    rw [hpack] at he
    exact (fmaNormalWordEven W s q k hqlo (by rw [hp]; exact hlt) (by omega)).mp he
  have hk : (r.expField : Int)-W.fmt.bias-W.fmt.sb = k := by
    rw [hpack, hE, Int.toNat_of_nonneg (by omega)]
    omega
  change (∀ i, r.frac+B ≠ (2*i+1)*2^(fmaNarrowGridBits T.fmt W.fmt
    ((r.expField : Int)-W.fmt.bias-W.fmt.sb)-1)) at hmid
  rw [hcoef, hk] at hmid
  have hkhi' : k+W.fmt.bias+W.fmt.sb < W.fmt.emax := by omega
  have hqlo' : 2^W.fmt.sb < q := by change B < q; rw [← hcoef]; omega
  have hqhi' : q+1 < 2^(W.fmt.sb+1) := by rw [hp, ← hcoef]; omega
  rw [← hround]
  exact fmaSmallBinadeOffMidpoints hT x y z s n d k hd hnlo hnhi hklo hkhi'
    hqlo' hqhi' hpack he' hmid

open JuliaLean.Derived.Topic10.Group1 in
private theorem fmaResidualDirection {f : Fmt} (err : Fl f) (hf : err.isfinite = true)
    (s : Bool) (n d q : Nat) (u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (he : err.toRat.1 * (u : Int) =
      (if s then (q*d : Nat) - (n : Int) else (n : Int) - (q*d : Nat)) * (v : Int)) :
    (err.iszero = true ↔ n = q*d) ∧
      (err.iszero = false → (err.signbit = s ↔ q*d < n)) := by
  let E : Int := if s then (q*d : Nat) - (n : Int) else (n : Int) - (q*d : Nat)
  change err.toRat.1 * (u : Int) = E * (v : Int) at he
  have hu' := Int.natCast_pos.mpr hu
  have hv' := Int.natCast_pos.mpr hv
  have hz : err.toRat.1 = 0 ↔ E = 0 := by
    constructor
    · intro h
      rw [h, Int.zero_mul] at he
      exact (Int.mul_eq_zero.mp he.symm).resolve_right (by omega)
    · intro h
      rw [h, Int.zero_mul] at he
      exact (Int.mul_eq_zero.mp he).resolve_right (by omega)
  have hE : E = 0 ↔ n = q*d := by
    cases s <;> simp only [E, Bool.false_eq_true, ite_false, ite_true] <;> omega
  refine ⟨(fmaRatZero err hf).symm.trans (hz.trans hE), ?_⟩
  intro h0
  have hn : err.toRat.1 ≠ 0 := by
    intro h
    exact Bool.noConfusion (h0.symm.trans ((fmaRatZero err hf).mp h))
  have hE0 : E ≠ 0 := fun h => hn (hz.mpr h)
  have hneg : err.toRat.1 < 0 ↔ E < 0 := by
    have h₁ : err.toRat.1 * (u : Int) < 0 ↔ err.toRat.1 < 0 := by
      simpa only [Int.zero_mul] using
        (Int.mul_lt_mul_right (a := (u : Int)) (b := err.toRat.1) (c := 0) hu')
    have h₂ : E * (v : Int) < 0 ↔ E < 0 := by
      simpa only [Int.zero_mul] using
        (Int.mul_lt_mul_right (a := (v : Int)) (b := E) (c := 0) hv')
    exact h₁.symm.trans ((he ▸ h₂))
  rw [← floatCheckFlRatSign f err hf hn]
  cases s
  · simp only [decide_eq_false_iff_not]
    change ((¬ err.toRat.1 < 0) ↔ q*d < n)
    rw [hneg]
    simp only [E, Bool.false_eq_true, ite_false] at hE0 ⊢
    omega
  · simp only [decide_eq_true_eq]
    rw [hneg]
    simp only [E, ite_true]
    omega

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact
  JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound
  JuliaLean.Proofs.RemainingGaps.DecodedPacking in
theorem fmaSmallOfExactResidual {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let p := mul_float (ops.widen x) (ops.widen y)
    let res := add_float p (ops.widen z)
    let bb := sub_float res p
    let err := add_float (sub_float p (sub_float res bb)) (sub_float (ops.widen z) bb)
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → err.isfinite = true →
    err.toRat.1*((D*res.toRat.2 : Nat) : Int) =
      (S*(res.toRat.2 : Int) - res.toRat.1*(D : Int))*(err.toRat.2 : Int) →
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let p : FV W := mul_float (ops.widen x) (ops.widen y)
  let res : FV W := add_float p (ops.widen z)
  let bb := sub_float res p
  let err := add_float (sub_float p (sub_float res bb)) (sub_float (ops.widen z) bb)
  let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
    z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
  let D := x.toRat.2*y.toRat.2*z.toRat.2
  dsimp only
  intro hS hf he
  change err.isfinite = true at hf
  change err.toRat.1*((D*res.toRat.2 : Nat) : Int) =
    (S*(res.toRat.2 : Int) - res.toRat.1*(D : Int))*(err.toRat.2 : Int) at he
  obtain ⟨s, n, d, k, hd, hlow, hhigh, hklo, hkhi, hpack, hsign, hfinite,
    ⟨c, hc, hnA, hdB⟩, hround⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  let q := rq n d
  let A : Nat := 2^k.toNat
  let B : Nat := 2^(-k).toNat
  let R := res.toRat.2
  let E := err.toRat.2
  change 0 < k + (W.fmt.bias : Int) + W.fmt.sb at hklo
  change k + 1 + (W.fmt.bias : Int) + W.fmt.sb < W.fmt.emax at hkhi
  have hqlo : 2^W.fmt.sb ≤ q := rq_lower_bound n d _ hd hlow
  have hqhi : q ≤ 2^(W.fmt.sb+1) := rq_upper_bound n d _ hd hhigh
  have hR : res.toRat.1*(B : Int) = signed s q*(A : Int)*(R : Int) := by
    change res = Fl.packRounded s q k at hpack
    dsimp only [R]
    rw [hpack]
    exact packRounded_value s q k hqhi (by omega) hkhi (Or.inl hqlo)
  change signed s (n*A) = S*(c : Int) at hnA
  change d*B = D*c at hdB
  have hnA' : S*(c : Int) = signed s n*(A : Int) := by rw [← hnA, ← signed_mul]
  have hdB' := congrArg (fun v : Nat => (v : Int)) hdB
  simp only [Int.natCast_mul] at hdB'
  have hdiff : signed s n - signed s q*(d : Int) =
      if s then (q*d : Nat) - (n : Int) else (n : Int) - (q*d : Nat) := by
    rw [signed_mul]
    cases s <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hscaled : err.toRat.1*((D*R*c*B : Nat) : Int) =
      (signed s n - signed s q*(d : Int))*((A*R*B*E : Nat) : Int) := by
    simp only [Int.natCast_mul]
    calc
      _ = (err.toRat.1*((D*R : Nat) : Int))*((c : Int)*(B : Int)) := by
        simp only [Int.natCast_mul]
        ac_rfl
      _ = ((S*(c : Int))*(R : Int)*(B : Int) -
          (res.toRat.1*(B : Int))*((D : Int)*(c : Int)))*(E : Int) := by
        rw [he, Int.sub_mul, Int.sub_mul, Int.sub_mul]
        congr 1 <;> ac_rfl
      _ = _ := by
        rw [hnA', hR, ← hdB', Int.sub_mul]
        rw [Int.sub_mul]
        ac_rfl
  have hDp : 0 < D := Nat.mul_pos
    (Nat.mul_pos (approxDenominator x hx) (approxDenominator y hy)) (approxDenominator z hz)
  have hRp : 0 < R := approxDenominator res hfinite
  have hEp : 0 < E := approxDenominator err hf
  have hAp : 0 < A := Nat.two_pow_pos _
  have hBp : 0 < B := Nat.two_pow_pos _
  have hdir := fmaResidualDirection err hf s n d q (D*R*c*B) (A*R*B*E)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hDp hRp) hc) hBp)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hAp hRp) hBp) hEp)
    (hdiff ▸ hscaled)
  exact (fmaSmallBinade hT x y z s n d k hd hlow hhigh hklo hkhi hpack hsign
    hf hdir.1 hdir.2).trans hround

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaSmallNormalBinade {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (a b c : FV T) (s : Bool) (n d : Nat) (k : Int) (hd : 0 < d) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let p := mul_float (ops.widen a) (ops.widen b)
    let res := add_float p (ops.widen c)
    let bb := sub_float res p
    let err := add_float (sub_float p (sub_float res bb)) (sub_float (ops.widen c) bb)
    let q := rq n d
    2^W.fmt.sb*d ≤ n → n < 2^(W.fmt.sb+1)*d →
    0 < k + W.fmt.bias + W.fmt.sb → k + 1 + W.fmt.bias + W.fmt.sb < W.fmt.emax →
    1 ≤ k + W.fmt.sb + (T.fmt.bias : Int) → k + W.fmt.sb + T.fmt.bias < T.fmt.emax →
    res = Fl.packRounded s q k → res.signbit = s → err.isfinite = true →
    (err.iszero = true ↔ n = q*d) →
    (err.iszero = false → (err.signbit = s ↔ q*d < n)) →
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops a b c =
      Fl.roundRat (signed s (n*2^k.toNat)) (d*2^(-k).toNat) s := by
  dsimp only
  intro hlo hhi hwlo hwhi _ _
  exact fmaSmallBinade hT a b c s n d k hd hlo hhi hwlo hwhi

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaNarrowProduct {f g : Fmt} (hf : Good f) (hg : Good g)
    (hne : (f == g) = false) (x y : Fl f) (p : Fl g)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hp : p.isfinite = true)
    (he : p.toRat.1 * ((x.toRat.2*y.toRat.2 : Nat) : Int) =
      x.toRat.1 * y.toRat.1 * (p.toRat.2 : Int)) (hn : x.toRat.1*y.toRat.1 ≠ 0) :
    (Fl.convert p : Fl f) =
      Fl.roundRat (x.toRat.1*y.toRat.1) (x.toRat.2*y.toRat.2) false := by
  have h : (Fl.roundRat p.toRat.1 p.toRat.2 p.signbit : Fl f) =
      Fl.roundRat (x.toRat.1*y.toRat.1) (x.toRat.2*y.toRat.2) p.signbit := by
    obtain ⟨_, _, i, hi, _, _⟩ := finite_dyadic hg p hp
    obtain ⟨_, _, j, hj, _, _⟩ := finite_dyadic hf x hx
    obtain ⟨_, _, k, hk, _, _⟩ := finite_dyadic hf y hy
    have hP : p.toRat.2 = 2^i := congrArg Prod.snd hi
    have hD : x.toRat.2*y.toRat.2 = 2^(j+k) := by
      rw [congrArg Prod.snd hj, congrArg Prod.snd hk, Nat.pow_add]
    rw [hP, hD]
    exact floatCheckFlRoundRatDyadicEq f _ _ _ _ _ (by rwa [← hP, ← hD])
  obtain ⟨hpn, hpi⟩ := floatCheckFlFiniteClasses g p hp
  rw [Fl.convert]
  simp only [hne, hpn, hpi, Bool.false_eq_true, ite_false,
    h, floatCheckFlRoundRatZeroSign f _ _ p.signbit false hn]

private theorem fmaSubSelf (T : FTy) (z : FV T) (hf : z.isfinite = true) :
    floatSub z z = Fl.zero false := by
  obtain ⟨hn, hi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags z hf
  obtain ⟨hn', hi'⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags
    z.neg ((approxNegRat z).1.trans hf)
  simp only [floatSub, floatAdd, hn, hi, hn', hi', Bool.false_eq_true, ite_false,
    (approxNegRat z).2, (approxNegParts z).2, Int.neg_mul, Int.add_right_neg, Bool.and_not_self]
  exact fmaRoundExactZero _ _ (Nat.mul_pos (approxDenominator z hf) (approxDenominator z hf))

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaSubOfExactSum (T : FTy) (a b r : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (hr : r.isfinite = true)
    (hb0 : b.iszero = false)
    (hs : (a.toRat.1*(b.toRat.2 : Int)+b.toRat.1*(a.toRat.2 : Int))*(r.toRat.2 : Int) =
      r.toRat.1*((a.toRat.2*b.toRat.2 : Nat) : Int)) :
    sub_float r a = b := by
  have hg : Good T.fmt := by cases T <;> first | exact good_half | exact good_single | exact good_double
  have he : (r.toRat.1*(a.toRat.2 : Int)-a.toRat.1*(r.toRat.2 : Int))*(b.toRat.2 : Int) =
      b.toRat.1*((r.toRat.2*a.toRat.2 : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.sub_mul]
    have hA : r.toRat.1*(a.toRat.2 : Int)*(b.toRat.2 : Int) =
        r.toRat.1*((a.toRat.2*b.toRat.2 : Nat) : Int) := by rw [Int.natCast_mul, Int.mul_assoc]
    rw [hA, ← hs, Int.add_mul]
    have hB : a.toRat.1*(b.toRat.2 : Int)*(r.toRat.2 : Int) =
        a.toRat.1*(r.toRat.2 : Int)*(b.toRat.2 : Int) := by ac_rfl
    have hC : b.toRat.1*(a.toRat.2 : Int)*(r.toRat.2 : Int) =
        b.toRat.1*((r.toRat.2 : Int)*(a.toRat.2 : Int)) := by ac_rfl
    rw [hB, hC]
    omega
  obtain ⟨_, _, ia, hda, _, _⟩ := finite_dyadic hg a ha
  obtain ⟨_, _, ib, hdb, _, _⟩ := finite_dyadic hg b hb
  obtain ⟨_, _, ir, hdr, _, _⟩ := finite_dyadic hg r hr
  have hda' : r.toRat.2*a.toRat.2 = 2^(ir+ia) := by
    rw [congrArg Prod.snd hdr, congrArg Prod.snd hda, Nat.pow_add]
  have hdb' : b.toRat.2 = 2^ib := congrArg Prod.snd hdb
  have hzero : b.toRat.1 ≠ 0 := by
    intro h
    exact Bool.noConfusion (hb0.symm.trans ((fmaRatZero b hb).mp h))
  change sub_IEEEFloat r a = b
  rw [approxSubRat r a hr ha, hda']
  rw [floatCheckFlRoundRatDyadicEq T.fmt _ b.toRat.1 _ ib _ (by rwa [← hda', ← hdb'])]
  rw [← hdb', floatCheckFlRoundRatZeroSign T.fmt _ _ _ b.signbit hzero, roundRat_toRat hg b hb]

theorem fmaTwoSumOfExactSum (T : FTy) (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (ha0 : a.iszero = false) (hb0 : b.iszero = false) :
    let r := add_float a b
    let bb := sub_float r a
    let err := add_float (sub_float a (sub_float r bb)) (sub_float b bb)
    r.isfinite = true →
    (a.toRat.1*(b.toRat.2 : Int)+b.toRat.1*(a.toRat.2 : Int))*(r.toRat.2 : Int) =
      r.toRat.1*((a.toRat.2*b.toRat.2 : Nat) : Int) →
    err = Fl.zero false := by
  dsimp only
  let r := add_float a b
  intro hr hs
  change r.isfinite = true at hr
  change (a.toRat.1*(b.toRat.2 : Int)+b.toRat.1*(a.toRat.2 : Int))*(r.toRat.2 : Int) =
    r.toRat.1*((a.toRat.2*b.toRat.2 : Nat) : Int) at hs
  have hs' : (b.toRat.1*(a.toRat.2 : Int)+a.toRat.1*(b.toRat.2 : Int))*(r.toRat.2 : Int) =
      r.toRat.1*((b.toRat.2*a.toRat.2 : Nat) : Int) := by
    rw [Int.add_comm, Nat.mul_comm b.toRat.2 a.toRat.2]
    exact hs
  change add_float (sub_float a (sub_float r (sub_float r a))) (sub_float b (sub_float r a)) =
    Fl.zero false
  rw [fmaSubOfExactSum T a b r ha hb hr hb0 hs, fmaSubOfExactSum T b a r hb ha hr ha0 hs']
  simp only [sub_float, jlSubFloat, add_float, jlAddFloat, approxFinish,
    fmaSubSelf T a ha, fmaSubSelf T b hb, fmaAddZeros, Bool.false_and]

theorem fmaTwoSumOfAbsorption (T : FTy) (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (ha0 : a.iszero = false) (hb0 : b.iszero = false) :
    let r := add_float a b
    let bb := sub_float r a
    let err := add_float (sub_float a (sub_float r bb)) (sub_float b bb)
    (r = a ∨ (r = b ∧ bb = b)) →
      err.isfinite = true ∧
      err.toRat.1 * ((a.toRat.2*b.toRat.2*r.toRat.2 : Nat) : Int) =
        ((a.toRat.1*(b.toRat.2 : Int) + b.toRat.1*(a.toRat.2 : Int))*(r.toRat.2 : Int) -
          r.toRat.1*((a.toRat.2*b.toRat.2 : Nat) : Int))*(err.toRat.2 : Int) := by
  dsimp only
  let r := add_float a b
  let bb := sub_float r a
  let err := add_float (sub_float a (sub_float r bb)) (sub_float b bb)
  intro h
  change r = a ∨ (r = b ∧ bb = b) at h
  have subSelf (v : FV T) (hf : v.isfinite = true) :
      sub_float v v = Fl.zero false := by
    simpa only [sub_float, jlSubFloat, approxFinish] using fmaSubSelf T v hf
  have subZero (v : FV T) (hf : v.isfinite = true) (h0 : v.iszero = false) :
      sub_float v (Fl.zero false) = v := by
    simp only [sub_float, jlSubFloat, approxFinish, floatSub, fmaNegZero, Bool.not_false,
      approxFiniteNotNan hf, (fmaZeroParts T false).1, Bool.false_eq_true, ite_false]
    exact (fmaSmallAddZeroValue T v true hf h0).2
  change err.isfinite = true ∧ _
  rcases h with h | ⟨h, hbb⟩
  · have herr : err = b := by
      unfold err bb
      rw [h, subSelf a ha, subZero a ha ha0, subSelf a ha, subZero b hb hb0]
      simpa only [add_float, jlAddFloat, approxFinish] using
        (fmaSmallAddZeroValue T b false hb hb0).1
    refine ⟨by rw [herr]; exact hb, ?_⟩
    change err.toRat.1 * ((a.toRat.2*b.toRat.2*r.toRat.2 : Nat) : Int) =
      ((a.toRat.1*(b.toRat.2 : Int) + b.toRat.1*(a.toRat.2 : Int))*(r.toRat.2 : Int) -
        r.toRat.1*((a.toRat.2*b.toRat.2 : Nat) : Int))*(err.toRat.2 : Int)
    rw [herr, h]
    simp only [Int.natCast_mul, Int.add_mul]
    have h₁ : a.toRat.1*(b.toRat.2 : Int)*(a.toRat.2 : Int) =
        a.toRat.1*((a.toRat.2 : Int)*(b.toRat.2 : Int)) := by ac_rfl
    rw [h₁]
    rw [show a.toRat.1*((a.toRat.2 : Int)*(b.toRat.2 : Int)) +
      b.toRat.1*(a.toRat.2 : Int)*(a.toRat.2 : Int) -
      a.toRat.1*((a.toRat.2 : Int)*(b.toRat.2 : Int)) =
      b.toRat.1*(a.toRat.2 : Int)*(a.toRat.2 : Int) by omega]
    ac_rfl
  · have herr : err = a := by
      unfold err
      rw [hbb, h, subSelf b hb, subZero a ha ha0]
      simpa only [add_float, jlAddFloat, approxFinish] using
        (fmaSmallAddZeroValue T a false ha ha0).2
    refine ⟨by rw [herr]; exact ha, ?_⟩
    change err.toRat.1 * ((a.toRat.2*b.toRat.2*r.toRat.2 : Nat) : Int) =
      ((a.toRat.1*(b.toRat.2 : Int) + b.toRat.1*(a.toRat.2 : Int))*(r.toRat.2 : Int) -
        r.toRat.1*((a.toRat.2*b.toRat.2 : Nat) : Int))*(err.toRat.2 : Int)
    rw [herr, h]
    simp only [Int.natCast_mul, Int.add_mul]
    have h₁ : b.toRat.1*(a.toRat.2 : Int)*(b.toRat.2 : Int) =
        b.toRat.1*((a.toRat.2 : Int)*(b.toRat.2 : Int)) := by ac_rfl
    rw [h₁, Int.add_sub_cancel]
    ac_rfl

theorem fmaSmallOfTwoSum {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let r := add_float a b
    let bb := sub_float r a
    let err := add_float (sub_float a (sub_float r bb)) (sub_float b bb)
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → err.isfinite = true →
    err.toRat.1 * ((a.toRat.2*b.toRat.2*r.toRat.2 : Nat) : Int) =
      ((a.toRat.1*(b.toRat.2 : Int) + b.toRat.1*(a.toRat.2 : Int))*(r.toRat.2 : Int) -
        r.toRat.1*((a.toRat.2*b.toRat.2 : Nat) : Int))*(err.toRat.2 : Int) →
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hf he
  apply fmaSmallOfExactResidual hT x y z hx hy hz hS hf
  let ops := fmaConcreteSmallOps T
  let a := mul_float (ops.widen x) (ops.widen y)
  let b := ops.widen z
  let r := add_float a b
  let bb := sub_float r a
  let err := add_float (sub_float a (sub_float r bb)) (sub_float b bb)
  let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
    z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
  let N := a.toRat.1*(b.toRat.2 : Int) + b.toRat.1*(a.toRat.2 : Int)
  let D := x.toRat.2*y.toRat.2*z.toRat.2
  let G := a.toRat.2*b.toRat.2
  let R := r.toRat.2
  let E := err.toRat.2
  change err.toRat.1*((G*R : Nat) : Int) =
    (N*(R : Int)-r.toRat.1*(G : Int))*(E : Int) at he
  change err.toRat.1*((D*R : Nat) : Int) =
    (S*(R : Int)-r.toRat.1*(D : Int))*(E : Int)
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  have hcross : N*(D : Int) = S*(G : Int) := fmaSumCross _ _ _ _ _ _ _ _ _ ha.2 hb.2
  have hG : (G : Int) ≠ 0 :=
    Int.ne_of_gt (Int.natCast_pos.mpr
      (Nat.mul_pos (approxDenominator a ha.1) (approxDenominator b hb.1)))
  apply Int.eq_of_mul_eq_mul_right hG
  calc
    _ = (err.toRat.1*((G*R : Nat) : Int))*(D : Int) := by
      simp only [Int.natCast_mul]
      ac_rfl
    _ = _ := by
      rw [he]
      simp only [Int.sub_mul]
      have h₁ : N*(R : Int)*(E : Int)*(D : Int) =
          (N*(D : Int))*(R : Int)*(E : Int) := by ac_rfl
      rw [h₁, hcross]
      congr 1 <;> ac_rfl

theorem fmaSmallOfExactOrAbsorbedWideSum {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx0 : x.iszero = false) (hy0 : y.iszero = false)
    (hz0 : z.iszero = false) :
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let r := add_float a b
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 →
    (r = a ∨ (r = b ∧ sub_float r a = b) ∨
      (a.toRat.1*(b.toRat.2 : Int)+b.toRat.1*(a.toRat.2 : Int))*(r.toRat.2 : Int) =
        r.toRat.1*((a.toRat.2*b.toRat.2 : Nat) : Int)) →
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS h
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let a : FV W := mul_float (ops.widen x) (ops.widen y)
  let b : FV W := ops.widen z
  let r := add_float a b
  let bb := sub_float r a
  let err := add_float (sub_float a (sub_float r bb)) (sub_float b bb)
  let N := a.toRat.1*(b.toRat.2 : Int)+b.toRat.1*(a.toRat.2 : Int)
  let G := a.toRat.2*b.toRat.2
  change r = a ∨ (r = b ∧ bb = b) ∨
    N*(r.toRat.2 : Int) = r.toRat.1*(G : Int) at h
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  have ratNonzero {f : Fmt} (v : Fl f) (hf : v.isfinite = true) (h0 : v.iszero = false) :
      v.toRat.1 ≠ 0 := by
    intro he
    exact Bool.noConfusion (h0.symm.trans ((fmaRatZero v hf).mp he))
  have ha0 : a.iszero = false := by
    apply Bool.eq_false_iff.mpr
    intro haZero
    have he := ha.2
    change a.toRat.1 * ((x.toRat.2*y.toRat.2 : Nat) : Int) =
      x.toRat.1*y.toRat.1*(a.toRat.2 : Int) at he
    rw [(fmaRatZero a ha.1).mpr haZero, Int.zero_mul] at he
    exact (Int.mul_ne_zero (Int.mul_ne_zero (ratNonzero x hx hx0) (ratNonzero y hy hy0))
      (Int.ne_of_gt (Int.natCast_pos.mpr (approxDenominator a ha.1)))) he.symm
  have hb0 : b.iszero = false := by
    apply Bool.eq_false_iff.mpr
    intro hbZero
    have he := hb.2
    change b.toRat.1*(z.toRat.2 : Int) = z.toRat.1*(b.toRat.2 : Int) at he
    rw [(fmaRatZero b hb.1).mpr hbZero, Int.zero_mul] at he
    exact (Int.mul_ne_zero (ratNonzero z hz hz0)
      (Int.ne_of_gt (Int.natCast_pos.mpr (approxDenominator b hb.1)))) he.symm
  have hr : r.isfinite = true := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _⟩ :=
      fmaSmallWideSumBinade hT x y z hx hy hz hS
    exact hf
  apply fmaSmallOfTwoSum hT x y z hx hy hz hS <;>
    rcases h with h | h | h
  · exact (fmaTwoSumOfAbsorption W a b ha.1 hb.1 ha0 hb0 (Or.inl h)).1
  · exact (fmaTwoSumOfAbsorption W a b ha.1 hb.1 ha0 hb0 (Or.inr h)).1
  · have he : err = Fl.zero false := fmaTwoSumOfExactSum W a b ha.1 hb.1 ha0 hb0 hr h
    change err.isfinite = true
    rw [he]
    exact (fmaZeroParts W false).2.2.1
  · exact (fmaTwoSumOfAbsorption W a b ha.1 hb.1 ha0 hb0 (Or.inl h)).2
  · exact (fmaTwoSumOfAbsorption W a b ha.1 hb.1 ha0 hb0 (Or.inr h)).2
  · have he : err = Fl.zero false := fmaTwoSumOfExactSum W a b ha.1 hb.1 ha0 hb0 hr h
    change err.toRat.1*((G*r.toRat.2 : Nat) : Int) =
      (N*(r.toRat.2 : Int)-r.toRat.1*(G : Int))*(err.toRat.2 : Int)
    rw [he, fmaZeroNumerator, Int.zero_mul, h, Int.sub_self, Int.zero_mul]

private theorem fmaNegInvolution {T : FTy} (x : FV T) : x.neg.neg = x := by
  apply approxExt
  rw [(approxSplit x.neg.neg).1, (approxNegParts x.neg).1, (approxNegParts x.neg).2,
    (approxNegParts x).1, (approxNegParts x).2, Bool.not_not, ← (approxSplit x).1]

private theorem fmaSmallCancelledSource (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (ops : JuliaLean.base.floatfuncs.SmallFmaOps T) (x y z : FV T)
    (hz : (ops.widen z).isfinite = true) (h0 : (ops.widen z).iszero = false)
    (hp : mul_float (ops.widen x) (ops.widen y) = (ops.widen z).neg) :
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = ops.narrow (Fl.zero false) := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let Z : FV W := ops.widen z
  have hnzf : Z.neg.isfinite = true := (approxNegRat Z).1.trans hz
  have hznz : Z.neg.iszero = false := (fmaNegClasses W Z).2.2.trans h0
  have hnzn := approxFiniteNotNan hnzf
  have hsum : add_float Z.neg Z = Fl.zero false := by
    simp only [add_float, jlAddFloat, approxFinish]
    have h := fmaSubSelf W Z.neg hnzf
    simpa only [floatSub, hnzn, Bool.false_eq_true, ite_false, fmaNegInvolution] using h
  have hsub {a : FV W} (hf : a.isfinite = true) (ha : a.iszero = false) :
      sub_float (Fl.zero false : FV W) a = a.neg := by
    have hf' := (approxNegRat a).1.trans hf
    have ha' := (fmaNegClasses W a).2.2.trans ha
    simp only [sub_float, jlSubFloat, approxFinish, floatSub, (fmaZeroParts W false).1,
      approxFiniteNotNan hf, Bool.false_eq_true, ite_false]
    exact (fmaSmallAddZeroValue W a.neg false hf' ha').1
  have hbb : sub_float (Fl.zero false : FV W) Z.neg = Z :=
    (hsub hnzf hznz).trans (fmaNegInvolution Z)
  have hhead : sub_float (Fl.zero false : FV W) Z = Z.neg := hsub hz h0
  have hleft : sub_float Z.neg Z.neg = Fl.zero false := by
    simp only [sub_float, jlSubFloat, approxFinish]
    exact fmaSubSelf W Z.neg hnzf
  have hright : sub_float Z Z = Fl.zero false := by
    simp only [sub_float, jlSubFloat, approxFinish]
    exact fmaSubSelf W Z hz
  have herr : add_float (Fl.zero false : FV W) (Fl.zero false) = Fl.zero false := by
    simp only [add_float, jlAddFloat, approxFinish, fmaAddZeros, Bool.false_and]
  dsimp only [Z, W] at hsum hbb hhead hleft hright herr
  unfold JuliaLean.base.floatfuncs.fmaEmulatedSmall
  simp only [hp, hsum, hbb, hhead, hleft, hright, herr, zero_float, fmaAbsZeroFloat, fmaZeroLess,
    Bool.false_and, Bool.false_eq_true, ite_false, fmaUnsignedAddZero, fmaBitcastRoundtrip]
  rfl

private theorem fmaSmallZeroSum (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (ops : JuliaLean.base.floatfuncs.SmallFmaOps T) (x y z : FV T) (s : Bool)
    (hp : mul_float (ops.widen x) (ops.widen y) = Fl.zero s)
    (hf : (ops.widen z).isfinite = true) (hn : (ops.widen z).iszero = false) :
    JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = ops.narrow (ops.widen z) := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let Z : FV W := ops.widen z
  have hres : add_float (Fl.zero s : FV W) Z = Z := by
    simp only [add_float, jlAddFloat, approxFinish]
    exact (fmaSmallAddZeroValue W Z s hf hn).1
  have hbb : sub_float Z (Fl.zero s : FV W) = Z := by
    obtain ⟨hnan, _⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags Z hf
    simp only [sub_float, jlSubFloat, approxFinish, floatSub, hnan, (fmaZeroParts W s).1,
      Bool.false_eq_true, ite_false, fmaNegZero]
    exact (fmaSmallAddZeroValue W Z (!s) hf hn).2
  have hself : sub_float Z Z = Fl.zero false := by
    simp only [sub_float, jlSubFloat, approxFinish]
    exact fmaSubSelf W Z hf
  have ht : sub_float (Fl.zero s : FV W) (Fl.zero false) = Fl.zero s := by
    simp only [sub_float, jlSubFloat, approxFinish, fmaSubZeros, Bool.not_false, Bool.and_true]
  have herr : add_float (Fl.zero s : FV W) (Fl.zero false) = Fl.zero false := by
    simp only [add_float, jlAddFloat, approxFinish, fmaAddZeros, Bool.and_false]
  dsimp only [W, Z] at hres hbb hself ht herr
  unfold JuliaLean.base.floatfuncs.fmaEmulatedSmall
  simp only [hp, hres, hbb, hself, ht, herr, zero_float, fmaAbsZeroFloat, fmaZeroLess,
    Bool.false_and, Bool.false_eq_true, ite_false, fmaUnsignedAddZero, fmaBitcastRoundtrip]
  rfl

open JuliaLean.base.complex.Models1Group19 JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaSmallZeroAddend (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (h0x : x.iszero = false) (h0y : y.iszero = false) (h0z : z.iszero = true) :
    fmaResultSpec T x y z
      (JuliaLean.base.floatfuncs.fmaEmulatedSmall hT (fmaConcreteSmallOps T) x y z) := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let p : FV W := mul_float (ops.widen x) (ops.widen y)
  let s := z.signbit
  have hpdef : p = floatMul (Fl.convert x : FV W) (Fl.convert y) := by
    unfold p
    simp only [mul_float, jlMulFloat, approxFinish]
    change floatMul (convertFloat W x) (convertFloat W y) = _
    rw [fmaConvertFloatEq, fmaConvertFloatEq]
  have hp : p.isfinite = true ∧ p.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int) =
      x.toRat.1*y.toRat.1*(p.toRat.2 : Int) := by
    rw [hpdef]
    rcases hT with rfl | rfl
    · exact widenedProductExact good_half good_single
        (by decide) (by decide) (by decide) (by decide) x y hx hy
    · exact widenedProductExact good_single good_double
        (by decide) (by decide) (by decide) (by decide) x y hx hy
  have hn : x.toRat.1 * y.toRat.1 ≠ 0 := Int.mul_ne_zero
    (fun hz => by rw [(fmaRatZero x hx).mp hz] at h0x; cases h0x)
    (fun hz => by rw [(fmaRatZero y hy).mp hz] at h0y; cases h0y)
  have hpzero : p.iszero = false := by
    apply Bool.eq_false_iff.mpr
    intro hz
    have he := hp.2
    rw [(fmaRatZero p hp.1).mpr hz, Int.zero_mul] at he
    have hd : (p.toRat.2 : Int) ≠ 0 := by have := approxDenominator p hp.1; omega
    exact (Int.mul_ne_zero hn hd) he.symm
  have hwide : ops.widen z = Fl.zero s := by
    change convertFloat W z = _
    rw [fmaZeroRepr T z h0z]
    exact fmaConvertZero W T s
  have hsum : add_float p (Fl.zero s) = p := by
    simp only [add_float, jlAddFloat, approxFinish]
    exact (fmaSmallAddZeroValue W p s hp.1 hpzero).2
  have hs : sub_float p p = Fl.zero false := by
    simp only [sub_float, jlSubFloat, approxFinish]
    exact fmaSubSelf W p hp.1
  have ht : sub_float p (Fl.zero false) = p := by
    obtain ⟨hnan, _⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags p hp.1
    simp only [sub_float, jlSubFloat, approxFinish, floatSub, hnan, (fmaZeroParts W false).1,
      Bool.false_eq_true, ite_false, fmaNegZero]
    exact (fmaSmallAddZeroValue W p true hp.1 hpzero).2
  have hcalc : JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = ops.narrow p := by
    unfold JuliaLean.base.floatfuncs.fmaEmulatedSmall
    simp only [show mul_float (ops.widen x) (ops.widen y) = p from rfl,
      hwide, hsum, hs, ht, show sub_float (Fl.zero s : FV W) (Fl.zero false) = Fl.zero s by
        simp only [sub_float, jlSubFloat, approxFinish, fmaSubZeros, Bool.not_false, Bool.and_true],
      show add_float (Fl.zero false : FV W) (Fl.zero s) = Fl.zero false by
        simp only [add_float, jlAddFloat, approxFinish, fmaAddZeros, Bool.false_and],
      fmaAbsZeroFloat, zero_float, fmaZeroLess,
      Bool.false_and, Bool.false_eq_true, ite_false, fmaUnsignedAddZero, fmaBitcastRoundtrip]
    rfl
  have hnarrow : ops.narrow p = Fl.roundRat (x.toRat.1*y.toRat.1) (x.toRat.2*y.toRat.2) false := by
    change convertFloat T p = _
    rw [fmaConvertFloatEq]
    rcases hT with rfl | rfl
    · exact fmaNarrowProduct good_half good_single (by decide) x y p hx hy hp.1 hp.2 hn
    · exact fmaNarrowProduct good_single good_double (by decide) x y p hx hy hp.1 hp.2 hn
  change fmaResultSpec T x y z (JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z)
  rw [hcalc, hnarrow]
  have hzf : z.isfinite = true := by rw [fmaZeroRepr T z h0z]; exact (fmaZeroParts T _).2.2.1
  obtain ⟨hxn, hxi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags x hx
  obtain ⟨hyn, hyi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags y hy
  obtain ⟨hzn, hzi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags z hzf
  simp only [fmaResultSpec, hxn, hxi, hyn, hyi, hzn, hzi, h0x, h0y, Bool.false_or,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false,
    (fmaRatZero z hzf).mpr h0z, Int.zero_mul, Int.add_zero]
  exact (JuliaLean.Proofs.RemainingGaps.RoundTrip.roundRat_common_factor _ _ _ _
    (Nat.mul_pos (approxDenominator x hx) (approxDenominator y hy)) (approxDenominator z hzf)).symm

open JuliaLean.base.complex.Models1Group19 JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaSmallZeroProduct (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
    (hxy : (x.iszero || y.iszero) = true) :
    fmaResultSpec T x y z
      (JuliaLean.base.floatfuncs.fmaEmulatedSmall hT (fmaConcreteSmallOps T) x y z) := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let wide (a : FV T) : FV W := ops.widen a
  have convertWide (a : FV T) : wide a = Fl.convert a := fmaConvertFloatEq W T a
  have classify (a : FV T) (ha : a.isfinite = true) :
      (wide a).isfinite = true ∧ (wide a).iszero = a.iszero ∧ (wide a).signbit = a.signbit := by
    have hclass := (JuliaLean.Derived.Topic4.Group20.group20FiniteFlags a ha).1
    rw [convertWide]
    rcases hT with rfl | rfl
    · exact ⟨(JuliaLean.Derived.Topic10.Group1.floatCheckWidenBounds .f16 a ha).1.1,
        (fmaWidenClass .f16 a hclass).2.2.1, (fmaWidenClass .f16 a hclass).2.2.2⟩
    · exact ⟨(JuliaLean.Derived.Topic10.Group1.floatCheckWidenBounds .f32 a ha).1.1,
        (fmaWidenClass .f32 a hclass).2.2.1, (fmaWidenClass .f32 a hclass).2.2.2⟩
  have cx := classify x hx
  have cy := classify y hy
  have cz := classify z hz
  have hwzero : ((wide x).iszero || (wide y).iszero) = true := by
    rwa [cx.2.1, cy.2.1]
  have hprod : mul_float (wide x) (wide y) = Fl.zero (x.signbit != y.signbit) := by
    simp only [mul_float, jlMulFloat, approxFinish]
    rw [fmaProductZero W _ _ cx.1 cy.1 hwzero, cx.2.2, cy.2.2]
  cases hn : z.iszero
  case true =>
    let s := x.signbit != y.signbit
    let t := z.signbit
    have hzWide : wide z = Fl.zero t := by
      change ops.widen z = _
      rw [fmaZeroRepr T z hn]
      exact fmaConvertZero W T t
    have hcalc : JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = Fl.zero (s && t) := by
      change JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = _
      unfold JuliaLean.base.floatfuncs.fmaEmulatedSmall
      simp only [show mul_float (ops.widen x) (ops.widen y) = Fl.zero s from hprod,
        show ops.widen z = Fl.zero t from hzWide, add_float, sub_float, jlAddFloat,
        jlSubFloat, approxFinish, fmaAddZeros, fmaSubZeros, fmaAbsZeroFloat, zero_float,
        fmaZeroLess, Bool.false_and, Bool.false_eq_true, ite_false, fmaUnsignedAddZero,
        fmaBitcastRoundtrip]
      exact fmaConvertZero T W (s && t)
    rw [hcalc]
    have hspec := fmaZeroProductSpec T x y z hx hy hz hxy
    have hv : floatAdd (floatMul x y) z = (Fl.zero (s && t) : FV T) := by
      rw [fmaProductZero T x y hx hy hxy, fmaZeroRepr T z hn, fmaAddZeros]
    rwa [hv] at hspec
  have hresult := fmaSmallZeroSum T hT ops x y z _ hprod cz.1 (cz.2.1.trans hn)
  have hroundtrip : ops.narrow (wide z) = z := by
    change convertFloat T (wide z) = z
    rw [fmaConvertFloatEq, convertWide]
    rcases hT with rfl | rfl
    · exact smallConvertRoundtrip .f16 z hz
    · exact smallConvertRoundtrip .f32 z hz
  rw [hresult, hroundtrip]
  have hspec := fmaZeroProductSpec T x y z hx hy hz hxy
  rw [fmaProductZero T x y hx hy hxy, (fmaSmallAddZeroValue T z _ hz hn).1] at hspec
  exact hspec

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaSmallExactCancellation (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (h0z : z.iszero = false)
    (hc : x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int) = 0) :
    fmaResultSpec T x y z
      (JuliaLean.base.floatfuncs.fmaEmulatedSmall hT (fmaConcreteSmallOps T) x y z) := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let p : FV W := mul_float (ops.widen x) (ops.widen y)
  let Z : FV W := ops.widen z
  have hcvt (a : FV T) : ops.widen a = Fl.convert a := fmaConvertFloatEq W T a
  have hP : p.isfinite = true ∧ p.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int) =
      x.toRat.1*y.toRat.1*(p.toRat.2 : Int) := by
    dsimp only [p]
    simp only [mul_float, jlMulFloat, approxFinish, hcvt]
    rcases hT with rfl | rfl
    · exact widenedProductExact good_half good_single
        (by decide) (by decide) (by decide) (by decide) x y hx hy
    · exact widenedProductExact good_single good_double
        (by decide) (by decide) (by decide) (by decide) x y hx hy
  have hZ : Z.isfinite = true ∧ Z.toRat.1*(z.toRat.2 : Int) = z.toRat.1*(Z.toRat.2 : Int) := by
    dsimp only [Z]
    rw [hcvt]
    rcases hT with rfl | rfl
    · exact widen_exact good_half good_single (by decide) (by decide) (by decide) z hz
    · exact widen_exact good_single good_double (by decide) (by decide) (by decide) z hz
  have hnz : Z.iszero = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have he := hZ.2
    rw [(fmaRatZero Z hZ.1).mpr h, Int.zero_mul] at he
    have hd : (Z.toRat.2 : Int) ≠ 0 := by have := approxDenominator Z hZ.1; omega
    exact Bool.noConfusion (h0z.symm.trans ((fmaRatZero z hz).mp
      ((Int.mul_eq_zero.mp he.symm).resolve_right hd)))
  have he : p.toRat.1*(Z.toRat.2 : Int) = Z.neg.toRat.1*(p.toRat.2 : Int) := by
    have hm : (p.toRat.1*(Z.toRat.2 : Int) + Z.toRat.1*(p.toRat.2 : Int)) *
        (((x.toRat.2*y.toRat.2 : Nat) : Int)*(z.toRat.2 : Int)) = 0 := calc
      _ = (p.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)) *
          ((Z.toRat.2 : Int)*(z.toRat.2 : Int)) +
          (Z.toRat.1*(z.toRat.2 : Int))*((p.toRat.2 : Int)*((x.toRat.2*y.toRat.2 : Nat) : Int)) := by
            rw [Int.add_mul]
            ac_rfl
      _ = (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
          z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)) *
          ((p.toRat.2 : Int)*(Z.toRat.2 : Int)) := by
            rw [hP.2, hZ.2, Int.add_mul]
            ac_rfl
      _ = 0 := by rw [hc, Int.zero_mul]
    have hden : (0 : Int) < ((x.toRat.2*y.toRat.2 : Nat) : Int)*(z.toRat.2 : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr (Nat.mul_pos (approxDenominator x hx) (approxDenominator y hy)))
        (Int.natCast_pos.mpr (approxDenominator z hz))
    have h := (Int.mul_eq_zero.mp hm).resolve_right (by omega)
    rw [show Z.neg.toRat.1 = -Z.toRat.1 from congrArg Prod.fst (approxNegRat Z).2,
      Int.neg_mul]
    omega
  have hp : p = Z.neg := by
    have hg : Good W.fmt := by
      rcases hT with rfl | rfl
      · exact good_single
      · exact good_double
    have hnf := (approxNegRat Z).1.trans hZ.1
    have hn := (fmaNegClasses W Z).2.2.trans hnz
    obtain ⟨_, _, i, hi, _, _⟩ := finite_dyadic hg p hP.1
    obtain ⟨_, _, j, hj, _, _⟩ := finite_dyadic hg Z.neg hnf
    have hdP : p.toRat.2 = 2^i := congrArg Prod.snd hi
    have hdN : Z.neg.toRat.2 = 2^j := congrArg Prod.snd hj
    have hdZ : Z.toRat.2 = 2^j := (congrArg Prod.snd (approxNegRat Z).2).symm.trans hdN
    have hEq := floatCheckFlRoundRatDyadicEq W.fmt p.toRat.1 Z.neg.toRat.1 i j false
      (by simpa only [← hdP, ← hdZ] using he)
    have hp0 : p.iszero = false := by
      apply Bool.eq_false_iff.mpr
      intro hpz
      have he' := he
      rw [(fmaRatZero p hP.1).mpr hpz, Int.zero_mul] at he'
      have hd : (p.toRat.2 : Int) ≠ 0 := by have := approxDenominator p hP.1; omega
      exact Bool.noConfusion (hn.symm.trans ((fmaRatZero Z.neg hnf).mp
        ((Int.mul_eq_zero.mp he'.symm).resolve_right hd)))
    simpa only [← hdP, ← hdN, roundRat_toRat_zeroSign hg p hP.1 false,
      roundRat_toRat_zeroSign hg Z.neg hnf false, hp0, hn, Bool.false_eq_true, ite_false] using hEq
  have hs := fmaSmallCancelledSource T hT ops x y z hZ.1 hnz hp
  have hzero : ops.narrow (Fl.zero false) = Fl.zero false := fmaConvertZero T W false
  rw [hs, hzero]
  obtain ⟨hxn, hxi⟩ := floatCheckFlFiniteClasses T.fmt x hx
  obtain ⟨hyn, hyi⟩ := floatCheckFlFiniteClasses T.fmt y hy
  obtain ⟨hzn, hzi⟩ := floatCheckFlFiniteClasses T.fmt z hz
  simp only [fmaResultSpec, hxn, hxi, hyn, hyi, hzn, hzi, h0z, Bool.false_or,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
  rw [show z.toRat.1 * (x.toRat.2 : Int) * (y.toRat.2 : Int) =
    z.toRat.1 * ((x.toRat.2*y.toRat.2 : Nat) : Int) by rw [Int.natCast_mul, Int.mul_assoc], hc]
  exact (fmaRoundExactZero _ _ (Nat.mul_pos (Nat.mul_pos (approxDenominator x hx)
    (approxDenominator y hy)) (approxDenominator z hz))).symm

open JuliaLean.base.complex.Models1Group19 in
private theorem fmaSmallNonfinite (T : FTy) (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hfin : (x.isfinite && y.isfinite && z.isfinite) = false) :
    fmaResultSpec T x y z
      (JuliaLean.base.floatfuncs.fmaEmulatedSmall hT (fmaConcreteSmallOps T) x y z) := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let out := JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z
  let X := ops.widen x
  let Y := ops.widen y
  let Z := ops.widen z
  let s := x.signbit != y.signbit
  let product := mul_float X Y
  let result := add_float product Z
  have hX : X = Fl.convert x := fmaConvertFloatEq W T x
  have hY : Y = Fl.convert y := fmaConvertFloatEq W T y
  have hZ : Z = Fl.convert z := fmaConvertFloatEq W T z
  have hnarrow (v : FV W) : ops.narrow v = convertFloat T v := rfl
  have nanResult (h : result.isnan = true) : out.isnan = true := by
    change (JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z).isnan = true
    rw [fmaSmallNanSum T hT ops x y z h, hnarrow]
    exact fmaConvertFloatNan T W _ h
  have infResult (sg : Bool) (hs : result = Fl.inf sg)
      (hp : product.isfinite = true ∨ product = Fl.inf sg) : out = Fl.inf sg := by
    change JuliaLean.base.floatfuncs.fmaEmulatedSmall hT ops x y z = _
    rw [fmaSmallInfiniteSum T hT ops x y z sg hs hp, hnarrow]
    exact fmaConvertInf W T sg
  change fmaResultSpec T x y z out
  unfold fmaResultSpec
  by_cases hn : (x.isnan || y.isnan || z.isnan) = true
  · rw [if_pos hn]
    exact fmaConcreteSmallNaN T hT x y z hn
  have hnn := Bool.eq_false_iff.mpr hn
  obtain ⟨hxy, hzn⟩ := Bool.or_eq_false_iff.mp hnn
  obtain ⟨hxn, hyn⟩ := Bool.or_eq_false_iff.mp hxy
  have widenClass (a : FV T) (ha : a.isnan = false) :
      (Fl.convert a : FV W).isnan = false ∧
      (Fl.convert a : FV W).isinf = a.isinf ∧
      (Fl.convert a : FV W).iszero = a.iszero ∧
      (Fl.convert a : FV W).signbit = a.signbit := by
    rcases hT with rfl | rfl
    · exact fmaWidenClass .f16 a ha
    · exact fmaWidenClass .f32 a ha
  have wx := widenClass x hxn
  have wy := widenClass y hyn
  have wz := widenClass z hzn
  rw [← hX] at wx
  rw [← hY] at wy
  rw [← hZ] at wz
  rw [if_neg hn]
  by_cases hbad : ((x.isinf && y.iszero) || (x.iszero && y.isinf)) = true
  · rw [if_pos hbad]
    apply nanResult
    have hP : product = invalidFloat W.fmt := by
      simp only [product, mul_float, jlMulFloat, approxFinish, floatMul, wx.1, wy.1,
        wx.2.1, wy.2.1, wx.2.2.1, wy.2.2.1, Bool.and_comm y.isinf x.iszero,
        hbad, Bool.false_eq_true, ↓reduceIte]
      rfl
    change (add_float product Z).isnan = true
    rw [add_float, jlAddFloat, approxFinish, hP]
    exact fmaAddNaNLeft W _ _ (by rcases hT with rfl | rfl <;> decide)
  rw [if_neg hbad]
  have hbad' := Bool.eq_false_iff.mpr hbad
  by_cases hinf : (x.isinf || y.isinf) = true
  · rw [if_pos hinf]
    have hP : product = Fl.inf s := by
      simp only [product, s, mul_float, jlMulFloat, approxFinish, floatMul, wx.1, wy.1,
        wx.2.1, wy.2.1, wx.2.2.1, wy.2.2.1, wx.2.2.2, wy.2.2.2,
        Bool.and_comm y.isinf x.iszero, hbad', hinf, Bool.false_eq_true, ↓reduceIte]
    have hres : result = if z.isinf && s != z.signbit then invalidFloat _ else Fl.inf s := by
      change add_float product Z = _
      rw [hP]
      simp only [add_float, jlAddFloat, approxFinish, floatAdd, (fmaInfParts W s).1,
        wz.1, (fmaInfParts W s).2.1, wz.2.1, (fmaInfParts W s).2.2.2, wz.2.2.2,
        Bool.false_eq_true, ↓reduceIte]
    change (if z.isinf && s != z.signbit then out.isnan = true else out = Fl.inf s)
    split
    next he =>
      apply nanResult
      rw [hres, if_pos he]
      rcases hT with rfl | rfl <;> decide
    next he => exact infResult s (hres.trans (if_neg he)) (Or.inr hP)
  rw [if_neg hinf]
  have hab := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hinf)
  have hxf := fmaFiniteOfCases x hxn hab.1
  have hyf := fmaFiniteOfCases y hyn hab.2
  have hzf : z.isfinite = false := by simpa only [hxf, hyf, Bool.true_and] using hfin
  have hzi : z.isinf = true := by
    cases hi : z.isinf
    · have hc := fmaFiniteOfCases z hzn hi
      rw [hzf] at hc
      cases hc
    · rfl
  rw [if_pos hzi]
  have hp : product.isfinite = true := by
    change (mul_float X Y).isfinite = true
    rw [mul_float, jlMulFloat, approxFinish, hX, hY]
    rcases hT with rfl | rfl
    · exact (fmaSmallWidenFinite .f16 x y hxf hyf).2.2
    · exact (fmaSmallWidenFinite .f32 x y hxf hyf).2.2
  have hz' : Z = Fl.inf z.signbit := by
    have := fmaInfRepr W Z (wz.2.1.trans hzi)
    rwa [wz.2.2.2] at this
  have hres : result = Fl.inf z.signbit := by
    obtain ⟨hpn, hpi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags product hp
    change add_float product Z = _
    rw [hz']
    simp only [add_float, jlAddFloat, approxFinish, floatAdd, hpn, hpi,
      (fmaInfParts W z.signbit).1, (fmaInfParts W z.signbit).2.1, Bool.false_eq_true, ↓reduceIte]
  exact (infResult _ hres (Or.inl hp)).trans (fmaInfRepr T z hzi).symm

theorem fmaSingleRounding_iff_finite :
    JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRounding ↔
      JuliaLean.Proofs.base.floatfuncs.FmaCorrectSourceBound := by
  refine ⟨JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRounding_implies_FmaCorrectSourceBound, ?_⟩
  intro finite
  intro machine T x y z
  change fmaResultSpec T x y z (JuliaLean.base.floatfuncs.fma_IEEEFloat
    (JuliaLean.Bindings.base.math.floatFmaOps machine) x y z)
  by_cases hw : JuliaLean.Bindings.base.math.haveFma machine T = true
  · exact fmaHardwareSingleRounding machine T x y z hw
  by_cases hfin : (x.isfinite && y.isfinite && z.isfinite) = true
  · obtain ⟨hxy, hz⟩ := Bool.and_eq_true_iff.mp hfin
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hxy
    obtain ⟨hxn, hxi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags x hx
    obtain ⟨hyn, hyi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags y hy
    obtain ⟨hzn, hzi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags z hz
    simpa only [fmaResultSpec, hxn, hyn, hzn, hxi, hyi, hzi, Bool.false_or, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ite_false] using finite machine T x y z hx hy hz
  have hnonfinite := Bool.eq_false_iff.mpr hfin
  have hs := Bool.eq_false_iff.mpr hw
  cases T with
  | f16 =>
    simpa only [JuliaLean.base.floatfuncs.fma_IEEEFloat, JuliaLean.Bindings.base.math.floatFmaOps,
      hs, Bool.false_eq_true, ite_false, JuliaLean.Bindings.base.math.smallFma16Ops,
      fmaConcreteSmallOps, JuliaLean.base.floatfuncs.smallWidenedType, widen_Float16] using
      fmaSmallNonfinite .f16 (.inl rfl) x y z hnonfinite
  | f32 =>
    simpa only [JuliaLean.base.floatfuncs.fma_IEEEFloat, JuliaLean.Bindings.base.math.floatFmaOps,
      hs, Bool.false_eq_true, ite_false, JuliaLean.Bindings.base.math.smallFma32Ops,
      fmaConcreteSmallOps, JuliaLean.base.floatfuncs.smallWidenedType, widen_Float32] using
      fmaSmallNonfinite .f32 (.inr rfl) x y z hnonfinite
  | f64 => exact fmaFloat64Nonfinite machine x y z hnonfinite

theorem fmaSingleRounding_iff_emulation :
    JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRounding ↔
      ∀ machine : JuliaLean.Bindings.base.math.Machine,
        JuliaLean.Derived.Topic8.Group12.FmaEmulationObligations
          (JuliaLean.Bindings.base.math.floatFmaOps machine) := by
  rw [fmaSingleRounding_iff_finite]
  constructor
  · intro h machine
    exact (JuliaLean.Derived.Topic8.Group12.fmaCorrectIffEmulation _).mp (h machine)
  · intro h machine
    exact (JuliaLean.Derived.Topic8.Group12.fmaCorrectIffEmulation _).mpr (h machine)

theorem fmaSingleRounding_iff_finiteNonzeroEmulation :
    JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRounding ↔
      ∀ (machine : JuliaLean.Bindings.base.math.Machine) (T : FTy) (x y z : FV T),
        JuliaLean.Bindings.base.math.haveFma machine T = false →
        x.isfinite = true → y.isfinite = true → z.isfinite = true →
        x.iszero = false → y.iszero = false →
        (T = .f64 ∨ z.iszero = false) →
        fmaResultSpec T x y z (JuliaLean.base.floatfuncs.fma_IEEEFloat
          (JuliaLean.Bindings.base.math.floatFmaOps machine) x y z) := by
  constructor
  · intro h machine T x y z _ _ _ _ _ _ _
    exact h machine T x y z
  · intro h
    apply fmaSingleRounding_iff_finite.mpr
    intro machine T x y z hx hy hz
    have hs : fmaResultSpec T x y z (JuliaLean.base.floatfuncs.fma_IEEEFloat
        (JuliaLean.Bindings.base.math.floatFmaOps machine) x y z) := by
      by_cases hw : JuliaLean.Bindings.base.math.haveFma machine T = true
      · exact fmaHardwareSingleRounding machine T x y z hw
      have hsw := Bool.eq_false_iff.mpr hw
      by_cases hzero : (x.iszero || y.iszero) = true
      · cases T with
        | f16 =>
          simpa only [JuliaLean.base.floatfuncs.fma_IEEEFloat, JuliaLean.Bindings.base.math.floatFmaOps,
            hsw, Bool.false_eq_true, ite_false, JuliaLean.Bindings.base.math.smallFma16Ops,
            fmaConcreteSmallOps, JuliaLean.base.floatfuncs.smallWidenedType, widen_Float16] using
            fmaSmallZeroProduct .f16 (.inl rfl) x y z hx hy hz hzero
        | f32 =>
          simpa only [JuliaLean.base.floatfuncs.fma_IEEEFloat, JuliaLean.Bindings.base.math.floatFmaOps,
            hsw, Bool.false_eq_true, ite_false, JuliaLean.Bindings.base.math.smallFma32Ops,
            fmaConcreteSmallOps, JuliaLean.base.floatfuncs.smallWidenedType, widen_Float32] using
            fmaSmallZeroProduct .f32 (.inr rfl) x y z hx hy hz hzero
        | f64 => exact fmaFloat64ZeroProduct machine x y z hx hy hz hzero
      obtain ⟨h0x, h0y⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hzero)
      by_cases h0z : z.iszero = true
      · cases T with
        | f16 =>
          simpa only [JuliaLean.base.floatfuncs.fma_IEEEFloat, JuliaLean.Bindings.base.math.floatFmaOps,
            hsw, Bool.false_eq_true, ite_false, JuliaLean.Bindings.base.math.smallFma16Ops,
            fmaConcreteSmallOps, JuliaLean.base.floatfuncs.smallWidenedType, widen_Float16] using
            fmaSmallZeroAddend .f16 (.inl rfl) x y z hx hy h0x h0y h0z
        | f32 =>
          simpa only [JuliaLean.base.floatfuncs.fma_IEEEFloat, JuliaLean.Bindings.base.math.floatFmaOps,
            hsw, Bool.false_eq_true, ite_false, JuliaLean.Bindings.base.math.smallFma32Ops,
            fmaConcreteSmallOps, JuliaLean.base.floatfuncs.smallWidenedType, widen_Float32] using
            fmaSmallZeroAddend .f32 (.inr rfl) x y z hx hy h0x h0y h0z
        | f64 => exact h machine .f64 x y z hsw hx hy hz h0x h0y (Or.inl rfl)
      exact h machine T x y z hsw hx hy hz h0x h0y (Or.inr (Bool.eq_false_iff.mpr h0z))
    obtain ⟨hxn, hxi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags x hx
    obtain ⟨hyn, hyi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags y hy
    obtain ⟨hzn, hzi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags z hz
    simpa only [fmaResultSpec, hxn, hyn, hzn, hxi, hyi, hzi, Bool.false_or, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ite_false] using hs

theorem fmaSingleRounding_iff_uncancelledEmulation :
    JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRounding ↔
      ∀ (machine : JuliaLean.Bindings.base.math.Machine) (T : FTy) (x y z : FV T),
        JuliaLean.Bindings.base.math.haveFma machine T = false →
        x.isfinite = true → y.isfinite = true → z.isfinite = true →
        x.iszero = false → y.iszero = false →
        (T = .f64 ∨ (z.iszero = false ∧ x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
          z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int) ≠ 0)) →
        fmaResultSpec T x y z (JuliaLean.base.floatfuncs.fma_IEEEFloat
          (JuliaLean.Bindings.base.math.floatFmaOps machine) x y z) := by
  constructor
  · intro h machine T x y z _ _ _ _ _ _ _
    exact h machine T x y z
  · intro h
    apply fmaSingleRounding_iff_finiteNonzeroEmulation.mpr
    intro machine T x y z hw hx hy hz h0x h0y hT
    rcases hT with rfl | h0z
    · exact h machine .f64 x y z hw hx hy hz h0x h0y (Or.inl rfl)
    by_cases hc : x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
        z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int) = 0
    · cases T with
      | f16 =>
        simpa only [JuliaLean.base.floatfuncs.fma_IEEEFloat, JuliaLean.Bindings.base.math.floatFmaOps,
          hw, Bool.false_eq_true, ite_false, JuliaLean.Bindings.base.math.smallFma16Ops,
          fmaConcreteSmallOps, JuliaLean.base.floatfuncs.smallWidenedType, widen_Float16] using
          fmaSmallExactCancellation .f16 (.inl rfl) x y z hx hy hz h0z hc
      | f32 =>
        simpa only [JuliaLean.base.floatfuncs.fma_IEEEFloat, JuliaLean.Bindings.base.math.floatFmaOps,
          hw, Bool.false_eq_true, ite_false, JuliaLean.Bindings.base.math.smallFma32Ops,
          fmaConcreteSmallOps, JuliaLean.base.floatfuncs.smallWidenedType, widen_Float32] using
          fmaSmallExactCancellation .f32 (.inr rfl) x y z hx hy hz h0z hc
      | f64 => exact h machine .f64 x y z hw hx hy hz h0x h0y (Or.inl rfl)
    · exact h machine T x y z hw hx hy hz h0x h0y (Or.inr ⟨h0z, hc⟩)

open JuliaLean.Bindings.base.math in
theorem fmaFloat64SoftwareOpsEq (m₁ m₂ : Machine)
    (h₁ : haveFma m₁ .f64 = false) (h₂ : haveFma m₂ .f64 = false) :
    fma64Ops m₁ = fma64Ops m₂ := by
  have hld (x : FV .f64) (e : Int) : ldexp64 m₁ x e = ldexp64 m₂ x e := by
    simp only [ldexp64, JuliaLean.base.math.ldexp, JuliaLean.base.math.ldexpSource, ieeeOpsWith]
  have hscale : (fun (x : FV .f64) (e : JInt .i64) => ldexp64 m₁ x e.val) =
      (fun (x : FV .f64) (e : JInt .i64) => ldexp64 m₂ x e.val) := by
    funext x e
    exact hld x e.val
  unfold fma64Ops
  rw [h₁, h₂, hscale]

open JuliaLean.base.twiceprecision JuliaLean.base.int JuliaLean.Proofs.base.int in
private theorem fmaSplitTruncateWord (x : FV .f64) :
    (truncbitsF64 x (JInt.wrap .i64 27)).toBits = x.toBits / 2^27 * 2^27 := by
  let mask := shl_Int (typemax .u64) (JInt.wrap .i64 27)
  have hm : pattern mask = 2^64 - 2^27 := by decide
  have hx : x.toBits < 2^64 := x.bits.isLt
  have hp : pattern (reinterpret_Unsigned_Float64 x) = x.toBits := by
    unfold reinterpret_Unsigned_Float64 reinterpret_Int_Float bitcast_from_float bitcastFloat jlBitcast
    rw [pattern_toJInt, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hx
  change (bitcast_to_float .f64 (band mask (reinterpret_Unsigned_Float64 x))).toBits = _
  unfold bitcast_to_float jlBitcast
  rw [approxBitsOfBits, ← pattern_fromJInt, pattern_band, hm, hp]
  change ((2^64 - 2^27) &&& x.toBits) % 2^64 = _
  have hland : (2^64 - 2^27) &&& x.toBits = x.toBits / 2^27 * 2^27 := by
    have hmBit : ∀ i : Fin 64,
        (2^64 - 2^27 : Nat).testBit i.val = decide (27 ≤ i.val) := by decide
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 64
    · rw [hmBit ⟨i, hi⟩]
      by_cases h : 27 ≤ i
      · simp only [h, decide_true, Bool.true_and, Nat.sub_add_cancel h]
      · simp only [h, decide_false, Bool.false_and]
    · have hx' : x.toBits < 2^i :=
        Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      have hi' : 27 ≤ i := by omega
      simp only [Nat.testBit_lt_two_pow hx', Bool.and_false, hi', decide_true, Nat.sub_add_cancel hi']
  rw [hland, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hx)]

open JuliaLean.base.twiceprecision in
theorem fmaSplitTruncateFields (x : FV .f64) :
    let hi := truncbitsF64 x (JInt.wrap .i64 27)
    hi.signbit = x.signbit ∧ hi.expField = x.expField ∧
      hi.frac = x.frac / 2^27 * 2^27 := by
  dsimp only
  let hi := truncbitsF64 x (JInt.wrap .i64 27)
  have h := fmaSplitTruncateWord x
  change hi.toBits = x.toBits / 2^27 * 2^27 at h
  have hb : x.toBits < 2^64 := x.bits.isLt
  refine ⟨?_, ?_, ?_⟩
  · change decide (2^63 ≤ hi.toBits) = decide (2^63 ≤ x.toBits)
    rw [h]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · change (hi.toBits / 2^52) % 2^11 = (x.toBits / 2^52) % 2^11
    rw [h]
    omega
  · change hi.toBits % 2^52 = (x.toBits % 2^52) / 2^27 * 2^27
    rw [h]
    omega

open JuliaLean.base.twiceprecision JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.base.math (mfFiniteKeyMax mfReprKey mfSubKey) in
theorem fmaSplitFloat64Exact (m : JuliaLean.Bindings.base.math.Machine) (x : FV .f64)
    (hx : x.isfinite = true) :
    let split := JuliaLean.base.floatfuncs.splitbits_Float64
      (JuliaLean.Bindings.base.math.fma64Ops m).truncbits x
    split.1.isfinite = true ∧ split.2.isfinite = true ∧
      split.2.key = signed x.signbit (x.frac % 2^27 * 2^(x.expField-1)) ∧
      split.1.key + split.2.key = x.key := by
  let hi := truncbitsF64 x (JInt.wrap .i64 27)
  let lo := sub_float x hi
  obtain ⟨hs, he, hf⟩ := fmaSplitTruncateFields x
  change hi.signbit = x.signbit at hs
  change hi.expField = x.expField at he
  change hi.frac = x.frac / 2^27 * 2^27 at hf
  have hfin : hi.isfinite = true := by simpa only [Fl.isfinite, he] using hx
  let p := 2^(x.expField-1)
  let r := x.frac % 2^27
  let B := if x.expField = 0 then 0 else 2^52
  have hMx : JuliaLean.Proofs.base.float.magKey FTy.f64.fmt x.magnitude = (x.frac+B)*p := by
    unfold JuliaLean.Proofs.base.float.magKey
    rw [← Fl.expField_eq, ← Fl.frac_eq]
    rfl
  have hMhi : JuliaLean.Proofs.base.float.magKey FTy.f64.fmt hi.magnitude = (hi.frac+B)*p := by
    unfold JuliaLean.Proofs.base.float.magKey
    rw [← Fl.expField_eq, ← Fl.frac_eq, he]
    rfl
  have hd : (x.frac+B)*p = (hi.frac+B)*p + r*p := by
    rw [← Nat.add_mul, hf]
    dsimp only [r]
    congr 1
    omega
  have hdiff : x.key - hi.key = signed x.signbit (r*p) := by
    rw [Fl.key, Fl.key, hs, hMx, hMhi, hd, Int.natCast_add]
    cases x.signbit <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hbound := mfFiniteKeyMax x hx
  rw [hMx, hd] at hbound
  have hrep := mfReprKey .f64 (r*p) r (x.expField-1) rfl
    (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^27)) (by decide))
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbound)
  rw [← signed_natAbs x.signbit (r*p), ← hdiff] at hrep
  have hsub : lo.isfinite = true ∧ lo.key = x.key-hi.key := mfSubKey x hi hx hfin hrep
  change hi.isfinite = true ∧ lo.isfinite = true ∧
    lo.key = signed x.signbit (r*p) ∧ hi.key + lo.key = x.key
  exact ⟨hfin, hsub.1, hsub.2.trans hdiff, by rw [hsub.2]; omega⟩

open JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaSignedMul (s t : Bool) (a b : Nat) :
    signed s a * signed t b = signed (s != t) (a*b) := by
  cases s <;> cases t <;> simp [signed, Int.natCast_mul, Int.neg_mul, Int.mul_neg]

open JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.base.math (mfMulKey mfReprKey) in
private theorem fmaMulSplitKeys (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (s t : Bool) (a b i j : Nat)
    (hX : x.key = signed s (a*2^i)) (hY : y.key = signed t (b*2^j))
    (hscale : 1074 ≤ i+j) (hsig : a*b < 2^53)
    (hcap : a*b*2^(i+j-1074) < 2^2098) :
    (mul_float x y).isfinite = true ∧
      (mul_float x y).key = signed (s != t) (a*b*2^(i+j-1074)) := by
  let k := signed (s != t) (a*b*2^(i+j-1074))
  have hrepr := mfReprKey .f64 (a*b*2^(i+j-1074)) (a*b) (i+j-1074)
    rfl hsig (show a*b*2^(i+j-1074) < 2^2098 from hcap)
  have hkey : x.key*y.key = k * (FTy.f64.fmt.den : Int) := by
    rw [hX, hY, fmaSignedMul]
    change signed (s != t) ((a*2^i)*(b*2^j)) = k*((2^1074 : Nat) : Int)
    dsimp only [k]
    rw [signed_mul]
    congr 1
    calc
      (a*2^i)*(b*2^j) = (a*b)*2^(i+j) := by rw [Nat.pow_add]; ac_rfl
      _ = (a*b*2^(i+j-1074))*2^1074 := by
        rw [Nat.mul_assoc (a*b), ← Nat.pow_add, Nat.sub_add_cancel hscale]
  apply mfMulKey x y hx hy k hkey
  simpa only [k, signed_natAbs] using hrepr

open JuliaLean.base.twiceprecision JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaSplitHighKey (x : FV .f64) :
    let hi := truncbitsF64 x (JInt.wrap .i64 27)
    let a := x.frac / 2^27 + if x.expField = 0 then 0 else 2^25
    let e := x.expField-1+27
    (hi.isfinite = x.isfinite) ∧ a < 2^26 ∧ hi.key = signed x.signbit (a*2^e) := by
  dsimp only
  let hi := truncbitsF64 x (JInt.wrap .i64 27)
  obtain ⟨hs, he, hf⟩ := fmaSplitTruncateFields x
  change hi.signbit = x.signbit at hs
  change hi.expField = x.expField at he
  change hi.frac = x.frac / 2^27 * 2^27 at hf
  have hfrac : x.frac < 2^52 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_⟩
  · change hi.isfinite = x.isfinite
    simp only [Fl.isfinite, he]
  · split <;> omega
  · unfold Fl.key JuliaLean.Proofs.base.float.magKey
    rw [hs, ← Fl.expField_eq, ← Fl.frac_eq, he, hf]
    rw [Nat.pow_add]
    have hB : (if x.expField = 0 then 0 else 2^FTy.f64.fmt.sb) =
        (if x.expField = 0 then 0 else 2^25)*2^27 := by
      split <;> simp
    rw [hB, ← Nat.add_mul]
    change signed x.signbit _ = signed x.signbit _
    congr 1
    ac_rfl

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (splitbits_Float64) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs) in
private theorem fma64SplitBounds (m : Machine) (x : FV .f64) (hx : x.isfinite = true) :
    let p := splitbits_Float64 (fma64Ops m).truncbits x
    p.1.isfinite = true ∧ p.2.isfinite = true ∧
      p.1.key.natAbs ≤ x.key.natAbs ∧ p.2.key.natAbs ≤ x.key.natAbs := by
  let p := splitbits_Float64 (fma64Ops m).truncbits x
  obtain ⟨hf, hg, hlo, hsum⟩ := fmaSplitFloat64Exact m x hx
  obtain ⟨_, _, hhi⟩ := fmaSplitHighKey x
  let a := (x.frac / 2^27 + if x.expField = 0 then 0 else 2^25)*2^(x.expField-1+27)
  let b := x.frac % 2^27 * 2^(x.expField-1)
  change p.1.key = signed x.signbit a at hhi
  change p.2.key = signed x.signbit b at hlo
  change p.1.key+p.2.key = x.key at hsum
  have hSigned (s : Bool) : (signed s a+signed s b).natAbs = a+b := by
    cases s
    · change ((a : Int)+(b : Int)).natAbs = a+b
      rw [← Int.natCast_add, Int.natAbs_natCast]
    · change (-(a : Int)+(-(b : Int))).natAbs = a+b
      rw [← Int.neg_add, ← Int.natCast_add, Int.natAbs_neg, Int.natAbs_natCast]
  have hSumAbs : a+b = x.key.natAbs := by
    have h := congrArg Int.natAbs hsum
    rwa [hhi, hlo, hSigned] at h
  refine ⟨hf, hg, ?_, ?_⟩
  · change p.1.key.natAbs ≤ x.key.natAbs
    rw [hhi, signed_natAbs]
    omega
  · change p.2.key.natAbs ≤ x.key.natAbs
    rw [hlo, signed_natAbs]
    omega

open JuliaLean.base.twiceprecision JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaSplitHighProduct (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    let a := x.frac / 2^27 + if x.expField = 0 then 0 else 2^25
    let b := y.frac / 2^27 + if y.expField = 0 then 0 else 2^25
    let i := x.expField-1+27
    let j := y.expField-1+27
    let p := mul_float (truncbitsF64 x (JInt.wrap .i64 27)) (truncbitsF64 y (JInt.wrap .i64 27))
    1074 ≤ i+j → a*b*2^(i+j-1074) < 2^2098 →
    p.isfinite = true ∧ p.key = signed (x.signbit != y.signbit) (a*b*2^(i+j-1074)) := by
  dsimp only
  intro hs hc
  obtain ⟨hfX, hX, hkX⟩ := fmaSplitHighKey x
  obtain ⟨hfY, hY, hkY⟩ := fmaSplitHighKey y
  apply fmaMulSplitKeys _ _ (hfX.trans hx) (hfY.trans hy) _ _ _ _ _ _ hkX hkY hs _ hc
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hX) (Nat.le_of_lt hY)) (by decide)

open JuliaLean.base.twiceprecision JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaSplitCrossProduct (m : JuliaLean.Bindings.base.math.Machine)
    (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    let a := x.frac / 2^27 + if x.expField = 0 then 0 else 2^25
    let b := y.frac % 2^27
    let i := x.expField-1+27
    let j := y.expField-1
    let yl := (JuliaLean.base.floatfuncs.splitbits_Float64
      (JuliaLean.Bindings.base.math.fma64Ops m).truncbits y).2
    let p := mul_float (truncbitsF64 x (JInt.wrap .i64 27)) yl
    1074 ≤ i+j → a*b*2^(i+j-1074) < 2^2098 →
    p.isfinite = true ∧ p.key = signed (x.signbit != y.signbit) (a*b*2^(i+j-1074)) := by
  dsimp only
  intro hs hc
  obtain ⟨hfX, hX, hkX⟩ := fmaSplitHighKey x
  obtain ⟨_, hfY, hkY, _⟩ := fmaSplitFloat64Exact m y hy
  apply fmaMulSplitKeys _ _ (hfX.trans hx) hfY _ _ _ _ _ _ hkX hkY hs _ hc
  have hY := Nat.mod_lt y.frac (by decide : 0 < 2^27)
  have hle := Nat.mul_lt_mul_of_pos_right hX (Nat.two_pow_pos 27)
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_lt hY)
    _ < 2^53 := hle

open JuliaLean.Proofs.base.math (mfKeyNatAbs mfModPowSplit) in
private theorem fmaLowTailGrid (v : FV .f64) (r e : Nat)
    (hr : r < 2^27) (he : 26 ≤ e) (hv : v.key.natAbs = r*2^e) :
    ∃ c : Nat, c ≤ 1 ∧ v.frac % 2^27 * 2^(v.expField-1) = c*2^e := by
  let k := v.expField-1
  let b : Nat := if v.expField = 0 then 0 else 2^52
  have hkey : (v.frac+b)*2^k = r*2^e := by
    rw [← hv, mfKeyNatAbs, JuliaLean.Proofs.base.float.magKey, ← Fl.expField_eq, ← Fl.frac_eq]
    rfl
  have hk : 26+k ≤ e := by
    by_cases hz : v.expField = 0
    · simpa only [k, hz, Nat.zero_sub, Nat.add_zero] using he
    · apply Nat.le_of_not_gt
      intro hn
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 25+k by omega)
      have hlow : 2^52*2^k ≤ (v.frac+b)*2^k :=
        Nat.mul_le_mul_right _ (by simp only [b, if_neg hz]; omega)
      have hhigh : r*2^e < 2^52*2^k := calc
        _ < 2^27*2^e := Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos _)
        _ ≤ 2^27*2^(25+k) := Nat.mul_le_mul_left _ hp
        _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc]
      omega
  have hb : b % 2^27 = 0 := by
    dsimp only [b]
    split <;> decide
  have hmod : (r*2^e) % 2^(27+k) = v.frac % 2^27 * 2^k := by
    rw [← hkey, Nat.pow_add, Nat.mul_mod_mul_right, Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod]
  change ∃ c : Nat, c ≤ 1 ∧ v.frac % 2^27 * 2^k = c*2^e
  rw [← hmod, mfModPowSplit]
  by_cases hed : 27+k ≤ e
  · exact ⟨0, by decide, by rw [if_pos hed]⟩
  · have hdiff : 27+k-e = 1 := by omega
    refine ⟨r % 2, ?_, ?_⟩
    · have := Nat.mod_lt r (by decide : 0 < 2)
      omega
    · rw [if_neg hed, hdiff]

open JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaSplitTailProduct (m : JuliaLean.Bindings.base.math.Machine)
    (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    let split := JuliaLean.base.floatfuncs.splitbits_Float64
      (JuliaLean.Bindings.base.math.fma64Ops m).truncbits
    let xl := (split x).2
    let yl := (split y).2
    let v := (split yl).2
    let a := x.frac % 2^27
    let i := x.expField-1
    let j := y.expField-1
    26 ≤ j → 1074 ≤ i+j → a*2^(i+j-1074) < 2^2098 →
    ∃ b : Nat, b ≤ 1 ∧ (mul_float xl v).isfinite = true ∧
      (mul_float xl v).key = signed (x.signbit != yl.signbit) (a*b*2^(i+j-1074)) := by
  dsimp only
  intro he hs hc
  let split := JuliaLean.base.floatfuncs.splitbits_Float64
    (JuliaLean.Bindings.base.math.fma64Ops m).truncbits
  let yl := (split y).2
  obtain ⟨_, hX, hkX, _⟩ := fmaSplitFloat64Exact m x hx
  obtain ⟨_, hY, hkY, _⟩ := fmaSplitFloat64Exact m y hy
  obtain ⟨_, hV, hkV, _⟩ := fmaSplitFloat64Exact m yl hY
  obtain ⟨b, hb, hgrid⟩ := fmaLowTailGrid yl (y.frac % 2^27) (y.expField-1)
    (Nat.mod_lt _ (by decide)) he (by rw [hkY, signed_natAbs])
  change (split yl).2.key = signed yl.signbit (yl.frac % 2^27 * 2^(yl.expField-1)) at hkV
  rw [hgrid] at hkV
  have hc' : (x.frac % 2^27)*b*2^(x.expField-1+(y.expField-1)-1074) < 2^2098 :=
    Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (x.frac % 2^27) hb))
      hc
  refine ⟨b, hb, ?_⟩
  apply fmaMulSplitKeys _ _ hX hV _ _ _ _ _ _ hkX hkV hs _ hc'
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) (by
    rw [Nat.mul_one]
    exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^27)) (by decide))

private theorem fmaDekkerResidualBounds (xh xl yh yl tail : Nat) (err : Int)
    (hX : xh+xl < 2^53) (hY : yh+yl < 2^53)
    (hxh : 2^52 ≤ xh) (hyh : 2^52 ≤ yh)
    (hxl : xl < 2^27) (hyl : yl < 2^27) (htail : tail ≤ 1)
    (he : err.natAbs ≤ 2^52) :
    let hh : Int := (xh*yh : Nat)
    let lh : Int := (xl*yh : Nat)
    let hl : Int := (xh*yl : Nat)
    let p : Int := ((xh+xl)*(yh+yl) : Nat)
    let q := p+err
    q ≤ 2*hh ∧ hh ≤ 2*q ∧
    (q-hh-lh).natAbs < 2^80 ∧
    (q-hh-lh-hl).natAbs < 2^55 ∧
    (err+(xl*tail : Nat)).natAbs < 2^53 := by
  dsimp only
  have hh := Nat.mul_le_mul hxh hyh
  have hL := Nat.mul_le_mul (show xl ≤ 2^27-1 by omega) (show yh+yl ≤ 2^53-1 by omega)
  have hR := Nat.mul_le_mul (show xh+xl ≤ 2^53-1 by omega) (show yl ≤ 2^27-1 by omega)
  have hll := Nat.mul_le_mul (show xl ≤ 2^27-1 by omega) (show yl ≤ 2^27-1 by omega)
  have ht := Nat.mul_le_mul_left xl htail
  have hleft : (xh+xl)*(yh+yl) = xh*yh + xh*yl + xl*(yh+yl) := by
    rw [Nat.add_mul, Nat.mul_add xh]
  have hright : (xh+xl)*(yh+yl) = xh*yh + xl*yh + (xh+xl)*yl := by
    rw [Nat.mul_add, Nat.add_mul xh xl yh]
  have hcross : (xh+xl)*yl = xh*yl + xl*yl := Nat.add_mul _ _ _
  omega

open JuliaLean.Proofs.base.math (mfReprKey mfSubKey mfSumScale mfAddRat mfRoundKey) in
private theorem fmaOperationOnGrid (subtract : Bool) (a b : FV .f64)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (c : Int) (k : Nat)
    (hkey : a.key + (if subtract then -1 else 1)*b.key = c*((2^k : Nat) : Int))
    (hc : c.natAbs < 2^53) (hcap : c.natAbs*2^k < 2^2098) :
    let r := if subtract then sub_float a b else add_float a b
    r.isfinite = true ∧ r.key = c*((2^k : Nat) : Int) := by
  have hrep := mfReprKey .f64 (c*((2^k : Nat) : Int)).natAbs c.natAbs k
    (by rw [Int.natAbs_mul, Int.natAbs_natCast])
    hc (by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact hcap)
  cases subtract
  · simp only [Bool.false_eq_true, ite_false, Int.one_mul] at hkey
    change (add_float a b).isfinite = true ∧ (add_float a b).key = _
    obtain ⟨j, hj, hs⟩ := mfSumScale a b ha hb 1
    rw [mfAddRat a b ha hb, hj]
    apply mfRoundKey .f64 _ j _ _ _ hrep
    simpa only [Int.one_mul, hkey] using hs
  · simp only [ite_true, Int.neg_one_mul, ← Int.sub_eq_add_neg] at hkey
    change (sub_float a b).isfinite = true ∧ (sub_float a b).key = _
    rw [← hkey]
    apply mfSubKey a b ha hb
    rw [hkey]
    exact hrep

private theorem fmaGridStep (s subtract : Bool) (k j : Nat) (a b : FV .f64)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (A B C : Int)
    (hcap : 2^82*2^k < 2^2098) :
    let σ : Int := if s then -1 else 1
    let g := σ*((2^k : Nat) : Int)
    let N := A+(if subtract then -1 else 1)*B
    a.key = A*g → b.key = B*g →
    N = C*((2^j : Nat) : Int) → N.natAbs < 2^53*2^j → N.natAbs < 2^82 →
    let out := if subtract then sub_float a b else add_float a b
    out.isfinite = true ∧ out.key = N*g := by
  dsimp only
  let σ : Int := if s then -1 else 1
  let g := σ*((2^k : Nat) : Int)
  let N := A+(if subtract then -1 else 1)*B
  intro ka kb hc hs hlim
  change N = C*((2^j : Nat) : Int) at hc
  change N.natAbs < 2^53*2^j at hs
  change N.natAbs < 2^82 at hlim
  have hσ : σ.natAbs = 1 := by cases s <;> decide
  have hsize : (C*σ).natAbs < 2^53 := by
    simp only [Int.natAbs_mul, hσ, Nat.mul_one]
    rw [hc, Int.natAbs_mul, Int.natAbs_natCast] at hs
    exact Nat.lt_of_mul_lt_mul_right hs
  have hmax : (C*σ).natAbs*2^(j+k) < 2^2098 := by
    rw [hc, Int.natAbs_mul, Int.natAbs_natCast] at hlim
    rw [Int.natAbs_mul, hσ, Nat.mul_one, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hlim (Nat.two_pow_pos k)) hcap
  have hscale : N*g = (C*σ)*((2^(j+k) : Nat) : Int) := by
    rw [hc, Nat.pow_add, Int.natCast_mul]
    dsimp only [g]
    ac_rfl
  have hkey : a.key+(if subtract then -1 else 1)*b.key = (C*σ)*((2^(j+k) : Nat) : Int) := by
    change a.key = A*g at ka
    change b.key = B*g at kb
    rw [ka, kb, ← Int.mul_assoc (if subtract then -1 else 1) B g, ← Int.add_mul]
    exact hscale
  change _ ∧ _ = N*g
  rw [hscale]
  exact fmaOperationOnGrid subtract a b ha hb (C*σ) (j+k) hkey hsize hmax

private theorem fmaDekkerResidualIdentity (P H L M U V Q : Int)
    (h : P = H+L+M+U+V) :
    U-(Q-H-L-M) = -(Q-P+V) ∧ U-(Q-H-L-M)+V = P-Q := by
  constructor <;> omega

private theorem fmaGridDifference (s : Bool) (k j : Nat) (a b : FV .f64)
    (fa : a.isfinite = true) (fb : b.isfinite = true) (A B C : Int)
    (hcap : 2^82*2^k < 2^2098) :
    let g : Int := (if s then -1 else 1)*((2^k : Nat) : Int)
    a.key = A*g → b.key = B*g → A-B = C*((2^j : Nat) : Int) →
    (A-B).natAbs < 2^53*2^j → (A-B).natAbs < 2^82 →
    (sub_float a b).isfinite = true ∧ (sub_float a b).key = (A-B)*g := by
  simpa only [ite_true, Int.neg_one_mul, ← Int.sub_eq_add_neg] using
    fmaGridStep s true k j a b fa fb A B C hcap

private theorem fmaApplyDekkerGrid (s : Bool) (k : Nat) (r hh lh hl llh lll : FV .f64)
    (fr : r.isfinite = true) (fh : hh.isfinite = true) (fl : lh.isfinite = true)
    (fm : hl.isfinite = true) (fu : llh.isfinite = true) (fv : lll.isfinite = true)
    (Q H L M U V C₁ C₂ C₃ : Int) (hcap : 2^82*2^k < 2^2098) :
    let g : Int := (if s then -1 else 1)*((2^k : Nat) : Int)
    r.key = Q*g → hh.key = H*g → lh.key = L*g → hl.key = M*g →
    llh.key = U*g → lll.key = V*g →
    Q-H = C₁*((2^52 : Nat) : Int) →
    Q-H-L = C₂*((2^27 : Nat) : Int) →
    Q-H-L-M = C₃*((2^27 : Nat) : Int) →
    (Q-H).natAbs < 2^82 → (Q-H-L).natAbs < 2^80 → (Q-H-L-M).natAbs < 2^55 →
    (U-(Q-H-L-M)).natAbs < 2^53 → (U-(Q-H-L-M)+V).natAbs < 2^53 →
    let e := add_float (sub_float llh (sub_float (sub_float (sub_float r hh) lh) hl)) lll
    e.isfinite = true ∧ e.key = (U-(Q-H-L-M)+V)*g := by
  dsimp only
  intro kr kh kl km ku kv h₁ h₂ h₃ b₁ b₂ b₃ b₄ b₅
  obtain ⟨f₁, k₁⟩ := fmaGridDifference s k 52 r hh fr fh Q H C₁ hcap kr kh h₁
    (Nat.lt_trans b₁ (by decide)) b₁
  obtain ⟨f₂, k₂⟩ := fmaGridDifference s k 27 _ lh f₁ fl _ L C₂ hcap k₁ kl h₂
    b₂ (Nat.lt_trans b₂ (by decide))
  obtain ⟨f₃, k₃⟩ := fmaGridDifference s k 27 _ hl f₂ fm _ M C₃ hcap k₂ km h₃
    (Nat.lt_trans b₃ (by decide)) (Nat.lt_trans b₃ (by decide))
  obtain ⟨f₄, k₄⟩ := fmaGridDifference s k 0 llh _ fu f₃ U _
    (U-(Q-H-L-M)) hcap ku k₃ (by simp) (by simpa using b₄) (Nat.lt_trans b₄ (by decide))
  have h := fmaGridStep s false k 0 _ lll f₄ fv _ V (U-(Q-H-L-M)+V) hcap k₄ kv
    (by simp) (by simpa using b₅) (by simpa using Nat.lt_trans b₅ (by decide : 2^53 < 2^82))
  simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using h

private theorem fmaDekkerGridCoefficients (q xh xl yh yl : Nat) :
    let Q : Int := (q*2^52 : Nat)
    let H : Int := ((xh*2^27)*(yh*2^27) : Nat)
    let L : Int := (xl*(yh*2^27) : Nat)
    let M : Int := ((xh*2^27)*yl : Nat)
    let c₁ : Int := (q : Int)-4*(xh : Int)*yh
    let c₂ : Int := c₁*2^25-(xl : Int)*yh
    let c₃ : Int := c₂-(xh : Int)*yl
    Q-H = c₁*((2^52 : Nat) : Int) ∧
    Q-H-L = c₂*((2^27 : Nat) : Int) ∧
    Q-H-L-M = c₃*((2^27 : Nat) : Int) := by
  dsimp only
  let Q : Int := (q*2^52 : Nat)
  let H : Int := ((xh*2^27)*(yh*2^27) : Nat)
  let L : Int := (xl*(yh*2^27) : Nat)
  let M : Int := ((xh*2^27)*yl : Nat)
  have hH : H = (xh : Int)*yh*(4*((2^52 : Nat) : Int)) := by
    dsimp only [H]
    rw [show (4 : Int)*((2^52 : Nat) : Int) =
      ((2^27 : Nat) : Int)*((2^27 : Nat) : Int) by decide]
    simp only [Int.natCast_mul]
    ac_rfl
  have hQ : Q-H = ((q : Int)-4*(xh : Int)*yh)*((2^52 : Nat) : Int) := by
    rw [hH]
    dsimp only [Q]
    simp only [Int.natCast_mul, Int.sub_mul]
    ac_rfl
  have hLH : Q-H-L =
      (((q : Int)-4*(xh : Int)*yh)*2^25-(xl : Int)*yh)*((2^27 : Nat) : Int) := by
    rw [hQ, show ((2^52 : Nat) : Int) = 2^25*((2^27 : Nat) : Int) by decide]
    dsimp only [L]
    simp only [Int.natCast_mul, Int.sub_mul]
    ac_rfl
  refine ⟨hQ, hLH, ?_⟩
  change Q-H-L-M = _
  rw [hLH]
  dsimp only [M]
  simp only [Int.natCast_mul, Int.sub_mul]
  ac_rfl

private theorem fmaDekkerIntegerBounds (xh xl yh yl t : Nat) (Q : Int)
    (hX : xh+xl < 2^53) (hY : yh+yl < 2^53)
    (hx : 2^52 ≤ xh) (hy : 2^52 ≤ yh)
    (hxl : xl < 2^27) (hyl : yl < 2^27) (ht : t ≤ 1) (hty : t ≤ yl) :
    let P : Int := ((xh+xl)*(yh+yl) : Nat)
    let H : Int := (xh*yh : Nat)
    let L : Int := (xl*yh : Nat)
    let M : Int := (xh*yl : Nat)
    let U : Int := (xl*(yl-t) : Nat)
    let V : Int := (xl*t : Nat)
    (Q-P).natAbs ≤ 2^52 →
    (Q-H).natAbs < 2^82 ∧ (Q-H-L).natAbs < 2^80 ∧ (Q-H-L-M).natAbs < 2^55 ∧
    (U-(Q-H-L-M)).natAbs < 2^53 ∧ (U-(Q-H-L-M)+V).natAbs < 2^53 ∧
    U-(Q-H-L-M)+V = P-Q := by
  dsimp only
  let P : Int := ((xh+xl)*(yh+yl) : Nat)
  let H : Int := (xh*yh : Nat)
  let L : Int := (xl*yh : Nat)
  let M : Int := (xh*yl : Nat)
  let U : Int := (xl*(yl-t) : Nat)
  let V : Int := (xl*t : Nat)
  intro herr
  have hb := fmaDekkerResidualBounds xh xl yh yl t (Q-P) hX hY hx hy hxl hyl ht herr
  have hq : P+(Q-P) = Q := by
    rw [Int.sub_eq_add_neg, Int.add_comm Q (-P), Int.add_neg_cancel_left]
  have hB2 := hb.2.2.1
  change (P+(Q-P)-H-L).natAbs < 2^80 at hB2
  rw [hq] at hB2
  have hB3 := hb.2.2.2.1
  change (P+(Q-P)-H-L-M).natAbs < 2^55 at hB3
  rw [hq] at hB3
  have hL : L.natAbs < 2^80 := by
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.le_sub_one_of_lt hxl)
        (Nat.le_trans (Nat.le_add_right yh yl) (Nat.le_sub_one_of_lt hY)))
      (by decide : (2^27-1)*(2^53-1) < (2^80 : Nat))
  have hB1 : (Q-H).natAbs < 2^82 := by
    rw [← Int.sub_add_cancel (Q-H) L]
    exact Nat.lt_trans (Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _)
      (Nat.add_lt_add hB2 hL)) (by decide : 2^80+2^80 < 2^82)
  have hsum : P = H+L+M+U+V := by
    change ((xh+xl)*(yh+yl) : Nat) = H+L+M+U+V
    have hu : xl*(yl-t)+xl*t = xl*yl := by rw [← Nat.mul_add, Nat.sub_add_cancel hty]
    have h : (xh+xl)*(yh+yl) = xh*yh+xl*yh+xh*yl+xl*yl := by
      simp only [Nat.add_mul, Nat.mul_add] <;> ac_rfl
    rw [h, ← hu]
    simp only [Int.natCast_add, H, L, M, U, V, Int.add_assoc]
  obtain ⟨hs₁, hs₂⟩ := fmaDekkerResidualIdentity P H L M U V Q hsum
  refine ⟨hB1, hB2, hB3, ?_, ?_, hs₂⟩
  · rw [hs₁, Int.natAbs_neg]
    exact hb.2.2.2.2
  · rw [hs₂, ← Int.neg_sub Q P, Int.natAbs_neg]
    exact Nat.lt_of_le_of_lt herr (by decide)

private theorem fmaDekkerIntegerGrid (xh xl yh yl t q : Nat)
    (hX : xh*2^27+xl < 2^53) (hY : yh*2^27+yl < 2^53)
    (hx : 2^52 ≤ xh*2^27) (hy : 2^52 ≤ yh*2^27)
    (hxl : xl < 2^27) (hyl : yl < 2^27) (ht : t ≤ 1) (hty : t ≤ yl) :
    let P : Int := ((xh*2^27+xl)*(yh*2^27+yl) : Nat)
    let Q : Int := (q*2^52 : Nat)
    let H : Int := ((xh*2^27)*(yh*2^27) : Nat)
    let L : Int := (xl*(yh*2^27) : Nat)
    let M : Int := ((xh*2^27)*yl : Nat)
    let U : Int := (xl*(yl-t) : Nat)
    let V : Int := (xl*t : Nat)
    (Q-P).natAbs ≤ 2^52 →
    ∃ C₁ C₂ C₃ : Int,
      Q-H = C₁*((2^52 : Nat) : Int) ∧
      Q-H-L = C₂*((2^27 : Nat) : Int) ∧
      Q-H-L-M = C₃*((2^27 : Nat) : Int) ∧
      (Q-H).natAbs < 2^82 ∧ (Q-H-L).natAbs < 2^80 ∧ (Q-H-L-M).natAbs < 2^55 ∧
      (U-(Q-H-L-M)).natAbs < 2^53 ∧ (U-(Q-H-L-M)+V).natAbs < 2^53 ∧
      U-(Q-H-L-M)+V = P-Q := by
  dsimp only
  intro herr
  obtain ⟨g₁, g₂, g₃⟩ := fmaDekkerGridCoefficients q xh xl yh yl
  have hb := fmaDekkerIntegerBounds (xh*2^27) xl (yh*2^27) yl t
    (q*2^52 : Nat) hX hY hx hy hxl hyl ht hty herr
  let c₁ : Int := (q : Int)-4*(xh : Int)*yh
  let c₂ : Int := c₁*2^25-(xl : Int)*yh
  let c₃ : Int := c₂-(xh : Int)*yl
  exact ⟨c₁, c₂, c₃, g₁, g₂, g₃, hb⟩

theorem fmaDekkerCorrectionOnGrid (s : Bool) (k xh xl yh yl t q : Nat)
    (r hh lh hl llh lll : FV .f64)
    (hr : r.isfinite = true) (hhh : hh.isfinite = true) (hlh : lh.isfinite = true)
    (hhl : hl.isfinite = true) (hllh : llh.isfinite = true) (hlll : lll.isfinite = true)
    (hX : xh*2^27+xl < 2^53) (hY : yh*2^27+yl < 2^53)
    (hx : 2^52 ≤ xh*2^27) (hy : 2^52 ≤ yh*2^27)
    (hxl : xl < 2^27) (hyl : yl < 2^27) (ht : t ≤ 1) (hty : t ≤ yl)
    (hcap : 2^82*2^k < 2^2098) :
    let g : Int := (if s then -1 else 1)*((2^k : Nat) : Int)
    let P : Int := ((xh*2^27+xl)*(yh*2^27+yl) : Nat)
    let Q : Int := (q*2^52 : Nat)
    (Q-P).natAbs ≤ 2^52 →
    r.key = Q*g →
    hh.key = ((xh*2^27)*(yh*2^27) : Nat)*g →
    lh.key = (xl*(yh*2^27) : Nat)*g →
    hl.key = ((xh*2^27)*yl : Nat)*g →
    llh.key = (xl*(yl-t) : Nat)*g →
    lll.key = (xl*t : Nat)*g →
    let e := add_float (sub_float llh (sub_float (sub_float (sub_float r hh) lh) hl)) lll
    e.isfinite = true ∧ e.key = (P-Q)*g := by
  dsimp only
  intro herr kr kh kl km ku kv
  obtain ⟨C₁, C₂, C₃, g₁, g₂, g₃, b₁, b₂, b₃, b₄, b₅, hsum⟩ :=
    fmaDekkerIntegerGrid xh xl yh yl t q hX hY hx hy hxl hyl ht hty herr
  obtain ⟨hf, hk⟩ := fmaApplyDekkerGrid s k r hh lh hl llh lll hr hhh hlh hhl hllh hlll
    _ _ _ _ _ _ C₁ C₂ C₃ hcap kr kh kl km ku kv g₁ g₂ g₃ b₁ b₂ b₃ b₄ b₅
  exact ⟨hf, hk.trans (congrArg (fun n : Int => n*((if s then -1 else 1)*((2^k : Nat) : Int))) hsum)⟩

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Derived.Topic10.Group1.SmallExact
  JuliaLean.Proofs.RemainingGaps.RationalScale in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundQuotient_half_error) in
private theorem fmaNormalizedProductMantissa (s : Bool) (n : Nat)
    (hlo : 2^104 ≤ n) (hhi : n < 2^106) :
    let j := n.log2-52
    let q := Fl.roundQuotient n (2^j)
    52 ≤ j ∧ j ≤ 53 ∧ 2^52 ≤ q ∧ q ≤ 2^53 ∧
    ((q*2^j : Nat) - (n : Int)).natAbs ≤ 2^52 ∧
    (Fl.roundRat (signed s n) (2^104) false : FV .f64) =
      Fl.packRounded s q ((j : Int)-104) := by
  dsimp only
  let j := n.log2-52
  let q := Fl.roundQuotient n (2^j)
  have hn : n ≠ 0 := by omega
  have hlog₀ := (Nat.le_log2 hn).2 hlo
  have hlog₁ := (Nat.log2_lt hn).2 hhi
  have hj₀ : 52 ≤ j := by dsimp only [j]; omega
  have hj₁ : j ≤ 53 := by dsimp only [j]; omega
  have hlog : n.log2 = j+52 := by dsimp only [j]; omega
  have hp := Nat.two_pow_pos j
  have hq₀ : 2^52 ≤ q := roundQuotient_ge_of_le _ _ _ hp (by
    rw [← Nat.pow_add, ← hlog]
    exact Nat.log2_self_le hn)
  have hq₁ : q ≤ 2^53 := roundQuotient_le_of_lt _ _ _ hp (by
    rw [← Nat.pow_add, show j+53 = n.log2+1 by omega]
    exact Nat.lt_log2_self)
  have he := roundQuotient_half_error n (2^j) hp
  have hd : 2^j ≤ 2^53 := Nat.pow_le_pow_right (by decide) hj₁
  change 2*n ≤ (2*q+1)*2^j ∧ 2*q*2^j ≤ 2*n+2^j at he
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at he
  have herr : ((q*2^j : Nat)-(n : Int)).natAbs ≤ 2^52 := by
    generalize q*2^j = w at he ⊢
    omega
  refine ⟨hj₀, hj₁, hq₀, hq₁, herr, ?_⟩
  have hE : Fl.floorLog2Rat n (2^104) = (j : Int)-52 :=
    (floorLog2Rat_pow n 104 hn).trans (by omega)
  have hk : max ((j : Int)-52 - FTy.f64.fmt.sb)
      (1 - (FTy.f64.fmt.bias : Int) - FTy.f64.fmt.sb) = (j : Int)-104 := by
    change max ((j : Int)-52-52) (1-1023-52) = (j : Int)-104
    omega
  have hpos : 0 < n := by omega
  have hsign := signed_negative s n hpos
  have hnon : signed s n ≠ 0 := by
    intro h
    have := congrArg Int.natAbs h
    rw [signed_natAbs] at this
    omega
  have hz : ¬ (0 : Int) ≤ (j : Int)-104 := by omega
  have he0 : ¬ (j : Int)-52 ≥ (FTy.f64.fmt.emax : Int)-FTy.f64.fmt.bias := by
    change ¬ (j : Int)-52 ≥ 1024
    omega
  have he1 : ¬ (j : Int)-52 < -((FTy.f64.fmt.bias : Int)+FTy.f64.fmt.sb)-1 := by
    change ¬ (j : Int)-52 < -1076
    omega
  unfold Fl.roundRat
  simp only [beq_iff_eq, show (2^104 : Nat) ≠ 0 by decide, hnon, ite_false,
    signed_natAbs, hsign, hE, he0, he1, hk, hz]
  have hden : 2^104 = 2^j*2^(-((j : Int)-104)).toNat := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hden, floatCheckRoundQuotientScale _ _ _ (Nat.two_pow_pos _)]

open JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.RemainingGaps.DecodedPacking (packRounded_value signedMantissa) in
private theorem fmaNormalizedPackedKey (s : Bool) (q j : Nat)
    (hj : 52 ≤ j ∧ j ≤ 53) (hq : 2^52 ≤ q ∧ q ≤ 2^53)
    (hf : (Fl.packRounded s q ((j : Int)-104) : FV .f64).isfinite = true) :
    (Fl.packRounded s q ((j : Int)-104) : FV .f64).key = signed s (q*2^(j+970)) := by
  let r : FV .f64 := Fl.packRounded s q ((j : Int)-104)
  obtain ⟨hd, hkey⟩ := Fl.toRat_key (JuliaLean.Promotion.good_double) r hf
  have hnegative : ((j : Int)-104).toNat = 0 := by omega
  have hexp : (-((j : Int)-104)).toNat = 104-j := by omega
  have hr := packRounded_value (f := FTy.f64.fmt) s q ((j : Int)-104) hq.2
    (by change -1074 ≤ (j : Int)-104; omega)
    (by change (j : Int)-104+1+1023+52 < 2047; omega) (Or.inl hq.1)
  change r.toRat.1 * ((2^(-((j : Int)-104)).toNat : Nat) : Int) =
    signedMantissa s q * ((2^((j : Int)-104).toNat : Nat) : Int) * r.toRat.2 at hr
  rw [hnegative, hexp, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hr
  change r.toRat.1 * ((2^(104-j) : Nat) : Int) = signed s q * r.toRat.2 at hr
  have hden : (FTy.f64.fmt.den : Int) =
      ((2^(104-j) : Nat) : Int)*((2^(j+970) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_add]
    change ((2^1074 : Nat) : Int) = ((2^(104-j+(j+970)) : Nat) : Int)
    rw [show 104-j+(j+970) = 1074 by omega]
  change r.key = _
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hd))
  calc
    r.key * (r.toRat.2 : Int) = r.toRat.1 * (FTy.f64.fmt.den : Int) := hkey.symm
    _ = (r.toRat.1*((2^(104-j) : Nat) : Int))*((2^(j+970) : Nat) : Int) := by
      rw [hden, Int.mul_assoc]
    _ = signed s (q*2^(j+970))*(r.toRat.2 : Int) := by
      rw [hr, ← signed_mul s q (2^(j+970)), Int.mul_assoc, Int.mul_assoc,
        Int.mul_comm (r.toRat.2 : Int)]

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.base.math (mfMulRat) in
theorem fmaNormalizedProductKey (x y : FV .f64) (hx : x.expField = 1023) (hy : y.expField = 1023) :
    let n : Nat := (x.frac+2^52)*(y.frac+2^52)
    let r := mul_float x y
    ∃ q : Nat, ((q*2^52 : Nat)-(n : Int)).natAbs ≤ 2^52 ∧
      r.isfinite = true ∧ r.key = signed (x.signbit != y.signbit) (q*2^52*2^970) := by
  dsimp only
  let n := (x.frac+2^52)*(y.frac+2^52)
  let s := x.signbit != y.signbit
  let j := n.log2-52
  let q := Fl.roundQuotient n (2^j)
  have hnorm (v : FV .f64) (hv : v.expField = 1023) :
      v.isfinite = true ∧ v.toRat = (signed v.signbit (v.frac+2^52), 2^52) := by
    have hf : v.isfinite = true := by
      simpa only [Fl.isfinite, hv] using (show (1023 != FTy.f64.fmt.emax) = true by decide)
    refine ⟨hf, ?_⟩
    unfold Fl.toRat
    simp only [hf, hv, Bool.not_true, Bool.false_eq_true, ite_false]
    rfl
  obtain ⟨hxf, hxt⟩ := hnorm x hx
  obtain ⟨hyf, hyt⟩ := hnorm y hy
  have hxfr : x.frac < 2^52 := Nat.mod_lt _ (by decide)
  have hyfr : y.frac < 2^52 := Nat.mod_lt _ (by decide)
  have hnlo : 2^104 ≤ n := by
    change (2^52 : Nat)*2^52 ≤ n
    exact Nat.mul_le_mul (by omega) (by omega)
  have hnhi : n < 2^106 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (by omega : x.frac+2^52 ≤ 2^53-1) (by omega : y.frac+2^52 ≤ 2^53-1))
    (by decide)
  obtain ⟨hj₀, hj₁, hq₀, hq₁, herr, hpack⟩ := fmaNormalizedProductMantissa s n hnlo hnhi
  have hr := mfMulRat x y hxf hyf
  rw [hxt, hyt] at hr
  dsimp only at hr
  rw [fmaSignedMul] at hr
  change mul_float x y = Fl.roundRat (signed s n) (2^104) s at hr
  have hs0 : signed s n ≠ 0 := by
    intro h
    have := congrArg Int.natAbs h
    rw [signed_natAbs] at this
    omega
  have hz : (Fl.roundRat (signed s n) (2^104) s : FV .f64) =
      Fl.roundRat (signed s n) (2^104) false :=
    floatCheckFlRoundRatZeroSign FTy.f64.fmt _ _ s false hs0
  rw [hz] at hr
  have hlog : Fl.floorLog2Rat n (2^104) = (j : Int)-52 :=
    (floorLog2Rat_pow n 104 (by omega)).trans (by dsimp only [j]; omega)
  have hf : (mul_float x y).isfinite = true := by
    rw [hr]
    exact (floatCheckFlRoundRatNormal FTy.f64.fmt _ _ false hs0 (by decide)
      (by rw [signed_natAbs, hlog]; change 1 ≤ (j : Int)-52+1023; omega)
      (by rw [signed_natAbs, hlog]; change (j : Int)-52+1023+1 < 2047; omega)).1
  rw [hpack] at hr
  have hk := fmaNormalizedPackedKey s q j ⟨hj₀, hj₁⟩ ⟨hq₀, hq₁⟩ (hr ▸ hf)
  rw [← hr] at hk
  refine ⟨q*2^(j-52), ?_, hf, ?_⟩
  · rw [Nat.mul_assoc q, ← Nat.pow_add, Nat.sub_add_cancel hj₀]
    exact herr
  · rw [Nat.mul_assoc q (2^(j-52)), ← Nat.pow_add, Nat.sub_add_cancel hj₀]
    rw [hk, Nat.mul_assoc q, ← Nat.pow_add]

open JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.RemainingGaps.DecodedPacking (packRounded_value_of_finite signedMantissa) in
open JuliaLean.Proofs.base.float (good_fty) in
private theorem fmaPackedKeyOnGrid (T : FTy) (s : Bool) (q k : Nat)
    (hq : 2^T.fmt.sb ≤ q ∧ q ≤ 2^(T.fmt.sb+1))
    (hf : (Fl.packRounded s q ((k : Int)-(T.fmt.bias+T.fmt.sb-1 : Nat)) : FV T).isfinite = true) :
    (Fl.packRounded s q ((k : Int)-(T.fmt.bias+T.fmt.sb-1 : Nat)) : FV T).key = signed s (q*2^k) := by
  let E := T.fmt.bias+T.fmt.sb-1
  let e : Int := (k : Int)-E
  let r : FV T := Fl.packRounded s q e
  let j := E-(-e).toNat
  have h₁ : (-e).toNat+j = E := by dsimp only [e, j]; omega
  have h₂ : e.toNat+j = k := by dsimp only [e, j]; omega
  obtain ⟨hd, hk⟩ := Fl.toRat_key (good_fty T) r hf
  have hmin : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ e := by
    have hb := (good_fty T).bias_pos
    dsimp only [e, E]
    omega
  have hr := packRounded_value_of_finite (f := T.fmt) s q e hq.2 hmin (Or.inl hq.1) hf
  change r.toRat.1*((2^(-e).toNat : Nat) : Int) =
    signed s q*((2^e.toNat : Nat) : Int)*r.toRat.2 at hr
  have hD : (T.fmt.den : Int) =
      ((2^(-e).toNat : Nat) : Int)*((2^j : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_add, h₁] <;> rfl
  change r.key = _
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hd))
  calc
    _ = r.toRat.1*(T.fmt.den : Int) := hk.symm
    _ = (r.toRat.1*((2^(-e).toNat : Nat) : Int))*((2^j : Nat) : Int) := by
      rw [hD, Int.mul_assoc]
    _ = signed s (q*2^k)*(r.toRat.2 : Int) := by
      rw [hr]
      calc
        _ = (signed s q * (((2^e.toNat : Nat)*2^j : Nat) : Int))*(r.toRat.2 : Int) := by
          simp only [Int.natCast_mul]
          ac_rfl
        _ = _ := by rw [← Nat.pow_add, h₂, signed_mul]

open JuliaLean.Derived.Topic10.Group1 JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
private theorem fmaRoundProductOnGrid (s : Bool) (n k : Nat)
    (hnlo : 2^104 ≤ n) (hnhi : n < 2^106)
    (hf : (Fl.roundRat (signed s (n*2^k)) (2^1074) s : FV .f64).isfinite = true) :
    ∃ q : Nat, ((q*2^52 : Nat)-(n : Int)).natAbs ≤ 2^52 ∧
      (Fl.roundRat (signed s (n*2^k)) (2^1074) s : FV .f64).key =
        signed s (q*2^52*2^k) := by
  let j := n.log2-52
  let q := Fl.roundQuotient n (2^j)
  let u : Int := (k : Int)-1074
  let a := n*2^u.toNat
  let d := 2^(-u).toNat
  let c := 2^(k-u.toNat)
  have hn : 0 < n := by omega
  obtain ⟨hj, _, hqlo, hqhi, herr, _⟩ := fmaNormalizedProductMantissa s n hnlo hnhi
  have hlog : n.log2 = j+52 := by dsimp only [j]; omega
  have he : Fl.floorLog2Rat a d = (j : Int)+52+u := by
    dsimp only [a, d]
    rw [floorLog2Rat_pow _ _ (Nat.ne_of_gt (Nat.mul_pos hn (Nat.two_pow_pos _))),
      log2_mul_pow _ _ (Nat.ne_of_gt hn), hlog]
    omega
  have hc : 0 < c := Nat.two_pow_pos _
  have ha : 0 < a := Nat.mul_pos hn (Nat.two_pow_pos _)
  have hd : 0 < d := Nat.two_pow_pos _
  have hu : u.toNat ≤ k := by dsimp only [u]; omega
  have hnum : signed s a*(c : Int) = signed s (n*2^k) := by
    rw [signed_mul]
    dsimp only [a, c]
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm u.toNat, Nat.sub_add_cancel hu]
  have hden : d*c = 2^1074 := by
    dsimp only [d, c]
    rw [← Nat.pow_add, show (-u).toNat+(k-u.toNat) = 1074 by dsimp only [u]; omega]
  have hround : (Fl.roundRat (signed s (n*2^k)) (2^1074) s : FV .f64) =
      Fl.roundRat (signed s a) d s := by
    rw [← hnum, ← hden]
    exact roundRat_common_factor _ _ _ _ hd hc
  rw [hround] at hf
  have hnon : signed s a ≠ 0 := by
    intro h
    have := congrArg Int.natAbs h
    rw [signed_natAbs, Int.natAbs_zero] at this
    omega
  have hhi : Fl.floorLog2Rat a d < 1024 := by
    by_cases h : Fl.floorLog2Rat a d ≥ 1024
    · have hEq : (Fl.roundRat (signed s a) d s : FV .f64) = Fl.inf s := by
        unfold Fl.roundRat
        simp only [beq_iff_eq, Nat.ne_of_gt hd, hnon, ite_false, signed_natAbs,
          signed_negative s a ha, show 1024 = (FTy.f64.fmt.emax : Int)-FTy.f64.fmt.bias from rfl,
          show Fl.floorLog2Rat a d ≥ (FTy.f64.fmt.emax : Int)-FTy.f64.fmt.bias from h, ite_true]
      have hi : (Fl.inf s : FV .f64).isfinite = false := by cases s <;> decide
      rw [hEq, hi] at hf
      cases hf
    · omega
  have hpack : (Fl.roundRat (signed s a) d s : FV .f64) =
      Fl.packRounded s q (((j+k : Nat) : Int)-1074) := by
    have H := fmaRoundRatOnCoarseGrid FTy.f64.fmt s n 1 u j hn (by decide)
    dsimp only at H
    simp only [Nat.one_mul] at H
    have H' := H hhi (by rw [he]; change -1076 ≤ _; dsimp only [u]; omega)
      (by rw [he]; change max ((j : Int)+52+u-52) (-1074) = u+j; dsimp only [u]; omega)
    have hp : u+(j : Int) = ((j+k : Nat) : Int)-1074 := by dsimp only [u]; omega
    simpa only [hp, q, a, d, JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits.rq,
      Fl.roundQuotient] using H'
  have hkey : (Fl.packRounded s q (((j+k : Nat) : Int)-1074) : FV .f64).key =
      signed s (q*2^(j+k)) :=
    fmaPackedKeyOnGrid .f64 s q (j+k) ⟨hqlo, hqhi⟩ (hpack ▸ hf)
  refine ⟨q*2^(j-52), ?_, ?_⟩
  · rw [Nat.mul_assoc q, ← Nat.pow_add, Nat.sub_add_cancel hj]
    exact herr
  · rw [hround, hpack, hkey, Nat.mul_assoc q (2^(j-52)), ← Nat.pow_add, Nat.sub_add_cancel hj,
      Nat.mul_assoc q, ← Nat.pow_add]

open JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.base.math (mfKeyNatAbs mfSignOfKey) in
private theorem fmaSplitLowPair (m : JuliaLean.Bindings.base.math.Machine)
    (y : FV .f64) (hy : y.isfinite = true) (he : 26 ≤ y.expField-1) :
    let split := JuliaLean.base.floatfuncs.splitbits_Float64
      (JuliaLean.Bindings.base.math.fma64Ops m).truncbits
    let v := (split y).2
    let hi := (split v).1
    let lo := (split v).2
    let r := y.frac % 2^27
    let e := y.expField-1
    v.isfinite = true ∧ hi.isfinite = true ∧ lo.isfinite = true ∧
      ∃ t : Nat, t ≤ 1 ∧ t ≤ r ∧
        hi.key = signed y.signbit ((r-t)*2^e) ∧ lo.key = signed y.signbit (t*2^e) := by
  dsimp only
  let split := JuliaLean.base.floatfuncs.splitbits_Float64
    (JuliaLean.Bindings.base.math.fma64Ops m).truncbits
  let v := (split y).2
  let r := y.frac % 2^27
  let e := y.expField-1
  obtain ⟨_, hv, hk, _⟩ := fmaSplitFloat64Exact m y hy
  change v.key = signed y.signbit (r*2^e) at hk
  obtain ⟨hhi, hlo, htkey, hsum⟩ := fmaSplitFloat64Exact m v hv
  obtain ⟨t, ht, hgrid⟩ := fmaLowTailGrid v r e
    (Nat.mod_lt _ (by decide)) he (by rw [hk, signed_natAbs])
  change (split v).2.key = signed v.signbit (v.frac % 2^27*2^(v.expField-1)) at htkey
  rw [hgrid] at htkey
  have htR : t ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos e)
    rw [← hgrid, ← show v.key.natAbs = r*2^e by rw [hk, signed_natAbs], mfKeyNatAbs]
    unfold JuliaLean.Proofs.base.float.magKey
    rw [← Fl.expField_eq, ← Fl.frac_eq]
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _)
  have hloKey : (split v).2.key = signed y.signbit (t*2^e) := by
    by_cases hz : r = 0
    · have ht0 : t = 0 := by omega
      rw [htkey, ht0, Nat.zero_mul]
      cases v.signbit <;> cases y.signbit <;> rfl
    · have hp := Nat.mul_pos (Nat.pos_of_ne_zero hz) (Nat.two_pow_pos e)
      have hsign : v.signbit = y.signbit := by
        have hm : v.magnitude ≠ 0 := by
          intro h
          have har := mfKeyNatAbs v
          rw [hk, signed_natAbs, h, JuliaLean.Proofs.base.float.magKey_zero] at har
          omega
        rw [mfSignOfKey v hm, hk, signed_negative _ _ hp]
      rw [htkey, hsign]
  refine ⟨hv, hhi, hlo, t, ht, htR, ?_, hloKey⟩
  change (split v).1.key + (split v).2.key = v.key at hsum
  rw [hloKey, hk] at hsum
  have hparts : r*2^e = (r-t)*2^e+t*2^e := by
    rw [← Nat.add_mul, Nat.sub_add_cancel htR]
  rw [hparts] at hsum
  have hsadd (s : Bool) (A B : Nat) : signed s (A+B) = signed s A+signed s B := by
    cases s <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true,
      Int.natCast_add, Int.neg_add]
  rw [hsadd] at hsum
  rw [Int.add_comm ((split v).1.key), Int.add_comm (signed y.signbit ((r-t)*2^e))] at hsum
  exact Int.add_left_cancel hsum

open JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaMulAlignedKeys (x y : FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (s t : Bool) (a b c i e j : Nat)
    (kx : x.key = signed s (a*2^i)) (ky : y.key = signed t (b*2^e))
    (align : c*2^j = b*2^e) (hc : a*c < 2^53) (he : 1074 ≤ i+e)
    (cap : a*b*2^(i+e-1074) < 2^2098) :
    (mul_float x y).isfinite = true ∧
      (mul_float x y).key = signed (s != t) (a*b*2^(i+e-1074)) := by
  by_cases hj : e ≤ j
  · have his : 1074 ≤ i+j := by omega
    have scale (u v w : Nat) (h : 1074 ≤ i+w) :
        (u*v*2^(i+w-1074))*2^1074 = (u*2^i)*(v*2^w) := by
      rw [Nat.mul_assoc (u*v), ← Nat.pow_add, Nat.sub_add_cancel h, Nat.pow_add]
      ac_rfl
    have h : a*c*2^(i+j-1074) = a*b*2^(i+e-1074) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 1074)
      rw [scale a c j his, scale a b e he, align]
    rw [← h]
    exact fmaMulSplitKeys x y hx hy s t a c i j kx (by rw [align]; exact ky)
      his hc (by rwa [h])
  · have hpow : 2^e = 2^(e-j)*2^j := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : j ≤ e)]
    have hb : c = b*2^(e-j) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos j)
      rw [align, hpow, Nat.mul_assoc]
    have hbc : b ≤ c := by
      rw [hb]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact fmaMulSplitKeys x y hx hy s t a b i e kx ky he
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a hbc) hc) cap

open JuliaLean.Bindings.base.math JuliaLean.base.floatfuncs
  JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaSplitLowProductsOnGrid (m : Machine) (x y : FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hgrid : 1074 ≤ (x.expField-1)+(y.expField-1)) (hscale : 26 ≤ y.expField-1)
    (cap : 2^82*2^((x.expField-1)+(y.expField-1)-1074) < 2^2098) :
    let split := splitbits_Float64 (fma64Ops m).truncbits
    let u := (split x).2
    let v := (split y).2
    let p := mul_float u (split v).1
    let q := mul_float (split v).2 u
    let a := x.frac%2^27
    let b := y.frac%2^27
    let k := (x.expField-1)+(y.expField-1)-1074
    ∃ t : Nat, t ≤ 1 ∧ t ≤ b ∧ p.isfinite = true ∧ q.isfinite = true ∧
      p.key = signed (x.signbit != y.signbit) (a*(b-t)*2^k) ∧
      q.key = signed (x.signbit != y.signbit) (a*t*2^k) := by
  dsimp only
  let split := splitbits_Float64 (fma64Ops m).truncbits
  let u := (split x).2
  let v := (split y).2
  let a := x.frac%2^27
  let b := y.frac%2^27
  let i := x.expField-1
  let e := y.expField-1
  let k := i+e-1074
  change 1074 ≤ i+e at hgrid
  change 2^82*2^k < 2^2098 at cap
  have ha : a < 2^27 := Nat.mod_lt _ (by decide)
  have hb : b < 2^27 := Nat.mod_lt _ (by decide)
  obtain ⟨_, hu, kx, _⟩ := fmaSplitFloat64Exact m x hx
  obtain ⟨_, hhi, hlo, t, ht, htb, khi, klo⟩ := fmaSplitLowPair m y hy hscale
  change u.key = signed x.signbit (a*2^i) at kx
  change (split v).1.key = signed y.signbit ((b-t)*2^e) at khi
  change (split v).2.key = signed y.signbit (t*2^e) at klo
  have small (r : Nat) (hr : r ≤ b) : a*r*2^k < 2^2098 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_trans hr (Nat.le_of_lt hb)))
        (by decide : (2^27 : Nat)*2^27 ≤ 2^82))) cap
  have hta : t*a < 2^53 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a ht)
    (by rw [Nat.one_mul]; exact Nat.lt_trans ha (by decide))
  obtain ⟨hqf, hqk⟩ := fmaMulSplitKeys (split v).2 u hlo hu _ _ t a e i klo kx
    (by omega) hta (by simpa only [Nat.add_comm e i, Nat.mul_comm t a, k] using small t htb)
  let c := v.frac/2^27 + if v.expField = 0 then 0 else 2^25
  let j := v.expField-1+27
  obtain ⟨_, hc, kv⟩ := fmaSplitHighKey v
  change c < 2^26 at hc
  change (split v).1.key = signed v.signbit (c*2^j) at kv
  have align : c*2^j = (b-t)*2^e := by
    simpa only [signed_natAbs] using congrArg Int.natAbs (kv.symm.trans khi)
  have hac : a*c < 2^53 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left a (Nat.le_of_lt hc))
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 26))
      (by decide : (2^27 : Nat)*2^26 ≤ 2^53))
  obtain ⟨hpf, hpk⟩ := fmaMulAlignedKeys u (split v).1 hu hhi _ _ a (b-t) c i e j
    kx khi align hac hgrid (small (b-t) (Nat.sub_le _ _))
  have hs : (y.signbit != x.signbit) = (x.signbit != y.signbit) := by
    cases x.signbit <;> cases y.signbit <;> decide
  exact ⟨t, ht, htb, hpf, hqf, hpk,
    by simpa only [Nat.add_comm e i, Nat.mul_comm t a, hs] using hqk⟩

open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
private theorem fmaNormalizedLowExponent (v : FV .f64) (r : Nat)
    (hr : r < 2^27) (hkey : v.key.natAbs = r*2^1022) :
    v.expField ≤ 997 ∧ (r ≠ 0 → 971 ≤ v.expField) := by
  have hl : v.key.natAbs < 2^1049 := by
    rw [hkey, show 2^1049 = (2^27 : Nat)*2^1022 by rfl]
    exact Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos _)
  constructor
  · apply Nat.le_of_not_gt
    intro hv
    have hv0 : v.expField ≠ 0 := by omega
    have hs : 2^997 ≤ 2^(v.expField-1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hk : 2^1049 ≤ v.key.natAbs := by
      rw [mfKeyNatAbs, JuliaLean.Proofs.base.float.magKey, ← Fl.expField_eq, ← Fl.frac_eq, if_neg hv0]
      change 2^1049 ≤ (v.frac+2^52)*2^(v.expField-1)
      rw [show 2^1049 = (2^52 : Nat)*2^997 by rfl]
      exact Nat.mul_le_mul (Nat.le_add_left _ _) hs
    omega
  · intro hn
    apply Nat.le_of_not_gt
    intro hv
    have hu := JuliaLean.Proofs.base.float.magKey_lt FTy.f64.fmt v.magnitude
    rw [← mfKeyNatAbs v, ← Fl.expField_eq] at hu
    change v.key.natAbs < 2^52*2^v.expField at hu
    have hh : 2^52*2^v.expField ≤ 2^1022 := by
      rw [show 2^1022 = (2^52 : Nat)*2^970 by rfl]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hp : 2^1022 ≤ v.key.natAbs := by
      rw [hkey]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
    omega

private theorem fmaNormalizedKeyCap (a k : Nat) (ha : a < 2^53) (hk : k ≤ 1024) :
    a*2^k < 2^2098 :=
  Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.pow_le_pow_right (by decide) hk))
    (by decide)

open JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.base.math (mfMulKey mfReprKey) in
private theorem fmaNormalizedLowProducts (m : JuliaLean.Bindings.base.math.Machine)
    (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (ex : x.expField = 1023) (ey : y.expField = 1023) :
    let split := JuliaLean.base.floatfuncs.splitbits_Float64
      (JuliaLean.Bindings.base.math.fma64Ops m).truncbits
    let u := (split x).2
    let v := (split y).2
    let lohi := mul_float u (split v).1
    let lolo := mul_float (split v).2 u
    let a := x.frac % 2^27
    let b := y.frac % 2^27
    let s := x.signbit != y.signbit
    ∃ t : Nat, t ≤ 1 ∧ t ≤ b ∧ lohi.isfinite = true ∧ lolo.isfinite = true ∧
      lohi.key = signed s (a*(b-t)*2^970) ∧ lolo.key = signed s (t*a*2^970) := by
  dsimp only
  let split := JuliaLean.base.floatfuncs.splitbits_Float64
    (JuliaLean.Bindings.base.math.fma64Ops m).truncbits
  let u := (split x).2
  let v := (split y).2
  let a := x.frac % 2^27
  let b := y.frac % 2^27
  have ha : a < 2^27 := Nat.mod_lt _ (by decide)
  have hb : b < 2^27 := Nat.mod_lt _ (by decide)
  obtain ⟨_, hu, ku, _⟩ := fmaSplitFloat64Exact m x hx
  obtain ⟨_, _, kv, _⟩ := fmaSplitFloat64Exact m y hy
  rw [ex] at ku
  rw [ey] at kv
  change u.key = signed x.signbit (a*2^1022) at ku
  change v.key = signed y.signbit (b*2^1022) at kv
  obtain ⟨_, hh, hl, t, ht, htb, kh, kl⟩ := fmaSplitLowPair m y hy (by rw [ey]; decide)
  rw [ey] at kh kl
  have hta : t*a < 2^53 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a ht) (by omega)
  have ⟨hlo, klo⟩ := fmaMulSplitKeys _ _ hl hu _ _ t a 1022 1022 kl ku
    (by decide) hta (fmaNormalizedKeyCap _ _ hta (by decide))
  have hs : (y.signbit != x.signbit) = (x.signbit != y.signbit) := by
    cases x.signbit <;> cases y.signbit <;> decide
  rw [hs] at klo
  have hi :
      (mul_float u (split v).1).isfinite = true ∧
      (mul_float u (split v).1).key = signed (x.signbit != y.signbit) (a*(b-t)*2^970) := by
    by_cases hb0 : b = 0
    · have hbt : b-t = 0 := by omega
      have kh0 : (split v).1.key = 0 := by rw [kh, hbt]; cases y.signbit <;> rfl
      have hzero := mfMulKey u (split v).1 hu hh 0 (by simp only [kh0, Int.mul_zero, Int.zero_mul])
        (mfReprKey .f64 0 0 0 (by decide) (by decide) (by decide))
      rw [hbt, Nat.mul_zero, Nat.zero_mul]
      cases x.signbit <;> cases y.signbit <;> exact hzero
    · obtain ⟨hem, hel⟩ := fmaNormalizedLowExponent v b hb (by rw [kv, signed_natAbs])
      let k := v.expField-1+27
      let c := v.frac / 2^27 + if v.expField = 0 then 0 else 2^25
      obtain ⟨_, hc, ksplit⟩ := fmaSplitHighKey v
      change (split v).1.key = signed v.signbit (c*2^k) at ksplit
      have hscale : c*2^k = (b-t)*2^1022 := by
        have h := congrArg Int.natAbs (ksplit.symm.trans kh)
        simpa only [signed_natAbs] using h
      have kHi : (split v).1.key = signed y.signbit (c*2^k) := by rw [hscale]; exact kh
      have hab : a*c < 2^53 := by
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hc))
          (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 26))
      have hmin : 52 ≤ k := by dsimp only [k]; have := hel hb0; omega
      have hmax : 1022+k-1074 ≤ 1024 := by dsimp only [k]; omega
      obtain ⟨hfinite, hprod⟩ := fmaMulSplitKeys u (split v).1 hu hh _ _ a c 1022 k ku kHi
        (by omega) hab (fmaNormalizedKeyCap _ _ hab hmax)
      have heq : a*c*2^(1022+k-1074) = a*(b-t)*2^970 := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 52)
        rw [Nat.mul_assoc (a*c), ← Nat.pow_add, show 1022+k-1074+52 = k by omega,
          Nat.mul_assoc a c, hscale]
        have hd : 2^1022 = (2^970 : Nat)*2^52 := rfl
        rw [hd]
        ac_rfl
      exact ⟨hfinite, hprod.trans (congrArg (signed (x.signbit != y.signbit)) heq)⟩
  exact ⟨t, ht, htb, hi.1, hlo, hi.2, klo⟩

open JuliaLean.Derived.Topic10.Group1.SmallExact
  JuliaLean.Bindings.base.math JuliaLean.base.floatfuncs in
theorem fmaTwoMulNormalizedExact (m : JuliaLean.Bindings.base.math.Machine)
    (x y : FV .f64) (hw : haveFma m .f64 = false)
    (ex : x.expField = 1023) (ey : y.expField = 1023) :
    let out := two_mul_Float64 (fma64Ops m) x y
    out.1 = mul_float x y ∧ out.1.isfinite = true ∧ out.2.isfinite = true ∧
      out.1.key + out.2.key = signed (x.signbit != y.signbit)
        ((x.frac+2^52)*(y.frac+2^52)*2^970) := by
  let split := splitbits_Float64 (fma64Ops m).truncbits
  let xh := x.frac/2^27+2^25
  let yh := y.frac/2^27+2^25
  let xl := x.frac % 2^27
  let yl := y.frac % 2^27
  let s := x.signbit != y.signbit
  let g : Int := (if s then -1 else 1)*((2^970 : Nat) : Int)
  have hscale (n : Nat) : signed s (n*2^970) = (n : Int)*g := by
    dsimp only [g]
    cases s <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true, Int.natCast_mul,
      Int.neg_one_mul, Int.one_mul, Int.mul_neg]
  have hx : x.isfinite = true := by
    simpa only [Fl.isfinite, ex] using (show (1023 != FTy.f64.fmt.emax) = true by decide)
  have hy : y.isfinite = true := by
    simpa only [Fl.isfinite, ey] using (show (1023 != FTy.f64.fmt.emax) = true by decide)
  have hxfr : x.frac < 2^52 := Nat.mod_lt _ (by decide)
  have hyfr : y.frac < 2^52 := Nat.mod_lt _ (by decide)
  have hxl : xl < 2^27 := Nat.mod_lt _ (by decide)
  have hyl : yl < 2^27 := Nat.mod_lt _ (by decide)
  have sum (f : Nat) : (f/2^27+2^25)*2^27+f%2^27 = f+2^52 := by
    rw [Nat.add_mul]
    change f/2^27*2^27+2^52+f%2^27 = _
    calc
      _ = (f%2^27+2^27*(f/2^27))+2^52 := by ac_rfl
      _ = _ := by rw [Nat.mod_add_div]
  have lower (f : Nat) : 2^52 ≤ (f/2^27+2^25)*2^27 := by
    change (2^25 : Nat)*2^27 ≤ (f/2^27+2^25)*2^27
    exact Nat.mul_le_mul_right (2^27) (Nat.le_add_left _ _)
  have hxsum : xh*2^27+xl = x.frac+2^52 := sum x.frac
  have hysum : yh*2^27+yl = y.frac+2^52 := sum y.frac
  have hX : xh*2^27+xl < 2^53 := by rw [hxsum]; exact Nat.add_lt_add_right hxfr _
  have hY : yh*2^27+yl < 2^53 := by rw [hysum]; exact Nat.add_lt_add_right hyfr _
  have hxh : 2^52 ≤ xh*2^27 := lower x.frac
  have hyh : 2^52 ≤ yh*2^27 := lower y.frac
  have ⟨_, hfxl, kxl, _⟩ := fmaSplitFloat64Exact m x hx
  have ⟨_, hfyl, kyl, _⟩ := fmaSplitFloat64Exact m y hy
  rw [ex] at kxl
  rw [ey] at kyl
  change (split x).2.key = signed x.signbit (xl*2^1022) at kxl
  change (split y).2.key = signed y.signbit (yl*2^1022) at kyl
  obtain ⟨hfxh, hax, kxh⟩ := fmaSplitHighKey x
  obtain ⟨hfyh, hay, kyh⟩ := fmaSplitHighKey y
  simp only [ex, if_neg (show (1023 : Nat) ≠ 0 by decide)] at hax kxh
  simp only [ey, if_neg (show (1023 : Nat) ≠ 0 by decide)] at hay kyh
  have hprec₁ : xh*yh < 2^53 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hax) (Nat.le_of_lt hay)) (by decide)
  have hprec₂ : xl*yh < 2^53 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left xl (Nat.le_of_lt hay))
      (Nat.mul_lt_mul_of_pos_right hxl (Nat.two_pow_pos 26))
  have hprec₃ : xh*yl < 2^53 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left xh (Nat.le_of_lt hyl))
      (Nat.mul_lt_mul_of_pos_right hax (Nat.two_pow_pos 27))
  obtain ⟨fh, kh⟩ := fmaMulSplitKeys _ _ (hfxh.trans hx) (hfyh.trans hy) _ _ xh yh 1049 1049
    kxh kyh (by decide) hprec₁ (fmaNormalizedKeyCap _ _ hprec₁ (by decide))
  obtain ⟨fl, kl⟩ := fmaMulSplitKeys _ _ hfxl (hfyh.trans hy) _ _ xl yh 1022 1049
    kxl kyh (by decide) hprec₂ (fmaNormalizedKeyCap _ _ hprec₂ (by decide))
  obtain ⟨fm, km⟩ := fmaMulSplitKeys _ _ (hfxh.trans hx) hfyl _ _ xh yl 1049 1022
    kxh kyl (by decide) hprec₃ (fmaNormalizedKeyCap _ _ hprec₃ (by decide))
  change (mul_float (split x).1 (split y).1).key = signed s (xh*yh*2^1024) at kh
  change (mul_float (split x).2 (split y).1).key = signed s (xl*yh*2^997) at kl
  change (mul_float (split x).1 (split y).2).key = signed s (xh*yl*2^997) at km
  obtain ⟨t, ht, hty, fu, fv, ku, kv⟩ := fmaNormalizedLowProducts m x y hx hy ex ey
  obtain ⟨q, he, fr, kr⟩ := fmaNormalizedProductKey x y ex ey
  have kH : (mul_float (split x).1 (split y).1).key = ((xh*2^27)*(yh*2^27) : Nat)*g := by
    have h (a b w : Nat) : a*b*(2^27*2^27*w) = (a*2^27)*(b*2^27)*w := by ac_rfl
    exact kh.trans ((congrArg (signed s) (h xh yh (2^970))).trans (hscale _))
  have kL : (mul_float (split x).2 (split y).1).key = (xl*(yh*2^27) : Nat)*g := by
    have h (a b w : Nat) : a*b*(2^27*w) = a*(b*2^27)*w := by ac_rfl
    exact kl.trans ((congrArg (signed s) (h xl yh (2^970))).trans (hscale _))
  have kM : (mul_float (split x).1 (split y).2).key = ((xh*2^27)*yl : Nat)*g := by
    have h (a b w : Nat) : a*b*(2^27*w) = (a*2^27)*b*w := by ac_rfl
    exact km.trans ((congrArg (signed s) (h xh yl (2^970))).trans (hscale _))
  rw [Nat.mul_comm t xl] at kv
  rw [hscale] at kr ku kv
  have ⟨fe, ke⟩ := fmaDekkerCorrectionOnGrid s 970 xh xl yh yl t q _ _ _ _ _ _
    fr fh fl fm fu fv hX hY hxh hyh hxl hyl ht hty (by decide)
    (by rw [hxsum, hysum]; exact he) kr kH kL kM ku kv
  change haveFma m .f64 = false at hw
  simp only [two_mul_Float64, twoMulFloat64Source, show (fma64Ops m).haveFma = false from hw,
    Bool.false_eq_true, ite_false]
  refine ⟨rfl, fr, fe, ?_⟩
  rw [← hxsum, ← hysum, hscale]
  let err := add_float (sub_float (mul_float (split x).2 (split (split y).2).1)
    (sub_float (sub_float (sub_float (mul_float x y)
      (mul_float (split x).1 (split y).1)) (mul_float (split x).2 (split y).1))
      (mul_float (split x).1 (split y).2)))
    (mul_float (split (split y).2).2 (split x).2)
  let P : Int := ((xh*2^27+xl)*(yh*2^27+yl) : Nat)
  let Q : Int := (q*2^52 : Nat)
  change err.key = (P-Q)*g at ke
  change (mul_float x y).key + err.key = P*g
  rw [kr, ke, ← Int.add_mul]
  exact congrArg (· * g) (show Q+(P-Q)=P by
    rw [Int.sub_eq_add_neg, Int.add_comm P (-Q), Int.add_neg_cancel_left])

open JuliaLean.Bindings.base.math JuliaLean.base.int JuliaLean.Proofs.base.int in
theorem fmaResetExponentFields (m : JuliaLean.Bindings.base.math.Machine) (x : FV .f64) :
    let ops := fma64Ops m
    let v := ops.fromBits (or_int (and_int (ops.bits x) (not_int ops.exponentMask)) ops.exponentOne)
    v.expField = 1023 ∧ v.frac = x.frac ∧ v.signbit = x.signbit := by
  let mask : Nat := 2^63+2^52-1
  let word : Nat := 1023*2^52
  let v := (fma64Ops m).fromBits (or_int (and_int ((fma64Ops m).bits x)
    (not_int (fma64Ops m).exponentMask)) (fma64Ops m).exponentOne)
  have hx : x.toBits < 2^64 := x.bits.isLt
  have hp : pattern (reinterpret_Unsigned_Float64 x) = x.toBits := by
    unfold reinterpret_Unsigned_Float64 reinterpret_Int_Float bitcast_from_float bitcastFloat jlBitcast
    rw [pattern_toJInt, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hx
  have hb : v.toBits = ((x.toBits &&& mask) ||| word) % 2^64 := by
    change (bitcast_to_float .f64
      (bor (band (reinterpret_Unsigned_Float64 x) (bnot exponent_mask_Float64))
        exponent_one_Float64)).toBits = _
    unfold bitcast_to_float jlBitcast
    have hor (a b : JInt .u64) : pattern (bor a b) = pattern a ||| pattern b := by
      simp only [bor, or_int, jlOrInt, pattern_toJInt, BitVec.toNat_or, ← pattern_fromJInt]
    rw [approxBitsOfBits, ← pattern_fromJInt, hor, pattern_band, hp]
    rw [show pattern (bnot exponent_mask_Float64) = mask by decide,
      show pattern exponent_one_Float64 = word by decide] <;> rfl
  have hmask : ∀ i : Fin 64, mask.testBit i.val = decide (i.val < 52 ∨ 63 ≤ i.val) := by decide
  have hbit (i : Nat) (hi : i < 64) :
      v.toBits.testBit i = if 52 ≤ i ∧ i < 63 then word.testBit i else x.toBits.testBit i := by
    rw [hb, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_and, hmask ⟨i, hi⟩]
    by_cases h : 52 ≤ i ∧ i < 63
    · have hm : ¬ (i < 52 ∨ 63 ≤ i) := by omega
      simp [hi, h, hm]
    · have hm : i < 52 ∨ 63 ≤ i := by omega
      have hw : word.testBit i = false := by
        rcases hm with he | he
        · change ((1023 : Nat)*2^52).testBit i = false
          rw [Nat.testBit_mul_two_pow]
          simp only [show ¬ 52 ≤ i by omega, decide_false, Bool.false_and]
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
            (by decide : word < 2^63) (Nat.pow_le_pow_right (by decide) he))
      simp [hi, h, hm, hw]
  refine ⟨?_, ?_, ?_⟩
  · change (v.toBits / 2^52) % 2^11 = 1023
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 11
    · rw [hbit _ (by omega)]
      have he : 52 ≤ i+52 ∧ i+52 < 63 := by omega
      simp only [hi, he, decide_true, Bool.true_and, ite_true]
      change ((1023 : Nat)*2^52).testBit (i+52) = _
      rw [Nat.testBit_mul_two_pow]
      simp only [show 52 ≤ i+52 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel]
    · have hw : (1023 : Nat).testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by decide : 1023 < 2^11) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, hw]
  · change v.toBits % 2^52 = x.toBits % 2^52
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 52
    · have ho : ¬ (52 ≤ i ∧ i < 63) := by omega
      simp [hi, hbit i (by omega), ho]
    · simp [hi]
  · change decide (2^63 ≤ v.toBits) = decide (2^63 ≤ x.toBits)
    have hs (n : Nat) (hn : n < 2^64) : n.testBit 63 = decide (2^63 ≤ n) := by
      have hd : (n/2^63).testBit 0 = n.testBit 63 := by
        simp only [Nat.testBit_div_two_pow, Nat.zero_add]
      rw [← hd]
      by_cases h : 2^63 ≤ n
      · rw [show n/2^63=1 by omega, decide_eq_true h] <;> rfl
      · rw [show n/2^63=0 by omega, decide_eq_false h] <;> rfl
    rw [← hs v.toBits v.bits.isLt, ← hs x.toBits hx, hbit 63 (by decide)] <;> rfl

open JuliaLean.Proofs.base.float (good_fty) in
theorem fmaTwoMulExactSumOfKeys (T : FTy) (x y hi lo : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hh : hi.isfinite = true) (hl : lo.isfinite = true)
    (hk : (hi.key+lo.key)*(T.fmt.den : Int) = x.key*y.key) :
    JuliaLean.Proofs.base.floatfuncs.TwoMulExactSum x y hi lo := by
  let D : Int := T.fmt.den
  have hD : 0 < D := Int.natCast_pos.mpr (Fmt.den_pos _)
  have kx := (Fl.toRat_key (good_fty T) x hx).2
  have ky := (Fl.toRat_key (good_fty T) y hy).2
  have kh := (Fl.toRat_key (good_fty T) hi hh).2
  have kl := (Fl.toRat_key (good_fty T) lo hl).2
  change x.toRat.1*D = x.key*(x.toRat.2 : Int) at kx
  change y.toRat.1*D = y.key*(y.toRat.2 : Int) at ky
  change hi.toRat.1*D = hi.key*(hi.toRat.2 : Int) at kh
  change lo.toRat.1*D = lo.key*(lo.toRat.2 : Int) at kl
  let A : Int := hi.toRat.2
  let B : Int := lo.toRat.2
  let X : Int := x.toRat.2
  let Y : Int := y.toRat.2
  change x.toRat.1*D = x.key*X at kx
  change y.toRat.1*D = y.key*Y at ky
  change hi.toRat.1*D = hi.key*A at kh
  change lo.toRat.1*D = lo.key*B at kl
  have hsum : (hi.toRat.1*B+lo.toRat.1*A)*D = (hi.key+lo.key)*(A*B) := by
    rw [Int.add_mul, Int.add_mul]
    calc
      _ = (hi.toRat.1*D)*B+(lo.toRat.1*D)*A := by ac_rfl
      _ = _ := by rw [kh, kl]; ac_rfl
  unfold JuliaLean.Proofs.base.floatfuncs.TwoMulExactSum
  simp only [Int.natCast_mul]
  change (hi.toRat.1*B+lo.toRat.1*A)*(X*Y) = x.toRat.1*y.toRat.1*(A*B)
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.mul_pos hD hD))
  calc
    _ = ((hi.toRat.1*B+lo.toRat.1*A)*D)*D*(X*Y) := by ac_rfl
    _ = ((hi.key+lo.key)*D)*(A*B)*(X*Y) := by rw [hsum]; ac_rfl
    _ = (x.key*X)*(y.key*Y)*(A*B) := by rw [hk]; ac_rfl
    _ = _ := by rw [← kx, ← ky]; ac_rfl

open JuliaLean.Derived.Topic10.Group1.SmallExact in
private theorem fmaNormalFloat64Key (x : FV .f64) (he : x.expField ≠ 0) :
    x.key = signed x.signbit ((x.frac+2^52)*2^(x.expField-1)) := by
  unfold Fl.key JuliaLean.Proofs.base.float.magKey
  rw [← Fl.expField_eq, ← Fl.frac_eq, if_neg he]
  rfl

open JuliaLean.Proofs.base.math (mfMulRat) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
private theorem fmaMulRoundKeys (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    mul_float x y = Fl.roundRat (x.key*y.key) (2^1074*2^1074) (x.signbit != y.signbit) := by
  let d : Nat := 2^1074
  let D := x.toRat.2*y.toRat.2
  let n := x.toRat.1*y.toRat.1
  let K := x.key*y.key
  let s := x.signbit != y.signbit
  obtain ⟨dx, kx⟩ := Fl.toRat_key JuliaLean.Promotion.good_double x hx
  obtain ⟨dy, ky⟩ := Fl.toRat_key JuliaLean.Promotion.good_double y hy
  change x.toRat.1*(d : Int) = x.key*(x.toRat.2 : Int) at kx
  change y.toRat.1*(d : Int) = y.key*(y.toRat.2 : Int) at ky
  have hD : 0 < D := Nat.mul_pos dx dy
  have hd : 0 < d*d := Nat.mul_pos (Nat.two_pow_pos 1074) (Nat.two_pow_pos 1074)
  have he : n*((d*d : Nat) : Int) = K*(D : Int) := by
    dsimp only [n, K, D]
    simp only [Int.natCast_mul]
    calc
      _ = (x.toRat.1*(d : Int))*(y.toRat.1*(d : Int)) := by ac_rfl
      _ = _ := by rw [kx, ky]; ac_rfl
  change mul_float x y = Fl.roundRat K (d*d) s
  rw [mfMulRat x y hx hy]
  calc
    _ = Fl.roundRat (n*((d*d : Nat) : Int)) (D*(d*d)) s :=
      (roundRat_common_factor n D _ s hD hd).symm
    _ = Fl.roundRat (K*(D : Int)) (d*d*D) s := by rw [he, Nat.mul_comm D]
    _ = _ := roundRat_common_factor K _ _ s hd hD

open JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
private theorem fmaRoundedNormalProductKey (x y : FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (ex : x.expField ≠ 0) (ey : y.expField ≠ 0)
    (hgrid : 1074 ≤ (x.expField-1)+(y.expField-1))
    (hf : (mul_float x y).isfinite = true) :
    let n : Nat := (x.frac+2^52)*(y.frac+2^52)
    let k := (x.expField-1)+(y.expField-1)-1074
    ∃ q : Nat, ((q*2^52 : Nat)-(n : Int)).natAbs ≤ 2^52 ∧
      (mul_float x y).key = signed (x.signbit != y.signbit) (q*2^52*2^k) := by
  dsimp only
  let n := (x.frac+2^52)*(y.frac+2^52)
  let k := (x.expField-1)+(y.expField-1)-1074
  let s := x.signbit != y.signbit
  have hnlo : 2^104 ≤ n := by
    change (2^52 : Nat)*2^52 ≤ n
    exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  have hxfr : x.frac < 2^52 := Nat.mod_lt _ (by decide)
  have hyfr : y.frac < 2^52 := Nat.mod_lt _ (by decide)
  have hnhi : n < 2^106 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (by omega : x.frac+2^52 ≤ 2^53-1) (by omega : y.frac+2^52 ≤ 2^53-1))
    (by decide)
  have hk : k+1074 = (x.expField-1)+(y.expField-1) := Nat.sub_add_cancel hgrid
  have hkprod : x.key*y.key = signed s (n*2^k)*((2^1074 : Nat) : Int) := by
    rw [fmaNormalFloat64Key x ex, fmaNormalFloat64Key y ey, fmaSignedMul, signed_mul]
    apply congrArg (signed s)
    rw [Nat.mul_assoc n, ← Nat.pow_add, hk, Nat.pow_add]
    dsimp only [n]
    ac_rfl
  have hr : mul_float x y = Fl.roundRat (signed s (n*2^k)) (2^1074) s := by
    rw [fmaMulRoundKeys x y hx hy, hkprod]
    change (Fl.roundRat (signed s (n*2^k)*((2^1074 : Nat) : Int))
      (2^1074*2^1074) s : FV .f64) = _
    exact roundRat_common_factor _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  obtain ⟨q, herr, hkey⟩ := fmaRoundProductOnGrid s n k hnlo hnhi (hr ▸ hf)
  exact ⟨q, herr, (congrArg Fl.key hr).trans hkey⟩

open JuliaLean.Bindings.base.math JuliaLean.base.floatfuncs
  JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaTwoMulOnGrid (m : Machine) (x y : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (ex : x.expField ≠ 0) (ey : y.expField ≠ 0)
    (hg : 1074 ≤ (x.expField-1)+(y.expField-1)) (he : 26 ≤ y.expField-1)
    (hr : (mul_float x y).isfinite = true) :
    let k := (x.expField-1)+(y.expField-1)-1074
    let P := (x.frac+2^52)*(y.frac+2^52)
    P*2^k < 2^2098 →
    let out := two_mul_Float64 (fma64Ops m) x y
    out.1.isfinite = true ∧ out.2.isfinite = true ∧
      out.1.key+out.2.key = signed (x.signbit != y.signbit) (P*2^k) := by
  dsimp only
  intro hcap
  let split := splitbits_Float64 (fma64Ops m).truncbits
  let xh := x.frac/2^27+2^25
  let yh := y.frac/2^27+2^25
  let xl := x.frac%2^27
  let yl := y.frac%2^27
  let i := x.expField-1
  let j := y.expField-1
  let k := i+j-1074
  let s := x.signbit != y.signbit
  let g : Int := (if s then -1 else 1)*((2^k : Nat) : Int)
  let X := x.frac+2^52
  let Y := y.frac+2^52
  change 1074 ≤ i+j at hg
  change X*Y*2^k < 2^2098 at hcap
  have scale (n : Nat) : signed s (n*2^k) = (n : Int)*g := by
    dsimp only [g]
    cases s <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true, Int.natCast_mul,
      Int.neg_one_mul, Int.one_mul, Int.mul_neg]
  have sum (f : Nat) : (f/2^27+2^25)*2^27+f%2^27 = f+2^52 := by
    rw [Nat.add_mul]
    change f/2^27*2^27+2^52+f%2^27 = _
    calc
      _ = (f%2^27+2^27*(f/2^27))+2^52 := by ac_rfl
      _ = _ := by rw [Nat.mod_add_div]
  have lower (f : Nat) : 2^52 ≤ (f/2^27+2^25)*2^27 := by
    change (2^25 : Nat)*2^27 ≤ (f/2^27+2^25)*2^27
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hxs : xh*2^27+xl = X := sum x.frac
  have hys : yh*2^27+yl = Y := sum y.frac
  have hX : xh*2^27+xl < 2^53 := by
    rw [hxs]
    exact Nat.add_lt_add_right (Nat.mod_lt _ (by decide : 0 < 2^52)) _
  have hY : yh*2^27+yl < 2^53 := by
    rw [hys]
    exact Nat.add_lt_add_right (Nat.mod_lt _ (by decide : 0 < 2^52)) _
  have hxl : xl < 2^27 := Nat.mod_lt _ (by decide)
  have hyl : yl < 2^27 := Nat.mod_lt _ (by decide)
  have cap (a b : Nat) (ha : a ≤ X) (hb : b ≤ Y) : a*b*2^k < 2^2098 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)) hcap
  have hxH : xh*2^27 ≤ X := hxs ▸ Nat.le_add_right _ _
  have hyH : yh*2^27 ≤ Y := hys ▸ Nat.le_add_right _ _
  have hxL : xl ≤ X := hxs ▸ Nat.le_add_left _ _
  have hyL : yl ≤ Y := hys ▸ Nat.le_add_left _ _
  have hsmall : 2^82*2^k < 2^2098 := by
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_trans
      (by decide : 2^82 ≤ (2^52 : Nat)*2^52)
      (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)))) hcap
  have move (a b h l : Nat) (h' : 1074 ≤ i+j) :
      a*b*2^(i+h+(j+l)-1074) = (a*2^h)*(b*2^l)*2^k := by
    have hs : i+h+(j+l)-1074 = h+l+k := by dsimp only [k]; omega
    rw [hs, Nat.pow_add _ (h+l), Nat.pow_add _ h l]
    ac_rfl
  obtain ⟨_, fxl, kxl, _⟩ := fmaSplitFloat64Exact m x hx
  obtain ⟨_, fyl, kyl, _⟩ := fmaSplitFloat64Exact m y hy
  obtain ⟨fxh, ax, kxh⟩ := fmaSplitHighKey x
  obtain ⟨fyh, ay, kyh⟩ := fmaSplitHighKey y
  simp only [if_neg ex] at ax kxh
  simp only [if_neg ey] at ay kyh
  change xh < 2^26 at ax
  change yh < 2^26 at ay
  change (split x).1.key = signed x.signbit (xh*2^(i+27)) at kxh
  change (split y).1.key = signed y.signbit (yh*2^(j+27)) at kyh
  change (split x).2.key = signed x.signbit (xl*2^i) at kxl
  change (split y).2.key = signed y.signbit (yl*2^j) at kyl
  have prec (a b : Nat) (ha : a < 2^27) (hb : b < 2^26) : a*b < 2^53 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hb))
      (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 26))
  have pxh := Nat.lt_trans ax (by decide : 2^26 < 2^27)
  have pxl : xl*2^0 ≤ X := by simpa only [Nat.pow_zero, Nat.mul_one] using hxL
  have pyl : yl*2^0 ≤ Y := by simpa only [Nat.pow_zero, Nat.mul_one] using hyL
  obtain ⟨fh, kh⟩ := fmaMulSplitKeys _ _ (fxh.trans hx) (fyh.trans hy)
    _ _ xh yh (i+27) (j+27) kxh kyh (by omega) (prec _ _ pxh ay)
    (by rw [move xh yh 27 27 hg]; exact cap _ _ hxH hyH)
  obtain ⟨fl, kl⟩ := fmaMulSplitKeys _ _ fxl (fyh.trans hy)
    _ _ xl yh (i+0) (j+27) (by simpa only [Nat.add_zero] using kxl) kyh
    (by omega) (prec _ _ hxl ay) (by rw [move xl yh 0 27 hg]; exact cap _ _ pxl hyH)
  obtain ⟨fm, km⟩ := fmaMulSplitKeys _ _ (fxh.trans hx) fyl
    _ _ xh yl (i+27) (j+0) kxh (by simpa only [Nat.add_zero] using kyl)
    (by omega) (by rw [Nat.mul_comm]; exact prec _ _ hyl ax)
    (by rw [move xh yl 27 0 hg]; exact cap _ _ hxH pyl)
  let H := mul_float (split x).1 (split y).1
  let L := mul_float (split x).2 (split y).1
  let M := mul_float (split x).1 (split y).2
  change H.key = signed s (xh*yh*2^(i+27+(j+27)-1074)) at kh
  change L.key = signed s (xl*yh*2^(i+0+(j+27)-1074)) at kl
  change M.key = signed s (xh*yl*2^(i+27+(j+0)-1074)) at km
  rw [move xh yh 27 27 hg, scale] at kh
  rw [move xl yh 0 27 hg, Nat.pow_zero, Nat.mul_one, scale] at kl
  rw [move xh yl 27 0 hg, Nat.pow_zero, Nat.mul_one, scale] at km
  obtain ⟨t, ht, hty, fu, fv, ku, kv⟩ := fmaSplitLowProductsOnGrid m x y hx hy hg he hsmall
  obtain ⟨q, herr, kr⟩ := fmaRoundedNormalProductKey x y hx hy ex ey hg hr
  change (mul_float x y).key = signed s (q*2^52*2^k) at kr
  change (mul_float (split x).2 (split (split y).2).1).key = signed s (xl*(yl-t)*2^k) at ku
  change (mul_float (split (split y).2).2 (split x).2).key = signed s (xl*t*2^k) at kv
  rw [scale] at kr ku kv
  have ⟨fe, ke⟩ := fmaDekkerCorrectionOnGrid s k xh xl yh yl t q _ H L M _ _
    hr fh fl fm fu fv hX hY (lower x.frac) (lower y.frac) hxl hyl ht hty hsmall
    (by rw [hxs, hys]; exact herr) kr kh kl km ku kv
  simp only [two_mul_Float64, twoMulFloat64Source, show (fma64Ops m).haveFma = false from hw,
    Bool.false_eq_true, ite_false]
  refine ⟨hr, fe, ?_⟩
  let err := add_float (sub_float (mul_float (split x).2 (split (split y).2).1)
    (sub_float (sub_float (sub_float (mul_float x y) H) L) M))
    (mul_float (split (split y).2).2 (split x).2)
  let P : Int := ((xh*2^27+xl)*(yh*2^27+yl) : Nat)
  let Q : Int := (q*2^52 : Nat)
  change err.key = (P-Q)*g at ke
  change (mul_float x y).key + err.key = signed s (X*Y*2^k)
  rw [scale, kr, ke, ← Int.add_mul]
  have hp : P = ((X*Y : Nat) : Int) := by dsimp only [P]; rw [hxs, hys]
  rw [← hp]
  exact congrArg (· * g) (show Q+(P-Q)=P by omega)

open JuliaLean.Bindings.base.math JuliaLean.base.int
  JuliaLean.Derived.Topic10.Group1.SmallExact in
theorem fmaResetNormalKey (m : JuliaLean.Bindings.base.math.Machine) (x : FV .f64)
    (he : 1 ≤ x.expField) :
    let ops := fma64Ops m
    let v := ops.fromBits (or_int (and_int (ops.bits x) (not_int ops.exponentMask)) ops.exponentOne)
    v.expField = 1023 ∧ v.isfinite = true ∧
      v.key*((2^(x.expField-1) : Nat) : Int) = x.key*((2^1022 : Nat) : Int) := by
  let ops := fma64Ops m
  let v := ops.fromBits (or_int (and_int (ops.bits x) (not_int ops.exponentMask)) ops.exponentOne)
  obtain ⟨hv, hf, hs⟩ := fmaResetExponentFields m x
  change v.expField = 1023 at hv
  change v.frac = x.frac at hf
  change v.signbit = x.signbit at hs
  refine ⟨hv, ?_, ?_⟩
  · change v.isfinite = true
    simpa only [Fl.isfinite, hv] using (show (1023 != FTy.f64.fmt.emax) = true by decide)
  · change v.key * _ = x.key * _
    rw [fmaNormalFloat64Key v (by omega), fmaNormalFloat64Key x (by omega), hf, hs, hv,
      signed_mul, signed_mul]
    apply congrArg (signed x.signbit)
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact congrArg (fun t : Nat => (x.frac+2^52)*t) (Nat.mul_comm _ _)

open JuliaLean.Bindings.base.math JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
theorem fmaRaiseSubnormal (m : JuliaLean.Bindings.base.math.Machine) (x : FV .f64)
    (he : x.expField = 0) (hn : x.frac ≠ 0) :
    let y := (fma64Ops m).mul x (fma64Ops m).pow2_52
    y.isfinite = true ∧ 1 ≤ y.expField ∧ y.key = x.key*((2^52 : Nat) : Int) := by
  let p : FV .f64 := (fma64Ops m).pow2_52
  let y := mul_float x p
  have hx : x.isfinite = true := by
    simpa only [Fl.isfinite, he] using (show (0 != FTy.f64.fmt.emax) = true by decide)
  have hp : p.isfinite = true := by
    change (Fl.ofBits 0x4330000000000000 : FV .f64).isfinite = true
    decide
  have hpx : p.key = signed false (1*2^1126) := by
    change (Fl.ofBits 0x4330000000000000 : FV .f64).key = signed false (1*2^1126)
    decide
  have hkx : x.key = signed x.signbit (x.frac*2^0) := by
    unfold Fl.key JuliaLean.Proofs.base.float.magKey
    rw [← Fl.expField_eq, ← Fl.frac_eq, he]
    rfl
  have hfrac : x.frac < 2^52 := Nat.mod_lt _ (by decide)
  have hprec : x.frac*1 < 2^53 := by
    rw [Nat.mul_one]
    exact Nat.lt_trans hfrac (by decide)
  obtain ⟨hy, hk⟩ := fmaMulSplitKeys x p hx hp x.signbit false x.frac 1 0 1126 hkx hpx
    (by decide) hprec (fmaNormalizedKeyCap _ _ hprec (by decide))
  change y.key = signed (x.signbit != false) (x.frac*1*2^52) at hk
  simp only [Bool.bne_false, Nat.mul_one] at hk
  have hmag : 2^52 ≤ y.key.natAbs := by
    rw [hk, signed_natAbs]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
  have hyE : 1 ≤ y.expField := by
    apply Nat.le_of_not_gt
    intro hh
    have hz : y.expField = 0 := by omega
    have hk0 : y.key.natAbs = y.frac := by
      rw [mfKeyNatAbs, JuliaLean.Proofs.base.float.magKey, ← Fl.expField_eq, ← Fl.frac_eq, hz]
      simp only [ite_true, Nat.add_zero, Nat.zero_sub, Nat.pow_zero, Nat.mul_one]
    rw [hk0] at hmag
    exact (Nat.not_lt_of_ge hmag) (Nat.mod_lt _ (by decide))
  refine ⟨hy, hyE, ?_⟩
  change y.key = _
  rw [hkx, signed_mul, Nat.pow_zero, Nat.mul_one]
  exact hk

open JuliaLean.Bindings.base.math JuliaLean.base.int
  JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Proofs.base.math (mfKeyNatAbs mfMagZeroOfKey mfExponentLog) in
theorem fmaNormalizeFloat64 (m : JuliaLean.Bindings.base.math.Machine) (x : FV .f64)
    (hx : x.isfinite = true) (hx0 : x.magnitude ≠ 0) :
    let ops := fma64Ops m
    let y := if ops.issubnormal x then ops.mul x ops.pow2_52 else x
    let v := ops.fromBits (or_int (and_int (ops.bits y) (not_int ops.exponentMask)) ops.exponentOne)
    let e := JuliaLean.base.math.exponentFiniteNonzero x
    v.expField = 1023 ∧ v.isfinite = true ∧
      v.key*((2^e.toNat : Nat) : Int) = x.key*((2^(-e).toNat : Nat) : Int) := by
  let ops := fma64Ops m
  let y := if ops.issubnormal x then ops.mul x ops.pow2_52 else x
  let v := ops.fromBits (or_int (and_int (ops.bits y) (not_int ops.exponentMask)) ops.exponentOne)
  let e := JuliaLean.base.math.exponentFiniteNonzero x
  have hs : ∃ d : Nat, 1 ≤ y.expField ∧ y.key = x.key*((2^d : Nat) : Int) := by
    dsimp only [y]
    change ∃ d : Nat, 1 ≤ (if issubnormal x then ops.mul x ops.pow2_52 else x).expField ∧
      (if issubnormal x then ops.mul x ops.pow2_52 else x).key = x.key*((2^d : Nat) : Int)
    by_cases h : x.expField = 0
    · have hf : x.frac ≠ 0 := by
        intro hz
        have hm := (JuliaLean.Proofs.base.float.TruncProofs.mag_decomp x).1
        rw [h, hz, Nat.zero_mul, Nat.zero_add] at hm
        exact hx0 hm
      have hs : issubnormal x = true := by
        rw [JuliaLean.Proofs.base.float.issubnormal_eq]
        simp [h, hf]
      simp only [hs, ite_true]
      obtain ⟨_, he, hk⟩ := fmaRaiseSubnormal m x h hf
      exact ⟨52, he, hk⟩
    · have hs : issubnormal x = false := by
        rw [JuliaLean.Proofs.base.float.issubnormal_eq]
        simp [h]
      simp only [hs, Bool.false_eq_true, ite_false]
      exact ⟨0, by omega, by simp⟩
  obtain ⟨d, hy, hk⟩ := hs
  obtain ⟨hv, hfin, hn⟩ := fmaResetNormalKey m y hy
  refine ⟨hv, hfin, ?_⟩
  change v.key*((2^e.toNat : Nat) : Int) = x.key*((2^(-e).toNat : Nat) : Int)
  change v.key*((2^(y.expField-1) : Nat) : Int) = y.key*((2^1022 : Nat) : Int) at hn
  rw [hk, Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add] at hn
  let i := y.expField-1
  let j := d+1022
  change v.key*((2^i : Nat) : Int) = x.key*((2^j : Nat) : Int) at hn
  have hk0 : x.key.natAbs ≠ 0 := by
    intro h
    exact hx0 (mfMagZeroOfKey x (by omega))
  have habs : y.key.natAbs = x.key.natAbs*2^d := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hlog := mfExponentLog x hx hx0
  rw [← mfKeyNatAbs x] at hlog
  change e+1023+52-1 = (x.key.natAbs.log2 : Int) at hlog
  have hr : y.frac < 2^52 := Nat.mod_lt _ (by decide)
  have hc : (y.frac+2^52).log2 = 52 := by
    have hp : y.frac+2^52 ≠ 0 := by omega
    have hlo := (Nat.le_log2 hp).2 (show 2^52 ≤ y.frac+2^52 by omega)
    have hhi := (Nat.log2_lt hp).2 (show y.frac+2^52 < 2^53 by omega)
    omega
  have hlogy : x.key.natAbs.log2+d = 52+i := calc
    _ = y.key.natAbs.log2 := by rw [habs, log2_mul_pow _ _ hk0]
    _ = _ := by
      rw [fmaNormalFloat64Key y (by omega), signed_natAbs,
        log2_mul_pow _ _ (by omega), hc]
  have he : e = (i : Int)-j := by dsimp only [j]; omega
  by_cases hji : j ≤ i
  · have hpos : e.toNat = i-j := by omega
    have hneg : (-e).toNat = 0 := by omega
    rw [hpos, hneg, Nat.pow_zero, Int.natCast_one, Int.mul_one]
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos j)))
    rw [Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add, Nat.sub_add_cancel hji]
    exact hn
  · have hpos : e.toNat = 0 := by omega
    have hneg : (-e).toNat = j-i := by omega
    rw [hpos, hneg, Nat.pow_zero, Int.natCast_one, Int.mul_one]
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos i)))
    rw [Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add, Nat.sub_add_cancel (show i ≤ j by omega)]
    exact hn

open JuliaLean.Proofs.base.math (mfFiniteKeyMax mfExponentLog mfKeyNatAbs mfMagZeroOfKey) in
private theorem fmaExponentFloat64Bounds (x : FV .f64) (hx : x.isfinite = true)
    (h0 : x.magnitude ≠ 0) :
    let e := JuliaLean.base.math.exponentFiniteNonzero x
    (-1074 : Int) ≤ e ∧ e ≤ 1023 := by
  have h := mfExponentLog x hx h0
  rw [← mfKeyNatAbs x] at h
  change JuliaLean.base.math.exponentFiniteNonzero x+1023+52-1 = (x.key.natAbs.log2 : Int) at h
  have hm := mfFiniteKeyMax x hx
  rw [← mfKeyNatAbs x] at hm
  have hn : x.key.natAbs ≠ 0 := fun hz => h0 (mfMagZeroOfKey x (by omega))
  have ht := (Nat.log2_lt hn).2 (show x.key.natAbs < 2^2098 from hm)
  clear hm
  dsimp only
  omega

open JuliaLean.Bindings.base.math JuliaLean.base.int in
open JuliaLean.Proofs.base.int (add_int_val neg_int_val) in
open JuliaLean.Proofs.base.math (mfWrap64) in
theorem fmaFloat64Bias (m : JuliaLean.Bindings.base.math.Machine) (x y : FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hx0 : x.magnitude ≠ 0) (hy0 : y.magnitude ≠ 0) :
    let ops := fma64Ops m
    let bias := add_int (ops.exponent x) (ops.exponent y)
    let e := JuliaLean.base.math.exponentFiniteNonzero x + JuliaLean.base.math.exponentFiniteNonzero y
    bias.val = e ∧ (neg_int bias).val = -e := by
  let ex := JuliaLean.base.math.exponentFiniteNonzero x
  let ey := JuliaLean.base.math.exponentFiniteNonzero y
  let bias := add_int ((fma64Ops m).exponent x) ((fma64Ops m).exponent y)
  have hxE := fmaExponentFloat64Bounds x hx hx0
  have hyE := fmaExponentFloat64Bounds y hy hy0
  change -1074 ≤ ex ∧ ex ≤ 1023 at hxE
  change -1074 ≤ ey ∧ ey ≤ 1023 at hyE
  have h : bias.val = ex+ey := by
    unfold bias
    rw [add_int_val]
    change wrapInt .i64 (wrapInt .i64 ex + wrapInt .i64 ey) = ex+ey
    rw [mfWrap64 ex (by omega) (by omega), mfWrap64 ey (by omega) (by omega)]
    exact mfWrap64 _ (by omega) (by omega)
  refine ⟨h, ?_⟩
  change (neg_int bias).val = -(ex+ey)
  rw [neg_int_val, h]
  exact mfWrap64 _ (by omega) (by omega)

open JuliaLean.Derived.Topic10.Group1.SmallExact
  JuliaLean.Bindings.base.math JuliaLean.base.floatfuncs in
private theorem fmaTwoMulNormalizedExactKeys (m : JuliaLean.Bindings.base.math.Machine)
    (x y : FV .f64) (hw : haveFma m .f64 = false)
    (ex : x.expField = 1023) (ey : y.expField = 1023) :
    let out := two_mul_Float64 (fma64Ops m) x y
    out.1.isfinite = true ∧ out.2.isfinite = true ∧
      (out.1.key+out.2.key)*((2^1074 : Nat) : Int) = x.key*y.key := by
  have value (a : FV .f64) (he : a.expField = 1023) :
      a.key = signed a.signbit ((a.frac+2^52)*2^1022) := by
    simpa only [he] using fmaNormalFloat64Key a (by omega)
  have kx := value x ex
  have ky := value y ey
  obtain ⟨_, fh, fl, hk⟩ := fmaTwoMulNormalizedExact m x y hw ex ey
  refine ⟨fh, fl, ?_⟩
  rw [hk, kx, ky, fmaSignedMul]
  let a := x.frac+2^52
  let b := y.frac+2^52
  let s := x.signbit != y.signbit
  change signed s (a*b*2^970) * ((2^1074 : Nat) : Int) =
    signed s ((a*2^1022)*(b*2^1022))
  rw [signed_mul]
  apply congrArg (signed s)
  calc
    _ = a*b*2^(970+1074) := by rw [Nat.mul_assoc (a*b), ← Nat.pow_add]
    _ = a*b*2^(1022+1022) := rfl
    _ = _ := by
      rw [Nat.pow_add]
      exact (show ∀ a b w : Nat, a*b*(w*w) = (a*w)*(b*w) from by intros; ac_rfl) a b _

open JuliaLean.Bindings.base.math JuliaLean.base.floatfuncs in
theorem fmaTwoMulNormalizedExactSum (m : Machine)
    (x y : FV .f64) (hw : haveFma m .f64 = false)
    (ex : x.expField = 1023) (ey : y.expField = 1023) :
    let out := two_mul_Float64 (fma64Ops m) x y
    out.1.isfinite = true ∧ out.2.isfinite = true ∧
      JuliaLean.Proofs.base.floatfuncs.TwoMulExactSum x y out.1 out.2 := by
  have finite (v : FV .f64) (hv : v.expField = 1023) : v.isfinite = true := by
    simpa only [Fl.isfinite, hv] using (show (1023 != FTy.f64.fmt.emax) = true by decide)
  obtain ⟨fh, fl, hk⟩ := fmaTwoMulNormalizedExactKeys m x y hw ex ey
  exact ⟨fh, fl, fmaTwoMulExactSumOfKeys .f64 x y _ _ (finite x ex) (finite y ey) fh fl hk⟩

private theorem fmaCombineDyadicScales (A B X Y e f : Int)
    (hx : A*((2^e.toNat : Nat) : Int) = X*((2^(-e).toNat : Nat) : Int))
    (hy : B*((2^f.toNat : Nat) : Int) = Y*((2^(-f).toNat : Nat) : Int)) :
    (A*B)*((2^(e+f).toNat : Nat) : Int) =
      (X*Y)*((2^(-(e+f)).toNat : Nat) : Int) := by
  let P (k : Nat) : Int := (2^k : Nat)
  change A*P e.toNat = X*P (-e).toNat at hx
  change B*P f.toNat = Y*P (-f).toNat at hy
  have hP (j k : Nat) : P j*P k = P (j+k) := by
    dsimp only [P]
    rw [Nat.pow_add, Int.natCast_mul]
  let p := e.toNat + f.toNat
  let q := (-e).toNat + (-f).toNat
  have hp : (e+f).toNat + q = (-(e+f)).toNat + p := by
    dsimp only [p, q]
    have h₁ := Int.toNat_sub_toNat_neg e
    have h₂ := Int.toNat_sub_toNat_neg f
    have h₃ := Int.toNat_sub_toNat_neg (e+f)
    omega
  have h : A*B*P p = X*Y*P q := calc
    _ = (A*P e.toNat)*(B*P f.toNat) := by rw [show P p = _ from (hP _ _).symm]; ac_rfl
    _ = (X*P (-e).toNat)*(Y*P (-f).toNat) := by rw [hx, hy]
    _ = _ := by rw [show P q = _ from (hP _ _).symm]; ac_rfl
  change A*B*P (e+f).toNat = X*Y*P (-(e+f)).toNat
  have hq : P q ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos q))
  apply Int.eq_of_mul_eq_mul_right hq
  calc
    _ = A*B*P ((e+f).toNat + q) := by rw [← hP (e+f).toNat q, Int.mul_assoc]
    _ = (A*B*P p)*P (-(e+f)).toNat := by rw [hp, ← hP]; ac_rfl
    _ = _ := by rw [h]; ac_rfl

open JuliaLean.Bindings.base.math JuliaLean.base.int JuliaLean.base.floatfuncs in
theorem fmaNormalizedProductScale (m : Machine) (x y : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hx₀ : x.magnitude ≠ 0) (hy₀ : y.magnitude ≠ 0) :
    let ops := fma64Ops m
    let normalize := fun a =>
      let b := if ops.issubnormal a then ops.mul a ops.pow2_52 else a
      ops.fromBits (or_int (and_int (ops.bits b) (not_int ops.exponentMask)) ops.exponentOne)
    let out := two_mul_Float64 ops (normalize x) (normalize y)
    let e := JuliaLean.base.math.exponentFiniteNonzero x +
      JuliaLean.base.math.exponentFiniteNonzero y
    out.1.isfinite = true ∧ out.2.isfinite = true ∧
      (out.1.key+out.2.key)*((2^1074 : Nat) : Int)*((2^e.toNat : Nat) : Int) =
        x.key*y.key*((2^(-e).toNat : Nat) : Int) := by
  let ops := fma64Ops m
  let normalize := fun a =>
    let b := if ops.issubnormal a then ops.mul a ops.pow2_52 else a
    ops.fromBits (or_int (and_int (ops.bits b) (not_int ops.exponentMask)) ops.exponentOne)
  obtain ⟨ex, _, kx⟩ := fmaNormalizeFloat64 m x hx hx₀
  obtain ⟨ey, _, ky⟩ := fmaNormalizeFloat64 m y hy hy₀
  change (normalize x).expField = 1023 at ex
  change (normalize y).expField = 1023 at ey
  obtain ⟨fh, fl, hk⟩ := fmaTwoMulNormalizedExactKeys m _ _ hw ex ey
  dsimp only
  refine ⟨fh, fl, ?_⟩
  rw [hk]
  exact fmaCombineDyadicScales _ _ _ _ _ _ kx ky

open JuliaLean.Bindings.base.math in
open JuliaLean.Proofs.base.math (QPowTwo QMul) in
open JuliaLean.Derived.Topic4.Group9 (generic_bound_ldexp_finite_value) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
theorem fmaLdexp64Key (m : JuliaLean.Bindings.base.math.Machine)
    (v : FV .f64) (e : Int) (hv : v.isfinite = true) :
    ldexp64 m v e = Fl.roundRat (v.key*((2^e.toNat : Nat) : Int))
      (2^1074*2^(-e).toNat) v.signbit := by
  rw [ldexp64_eq, generic_bound_ldexp_finite_value m v e hv]
  have he : QPowTwo e = (((2^e.toNat : Nat) : Int), 2^(-e).toNat) := by
    unfold QPowTwo
    by_cases h : 0 ≤ e
    · rw [if_pos h, show (-e).toNat = 0 by omega, Nat.pow_zero, Int.natCast_pow]
      rfl
    · rw [if_neg h, show e.toNat = 0 by omega, Nat.pow_zero] <;> rfl
  rw [he]
  let p : Int := (2^e.toNat : Nat)
  let q : Nat := 2^(-e).toNat
  let d : Nat := 2^1074
  change (Fl.roundRat (v.toRat.1*p) (v.toRat.2*q) v.signbit : FV .f64) =
    Fl.roundRat (v.key*p) (d*q) v.signbit
  obtain ⟨hden, hkey⟩ := Fl.toRat_key JuliaLean.Promotion.good_double v hv
  change v.toRat.1*(d : Int) = v.key*(v.toRat.2 : Int) at hkey
  have hd : 0 < d := Nat.two_pow_pos _
  have hq : 0 < q := Nat.two_pow_pos _
  have hn : v.toRat.1*p*(d : Int) = v.key*p*(v.toRat.2 : Int) := calc
    _ = v.toRat.1*(d : Int)*p := by ac_rfl
    _ = _ := by rw [hkey]; ac_rfl
  calc
    _ = Fl.roundRat (v.toRat.1*p*(d : Int)) (v.toRat.2*q*d) v.signbit :=
      (roundRat_common_factor _ _ d _ (Nat.mul_pos hden hq) hd).symm
    _ = Fl.roundRat (v.key*p*(v.toRat.2 : Int)) (d*q*v.toRat.2) v.signbit := by
      rw [hn, show v.toRat.2*q*d = d*q*v.toRat.2 by ac_rfl]
    _ = _ := roundRat_common_factor _ _ _ _ (Nat.mul_pos hd hq) hden

open JuliaLean.Bindings.base.math (Machine ldexp64) in
private theorem fmaLdexp64Zero (m : Machine) (s : Bool) (e : Int) :
    ldexp64 m (Fl.zero s) e = Fl.zero s := by
  rw [fmaLdexp64Key m _ e (fmaZeroParts .f64 s).2.2.1,
    show (Fl.zero s : FV .f64).key = 0 by cases s <;> decide,
    (fmaZeroParts .f64 s).2.2.2.2, Int.zero_mul]
  exact fmaRoundExactZero _ _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))

open JuliaLean.Bindings.base.math (cmpZero64) in
open JuliaLean.base.operators in
open JuliaLean.Proofs.base.float (isnan_IEEEFloat_eq signbit_float_eq) in
open JuliaLean.Proofs.base.math (mfKeySign mfMagZeroOfKey) in
theorem fmaCmpZero64 (x : FV .f64) (hx : x.isfinite = true) :
    (cmpZero64 x).val = if x.signbit then -1 else if x.iszero then 0 else 1 := by
  let i := JInt.lit .i64 0
  let z : FV .f64 := Fl.zero false
  have hfloat : floatOfInt .f64 i = z := by decide
  have hsign : JuliaLean.base.int.signbit_Integer i = false := by decide
  have hleft : lt_FI x i = lt_float x z := by
    change lt_Tf_Ti_exact x i = _
    have h : JuliaLean.base.int.lt (unsafe_trunc .i64 (floatOfInt .f64 i)) i = false := by decide
    simp only [lt_Tf_Ti_exact, h, Bool.and_false, Bool.or_false]
    rw [hfloat]
    rfl
  have hright : lt_IF i x = lt_float z x := by
    change lt_Ti_Tf_exact i x = _
    have h : (eq_IEEEFloat (floatOfInt .f64 i)
        (floatOfInt .f64 (JuliaLean.base.int.typemax .i64)) ||
        JuliaLean.base.int.lt i (unsafe_trunc .i64 (floatOfInt .f64 i))) = false := by decide
    simp only [lt_Ti_Tf_exact, h, Bool.and_false, Bool.or_false]
    rw [hfloat]
    rfl
  have hn := approxFiniteNotNan hx
  have hzn : z.isnan = false := by decide
  have hzk : z.key = 0 := by decide
  have hL : lt_float x z = decide (x.key < 0) := by
    change Fl.lt x z = _
    rw [Fl.lt_key hn hzn, hzk]
  have hR : lt_float z x = decide (0 < x.key) := by
    change Fl.lt z x = _
    rw [Fl.lt_key hzn hn, hzk]
  change (JInt.wrap .i64 (cmp
    (islessFloatReal isnan_IEEEFloat (fun _ : JInt .i64 => false)
      signbit_float JuliaLean.base.int.signbit_Integer lt_FI)
    (islessRealFloat (fun _ : JInt .i64 => false) isnan_IEEEFloat
      JuliaLean.base.int.signbit_Integer signbit_float lt_IF) x i)).val = _
  simp only [cmp, islessFloatReal, islessRealFloat, signless,
    unaryPredPair_pair_left, unaryPredPair_pair_right, bitAnd_eq, bitOr_eq,
    isnan_IEEEFloat_eq, signbit_float_eq, hn, hsign, hleft, hright, hL, hR,
    Bool.not_false, Bool.true_and, Bool.and_true, Bool.false_and, Bool.false_or]
  cases hs : x.signbit
  · have hnonneg : 0 ≤ x.key := (mfKeySign x).2 hs
    have hnlt : ¬x.key < 0 := Int.not_lt.mpr hnonneg
    cases hz : x.iszero
    · have hne : x.key ≠ 0 := by
        intro hk
        have hm := mfMagZeroOfKey x hk
        simp only [Fl.iszero, hm, beq_self_eq_true] at hz
        cases hz
      have hpos : 0 < x.key := by omega
      simp only [hs, decide_eq_false hnlt, decide_eq_true hpos, Bool.false_or,
        Bool.false_eq_true, ite_false, ifelseValue]
      decide
    · have hk : x.key = 0 := by
        rw [fmaZeroRepr .f64 x hz, hs]
        exact hzk
      simp only [hs, hk, decide_eq_false (Int.lt_irrefl 0), Bool.false_or,
        Bool.false_eq_true, ite_false, ite_true, ifelseValue]
      decide
  · simp only [hs, Bool.true_or, ite_true]
    decide

open JuliaLean.Bindings.base.math (cmpZero64) in
open JuliaLean.Proofs.base.math (mfKeySign mfMagZeroOfKey) in
private theorem fmaCmpZero64OfKey (x : FV .f64) (hx : x.isfinite = true)
    (hz : x.key = 0 → x.signbit = false) :
    (cmpZero64 x).val = x.key.sign := by
  rw [fmaCmpZero64 x hx]
  by_cases h0 : x.key = 0
  · have hzero : x.iszero = true := by simp only [Fl.iszero, mfMagZeroOfKey x h0, beq_self_eq_true]
    simp only [hz h0, Bool.false_eq_true, ite_false, hzero, ite_true, h0, Int.sign_zero]
  · have hzero : x.iszero = false := by
      apply Bool.eq_false_iff.mpr
      exact fun h => h0 (JuliaLean.Proofs.base.float.FloatRoundDirections.finite_zero_key x h)
    by_cases hneg : x.key < 0
    · have hs : x.signbit = true := by
        cases hsb : x.signbit
        · exact (Int.not_lt.mpr ((mfKeySign x).2 hsb) hneg).elim
        · rfl
      simp only [hs, ite_true, Int.sign_eq_neg_one_of_neg hneg]
    · have hs : x.signbit = false := by
        cases hsb : x.signbit
        · rfl
        · have hnp := (mfKeySign x).1 hsb
          omega
      simp only [hs, hzero, Bool.false_eq_true, ite_false, Int.sign_eq_one_of_pos (by omega : 0 < x.key)]

open JuliaLean.Bindings.base.math (cmpZero64) in
open JuliaLean.Proofs.base.float in
private theorem fmaFloat64StepFromResidual (v t : FV .f64) (s : Bool) (n a : Nat)
    (hv : v.isfinite = true) (hm : 0 < v.magnitude) (hs : v.signbit = s)
    (hcmp : (cmpZero64 t).val = (if s then (a : Int)-(n : Int) else (n : Int)-(a : Int)).sign) :
    nextfloat_step v (cmpZero64 t) =
      bitcast_to_float .f64 (JuliaLean.base.int.add_int (bitcast_from_float FTy.f64.uintTy v)
        (JuliaLean.base.int.lit FTy.f64.uintTy (if n < a then -1 else if a < n then 1 else 0))) := by
  let k : Int := if s then (a : Int)-(n : Int) else (n : Int)-(a : Int)
  change (cmpZero64 t).val = k.sign at hcmp
  have step (b : Bool) (hb : if b then k < 0 else 0 < k) :
      cmpZero64 t = JInt.lit .i64 (if b then -1 else 1) := by
    apply JuliaLean.Proofs.base.int.jint_eq
    cases b
    · change 0 < k at hb
      rw [hcmp, Int.sign_eq_one_of_pos hb]
      rfl
    · change k < 0 at hb
      rw [hcmp, Int.sign_eq_neg_one_of_neg hb]
      rfl
  by_cases hlt : n < a
  · have hb : if !s then k < 0 else 0 < k := by cases s <;> simp only [k, Bool.false_eq_true, Bool.not_true, Bool.not_false, ite_true, ite_false] <;> omega
    rw [step (!s) hb, fmaNextWordStep .f64 v (!s) hv hm, hs, if_pos hlt]
    cases s <;> rfl
  · by_cases hgt : a < n
    · have hb : if s then k < 0 else 0 < k := by cases s <;> simp only [k, Bool.false_eq_true, ite_true, ite_false] <;> omega
      rw [step s hb, fmaNextWordStep .f64 v s hv hm, hs, if_neg hlt, if_pos hgt, if_pos rfl]
    · have hEq : n = a := by omega
      have hzero : k = 0 := by simp only [k, hEq, Int.sub_self, ite_self]
      rw [NextProofs.nextfloat_step_eq, hcmp, hzero, Int.sign_zero, if_neg hlt, if_neg hgt]
      change NextProofs.nextSpec v false 0 = _
      rw [NextProofs.spec_zero, fmaUnsignedAddZero, fmaBitcastRoundtrip]

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.math (fabs) in
open JuliaLean.Proofs.base.float (isless_IEEEFloat_eq) in
open JuliaLean.Proofs.base.math (mfFabsKey mfIslessKey mfKeyNatAbs) in
open JuliaLean.Derived.Topic4.Group9 (generic_abs_sign_all) in
theorem fmaAbsLessKey (m : Machine) (x y : FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    (fma64Ops m).isless ((fma64Ops m).abs x) ((fma64Ops m).abs y) =
      decide (x.key.natAbs < y.key.natAbs) := by
  obtain ⟨hxn, _, hxk⟩ := mfFabsKey x hx
  obtain ⟨hyn, _, hyk⟩ := mfFabsKey y hy
  change isless_IEEEFloat (fabs x) (fabs y) = _
  rw [isless_IEEEFloat_eq, mfIslessKey _ _ hxn hyn, generic_abs_sign_all x,
    hxk, hyk, ← mfKeyNatAbs x, ← mfKeyNatAbs y]
  simp only [Bool.false_and, Bool.or_false, Int.ofNat_lt]

open JuliaLean.Derived.Topic10.Group1.SmallExact in
open JuliaLean.Derived.Topic4.Group9 (generic_round64_abs_le_normal) in
open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Proofs.base.float (magKey_lt) in
open JuliaLean.Bindings.base.math (Machine haveFma fma64Ops) in
open JuliaLean.base.floatfuncs (two_mul_Float64) in
theorem fmaTwoMulAboveCutoff (m : Machine) (x y : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hp : (mul_float x y).isfinite = true)
    (hX : 2^105 ≤ x.key.natAbs) (hY : 2^105 ≤ y.key.natAbs)
    (hP : 2^105 < (mul_float x y).key.natAbs) :
    let out := two_mul_Float64 (fma64Ops m) x y
    out.1.isfinite = true ∧ out.2.isfinite = true ∧
      (out.1.key+out.2.key)*((2^1074 : Nat) : Int) = x.key*y.key := by
  let i := x.expField-1
  let j := y.expField-1
  let X := x.frac+2^52
  let Y := y.frac+2^52
  let K := x.key*y.key
  let s := x.signbit != y.signbit
  have field (v : FV .f64) (hv : 2^105 ≤ v.key.natAbs) : 54 ≤ v.expField := by
    apply Nat.le_of_not_gt
    intro h
    have hlt := magKey_lt FTy.f64.fmt v.magnitude
    rw [← mfKeyNatAbs v, ← Fl.expField_eq] at hlt
    change v.key.natAbs < 2^52*2^v.expField at hlt
    have he : 2^52*2^v.expField ≤ 2^105 := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ex := field x hX
  have ey := field y hY
  have kx : x.key = signed x.signbit (X*2^i) := fmaNormalFloat64Key x (by omega)
  have ky : y.key = signed y.signbit (Y*2^j) := fmaNormalFloat64Key y (by omega)
  have hk : K = signed s (X*Y*2^(i+j)) := by
    dsimp only [K]
    rw [kx, ky, fmaSignedMul, Nat.pow_add]
    exact congrArg (signed s) (by ac_rfl)
  have hka : K.natAbs = X*Y*2^(i+j) := by rw [hk, signed_natAbs]
  have hxf : X < 2^53 := Nat.add_lt_add_right (Nat.mod_lt _ (by decide : 0 < 2^52)) _
  have hyf : Y < 2^53 := Nat.add_lt_add_right (Nat.mod_lt _ (by decide : 0 < 2^52)) _
  have round : mul_float x y = Fl.roundRat K (2^2148) s := by
    rw [fmaMulRoundKeys x y hx hy]
    rfl
  have hg : 1074 ≤ i+j := by
    apply Nat.le_of_not_gt
    intro h
    let u : FV .f64 := Fl.ofBits 0x0360000000000000
    have hu : u.isfinite = true := by decide
    have huS : u.signbit = false := by decide
    have huE : 1 ≤ u.expField := by decide
    have huK : u.key = ((2^105 : Nat) : Int) := by decide
    have hbound : K.natAbs ≤ 2^1179 := by
      rw [hka, show (2^1179 : Nat) = 2^53*2^53*2^1073 by
        rw [← Nat.pow_add, ← Nat.pow_add]]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt hxf) (Nat.le_of_lt hyf))
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hc : (K.natAbs : Int)*(FTy.f64.fmt.den : Int) ≤ u.key*((2^2148 : Nat) : Int) := by
      rw [huK]
      apply Int.ofNat_le.mpr
      change K.natAbs*2^1074 ≤ 2^105*2^2148
      have hh := Nat.mul_le_mul_right (2^1074) hbound
      rw [← Nat.pow_add] at hh
      rwa [← Nat.pow_add]
    have hh := (generic_round64_abs_le_normal K 2148 s u hu huS huE hc).2
    rw [← round, huK] at hh
    exact (Nat.not_le_of_gt hP) (Int.ofNat_le.mp hh)
  have cap : X*Y*2^(i+j-1074) < 2^2098 := by
    apply Nat.lt_of_not_ge
    intro h
    have hb : 2^3172 ≤ K.natAbs := by
      rw [hka, show (2^3172 : Nat) = 2^2098*2^1074 by rw [← Nat.pow_add],
        ← show i+j-1074+1074 = i+j from Nat.sub_add_cancel hg,
        Nat.pow_add 2 (i+j-1074) 1074, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (2^1074) h
    have hn : K ≠ 0 := by
      intro h0
      rw [h0, Int.natAbs_zero] at hb
      exact (Nat.not_le_of_gt (Nat.two_pow_pos _)) hb
    have hl := (Nat.le_log2 (show K.natAbs ≠ 0 from by omega)).2 hb
    have ho : Fl.floorLog2Rat K.natAbs (2^2148) ≥ (FTy.f64.fmt.emax : Int)-FTy.f64.fmt.bias := by
      rw [floorLog2Rat_pow _ _ (show K.natAbs ≠ 0 from by omega)]
      change 1024 ≤ (K.natAbs.log2 : Int)-2148
      omega
    have hr : mul_float x y = Fl.inf (decide (K < 0)) := by
      rw [round]
      simp only [Fl.roundRat, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ite_false, ho, ite_true,
        beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.two_pow_pos 2148))]
    have hi (b : Bool) : (Fl.inf b : FV .f64).isfinite = false := by cases b <;> decide
    rw [hr, hi] at hp
    cases hp
  obtain ⟨fh, fl, hs⟩ := fmaTwoMulOnGrid m x y hw hx hy (by omega) (by omega)
    hg (by change 26 ≤ j; dsimp only [j]; omega) hp cap
  dsimp only
  refine ⟨fh, fl, ?_⟩
  change (two_mul_Float64 (fma64Ops m) x y).1.key +
    (two_mul_Float64 (fma64Ops m) x y).2.key = signed s (X*Y*2^(i+j-1074)) at hs
  change _ = K
  rw [hs, hk, signed_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hg]

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (two_mul_Float64) in
theorem fmaTwoMulWhenScaleTestsPass (m : Machine) (x y : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hp : (mul_float x y).isfinite = true) :
    let ops := fma64Ops m
    ops.isless (ops.abs x) ops.pow2_neg969 = false →
    ops.isless (ops.abs y) ops.pow2_neg969 = false →
    ops.isless (ops.abs (mul_float x y))
      (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false →
    let out := two_mul_Float64 ops x y
    out.1.isfinite = true ∧ out.2.isfinite = true ∧
      (out.1.key+out.2.key)*((2^1074 : Nat) : Int) = x.key*y.key := by
  dsimp only
  intro hX hY hP
  let ops := fma64Ops m
  let u := ops.pow2_neg969
  let v := ops.nextfloat u (JInt.lit .i64 1)
  have hu : u.isfinite = true := by dsimp only [u, ops, fma64Ops]; decide
  have hv : v.isfinite = true := by dsimp only [v, u, ops, fma64Ops]; decide
  have hau : ops.abs u = u := by dsimp only [u, ops, fma64Ops]; decide
  have hav : ops.abs v = v := by dsimp only [v, u, ops, fma64Ops]; decide
  have huk : u.key.natAbs = 2^105 := by dsimp only [u, ops, fma64Ops]; decide
  have hvk : 2^105 < v.key.natAbs := by dsimp only [v, u, ops, fma64Ops]; decide
  change ops.isless (ops.abs x) u = false at hX
  change ops.isless (ops.abs y) u = false at hY
  change ops.isless (ops.abs (mul_float x y)) v = false at hP
  rw [← hau, fmaAbsLessKey m x u hx hu, huk] at hX
  rw [← hau, fmaAbsLessKey m y u hy hu, huk] at hY
  rw [← hav, fmaAbsLessKey m _ v hp hv] at hP
  exact fmaTwoMulAboveCutoff m x y hw hx hy hp
    (Nat.le_of_not_gt (decide_eq_false_iff_not.mp hX))
    (Nat.le_of_not_gt (decide_eq_false_iff_not.mp hY))
    (Nat.lt_of_lt_of_le hvk (Nat.le_of_not_gt (decide_eq_false_iff_not.mp hP)))

open JuliaLean.Proofs.base.math (mfAddRat mfSubRat mfSumScale) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
private theorem fmaAddSubRoundKeys {T : FTy} (sub : Bool) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    (if sub then sub_float x y else add_float x y) =
      Fl.roundRat (x.key + (if sub then -1 else 1)*y.key) T.fmt.den
        (x.signbit && (if sub then !y.signbit else y.signbit)) := by
  let c : Int := if sub then -1 else 1
  let s := x.signbit && (if sub then !y.signbit else y.signbit)
  let n := x.toRat.1*(y.toRat.2 : Int) + c*(y.toRat.1*(x.toRat.2 : Int))
  let K := x.key+c*y.key
  obtain ⟨j, hden, hk⟩ := mfSumScale x y hx hy c
  change n*(T.fmt.den : Int) = K*((2^j : Nat) : Int) at hk
  have hj := Nat.two_pow_pos j
  have hd : 0 < T.fmt.den := Nat.two_pow_pos _
  have hround :
      (if sub then sub_float x y else add_float x y) = Fl.roundRat n (2^j) s := by
    rw [← hden]
    cases sub
    · exact mfAddRat x y hx hy
    · exact mfSubRat x y hx hy
  rw [hround]
  calc
    _ = Fl.roundRat (n*(T.fmt.den : Int)) (2^j*T.fmt.den) s :=
      (roundRat_common_factor n _ _ s hj hd).symm
    _ = Fl.roundRat (K*((2^j : Nat) : Int)) (T.fmt.den*2^j) s := by
      rw [hk, Nat.mul_comm (2^j) T.fmt.den]
    _ = _ := roundRat_common_factor K _ _ s hd hj

open JuliaLean.Proofs.RemainingGaps.RationalError (roundRat_half_spacing_abs roundingScale) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow) in
open JuliaLean.Proofs.base.float (good_fty) in
private theorem fmaRoundKeyError (T : FTy) (N : Int) (s : Bool) (hn : N ≠ 0)
    (hf : (Fl.roundRat N T.fmt.den s : FV T).isfinite = true) :
    let r : FV T := Fl.roundRat N T.fmt.den s
    2*(r.key-N).natAbs ≤ 2^(N.natAbs.log2-T.fmt.sb) := by
  let r : FV T := Fl.roundRat N T.fmt.den s
  let k := roundingScale T.fmt N T.fmt.den
  let j := N.natAbs.log2-T.fmt.sb
  let e := T.fmt.bias+T.fmt.sb-1
  have hb := (good_fty T).bias_pos
  have hlog : Fl.floorLog2Rat N.natAbs T.fmt.den = (N.natAbs.log2 : Int)-e :=
    floorLog2Rat_pow _ _ (by omega)
  have he : k+(e : Int) = (j : Int) := by
    dsimp only [k, roundingScale, j]
    rw [hlog]
    dsimp only [e]
    omega
  have hp : T.fmt.den*2^k.toNat = 2^j*2^(-k).toNat := by
    change 2^e*2^k.toNat = _
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    have := Int.toNat_sub_toNat_neg k
    omega
  obtain ⟨hd, hk⟩ := Fl.toRat_key (good_fty T) r hf
  have herr : 2*(r.toRat.1*(T.fmt.den : Int)-N*(r.toRat.2 : Int)).natAbs*2^(-k).toNat ≤
      T.fmt.den*r.toRat.2*2^k.toNat := by
    cases T
    · exact roundRat_half_spacing_abs .f16 N _ s (Fmt.den_pos _) hf
    · exact roundRat_half_spacing_abs .f32 N _ s (Fmt.den_pos _) hf
    · exact roundRat_half_spacing_abs .f64 N _ s (Fmt.den_pos _) hf
  rw [hk, ← Int.sub_mul, Int.natAbs_mul, Int.natAbs_natCast] at herr
  have h₁ : T.fmt.den*r.toRat.2*2^k.toNat = (2^j*2^(-k).toNat)*r.toRat.2 := by
    rw [← hp]
    ac_rfl
  change 2*(r.key-N).natAbs ≤ 2^j
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hd (Nat.two_pow_pos (-k).toNat))
  calc
    _ = 2*((r.key-N).natAbs*r.toRat.2)*2^(-k).toNat := by ac_rfl
    _ ≤ T.fmt.den*r.toRat.2*2^k.toNat := herr
    _ = (2^j*2^(-k).toNat)*r.toRat.2 := h₁
    _ = _ := by ac_rfl

open JuliaLean.Proofs.RemainingGaps.RationalError (roundRat_half_spacing_abs roundingScale) in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundRat_finite_of_exponent) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow) in
private theorem fma64RoundDyadicError (N : Int) (d K : Nat) (s : Bool)
    (hK : K ≤ 2096) (hN : N.natAbs ≤ 2^(K+d)) :
    let r : FV .f64 := Fl.roundRat N (2^1074*2^d) s
    r.isfinite = true ∧ 2*(r.key*((2^d : Nat) : Int)-N).natAbs ≤ 2^d*2^(K-52) := by
  let F : Nat := 2^1074
  let D : Nat := 2^d
  let r : FV .f64 := Fl.roundRat N (F*D) s
  have hF : 0 < F := Nat.two_pow_pos _
  have hD : 0 < D := Nat.two_pow_pos _
  by_cases hn : N = 0
  · rw [hn, fmaRoundExactZero _ _ (Nat.mul_pos hF hD)]
    dsimp only
    rw [show (Fl.zero s : FV .f64).key = 0 by cases s <;> decide]
    simp only [(fmaZeroParts .f64 s).2.2.1, Int.zero_mul, Int.sub_self, Int.natAbs_zero,
      Nat.mul_zero, Nat.zero_le, and_self]
  have hL : N.natAbs.log2 ≤ K+d := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (by omega)).mpr
    exact Nat.lt_of_le_of_lt hN (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hLog : Fl.floorLog2Rat N.natAbs (F*D) = (N.natAbs.log2 : Int)-1074-d := by
    change Fl.floorLog2Rat N.natAbs (2^1074*2^d) = _
    rw [← Nat.pow_add, floorLog2Rat_pow _ _ (by omega)]
    omega
  have hf : r.isfinite = true := by
    apply roundRat_finite_of_exponent .f64 _ _ _ (Nat.mul_pos hF hD)
    rw [hLog]
    change (N.natAbs.log2 : Int)-1074-d+1 < 1024
    omega
  refine ⟨hf, ?_⟩
  let k := roundingScale FTy.f64.fmt N (F*D)
  have hScale : -1074 ≤ k ∧ k+1074 ≤ (K-52 : Nat) := by
    change -1074 ≤ max (Fl.floorLog2Rat N.natAbs (F*D)-52) (-1074) ∧
      max (Fl.floorLog2Rat N.natAbs (F*D)-52) (-1074)+1074 ≤ (K-52 : Nat)
    rw [hLog, Int.max_def]
    split <;> omega
  have hpow : F*2^k.toNat ≤ 2^(K-52)*2^(-k).toNat := by
    change 2^1074*2^k.toNat ≤ _
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := Int.toNat_sub_toNat_neg k; omega)
  obtain ⟨hrD, hrK⟩ := Fl.toRat_key JuliaLean.Promotion.good_double r hf
  change r.toRat.1*(F : Int) = r.key*(r.toRat.2 : Int) at hrK
  have hE := roundRat_half_spacing_abs .f64 N (F*D) s (Nat.mul_pos hF hD) hf
  change 2*(r.toRat.1*((F*D : Nat) : Int)-N*(r.toRat.2 : Int)).natAbs*2^(-k).toNat ≤
    F*D*r.toRat.2*2^k.toNat at hE
  have hkey : r.toRat.1*((F*D : Nat) : Int)-N*(r.toRat.2 : Int) =
      (r.key*(D : Int)-N)*(r.toRat.2 : Int) := by
    rw [Int.natCast_mul, ← Int.mul_assoc, hrK, Int.sub_mul]
    congr 1
    ac_rfl
  rw [hkey, Int.natAbs_mul, Int.natAbs_natCast] at hE
  change 2*(r.key*(D : Int)-N).natAbs ≤ D*2^(K-52)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hrD (Nat.two_pow_pos (-k).toNat))
  calc
    _ = 2*((r.key*(D : Int)-N).natAbs*r.toRat.2)*2^(-k).toNat := by ac_rfl
    _ ≤ F*D*r.toRat.2*2^k.toNat := hE
    _ = (F*2^k.toNat)*(D*r.toRat.2) := by ac_rfl
    _ ≤ (2^(K-52)*2^(-k).toNat)*(D*r.toRat.2) := Nat.mul_le_mul_right _ hpow
    _ = _ := by ac_rfl

private theorem fma64RoundDyadicBound (N : Int) (d K : Nat) (s : Bool)
    (hK : K ≤ 2096) (hN : N.natAbs ≤ 2^(K+d)) :
    let r : FV .f64 := Fl.roundRat N (2^1074*2^d) s
    r.isfinite = true ∧ r.key.natAbs ≤ 2^(K+1) := by
  let r : FV .f64 := Fl.roundRat N (2^1074*2^d) s
  let D : Nat := 2^d
  obtain ⟨hf, herr⟩ := fma64RoundDyadicError N d K s hK hN
  change 2*(r.key*(D : Int)-N).natAbs ≤ D*2^(K-52) at herr
  have hT := Int.natAbs_add_le (r.key*(D : Int)-N) N
  rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at hT
  change r.key.natAbs*D ≤ (r.key*(D : Int)-N).natAbs+N.natAbs at hT
  rw [Nat.pow_add] at hN
  have hB := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show K-52 ≤ K by omega))
  have hLim : r.key.natAbs*D ≤ 2^(K+1)*D := by
    rw [Nat.pow_succ', Nat.mul_assoc]
    rw [Nat.mul_comm D (2^(K-52))] at herr
    change N.natAbs ≤ 2^K*D at hN
    omega
  exact ⟨hf, (Nat.mul_le_mul_right_iff (Nat.two_pow_pos d)).mp hLim⟩

private theorem fma64RoundDyadicTiny (N : Int) (d : Nat) (s : Bool)
    (hN : 4*N.natAbs ≤ 2^d) :
    let r : FV .f64 := Fl.roundRat N (2^1074*2^d) s
    r.isfinite = true ∧ r.key = 0 := by
  let r : FV .f64 := Fl.roundRat N (2^1074*2^d) s
  let D : Nat := 2^d
  obtain ⟨hf, herr⟩ := fma64RoundDyadicError N d 0 s (by decide) (by rw [Nat.zero_add]; omega)
  have hT := Int.natAbs_add_le (r.key*(D : Int)-N) N
  rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at hT
  change 2*(r.key*(D : Int)-N).natAbs ≤ D*2^(0-52) at herr
  simp only [Nat.zero_sub, Nat.pow_zero, Nat.mul_one] at herr
  refine ⟨hf, ?_⟩
  by_cases hk : r.key = 0
  · exact hk
  exfalso
  have hP := Nat.mul_le_mul_right D (show 1 ≤ r.key.natAbs by omega)
  rw [Nat.one_mul] at hP
  have hD : 0 < D := Nat.two_pow_pos _
  change 4*N.natAbs ≤ D at hN
  omega

private theorem fma64AddSubSmallBound (sub : Bool) (a b : FV .f64)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (hCap : a.key.natAbs+b.key.natAbs ≤ 2^1200) :
    let r := if sub then sub_float a b else add_float a b
    r.isfinite = true ∧ r.key.natAbs ≤ 4*(a.key.natAbs+b.key.natAbs) := by
  dsimp only
  rw [fmaAddSubRoundKeys sub a b ha hb]
  let N := a.key + (if sub then -1 else 1)*b.key
  let s := a.signbit && (if sub then !b.signbit else b.signbit)
  change (Fl.roundRat N (2^1074) s : FV .f64).isfinite = true ∧
    (Fl.roundRat N (2^1074) s : FV .f64).key.natAbs ≤ 4*(a.key.natAbs+b.key.natAbs)
  have hN : N.natAbs ≤ a.key.natAbs+b.key.natAbs := by
    have h := Int.natAbs_add_le a.key ((if sub then -1 else 1)*b.key)
    change _ ≤ _ at h
    cases sub <;> simpa only [N, Bool.false_eq_true, ite_false, ite_true, Int.neg_one_mul,
      Int.one_mul, Int.natAbs_neg] using h
  by_cases h0 : N = 0
  · rw [h0, fmaRoundExactZero _ _ (Nat.two_pow_pos _)]
    rw [show (Fl.zero s : FV .f64).key.natAbs = 0 by generalize s = c; cases c <;> decide]
    exact ⟨(fmaZeroParts .f64 s).2.2.1, Nat.zero_le _⟩
  let K := N.natAbs.log2
  have hL : 2^K ≤ N.natAbs := Nat.log2_self_le (by omega)
  have hU : N.natAbs < 2^(K+1) := Nat.lt_log2_self
  have hK : K ≤ 1200 := by
    apply Nat.le_of_lt_succ
    exact (Nat.log2_lt (by omega)).mpr (Nat.lt_of_le_of_lt (Nat.le_trans hN hCap)
      (Nat.pow_lt_pow_right (by decide) (by decide)))
  obtain ⟨hf, hr⟩ := fma64RoundDyadicBound N 0 (K+1) s (by omega)
    (by rw [Nat.add_zero]; exact Nat.le_of_lt hU)
  rw [Nat.pow_zero, Nat.mul_one] at hf hr
  refine ⟨hf, Nat.le_trans hr ?_⟩
  rw [show K+1+1 = 2+K by omega, Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_trans hL hN)

open JuliaLean.base.floatfuncs (Float64FmaOps two_mul_Float64 twoMulFloat64Source splitbits_Float64) in
private theorem fma64TwoMulSoftware (ops : Float64FmaOps) (x y : FV .f64)
    (hw : ops.haveFma = false) :
    let a := splitbits_Float64 ops.truncbits x
    let b := splitbits_Float64 ops.truncbits y
    let c := splitbits_Float64 ops.truncbits b.2
    let p := ops.mul x y
    let u := ops.sub (ops.sub (ops.sub p (ops.mul a.1 b.1)) (ops.mul a.2 b.1)) (ops.mul a.1 b.2)
    two_mul_Float64 ops x y = (p, ops.add (ops.sub (ops.mul a.2 c.1) u) (ops.mul c.2 a.2)) := by
  dsimp only
  unfold two_mul_Float64 twoMulFloat64Source
  simp only [hw, Bool.false_eq_true, ite_false]

private theorem fma64SmallSumCap (a b B C L : Nat)
    (ha : a ≤ C*B) (hb : b ≤ B) (h : C+1 ≤ L) :
    a+b ≤ L*B := by
  calc
    _ ≤ C*B+B := Nat.add_le_add ha hb
    _ = (C+1)*B := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ L*B := Nat.mul_le_mul_right B h

private theorem fma64SmallSumCapOne (a b B : Nat) (ha : a ≤ B) (hb : b ≤ B) :
    a+b ≤ 2*B := by omega

private theorem fma64SmallTailCap (B a b c : Nat)
    (ha : a ≤ 4*(2^10*B)) (hb : b ≤ B) (hc : c ≤ 4*(a+b)) : c ≤ 2^15*B := by
  omega

private theorem fma64SubSmallProducts (B : Nat) (u v : FV .f64) (j : Nat)
    (hu : u.isfinite = true) (hv : v.isfinite = true)
    (h : u.key.natAbs+v.key.natAbs ≤ 2^j*B) (hj : j ≤ 16)
    (hCap : 2^16*B ≤ 2^1200) :
    (sub_float u v).isfinite = true ∧ (sub_float u v).key.natAbs ≤ (4*2^j)*B := by
  have hCap' := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hj)
  obtain ⟨hf, hk⟩ := fma64AddSubSmallBound true u v hu hv (Nat.le_trans h (Nat.le_trans hCap' hCap))
  rw [Nat.mul_assoc]
  exact ⟨hf, Nat.le_trans hk (Nat.mul_le_mul_left 4 h)⟩

private theorem fma64SmallProductCorrection (B : Nat) (p p₁ p₂ p₃ p₄ p₅ : FV .f64)
    (hCap : 2^16*B ≤ 2^1200)
    (hp : p.isfinite = true ∧ p.key.natAbs ≤ B)
    (hp₁ : p₁.isfinite = true ∧ p₁.key.natAbs ≤ B)
    (hp₂ : p₂.isfinite = true ∧ p₂.key.natAbs ≤ B)
    (hp₃ : p₃.isfinite = true ∧ p₃.key.natAbs ≤ B)
    (hp₄ : p₄.isfinite = true ∧ p₄.key.natAbs ≤ B)
    (hp₅ : p₅.isfinite = true ∧ p₅.key.natAbs ≤ B) :
    let u₁ := sub_float p p₁
    let u₂ := sub_float u₁ p₂
    let u₃ := sub_float u₂ p₃
    let u₄ := sub_float p₄ u₃
    let s := add_float u₄ p₅
    s.isfinite = true ∧ s.key.natAbs ≤ 2^15*B := by
  let u₁ := sub_float p p₁
  let u₂ := sub_float u₁ p₂
  let u₃ := sub_float u₂ p₃
  let u₄ := sub_float p₄ u₃
  have H₁ := fma64SubSmallProducts B p p₁ 1 hp.1 hp₁.1
    (fma64SmallSumCapOne _ _ _ hp.2 hp₁.2) (by decide) hCap
  have H₂ := fma64SubSmallProducts B u₁ p₂ 4 H₁.1 hp₂.1
    (fma64SmallSumCap _ _ B (4*2^1) (2^4) H₁.2 hp₂.2 (by omega)) (by decide) hCap
  have H₃ := fma64SubSmallProducts B u₂ p₃ 7 H₂.1 hp₃.1
    (fma64SmallSumCap _ _ B (4*2^4) (2^7) H₂.2 hp₃.2 (by omega)) (by decide) hCap
  have H₄ := fma64SubSmallProducts B p₄ u₃ 10 hp₄.1 H₃.1
    (by rw [Nat.add_comm (Fl.key p₄).natAbs (Fl.key u₃).natAbs]
        exact fma64SmallSumCap _ _ B (4*2^7) (2^10) H₃.2 hp₄.2 (by omega))
    (by decide) hCap
  have H₅ := fma64AddSubSmallBound false u₄ p₅ H₄.1 hp₅.1
    (Nat.le_trans (fma64SmallSumCap _ _ B (4*2^10) (2^16) H₄.2 hp₅.2 (by omega)) hCap)
  exact ⟨H₅.1, fma64SmallTailCap B _ _ _ (by simpa only [Nat.mul_assoc] using H₄.2) hp₅.2 H₅.2⟩

private theorem fma64FiniteMulComm (a b : FV .f64) (ha : a.isfinite = true) (hb : b.isfinite = true) :
    mul_float a b = mul_float b a := by
  rw [fmaMulRoundKeys a b ha hb, fmaMulRoundKeys b a hb ha, Int.mul_comm a.key b.key, bne_comm]

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (two_mul_Float64 splitbits_Float64) in
private theorem fma64TwoMulOfSmallProducts (m : Machine) (x y : FV .f64) (B : Nat)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hCap : 2^16*B ≤ 2^1200)
    (hmul : ∀ a b : FV .f64, a.isfinite = true → b.isfinite = true →
      a.key.natAbs ≤ x.key.natAbs → b.key.natAbs ≤ y.key.natAbs →
      (mul_float a b).isfinite = true ∧ (mul_float a b).key.natAbs ≤ B) :
    let p := two_mul_Float64 (fma64Ops m) x y
    p.1.isfinite = true ∧ p.2.isfinite = true ∧
      p.1.key.natAbs ≤ B ∧ p.2.key.natAbs ≤ 2^15*B := by
  let ops := fma64Ops m
  let a := splitbits_Float64 ops.truncbits x
  let b := splitbits_Float64 ops.truncbits y
  let c := splitbits_Float64 ops.truncbits b.2
  obtain ⟨haf, hag, ha₁, ha₂⟩ := fma64SplitBounds m x hx
  obtain ⟨hbf, hbg, hb₁, hb₂⟩ := fma64SplitBounds m y hy
  obtain ⟨hcf, hcg, hc₁, hc₂⟩ := fma64SplitBounds m b.2 hbg
  have hp := hmul x y hx hy (Nat.le_refl _) (Nat.le_refl _)
  have hp₁ := hmul a.1 b.1 haf hbf ha₁ hb₁
  have hp₂ := hmul a.2 b.1 hag hbf ha₂ hb₁
  have hp₃ := hmul a.1 b.2 haf hbg ha₁ hb₂
  have hp₄ := hmul a.2 c.1 hag hcf ha₂ (Nat.le_trans hc₁ hb₂)
  have hm₅ := hmul a.2 c.2 hag hcg ha₂ (Nat.le_trans hc₂ hb₂)
  rw [fma64FiniteMulComm a.2 c.2 hag hcg] at hm₅
  let p := mul_float x y
  let p₁ := mul_float a.1 b.1
  let p₂ := mul_float a.2 b.1
  let p₃ := mul_float a.1 b.2
  let p₄ := mul_float a.2 c.1
  let p₅ := mul_float c.2 a.2
  let u := sub_float (sub_float (sub_float p p₁) p₂) p₃
  let low := add_float (sub_float p₄ u) p₅
  have hlow : low.isfinite = true ∧ low.key.natAbs ≤ 2^15*B :=
    fma64SmallProductCorrection B p p₁ p₂ p₃ p₄ p₅ hCap hp hp₁ hp₂ hp₃ hp₄ hm₅
  have hw' : ops.haveFma = false := hw
  have hPair : two_mul_Float64 ops x y = (p, low) :=
    fma64TwoMulSoftware ops x y hw'
  change (two_mul_Float64 ops x y).1.isfinite = true ∧
    (two_mul_Float64 ops x y).2.isfinite = true ∧
    (two_mul_Float64 ops x y).1.key.natAbs ≤ B ∧ (two_mul_Float64 ops x y).2.key.natAbs ≤ 2^15*B
  rw [hPair]
  exact ⟨hp.1, hlow.1, hp.2, hlow.2⟩

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed floorLog2Rat_pow) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Proofs.base.float (good_fty) in
private theorem fmaRoundKeyPacked {T : FTy} (N : Int) (s : Bool)
    (hn : N ≠ 0) (hc : N.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1)) :
    let j := N.natAbs.log2-T.fmt.sb
    (Fl.roundRat N T.fmt.den s : FV T) =
      Fl.packRounded (decide (N < 0)) (Fl.roundQuotient N.natAbs (2^j))
        ((j : Int)-(T.fmt.bias+T.fmt.sb-1 : Nat)) := by
  let E := T.fmt.bias+T.fmt.sb-1
  let j := N.natAbs.log2-T.fmt.sb
  let k : Int := -(E : Int)
  let neg := decide (N < 0)
  have hnA : N.natAbs ≠ 0 := by omega
  have hk : k.toNat = 0 := by dsimp only [k]; omega
  have hk' : (-k).toNat = E := by dsimp only [k]; omega
  have hE : T.fmt.den = 2^E := rfl
  have hlog : Fl.floorLog2Rat N.natAbs T.fmt.den = (N.natAbs.log2 : Int)-E :=
    floorLog2Rat_pow _ _ hnA
  have hb := (good_fty T).bias_pos
  have he := (good_fty T).emax_eq
  rw [← Nat.pow_add] at hc
  have hl := (Nat.log2_lt hnA).2 hc
  have hu : Fl.floorLog2Rat N.natAbs T.fmt.den < (T.fmt.emax : Int)-T.fmt.bias := by
    rw [hlog]
    dsimp only [E]
    omega
  have hd : -((T.fmt.bias : Int)+T.fmt.sb)-1 ≤ Fl.floorLog2Rat N.natAbs T.fmt.den := by
    rw [hlog]
    dsimp only [E]
    omega
  have hmax : max (Fl.floorLog2Rat N.natAbs T.fmt.den-T.fmt.sb)
      (1-(T.fmt.bias : Int)-T.fmt.sb) = k+j := by
    rw [hlog, Int.max_def]
    dsimp only [E,k,j]
    split <;> omega
  have hsign : signed neg N.natAbs = N := by
    by_cases hs : N < 0 <;> simp only [signed, neg, hs, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false] <;> omega
  have h := fmaRoundRatOnCoarseGrid T.fmt neg N.natAbs 1 k j (Nat.pos_of_ne_zero hnA) (by decide)
  dsimp only at h
  simp only [hk, hk', Nat.pow_zero, Nat.mul_one, Nat.one_mul, ← hE] at h
  change (Fl.roundRat N T.fmt.den s : FV T) =
    Fl.packRounded neg (rq N.natAbs (2^j)) ((j : Int)-E)
  have hp : (j : Int)-E = k+(j : Int) := by dsimp only [k]; omega
  rw [hp]
  have hsign' := JuliaLean.Derived.Topic10.Group1.floatCheckFlRoundRatZeroSign
    T.fmt N T.fmt.den s neg hn
  rw [hsign']
  simpa only [hsign] using h hu hd hmax

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.float (rounded_significand_bounds) in
private theorem fmaRoundNormalKey {T : FTy} (N : Int) (s : Bool)
    (hn : N ≠ 0) (hc : N.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1))
    (hl : T.fmt.sb ≤ N.natAbs.log2)
    (hf : (Fl.roundRat N T.fmt.den s : FV T).isfinite = true) :
    let j := N.natAbs.log2-T.fmt.sb
    (Fl.roundRat N T.fmt.den s : FV T).key =
      signed (decide (N < 0)) (Fl.roundQuotient N.natAbs (2^j)*2^j) := by
  dsimp only
  have h := fmaRoundKeyPacked (T := T) N s hn hc
  dsimp only at h
  have hq := rounded_significand_bounds T.fmt N.natAbs (by omega)
  simp only [hl, ite_true] at hq
  rw [h]
  exact fmaPackedKeyOnGrid T _ _ _ hq (h ▸ hf)

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact
  (signed signed_natAbs signed_negative floorLog2Rat_pow) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundQuotient_common_factor) in
private theorem fmaScaled64KeyPacked (s : Bool) (n p q : Nat) (hn : n ≠ 0)
    (hj : 52 ≤ n.log2) (hlo : 52+q ≤ n.log2+p) (hhi : n.log2+p < 2098+q) :
    let j := n.log2-52
    (Fl.roundRat (signed s (n*2^p)) (2^(1074+q)) s : FV .f64) =
      Fl.packRounded s (rq n (2^j)) ((j : Int)+p-q-1074) := by
  dsimp only
  let a := n*2^p
  let d : Nat := 2^(1074+q)
  let j := n.log2-52
  let k : Int := (j : Int)+p-q-1074
  have ha : 0 < a := Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.two_pow_pos _)
  have hd : d ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have hN : signed s a ≠ 0 := by
    intro h
    have H := signed_natAbs s a
    rw [h, Int.natAbs_zero] at H
    omega
  have hlog : a.log2 = n.log2+p := by
    have H₁ := Nat.mul_le_mul_right (2^p) (Nat.log2_self_le hn)
    have H₂ := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n)) (Nat.two_pow_pos p)
    rw [← Nat.pow_add] at H₁ H₂
    have hl := (Nat.le_log2 (Nat.ne_of_gt ha)).2 H₁
    have hh := (Nat.log2_lt (Nat.ne_of_gt ha)).2 H₂
    omega
  have he : Fl.floorLog2Rat a d = (n.log2 : Int)+p-q-1074 := by
    rw [floorLog2Rat_pow _ _ (Nat.ne_of_gt ha), hlog]
    omega
  have hO : ¬ Fl.floorLog2Rat a d ≥ 1024 := by rw [he]; omega
  have hU : ¬ Fl.floorLog2Rat a d < -1076 := by rw [he]; omega
  have hK : max (Fl.floorLog2Rat a d-52) (-1074) = k := by
    have hL : -1074 ≤ Fl.floorLog2Rat a d-52 := by rw [he]; omega
    rw [Int.max_eq_left hL, he]
    dsimp only [k,j]
    omega
  have hP : 1074+q+k.toNat = j+p+(-k).toNat := by
    have H := Int.toNat_sub_toNat_neg k
    dsimp only [k] at H
    omega
  change (Fl.roundRat (signed s a) d s : FV .f64) = Fl.packRounded s (rq n (2^j)) k
  have hround : (Fl.roundRat (signed s a) d s : FV .f64) =
      Fl.packRounded s (if 0 ≤ k then rq a (d*2^k.toNat) else rq (a*2^(-k).toNat) d) k := by
    unfold Fl.roundRat
    simp only [beq_eq_false_iff_ne.mpr hd, beq_eq_false_iff_ne.mpr hN, Bool.false_eq_true,
      ite_false, signed_negative s a ha, signed_natAbs]
    change (if Fl.floorLog2Rat a d ≥ 1024 then Fl.inf s else
      if Fl.floorLog2Rat a d < -1076 then Fl.zero s else _) = _
    simp only [hO, hU, ite_false]
    change _ = Fl.packRounded s _ _
    have H : max (Fl.floorLog2Rat a d-FTy.f64.fmt.sb)
        (1-(FTy.f64.fmt.bias : Int)-FTy.f64.fmt.sb) = k := hK
    rw [H]
    split <;> rfl
  rw [hround]
  congr 1
  by_cases hk : 0 ≤ k
  · have hp : 1074+q+k.toNat = j+p := by
      rw [show (-k).toNat = 0 by omega, Nat.add_zero] at hP
      exact hP
    rw [if_pos hk]
    change rq (n*2^p) (2^(1074+q)*2^k.toNat) = rq n (2^j)
    rw [← Nat.pow_add, hp, Nat.pow_add]
    exact roundQuotient_common_factor _ _ _ (Nat.two_pow_pos _)
  · have hp : 1074+q = j+(p+(-k).toNat) := by
      rw [show k.toNat = 0 by omega, Nat.add_zero, Nat.add_assoc] at hP
      exact hP
    rw [if_neg hk]
    change rq (n*2^p*2^(-k).toNat) (2^(1074+q)) = rq n (2^j)
    rw [Nat.mul_assoc, ← Nat.pow_add, hp, Nat.pow_add 2 j (p+(-k).toNat)]
    exact roundQuotient_common_factor _ _ _ (Nat.two_pow_pos _)
open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow) in
private theorem fmaFloat64ScaledInfinity (K : Int) (p q : Nat) (z : Bool)
    (hk : K ≠ 0) (he : 2098+q ≤ K.natAbs.log2+p) :
    (Fl.roundRat (K*((2^p : Nat) : Int)) (2^(1074+q)) z : FV .f64) =
      Fl.inf (decide (K < 0)) := by
  let P : Int := ((2^p : Nat) : Int)
  have hp : 0 < P := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hn : K*P ≠ 0 := Int.mul_ne_zero hk (Int.ne_of_gt hp)
  have hd : (2:Nat)^(1074+q) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have ha : (K*P).natAbs = K.natAbs*2^p := by
    simp only [P, Int.natAbs_mul, Int.natAbs_natCast]
  have hm : (K*P).natAbs ≠ 0 := by omega
  have hbound : 2^(2098+q) ≤ (K*P).natAbs := by
    rw [ha]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) he) (by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega)))
  have hf := (Nat.le_log2 hm).mpr hbound
  have hbig : 1024 ≤ Fl.floorLog2Rat (K*P).natAbs (2^(1074+q)) := by
    rw [floorLog2Rat_pow _ _ hm]
    omega
  have hs : decide (K*P < 0) = decide (K < 0) := by
    by_cases h : K < 0
    · rw [decide_eq_true h, decide_eq_true (Int.mul_neg_of_neg_of_pos h hp)]
    · simp only [decide_eq_false h,
        decide_eq_false (show ¬K*P < 0 from Int.not_lt.mpr (Int.mul_nonneg (Int.not_lt.mp h)
          (Int.le_of_lt hp)))]
  change (Fl.roundRat (K*P) (2^(1074+q)) z : FV .f64) = _
  simp only [Fl.roundRat, beq_iff_eq, hd, hn, ite_false, hs,
    show (FTy.f64.fmt.emax : Int)-FTy.f64.fmt.bias = 1024 by decide, if_pos hbig]


open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs signed_negative) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_gt_iff) in
private theorem fma64RoundWithinDyadicCell (s : Bool) (a b c g d : Nat)
    (ha : c*2^g < a ∧ a < (c+1)*2^g) (hb : c*2^g < b ∧ b < (c+1)*2^g)
    (hc : 53 ≤ c.log2) (hl : 52+d ≤ c.log2+g) :
    (Fl.roundRat (signed s a) (2^(1074+d)) s : FV .f64) =
      Fl.roundRat (signed s b) (2^(1074+d)) s := by
  have hc₀ : c ≠ 0 := by
    intro h
    rw [h, Nat.log2_zero] at hc
    omega
  let G : Nat := 2^g
  let k := c.log2+g
  let j := k-52
  have hG : 0 < G := Nat.two_pow_pos _
  have hLog (x : Nat) (h : c*G < x ∧ x < (c+1)*G) : x.log2 = k := by
    have hx : x ≠ 0 := by omega
    have hLo : 2^k ≤ x := by
      change 2^(c.log2+g) ≤ x
      rw [Nat.pow_add]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.log2_self_le hc₀)) (Nat.le_of_lt h.1)
    have hHi : x < 2^(k+1) := by
      change x < 2^(c.log2+g+1)
      rw [show c.log2+g+1 = c.log2+1+g by omega, Nat.pow_add]
      exact Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_log2_self))
    have h₁ := (Nat.le_log2 hx).mpr hLo
    have h₂ := (Nat.log2_lt hx).mpr hHi
    omega
  have hA := hLog a ha
  have hB := hLog b hb
  by_cases hov : 2098+d ≤ k
  · have sat (x : Nat) (hx : 0 < x) (h : x.log2 = k) :
        (Fl.roundRat (signed s x) (2^(1074+d)) s : FV .f64) = Fl.inf s := by
      have hN : signed s x ≠ 0 := by
        intro hz
        have ht := signed_natAbs s x
        rw [hz, Int.natAbs_zero] at ht
        omega
      have H := fmaFloat64ScaledInfinity (signed s x) 0 d s hN (by rw [signed_natAbs, h]; omega)
      simpa only [Nat.pow_zero, Int.natCast_one, Int.mul_one, signed_negative s x hx] using H
    rw [sat a (by omega) hA, sat b (by omega) hB]
  have hh : k < 2098+d := Nat.lt_of_not_ge hov
  have hj : g+1 ≤ j := by dsimp only [j, k]; omega
  have hQuot : rq a (2^j) = rq b (2^j) := by
    have H (q : Nat) : q < rq a (2^j) ↔ q < rq b (2^j) := by
      let t := (2*q+1)*2^(j-g-1)
      have hMid : (2*q+1)*2^j = 2*(t*G) := by
        have hPow : 2^j = 2^(j-g-1)*G*2 := by
          dsimp only [G]
          rw [← Nat.pow_add, ← Nat.pow_succ, show (j-g-1+g).succ = j by omega]
        rw [hPow]
        dsimp only [t]
        ac_rfl
      rw [rq_gt_iff _ _ _ (Nat.two_pow_pos _), rq_gt_iff _ _ _ (Nat.two_pow_pos _), hMid]
      change c*G < a ∧ a < (c+1)*G at ha
      change c*G < b ∧ b < (c+1)*G at hb
      by_cases ht : t ≤ c
      · have hm := Nat.mul_le_mul_right G ht
        omega
      · have hm := Nat.mul_le_mul_right G (show c+1 ≤ t by omega)
        omega
    have h₁ := H (rq a (2^j))
    have h₂ := H (rq b (2^j))
    omega
  have pack (x : Nat) (hx : x ≠ 0) (h : x.log2 = k) :
      (Fl.roundRat (signed s x) (2^(1074+d)) s : FV .f64) =
        Fl.packRounded s (rq x (2^j)) ((j : Int)-d-1074) := by
    have H := fmaScaled64KeyPacked s x 0 d hx (by rw [h]; dsimp only [k]; omega)
      (by rw [h]; exact hl) (by rw [h]; exact hh)
    dsimp only at H
    simp only [Nat.pow_zero, Nat.mul_one, Int.natCast_zero, Int.add_zero, h] at H
    exact H
  rw [pack a (by omega) hA, pack b (by omega) hB, hQuot]

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_mul signed_natAbs) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
private theorem fma64RoundTinyReplacement (s t : Bool) (p e z : Nat)
    (hp : 2^104 ≤ p) (hp' : p < 2^106) (hz : 0 < z) (hz' : z < 2^52*2^e) :
    (Fl.roundRat ((signed s (p*2^970)+signed t (2^52))*((2^e : Nat) : Int)) (2^1074) false : FV .f64) =
      Fl.roundRat (signed s (p*2^970)*((2^e : Nat) : Int)+signed t z) (2^1074) false := by
  let A : Nat := 2^e
  let G : Nat := 2^(970+e)
  let H : Nat := 2^52*A
  let c := if s != t then p-1 else p
  let n (v : Nat) := if s != t then p*G-v else p*G+v
  have hA : 0 < A := Nat.two_pow_pos _
  have hH : 0 < H := Nat.mul_pos (by decide) hA
  have hG : H < G := by
    change 2^52*A < 2^(970+e)
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by decide)) hA
  have hpG : G ≤ p*G := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right G (show 1 ≤ p by omega)
  have hc : 2^103 ≤ c ∧ c < 2^106 := by
    dsimp only [c]
    split <;> omega
  have hc0 : c ≠ 0 := by omega
  have hLo := (Nat.le_log2 hc0).mpr hc.1
  have hHi := (Nat.log2_lt hc0).mpr hc.2
  have hCell (v : Nat) (hv : 0 < v) (hv' : v < G) :
      c*G < n v ∧ n v < (c+1)*G := by
    by_cases he : (s != t) = true
    · have hP : (p-1)*G+G = p*G := by
        calc
          _ = (p-1+1)*G := by rw [Nat.add_mul, Nat.one_mul]
          _ = _ := congrArg (· * G) (show p-1+1 = p by omega)
      simp only [c, n, if_pos he, show p-1+1 = p by omega]
      omega
    · simp only [c, n, if_neg he, Nat.add_mul, Nat.one_mul]
      omega
  have hHcell := hCell H hH hG
  have hZcell := hCell z hz (Nat.lt_trans hz' hG)
  have hAdd (v : Nat) (hv : v < G) : signed s (p*G)+signed t v = signed s (n v) := by
    cases s <;> cases t <;> simp only [n, signed, bne_self_eq_false, Bool.false_eq_true,
      ite_false, ite_true, show (false != true) = true by decide, show (true != false) = true by decide] <;> omega
  have hRat (v : Nat) (hv : c*G < v) :
      (Fl.roundRat (signed s v) (2^1074) false : FV .f64) =
        Fl.roundRat (signed s v) (2^1074) s := by
    apply floatCheckFlRoundRatZeroSign
    intro h
    have ha := signed_natAbs s v
    rw [h, Int.natAbs_zero] at ha
    omega
  have hNorm : p*2^970*A = p*G := by
    change p*2^970*2^e = p*2^(970+e)
    rw [Nat.mul_assoc, Nat.pow_add]
  rw [Int.add_mul, signed_mul, signed_mul, hNorm, hAdd H hG, hAdd z (Nat.lt_trans hz' hG)]
  rw [hRat (n H) hHcell.1, hRat (n z) hZcell.1]
  exact fma64RoundWithinDyadicCell s (n H) (n z) c (970+e) 0 hHcell hZcell (by omega) (by omega)

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_mul signed_natAbs) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Proofs.base.math (mfRoundRatOfKey mfKeyNatAbs) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps.FloatPacking (packRounded_finite) in
open JuliaLean.Proofs.RemainingGaps.RationalFinite (packRounded_finite_no_carry) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed_negative) in
private theorem fmaLdexp64PreservesFiniteRoundedNormal (m : Machine) (N e : Int) (z : Bool)
    (hlo : 52 ≤ N.natAbs.log2) (hhi : N.natAbs.log2 < 2098)
    (hv : (Fl.roundRat N (2^1074) z : FV .f64).isfinite = true)
    (hSlo : -1022 ≤ (N.natAbs.log2 : Int)+e-1074)
    (hShi : (N.natAbs.log2 : Int)+e-1074 ≤ 1023) :
    let v : FV .f64 := Fl.roundRat N (2^1074) z
    ldexp64 m v e = (Fl.roundRat (N*((2^e.toNat : Nat) : Int))
      (2^1074*2^(-e).toNat) z : FV .f64) := by
  dsimp only
  let n := N.natAbs
  let s := decide (N < 0)
  let j := n.log2-52
  let q := rq n (2^j)
  let p := e.toNat
  let d := (-e).toNat
  let J := ((j : Int)+e).toNat
  let v : FV .f64 := Fl.roundRat N (2^1074) z
  let w : FV .f64 := Fl.packRounded s q ((J : Int)-1074)
  have hn : N ≠ 0 := by
    intro h
    rw [h] at hlo
    exact (by decide : ¬52 ≤ (0 : Nat).log2) hlo
  have hn0 : n ≠ 0 := by omega
  change 52 ≤ n.log2 at hlo
  change n.log2 < 2098 at hhi
  change -1022 ≤ (n.log2 : Int)+e-1074 at hSlo
  change (n.log2 : Int)+e-1074 ≤ 1023 at hShi
  have hsg : signed s n = N := by
    by_cases h : N < 0 <;>
      simp only [s, signed, h, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;> omega
  have hJ : (J : Int) = (j : Int)+e := by
    dsimp only [J,j]
    exact Int.toNat_of_nonneg (by omega)
  have hJ' : J+d = j+p := by
    have H := Int.toNat_sub_toNat_neg e
    change (p : Int)-(d : Int) = e at H
    omega
  have hcap : n < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
    rw [← Nat.pow_add]
    change n < 2^2098
    exact (Nat.log2_lt hn0).1 (by omega)
  have hvPack : v = Fl.packRounded s q ((j : Int)-1074) := fmaRoundKeyPacked (T := .f64) N z hn hcap
  have hq : 2^52 ≤ q ∧ q ≤ 2^53 := by
    have H := rounded_significand_bounds FTy.f64.fmt n hn0
    simp only [show FTy.f64.fmt.sb ≤ n.log2 from hlo, ite_true] at H
    exact H
  change v.isfinite = true at hv
  have hscaled : (Fl.roundRat (N*((2^p : Nat) : Int)) (2^1074*2^d) z : FV .f64) = w := by
    rw [← hsg]
    have hZ : signed s n * ((2^p : Nat) : Int) ≠ 0 :=
      Int.mul_ne_zero (hsg ▸ hn) (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos _)))
    rw [JuliaLean.Derived.Topic10.Group1.floatCheckFlRoundRatZeroSign _ _ _ _ s hZ,
      signed_mul, ← Nat.pow_add]
    have hL : 52+d ≤ n.log2+p := by
      have H := Int.toNat_sub_toNat_neg e
      change (p : Int)-(d : Int) = e at H
      omega
    have hR : n.log2+p < 2098+d := by
      have H := Int.toNat_sub_toNat_neg e
      change (p : Int)-(d : Int) = e at H
      omega
    rw [fmaScaled64KeyPacked s n p d hn0 hlo hL hR]
    change Fl.packRounded s q ((j : Int)+p-d-1074) = Fl.packRounded s q ((J : Int)-1074)
    have H := Int.toNat_sub_toNat_neg e
    change (p : Int)-(d : Int) = e at H
    rw [show (j : Int)+p-d-1074 = (J : Int)-1074 by omega]
  have hvKey : v.key = signed s (q*2^j) := fmaRoundNormalKey N z hn hcap hlo hv
  have hJn : J ≤ 2045 := by rw [← Int.ofNat_le, hJ]; dsimp only [j]; omega
  by_cases hcarry : q = 2^53 ∧ J = 2045
  · have hw : w = Fl.inf s := by
      have hQ : q ≠ 0 := by omega
      have hc : q ≥ 2^(FTy.f64.fmt.sb+1) := by rw [hcarry.1]; decide
      simp only [w, Fl.packRounded, beq_iff_eq, hQ, ite_false, if_pos hc, hcarry.2]
      exact if_pos (by decide)
    have hqPow : q*2^j = 2^(53+j) := by rw [hcarry.1, Nat.pow_add]
    have hk : v.key ≠ 0 := by
      have hA : v.key.natAbs = 2^(53+j) := by rw [hvKey, signed_natAbs, hqPow]
      have hp := Nat.two_pow_pos (53+j)
      omega
    have hV : 2098+d ≤ v.key.natAbs.log2+p := by
      rw [hvKey, signed_natAbs, hqPow, Nat.log2_two_pow]
      omega
    have hs : decide (v.key < 0) = s := by
      rw [hvKey, hqPow, signed_negative _ _ (Nat.two_pow_pos _)]
    rw [hscaled, hw, fmaLdexp64Key m v e hv, ← Nat.pow_add]
    rw [fmaFloat64ScaledInfinity v.key p d v.signbit hk hV, hs]
  have hw : w.isfinite = true := by
    by_cases htop : J = 2045
    · apply packRounded_finite_no_carry .f64 s q ((J : Int)-1074)
      · change q < 2^53
        exact Nat.lt_of_le_of_ne hq.2 (fun h => hcarry ⟨h, htop⟩)
      · change -1074 ≤ (J : Int)-1074
        omega
      · change (J : Int)-1074+1023+52 < 2047
        omega
    · exact packRounded_finite .f64 s q ((J : Int)-1074) hq.2
        (by change -1074 ≤ (J : Int)-1074; omega)
        (by change (J : Int)-1074+1+1023+52 < 2047; omega)
  have hwKey : w.key = signed s (q*2^J) := fmaPackedKeyOnGrid .f64 s q J hq hw
  have hKey : v.key*((2^p : Nat) : Int) = w.key*((2^d : Nat) : Int) := by
    rw [hvKey, hwKey, signed_mul, signed_mul, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, hJ']
  have hmag : w.magnitude ≠ 0 := by
    intro h
    have H := congrArg Int.natAbs hwKey
    rw [signed_natAbs, mfKeyNatAbs, h, magKey_zero] at H
    exact (Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.two_pow_pos _))) H.symm
  have hstep : ldexp64 m v e = w := by
    rw [fmaLdexp64Key m v e hv, ← Nat.pow_add]
    rw [← NextProofs.encode_input w]
    apply mfRoundRatOfKey .f64 _ (1074+d) _ w.signbit w.magnitude hmag
      ((TruncProofs.isfinite_iff_mag w).1 hw)
    change v.key*((2^p : Nat) : Int)*((2^1074 : Nat) : Int) =
      w.key*((2^(1074+d) : Nat) : Int)
    rw [hKey, Nat.pow_add, Int.natCast_mul]
    ac_rfl
  exact hstep.trans hscaled.symm

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow) in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundRat_finite_of_exponent) in
theorem fmaLdexp64PreservesRoundedNormal (m : Machine) (N e : Int) (z : Bool)
    (hlo : 52 ≤ N.natAbs.log2) (hhi : N.natAbs.log2 < 2097)
    (hSlo : -1022 ≤ (N.natAbs.log2 : Int)+e-1074)
    (hShi : (N.natAbs.log2 : Int)+e-1074 ≤ 1023) :
    let v : FV .f64 := Fl.roundRat N (2^1074) z
    ldexp64 m v e = (Fl.roundRat (N*((2^e.toNat : Nat) : Int))
      (2^1074*2^(-e).toNat) z : FV .f64) := by
  apply fmaLdexp64PreservesFiniteRoundedNormal m N e z hlo (by omega) _ hSlo hShi
  have hn : N.natAbs ≠ 0 := by
    intro h
    rw [h, Nat.log2_zero] at hlo
    omega
  apply roundRat_finite_of_exponent .f64 _ _ _ (Nat.two_pow_pos _)
  change Fl.floorLog2Rat N.natAbs (2^1074)+1 < 1024
  rw [floorLog2Rat_pow _ _ hn]
  omega

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs signed_negative floorLog2Rat_pow) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_gt_iff) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundQuotient_common_factor) in
private theorem fmaFloat64RoundOnSubnormalGrid (s : Bool) (n d : Nat) (z : Bool)
    (hn : 0 < n) (he : n.log2 < 52+d) :
    (Fl.roundRat (signed s n) (2^(1074+d)) z : FV .f64) =
      Fl.packRounded s (rq n (2^d)) (-1074) := by
  let E := Fl.floorLog2Rat n (2^(1074+d))
  have hE : E = (n.log2 : Int)-1074-d := by
    dsimp only [E]
    rw [floorLog2Rat_pow _ _ (Nat.ne_of_gt hn)]
    omega
  have hn' : signed s n ≠ 0 := by
    intro h
    have ht := signed_natAbs s n
    rw [h, Int.natAbs_zero] at ht
    omega
  have hd : (2:Nat)^(1074+d) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have hhi : ¬E ≥ 1024 := by omega
  have hk : max (E-52) (-1074) = -1074 := Int.max_eq_right (by omega)
  have hround : (Fl.roundRat (signed s n) (2^(1074+d)) z : FV .f64) =
      if E < -1076 then Fl.zero s else
        Fl.packRounded s (rq (n*2^1074) (2^(1074+d))) (-1074) := by
    unfold Fl.roundRat
    simp only [beq_iff_eq, hd, hn', ite_false, signed_natAbs, signed_negative s n hn]
    change (if E ≥ 1024 then Fl.inf s else if E < -1076 then Fl.zero s
      else Fl.packRounded s _ (max (E-52) (-1074))) = _
    rw [if_neg hhi, hk]
    split
    · rfl
    · have hk' : max (Fl.floorLog2Rat n (2^(1074+d)) - (FTy.f64.fmt.sb : Int))
          (1 - (FTy.f64.fmt.bias : Int) - FTy.f64.fmt.sb) = -1074 := hk
      rw [hk']
      rfl
  rw [hround]
  by_cases hlow : E < -1076
  · have hlog : n.log2 < d-1 := by omega
    have hl := (Nat.log2_lt (Nat.ne_of_gt hn)).mp hlog
    have ht := Nat.mul_lt_mul_of_pos_left hl (by decide : 0 < (2:Nat))
    rw [← Nat.pow_succ', show (d-1).succ = d by omega] at ht
    have hq : rq n (2^d) = 0 := by
      have hgt := (rq_gt_iff n (2^d) 0 (Nat.two_pow_pos _))
      simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul] at hgt
      omega
    rw [if_pos hlow, hq]
    rfl
  · rw [if_neg hlow, Nat.pow_add, Nat.mul_comm ((2:Nat)^1074) (2^d)]
    exact congrArg (fun q => (Fl.packRounded s q (-1074) : FV .f64))
      (roundQuotient_common_factor _ _ _ (Nat.two_pow_pos _))

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
private theorem fmaFloat64RoundOnBottomGrid (s : Bool) (n d : Nat) (z : Bool)
    (hn : 0 < n) (he : n.log2 ≤ 52+d) :
    (Fl.roundRat (signed s n) (2^(1074+d)) z : FV .f64) =
      Fl.packRounded s (rq n (2^d)) (-1074) := by
  by_cases h : n.log2 < 52+d
  · exact fmaFloat64RoundOnSubnormalGrid s n d z hn h
  have hEq : n.log2 = 52+d := by omega
  have hN : signed s n ≠ 0 := by
    intro hz
    have ha := signed_natAbs s n
    rw [hz, Int.natAbs_zero] at ha
    omega
  rw [floatCheckFlRoundRatZeroSign _ _ _ _ s hN]
  have hp := fmaScaled64KeyPacked s n 0 d (Nat.ne_of_gt hn) (by omega) (by omega) (by omega)
  dsimp only at hp
  simp only [Nat.pow_zero, Nat.mul_one, Int.natCast_zero, Int.add_zero, hEq, Nat.add_sub_cancel_left,
    Int.sub_self, Int.zero_sub] at hp
  exact hp

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.RemainingGaps.RationalFinite (packRounded_finite_no_carry) in
open JuliaLean.Proofs.RemainingGaps.FloatPacking (packRounded_finite) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundQuotient_common_factor) in
private theorem fmaLdexp64PackOnBottomGrid (m : Machine) (s : Bool) (q j lost : Nat)
    (hlost : 0 < lost) (hj : j < 2046) (hlo : 2^52 ≤ q) (hhi : q ≤ 2^53)
    (hcarry : q = 2^53 → j < 2045) :
    ldexp64 m (Fl.packRounded s q ((j : Int)-1074)) (-((j+lost : Nat) : Int)) =
      Fl.packRounded s (rq q (2^lost)) (-1074) := by
  let v : FV .f64 := Fl.packRounded s q ((j : Int)-1074)
  let d := j+lost
  have hf : v.isfinite = true := by
    by_cases ht : j < 2045
    · exact packRounded_finite .f64 s q ((j : Int)-1074) hhi
        (by change -1074 ≤ (j : Int)-1074; omega)
        (by change (j : Int)-1074+1+1023+52 < 2047; omega)
    · exact packRounded_finite_no_carry .f64 s q ((j : Int)-1074) (by change q < 2^53; omega)
        (by change -1074 ≤ (j : Int)-1074; omega)
        (by change (j : Int)-1074+1023+52 < 2047; omega)
  have hk : v.key = signed s (q*2^j) := fmaPackedKeyOnGrid .f64 s q j ⟨hlo, hhi⟩ hf
  have hq : 0 < q*2^j := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hlog : (q*2^j).log2 ≤ 52+d := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (Nat.ne_of_gt hq)).2
    calc
      q*2^j ≤ 2^53*2^j := Nat.mul_le_mul_right _ hhi
      _ < 2^(52+d+1) := by
        rw [← Nat.pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by dsimp only [d]; omega)
  change ldexp64 m v (-(d : Int)) = _
  rw [fmaLdexp64Key m v _ hf, hk, show (-(d : Int)).toNat = 0 by omega, Int.neg_neg,
    Int.toNat_natCast, Nat.pow_zero, Int.natCast_one, Int.mul_one, ← Nat.pow_add]
  rw [fmaFloat64RoundOnBottomGrid s _ d _ hq hlog]
  congr 1
  change rq (q*2^j) (2^(j+lost)) = rq q (2^lost)
  rw [Nat.pow_add, Nat.mul_comm ((2:Nat)^j) (2^lost)]
  exact roundQuotient_common_factor _ _ _ (Nat.two_pow_pos _)

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.floatfuncs (roundAdjustedQuotient roundAdjustedQuotient_lostBits) in
private theorem fmaLdexp64AdjustedSubnormal (m : Machine) (s : Bool) (n j lost : Nat)
    (hn : 0 < n) (hlost : 0 < lost) (hj : j < 2046) (hle : n.log2 < 52+(j+lost)) :
    let q := roundAdjustedQuotient (if lost = 1 then 1 else 0) n (2^j)
    let v : FV .f64 := Fl.packRounded s q ((j : Int)-1074)
    2^52 ≤ q → q ≤ 2^53 → (q = 2^53 → j < 2045) →
    ldexp64 m v (-((j+lost : Nat) : Int)) =
      Fl.roundRat (signed s n) (2^(1074+(j+lost))) s := by
  dsimp only
  intro hlo hhi hcarry
  rw [fmaLdexp64PackOnBottomGrid m s _ j lost hlost hj hlo hhi hcarry,
    fmaFloat64RoundOnSubnormalGrid s n (j+lost) s hn hle, Nat.pow_add 2 j lost]
  rw [roundAdjustedQuotient_lostBits n (2^j) lost (Nat.two_pow_pos _) hlost]

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Proofs.base.floatfuncs (roundAdjustedQuotient) in
private theorem fmaLdexp64RoundedCarrySubnormal (m : Machine) (s : Bool) (n j lost : Nat)
    (hn : 0 < n) (hlost : 0 < lost) (hj : j < 2045) (hle : n.log2 < 52+(j+lost))
    (hq : rq n (2^j) = 2^53) (hnhi : n < 2^53*2^j) :
    ldexp64 m (Fl.packRounded s (if 2 < lost then 2^53-1 else 2^53) ((j : Int)-1074))
      (-((j+lost : Nat) : Int)) = Fl.roundRat (signed s n) (2^(1074+(j+lost))) s := by
  have hadj : roundAdjustedQuotient (if lost = 1 then 1 else 0) n (2^j) =
      if lost = 1 then 2^53 else 2^53-1 := by
    unfold roundAdjustedQuotient
    rw [hq]
    by_cases h : lost = 1 <;>
      simp only [h, ite_true, ite_false, if_pos hnhi, show (2^53 : Nat)%2 = 0 by decide,
        show ¬ (0 : Nat) = 1 by decide, if_neg, Nat.zero_le]
  have h := fmaLdexp64AdjustedSubnormal m s n j lost hn hlost (by omega) hle
  change
    (2^52 ≤ roundAdjustedQuotient (if lost = 1 then 1 else 0) n (2^j)) → _ at h
  have hs := h (by rw [hadj]; split <;> decide)
    (by rw [hadj]; split <;> decide) (fun _ => hj)
  change ldexp64 m (Fl.packRounded s (roundAdjustedQuotient (if lost = 1 then 1 else 0) n (2^j))
    ((j : Int)-1074)) (-((j+lost : Nat) : Int)) = _ at hs
  rw [hadj] at hs
  by_cases h₁ : lost = 1
  · simpa only [if_neg (show ¬ 2 < lost by omega), if_pos h₁] using hs
  by_cases h₂ : lost = 2
  · subst lost
    rw [if_neg (by decide : ¬ 2 < 2)]
    rw [if_neg (by decide : ¬ 2 = 1)] at hs
    rw [fmaLdexp64PackOnBottomGrid m s _ j 2 (by decide) (by omega) (by decide) (by decide) (fun _ => hj)]
    rw [fmaLdexp64PackOnBottomGrid m s _ j 2 (by decide) (by omega) (by decide) (by decide) (fun _ => hj)] at hs
    rwa [show rq (2^53) (2^2) = rq (2^53-1) (2^2) by decide]
  · simpa only [if_pos (show 2 < lost by omega), if_neg h₁] using hs

open JuliaLean.Bindings.base.math (Machine ldexp64 cmpZero64) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Proofs.base.floatfuncs (roundAdjustedQuotient) in
open JuliaLean.Proofs.base.math (mfMagZeroOfKey) in
open JuliaLean.Proofs.base.float (magKey_zero) in
private theorem fmaFloat64ScaleWithResidual (m : Machine) (s : Bool) (n j lost : Nat) (t : FV .f64)
    (hn : 0 < n) (hlost : 0 < lost) (hj : j < 2046) (hle : n.log2 < 52+(j+lost))
    (hgrid : 2^52*2^j ≤ n) :
    let q := rq n (2^j)
    let k := (j : Int)-1074
    let v : FV .f64 := Fl.packRounded s q k
    let odd := decide ((bitcast_from_float FTy.f64.uintTy v).val % 2 = 1)
    let adjust := if lost = 1 then odd else !odd
    2^52 ≤ q → q < 2^53 → (q+1 = 2^53 → j < 2045) →
    (cmpZero64 t).val = (if s then ((q*2^j : Nat) : Int)-(n : Int)
      else (n : Int)-((q*2^j : Nat) : Int)).sign →
    ldexp64 m (if adjust then nextfloat_step v (cmpZero64 t) else v) (-((j+lost : Nat) : Int)) =
      Fl.roundRat (signed s n) (2^(1074+(j+lost))) s := by
  dsimp only
  intro hlo hhi hcarry hcmp
  let q := rq n (2^j)
  let k := (j : Int)-1074
  let v : FV .f64 := Fl.packRounded s q k
  let bits := (bitcast_from_float FTy.f64.uintTy v).val
  let odd := decide (bits % 2 = 1)
  have hdown (h : n < q*2^j) : 2^52 < q := by
    by_cases he : q = 2^52
    · rw [he] at h
      omega
    · exact Nat.lt_of_le_of_ne hlo (Ne.symm he)
  let adjust := if lost = 1 then odd else !odd
  let p := if lost = 1 then 1 else 0
  change 2^52 ≤ q at hlo
  change q < 2^53 at hhi
  change q+1 = 2^53 → j < 2045 at hcarry
  have hQlo : 2^FTy.f64.fmt.sb ≤ q := by change 2^52 ≤ q; omega
  have hQhi : q < 2^(FTy.f64.fmt.sb+1) := by change q < 2^53; omega
  have hExp : k + (FTy.f64.fmt.bias : Int) + FTy.f64.fmt.sb < FTy.f64.fmt.emax := by
    change (j : Int)-1074+1023+52 < 2047
    omega
  obtain ⟨hf, hs, _⟩ := fmaNormalPackedRat (g := FTy.f64.fmt) s q k hQlo hQhi
    (by change 0 < (j : Int)-1074+1023+52; omega) hExp
  have hvm : 0 < v.magnitude := by
    apply Nat.pos_of_ne_zero
    intro h
    have hKey : v.key = signed s (q*2^j) :=
      fmaPackedKeyOnGrid .f64 s q j ⟨hQlo, Nat.le_of_lt hQhi⟩ hf
    have hV : v.key = 0 := by simp only [Fl.key, h, magKey_zero, Int.natCast_zero, Int.neg_zero, ite_self]
    rw [hV] at hKey
    have hAbs := congrArg Int.natAbs hKey
    rw [Int.natAbs_zero, JuliaLean.Derived.Topic10.Group1.SmallExact.signed_natAbs] at hAbs
    exact (Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.two_pow_pos _))) hAbs.symm
  have heven : bits % 2 = 0 ↔ q % 2 = 0 := fmaNormalWordEven .f64 s q k hQlo hQhi hExp
  have htest : adjust = true ↔ q % 2 = p := by
    by_cases h : lost = 1
    · simp only [adjust, odd, p, h, ite_true, decide_eq_true_eq]
      omega
    · simp only [adjust, odd, p, if_neg h, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
  have hstep := fmaFloat64StepFromResidual v t s n (q*2^j) hf hvm hs hcmp
  have hadj : (if adjust then nextfloat_step v (cmpZero64 t) else v) =
      Fl.packRounded s (roundAdjustedQuotient p n (2^j)) k := by
    have he := fmaNormalWordRoundAdjusted .f64 s adjust p n (2^j) k hlo hQhi
      (Or.inl (by change 0 ≤ (j : Int)-1074+1023+52; omega))
      (fun he => by
        change q+1 = 2^53 at he
        have hj' := hcarry he
        change (j : Int)-1074+1+1023+52 < 2047
        omega) hdown hExp htest
    change bitcast_to_float .f64 (JuliaLean.base.int.add_int (bitcast_from_float FTy.f64.uintTy v)
      (JuliaLean.base.int.lit FTy.f64.uintTy
        (if adjust then if n < q*2^j then -1 else if q*2^j < n then 1 else 0 else 0))) = _ at he
    rw [hstep]
    cases h : adjust
    · simpa only [h, Bool.false_eq_true, ite_false, fmaUnsignedAddZero, fmaBitcastRoundtrip] using he
    · simpa only [h, ite_true] using he
  change ldexp64 m (if adjust then nextfloat_step v (cmpZero64 t) else v)
    (-((j+lost : Nat) : Int)) = _
  rw [hadj]
  have hBounds : 2^52 ≤ roundAdjustedQuotient p n (2^j) ∧ roundAdjustedQuotient p n (2^j) ≤ 2^53 := by
    change 2^52 ≤ (if q % 2 = p then if n < q*2^j then q-1 else if q*2^j < n then q+1 else q else q) ∧
      (if q % 2 = p then if n < q*2^j then q-1 else if q*2^j < n then q+1 else q else q) ≤ 2^53
    split <;> (try split) <;> (try split) <;> first | omega | (have := hdown ‹n < q*2^j›; omega)
  refine fmaLdexp64AdjustedSubnormal m s n j lost hn hlost hj hle hBounds.1 hBounds.2 (fun he => ?_)
  change (if q % 2 = p then if n < q*2^j then q-1 else if q*2^j < n then q+1 else q else q) = 2^53 at he
  apply hcarry
  split at he <;> (try split at he) <;> (try split at he) <;> omega

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed_natAbs) in
open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Proofs.base.float (magKey_grid_of_ge rounding_projection_grid) in
private theorem fmaRoundNormalKeyProjection {T : FTy} (N : Int) (s : Bool) (x : FV T)
    (hn : N ≠ 0) (hc : N.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1))
    (hl : T.fmt.sb ≤ N.natAbs.log2)
    (hf : (Fl.roundRat N T.fmt.den s : FV T).isfinite = true) :
    let r : FV T := Fl.roundRat N T.fmt.den s
    (x.key.natAbs < r.key.natAbs → x.key.natAbs < N.natAbs) ∧
      (r.key.natAbs < x.key.natAbs → N.natAbs < x.key.natAbs) := by
  dsimp only
  let j := N.natAbs.log2-T.fmt.sb
  have h := fmaRoundNormalKey (T := T) N s hn hc hl hf
  dsimp only at h
  rw [h, signed_natAbs]
  have hN : 2^T.fmt.sb*2^j ≤ N.natAbs := by
    rw [← Nat.pow_add, show T.fmt.sb+j = N.natAbs.log2 by dsimp only [j]; omega]
    exact Nat.log2_self_le (by omega)
  apply rounding_projection_grid N.natAbs (2^j) (2^T.fmt.sb) x.key.natAbs
    (Nat.two_pow_pos _) hN
  intro hx
  rw [mfKeyNatAbs] at hx ⊢
  exact magKey_grid_of_ge T.fmt j x.magnitude hx

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs) in
private theorem fmaRoundNormalKeyNearGrid {T : FTy} (N K : Int) (s : Bool)
    (hn : N ≠ 0) (hc : N.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1))
    (hl : T.fmt.sb ≤ N.natAbs.log2)
    (hf : (Fl.roundRat N T.fmt.den s : FV T).isfinite = true) :
    let g : Nat := 2^(N.natAbs.log2-T.fmt.sb)
    (g : Int) ∣ K → 2*(N-K).natAbs < g →
    (Fl.roundRat N T.fmt.den s : FV T).key = K := by
  dsimp only
  intro hK hin
  let g := 2^(N.natAbs.log2-T.fmt.sb)
  let r : FV T := Fl.roundRat N T.fmt.den s
  have hrEq : r.key = signed (decide (N < 0)) (Fl.roundQuotient N.natAbs g*g) :=
    fmaRoundNormalKey N s hn hc hl hf
  have hrGrid : (g : Int) ∣ r.key := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast, hrEq, signed_natAbs]
    exact ⟨_, Nat.mul_comm _ _⟩
  have hdiv : g ∣ (r.key-K).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr (Int.dvd_sub hrGrid hK)
    exact h
  have herr : 2*(r.key-N).natAbs ≤ g := fmaRoundKeyError T N s hn hf
  have htri := Int.natAbs_add_le (r.key-N) (N-K)
  rw [show r.key-N+(N-K) = r.key-K by omega] at htri
  change 2*(N-K).natAbs < g at hin
  have hlt : (r.key-K).natAbs < g := by omega
  have hz : (r.key-K).natAbs = 0 := by
    by_cases h : (r.key-K).natAbs = 0
    · exact h
    · exact (Nat.not_le_of_gt hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdiv)).elim
  change r.key = K
  omega

open JuliaLean.Proofs.base.math (mfKeyNatAbs mfMagKeyInj mfSignOfKey) in
open JuliaLean.Proofs.base.float (magKey magKey_zero) in
private theorem fmaAddOfTinyTerm {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (hE : 2 ≤ a.expField)
    (ht : 4*b.key.natAbs < 2^(a.expField-1)) :
    let n := a.key+b.key
    let r := add_float a b
    n.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) → r.isfinite = true → r = a := by
  dsimp only
  intro hc hr
  let n := a.key+b.key
  let r := add_float a b
  let P := 2^T.fmt.sb
  let e := a.expField-1
  let G := 2^e
  let g := 2^(e-1)
  let c := a.frac+P
  have hf : a.frac < P := Nat.mod_lt _ (Nat.two_pow_pos _)
  have haEq : a.key.natAbs = c*G := by
    rw [mfKeyNatAbs]
    unfold magKey
    rw [← Fl.expField_eq, ← Fl.frac_eq, if_neg (by omega : a.expField ≠ 0)]
  have hg : G = 2*g := by
    calc
      2^e = 2^(e-1+1) := by congr 1; dsimp only [e]; omega
      _ = 2*g := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
  have hP : 0 < P := Nat.two_pow_pos _
  have hG : 0 < G := Nat.two_pow_pos _
  have hp : P*G ≤ a.key.natAbs := by
    rw [haEq]
    exact Nat.mul_le_mul_right _ (by dsimp only [c]; omega)
  have hup : a.key.natAbs+G ≤ 2*P*G := by
    calc
      _ = (c+1)*G := by simp only [haEq, Nat.add_mul, Nat.one_mul, c]
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [c]; omega)
  change 4*b.key.natAbs < G at ht
  have hmin : P*g ≤ n.natAbs := by
    have hh := Int.natAbs_add_le n (-b.key)
    rw [show n + -b.key = a.key by dsimp only [n]; omega, Int.natAbs_neg] at hh
    have hPg : P*G = 2*(P*g) := by rw [hg]; ac_rfl
    have hgg : g ≤ P*g := Nat.le_mul_of_pos_left _ hP
    rw [hPg] at hp
    omega
  have hn0 : n.natAbs ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.mul_pos hP (Nat.two_pow_pos _)) hmin)
  have hn : n ≠ 0 := by omega
  have hmax : n.natAbs < 2*P*G := by
    have hh := Int.natAbs_add_le a.key b.key
    change n.natAbs ≤ a.key.natAbs+b.key.natAbs at hh
    omega
  have hL : T.fmt.sb+(e-1) ≤ n.natAbs.log2 := (Nat.le_log2 hn0).2 (by
    rw [Nat.pow_add]; exact hmin)
  have hH : n.natAbs.log2 < T.fmt.sb+e+1 := (Nat.log2_lt hn0).2 (by
    rw [Nat.pow_succ, Nat.pow_add]
    simpa only [P, G, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmax)
  let j := n.natAbs.log2-T.fmt.sb
  have hj : e-1 ≤ j ∧ j ≤ e := by dsimp only [j]; omega
  have hgrid : ((2^j : Nat) : Int) ∣ a.key := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast, haEq]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hj.2) ⟨c, Nat.mul_comm _ _⟩
  have hclose : 2*(n-a.key).natAbs < 2^j := by
    have hd : n-a.key = b.key := by dsimp only [n]; omega
    have hh : g ≤ 2^j := Nat.pow_le_pow_right (by decide) hj.1
    rw [hg] at ht
    rw [hd]
    omega
  have hround : r = Fl.roundRat n T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  have hk : r.key = a.key := by
    rw [hround]
    exact fmaRoundNormalKeyNearGrid n a.key (a.signbit && b.signbit) hn hc (by omega)
      (hround ▸ hr) hgrid hclose
  have ha₀ : a.key ≠ 0 := by
    have := Nat.mul_pos hP hG
    omega
  have hmag : r.magnitude = a.magnitude := by
    apply mfMagKeyInj (T := T)
    rw [← mfKeyNatAbs, ← mfKeyNatAbs, hk]
  have hma : a.magnitude ≠ 0 := by
    intro hz
    have := mfKeyNatAbs a
    rw [hz, magKey_zero] at this
    omega
  have hs : r.signbit = a.signbit := by
    rw [mfSignOfKey r (hmag ▸ hma), mfSignOfKey a hma, hk]
  apply approxExt
  rw [(approxSplit r).1, (approxSplit a).1, hmag, hs]

open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Proofs.base.float (magKey_lt good_fty) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow) in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundRat_finite_of_exponent) in
private theorem fmaSubOfTinyTerm {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (hlo : 2 ≤ a.expField) (hhi : a.expField+2 < T.fmt.emax)
    (ht : 4*b.key.natAbs < 2^(a.expField-1)) :
    sub_float a b = a := by
  let v := b.neg
  let N := a.key-b.key
  let E := T.fmt.bias+T.fmt.sb-1
  have hv : v.isfinite = true := (approxNegRat b).1.trans hb
  have hk : v.key = -b.key := by
    unfold v Fl.key
    rw [(approxNegParts b).1, (approxNegParts b).2]
    cases b.signbit <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true, Int.neg_neg]
  have hsmall : 4*v.key.natAbs < 2^(a.expField-1) := by rwa [hk, Int.natAbs_neg]
  have hnBound : N.natAbs < 2^(T.fmt.sb+a.expField+1) := by
    have h₁ := magKey_lt T.fmt a.magnitude
    rw [← Fl.expField_eq, ← mfKeyNatAbs, ← Nat.pow_add] at h₁
    have h₂ : 2^(a.expField-1) ≤ 2^(T.fmt.sb+a.expField) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hh := Int.natAbs_sub_le a.key b.key
    change N.natAbs ≤ a.key.natAbs+b.key.natAbs at hh
    rw [Nat.pow_succ]
    omega
  have hcap : N.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) := by
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hnBound (Nat.pow_le_pow_right (by decide) (by omega))
  have hfinite (s : Bool) : (Fl.roundRat N T.fmt.den s : FV T).isfinite = true := by
    by_cases hn0 : N = 0
    · rw [hn0, fmaRoundExactZero _ _ (Fmt.den_pos _)]
      exact (fmaZeroParts T _).2.2.1
    have hnA : N.natAbs ≠ 0 := by omega
    have hlog := (Nat.log2_lt hnA).2 hnBound
    have he : Fl.floorLog2Rat N.natAbs T.fmt.den + 1 < (T.fmt.emax : Int)-T.fmt.bias := by
      have hDen : T.fmt.den = 2^E := rfl
      rw [hDen, floorLog2Rat_pow _ _ hnA]
      have hBias := (good_fty T).bias_pos
      dsimp only [E]
      omega
    cases T
    · exact roundRat_finite_of_exponent .f16 N _ s (Fmt.den_pos _) he
    · exact roundRat_finite_of_exponent .f32 N _ s (Fmt.den_pos _) he
    · exact roundRat_finite_of_exponent .f64 N _ s (Fmt.den_pos _) he
  have hSub : sub_float a b = Fl.roundRat N T.fmt.den (a.signbit && !b.signbit) := by
    simpa only [ite_true, Int.neg_one_mul, ← Int.sub_eq_add_neg] using fmaAddSubRoundKeys true a b ha hb
  have hAdd : add_float a v = Fl.roundRat N T.fmt.den (a.signbit && !b.signbit) := by
    have hs : v.signbit = !b.signbit := (approxNegParts b).2
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul, hk, hs, ← Int.sub_eq_add_neg] using
      fmaAddSubRoundKeys false a v ha hv
  have hN : a.key+v.key = N := by rw [hk, ← Int.sub_eq_add_neg]
  have hCap' : (a.key+v.key).natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) := by rwa [hN]
  rw [hSub, ← hAdd]
  exact fmaAddOfTinyTerm a v ha hv hlo hsmall hCap' (by rw [hAdd]; exact hfinite _)

private theorem fmaRoundKeyRelativeError (T : FTy) (N : Int) (s : Bool) (hn : N ≠ 0)
    (hf : (Fl.roundRat N T.fmt.den s : FV T).isfinite = true) :
    let r : FV T := Fl.roundRat N T.fmt.den s
    2^(T.fmt.sb+1)*(r.key-N).natAbs ≤ N.natAbs := by
  dsimp only
  let r : FV T := Fl.roundRat N T.fmt.den s
  have he : 2*(r.key-N).natAbs ≤ 2^(N.natAbs.log2-T.fmt.sb) := fmaRoundKeyError T N s hn hf
  by_cases hl : T.fmt.sb ≤ N.natAbs.log2
  · have hb := Nat.mul_le_mul_left (2^T.fmt.sb) he
    rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add, Nat.add_sub_of_le hl] at hb
    exact Nat.le_trans hb (Nat.log2_self_le (by omega))
  · rw [show N.natAbs.log2-T.fmt.sb = 0 by omega, Nat.pow_zero] at he
    have hzero : (r.key-N).natAbs = 0 := by omega
    change 2^(T.fmt.sb+1)*(r.key-N).natAbs ≤ N.natAbs
    rw [hzero, Nat.mul_zero]
    exact Nat.zero_le _

open JuliaLean.Proofs.base.math (mfKeySign) in
private theorem fmaDominantAddendBalance {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (ha₀ : a.key ≠ 0)
    (hdom : 3*b.key.natAbs ≤ a.key.natAbs) :
    let r := add_float a b
    r.isfinite = true → r.signbit = a.signbit ∧
      a.key.natAbs ≤ 2*r.key.natAbs ∧ r.key.natAbs ≤ 2*a.key.natAbs := by
  dsimp only
  intro hr
  let r := add_float a b
  let n := a.key+b.key
  have hn : n ≠ 0 := by
    dsimp only [n]
    omega
  have heq : r = Fl.roundRat n T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  have hm := fmaRoundKeyRelativeError T n (a.signbit && b.signbit) hn (heq ▸ hr)
  rw [← heq] at hm
  change 2^(T.fmt.sb+1)*(r.key-n).natAbs ≤ n.natAbs at hm
  have h8 : 8 ≤ 2^(T.fmt.sb+1) := by cases T <;> decide
  have h8' := Nat.le_trans (Nat.mul_le_mul_right (r.key-n).natAbs h8) hm
  have hn' : n.natAbs ≤ a.key.natAbs+b.key.natAbs := Int.natAbs_add_le _ _
  have hr' : (r.key-a.key).natAbs ≤ (r.key-n).natAbs+b.key.natAbs := by
    have H := Int.natAbs_add_le (r.key-n) b.key
    rwa [show r.key-n+b.key = r.key-a.key by dsimp only [n]; omega] at H
  have hnear : 2*(r.key-a.key).natAbs ≤ a.key.natAbs := by omega
  have hsign : r.signbit = a.signbit := by
    cases hrS : r.signbit <;> cases haS : a.signbit <;> try rfl
    · have hp := (mfKeySign r).2 hrS
      have hq := (mfKeySign a).1 haS
      omega
    · have hp := (mfKeySign r).1 hrS
      have hq := (mfKeySign a).2 haS
      omega
  change r.signbit = a.signbit ∧
    a.key.natAbs ≤ 2*r.key.natAbs ∧ r.key.natAbs ≤ 2*a.key.natAbs
  refine ⟨hsign, ?_, ?_⟩ <;> omega

open JuliaLean.Proofs.base.math (mfKeyNatAbs mfRoundKey mfReprKey) in
open JuliaLean.Proofs.base.float (magKey_grid_of_ge) in
private theorem fmaRoundKeyGrid {T : FTy} (N : Int) (s : Bool) (g : Nat)
    (hn : N ≠ 0) (hcap : N.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1))
    (hdiv : ((2^g : Nat) : Int) ∣ N)
    (hf : (Fl.roundRat N T.fmt.den s : FV T).isfinite = true) :
    ((2^g : Nat) : Int) ∣ (Fl.roundRat N T.fmt.den s : FV T).key := by
  let r : FV T := Fl.roundRat N T.fmt.den s
  obtain ⟨c, hc⟩ := hdiv
  have hN : N.natAbs = c.natAbs*2^g := by
    rw [hc, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
  by_cases hsmall : c.natAbs < 2^(T.fmt.sb+1)
  · have h := mfRoundKey T N (T.fmt.bias+T.fmt.sb-1) s N rfl
      (mfReprKey T N.natAbs c.natAbs g hN hsmall hcap)
    have hk : r.key = N := h.2
    show ((2^g : Nat) : Int) ∣ r.key
    rw [hk]
    exact ⟨c, hc⟩
  · let j := N.natAbs.log2-T.fmt.sb
    have hlarge : 2^(T.fmt.sb+1+g) ≤ N.natAbs := by
      rw [hN, Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.le_of_not_gt hsmall)
    have hn0 : N.natAbs ≠ 0 := by omega
    have hj : g+1 ≤ j := by
      have := (Nat.le_log2 hn0).2 hlarge
      dsimp only [j]
      omega
    have hlow : 2^T.fmt.sb*2^j ≤ N.natAbs := by
      rw [← Nat.pow_add, show T.fmt.sb+j = N.natAbs.log2 by dsimp only [j]; omega]
      exact Nat.log2_self_le hn0
    have hspread : 2*2^g ≤ 2^j := by
      rw [show 2*2^g = 2^(g+1) by rw [Nat.pow_succ, Nat.mul_comm]]
      exact Nat.pow_le_pow_right (by decide) hj
    have hwide : 2 ≤ 2^T.fmt.sb := by cases T <;> decide
    have herr : 2*(r.key-N).natAbs ≤ 2^j := fmaRoundKeyError T N s hn hf
    have htri : N.natAbs ≤ r.key.natAbs+(r.key-N).natAbs := by
      have h := Int.natAbs_add_le r.key (N-r.key)
      rw [show r.key+(N-r.key) = N by omega] at h
      rw [← Int.neg_sub (r.key) N, Int.natAbs_neg] at h
      exact h
    have hmin : 2^T.fmt.sb * 2^g ≤ r.key.natAbs := by
      have h₁ := Nat.mul_le_mul_left (2^T.fmt.sb) hspread
      have h₂ := Nat.mul_le_mul_right (2^j) hwide
      rw [← Nat.mul_assoc, Nat.mul_comm (2^T.fmt.sb) 2, Nat.mul_assoc] at h₁
      generalize 2^T.fmt.sb * 2^g = a at h₁ ⊢
      generalize 2^T.fmt.sb * 2^j = b at h₁ h₂ hlow
      omega
    rw [mfKeyNatAbs] at hmin
    obtain ⟨q, hq⟩ := magKey_grid_of_ge T.fmt g r.magnitude hmin
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast, mfKeyNatAbs, hq]
    exact ⟨q, Nat.mul_comm _ _⟩

open JuliaLean.Proofs.base.math (mfReprKey) in
open JuliaLean.Proofs.base.float in
private theorem fmaRoundKeyResidualRepr {T : FTy} (n : Int) (s : Bool) (g : Nat)
    (hn : n ≠ 0)
    (hg : n.natAbs.log2 ≤ g+2*T.fmt.sb+2)
    (hnGrid : ((2^g : Nat) : Int) ∣ n)
    (hnCap : n.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1)) :
    let r : FV T := Fl.roundRat n T.fmt.den s
    let e := n-r.key
    r.isfinite = true → e.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1) →
    ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = e.natAbs := by
  dsimp only
  intro hr hcap
  let r : FV T := Fl.roundRat n T.fmt.den s
  let e := n-r.key
  have hrGrid : ((2^g : Nat) : Int) ∣ r.key := fmaRoundKeyGrid n s g hn hnCap hnGrid hr
  have hdiv : ((2^g : Nat) : Int) ∣ e := Int.dvd_sub hnGrid hrGrid
  have he := fmaRoundKeyError T n s hn hr
  have he' : 2*e.natAbs ≤ 2^(g+T.fmt.sb+2) := by
    rw [show e = -(r.key-n) by dsimp only [e]; rw [Int.neg_sub], Int.natAbs_neg]
    exact Nat.le_trans he (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨c, hc⟩ := hdiv
  have hcoeff : e.natAbs = c.natAbs*2^g := by
    rw [hc, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
  have hbits : c.natAbs ≤ 2^(T.fmt.sb+1) := by
    rw [hcoeff, ← Nat.mul_assoc 2 c.natAbs] at he'
    rw [Nat.add_assoc, Nat.pow_add 2 g, Nat.mul_comm (2^g)] at he'
    have hl := Nat.le_of_mul_le_mul_right he' (Nat.two_pow_pos g)
    rw [show T.fmt.sb+2 = (T.fmt.sb+1)+1 by omega, Nat.pow_succ] at hl
    omega
  rcases Nat.lt_or_eq_of_le hbits with ht | heq
  · exact mfReprKey T e.natAbs c.natAbs g hcoeff ht hcap
  · apply mfReprKey T e.natAbs 1 (T.fmt.sb+1+g) _ _ hcap
    · rw [hcoeff, heq, Nat.one_mul, ← Nat.pow_add]
    · have hp := Nat.two_pow_pos T.fmt.sb
      rw [Nat.pow_succ]
      omega

open JuliaLean.Proofs.base.math (mfRoundKey) in
private theorem fmaFastTwoSumKeyOfExactSub {T : FTy} (a b : FV T) (g : Nat)
    (ha : a.isfinite = true) (hb : b.isfinite = true) :
    let r := add_float a b
    let t := sub_float a r
    let n := a.key+b.key
    let e := n-r.key
    r.isfinite = true → t.isfinite = true → t.key = a.key-r.key →
    n ≠ 0 → n.natAbs.log2 ≤ g+2*T.fmt.sb+2 →
    ((2^g : Nat) : Int) ∣ n →
    n.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1) →
    e.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1) →
    (add_float t b).isfinite = true ∧ (add_float t b).key = e := by
  dsimp only
  intro hr ht htk hn hg hnGrid hnCap hcap
  let r := add_float a b
  let n := a.key+b.key
  let t := sub_float a r
  let e := n-r.key
  have he : r = Fl.roundRat n T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  have hE : t.key+b.key = e := by
    change t.key = a.key-r.key at htk
    dsimp only [e,n]
    omega
  have hrepr := fmaRoundKeyResidualRepr n (a.signbit && b.signbit) g hn hg hnGrid hnCap
    (he ▸ hr) (he ▸ hcap)
  rw [← he] at hrepr
  have hround : add_float t b = Fl.roundRat e T.fmt.den (t.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul, hE] using fmaAddSubRoundKeys false t b ht hb
  change (add_float t b).isfinite = true ∧ (add_float t b).key = e
  rw [hround]
  exact mfRoundKey T e (T.fmt.bias+T.fmt.sb-1) _ e rfl hrepr

open JuliaLean.Proofs.base.math (mfRoundKey mfReprKey mfValueRepr) in
open JuliaLean.Proofs.base.float in
private theorem fmaTwoSumKeyOfExactFirstSub {T : FTy} (a b : FV T) (g : Nat)
    (ha : a.isfinite = true) (hb : b.isfinite = true) :
    let r := add_float a b
    let t := sub_float r a
    let n := a.key+b.key
    let e := n-r.key
    r.isfinite = true → t.isfinite = true → t.key = r.key-a.key →
    n ≠ 0 → n.natAbs.log2 ≤ g+2*T.fmt.sb+2 →
    ((2^g : Nat) : Int) ∣ n →
    n.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1) →
    e.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1) →
    let err := add_float (sub_float a (sub_float r t)) (sub_float b t)
    err.isfinite = true ∧ err.key = e := by
  dsimp only
  intro hr ht htk hn hg hnGrid hnCap hcap
  let r := add_float a b
  let t := sub_float r a
  let n := a.key+b.key
  let e := n-r.key
  let d := T.fmt.bias+T.fmt.sb-1
  change r.isfinite = true at hr
  change t.isfinite = true at ht
  change n ≠ 0 at hn
  change n.natAbs.log2 ≤ g+2*T.fmt.sb+2 at hg
  change e.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) at hcap
  have htk' : t.key = r.key-a.key := htk
  have exactOp (sub : Bool) (x y : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
      (K : Int) (hK : x.key + (if sub then -1 else 1)*y.key = K)
      (hrep : ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = K.natAbs) :
      let v := if sub then sub_float x y else add_float x y
      v.isfinite = true ∧ v.key = K := by
    dsimp only
    rw [fmaAddSubRoundKeys sub x y hx hy, hK]
    apply mfRoundKey T K d _ K _ hrep
    rfl
  have rEq : r = Fl.roundRat n T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  have repl := fmaRoundKeyResidualRepr n (a.signbit && b.signbit) g hn hg hnGrid hnCap
    (rEq ▸ hr) (rEq ▸ hcap)
  rw [← rEq] at repl
  have repr0 : ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = (0 : Int).natAbs := by
    exact mfReprKey T 0 0 0 (by decide) (Nat.two_pow_pos _)
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  obtain ⟨hu, ku⟩ := exactOp true r t hr ht a.key
    (by simp only [ite_true, Int.neg_one_mul, ← Int.sub_eq_add_neg, htk']; omega)
    (mfValueRepr a ha)
  change (sub_float r t).key = a.key at ku
  obtain ⟨hv, kv⟩ := exactOp true b t hb ht e
    (by simp only [ite_true, Int.neg_one_mul, ← Int.sub_eq_add_neg, htk']; dsimp only [e, n]; omega) repl
  obtain ⟨hw, kw⟩ := exactOp true a (sub_float r t) ha hu 0
    (by simp only [ite_true, Int.neg_one_mul, ← Int.sub_eq_add_neg, ku, Int.sub_self]) repr0
  have hleft : (sub_float a (sub_float r t)).key = 0 := kw
  have hright : (sub_float b t).key = e := kv
  have hK : (sub_float a (sub_float r t)).key +
      (if false then -1 else 1)*(sub_float b t).key = e := by
    change (sub_float a (sub_float r t)).key + 1*(sub_float b t).key = e
    rw [hleft, hright, Int.one_mul, Int.zero_add]
  exact exactOp false (sub_float a (sub_float r t)) (sub_float b t) hw hv e hK repl

open JuliaLean.Proofs.base.math (mfSumScale) in
open JuliaLean.Proofs.base.float (good_fty) in
private theorem fmaResidualRatOfKeys {T : FTy} (a b r e : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (hr : r.isfinite = true)
    (he : e.isfinite = true) (hk : e.key = a.key+b.key-r.key) :
    e.toRat.1*((a.toRat.2*b.toRat.2*r.toRat.2 : Nat) : Int) =
      ((a.toRat.1*(b.toRat.2 : Int)+b.toRat.1*(a.toRat.2 : Int))*(r.toRat.2 : Int) -
        r.toRat.1*((a.toRat.2*b.toRat.2 : Nat) : Int))*(e.toRat.2 : Int) := by
  let A : Int := a.toRat.2*b.toRat.2
  let R : Int := r.toRat.2
  let E : Int := e.toRat.2
  let F : Int := T.fmt.den
  let N := a.toRat.1*(b.toRat.2 : Int)+b.toRat.1*(a.toRat.2 : Int)
  obtain ⟨j, hj, hN⟩ := mfSumScale a b ha hb 1
  rw [← hj, Int.one_mul, Int.one_mul] at hN
  change N*F = (a.key+b.key)*A at hN
  have hR : r.toRat.1*F = r.key*R := (Fl.toRat_key (good_fty T) r hr).2
  have hE : e.toRat.1*F = e.key*E := (Fl.toRat_key (good_fty T) e he).2
  have hF : F ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr (Fmt.den_pos _))
  simp only [Int.natCast_mul]
  change e.toRat.1*(A*R) = (N*R-r.toRat.1*A)*E
  apply Int.eq_of_mul_eq_mul_right hF
  calc
    _ = (e.toRat.1*F)*(A*R) := by ac_rfl
    _ = (N*F*R-r.toRat.1*F*A)*E := by
      rw [hE,hN,hR,hk]
      simp only [Int.sub_mul]
      congr 1 <;> ac_rfl
    _ = _ := by simp only [Int.sub_mul]; congr 1 <;> ac_rfl

open JuliaLean.base.floatfuncs (fmaEmulatedSmall) in
theorem fmaSmallOfTwoSumKeys {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let r := add_float a b
    let t := sub_float r a
    let err := add_float (sub_float a (sub_float r t)) (sub_float b t)
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → err.isfinite = true → err.key = a.key+b.key-r.key →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS he hk
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  exact fmaSmallOfTwoSum hT x y z hx hy hz hS he (fmaResidualRatOfKeys _ _ _ _ ha.1 hb.1 hr he hk)

open JuliaLean.Proofs.base.math (mfKeySign) in
private theorem fmaAddOfCancelKeys {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (hb₀ : b.key ≠ 0) (hk : a.key+b.key = 0) :
    add_float a b = Fl.zero false := by
  have hs : (a.signbit && b.signbit) = false := by
    cases hs₁ : a.signbit <;> cases hs₂ : b.signbit <;> try rfl
    have hp := (mfKeySign a).1 hs₁
    have hq := (mfKeySign b).1 hs₂
    omega
  have he : add_float a b = Fl.roundRat (a.key+b.key) T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  rw [he, hs, hk]
  exact fmaRoundExactZero _ _ (Nat.two_pow_pos _)

open JuliaLean.Proofs.base.math (mfSubKey mfValueRepr) in
private theorem fmaExactHeadError {T : FTy} (a b r : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (hr : r.isfinite = true)
    (hb₀ : b.key ≠ 0) (hk : r.key = a.key+b.key) :
    add_float (sub_float a r) b = Fl.zero false := by
  let d := sub_float a r
  have hd : a.key-r.key = -b.key := by omega
  have hrep := mfValueRepr b hb
  have ⟨hf, hkey⟩ := mfSubKey a r ha hr
    (by rw [hd, Int.natAbs_neg]; exact hrep)
  have hk' : d.key = -b.key := hkey.trans hd
  exact fmaAddOfCancelKeys d b hf hb hb₀ (by omega)

open JuliaLean.Proofs.base.math (mfRoundKey mfSterbenz mfValueRepr mfKeySign) in
private theorem fmaBalancedAddKeys {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (hs : a.signbit ≠ b.signbit)
    (hab : a.key.natAbs ≤ 2*b.key.natAbs) (hba : b.key.natAbs ≤ 2*a.key.natAbs) :
    (add_float a b).isfinite = true ∧ (add_float a b).key = a.key+b.key := by
  have hrepr := mfSterbenz T a.key.natAbs b.key.natAbs (mfValueRepr a ha) (mfValueRepr b hb) hab hba
  have hdiff : ((a.key.natAbs : Int)-(b.key.natAbs : Int)).natAbs = (a.key+b.key).natAbs := by
    cases hs₁ : a.signbit <;> cases hs₂ : b.signbit
    · exact (hs (hs₁.trans hs₂.symm)).elim
    · have h₁ := (mfKeySign a).2 hs₁
      have h₂ := (mfKeySign b).1 hs₂
      rw [Int.ofNat_natAbs_of_nonneg h₁, Int.ofNat_natAbs_of_nonpos h₂]
      congr 1
      omega
    · have h₁ := (mfKeySign a).1 hs₁
      have h₂ := (mfKeySign b).2 hs₂
      rw [Int.ofNat_natAbs_of_nonpos h₁, Int.ofNat_natAbs_of_nonneg h₂,
        show -a.key-b.key = -(a.key+b.key) by omega, Int.natAbs_neg]
    · exact (hs (hs₁.trans hs₂.symm)).elim
  rw [hdiff] at hrepr
  have hr : add_float a b = Fl.roundRat (a.key+b.key) T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  rw [hr]
  exact mfRoundKey T (a.key+b.key) (T.fmt.bias+T.fmt.sb-1) _ (a.key+b.key) rfl hrepr

open JuliaLean.Proofs.base.math (mfSubKey mfSterbenz mfValueRepr mfKeySign) in
private theorem fmaBalancedSubKeys {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (hs : a.signbit = b.signbit)
    (hab : a.key.natAbs ≤ 2*b.key.natAbs) (hba : b.key.natAbs ≤ 2*a.key.natAbs) :
    (sub_float a b).isfinite = true ∧ (sub_float a b).key = a.key-b.key := by
  have hrepr := mfSterbenz T a.key.natAbs b.key.natAbs (mfValueRepr a ha) (mfValueRepr b hb) hab hba
  have hdiff : ((a.key.natAbs : Int)-(b.key.natAbs : Int)).natAbs = (a.key-b.key).natAbs := by
    cases haS : a.signbit
    · have haK := (mfKeySign a).2 haS
      have hbK := (mfKeySign b).2 (hs.symm.trans haS)
      rw [Int.ofNat_natAbs_of_nonneg haK, Int.ofNat_natAbs_of_nonneg hbK]
    · have haK := (mfKeySign a).1 haS
      have hbK := (mfKeySign b).1 (hs.symm.trans haS)
      rw [Int.ofNat_natAbs_of_nonpos haK, Int.ofNat_natAbs_of_nonpos hbK,
        show -a.key - -b.key = -(a.key-b.key) by omega, Int.natAbs_neg]
  rw [hdiff] at hrepr
  exact mfSubKey a b ha hb hrepr

open JuliaLean.Proofs.base.math (mfRoundKey mfSubKey) in
open JuliaLean.Proofs.base.float in
private theorem fmaTwoSumKeyOfTrailingRepr {T : FTy} (a b : FV T) (g : Nat)
    (ha : a.isfinite = true) (hb : b.isfinite = true) :
    let r := add_float a b
    let t := sub_float r a
    let u := sub_float r t
    let n := a.key+b.key
    let e := n-r.key
    r.isfinite = true → t.isfinite = true →
    r.signbit = t.signbit → r.key.natAbs ≤ 2*t.key.natAbs → t.key.natAbs ≤ 2*r.key.natAbs →
    b.signbit = t.signbit → b.key.natAbs ≤ 2*t.key.natAbs → t.key.natAbs ≤ 2*b.key.natAbs →
    (∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = (a.key-u.key).natAbs) →
    n ≠ 0 → n.natAbs.log2 ≤ g+2*T.fmt.sb+2 →
    ((2^g : Nat) : Int) ∣ n →
    n.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1) →
    e.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1) →
    let err := add_float (sub_float a u) (sub_float b t)
    err.isfinite = true ∧ err.key = e := by
  dsimp only
  intro hr ht hrt hr₂ ht₂ hbt hb₂ ht₃ hwRep hn hg hgrid hc hec
  let r := add_float a b
  let t := sub_float r a
  let u := sub_float r t
  let v := sub_float b t
  let w := sub_float a u
  let n := a.key+b.key
  let e := n-r.key
  obtain ⟨hu, ku⟩ := fmaBalancedSubKeys r t hr ht hrt hr₂ ht₂
  obtain ⟨hv, kv⟩ := fmaBalancedSubKeys b t hb ht hbt hb₂ ht₃
  obtain ⟨hw, kw⟩ := mfSubKey a u ha hu hwRep
  have hK : w.key+v.key = e := by
    change u.key = r.key-t.key at ku
    change v.key = b.key-t.key at kv
    change w.key = a.key-u.key at kw
    dsimp only [e,n]
    omega
  have hrEq : r = Fl.roundRat n T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  have hrepr := fmaRoundKeyResidualRepr n (a.signbit && b.signbit) g hn hg hgrid hc
    (hrEq ▸ hr) (hrEq ▸ hec)
  rw [← hrEq] at hrepr
  have hEq : add_float w v = Fl.roundRat e T.fmt.den (w.signbit && v.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul, hK] using fmaAddSubRoundKeys false w v hw hv
  change (add_float w v).isfinite = true ∧ (add_float w v).key = e
  rw [hEq]
  exact mfRoundKey T e (T.fmt.bias+T.fmt.sb-1) _ e rfl hrepr

theorem fmaFastTwoSumKeyOfBalancedHead {T : FTy} (a b : FV T) (g : Nat)
    (ha : a.isfinite = true) (hb : b.isfinite = true) :
    let r := add_float a b
    let n := a.key+b.key
    let e := n-r.key
    r.isfinite = true → a.signbit = r.signbit →
    a.key.natAbs ≤ 2*r.key.natAbs → r.key.natAbs ≤ 2*a.key.natAbs →
    n ≠ 0 → n.natAbs.log2 ≤ g+2*T.fmt.sb+2 →
    ((2^g : Nat) : Int) ∣ n →
    n.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1) →
    e.natAbs < 2^T.fmt.sb * 2^(T.fmt.emax-1) →
    let lo := add_float (sub_float a r) b
    lo.isfinite = true ∧ lo.key = e := by
  dsimp only
  intro hr hs har hra hn hg hgrid hcap hecap
  obtain ⟨hfin, hsub⟩ := fmaBalancedSubKeys a (add_float a b) ha hr hs har hra
  exact fmaFastTwoSumKeyOfExactSub a b g ha hb hr hfin hsub hn hg hgrid hcap hecap

open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Proofs.base.float (magKey) in
private theorem fmaFloatKeyGrid {T : FTy} (v : FV T) (g : Nat) (hv : g ≤ v.expField-1) :
    ((2^g : Nat) : Int) ∣ v.key := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast, mfKeyNatAbs]
  unfold magKey
  rw [← Fl.expField_eq]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hv) ⟨_, Nat.mul_comm _ _⟩

open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Proofs.base.float (magKey_lt) in
private theorem fmaAddGridFromCloseExponents {T : FTy} (a b : FV T)
    (hab : a.expField ≤ b.expField+T.fmt.sb)
    (hba : b.expField ≤ a.expField+T.fmt.sb) :
    let g := min (a.expField-1) (b.expField-1)
    (a.key+b.key).natAbs.log2 ≤ g+2*T.fmt.sb+1 ∧
      ((2^g : Nat) : Int) ∣ a.key+b.key := by
  dsimp only
  let g := min (a.expField-1) (b.expField-1)
  have hGrid := Int.dvd_add (fmaFloatKeyGrid a g (Nat.min_le_left _ _))
    (fmaFloatKeyGrid b g (Nat.min_le_right _ _))
  refine ⟨?_, hGrid⟩
  have hA : a.expField ≤ g+T.fmt.sb+1 := by
    dsimp only [g]
    rw [Nat.min_def]
    split <;> omega
  have hB : b.expField ≤ g+T.fmt.sb+1 := by
    dsimp only [g]
    rw [Nat.min_def]
    split <;> omega
  have keyCap (v : FV T) (hv : v.expField ≤ g+T.fmt.sb+1) :
      v.key.natAbs < 2^(g+2*T.fmt.sb+1) := by
    rw [mfKeyNatAbs]
    have hm := magKey_lt T.fmt v.magnitude
    rw [← Fl.expField_eq, ← Nat.pow_add] at hm
    exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
  have hA' := keyCap a hA
  have hB' := keyCap b hB
  have htri := Int.natAbs_add_le a.key b.key
  have hsum : (a.key+b.key).natAbs < 2^(g+2*T.fmt.sb+1+1) := by
    rw [Nat.pow_succ]
    omega
  by_cases hn : (a.key+b.key).natAbs = 0
  · rw [hn, Nat.log2_zero]
    exact Nat.zero_le _
  · have hl := (Nat.log2_lt hn).2 hsum
    omega

open JuliaLean.Proofs.base.math (mfKeyNatAbs mfMagKeyNormal) in
open JuliaLean.Proofs.base.float in
private theorem fmaAddGridFromNearExponents {T : FTy} (a b : FV T)
    (hab : a.expField ≤ b.expField+T.fmt.sb+2)
    (hba : b.expField ≤ a.expField+T.fmt.sb+2) :
    let g := min (a.expField-1) (b.expField-1)
    (a.key+b.key).natAbs.log2 ≤ g+2*T.fmt.sb+2 ∧
      ((2^g : Nat) : Int) ∣ a.key+b.key := by
  dsimp only
  let g := min (a.expField-1) (b.expField-1)
  refine ⟨?_, Int.dvd_add (fmaFloatKeyGrid a g (Nat.min_le_left _ _))
    (fmaFloatKeyGrid b g (Nat.min_le_right _ _))⟩
  have separated (u v : FV T) (hlo : v.expField+T.fmt.sb < u.expField)
      (hhi : u.expField ≤ v.expField+T.fmt.sb+2) :
      (u.key+v.key).natAbs.log2 ≤ (v.expField-1)+2*T.fmt.sb+2 := by
    have he : u.expField ≠ 0 := by omega
    obtain ⟨hm, hf⟩ := TruncProofs.mag_decomp u
    have hu : u.key.natAbs = (u.frac+2^T.fmt.sb)*2^(u.expField-1) := by
      rw [mfKeyNatAbs, hm, mfMagKeyNormal _ _ _ he hf]
    have hv := magKey_lt T.fmt v.magnitude
    rw [← Fl.expField_eq, ← mfKeyNatAbs, ← Nat.pow_add] at hv
    have hv' : v.key.natAbs < 2^(u.expField-1) :=
      Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
    have hU : u.key.natAbs+2^(u.expField-1) ≤ 2^(T.fmt.sb+u.expField) := by
      calc
        _ = (u.frac+2^T.fmt.sb+1)*2^(u.expField-1) := by
          simp only [hu, Nat.add_mul, Nat.one_mul]
        _ ≤ 2^(T.fmt.sb+1)*2^(u.expField-1) := by
          apply Nat.mul_le_mul_right
          rw [Nat.pow_succ]
          omega
        _ = _ := by
          rw [← Nat.pow_add, show T.fmt.sb+1+(u.expField-1) = T.fmt.sb+u.expField by omega]
    have hsum := Int.natAbs_add_le u.key v.key
    have hcap : (u.key+v.key).natAbs < 2^(T.fmt.sb+u.expField) := by omega
    by_cases hz : (u.key+v.key).natAbs = 0
    · rw [hz, Nat.log2_zero]
      exact Nat.zero_le _
    · have h := (Nat.log2_lt hz).2 hcap
      omega
  change (a.key+b.key).natAbs.log2 ≤ g+2*T.fmt.sb+2
  by_cases h₁ : a.expField ≤ b.expField+T.fmt.sb
  · by_cases h₂ : b.expField ≤ a.expField+T.fmt.sb
    · have h := (fmaAddGridFromCloseExponents a b h₁ h₂).1
      change (a.key+b.key).natAbs.log2 ≤ g+2*T.fmt.sb+1 at h
      omega
    · have hG : g = a.expField-1 := Nat.min_eq_left (by omega)
      rw [hG, Int.add_comm]
      exact separated b a (Nat.lt_of_not_ge h₂) hba
  · have hG : g = b.expField-1 := Nat.min_eq_right (by omega)
    rw [hG]
    exact separated a b (Nat.lt_of_not_ge h₁) hab

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallOfBalancedFirstSub {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (g : Nat) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let r := add_float a b
    let n := a.key+b.key
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → n ≠ 0 → r.signbit = a.signbit →
    a.key.natAbs ≤ 2*r.key.natAbs → r.key.natAbs ≤ 2*a.key.natAbs →
    n.natAbs.log2 ≤ g+2*W.fmt.sb+2 → ((2^g : Nat) : Int) ∣ n →
    n.natAbs < 2^W.fmt.sb * 2^(W.fmt.emax-1) →
    (n-r.key).natAbs < 2^W.fmt.sb * 2^(W.fmt.emax-1) →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hn hs har hra hg hgrid hc hec
  let ops := fmaConcreteSmallOps T
  let a := mul_float (ops.widen x) (ops.widen y)
  let b := ops.widen z
  let r := add_float a b
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  obtain ⟨ht, htk⟩ := fmaBalancedSubKeys r a hr ha.1 hs hra har
  obtain ⟨he, hek⟩ := fmaTwoSumKeyOfExactFirstSub a b g ha.1 hb.1 hr ht htk hn hg hgrid hc hec
  exact fmaSmallOfTwoSumKeys hT x y z hx hy hz hS he hek

open JuliaLean.Proofs.base.math (mfSumScale) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (floorLog2Rat_common_factor) in
private theorem fmaSmallWideKeyBounds {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let r := add_float a b
    let n := a.key+b.key
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    S ≠ 0 → n ≠ 0 ∧ n.natAbs < 2^W.fmt.sb*2^(W.fmt.emax-1) ∧
      (n-r.key).natAbs < 2^W.fmt.sb*2^(W.fmt.emax-1) := by
  dsimp only
  intro hS
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let a := mul_float (ops.widen x) (ops.widen y)
  let b := ops.widen z
  let r := add_float a b
  let n := a.key+b.key
  let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
    z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
  let D := x.toRat.2*y.toRat.2*z.toRat.2
  let F := W.fmt.den
  let G := a.toRat.2*b.toRat.2
  let P := a.toRat.1*(b.toRat.2 : Int)+b.toRat.1*(a.toRat.2 : Int)
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨j, hj, hk⟩ := mfSumScale a b ha.1 hb.1 1
  rw [← hj, Int.one_mul, Int.one_mul] at hk
  change P*(F : Int) = n*(G : Int) at hk
  have hP : P*(D : Int) = S*(G : Int) := fmaSumCross _ _ _ _ _ _ _ _ _ ha.2 hb.2
  have hG : 0 < G := Nat.mul_pos (approxDenominator a ha.1) (approxDenominator b hb.1)
  have hF : 0 < F := Fmt.den_pos _
  have hD : 0 < D := Nat.mul_pos
    (Nat.mul_pos (approxDenominator x hx) (approxDenominator y hy)) (approxDenominator z hz)
  have hcross : n*(D : Int) = S*(F : Int) := by
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hG))
    calc
      _ = (n*(G : Int))*(D : Int) := by ac_rfl
      _ = (P*(D : Int))*(F : Int) := by rw [← hk]; ac_rfl
      _ = _ := by rw [hP]; ac_rfl
  have hn : n ≠ 0 := by
    intro hn
    rw [hn, Int.zero_mul] at hcross
    exact Int.mul_ne_zero hS (Int.ne_of_gt (Int.natCast_pos.mpr hF)) hcross.symm
  have hcross' : n.natAbs*D = S.natAbs*F := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hcross
  have heq : Fl.floorLog2Rat n.natAbs F = Fl.floorLog2Rat S.natAbs D := by
    rw [← floorLog2Rat_common_factor n.natAbs F D (by omega) hF hD, hcross', Nat.mul_comm F D]
    exact floorLog2Rat_common_factor _ _ _ (by omega) hD hF
  let exp := W.fmt.bias+W.fmt.sb-1
  have hDen : F = 2^exp := rfl
  have hlog : Fl.floorLog2Rat n.natAbs F = (n.natAbs.log2 : Int)-exp := by
    rw [hDen]
    exact floorLog2Rat_pow _ _ (by omega)
  have hu := (fmaSmallSumExponent T x y z hx hy hz hS).2
  rw [← heq, hlog] at hu
  have hmargin : exp+(2*T.fmt.emax+1) < W.fmt.sb+(W.fmt.emax-1) := by
    rcases hT with rfl | rfl <;> decide
  have hlogCap : n.natAbs.log2 < W.fmt.sb+(W.fmt.emax-1) := by omega
  have hnCap := (Nat.log2_lt (show n.natAbs ≠ 0 by omega)).1 hlogCap
  rw [Nat.pow_add] at hnCap
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  have hrEq : r = Fl.roundRat n F (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha.1 hb.1
  have herr := fmaRoundKeyError W n (a.signbit && b.signbit) hn (hrEq ▸ hr)
  rw [← hrEq] at herr
  change 2*(r.key-n).natAbs ≤ 2^(n.natAbs.log2-W.fmt.sb) at herr
  rw [← Int.natAbs_neg (r.key-n), Int.neg_sub] at herr
  change n ≠ 0 ∧ n.natAbs < 2^W.fmt.sb*2^(W.fmt.emax-1) ∧
    (n-r.key).natAbs < 2^W.fmt.sb*2^(W.fmt.emax-1)
  have hpow : 2^(n.natAbs.log2-W.fmt.sb) < 2^(W.fmt.sb+(W.fmt.emax-1)) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at hpow
  exact ⟨hn, hnCap, by omega⟩

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallOfCloseExponents {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let r := add_float a b
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → r.signbit = a.signbit →
    a.key.natAbs ≤ 2*r.key.natAbs → r.key.natAbs ≤ 2*a.key.natAbs →
    a.expField ≤ b.expField+W.fmt.sb+2 → b.expField ≤ a.expField+W.fmt.sb+2 →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hs har hra hab hba
  obtain ⟨hn, hc, hec⟩ := fmaSmallWideKeyBounds hT x y z hx hy hz hS
  obtain ⟨hg, hgrid⟩ := fmaAddGridFromNearExponents _ _ hab hba
  exact fmaSmallOfBalancedFirstSub hT x y z hx hy hz _ hS hn hs har hra hg hgrid hc hec

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallOfDominantProduct {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → a.key ≠ 0 → 3*b.key.natAbs ≤ a.key.natAbs →
    a.expField ≤ b.expField+W.fmt.sb+2 → b.expField ≤ a.expField+W.fmt.sb+2 →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS ha₀ hdom hab hba
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  obtain ⟨hs, h₁, h₂⟩ := fmaDominantAddendBalance _ _ ha.1 hb.1 ha₀ hdom hr
  exact fmaSmallOfCloseExponents hT x y z hx hy hz hS hs h₁ h₂ hab hba

open JuliaLean.base.floatfuncs (fmaEmulatedSmall) in
theorem fmaSmallOfTinyAddend {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx₀ : x.iszero = false) (hy₀ : y.iszero = false)
    (hz₀ : z.iszero = false) :
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → 2 ≤ a.expField → 4*b.key.natAbs < 2^(a.expField-1) →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hE ht
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  obtain ⟨_, hc, _⟩ := fmaSmallWideKeyBounds hT x y z hx hy hz hS
  apply fmaSmallOfExactOrAbsorbedWideSum hT x y z hx hy hz hx₀ hy₀ hz₀ hS
  exact Or.inl (fmaAddOfTinyTerm _ _ ha.1 hb.1 hE ht hc hr)

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallOfTinyProduct {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx₀ : x.iszero = false) (hy₀ : y.iszero = false)
    (hz₀ : z.iszero = false) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → 2 ≤ b.expField → b.expField+2 < W.fmt.emax →
    4*a.key.natAbs < 2^(b.expField-1) →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hlo hhi ht
  let ops := fmaConcreteSmallOps T
  let a := mul_float (ops.widen x) (ops.widen y)
  let b := ops.widen z
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  obtain ⟨_, hc, _⟩ := fmaSmallWideKeyBounds hT x y z hx hy hz hS
  have hcomm : add_float a b = add_float b a := by
    have hab := fmaAddSubRoundKeys false a b ha.1 hb.1
    have hba := fmaAddSubRoundKeys false b a hb.1 ha.1
    simp only [Bool.false_eq_true, ite_false, Int.one_mul] at hab hba
    rw [hab, hba, Int.add_comm a.key, Bool.and_comm a.signbit]
  have hR : add_float a b = b := hcomm.trans
    (fmaAddOfTinyTerm b a hb.1 ha.1 hlo ht
      (by rw [Int.add_comm]; exact hc) (hcomm ▸ hr))
  apply fmaSmallOfExactOrAbsorbedWideSum hT x y z hx hy hz hx₀ hy₀ hz₀ hS
  refine Or.inr (Or.inl ⟨hR, ?_⟩)
  change sub_float (add_float a b) a = b
  rw [hR]
  exact fmaSubOfTinyTerm b a hb.1 ha.1 hlo hhi ht

open JuliaLean.Proofs.base.math (mfKeyNatAbs mfMagZeroOfKey mfFiniteKeyMax mfMagKeyNormal) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Promotion.Fl (convert_widen_key) in
private theorem fmaSmallWidenExponentMargin {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (z : FV T) (hz : z.isfinite = true) (hn : z.iszero = false) :
    let W := JuliaLean.base.floatfuncs.smallWidenedType T
    let b := (fmaConcreteSmallOps T).widen z
    2 ≤ b.expField ∧ b.expField+2 < W.fmt.emax := by
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let b := (fmaConcreteSmallOps T).widen z
  let d := T.fmt.bias+T.fmt.sb-1
  let e := W.fmt.bias+W.fmt.sb-1
  let k := e-d
  have hconv : b = (Fl.convert z : FV W) := fmaConvertFloatEq W T z
  have hk : b.key*(T.fmt.den : Int) = z.key*(W.fmt.den : Int) := by
    rw [hconv]
    rcases hT with rfl | rfl
    · exact ((convert_widen_key JuliaLean.Promotion.good_half JuliaLean.Promotion.good_single
        (by decide) (by decide) (by decide) z).2.2.2.2 hz).1
    · exact ((convert_widen_key JuliaLean.Promotion.good_single JuliaLean.Promotion.good_double
        (by decide) (by decide) (by decide) z).2.2.2.2 hz).1
  have hde : d+k = e := by
    rcases hT with rfl | rfl <;> decide
  have hscale : b.key.natAbs = z.key.natAbs*2^k := by
    have h := congrArg Int.natAbs hk
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    change b.key.natAbs*2^d = z.key.natAbs*2^e at h
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d)
    rw [h, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm k d, hde]
  have hNZ : z.key.natAbs ≠ 0 := by
    intro h
    have hm := mfMagZeroOfKey z (by omega)
    simp only [Fl.iszero, hm, beq_self_eq_true] at hn
    cases hn
  have hlo : 2^(W.fmt.sb+1) ≤ b.key.natAbs := by
    have hp : W.fmt.sb+1 ≤ k := by rcases hT with rfl | rfl <;> decide
    rw [hscale]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hp)
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hNZ))
  have hhi : b.key.natAbs < 2^W.fmt.sb*2^(W.fmt.emax-3) := by
    have hp : T.fmt.sb+(T.fmt.emax-1)+k ≤ W.fmt.sb+(W.fmt.emax-3) := by
      rcases hT with rfl | rfl <;> decide
    have hz' := mfFiniteKeyMax z hz
    rw [← mfKeyNatAbs] at hz'
    have hi := Nat.mul_lt_mul_of_pos_right hz' (Nat.two_pow_pos k)
    rw [← Nat.pow_add, ← Nat.pow_add] at hi
    rw [hscale, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hp)
  change 2 ≤ b.expField ∧ b.expField+2 < W.fmt.emax
  constructor
  · apply Nat.le_of_not_gt
    intro hb
    have h := magKey_lt W.fmt b.magnitude
    rw [← Fl.expField_eq, ← mfKeyNatAbs, ← Nat.pow_add] at h
    exact (Nat.not_le_of_gt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))) hlo
  · apply Nat.lt_of_not_ge
    intro hb
    have hE : b.expField ≠ 0 := by
      have hm : 3 ≤ W.fmt.emax := by rcases hT with rfl | rfl <;> decide
      omega
    obtain ⟨hmag, hfrac⟩ := TruncProofs.mag_decomp b
    have hkey := mfMagKeyNormal W b.expField b.frac hE hfrac
    rw [mfKeyNatAbs, hmag, hkey] at hhi
    have hp : 2^(W.fmt.emax-3) ≤ 2^(b.expField-1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.not_le_of_gt hhi (Nat.mul_le_mul (Nat.le_add_left _ _) hp)

open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Proofs.base.float (magKey_lt) in
private theorem fmaTinyTermOfExponentGap {T : FTy} (a b : FV T)
    (h : b.expField+T.fmt.sb+3 ≤ a.expField) :
    4*b.key.natAbs < 2^(a.expField-1) := by
  have hb := magKey_lt T.fmt b.magnitude
  rw [← Fl.expField_eq, ← mfKeyNatAbs, ← Nat.pow_add] at hb
  have hb' := Nat.mul_lt_mul_of_pos_left hb (by decide : 0 < (4 : Nat))
  have hp : 4*2^(T.fmt.sb+b.expField) = 2^(T.fmt.sb+b.expField+2) := by
    rw [Nat.pow_add 2 (T.fmt.sb+b.expField) 2]
    exact Nat.mul_comm _ _
  rw [hp] at hb'
  exact Nat.lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by decide) (by omega))

open JuliaLean.Proofs.base.math (mfValueRepr) in
open JuliaLean.Proofs.base.float in
private theorem fmaRoundedSumErrorRepr {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) :
    let n := a.key+b.key
    let r := add_float a b
    let e := n-r.key
    n ≠ 0 → r.isfinite = true →
    n.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    e.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = e.natAbs := by
  dsimp only
  intro hn hr hnCap heCap
  have hc (x y : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true) :
      add_float x y = add_float y x := by
    have hxy := fmaAddSubRoundKeys false x y hx hy
    have hyx := fmaAddSubRoundKeys false y x hy hx
    simp only [Bool.false_eq_true, ite_false, Int.one_mul] at hxy hyx
    rw [hxy, hyx, Int.add_comm, Bool.and_comm]
  by_cases hab : b.expField+T.fmt.sb+3 ≤ a.expField
  · have hrEq := fmaAddOfTinyTerm a b ha hb (by omega) (fmaTinyTermOfExponentGap a b hab) hnCap hr
    rw [hrEq, show a.key+b.key-a.key = b.key by omega]
    exact mfValueRepr b hb
  by_cases hba : a.expField+T.fmt.sb+3 ≤ b.expField
  · have hr' : (add_float b a).isfinite = true := hc a b ha hb ▸ hr
    have hn' : (b.key+a.key).natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) := by
      rw [Int.add_comm]; exact hnCap
    have hrEq := fmaAddOfTinyTerm b a hb ha (by omega) (fmaTinyTermOfExponentGap b a hba) hn' hr'
    rw [hc a b ha hb, hrEq, show a.key+b.key-b.key = a.key by omega]
    exact mfValueRepr a ha
  let g := min (a.expField-1) (b.expField-1)
  obtain ⟨hg, hgrid⟩ := fmaAddGridFromNearExponents a b (by omega) (by omega)
  have hrEq : add_float a b = Fl.roundRat (a.key+b.key) T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  rw [hrEq] at hr heCap ⊢
  exact fmaRoundKeyResidualRepr _ _ g hn hg hgrid hnCap hr heCap

open JuliaLean.Proofs.base.float in
private theorem fmaRoundedSubErrorRepr {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) :
    let n := a.key-b.key
    let r := sub_float a b
    let e := n-r.key
    n ≠ 0 → r.isfinite = true →
    n.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    e.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = e.natAbs := by
  dsimp only
  intro hn hr hc he
  let nb := b.neg
  have hf : nb.isfinite = true := (approxNegRat b).1.trans hb
  have hs : nb.signbit = !b.signbit := (approxNegParts b).2
  have hk : nb.key = -b.key := by
    have hm : nb.magnitude = b.magnitude := (approxNegParts b).1
    unfold Fl.key
    rw [hm, hs]
    cases b.signbit <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true, Int.neg_neg]
  have heq : add_float a nb = sub_float a b := by
    have hA := fmaAddSubRoundKeys false a nb ha hf
    have hB := fmaAddSubRoundKeys true a b ha hb
    simp only [Bool.false_eq_true, ite_false, Int.one_mul, hk, hs, ← Int.sub_eq_add_neg] at hA
    simp only [ite_true, Int.neg_one_mul, ← Int.sub_eq_add_neg] at hB
    exact hA.trans hB.symm
  have H := fmaRoundedSumErrorRepr a nb ha hf
  dsimp only at H
  rw [heq, hk, ← Int.sub_eq_add_neg] at H
  exact H hn hr hc he

open JuliaLean.Proofs.base.math (mfRoundKey mfSubKey mfValueRepr) in
open JuliaLean.Proofs.base.float in
theorem fmaFastTwoSumOfRepresentableFirstDifference {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) :
    let n := a.key+b.key
    let r := add_float a b
    let e := n-r.key
    n ≠ 0 → r.isfinite = true →
    n.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    e.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    (∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = (a.key-r.key).natAbs) →
    let err := add_float (sub_float a r) b
    err.isfinite = true ∧ err.key = e := by
  dsimp only
  intro hn hr hnCap heCap hdiff
  let r := add_float a b
  let t := sub_float a r
  let e := a.key+b.key-r.key
  have hrepr := fmaRoundedSumErrorRepr a b ha hb hn hr hnCap heCap
  obtain ⟨ht, htk⟩ := mfSubKey a r ha hr hdiff
  have hkey : t.key+b.key = e := by
    change t.key = a.key-r.key at htk
    dsimp only [e]
    omega
  have heq : add_float t b = Fl.roundRat e T.fmt.den (t.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul, hkey] using fmaAddSubRoundKeys false t b ht hb
  change (add_float t b).isfinite = true ∧ (add_float t b).key = e
  rw [heq]
  exact mfRoundKey T e (T.fmt.bias+T.fmt.sb-1) _ e rfl hrepr

open JuliaLean.Proofs.base.math
  (mfValueRepr mfDoubleRepr mfHalfRepr mfEncodeKey mfKeyNatAbs mfFiniteKeyMax mfKeySign mfRoundRatSignbit) in
open JuliaLean.Proofs.base.float in
private theorem fmaLargeOrderedHeadDifference {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (hord : b.key.natAbs ≤ a.key.natAbs) (hlarge : 2^(T.fmt.sb+1) ≤ a.key.natAbs) :
    let n := a.key+b.key
    let r := add_float a b
    n ≠ 0 → r.isfinite = true →
    n.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = (a.key-r.key).natAbs := by
  dsimp only
  intro hn hr hnCap
  let n := a.key+b.key
  let r := add_float a b
  let cap : Nat := 2^T.fmt.sb*2^(T.fmt.emax-1)
  have hp : 2^(T.fmt.sb+1) = 2*2^T.fmt.sb := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp0 := Nat.two_pow_pos T.fmt.sb
  by_cases hcan : a.signbit ≠ b.signbit ∧ a.key.natAbs ≤ 2*b.key.natAbs
  · obtain ⟨_, hk⟩ := fmaBalancedAddKeys a b ha hb hcan.1 hcan.2 (by omega)
    rw [hk, show a.key-(a.key+b.key) = -b.key by omega, Int.natAbs_neg]
    exact mfValueRepr b hb
  have hgap (hs : a.signbit ≠ b.signbit) : 2*b.key.natAbs < a.key.natAbs :=
    Nat.lt_of_not_ge (fun hk => hcan ⟨hs, hk⟩)
  have hlow : a.key.natAbs ≤ 2*n.natAbs := by
    dsimp only [n]
    cases hs₁ : a.signbit <;> cases hs₂ : b.signbit
    · have h₁ := (mfKeySign a).2 hs₁
      have h₂ := (mfKeySign b).2 hs₂
      omega
    · have h₁ := (mfKeySign a).2 hs₁
      have h₂ := (mfKeySign b).1 hs₂
      have hg := hgap (by rw [hs₁, hs₂]; decide)
      omega
    · have h₁ := (mfKeySign a).1 hs₁
      have h₂ := (mfKeySign b).2 hs₂
      have hg := hgap (by rw [hs₁, hs₂]; decide)
      omega
    · have h₁ := (mfKeySign a).1 hs₁
      have h₂ := (mfKeySign b).1 hs₂
      omega
  have htri : n.natAbs ≤ 2*a.key.natAbs := Nat.le_trans (Int.natAbs_add_le _ _) (by omega)
  have hlog : T.fmt.sb ≤ n.natAbs.log2 := by
    rw [hp] at hlarge
    exact (Nat.le_log2 (show n.natAbs ≠ 0 by omega)).2 (by omega)
  have heq : r = Fl.roundRat n T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  have proj (N : Nat) (hN : ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = N) :
      (N ≤ n.natAbs → N ≤ r.key.natAbs) ∧ (n.natAbs ≤ N → r.key.natAbs ≤ N) := by
    obtain ⟨M, hM, hm⟩ := hN
    let v := NextProofs.encode T false M
    have hv : v.key.natAbs = N := by
      rw [show v.key = (magKey T.fmt M : Int) from (mfEncodeKey T false M hM).2,
        Int.natAbs_natCast, hm]
    have h := fmaRoundNormalKeyProjection n (a.signbit && b.signbit) v hn hnCap hlog (heq ▸ hr)
    rw [← heq, hv] at h
    omega
  have hre := mfValueRepr a ha
  obtain ⟨hEven, hHalf⟩ := mfHalfRepr T a.key.natAbs hre hlarge
  have har : a.key.natAbs ≤ 2*r.key.natAbs := by
    have h := (proj (a.key.natAbs/2) hHalf).1 (by omega)
    omega
  have hra : r.key.natAbs ≤ 2*a.key.natAbs := by
    by_cases hc : 2*a.key.natAbs < cap
    · exact (proj _ (mfDoubleRepr T _ hre hc)).2 htri
    · have h := mfFiniteKeyMax r hr
      rw [← mfKeyNatAbs] at h
      exact Nat.le_trans (Nat.le_of_lt h) (Nat.le_of_not_gt hc)
  have hrSign : r.signbit = decide (n < 0) := by
    rw [heq]
    exact mfRoundRatSignbit T n _ _ hn
  have hs : a.signbit = r.signbit := by
    rw [hrSign]
    cases h : a.signbit
    · symm
      have haK := (mfKeySign a).2 h
      rw [decide_eq_false_iff_not]
      dsimp only [n] at hn ⊢
      omega
    · symm
      have haK := (mfKeySign a).1 h
      rw [decide_eq_true_eq]
      dsimp only [n] at hn ⊢
      omega
  obtain ⟨hf, hk⟩ := fmaBalancedSubKeys a r ha hr hs har hra
  rw [← hk]
  exact mfValueRepr _ hf

theorem fmaFastTwoSumOfLargeOrderedHead {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (hord : b.key.natAbs ≤ a.key.natAbs) (hlarge : 2^(T.fmt.sb+1) ≤ a.key.natAbs) :
    let n := a.key+b.key
    let r := add_float a b
    let e := n-r.key
    n ≠ 0 → r.isfinite = true →
    n.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    e.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    let err := add_float (sub_float a r) b
    err.isfinite = true ∧ err.key = e := by
  dsimp only
  intro hn hr hnCap heCap
  exact fmaFastTwoSumOfRepresentableFirstDifference a b ha hb hn hr hnCap heCap
    (fmaLargeOrderedHeadDifference a b ha hb hord hlarge hn hr hnCap)

open JuliaLean.Proofs.base.math (mfReprKey) in
open JuliaLean.Proofs.base.float in
private theorem fmaOrderedHeadDifference {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (hord : b.key.natAbs ≤ a.key.natAbs) :
    let n := a.key+b.key
    let r := add_float a b
    n ≠ 0 → r.isfinite = true →
    n.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = (a.key-r.key).natAbs := by
  dsimp only
  intro hn hr hnCap
  by_cases hlarge : 2^(T.fmt.sb+1) ≤ a.key.natAbs
  · exact fmaLargeOrderedHeadDifference a b ha hb hord hlarge hn hr hnCap
  let n := a.key+b.key
  let r := add_float a b
  let P : Nat := 2^(T.fmt.sb+1)
  let K := (a.key-r.key).natAbs
  have hnK : n.natAbs < 2^(T.fmt.sb+2) := by
    have h := Int.natAbs_add_le a.key b.key
    change n.natAbs ≤ a.key.natAbs+b.key.natAbs at h
    rw [show T.fmt.sb+2 = (T.fmt.sb+1)+1 by omega, Nat.pow_succ]
    omega
  have hlog := (Nat.log2_lt (show n.natAbs ≠ 0 by omega)).2 hnK
  have hstep : 2^(n.natAbs.log2-T.fmt.sb) ≤ 2 := by
    apply Nat.pow_le_pow_right (by decide) (show n.natAbs.log2-T.fmt.sb ≤ 1 by omega)
  have heq : r = Fl.roundRat n T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  have herr := fmaRoundKeyError T n (a.signbit && b.signbit) hn (heq ▸ hr)
  rw [← heq] at herr
  change 2*(r.key-n).natAbs ≤ 2^(n.natAbs.log2-T.fmt.sb) at herr
  have hK : K ≤ P := by
    have h := Int.natAbs_sub_le (n-r.key) b.key
    rw [show n-r.key-b.key = a.key-r.key by dsimp only [n]; omega,
      ← Int.neg_sub r.key n, Int.natAbs_neg] at h
    change K ≤ (r.key-n).natAbs+b.key.natAbs at h
    change ¬P ≤ a.key.natAbs at hlarge
    omega
  have hcap : K < 2^T.fmt.sb*2^(T.fmt.emax-1) := by
    have he : 2 < T.fmt.emax := by cases T <;> decide
    apply Nat.lt_of_le_of_lt hK
    change 2^(T.fmt.sb+1) < _
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  change ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = K
  rcases Nat.lt_or_eq_of_le hK with hlt | he
  · exact mfReprKey T K K 0 (by simp only [Nat.pow_zero, Nat.mul_one]) hlt hcap
  · exact mfReprKey T K 1 (T.fmt.sb+1) (by rw [he, Nat.one_mul]) (by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos T.fmt.sb; omega) hcap

theorem fmaFastTwoSumOfOrderedHead {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (hord : b.key.natAbs ≤ a.key.natAbs) :
    let n := a.key+b.key
    let r := add_float a b
    let e := n-r.key
    n ≠ 0 → r.isfinite = true →
    n.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    e.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1) →
    let err := add_float (sub_float a r) b
    err.isfinite = true ∧ err.key = e := by
  dsimp only
  intro hn hr hnCap heCap
  exact fmaFastTwoSumOfRepresentableFirstDifference a b ha hb hn hr hnCap heCap
    (fmaOrderedHeadDifference a b ha hb hord hn hr hnCap)

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
theorem fmaFloat64OrderedError (m : Machine) (a b : FV .f64)
    (ha : a.isfinite = true) (hb : b.isfinite = true) :
    let ops := fma64Ops m
    let r := add_float a b
    let N := a.key+b.key
    let E := N-r.key
    let err := if ops.isless (ops.abs b) (ops.abs a) then
      add_float (sub_float a r) b else add_float (sub_float b r) a
    N ≠ 0 → r.isfinite = true →
    N.natAbs < 2^2098 → E.natAbs < 2^2098 →
    err.isfinite = true ∧ err.key = E := by
  dsimp only
  intro hn hr hnCap heCap
  let ops := fma64Ops m
  let r := add_float a b
  let N := a.key+b.key
  let E := N-r.key
  have hc : (2 : Nat)^2098 = 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
    rw [← Nat.pow_add]
    rfl
  rw [hc] at hnCap heCap
  change (if ops.isless (ops.abs b) (ops.abs a) then add_float (sub_float a r) b
    else add_float (sub_float b r) a).isfinite = true ∧
    (if ops.isless (ops.abs b) (ops.abs a) then add_float (sub_float a r) b
    else add_float (sub_float b r) a).key = E
  rw [fmaAbsLessKey m b a hb ha]
  by_cases h : b.key.natAbs < a.key.natAbs
  · simpa only [decide_eq_true h, ite_true] using
      fmaFastTwoSumOfOrderedHead a b ha hb (Nat.le_of_lt h) hn hr hnCap heCap
  · have ha' := fmaAddSubRoundKeys false a b ha hb
    have hb' := fmaAddSubRoundKeys false b a hb ha
    simp only [Bool.false_eq_true, ite_false, Int.one_mul] at ha' hb'
    have hcomm : add_float b a = r := by
      change add_float b a = add_float a b
      rw [ha', hb', Int.add_comm, Bool.and_comm]
    have hkey : b.key+a.key = N := Int.add_comm _ _
    have hbnd := fmaFastTwoSumOfOrderedHead b a hb ha (Nat.le_of_not_gt h)
      (hkey.symm ▸ hn) (hcomm.symm ▸ hr) (hkey.symm ▸ hnCap)
      (by rw [hcomm, hkey]; exact heCap)
    simpa only [decide_eq_false h, Bool.false_eq_true, ite_false, hkey, hcomm] using hbnd

open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow) in
private theorem fmaFinite64RoundKeyBounds (n : Int) (s : Bool) (hn : n ≠ 0)
    (hf : (Fl.roundRat n (2^1074) s : FV .f64).isfinite = true) :
    n.natAbs < 2^2098 ∧ (n-(Fl.roundRat n (2^1074) s : FV .f64).key).natAbs < 2^2098 := by
  have hnA : n.natAbs ≠ 0 := by omega
  have hcap : n.natAbs < 2^2098 := by
    apply Nat.lt_of_not_ge
    intro h
    have hl := (Nat.le_log2 hnA).2 h
    have he : (1024 : Int) ≤ Fl.floorLog2Rat n.natAbs (2^1074) := by
      rw [floorLog2Rat_pow _ _ hnA]
      omega
    have hOverflow : (Fl.roundRat n (2^1074) s : FV .f64) = Fl.inf (decide (n < 0)) := by
      have hd : (2^1074 : Nat) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
      simp only [Fl.roundRat, beq_eq_false_iff_ne.mpr hd, beq_eq_false_iff_ne.mpr hn,
        Bool.false_eq_true, ite_false, show (FTy.f64.fmt.emax : Int)-FTy.f64.fmt.bias = 1024 by decide,
        if_pos he]
    rw [hOverflow] at hf
    have hInf (b : Bool) : (Fl.inf b : FV .f64).isfinite = false := by cases b <;> decide
    rw [hInf] at hf
    cases hf
  refine ⟨hcap, ?_⟩
  have he := fmaRoundKeyError .f64 n s hn hf
  change 2*((Fl.roundRat n (2^1074) s : FV .f64).key-n).natAbs ≤
    2^(n.natAbs.log2-52) at he
  rw [← Int.natAbs_neg _, Int.neg_sub] at he
  have hlog := (Nat.log2_lt hnA).2 hcap
  have hp : 2^(n.natAbs.log2-52) < (2 : Nat)^2098 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  omega

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Proofs.base.math (mfMagKeyForm mfKeyNatAbs mfReprKey mfRoundKey) in
theorem fmaLdexp64NonnegativeExactKey (m : Machine) (v : FV .f64) (e : Int)
    (hv : v.isfinite = true) (he : 0 ≤ e) (hf : (ldexp64 m v e).isfinite = true) :
    (ldexp64 m v e).key = v.key*((2^e.toNat : Nat) : Int) := by
  let N := v.key*((2^e.toNat : Nat) : Int)
  have heq : ldexp64 m v e = Fl.roundRat N (2^1074) v.signbit := by
    rw [fmaLdexp64Key m v e hv, show (-e).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
  have hcap : N.natAbs < 2^2098 := by
    by_cases h : N = 0
    · rw [h, Int.natAbs_zero]
      exact Nat.two_pow_pos _
    exact (fmaFinite64RoundKeyBounds N v.signbit h (heq ▸ hf)).1
  obtain ⟨c, k, hK, hc⟩ := mfMagKeyForm (T := .f64) v.magnitude
  have hN : N.natAbs = c*2^(k+e.toNat) := by
    dsimp only [N]
    rw [Int.natAbs_mul, Int.natAbs_natCast, mfKeyNatAbs, hK, Nat.pow_add, Nat.mul_assoc]
  have hrep := mfReprKey .f64 N.natAbs c (k+e.toNat) hN hc hcap
  rw [heq]
  exact (mfRoundKey .f64 N 1074 v.signbit N rfl hrep).2

open JuliaLean.Bindings.base.math (Machine ldexp64) in
theorem fmaLdexp64RoundTripExactKeys (m : Machine) (v : FV .f64) (e : Int)
    (hv : v.isfinite = true) :
    let u := ldexp64 m v (-e)
    u.isfinite = true → (ldexp64 m u e).key = v.key → (ldexp64 m u e).isfinite = true →
    u.key*((2^e.toNat : Nat) : Int) = v.key*((2^(-e).toNat : Nat) : Int) := by
  dsimp only
  intro hu hk hf
  by_cases he : 0 ≤ e
  · rw [show (-e).toNat = 0 by omega, Nat.pow_zero, Int.natCast_one, Int.mul_one]
    exact (fmaLdexp64NonnegativeExactKey m _ e hu he hf).symm.trans hk
  · rw [show e.toNat = 0 by omega, Nat.pow_zero, Int.natCast_one, Int.mul_one]
    exact fmaLdexp64NonnegativeExactKey m v (-e) hv (by omega) hu

open JuliaLean.Proofs.base.math (mfRoundKey mfSubKey mfValueRepr) in
open JuliaLean.Proofs.base.float in
private theorem fmaFastTwoSumOfZeroSum {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (h : a.key+b.key = 0) :
    let r := add_float a b
    let err := add_float (sub_float a r) b
    err.isfinite = true ∧ err.key = a.key+b.key-r.key := by
  dsimp only
  let r := add_float a b
  let t := sub_float a r
  let g := T.fmt.bias+T.fmt.sb-1
  have hrepr : ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = (0 : Int).natAbs := by
    refine ⟨0, ?_, ?_⟩
    · unfold NextProofs.infMag
      exact Nat.mul_pos (by cases T <;> decide) (Nat.two_pow_pos _)
    · exact magKey_zero T.fmt
  have re : r = Fl.roundRat 0 T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul, h] using fmaAddSubRoundKeys false a b ha hb
  obtain ⟨hr, hrk⟩ := mfRoundKey T 0 g (a.signbit && b.signbit) 0 (by simp only [Int.zero_mul]) hrepr
  change r = Fl.roundRat 0 (2^g) (a.signbit && b.signbit) at re
  rw [← re] at hr hrk
  obtain ⟨ht, htk⟩ := mfSubKey a r ha hr (by rw [hrk, Int.sub_zero]; exact mfValueRepr a ha)
  have htK : t.key+b.key = 0 := by
    change t.key = a.key-r.key at htk
    rw [htk, hrk, Int.sub_zero, h]
  have hround : add_float t b = Fl.roundRat 0 T.fmt.den (t.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul, htK] using fmaAddSubRoundKeys false t b ht hb
  change add_float t b = Fl.roundRat 0 (2^g) (t.signbit && b.signbit) at hround
  change (add_float t b).isfinite = true ∧ (add_float t b).key = a.key+b.key-r.key
  rw [hround, h, hrk, Int.sub_zero]
  exact mfRoundKey T 0 g _ 0 (by simp only [Int.zero_mul]) hrepr

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
theorem fmaFloat64OrderedErrorFinite (m : Machine) (a b : FV .f64)
    (ha : a.isfinite = true) (hb : b.isfinite = true) :
    let ops := fma64Ops m
    let r := add_float a b
    let err := if ops.isless (ops.abs b) (ops.abs a) then
      add_float (sub_float a r) b else add_float (sub_float b r) a
    r.isfinite = true → err.isfinite = true ∧ err.key = a.key+b.key-r.key := by
  dsimp only
  intro hr
  by_cases hn : a.key+b.key = 0
  · split
    · exact fmaFastTwoSumOfZeroSum a b ha hb hn
    · have h₁ := fmaAddSubRoundKeys false a b ha hb
      have h₂ := fmaAddSubRoundKeys false b a hb ha
      simp only [Bool.false_eq_true, ite_false, Int.one_mul] at h₁ h₂
      have hc : add_float a b = add_float b a := by rw [h₁, h₂, Int.add_comm, Bool.and_comm]
      rw [hc, Int.add_comm a.key b.key]
      exact fmaFastTwoSumOfZeroSum b a hb ha (by rw [Int.add_comm]; exact hn)
  have heq : add_float a b = Fl.roundRat (a.key+b.key) (2^1074) (a.signbit && b.signbit) := by
    have h := fmaAddSubRoundKeys false a b ha hb
    simp only [Bool.false_eq_true, ite_false, Int.one_mul] at h
    rwa [show FTy.f64.fmt.den = (2:Nat)^1074 from rfl] at h
  obtain ⟨hcap, hecap⟩ := fmaFinite64RoundKeyBounds _ _ hn (heq ▸ hr)
  rw [← heq] at hecap
  exact fmaFloat64OrderedError m a b ha hb hn hr hcap hecap

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.Proofs.base.math (mfMagZeroOfKey) in
private theorem fmaFloat64FinishResidual (m : Machine) (a b : FV .f64)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (ha₀ : a.key ≠ 0) (hord : b.key.natAbs ≤ a.key.natAbs) :
    let v := add_float a b
    let t := add_float (sub_float a v) b
    v.isfinite = true →
    t.isfinite = true ∧ t.key = a.key+b.key-v.key ∧
      (t.key = 0 → t.signbit = false) := by
  dsimp only
  intro hv
  let v := add_float a b
  let t := add_float (sub_float a v) b
  have herr : t.isfinite = true ∧ t.key = a.key+b.key-v.key := by
    by_cases hlt : b.key.natAbs < a.key.natAbs
    · have he := fmaFloat64OrderedErrorFinite m a b ha hb hv
      rw [fmaAbsLessKey m _ _ hb ha, decide_eq_true hlt, if_pos rfl] at he
      exact he
    · have h₁ := fmaAddSubRoundKeys false a b ha hb
      have h₂ := fmaAddSubRoundKeys false b a hb ha
      simp only [Bool.false_eq_true, ite_false, Int.one_mul] at h₁ h₂
      have heq : add_float b a = v := by rw [h₂, Int.add_comm, Bool.and_comm]; exact h₁.symm
      have he := fmaFloat64OrderedErrorFinite m b a hb ha (heq.symm ▸ hv)
      rw [fmaAbsLessKey m _ _ ha hb, decide_eq_false (show ¬a.key.natAbs < b.key.natAbs by omega)] at he
      simp only [Bool.false_eq_true, ite_false, heq, Int.add_comm b.key a.key] at he
      exact he
  obtain ⟨ht, hk⟩ := herr
  change t.isfinite = true at ht
  change t.key = a.key+b.key-v.key at hk
  refine ⟨ht, hk, ?_⟩
  intro hz
  change t.key = 0 at hz
  change t.signbit = false
  by_cases hb0 : b.key = 0
  · have hza : a.iszero = false := Bool.eq_false_iff.mpr (fun h =>
      ha₀ (JuliaLean.Proofs.base.float.FloatRoundDirections.finite_zero_key a h))
    have hzb : b.iszero = true := by
      simp only [Fl.iszero, mfMagZeroOfKey b hb0, beq_self_eq_true]
    have hzero := fmaZeroRepr .f64 b hzb
    have hV : v = a := by
      change add_float a b = a
      rw [hzero]
      exact (fmaSmallAddZeroValue .f64 a b.signbit ha hza).2
    have hsub : sub_float a a = Fl.zero false := fmaSubSelf .f64 a ha
    have hT : t = Fl.zero false := by
      change add_float (sub_float a v) b = _
      rw [hV, hsub, hzero]
      cases b.signbit <;> decide
    rw [hT]
    rfl
  · have hT : t = Fl.zero false :=
      fmaExactHeadError a b v ha hb hv hb0 (by omega)
    rw [hT]
    rfl

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
theorem fmaFloat64CorrectionResiduals (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true) :
    let ops := fma64Ops m
    let r := add_float h c
    let e := if ops.isless (ops.abs c) (ops.abs h) then
      add_float (sub_float h r) c else add_float (sub_float c r) h
    let s := add_float e l
    let serr := if ops.isless (ops.abs l) (ops.abs e) then
      add_float (sub_float e s) l else add_float (sub_float l s) e
    r.isfinite = true → s.isfinite = true →
    e.isfinite = true ∧ e.key = h.key+c.key-r.key ∧
      serr.isfinite = true ∧ serr.key = h.key+l.key+c.key-r.key-s.key := by
  dsimp only
  intro hr hs
  let ops := fma64Ops m
  let r := add_float h c
  let e := if ops.isless (ops.abs c) (ops.abs h) then
    add_float (sub_float h r) c else add_float (sub_float c r) h
  let s := add_float e l
  let serr := if ops.isless (ops.abs l) (ops.abs e) then
    add_float (sub_float e s) l else add_float (sub_float l s) e
  obtain ⟨he, hek⟩ := fmaFloat64OrderedErrorFinite m h c hh hc hr
  change e.isfinite = true at he
  change e.key = h.key+c.key-r.key at hek
  obtain ⟨herr, hkey⟩ := fmaFloat64OrderedErrorFinite m e l he hl hs
  change serr.key = e.key+l.key-s.key at hkey
  change e.isfinite = true ∧ e.key = h.key+c.key-r.key ∧
    serr.isfinite = true ∧ serr.key = h.key+l.key+c.key-r.key-s.key
  exact ⟨he, hek, herr, by rw [hkey, hek]; omega⟩

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fma_correction) in
open JuliaLean.Proofs.base.float (iszero_float_eq isless_IEEEFloat_eq magKey_zero) in
open JuliaLean.Proofs.base.math (mfMagZeroOfKey mfIslessKey) in
theorem fmaFloat64CorrectionFromKey (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true) :
    let ops := fma64Ops m
    let r := add_float h c
    let e := if ops.isless (ops.abs c) (ops.abs h) then
      add_float (sub_float h r) c else add_float (sub_float c r) h
    let s := add_float e l
    let N := h.key+l.key+c.key-r.key
    r.isfinite = true → s.isfinite = true →
    fma_correction ops h l c r =
      if decide (s.key ≠ N) && decide ((ops.bits s).val % 2 = 0) then
        ops.nextfloat s (if s.key < N then JInt.lit .i64 1 else JInt.lit .i64 (-1))
      else s := by
  dsimp only
  intro hr hs
  let ops := fma64Ops m
  let r := add_float h c
  let e := if ops.isless (ops.abs c) (ops.abs h) then
    add_float (sub_float h r) c else add_float (sub_float c r) h
  let s := add_float e l
  let N := h.key+l.key+c.key-r.key
  let serr := if ops.isless (ops.abs l) (ops.abs e) then
    add_float (sub_float e s) l else add_float (sub_float l s) e
  obtain ⟨_, _, hf, hk⟩ := fmaFloat64CorrectionResiduals m h l c hh hl hc hr hs
  change serr.isfinite = true at hf
  change serr.key = N-s.key at hk
  have hz : ops.iszero serr = true ↔ serr.key = 0 := by
    change iszero_float serr = true ↔ serr.key = 0
    rw [iszero_float_eq]
    change (serr.magnitude == 0) = true ↔ serr.key = 0
    rw [beq_iff_eq]
    exact ⟨fun hm => by simp [Fl.key, hm, magKey_zero], mfMagZeroOfKey serr⟩
  have htest : (!ops.iszero serr) = decide (s.key ≠ N) := by
    by_cases h : s.key = N
    · have hz' := hz.mpr (by rw [hk, h, Int.sub_self])
      rw [hz', Bool.not_true, decide_eq_false (fun hn => hn h)]
    · have hz' : ops.iszero serr = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        have hkey := hz.mp ht
        rw [hk] at hkey
        omega
      rw [hz', Bool.not_false, decide_eq_true h]
  have hpos : ops.isless (zero_float .f64) serr = decide (0 < serr.key) := by
    let z : FV .f64 := Fl.zero false
    change isless_IEEEFloat z serr = _
    rw [isless_IEEEFloat_eq, mfIslessKey z serr (by decide) (approxFiniteNotNan hf)]
    simp only [show z.signbit = false by decide, show z.key = 0 by decide,
      Bool.false_and, Bool.or_false]
  unfold fma_correction
  change (if !ops.iszero serr && decide ((ops.bits s).val % 2 = 0) then
      ops.nextfloat s (if ops.isless (zero_float .f64) serr then
        JInt.lit .i64 1 else JInt.lit .i64 (-1)) else s) =
    if decide (s.key ≠ N) && decide ((ops.bits s).val % 2 = 0) then
      ops.nextfloat s (if s.key < N then JInt.lit .i64 1 else JInt.lit .i64 (-1)) else s
  rw [htest, hpos, hk]
  simp only [decide_eq_true_eq, show 0 < N-s.key ↔ s.key < N by omega]

open JuliaLean.Proofs.base.math (mfReprKey mfRoundKey) in
private theorem fmaRoundSmallKeyExact (T : FTy) (N : Int) (s : Bool)
    (h : N.natAbs < 2^(T.fmt.sb+1)) :
    (Fl.roundRat N T.fmt.den s : FV T).key = N := by
  let d := T.fmt.bias+T.fmt.sb-1
  have hc : 2^(T.fmt.sb+1) ≤ 2^T.fmt.sb*2^(T.fmt.emax-1) := by
    rw [← Nat.pow_add]
    have hE : 2 ≤ T.fmt.emax := by cases T <;> decide
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hrep := mfReprKey T N.natAbs N.natAbs 0
    (by simp only [Nat.pow_zero, Nat.mul_one]) h (Nat.lt_of_lt_of_le h hc)
  exact (mfRoundKey T N d s N rfl hrep).2

open JuliaLean.Proofs.base.math (mfEncodeKey) in
open JuliaLean.Proofs.base.float in
private theorem fmaRoundKeyProjection {T : FTy} (N : Int) (s : Bool)
    (hc : N.natAbs < 2^T.fmt.sb*2^(T.fmt.emax-1))
    (hf : (Fl.roundRat N T.fmt.den s : FV T).isfinite = true)
    (X : Nat) (hX : ∃ M, M < NextProofs.infMag T ∧ magKey T.fmt M = X) :
    let r : FV T := Fl.roundRat N T.fmt.den s
    (X ≤ N.natAbs → X ≤ r.key.natAbs) ∧ (N.natAbs ≤ X → r.key.natAbs ≤ X) := by
  dsimp only
  by_cases hsmall : N.natAbs < 2^T.fmt.sb
  · have hp := Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (Nat.lt_succ_self T.fmt.sb)
    rw [fmaRoundSmallKeyExact T N s (Nat.lt_trans hsmall hp)]
    exact ⟨id, id⟩
  have hnA : N.natAbs ≠ 0 := by
    have hp := Nat.two_pow_pos T.fmt.sb
    omega
  obtain ⟨M, hm, hk⟩ := hX
  let v := NextProofs.encode T false M
  have hv : v.key.natAbs = X := by
    rw [show v.key = (magKey T.fmt M : Int) from (mfEncodeKey T false M hm).2,
      Int.natAbs_natCast, hk]
  have h := fmaRoundNormalKeyProjection N s v (by omega) hc
    ((Nat.le_log2 hnA).2 (Nat.le_of_not_gt hsmall)) hf
  rw [hv] at h
  omega

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fma_correction) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
open JuliaLean.Proofs.base.float (magKey_zero) in
theorem fmaFloat64CorrectionBinade (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (negative : Bool) (n d : Nat) (k : Int) (hd : 0 < d)
    (hlo : 2^52*d ≤ n) (hhi : n < 2^53*d) (hklo : 0 ≤ k+1075)
    (hkhi : k+1076 < 2047) :
    let ops := fma64Ops m
    let r := add_float h c
    let e := if ops.isless (ops.abs c) (ops.abs h) then
      add_float (sub_float h r) c else add_float (sub_float c r) h
    let s := add_float e l
    let q := rq n d
    r.isfinite = true → s.isfinite = true →
    s = Fl.packRounded negative q k → s.signbit = negative →
    s.key = signed negative (q*d) → h.key+l.key+c.key-r.key = signed negative n →
    fma_correction ops h l c r = Fl.packRounded negative (roundOddQuotient n d) k := by
  dsimp only
  intro hr hs hpack hsign hsKey hnKey
  let ops := fma64Ops m
  let r := add_float h c
  let e := if ops.isless (ops.abs c) (ops.abs h) then
    add_float (sub_float h r) c else add_float (sub_float c r) h
  let s := add_float e l
  let q := rq n d
  let N := h.key+l.key+c.key-r.key
  let w := bitcast_from_float FTy.f64.uintTy s
  let step : Int := if n < q*d then -1 else if q*d < n then 1 else 0
  change s = Fl.packRounded negative q k at hpack
  change s.signbit = negative at hsign
  change s.key = signed negative (q*d) at hsKey
  change N = signed negative n at hnKey
  have hword := fmaBinadeWordRoundOdd .f64 negative n d k hd hlo hhi
    (by change 0 ≤ k+1023+52; omega) (by change k+1+1023+52 < 2047; omega)
  dsimp only at hword
  rw [← hpack] at hword
  rw [fmaFloat64CorrectionFromKey m h l c hh hl hc hr hs, ← hword]
  change (if decide (s.key ≠ N) && decide (w.val%2 = 0) then
      nextfloat_step s (if s.key < N then JInt.lit .i64 1 else JInt.lit .i64 (-1)) else s) =
    bitcast_to_float .f64 (JuliaLean.base.int.add_int w
      (JuliaLean.base.int.lit _ (if w.val%2 = 0 then step else 0)))
  by_cases he : w.val%2 = 0
  · have hq : 2^52 ≤ q := JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound.rq_lower_bound n d _ hd hlo
    have hq₀ : 0 < q*d := Nat.mul_pos (by omega) hd
    have hm : 0 < s.magnitude := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hz' : s.key = 0 := by simp [Fl.key, hz, magKey_zero]
      rw [hsKey] at hz'
      cases negative <;> simp only [signed, Bool.false_eq_true, ite_true, ite_false] at hz' <;> omega
    have stepEq (dneg : Bool) :
        nextfloat_step s (JInt.lit .i64 (if dneg then -1 else 1)) =
          bitcast_to_float .f64 (JuliaLean.base.int.add_int w
            (JuliaLean.base.int.lit _ (if dneg = negative then 1 else -1))) := by
      rw [fmaNextWordStep .f64 s dneg hs hm, hsign]
    simp only [hsKey, hnKey, decide_eq_true he, Bool.and_true, decide_eq_true_eq, if_pos he]
    rcases Nat.lt_trichotomy n (q*d) with hlt | heq | hgt
    · have hstep : step = -1 := if_pos hlt
      rw [hstep]
      cases negative
      · have hN : ((q*d : Nat) : Int) ≠ (n : Int) := by omega
        have hd' : ¬((q*d : Nat) : Int) < (n : Int) := by omega
        simp only [signed, Bool.false_eq_true, ite_false, Int.natCast_inj, if_pos hN, if_neg hd']
        exact stepEq true
      · have hN : -((q*d : Nat) : Int) ≠ -(n : Int) := by omega
        have hd' : -((q*d : Nat) : Int) < -(n : Int) := by omega
        simp only [signed, ite_true, Int.neg_inj, Int.natCast_inj, if_pos hN, if_pos hd']
        exact stepEq false
    · have hstep : step = 0 := by unfold step; rw [heq]; simp
      simp only [heq, ne_self_iff_false, ite_false, hstep, fmaUnsignedAddZero, fmaBitcastRoundtrip, w]
    · have hstep : step = 1 := by
        exact if_neg (Nat.not_lt_of_ge (Nat.le_of_lt hgt)) |>.trans (if_pos hgt)
      rw [hstep]
      cases negative
      · have hN : ((q*d : Nat) : Int) ≠ (n : Int) := by omega
        have hd' : ((q*d : Nat) : Int) < (n : Int) := by omega
        simp only [signed, Bool.false_eq_true, ite_false, Int.natCast_inj, if_pos hN, if_pos hd']
        exact stepEq false
      · have hN : -((q*d : Nat) : Int) ≠ -(n : Int) := by omega
        have hd' : ¬-((q*d : Nat) : Int) < -(n : Int) := by omega
        simp only [signed, ite_true, Int.neg_inj, Int.natCast_inj, if_pos hN, if_neg hd']
        exact stepEq true
  · simp only [decide_eq_false he, Bool.and_false, Bool.false_eq_true, ite_false, if_neg he,
      fmaUnsignedAddZero, fmaBitcastRoundtrip, w]

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fma_correction) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
open JuliaLean.Proofs.base.math (mfRoundRatSignbit) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
theorem fmaFloat64NormalCorrection (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true) :
    let ops := fma64Ops m
    let r := add_float h c
    let e := if ops.isless (ops.abs c) (ops.abs h) then
      add_float (sub_float h r) c else add_float (sub_float c r) h
    let s := add_float e l
    let N := h.key+l.key+c.key-r.key
    let j := N.natAbs.log2-52
    r.isfinite = true → s.isfinite = true → 2^52 ≤ N.natAbs → N.natAbs < 2^2097 →
    fma_correction ops h l c r =
      Fl.packRounded (decide (N < 0)) (roundOddQuotient N.natAbs (2^j)) ((j : Int)-1074) := by
  dsimp only
  intro hr hs hlo hhi
  let ops := fma64Ops m
  let r := add_float h c
  let e := if ops.isless (ops.abs c) (ops.abs h) then
    add_float (sub_float h r) c else add_float (sub_float c r) h
  let s := add_float e l
  let N := h.key+l.key+c.key-r.key
  let j := N.natAbs.log2-52
  change s.isfinite = true at hs
  change 2^52 ≤ N.natAbs at hlo
  change N.natAbs < 2^2097 at hhi
  have hn : N ≠ 0 := by omega
  have hnA : N.natAbs ≠ 0 := by omega
  have hlog := (Nat.le_log2 hnA).2 hlo
  have hlogHi := (Nat.log2_lt hnA).2 hhi
  have hcap : N.natAbs < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
    rw [← Nat.pow_add]
    change N.natAbs < 2^2098
    exact Nat.lt_trans hhi (Nat.pow_lt_pow_right (by decide) (by decide))
  obtain ⟨hef, hek⟩ := fmaFloat64OrderedErrorFinite m h c hh hc hr
  change e.isfinite = true at hef
  change e.key = h.key+c.key-r.key at hek
  have hsRound : s = Fl.roundRat N FTy.f64.fmt.den (e.signbit && l.signbit) := by
    have E : e.key+l.key = N := by dsimp only [N]; omega
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul, E] using
      fmaAddSubRoundKeys false e l hef hl
  have hpack := fmaRoundKeyPacked (T := .f64) N (e.signbit && l.signbit) hn hcap
  have hkey := fmaRoundNormalKey (T := .f64) N (e.signbit && l.signbit) hn hcap hlog (hsRound ▸ hs)
  rw [← hsRound] at hpack hkey
  have hsign : s.signbit = decide (N < 0) := by
    rw [hsRound]
    exact mfRoundRatSignbit .f64 N _ _ hn
  have hpow : 52+j = N.natAbs.log2 := by dsimp only [j]; omega
  have hL : 2^52*2^j ≤ N.natAbs := by rw [← Nat.pow_add, hpow]; exact Nat.log2_self_le hnA
  have hH : N.natAbs < 2^53*2^j := by
    rw [← Nat.pow_add, show 53+j = N.natAbs.log2+1 by omega]
    exact Nat.lt_log2_self
  have hN : N = signed (decide (N < 0)) N.natAbs := by
    by_cases H : N < 0 <;>
      simp only [H, signed, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;> omega
  exact fmaFloat64CorrectionBinade m h l c hh hl hc (decide (N < 0)) N.natAbs (2^j)
    ((j : Int)-1074) (Nat.two_pow_pos _) hL hH (by omega)
    (by dsimp only [j]; omega) hr hs hpack hsign hkey hN

private theorem fmaFinite64RoundKeyErrorBound (n : Int) (s : Bool)
    (hf : (Fl.roundRat n (2^1074) s : FV .f64).isfinite = true) :
    (n-(Fl.roundRat n (2^1074) s : FV .f64).key).natAbs ≤ 2^2044 := by
  by_cases hn : n = 0
  · rw [hn, fmaRoundExactZero _ _ (Nat.two_pow_pos _)]
    cases s <;> decide
  have hcap := (fmaFinite64RoundKeyBounds n s hn hf).1
  have he := fmaRoundKeyError .f64 n s hn hf
  change 2*((Fl.roundRat n (2^1074) s : FV .f64).key-n).natAbs ≤
    2^(n.natAbs.log2-52) at he
  rw [← Int.natAbs_neg _, Int.neg_sub] at he
  have hlog := (Nat.log2_lt (show n.natAbs ≠ 0 by omega)).2 hcap
  have hp : 2^(n.natAbs.log2-52) ≤ (2 : Nat)^2045 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [show (2045 : Nat) = 2044+1 by decide, Nat.pow_succ] at hp
  omega

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.base.math (mfKeyNatAbs mfReprKey) in
private theorem fmaFloat64ErrorByRoundedExponent (N : Int) (s : Bool)
    (hf : (Fl.roundRat N (2^1074) s : FV .f64).isfinite = true) :
    let r : FV .f64 := Fl.roundRat N (2^1074) s
    2*(r.key-N).natAbs ≤ 2^(r.expField-1) := by
  dsimp only
  let r : FV .f64 := Fl.roundRat N (2^1074) s
  change r.isfinite = true at hf
  change 2*(r.key-N).natAbs ≤ 2^(r.expField-1)
  by_cases hn : N = 0
  · have hk := fmaRoundSmallKeyExact .f64 N s (by rw [hn, Int.natAbs_zero]; decide)
    change r.key = N at hk
    rw [hk, Int.sub_self, Int.natAbs_zero, Nat.mul_zero]
    exact Nat.zero_le _
  have hcap := (fmaFinite64RoundKeyBounds N s hn hf).1
  have hE := RemainderProofs.finite_exp_lt r hf
  change r.expField < 2047 at hE
  have hbound : N.natAbs < 2^(52+r.expField) := by
    by_cases he : r.expField < 2046
    · let X : Nat := 2^(52+r.expField)
      have hXcap : X < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
        rw [← Nat.pow_add]
        change 2^(52+r.expField) < 2^2098
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      have hXrep := mfReprKey .f64 X 1 (52+r.expField) (by dsimp only [X]; rw [Nat.one_mul])
        (by decide) hXcap
      have hcap' : N.natAbs < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
        rw [← Nat.pow_add]
        exact hcap
      have hp := (fmaRoundKeyProjection (T := .f64) N s hcap' hf X hXrep).1
      have hlt := magKey_lt FTy.f64.fmt r.magnitude
      rw [← mfKeyNatAbs, ← Fl.expField_eq, ← Nat.pow_add] at hlt
      change r.key.natAbs < X at hlt
      change X ≤ N.natAbs → X ≤ r.key.natAbs at hp
      omega
    · rwa [show r.expField = 2046 by omega]
  have hl := (Nat.log2_lt (show N.natAbs ≠ 0 by omega)).2 hbound
  have he := fmaRoundKeyError .f64 N s hn hf
  change 2*(r.key-N).natAbs ≤ 2^(N.natAbs.log2-52) at he
  exact Nat.le_trans he (Nat.pow_le_pow_right (by decide) (by omega))

private theorem fmaFloat64ResidualBoundByHead (h l c : FV .f64)
    (hh : h.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h) :
    let r := add_float h c
    r.isfinite = true →
    2*(h.key+l.key+c.key-r.key).natAbs ≤ 2^(r.expField-1) + 2^(h.expField-1) := by
  dsimp only
  intro hr
  let r := add_float h c
  change r.isfinite = true at hr
  change 2*(h.key+l.key+c.key-r.key).natAbs ≤ 2^(r.expField-1) + 2^(h.expField-1)
  have hrEq : r = Fl.roundRat (h.key+c.key) (2^1074) (h.signbit && c.signbit) := by
    have he := fmaAddSubRoundKeys false h c hh hc
    simp only [Bool.false_eq_true, ite_false, Int.one_mul] at he
    rw [show FTy.f64.fmt.den = (2:Nat)^1074 from rfl] at he
    exact he
  have he := fmaFloat64ErrorByRoundedExponent _ _
    (show (Fl.roundRat (h.key+c.key) (2^1074) (h.signbit && c.signbit) : FV .f64).isfinite =
      true from hrEq ▸ hr)
  rw [← hrEq] at he
  have hl := fmaFloat64ErrorByRoundedExponent _ _ (hp.symm ▸ hh)
  dsimp only at he hl
  rw [hp, show h.key-(h.key+l.key) = -l.key by omega, Int.natAbs_neg] at hl
  have H := Int.natAbs_add_le (h.key+c.key-r.key) l.key
  rw [← Int.natAbs_neg (r.key-(h.key+c.key)), Int.neg_sub] at he
  rw [show h.key+c.key-r.key+l.key = h.key+l.key+c.key-r.key by omega] at H
  omega

private theorem fmaFloat64HeadExactAtBottom (h c : FV .f64)
    (hh : h.isfinite = true) (hc : c.isfinite = true)
    (hr : (add_float h c).isfinite = true) (he : (add_float h c).expField ≤ 1) :
    (add_float h c).key = h.key+c.key := by
  let r := add_float h c
  let N := h.key+c.key
  change r.expField ≤ 1 at he
  have hrEq : r = (Fl.roundRat N (2^1074) (h.signbit && c.signbit) : FV .f64) := by
    have hEq := fmaAddSubRoundKeys false h c hh hc
    simp only [Bool.false_eq_true, ite_false, Int.one_mul] at hEq
    rw [show FTy.f64.fmt.den = (2:Nat)^1074 from rfl] at hEq
    exact hEq
  have hf : (Fl.roundRat N (2^1074) (h.signbit && c.signbit) : FV .f64).isfinite = true :=
    hrEq ▸ hr
  have hb := fmaFloat64ErrorByRoundedExponent N _ hf
  dsimp only at hb
  rw [← hrEq, show r.expField-1 = 0 by omega, Nat.pow_zero] at hb
  change r.key = N
  omega

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow) in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundRat_finite_of_exponent) in
private theorem fmaFloat64CorrectionSumBound (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h) :
    let ops := fma64Ops m
    let r := add_float h c
    let e := if ops.isless (ops.abs c) (ops.abs h) then
      add_float (sub_float h r) c else add_float (sub_float c r) h
    r.isfinite = true → (add_float e l).isfinite = true ∧
      (h.key+l.key+c.key-r.key).natAbs ≤ 2^2045 := by
  dsimp only
  intro hr
  let ops := fma64Ops m
  let r := add_float h c
  let e := if ops.isless (ops.abs c) (ops.abs h) then
    add_float (sub_float h r) c else add_float (sub_float c r) h
  obtain ⟨hef, hek⟩ := fmaFloat64OrderedErrorFinite m h c hh hc hr
  change e.isfinite = true at hef
  change e.key = h.key+c.key-r.key at hek
  have addEq (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
      add_float x y = Fl.roundRat (x.key+y.key) (2^1074) (x.signbit && y.signbit) := by
    have H := fmaAddSubRoundKeys false x y hx hy
    simp only [Bool.false_eq_true, ite_false, Int.one_mul] at H
    rwa [show FTy.f64.fmt.den = (2 : Nat)^1074 from rfl] at H
  have hrEq : r = Fl.roundRat (h.key+c.key) (2^1074) (h.signbit && c.signbit) := addEq h c hh hc
  change r.isfinite = true at hr
  have heBound := fmaFinite64RoundKeyErrorBound _ _ (hrEq ▸ hr)
  rw [← hrEq, ← hek] at heBound
  have hlBound := fmaFinite64RoundKeyErrorBound _ _ (hp.symm ▸ hh)
  rw [hp, show h.key+l.key-h.key = l.key by omega] at hlBound
  have hS : (e.key+l.key).natAbs ≤ 2^2045 := by
    have hT := Int.natAbs_add_le e.key l.key
    rw [show (2045 : Nat) = 2044+1 by decide, Nat.pow_succ]
    omega
  have hN : e.key+l.key = h.key+l.key+c.key-r.key := by omega
  refine ⟨?_, hN ▸ hS⟩
  change (add_float e l).isfinite = true
  rw [addEq e l hef hl]
  apply roundRat_finite_of_exponent .f64 _ _ _ (Nat.two_pow_pos _)
  change Fl.floorLog2Rat (e.key+l.key).natAbs (2^1074)+1 < 1024
  by_cases hzero : (e.key+l.key).natAbs = 0
  · rw [hzero]
    decide
  rw [floorLog2Rat_pow _ _ hzero]
  have hP : (2 : Nat)^2045 < 2^2046 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hlog := (Nat.log2_lt hzero).2 (Nat.lt_of_le_of_lt hS hP)
  omega

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
theorem fmaFloat64CorrectionSumFinite (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h) :
    let ops := fma64Ops m
    let r := add_float h c
    let e := if ops.isless (ops.abs c) (ops.abs h) then
      add_float (sub_float h r) c else add_float (sub_float c r) h
    r.isfinite = true → (add_float e l).isfinite = true := by
  dsimp only
  intro hr
  exact (fmaFloat64CorrectionSumBound m h l c hh hl hc hp hr).1

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fma_correction) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
theorem fmaFloat64CorrectionExactOrOdd (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h) :
    let r := add_float h c
    let N := h.key+l.key+c.key-r.key
    let j := N.natAbs.log2-52
    let adj := fma_correction (fma64Ops m) h l c r
    r.isfinite = true →
    (N.natAbs < 2^52 → adj.isfinite = true ∧ adj.key = N) ∧
    (2^52 ≤ N.natAbs →
      adj = Fl.packRounded (decide (N < 0)) (roundOddQuotient N.natAbs (2^j)) ((j : Int)-1074)) := by
  dsimp only
  intro hr
  let ops := fma64Ops m
  let r := add_float h c
  let e := if ops.isless (ops.abs c) (ops.abs h) then
    add_float (sub_float h r) c else add_float (sub_float c r) h
  let s := add_float e l
  let N := h.key+l.key+c.key-r.key
  obtain ⟨hs, hb⟩ := fmaFloat64CorrectionSumBound m h l c hh hl hc hp hr
  change s.isfinite = true at hs
  change N.natAbs ≤ 2^2045 at hb
  constructor
  · intro hsmall
    change N.natAbs < 2^52 at hsmall
    obtain ⟨hef, hek⟩ := fmaFloat64OrderedErrorFinite m h c hh hc hr
    change e.key = h.key+c.key-r.key at hek
    have heq : s = Fl.roundRat N FTy.f64.fmt.den (e.signbit && l.signbit) := by
      have hE : e.key+l.key = N := by dsimp only [N]; omega
      simpa only [Bool.false_eq_true, ite_false, Int.one_mul, hE] using
        fmaAddSubRoundKeys false e l hef hl
    have hkey : s.key = N := by
      rw [heq]
      exact fmaRoundSmallKeyExact .f64 _ _ (Nat.lt_trans hsmall
        (Nat.pow_lt_pow_right (by decide) (by decide) : 2^52 < 2^53))
    have hcorr := fmaFloat64CorrectionFromKey m h l c hh hl hc hr hs
    change fma_correction ops h l c r = (if decide (s.key ≠ N) && decide ((ops.bits s).val%2 = 0) then _
      else s) at hcorr
    rw [hkey] at hcorr
    simp only [ne_self_iff_false, decide_false, Bool.false_and, Bool.false_eq_true, ite_false] at hcorr
    change (fma_correction ops h l c r).isfinite = true ∧ (fma_correction ops h l c r).key = N
    rw [hcorr]
    exact ⟨hs, hkey⟩
  · intro hlarge
    exact fmaFloat64NormalCorrection m h l c hh hl hc hr hs hlarge
      (Nat.lt_of_le_of_lt hb (Nat.pow_lt_pow_right (by decide) (by decide)))

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fma_correction) in
open JuliaLean.Proofs.base.math (mfRoundKey mfValueRepr) in
private theorem fmaFloat64CorrectionOfExactHead (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true) :
    let r := add_float h c
    let adj := fma_correction (fma64Ops m) h l c r
    r.isfinite = true → r.key = h.key+c.key → adj.isfinite = true ∧ adj.key = l.key := by
  dsimp only
  intro hr hrKey
  let ops := fma64Ops m
  let r := add_float h c
  let e := if ops.isless (ops.abs c) (ops.abs h) then
    add_float (sub_float h r) c else add_float (sub_float c r) h
  let s := add_float e l
  obtain ⟨he, heKey⟩ := fmaFloat64OrderedErrorFinite m h c hh hc hr
  change e.isfinite = true at he
  change e.key = h.key+c.key-r.key at heKey
  change r.key = h.key+c.key at hrKey
  have hk : e.key+l.key = l.key := by omega
  have hs : s = Fl.roundRat l.key (2^1074) (e.signbit && l.signbit) := by
    have hEq := fmaAddSubRoundKeys false e l he hl
    simp only [Bool.false_eq_true, ite_false, Int.one_mul, hk] at hEq
    rw [show FTy.f64.fmt.den = (2:Nat)^1074 from rfl] at hEq
    exact hEq
  obtain ⟨hf, hKey⟩ := mfRoundKey .f64 l.key 1074 (e.signbit && l.signbit) l.key rfl (mfValueRepr l hl)
  rw [← hs] at hf hKey
  have ha := fmaFloat64CorrectionFromKey m h l c hh hl hc hr hf
  have hN : h.key+l.key+c.key-r.key = l.key := by omega
  rw [hN, hKey] at ha
  simp only [ne_self_iff_false, decide_false, Bool.false_and, Bool.false_eq_true, ite_false] at ha
  rw [ha]
  exact ⟨hf, hKey⟩

open JuliaLean.Proofs.base.float (magKey_ge magKey_lt) in
open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
private theorem fmaFloat64ExactHeadResidualOrder (h l c : FV .f64)
    (hh : h.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h)
    (hN : h.key+c.key ≠ 0) :
    l.key.natAbs ≤ (h.key+c.key).natAbs := by
  have hf : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64).isfinite = true := hp.symm ▸ hh
  have hL := fmaFloat64ErrorByRoundedExponent (h.key+l.key) h.signbit hf
  dsimp only at hL
  rw [hp, show h.key-(h.key+l.key) = -l.key by omega, Int.natAbs_neg] at hL
  by_cases he : h.expField ≤ 1
  · rw [show h.expField-1 = 0 by omega, Nat.pow_zero] at hL
    omega
  let j := h.expField-2
  let g : Nat := 2^j
  have hg : 0 < g := Nat.two_pow_pos _
  have hStep : 2^(h.expField-1) = 2*g := by
    change 2^(h.expField-1) = 2*2^j
    rw [show h.expField-1 = j.succ by dsimp only [j]; omega, Nat.pow_succ']
  rw [hStep] at hL
  suffices hG : g ≤ (h.key+c.key).natAbs by omega
  by_cases hC : h.expField-1 ≤ c.expField
  · have hd := Int.dvd_add (fmaFloatKeyGrid h j (by dsimp only [j]; omega))
      (fmaFloatKeyGrid c j (by dsimp only [j]; omega))
    have h := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at h
    exact Nat.le_of_dvd (by omega) h
  have hmin := magKey_ge FTy.f64.fmt h.magnitude (by rw [← Fl.expField_eq]; omega)
  rw [← mfKeyNatAbs, ← Fl.expField_eq] at hmin
  change 2^52*2^(h.expField-1) ≤ h.key.natAbs at hmin
  rw [hStep] at hmin
  have hmax := magKey_lt FTy.f64.fmt c.magnitude
  rw [← mfKeyNatAbs, ← Fl.expField_eq] at hmax
  change c.key.natAbs < 2^52*2^c.expField at hmax
  have hpow : 2^c.expField ≤ g := Nat.pow_le_pow_right (by decide) (by dsimp only [j]; omega)
  have hc := Nat.lt_of_lt_of_le hmax (Nat.mul_le_mul_left (2^52) hpow)
  have hsum := Int.natAbs_add_le (h.key+c.key) (-c.key)
  rw [show h.key+c.key+(-c.key) = h.key by omega, Int.natAbs_neg] at hsum
  omega

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fma_correction fmaEmulatedFinish) in
open JuliaLean.Proofs.base.math (mfRoundKey mfValueRepr) in
private theorem fmaFloat64TailOfExactHead (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h) :
    let ops := fma64Ops m
    let r := add_float h c
    let v := fmaEmulatedFinish ops h l c
    let adj := fma_correction ops h l c r
    let t := add_float (sub_float r v) adj
    let N := h.key+l.key+c.key
    r.isfinite = true → r.key = h.key+c.key → v.isfinite = true → N ≠ 0 →
    t.isfinite = true ∧ t.key = N-v.key ∧ (t.key = 0 → t.signbit = false) := by
  dsimp only
  intro hr hrKey hv hn
  let ops := fma64Ops m
  let r := add_float h c
  let adj := fma_correction ops h l c r
  let v := add_float r adj
  let t := add_float (sub_float r v) adj
  let N := h.key+l.key+c.key
  change t.isfinite = true ∧ t.key = N-v.key ∧ (t.key = 0 → t.signbit = false)
  change r.key = h.key+c.key at hrKey
  change N ≠ 0 at hn
  obtain ⟨hAdj, hAdjKey⟩ := fmaFloat64CorrectionOfExactHead m h l c hh hl hc hr hrKey
  change adj.key = l.key at hAdjKey
  have hsum : r.key+adj.key = N := by dsimp only [N]; omega
  by_cases hR : r.key = 0
  · have hN : N = l.key := by omega
    have hva : v = Fl.roundRat l.key (2^1074) (r.signbit && adj.signbit) := by
      have he := fmaAddSubRoundKeys false r adj hr hAdj
      simp only [Bool.false_eq_true, ite_false, Int.one_mul, hsum, hN] at he
      rw [show FTy.f64.fmt.den = (2:Nat)^1074 from rfl] at he
      exact he
    have hvKey : v.key = N := by
      rw [hva, hN]
      exact (mfRoundKey .f64 l.key 1074 _ l.key rfl (mfValueRepr l hl)).2
    have hT : t = Fl.zero false :=
      fmaExactHeadError r adj v hr hAdj hv (by omega) (hvKey.trans hsum.symm)
    rw [hT, hvKey, Int.sub_self]
    exact ⟨by decide, by decide, fun _ => by decide⟩
  have hOrder : adj.key.natAbs ≤ r.key.natAbs := by
    rw [hAdjKey, hrKey]
    exact fmaFloat64ExactHeadResidualOrder h l c hh hp (hrKey ▸ hR)
  have hf := fmaFloat64FinishResidual m r adj hr hAdj hR hOrder hv
  change t.isfinite = true ∧ t.key = r.key+adj.key-v.key ∧ (t.key = 0 → t.signbit = false) at hf
  rwa [hsum] at hf

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fma_correction) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient roundAdjusted_preservesCut) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.RemainingGaps.RationalFinite (packRounded_finite_no_carry) in
theorem fmaFloat64CorrectionNormalKey (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h) :
    let r := add_float h c
    let N := h.key+l.key+c.key-r.key
    let j := N.natAbs.log2-52
    let adj := fma_correction (fma64Ops m) h l c r
    r.isfinite = true → 2^52 ≤ N.natAbs → adj.isfinite = true ∧
      adj.key = signed (decide (N < 0)) (roundOddQuotient N.natAbs (2^j)*2^j) := by
  dsimp only
  intro hr hlo
  let r := add_float h c
  let N := h.key+l.key+c.key-r.key
  let j := N.natAbs.log2-52
  let q := roundOddQuotient N.natAbs (2^j)
  let s := decide (N < 0)
  let a := fma_correction (fma64Ops m) h l c r
  change 2^52 ≤ N.natAbs at hlo
  have hb := (fmaFloat64CorrectionSumBound m h l c hh hl hc hp hr).2
  change N.natAbs ≤ 2^2045 at hb
  have hn : N.natAbs ≠ 0 := by omega
  have hjlo := (Nat.le_log2 hn).2 hlo
  have hjhi := (Nat.log2_lt hn).2 (Nat.lt_of_le_of_lt hb
    (Nat.pow_lt_pow_right (by decide) (by decide) : 2^2045 < 2^2046))
  have hbase : 52+j = N.natAbs.log2 := by dsimp only [j]; omega
  have hL : 2^52*2^j ≤ N.natAbs := by rw [← Nat.pow_add, hbase]; exact Nat.log2_self_le hn
  have hH : N.natAbs < 2^53*2^j := by
    rw [← Nat.pow_add, show 53+j = N.natAbs.log2+1 by omega]
    exact Nat.lt_log2_self
  have qlo : 2^52 ≤ q := Nat.le_of_not_gt (fun H => Nat.not_lt_of_ge hL
    ((roundAdjusted_preservesCut 0 N.natAbs (2^j) (2^52) (Nat.two_pow_pos _) (by decide)).2.mp H))
  have qhi : q < 2^53 :=
    (roundAdjusted_preservesCut 0 N.natAbs (2^j) (2^53) (Nat.two_pow_pos _) (by decide)).2.mpr hH
  have hpack : a = Fl.packRounded s q ((j : Int)-1074) :=
    (fmaFloat64CorrectionExactOrOdd m h l c hh hl hc hp hr).2 hlo
  have hf := packRounded_finite_no_carry .f64 s q ((j : Int)-1074) qhi
    (by change -1074 ≤ (j : Int)-1074; omega)
    (by change (j : Int)-1074+1023+52 < 2047; dsimp only [j]; omega)
  change a.isfinite = true ∧ a.key = signed s (q*2^j)
  rw [hpack]
  exact ⟨hf, fmaPackedKeyOnGrid .f64 s q j ⟨qlo, Nat.le_of_lt qhi⟩ hf⟩

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (two_mul_Float64) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
open JuliaLean.Proofs.base.math (mfMagZeroOfKey) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
theorem fmaFloat64FastCorrectionSumFinite (m : Machine) (x y z : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx₀ : x.iszero = false) (hy₀ : y.iszero = false)
    (hp : (mul_float x y).isfinite = true) :
    let ops := fma64Ops m
    let p := two_mul_Float64 ops x y
    let r := add_float p.1 z
    let e := if ops.isless (ops.abs z) (ops.abs p.1) then
      add_float (sub_float p.1 r) z else add_float (sub_float z r) p.1
    ops.isless (ops.abs x) ops.pow2_neg969 = false →
    ops.isless (ops.abs y) ops.pow2_neg969 = false →
    ops.isless (ops.abs p.1) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false →
    r.isfinite = true → (add_float e p.2).isfinite = true := by
  dsimp only
  intro hX hY hP hr
  let ops := fma64Ops m
  let p := two_mul_Float64 ops x y
  let F : Nat := 2^1074
  have hi : p.1 = mul_float x y := fmaTwoMulHigh ops x y
  have hP' : ops.isless (ops.abs (mul_float x y)) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) =
      false := hi ▸ hP
  obtain ⟨hh, hl, hk⟩ := fmaTwoMulWhenScaleTestsPass m x y hw hx hy hp hX hY hP'
  change (p.1.key+p.2.key)*(F : Int) = x.key*y.key at hk
  have nonzero (v : FV .f64) (hv : v.iszero = false) : v.key ≠ 0 := by
    intro he
    simp only [Fl.iszero, mfMagZeroOfKey v he, beq_self_eq_true] at hv
    cases hv
  have hn : p.1.key+p.2.key ≠ 0 := by
    intro h
    rw [h, Int.zero_mul] at hk
    exact Int.mul_ne_zero (nonzero x hx₀) (nonzero y hy₀) hk.symm
  have hround : (Fl.roundRat (p.1.key+p.2.key) F p.1.signbit : FV .f64) = p.1 := by
    let s := x.signbit != y.signbit
    calc
      _ = Fl.roundRat (p.1.key+p.2.key) F s := floatCheckFlRoundRatZeroSign _ _ _ _ s hn
      _ = Fl.roundRat ((p.1.key+p.2.key)*(F : Int)) (F*F) s :=
        (roundRat_common_factor _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)).symm
      _ = mul_float x y := by rw [hk]; exact (fmaMulRoundKeys x y hx hy).symm
      _ = _ := hi.symm
  exact fmaFloat64CorrectionSumFinite m p.1 p.2 z hh hl hz hround hr

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallOfSeparatedExponents {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx₀ : x.iszero = false) (hy₀ : y.iszero = false)
    (hz₀ : z.iszero = false) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 →
    (b.expField+W.fmt.sb+3 ≤ a.expField ∨ a.expField+W.fmt.sb+3 ≤ b.expField) →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS h
  rcases h with hab | hba
  · exact fmaSmallOfTinyAddend hT x y z hx hy hz hx₀ hy₀ hz₀ hS (by omega)
      (fmaTinyTermOfExponentGap _ _ hab)
  · obtain ⟨hlo, hhi⟩ := fmaSmallWidenExponentMargin hT z hz hz₀
    exact fmaSmallOfTinyProduct hT x y z hx hy hz hx₀ hy₀ hz₀ hS hlo hhi
      (fmaTinyTermOfExponentGap _ _ hba)

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
open JuliaLean.Proofs.base.math (mfSubKey) in
theorem fmaSmallOfOrderedProduct {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let r := add_float a b
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → b.key.natAbs ≤ a.key.natAbs →
    a.expField ≤ b.expField+W.fmt.sb+2 → b.expField ≤ a.expField+W.fmt.sb+2 →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hord hab hba
  let ops := fmaConcreteSmallOps T
  let a := mul_float (ops.widen x) (ops.widen y)
  let b := ops.widen z
  let r := add_float a b
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  obtain ⟨hn, hc, hec⟩ := fmaSmallWideKeyBounds hT x y z hx hy hz hS
  have hrepr := fmaOrderedHeadDifference a b ha.1 hb.1 hord hn hr hc
  obtain ⟨ht, htk⟩ := mfSubKey r a hr ha.1
    (by rw [← Int.neg_sub a.key r.key, Int.natAbs_neg]; exact hrepr)
  let g := min (a.expField-1) (b.expField-1)
  obtain ⟨hg, hgrid⟩ := fmaAddGridFromNearExponents a b hab hba
  obtain ⟨he, hek⟩ := fmaTwoSumKeyOfExactFirstSub a b g ha.1 hb.1 hr ht htk hn hg hgrid hc hec
  exact fmaSmallOfTwoSumKeys hT x y z hx hy hz hS he hek

open JuliaLean.base.floatfuncs (fmaEmulatedSmall) in
theorem fmaSmallOfBalancedCancellation {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
    (hx₀ : x.iszero = false) (hy₀ : y.iszero = false) (hz₀ : z.iszero = false) :
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → a.signbit ≠ b.signbit →
    a.key.natAbs ≤ 2*b.key.natAbs → b.key.natAbs ≤ 2*a.key.natAbs →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hs hab hba
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  let W := JuliaLean.base.floatfuncs.smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let a := mul_float (ops.widen x) (ops.widen y)
  let b := ops.widen z
  let r := add_float a b
  obtain ⟨hr, hk⟩ := fmaBalancedAddKeys a b ha.1 hb.1 hs hab hba
  let e : FV W := Fl.zero false
  have he : e.isfinite = true := (fmaZeroParts W false).2.2.1
  have heK : e.key = a.key+b.key-r.key := by
    change r.key = a.key+b.key at hk
    rw [hk, Int.sub_self]
    change (Fl.zero false : FV W).key = 0
    cases T <;> decide
  have H := fmaResidualRatOfKeys a b r e ha.1 hb.1 hr he heK
  change (Fl.zero false : FV W).toRat.1 * _ = _ at H
  rw [fmaZeroNumerator, Int.zero_mul] at H
  have hd := approxDenominator e he
  have hcross := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp H.symm).resolve_right (by omega))
  exact fmaSmallOfExactOrAbsorbedWideSum hT x y z hx hy hz hx₀ hy₀ hz₀ hS (Or.inr (Or.inr hcross))

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallOfBalancedTrailingSubs {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let r := add_float a b
    let t := sub_float r a
    let u := sub_float r t
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → t.isfinite = true →
    a.expField ≤ b.expField+W.fmt.sb+2 → b.expField ≤ a.expField+W.fmt.sb+2 →
    r.signbit = t.signbit → r.key.natAbs ≤ 2*t.key.natAbs → t.key.natAbs ≤ 2*r.key.natAbs →
    b.signbit = t.signbit → b.key.natAbs ≤ 2*t.key.natAbs → t.key.natAbs ≤ 2*b.key.natAbs →
    a.signbit = u.signbit → a.key.natAbs ≤ 2*u.key.natAbs → u.key.natAbs ≤ 2*a.key.natAbs →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS ht hab hba hrt hr₂ ht₂ hbt hb₂ ht₃ hau ha₂ hu₂
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  obtain ⟨hn, hc, hec⟩ := fmaSmallWideKeyBounds hT x y z hx hy hz hS
  obtain ⟨hg, hgrid⟩ := fmaAddGridFromNearExponents _ _ hab hba
  have hW := (fmaBalancedSubKeys _ _ ha.1 (fmaBalancedSubKeys _ _ hr ht hrt hr₂ ht₂).1
    hau ha₂ hu₂)
  have hwRep := JuliaLean.Proofs.base.math.mfValueRepr _ hW.1
  rw [hW.2] at hwRep
  obtain ⟨he, hek⟩ := fmaTwoSumKeyOfTrailingRepr _ _ _ ha.1 hb.1 hr ht
    hrt hr₂ ht₂ hbt hb₂ ht₃ hwRep hn hg hgrid hc hec
  exact fmaSmallOfTwoSumKeys hT x y z hx hy hz hS he hek

open JuliaLean.Proofs.base.math (mfKeySign) in
private theorem fmaKeyDistance {T : FTy} (x y : FV T) :
    let d := (y.key-x.key).natAbs
    x.key.natAbs ≤ y.key.natAbs+d ∧ y.key.natAbs ≤ x.key.natAbs+d ∧
      (d < x.key.natAbs → x.signbit = y.signbit) := by
  dsimp only
  have h₁ := Int.natAbs_add_le y.key (x.key-y.key)
  have h₂ := Int.natAbs_add_le x.key (y.key-x.key)
  rw [show y.key+(x.key-y.key) = x.key by omega, ← Int.neg_sub y.key x.key, Int.natAbs_neg] at h₁
  rw [show x.key+(y.key-x.key) = y.key by omega] at h₂
  refine ⟨h₁, h₂, ?_⟩
  intro h
  cases hx : x.signbit <;> cases hy : y.signbit <;> try rfl
  · have hp := (mfKeySign x).2 hx
    have hq := (mfKeySign y).1 hy
    omega
  · have hp := (mfKeySign x).1 hx
    have hq := (mfKeySign y).2 hy
    omega

private theorem fmaTrailingSubsOfDominantAddend {T : FTy} (a b r t : FV T)
    (hr : r.isfinite = true) (ht : t.isfinite = true)
    (ha₀ : a.key ≠ 0) (hdom : 3*a.key.natAbs ≤ b.key.natAbs)
    (h₁ : 2*(r.key-(a.key+b.key)).natAbs ≤ a.key.natAbs)
    (h₂ : 2*(t.key-(r.key-a.key)).natAbs ≤ a.key.natAbs) :
    let u := sub_float r t
    r.signbit = t.signbit ∧ r.key.natAbs ≤ 2*t.key.natAbs ∧ t.key.natAbs ≤ 2*r.key.natAbs ∧
    b.signbit = t.signbit ∧ b.key.natAbs ≤ 2*t.key.natAbs ∧ t.key.natAbs ≤ 2*b.key.natAbs ∧
    a.signbit = u.signbit ∧ a.key.natAbs ≤ 2*u.key.natAbs ∧ u.key.natAbs ≤ 2*a.key.natAbs := by
  dsimp only
  have hR := Int.natAbs_add_le (r.key-(a.key+b.key)) a.key
  rw [show r.key-(a.key+b.key)+a.key = r.key-b.key by omega] at hR
  have hT := Int.natAbs_add_le (r.key-(a.key+b.key)) (t.key-(r.key-a.key))
  rw [show r.key-(a.key+b.key)+(t.key-(r.key-a.key)) = t.key-b.key by omega] at hT
  obtain ⟨hR₁, hR₂, hRs⟩ := fmaKeyDistance b r
  obtain ⟨hT₁, hT₂, hTs⟩ := fmaKeyDistance b t
  have hRT := Int.natAbs_sub_le a.key (t.key-(r.key-a.key))
  rw [show a.key-(t.key-(r.key-a.key)) = r.key-t.key by omega] at hRT
  obtain ⟨hRT₁, hRT₂, _⟩ := fmaKeyDistance t r
  rw [← Int.natAbs_neg (r.key-t.key), Int.neg_sub] at hRT
  have hs := (hRs (by omega)).symm.trans (hTs (by omega))
  have hrt : r.key.natAbs ≤ 2*t.key.natAbs := by omega
  have htr : t.key.natAbs ≤ 2*r.key.natAbs := by omega
  obtain ⟨_, hu⟩ := fmaBalancedSubKeys r t hr ht hs hrt htr
  have hU : ((sub_float r t).key-a.key).natAbs = (t.key-(r.key-a.key)).natAbs := by
    rw [hu, show r.key-t.key-a.key = -(t.key-(r.key-a.key)) by omega, Int.natAbs_neg]
  obtain ⟨hU₁, hU₂, hUs⟩ := fmaKeyDistance a (sub_float r t)
  have hau := hUs (by rw [hU]; omega)
  refine ⟨hs, hrt, htr, hTs (by omega), ?_, ?_, hau, ?_, ?_⟩ <;> omega

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallOfDominantAddendWithSmallErrors {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let r := add_float a b
    let t := sub_float r a
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → t.isfinite = true →
    a.expField ≤ b.expField+W.fmt.sb+2 → b.expField ≤ a.expField+W.fmt.sb+2 →
    a.key ≠ 0 → 3*a.key.natAbs ≤ b.key.natAbs →
    2*(r.key-(a.key+b.key)).natAbs ≤ a.key.natAbs →
    2*(t.key-(r.key-a.key)).natAbs ≤ a.key.natAbs →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS ht hab hba ha₀ hdom h₁ h₂
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  obtain ⟨hrt, hr₂, ht₂, hbt, hb₂, ht₃, hau, ha₂, hu₂⟩ :=
    fmaTrailingSubsOfDominantAddend _ _ _ _ hr ht ha₀ hdom h₁ h₂
  exact fmaSmallOfBalancedTrailingSubs hT x y z hx hy hz hS ht hab hba
    hrt hr₂ ht₂ hbt hb₂ ht₃ hau ha₂ hu₂

open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Proofs.base.float (magKey_lt good_fty) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow) in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundRat_finite_of_exponent) in
private theorem fmaOrderedAddendRoundingErrors {T : FTy} (a b : FV T)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (hE : b.expField+2 < T.fmt.emax)
    (hord : a.key.natAbs < b.key.natAbs) (hGrid : 2^b.expField ≤ b.key.natAbs) :
    let r := add_float a b
    let t := sub_float r a
    r.isfinite = true → t.isfinite = true ∧
      2*(r.key-(a.key+b.key)).natAbs ≤ 2^b.expField ∧
      2*(t.key-(r.key-a.key)).natAbs ≤ 2^b.expField := by
  dsimp only
  intro hr
  let r := add_float a b
  let t := sub_float r a
  let n := a.key+b.key
  let m := r.key-a.key
  have hbK := magKey_lt T.fmt b.magnitude
  rw [← Fl.expField_eq, ← mfKeyNatAbs, ← Nat.pow_add] at hbK
  have hBpos := Nat.two_pow_pos b.expField
  have hlog (N : Int) (hn : N ≠ 0) (h : N.natAbs < 2*b.key.natAbs) :
      N.natAbs.log2 ≤ T.fmt.sb+b.expField := by
    have hp : 2^(T.fmt.sb+b.expField+1) = 2*2^(T.fmt.sb+b.expField) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hnA : N.natAbs ≠ 0 := by omega
    have hu : N.natAbs < 2^(T.fmt.sb+b.expField+1) := by rw [hp]; omega
    have hh := (Nat.log2_lt hnA).2 hu
    omega
  have herr (N : Int) (s : Bool) (hn : N ≠ 0) (h : N.natAbs < 2*b.key.natAbs)
      (hf : (Fl.roundRat N T.fmt.den s : FV T).isfinite = true) :
      2*((Fl.roundRat N T.fmt.den s : FV T).key-N).natAbs ≤ 2^b.expField := by
    apply Nat.le_trans (fmaRoundKeyError T N s hn hf)
    exact Nat.pow_le_pow_right (by decide) (by have := hlog N hn h; omega)
  have hn : n ≠ 0 := by
    intro h
    have he : b.key = -a.key := by dsimp only [n] at h; omega
    rw [he, Int.natAbs_neg] at hord
    omega
  have hnK : n.natAbs < 2*b.key.natAbs := by
    have h := Int.natAbs_add_le a.key b.key
    change n.natAbs ≤ a.key.natAbs+b.key.natAbs at h
    omega
  have hrEq : r = Fl.roundRat n T.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha hb
  have h₁ := herr n (a.signbit && b.signbit) hn hnK (hrEq ▸ hr)
  rw [← hrEq] at h₁
  have hmb : m-b.key = r.key-n := by dsimp only [m,n]; omega
  have hm : m ≠ 0 := by
    intro hm
    rw [← hmb, hm, Int.zero_sub, Int.natAbs_neg] at h₁
    omega
  have hmK : m.natAbs < 2*b.key.natAbs := by
    have h := Int.natAbs_add_le (m-b.key) b.key
    rw [hmb, show r.key-n+b.key = m by dsimp only [m,n]; omega] at h
    omega
  have hmA : m.natAbs ≠ 0 := by omega
  have he : Fl.floorLog2Rat m.natAbs T.fmt.den+1 < (T.fmt.emax : Int)-T.fmt.bias := by
    have hDen : T.fmt.den = 2^(T.fmt.bias+T.fmt.sb-1) := rfl
    rw [hDen, floorLog2Rat_pow _ _ hmA]
    have hBias := (good_fty T).bias_pos
    have hh := hlog m hm hmK
    omega
  let s := r.signbit && !a.signbit
  have htEq : t = Fl.roundRat m T.fmt.den s := by
    simpa only [ite_true, Int.neg_one_mul, ← Int.sub_eq_add_neg] using fmaAddSubRoundKeys true r a hr ha
  have htf : (Fl.roundRat m T.fmt.den s : FV T).isfinite = true := by
    cases T
    · exact roundRat_finite_of_exponent .f16 m _ s (Fmt.den_pos _) he
    · exact roundRat_finite_of_exponent .f32 m _ s (Fmt.den_pos _) he
    · exact roundRat_finite_of_exponent .f64 m _ s (Fmt.den_pos _) he
  have h₂ := herr m s hm hmK htf
  rw [← htEq] at htf h₂
  exact ⟨htf, h₁, h₂⟩

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallOfDominantAddend {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hz₀ : z.iszero = false) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → a.expField ≤ b.expField+W.fmt.sb+2 → b.expField ≤ a.expField+W.fmt.sb+2 →
    3*a.key.natAbs ≤ b.key.natAbs → 2^b.expField ≤ a.key.natAbs →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hab hba hdom hmin
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨_, hE⟩ := fmaSmallWidenExponentMargin hT z hz hz₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  have hord : (mul_float ((fmaConcreteSmallOps T).widen x) ((fmaConcreteSmallOps T).widen y)).key.natAbs <
      ((fmaConcreteSmallOps T).widen z).key.natAbs := by
    have hp := Nat.two_pow_pos ((fmaConcreteSmallOps T).widen z).expField
    omega
  obtain ⟨ht, h₁, h₂⟩ := fmaOrderedAddendRoundingErrors _ _ ha.1 hb.1 hE hord
    (Nat.le_trans hmin (Nat.le_of_lt hord)) hr
  have ha₀ : (mul_float ((fmaConcreteSmallOps T).widen x) ((fmaConcreteSmallOps T).widen y)).key ≠ 0 := by
    intro ha₀
    rw [ha₀, Int.natAbs_zero] at hmin
    exact (Nat.not_le_of_lt (Nat.two_pow_pos _)) hmin
  exact fmaSmallOfDominantAddendWithSmallErrors hT x y z hx hy hz hS ht hab hba ha₀ hdom
    (Nat.le_trans h₁ hmin) (Nat.le_trans h₂ hmin)

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
open JuliaLean.Proofs.base.math (mfHalfRepr mfDoubleRepr mfValueRepr mfKeySign mfRoundRatSignbit mfKeyNatAbs) in
open JuliaLean.Proofs.base.float in
theorem fmaSmallOfOrderedAddend {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hz₀ : z.iszero = false) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → a.expField ≤ b.expField+W.fmt.sb+2 → b.expField ≤ a.expField+W.fmt.sb+2 →
    (a.signbit = b.signbit ∨ 2*a.key.natAbs < b.key.natAbs) →
    a.key.natAbs < b.key.natAbs → 2^b.expField ≤ a.key.natAbs →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hab hba hcase hord hmin
  let W := smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let a := mul_float (ops.widen x) (ops.widen y)
  let b := ops.widen z
  let r := add_float a b
  let t := sub_float r a
  let n := a.key+b.key
  let m := r.key-a.key
  let G : Nat := 2^b.expField
  let cap : Nat := 2^W.fmt.sb*2^(W.fmt.emax-1)
  change a.signbit = b.signbit ∨ 2*a.key.natAbs < b.key.natAbs at hcase
  change a.key.natAbs < b.key.natAbs at hord
  change G ≤ a.key.natAbs at hmin
  have hGp : 0 < G := Nat.two_pow_pos _
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨hElo, hEhi⟩ := fmaSmallWidenExponentMargin hT z hz hz₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  obtain ⟨hn, hnCap, _⟩ := fmaSmallWideKeyBounds hT x y z hx hy hz hS
  change 2 ≤ b.expField at hElo
  change b.expField+2 < W.fmt.emax at hEhi
  change r.isfinite = true at hr
  change n ≠ 0 at hn
  obtain ⟨ht, h₁, h₂⟩ := fmaOrderedAddendRoundingErrors a b ha.1 hb.1 hEhi hord
    (Nat.le_trans hmin (Nat.le_of_lt hord)) hr
  change t.isfinite = true at ht
  change 2*(r.key-n).natAbs ≤ G at h₁
  change 2*(t.key-m).natAbs ≤ G at h₂
  have hrEq : r = Fl.roundRat n W.fmt.den (a.signbit && b.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false a b ha.1 hb.1
  have hrSign : r.signbit = b.signbit := by
    rw [hrEq]
    change (Fl.roundRat n (2^(W.fmt.bias+W.fmt.sb-1)) _ : FV W).signbit = b.signbit
    rw [mfRoundRatSignbit W n (W.fmt.bias+W.fmt.sb-1) _ hn]
    cases h : b.signbit
    · have hk := (mfKeySign b).2 h
      apply decide_eq_false
      dsimp only [n]
      omega
    · have hk := (mfKeySign b).1 h
      apply decide_eq_true
      dsimp only [n]
      omega
  have hNmag : n.natAbs = if a.signbit = b.signbit then a.key.natAbs+b.key.natAbs
      else b.key.natAbs-a.key.natAbs := by
    dsimp only [n]
    cases haS : a.signbit <;> cases hbS : b.signbit
    · have haK := (mfKeySign a).2 haS
      have hbK := (mfKeySign b).2 hbS
      simp only [ite_true]
      omega
    · have haK := (mfKeySign a).2 haS
      have hbK := (mfKeySign b).1 hbS
      simp only [Bool.false_eq_true, ite_false]
      omega
    · have haK := (mfKeySign a).1 haS
      have hbK := (mfKeySign b).2 hbS
      simp only [Bool.true_eq_false, ite_false]
      omega
    · have haK := (mfKeySign a).1 haS
      have hbK := (mfKeySign b).1 hbS
      simp only [ite_true]
      omega
  have hrProj (q : Nat) (hq : ∃ M, M < NextProofs.infMag W ∧ magKey W.fmt M = q) :
      (q ≤ n.natAbs → q ≤ r.key.natAbs) ∧ (n.natAbs ≤ q → r.key.natAbs ≤ q) := by
    have H := fmaRoundKeyProjection n (a.signbit && b.signbit) hnCap
      (show (Fl.roundRat n W.fmt.den (a.signbit && b.signbit) : FV W).isfinite = true from hrEq ▸ hr) q hq
    rw [← hrEq] at H
    exact H
  have hAr : a.key.natAbs ≤ r.key.natAbs := by
    apply (hrProj _ (mfValueRepr a ha.1)).1
    rw [hNmag]
    split
    · omega
    · have H := hcase.resolve_left ‹a.signbit ≠ b.signbit›
      omega
  by_cases hexact : a.signbit = b.signbit ∧ r.key.natAbs ≤ 2*a.key.natAbs
  · have har : a.key.natAbs ≤ 2*r.key.natAbs := by omega
    exact fmaSmallOfCloseExponents hT x y z hx hy hz hS (hrSign.trans hexact.1.symm)
      har hexact.2 hab hba
  have htEq : t = Fl.roundRat m W.fmt.den (r.signbit && !a.signbit) := by
    simpa only [ite_true, Int.neg_one_mul, ← Int.sub_eq_add_neg] using fmaAddSubRoundKeys true r a hr ha.1
  have htFinite : (Fl.roundRat m W.fmt.den (r.signbit && !a.signbit) : FV W).isfinite = true := htEq ▸ ht
  have hMmag : m.natAbs = if a.signbit = b.signbit then r.key.natAbs-a.key.natAbs
      else r.key.natAbs+a.key.natAbs := by
    dsimp only [m]
    cases haS : a.signbit <;> cases hbS : b.signbit
    · have haK := (mfKeySign a).2 haS
      have hrK := (mfKeySign r).2 (hrSign.trans hbS)
      simp only [ite_true]
      omega
    · have haK := (mfKeySign a).2 haS
      have hrK := (mfKeySign r).1 (hrSign.trans hbS)
      simp only [Bool.false_eq_true, ite_false]
      omega
    · have haK := (mfKeySign a).1 haS
      have hrK := (mfKeySign r).2 (hrSign.trans hbS)
      simp only [Bool.true_eq_false, ite_false]
      omega
    · have haK := (mfKeySign a).1 haS
      have hrK := (mfKeySign r).1 (hrSign.trans hbS)
      simp only [ite_true]
      omega
  have hbMax : 2*b.key.natAbs < cap := by
    have H := magKey_lt W.fmt b.magnitude
    rw [← mfKeyNatAbs, ← Fl.expField_eq] at H
    have H₂ := Nat.mul_lt_mul_of_pos_left H (by decide : 0 < (2 : Nat))
    apply Nat.lt_of_lt_of_le H₂
    change 2*(2^W.fmt.sb*2^b.expField) ≤ 2^W.fmt.sb*2^(W.fmt.emax-1)
    rw [← Nat.mul_assoc, ← Nat.pow_succ', ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmCap : m.natAbs < cap := by
    have H := Int.natAbs_add_le b.key (r.key-n)
    rw [show b.key+(r.key-n) = m by dsimp only [m,n]; omega] at H
    omega
  have htProj (q : Nat) (hq : ∃ M, M < NextProofs.infMag W ∧ magKey W.fmt M = q) :
      (q ≤ m.natAbs → q ≤ t.key.natAbs) ∧ (m.natAbs ≤ q → t.key.natAbs ≤ q) := by
    have H := fmaRoundKeyProjection m (r.signbit && !a.signbit) hmCap htFinite q hq
    rw [← htEq] at H
    exact H
  have hRrepr := mfValueRepr r hr
  have hBalance : r.key.natAbs ≤ 2*t.key.natAbs ∧ t.key.natAbs ≤ 2*r.key.natAbs := by
    by_cases hs : a.signbit = b.signbit
    · have hrB := (hrProj _ (mfValueRepr b hb.1)).1 (by rw [hNmag, if_pos hs]; omega)
      have hrLarge : 2^(W.fmt.sb+1) ≤ r.key.natAbs := by
        apply Nat.le_trans _ hrB
        have hB := magKey_ge W.fmt b.magnitude (by rw [← Fl.expField_eq]; omega)
        rw [← mfKeyNatAbs, ← Fl.expField_eq] at hB
        rw [Nat.pow_add]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) hB
      obtain ⟨_, hhalf⟩ := mfHalfRepr W r.key.natAbs hRrepr hrLarge
      have h₂a : 2*a.key.natAbs < r.key.natAbs := Nat.lt_of_not_ge (fun H => hexact ⟨hs, H⟩)
      rw [if_pos hs] at hMmag
      have hl := (htProj _ hhalf).1 (by omega)
      have hu := (htProj _ hRrepr).2 (by omega)
      exact ⟨by omega, by omega⟩
    · have hrB := (hrProj _ (mfValueRepr b hb.1)).2 (by rw [hNmag, if_neg hs]; omega)
      have h2r : 2*r.key.natAbs < cap := by omega
      rw [if_neg hs] at hMmag
      have hl := (htProj _ hRrepr).1 (by omega)
      have hu := (htProj _ (mfDoubleRepr W _ hRrepr h2r)).2 (by omega)
      exact ⟨by omega, hu⟩
  obtain ⟨hrt, htR⟩ := hBalance
  have htNear : (t.key-b.key).natAbs ≤ G := by
    have H := Int.natAbs_add_le (t.key-m) (r.key-n)
    rw [show t.key-m+(r.key-n) = t.key-b.key by dsimp only [m,n]; omega] at H
    omega
  obtain ⟨htB, hBt, hts⟩ := fmaKeyDistance b t
  have hsBt := hts (by omega)
  have hsRt := hrSign.trans hsBt
  obtain ⟨_, hu⟩ := fmaBalancedSubKeys r t hr ht hsRt hrt htR
  let u := sub_float r t
  have huNear : (u.key-a.key).natAbs = (t.key-m).natAbs := by
    change ((sub_float r t).key-a.key).natAbs = _
    rw [hu, show r.key-t.key-a.key = -(t.key-m) by dsimp only [m]; omega, Int.natAbs_neg]
  obtain ⟨huA, hAu, hAus⟩ := fmaKeyDistance a u
  rw [huNear] at huA hAu hAus
  have haSign := hAus (by omega)
  have hBg : 2*G ≤ b.key.natAbs := by
    have hB := magKey_ge W.fmt b.magnitude (by rw [← Fl.expField_eq]; omega)
    rw [← mfKeyNatAbs, ← Fl.expField_eq] at hB
    have hW : 4 ≤ 2^W.fmt.sb := by cases W <;> decide
    have hG : G = 2^(b.expField-1)*2 := by
      dsimp only [G]
      rw [← Nat.pow_succ, show (b.expField-1).succ = b.expField by omega]
    rw [hG, Nat.mul_comm _ 2, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hB
  have hb₂ : b.key.natAbs ≤ 2*t.key.natAbs := by omega
  have ht₂ : t.key.natAbs ≤ 2*b.key.natAbs := by omega
  have ha₂ : a.key.natAbs ≤ 2*u.key.natAbs := by omega
  have hu₂ : u.key.natAbs ≤ 2*a.key.natAbs := by omega
  exact fmaSmallOfBalancedTrailingSubs hT x y z hx hy hz hS ht hab hba hsRt hrt htR
    hsBt hb₂ ht₂ haSign ha₂ hu₂

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallOfSameSignAddend {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hz₀ : z.iszero = false) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → a.expField ≤ b.expField+W.fmt.sb+2 → b.expField ≤ a.expField+W.fmt.sb+2 →
    a.signbit = b.signbit → a.key.natAbs < b.key.natAbs → 2^b.expField ≤ a.key.natAbs →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hab hba hs hord hmin
  exact fmaSmallOfOrderedAddend hT x y z hx hy hz hz₀ hS hab hba (Or.inl hs) hord hmin

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Proofs.base.float in
theorem fmaSmallOfProductBelowAddendGrid {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hz₀ : z.iszero = false) :
    let W := smallWidenedType T
    let ops := fmaConcreteSmallOps T
    let a := mul_float (ops.widen x) (ops.widen y)
    let b := ops.widen z
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 → a.expField ≤ b.expField+W.fmt.sb+2 → b.expField ≤ a.expField+W.fmt.sb+2 →
    a.key.natAbs < 2^b.expField →
    fmaEmulatedSmall hT ops x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS hab hba hsmall
  let W := smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let a := mul_float (ops.widen x) (ops.widen y)
  let b := ops.widen z
  let r := add_float a b
  let t := sub_float r a
  let u := sub_float r t
  let m := r.key-a.key
  let n := a.key+b.key
  let G : Nat := 2^b.expField
  let cap : Nat := 2^W.fmt.sb*2^(W.fmt.emax-1)
  change a.key.natAbs < G at hsmall
  obtain ⟨ha, hb⟩ := fmaSmallWideOperands T hT x y z hx hy hz
  obtain ⟨hElo, hEhi⟩ := fmaSmallWidenExponentMargin hT z hz hz₀
  change 2 ≤ b.expField at hElo
  change b.expField+2 < W.fmt.emax at hEhi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _, _⟩ := fmaSmallWideSumBinade hT x y z hx hy hz hS
  change r.isfinite = true at hr
  have hG : 0 < G := Nat.two_pow_pos _
  have hBg : 8*G ≤ b.key.natAbs := by
    have H := magKey_ge W.fmt b.magnitude (by rw [← Fl.expField_eq]; omega)
    rw [← mfKeyNatAbs, ← Fl.expField_eq] at H
    have hp : 16 ≤ 2^W.fmt.sb := by cases W <;> decide
    have hstep : G = 2^(b.expField-1)*2 := by
      dsimp only [G]
      rw [← Nat.pow_succ, show (b.expField-1).succ = b.expField by omega]
    rw [hstep, Nat.mul_comm _ 2, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) H
  have hbMax : 2*b.key.natAbs < cap := by
    have H := magKey_lt W.fmt b.magnitude
    rw [← mfKeyNatAbs, ← Fl.expField_eq] at H
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left H (by decide : 0 < (2 : Nat)))
    change 2*(2^W.fmt.sb*2^b.expField) ≤ 2^W.fmt.sb*2^(W.fmt.emax-1)
    rw [← Nat.mul_assoc, ← Nat.pow_succ', ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hord : a.key.natAbs < b.key.natAbs := by omega
  have hGrid : G ≤ b.key.natAbs := by omega
  obtain ⟨ht, h₁, h₂⟩ := fmaOrderedAddendRoundingErrors a b ha.1 hb.1 hEhi hord hGrid hr
  change t.isfinite = true at ht
  change 2*(r.key-n).natAbs ≤ G at h₁
  change 2*(t.key-m).natAbs ≤ G at h₂
  have hR := Int.natAbs_add_le (r.key-n) a.key
  rw [show r.key-n+a.key = r.key-b.key by dsimp only [n]; omega] at hR
  have htNear := Int.natAbs_add_le (t.key-m) (r.key-n)
  rw [show t.key-m+(r.key-n) = t.key-b.key by dsimp only [m,n]; omega] at htNear
  obtain ⟨hrB, hbR, hrSign⟩ := fmaKeyDistance b r
  obtain ⟨htB, hbT, htSign⟩ := fmaKeyDistance b t
  have hbt := htSign (by omega)
  have hrt := (hrSign (by omega)).symm.trans hbt
  have hr₂ : r.key.natAbs ≤ 2*t.key.natAbs := by omega
  have ht₂ : t.key.natAbs ≤ 2*r.key.natAbs := by omega
  have hb₂ : b.key.natAbs ≤ 2*t.key.natAbs := by omega
  have ht₃ : t.key.natAbs ≤ 2*b.key.natAbs := by omega
  obtain ⟨_, hku⟩ := fmaBalancedSubKeys r t hr ht hrt hr₂ ht₂
  have hM := Int.natAbs_add_le b.key (r.key-n)
  rw [show b.key+(r.key-n) = m by dsimp only [m,n]; omega] at hM
  have hm : m ≠ 0 := by
    intro hm
    have H : m-b.key = r.key-n := by dsimp only [m,n]; omega
    rw [← H, hm, Int.zero_sub, Int.natAbs_neg] at h₁
    omega
  have hmCap : m.natAbs < cap := by omega
  have heCap : (m-t.key).natAbs < cap := by
    rw [← Int.natAbs_neg (t.key-m), Int.neg_sub] at h₂
    omega
  have hwRep := fmaRoundedSubErrorRepr r a hr ha.1 hm ht hmCap heCap
  have hwKey : (a.key-u.key).natAbs = (m-t.key).natAbs := by
    change (a.key-(sub_float r t).key).natAbs = _
    rw [hku, show a.key-(r.key-t.key) = -(m-t.key) by dsimp only [m]; omega, Int.natAbs_neg]
  change ∃ M, M < NextProofs.infMag W ∧ magKey W.fmt M = (m-t.key).natAbs at hwRep
  rw [← hwKey] at hwRep
  obtain ⟨hn, hnCap, hnErr⟩ := fmaSmallWideKeyBounds hT x y z hx hy hz hS
  obtain ⟨hg, hgrid⟩ := fmaAddGridFromNearExponents a b hab hba
  obtain ⟨he, hek⟩ := fmaTwoSumKeyOfTrailingRepr a b _ ha.1 hb.1 hr ht
    hrt hr₂ ht₂ hbt hb₂ ht₃ hwRep hn hg hgrid hnCap hnErr
  exact fmaSmallOfTwoSumKeys hT x y z hx hy hz hS he hek

open JuliaLean.base.floatfuncs (fmaEmulatedSmall smallWidenedType) in
theorem fmaSmallOfNonzeroFinite {T : FTy} (hT : T = .f16 ∨ T = .f32)
    (x y z : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
    (hx₀ : x.iszero = false) (hy₀ : y.iszero = false) (hz₀ : z.iszero = false) :
    let S := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
      z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
    let D := x.toRat.2*y.toRat.2*z.toRat.2
    S ≠ 0 →
    fmaEmulatedSmall hT (fmaConcreteSmallOps T) x y z = Fl.roundRat S D false := by
  dsimp only
  intro hS
  let W := smallWidenedType T
  let ops := fmaConcreteSmallOps T
  let a := mul_float (ops.widen x) (ops.widen y)
  let b := ops.widen z
  by_cases hab : b.expField+W.fmt.sb+3 ≤ a.expField
  · exact fmaSmallOfSeparatedExponents hT x y z hx hy hz hx₀ hy₀ hz₀ hS (Or.inl hab)
  by_cases hba : a.expField+W.fmt.sb+3 ≤ b.expField
  · exact fmaSmallOfSeparatedExponents hT x y z hx hy hz hx₀ hy₀ hz₀ hS (Or.inr hba)
  have hab' : a.expField ≤ b.expField+W.fmt.sb+2 := by omega
  have hba' : b.expField ≤ a.expField+W.fmt.sb+2 := by omega
  by_cases hprod : b.key.natAbs ≤ a.key.natAbs
  · exact fmaSmallOfOrderedProduct hT x y z hx hy hz hS hprod hab' hba'
  by_cases hsmall : a.key.natAbs < 2^b.expField
  · exact fmaSmallOfProductBelowAddendGrid hT x y z hx hy hz hz₀ hS hab' hba' hsmall
  by_cases hcase : a.signbit = b.signbit ∨ 2*a.key.natAbs < b.key.natAbs
  · exact fmaSmallOfOrderedAddend hT x y z hx hy hz hz₀ hS hab' hba' hcase
      (Nat.lt_of_not_ge hprod) (Nat.le_of_not_gt hsmall)
  have hsign : a.signbit ≠ b.signbit := fun h => hcase (Or.inl h)
  have hb : b.key.natAbs ≤ 2*a.key.natAbs := Nat.le_of_not_gt (fun h => hcase (Or.inr h))
  have ha : a.key.natAbs ≤ 2*b.key.natAbs := by omega
  exact fmaSmallOfBalancedCancellation hT x y z hx hy hz hx₀ hy₀ hz₀ hS hsign ha hb

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fmaEmulatedFinish fma_correction) in
theorem fmaFinishExactHead (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hh₀ : h.key ≠ 0) (hc₀ : c.key ≠ 0) :
    let r := add_float h c
    r.isfinite = true → r.key = h.key+c.key →
    fmaEmulatedFinish (fma64Ops m) h l c = add_float r l := by
  dsimp only
  intro hr hk
  let ops := fma64Ops m
  let r := add_float h c
  have he₁ : ops.add (ops.sub h r) c = Fl.zero false :=
    fmaExactHeadError h c r hh hc hr hc₀ hk
  have he₂ : ops.add (ops.sub c r) h = Fl.zero false :=
    fmaExactHeadError c h r hc hh hr hh₀ (hk.trans (Int.add_comm _ _))
  by_cases hL : l.iszero = true
  · let s := l.signbit
    have hls : l = Fl.zero s := fmaZeroRepr .f64 l hL
    change ops.add r (fma_correction ops h l c r) = ops.add r l
    rw [hls]
    have hcorr : fma_correction ops h (Fl.zero s) c r = Fl.zero false := by
      unfold fma_correction
      simp only [he₁, he₂, ite_self]
      have hs : ops.add (Fl.zero false) (Fl.zero s) = Fl.zero false := by
        change add_float (Fl.zero false : FV .f64) (Fl.zero s) = Fl.zero false
        cases hsign : s <;> decide
      have hd (a b : Bool) : ops.sub (Fl.zero a) (Fl.zero b) = Fl.zero (a && !b) := by
        change sub_float (Fl.zero a : FV .f64) (Fl.zero b) = _
        simpa only [sub_float, jlSubFloat, approxFinish] using fmaSubZeros .f64 a b
      have ht₁ : ops.add (ops.sub (Fl.zero false) (Fl.zero false)) (Fl.zero s) = Fl.zero false := by
        simpa only [hd, Bool.false_and] using hs
      have ht₂ : ops.add (ops.sub (Fl.zero s) (Fl.zero false)) (Fl.zero false) = Fl.zero false := by
        rw [hd]
        change add_float (Fl.zero (s && !false) : FV .f64) (Fl.zero false) = Fl.zero false
        cases hsign : s <;> decide
      have hz : ops.iszero (Fl.zero false) = true := fmaSourceZero .f64 false
      simp only [hs, ht₁, ht₂, ite_self, hz, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [hcorr]
    by_cases hR : r.iszero = true
    · have hkey : r.key = 0 := by
        have hm : r.magnitude = 0 := beq_iff_eq.mp hR
        simp [Fl.key, hm, JuliaLean.Proofs.base.float.magKey_zero]
      have hsum : h.key+c.key = 0 := hk.symm.trans hkey
      have hr₀ : r = Fl.zero false := fmaAddOfCancelKeys h c hh hc hc₀ hsum
      rw [hr₀]
      change add_float (Fl.zero false : FV .f64) (Fl.zero false) =
        add_float (Fl.zero false : FV .f64) (Fl.zero s)
      cases hsign : s <;> decide
    · have hR₀ : r.iszero = false := Bool.eq_false_iff.mpr hR
      have hzero (b : Bool) : ops.add r (Fl.zero b) = r := by
        change add_float r (Fl.zero b) = _
        simpa only [add_float, jlAddFloat, approxFinish] using (fmaSmallAddZeroValue .f64 r b hr hR₀).2
      rw [hzero false, hzero s]
  have hl₀ : l.iszero = false := Bool.eq_false_iff.mpr hL
  have hs : ops.add (Fl.zero false) l = l := by
    change add_float (Fl.zero false) l = _
    simpa only [add_float, jlAddFloat, approxFinish] using (fmaSmallAddZeroValue .f64 l false hl hl₀).1
  have hz : ops.sub l l = Fl.zero false := by
    change sub_float l l = _
    simpa only [sub_float, jlSubFloat, approxFinish] using fmaSubSelf .f64 l hl
  have hn : ops.iszero (Fl.zero false) = true := fmaSourceZero .f64 false
  have h₀ : ops.add (ops.sub (Fl.zero false) l) l = Fl.zero false := by
    have hfin : (Fl.zero false : FV .f64).isfinite = true := (fmaZeroParts .f64 false).2.2.1
    have hkey : (Fl.zero false : FV .f64).key = 0 := by decide
    have hln : l.key ≠ 0 := fun h => by
      have hm := JuliaLean.Proofs.base.math.mfMagZeroOfKey l h
      simp only [Fl.iszero, hm, beq_self_eq_true] at hl₀
      cases hl₀
    exact fmaExactHeadError (Fl.zero false) l l hfin hl hl hln (by rw [hkey, Int.zero_add])
  have h₁ : ops.add (ops.sub l l) (Fl.zero false) = Fl.zero false := by
    rw [hz]
    change add_float (Fl.zero false : FV .f64) (Fl.zero false) = Fl.zero false
    decide
  change ops.add r (fma_correction ops h l c r) = ops.add r l
  unfold fma_correction
  simp only [he₁, he₂, ite_self, hs, h₀, h₁, hn, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, ite_false]

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fmaEmulatedFinish fma_correction) in
open JuliaLean.Proofs.base.math (mfKeySign) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
theorem fmaFinishOfExactCorrection (m : Machine) (h l c : FV .f64) (hl : l.isfinite = true)
    (hl₀ : l.key ≠ 0) :
    let ops := fma64Ops m
    let r := add_float h c
    let e := if ops.isless (ops.abs c) (ops.abs h) then
      add_float (sub_float h r) c else add_float (sub_float c r) h
    let s := add_float e l
    r.isfinite = true → r.key ≠ 0 → e.isfinite = true → e.key ≠ 0 →
    e.key = h.key+c.key-r.key → s.isfinite = true → s.key = e.key+l.key →
    fmaEmulatedFinish ops h l c = Fl.roundRat (h.key+l.key+c.key) FTy.f64.fmt.den false := by
  dsimp only
  intro hr hr₀ he he₀ hek hs hsk
  let ops := fma64Ops m
  let r := add_float h c
  let e := if ops.isless (ops.abs c) (ops.abs h) then
    add_float (sub_float h r) c else add_float (sub_float c r) h
  let s := add_float e l
  have h₁ : ops.add (ops.sub e s) l = Fl.zero false := fmaExactHeadError e l s he hl hs hl₀ hsk
  have h₂ : ops.add (ops.sub l s) e = Fl.zero false :=
    fmaExactHeadError l e s hl he hs he₀ (hsk.trans (Int.add_comm _ _))
  have hz : ops.iszero (Fl.zero false) = true := fmaSourceZero .f64 false
  have hc : fma_correction ops h l c r = s := by
    unfold fma_correction
    change (if !ops.iszero (if ops.isless (ops.abs l) (ops.abs e) then ops.add (ops.sub e s) l
        else ops.add (ops.sub l s) e) && decide ((ops.bits s).val % 2 = 0)
      then _ else s) = s
    simp only [h₁, h₂, ite_self, hz, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
  change ops.add r (fma_correction ops h l c r) = _
  rw [hc]
  change add_float r s = _
  have ha : add_float r s = Fl.roundRat (r.key+s.key) FTy.f64.fmt.den (r.signbit && s.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false r s hr hs
  rw [ha]
  have hk : r.key+s.key = h.key+l.key+c.key := by
    change s.key = e.key+l.key at hsk
    change e.key = h.key+c.key-r.key at hek
    omega
  by_cases hn : r.key+s.key = 0
  · have hs₀ : (r.signbit && s.signbit) = false := by
      cases hR : r.signbit <;> cases hS : s.signbit <;> try rfl
      have hp := (mfKeySign r).1 hR
      have hq := (mfKeySign s).1 hS
      change r.key ≠ 0 at hr₀
      omega
    rw [hs₀, hk]
  · rw [floatCheckFlRoundRatZeroSign _ _ _ _ false hn, hk]

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fmaEmulatedFinish fma_correction) in
open JuliaLean.Proofs.base.math (mfMagZeroOfKey) in
theorem fmaFinishZeroAddend (m : Machine) (h l : FV .f64) (z : Bool)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hn : h.iszero = false) :
    fmaEmulatedFinish (fma64Ops m) h l (Fl.zero z) = add_float h l := by
  let ops := fma64Ops m
  have addLeft (a : FV .f64) (s : Bool) (hf : a.isfinite = true) (hz : a.iszero = false) :
      ops.add (Fl.zero s) a = a := by
    change add_float (Fl.zero s) a = _
    simpa only [add_float, jlAddFloat, approxFinish] using (fmaSmallAddZeroValue .f64 a s hf hz).1
  have addRight (a : FV .f64) (s : Bool) (hf : a.isfinite = true) (hz : a.iszero = false) :
      ops.add a (Fl.zero s) = a := by
    change add_float a (Fl.zero s) = _
    simpa only [add_float, jlAddFloat, approxFinish] using (fmaSmallAddZeroValue .f64 a s hf hz).2
  have subSelf (a : FV .f64) (hf : a.isfinite = true) : ops.sub a a = Fl.zero false := by
    change sub_float a a = _
    simpa only [sub_float, jlSubFloat, approxFinish] using fmaSubSelf .f64 a hf
  have addZeros (a b : Bool) : ops.add (Fl.zero a) (Fl.zero b) = Fl.zero (a && b) := by
    change add_float (Fl.zero a : FV .f64) (Fl.zero b) = _
    simpa only [add_float, jlAddFloat, approxFinish] using fmaAddZeros .f64 a b
  have subZeros (a b : Bool) : ops.sub (Fl.zero a) (Fl.zero b) = Fl.zero (a && !b) := by
    change sub_float (Fl.zero a : FV .f64) (Fl.zero b) = _
    simpa only [sub_float, jlSubFloat, approxFinish] using fmaSubZeros .f64 a b
  have zeroKey (a : Bool) : (Fl.zero a : FV .f64).key.natAbs = 0 := by cases a <;> decide
  have keyPos (a : FV .f64) (hz : a.iszero = false) : 0 < a.key.natAbs := by
    apply Nat.pos_of_ne_zero
    intro hk
    have hm := mfMagZeroOfKey a (by omega)
    simp only [Fl.iszero, hm, beq_self_eq_true] at hz
    cases hz
  have absZeroLess (a : FV .f64) (s : Bool) (hf : a.isfinite = true) (hz : a.iszero = false) :
      ops.isless (ops.abs (Fl.zero s)) (ops.abs a) = true := by
    change (fma64Ops m).isless ((fma64Ops m).abs (Fl.zero s)) ((fma64Ops m).abs a) = true
    rw [fmaAbsLessKey m _ _ (fmaZeroParts .f64 s).2.2.1 hf, zeroKey, decide_eq_true (keyPos a hz)]
  have hi : ops.add h (Fl.zero z) = h := addRight h z hh hn
  have he : ops.add (ops.sub h h) (Fl.zero z) = Fl.zero false := by
    rw [subSelf h hh, addZeros]
    rfl
  have h0 : ops.iszero (Fl.zero false) = true := fmaSourceZero .f64 false
  have hc : fma_correction ops h l (Fl.zero z) h =
      if l.iszero then Fl.zero false else l := by
    unfold fma_correction
    simp only [absZeroLess h z hh hn, ite_true, he]
    cases hz : l.iszero
    · have horder : ops.isless (ops.abs l) (ops.abs (Fl.zero false)) = false := by
        change (fma64Ops m).isless ((fma64Ops m).abs l) ((fma64Ops m).abs (Fl.zero false)) = false
        rw [fmaAbsLessKey m _ _ hl (fmaZeroParts .f64 false).2.2.1, zeroKey]
        simp only [Nat.not_lt_zero, decide_false]
      simp only [addLeft l false hl hz, horder, Bool.false_eq_true, ite_false, subSelf l hl,
        addZeros, h0, Bool.not_true, Bool.false_and, hz]
    · rw [fmaZeroRepr .f64 l hz]
      have hzcmp : ops.isless (ops.abs (Fl.zero l.signbit)) (ops.abs (Fl.zero false)) = false := by
        change (fma64Ops m).isless ((fma64Ops m).abs (Fl.zero l.signbit))
          ((fma64Ops m).abs (Fl.zero false)) = false
        rw [fmaAbsLessKey m _ _ (fmaZeroParts .f64 _).2.2.1 (fmaZeroParts .f64 _).2.2.1, zeroKey, zeroKey]
        decide
      have hz' := (fmaZeroParts .f64 l.signbit).2.2.2.1
      simp only [addZeros, hzcmp, subZeros, Bool.false_eq_true, ite_false, hz', ite_true]
      simp only [Bool.false_and, Bool.and_false, h0, Bool.not_true, Bool.false_eq_true, ite_false]
  change ops.add (ops.add h (Fl.zero z)) (fma_correction ops h l (Fl.zero z) (ops.add h (Fl.zero z))) =
    ops.add h l
  rw [hi, hc]
  cases hz : l.iszero
  · simp only [Bool.false_eq_true, ite_false]
  · rw [fmaZeroRepr .f64 l hz]
    simp only [(fmaZeroParts .f64 _).2.2.2.1, ite_true,
      addRight h false hh hn, addRight h l.signbit hh hn]

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (two_mul_Float64 fma_emulated_Float64 fmaEmulatedFinish) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
theorem fmaFloat64ZeroAddendWhenScaleTestsPass (m : Machine) (x y : FV .f64) (z : Bool)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hp : (mul_float x y).isfinite = true) (hp₀ : (mul_float x y).iszero = false)
    (hx₀ : x.key ≠ 0) (hy₀ : y.key ≠ 0) :
    let ops := fma64Ops m
    ops.isless (ops.abs x) ops.pow2_neg969 = false →
    ops.isless (ops.abs y) ops.pow2_neg969 = false →
    ops.isless (ops.abs (mul_float x y))
      (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false →
    fma_emulated_Float64 ops x y (Fl.zero z) = mul_float x y := by
  dsimp only
  intro hX hY hP
  let ops := fma64Ops m
  let pair := two_mul_Float64 ops x y
  change ops.isless (ops.abs x) ops.pow2_neg969 = false at hX
  change ops.isless (ops.abs y) ops.pow2_neg969 = false at hY
  change ops.isless (ops.abs (mul_float x y))
    (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false at hP
  have hi : pair.1 = mul_float x y := fmaTwoMulHigh ops x y
  obtain ⟨hf, hl, hk⟩ := fmaTwoMulWhenScaleTestsPass m x y hw hx hy hp hX hY hP
  change pair.1.isfinite = true at hf
  change pair.2.isfinite = true at hl
  change (pair.1.key+pair.2.key)*((2^1074 : Nat) : Int) = x.key*y.key at hk
  have hnon : pair.1.iszero = false := hi ▸ hp₀
  have hsum : ops.add pair.1 (Fl.zero z) = pair.1 := by
    change add_float pair.1 (Fl.zero z) = _
    simpa only [add_float, jlAddFloat, approxFinish] using
      (fmaSmallAddZeroValue .f64 pair.1 z hf hnon).2
  have hfin : ops.isfinite (ops.add pair.1 (Fl.zero z)) = true := by
    rw [hsum]
    exact (approxFinite pair.1).trans hf
  have hcut : ops.isless (ops.abs pair.1) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false := by
    rw [hi]
    exact hP
  have hr : fma_emulated_Float64 ops x y (Fl.zero z) =
      fmaEmulatedFinish ops pair.1 pair.2 (Fl.zero z) := by
    unfold fma_emulated_Float64
    change (if !ops.isfinite (ops.add pair.1 (Fl.zero z)) ||
      ops.isless (ops.abs pair.1) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) ||
      ops.isless (ops.abs x) ops.pow2_neg969 ||
      ops.isless (ops.abs y) ops.pow2_neg969 then _ else _) = _
    simp only [hfin, hcut, hX, hY, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false] <;> rfl
  rw [hr, fmaFinishZeroAddend m _ _ z hf hl hnon, fmaMulRoundKeys x y hx hy, ← hk]
  have hA := fmaAddSubRoundKeys false pair.1 pair.2 hf hl
  simp only [Bool.false_eq_true, ite_false, Int.one_mul] at hA
  rw [hA]
  have hK : pair.1.key+pair.2.key ≠ 0 := by
    intro h0
    exact Int.mul_ne_zero hx₀ hy₀ (by rw [h0, Int.zero_mul] at hk; exact hk.symm)
  rw [floatCheckFlRoundRatZeroSign _ _ _ _ (x.signbit != y.signbit) hK]
  exact (roundRat_common_factor _ (2^1074) (2^1074) _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)).symm

open JuliaLean.Proofs.base.float (good_fty) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
private theorem fmaRoundProductSumKeys (T : FTy) (x y z : FV T) (s : Bool)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true) :
    (Fl.roundRat (x.key*y.key + z.key*(T.fmt.den : Int)) (T.fmt.den*T.fmt.den) s : FV T) =
      Fl.roundRat (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
        z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)) (x.toRat.2*y.toRat.2*z.toRat.2) s := by
  let F := T.fmt.den
  let D := x.toRat.2*y.toRat.2*z.toRat.2
  let N := x.toRat.1*y.toRat.1*(z.toRat.2 : Int) + z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)
  let K := x.key*y.key + z.key*(F : Int)
  have hF : 0 < F := Nat.two_pow_pos _
  obtain ⟨hX, hkX⟩ := Fl.toRat_key (good_fty T) x hx
  obtain ⟨hY, hkY⟩ := Fl.toRat_key (good_fty T) y hy
  obtain ⟨hZ, hkZ⟩ := Fl.toRat_key (good_fty T) z hz
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hX hY) hZ
  have hK : K*(D : Int) = N*((F*F : Nat) : Int) := by
    dsimp only [K, N, D]
    simp only [Int.natCast_mul, Int.add_mul]
    calc
      _ = (x.key*(x.toRat.2 : Int))*(y.key*(y.toRat.2 : Int))*(z.toRat.2 : Int) +
          (z.key*(z.toRat.2 : Int))*((x.toRat.2 : Int)*(y.toRat.2 : Int)*(F : Int)) := by
        congr 1 <;> ac_rfl
      _ = _ := by
        change x.toRat.1*(F : Int) = x.key*(x.toRat.2 : Int) at hkX
        change y.toRat.1*(F : Int) = y.key*(y.toRat.2 : Int) at hkY
        change z.toRat.1*(F : Int) = z.key*(z.toRat.2 : Int) at hkZ
        rw [← hkX, ← hkY, ← hkZ]
        congr 1 <;> ac_rfl
  change (Fl.roundRat K (F*F) s : FV T) = Fl.roundRat N D s
  calc
    _ = Fl.roundRat (K*(D : Int)) ((F*F)*D) s :=
      (roundRat_common_factor K _ _ s (Nat.mul_pos hF hF) hD).symm
    _ = Fl.roundRat (N*((F*F : Nat) : Int)) (D*(F*F)) s := by rw [hK, Nat.mul_comm (F*F) D]
    _ = _ := roundRat_common_factor N _ _ s hD (Nat.mul_pos hF hF)

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma ldexp64) in
open JuliaLean.base.int (and_int or_int not_int) in
open JuliaLean.base.floatfuncs (two_mul_Float64) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
theorem fmaFloat64ExactNormalizedSum (m : Machine) (x y z : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx₀ : x.magnitude ≠ 0) (hy₀ : y.magnitude ≠ 0) :
    let ops := fma64Ops m
    let norm := fun a =>
      let b := if ops.issubnormal a then ops.mul a ops.pow2_52 else a
      ops.fromBits (or_int (and_int (ops.bits b) (not_int ops.exponentMask)) ops.exponentOne)
    let p := two_mul_Float64 ops (norm x) (norm y)
    let e := JuliaLean.base.math.exponentFiniteNonzero x + JuliaLean.base.math.exponentFiniteNonzero y
    let c := ldexp64 m z (-e)
    let N := p.1.key+p.2.key+c.key
    c.isfinite = true → (ldexp64 m c e).key = z.key → (ldexp64 m c e).isfinite = true →
    (Fl.roundRat (N*((2^e.toNat : Nat) : Int)) (2^1074*2^(-e).toNat) false : FV .f64) =
      Fl.roundRat (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
        z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)) (x.toRat.2*y.toRat.2*z.toRat.2) false := by
  dsimp only
  intro hc hck hcf
  let ops := fma64Ops m
  let norm := fun a =>
    let b := if ops.issubnormal a then ops.mul a ops.pow2_52 else a
    ops.fromBits (or_int (and_int (ops.bits b) (not_int ops.exponentMask)) ops.exponentOne)
  let p := two_mul_Float64 ops (norm x) (norm y)
  let e := JuliaLean.base.math.exponentFiniteNonzero x + JuliaLean.base.math.exponentFiniteNonzero y
  let c := ldexp64 m z (-e)
  let F : Nat := 2^1074
  let A : Nat := 2^e.toNat
  let B : Nat := 2^(-e).toNat
  let N := p.1.key+p.2.key+c.key
  let K := x.key*y.key+z.key*(F : Int)
  obtain ⟨_, _, hp⟩ := fmaNormalizedProductScale m x y hw hx hy hx₀ hy₀
  change (p.1.key+p.2.key)*(F : Int)*(A : Int) = x.key*y.key*(B : Int) at hp
  have hC : c.key*(A : Int) = z.key*(B : Int) := fmaLdexp64RoundTripExactKeys m z e hz hc hck hcf
  have hKey : (N*(A : Int))*(F : Int) = K*(B : Int) := calc
    _ = (p.1.key+p.2.key)*(F : Int)*(A : Int) + (c.key*(A : Int))*(F : Int) := by
      dsimp only [N]
      rw [Int.add_mul, Int.add_mul]
      congr 1 <;> ac_rfl
    _ = _ := by
      rw [hp, hC]
      dsimp only [K]
      rw [Int.add_mul]
      congr 1 <;> ac_rfl
  change (Fl.roundRat (N*(A : Int)) (F*B) false : FV .f64) = _
  calc
    _ = Fl.roundRat (N*(A : Int)*(F : Int)) (F*B*F) false :=
      (roundRat_common_factor _ _ _ _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
        (Nat.two_pow_pos _)).symm
    _ = Fl.roundRat K (F*F) false := by
      rw [hKey, show F*B*F = F*F*B by ac_rfl]
      exact roundRat_common_factor _ _ _ _
        (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    _ = _ := fmaRoundProductSumKeys .f64 x y z false hx hy hz

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.int (add_int sub_int neg_int slt_int eq_int and_int or_int not_int lit) in
open JuliaLean.base.floatfuncs (two_mul_Float64 fma_emulated_Float64 fmaEmulatedFinish fma_correction copysign_Float64) in
private theorem fmaFloat64ScaledSource (m : Machine) (x y z : FV .f64) :
    let ops := fma64Ops m
    let p := two_mul_Float64 ops x y
    let bias := add_int (ops.exponent x) (ops.exponent y)
    let d := ops.ldexp z (neg_int bias)
    let c := if ops.equal (ops.ldexp d bias) z then d else copysign_Float64 ops.floatmin z
    let norm := fun a =>
      let b := if ops.issubnormal a then ops.mul a ops.pow2_52 else a
      ops.fromBits (or_int (and_int (ops.bits b) (not_int ops.exponentMask)) ops.exponentOne)
    let q := two_mul_Float64 ops (norm x) (norm y)
    let v := fmaEmulatedFinish ops q.1 q.2 c
    let r := ops.add q.1 c
    let s := fma_correction ops q.1 q.2 c r
    let lost := sub_int (sub_int (neg_int bias) (ops.exponent v)) (lit .i64 1022)
    let many := !eq_int lost (lit .i64 1)
    let odd := decide ((ops.bits v).val % 2 = 1)
    (!ops.isfinite (ops.add p.1 z) ||
      ops.isless (ops.abs p.1) (ops.nextfloat ops.pow2_neg969 (lit .i64 1)) ||
      ops.isless (ops.abs x) ops.pow2_neg969 ||
      ops.isless (ops.abs y) ops.pow2_neg969) = true →
    (ops.isfinite z && (ops.isfinite x && ops.isfinite y)) = true →
    (ops.iszero x || ops.iszero y) = false →
    ops.isfinite d = true →
    fma_emulated_Float64 ops x y z =
      if !ops.iszero v && slt_int (lit .i64 0) lost && ((many && !odd) || (!many && odd)) then
        ops.ldexp (ops.nextfloat v (ops.cmpZero (ops.add (ops.sub r v) s))) bias
      else ops.ldexp v bias := by
  dsimp only
  intro hscale hfin hz hd
  let ops := fma64Ops m
  let bias := add_int (ops.exponent x) (ops.exponent y)
  let d := ops.ldexp z (neg_int bias)
  unfold fma_emulated_Float64
  generalize hp : two_mul_Float64 ops x y = pair at hscale ⊢
  rcases pair with ⟨ph, pl⟩
  dsimp only [Id.run, Prod.fst, Prod.snd] at hscale ⊢
  rw [hscale, if_pos rfl, hfin]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hz, if_neg (by decide : ¬false = true)]
  change ops.isfinite (ops.ldexp z (neg_int bias)) = true at hd
  rw [hd, if_pos rfl]
  dsimp only [pure, Pure.pure]
  let norm := fun a =>
    let b := if ops.issubnormal a then ops.mul a ops.pow2_52 else a
    ops.fromBits (or_int (and_int (ops.bits b) (not_int ops.exponentMask)) ops.exponentOne)
  let q := two_mul_Float64 ops (norm x) (norm y)
  let addend := if ops.equal (ops.ldexp d bias) z then d else copysign_Float64 ops.floatmin z
  let v := fmaEmulatedFinish ops q.1 q.2 addend
  let r := ops.add q.1 addend
  let s := fma_correction ops q.1 q.2 addend r
  let lost := sub_int (sub_int (neg_int bias) (ops.exponent v)) (lit .i64 1022)
  let many := !eq_int lost (lit .i64 1)
  let odd := decide ((ops.bits v).val % 2 = 1)
  let adj := ops.ldexp (ops.nextfloat v (ops.cmpZero (ops.add (ops.sub r v) s))) bias
  let ret := ops.ldexp v bias
  let a := !ops.iszero v
  let b := slt_int (lit .i64 0) lost
  let c := (many && !odd) || (!many && odd)
  change (if a then if b then if c then adj else ret else ret else ret) =
    (if a && b && c then adj else ret)
  cases ha : a <;> cases hb : b <;>
    simp only [ha, hb, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.int (add_int neg_int lit) in
open JuliaLean.base.floatfuncs (two_mul_Float64 fma_emulated_Float64 fmaEmulatedFinish) in
private theorem fmaFloat64FallbackSource (m : Machine) (x y z : FV .f64) :
    let ops := fma64Ops m
    let p := two_mul_Float64 ops x y
    let bias := add_int (ops.exponent x) (ops.exponent y)
    (!ops.isfinite (ops.add p.1 z) ||
      ops.isless (ops.abs p.1) (ops.nextfloat ops.pow2_neg969 (lit .i64 1)) ||
      ops.isless (ops.abs x) ops.pow2_neg969 ||
      ops.isless (ops.abs y) ops.pow2_neg969) = true →
    (ops.isfinite z && (ops.isfinite x && ops.isfinite y)) = true →
    (ops.iszero x || ops.iszero y) = false →
    ops.isfinite (ops.ldexp z (neg_int bias)) = false → ops.isinf p.1 = false →
    fma_emulated_Float64 ops x y z = fmaEmulatedFinish ops p.1 p.2 z := by
  dsimp only
  intro hscale hfin hz hd hp
  let ops := fma64Ops m
  unfold fma_emulated_Float64
  generalize hpair : two_mul_Float64 ops x y = pair at hscale hp ⊢
  rcases pair with ⟨ph, pl⟩
  dsimp only [Id.run, Prod.fst, Prod.snd] at hscale hp ⊢
  rw [hscale, if_pos rfl, hfin]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hz, if_neg (by decide : ¬false = true), hd, if_neg (by decide : ¬false = true), hp] <;> rfl

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.int (neg_int sub_int lit) in
open JuliaLean.Proofs.base.int (lit_val sub_int_val) in
open JuliaLean.Proofs.base.math (mfWrap64) in
open JuliaLean.base.math (exponentFiniteNonzero) in
private theorem fmaFloat64BitsLostVal (m : Machine) (b : JInt .i64) (v : FV .f64)
    (hb : -2046 ≤ (neg_int b).val ∧ (neg_int b).val ≤ 2148)
    (hf : v.isfinite = true) (hn : v.magnitude ≠ 0) :
    (sub_int (sub_int (neg_int b) ((fma64Ops m).exponent v)) (lit .i64 1022)).val =
      (neg_int b).val - exponentFiniteNonzero v - 1022 := by
  have he := fmaExponentFloat64Bounds v hf hn
  dsimp only at he
  simp only [sub_int_val, lit_val]
  change wrapInt .i64
    (wrapInt .i64 ((neg_int b).val - wrapInt .i64 (exponentFiniteNonzero v)) -
      wrapInt .i64 1022) = _
  rw [mfWrap64 1022 (by decide) (by decide),
    mfWrap64 (exponentFiniteNonzero v) (by omega) (by omega),
    mfWrap64 ((neg_int b).val - exponentFiniteNonzero v) (by omega) (by omega),
    mfWrap64 ((neg_int b).val - exponentFiniteNonzero v - 1022) (by omega) (by omega)]

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.int (neg_int sub_int slt_int lit) in
open JuliaLean.Proofs.base.int (slt_int_eq) in
open JuliaLean.base.math (exponentFiniteNonzero) in
private theorem fmaFloat64BitsLost (m : Machine) (b : JInt .i64) (v : FV .f64)
    (hb : -2046 ≤ (neg_int b).val ∧ (neg_int b).val ≤ 2148)
    (hf : v.isfinite = true) (hn : v.magnitude ≠ 0) :
    slt_int (lit .i64 0) (sub_int (sub_int (neg_int b) ((fma64Ops m).exponent v))
      (lit .i64 1022)) = decide ((neg_int b).val - exponentFiniteNonzero v - 1022 > 0) := by
  rw [slt_int_eq rfl, fmaFloat64BitsLostVal m b v hb hf hn]
  rfl

open JuliaLean.Bindings.base.math (Machine fma64Ops ldexp64 cmpZero64) in
open JuliaLean.base.int (neg_int sub_int slt_int eq_int lit) in
open JuliaLean.Proofs.base.int (eq_int_eq slt_int_eq) in
open JuliaLean.Proofs.base.math (mfExponentLog mfKeyNatAbs) in
open JuliaLean.Proofs.base.float (magKey_zero iszero_float_eq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
private theorem fmaFloat64ScaledUnderflow (m : Machine) (bias : JInt .i64)
    (s : Bool) (n j lost : Nat) (t : FV .f64)
    (hn : 0 < n) (hlost : 0 < lost) (hj : j < 2046)
    (hle : n.log2 < 52+(j+lost))
    (hgrid : 2^52*2^j ≤ n)
    (hb : -2046 ≤ (neg_int bias).val ∧ (neg_int bias).val ≤ 2148)
    (hb' : (neg_int bias).val = (j+lost : Nat))
    (hBias : bias.val = -((j+lost : Nat) : Int)) :
    let ops := fma64Ops m
    let q := rq n (2^j)
    let v : FV .f64 := Fl.packRounded s q ((j : Int)-1074)
    let bitsLost := sub_int (sub_int (neg_int bias) (ops.exponent v)) (lit .i64 1022)
    let many := !eq_int bitsLost (lit .i64 1)
    let odd := decide ((ops.bits v).val % 2 = 1)
    2^52 ≤ q → q < 2^53 → (q+1 = 2^53 → j < 2045) →
    (cmpZero64 t).val = (if s then ((q*2^j : Nat) : Int)-(n : Int)
      else (n : Int)-((q*2^j : Nat) : Int)).sign →
    (if !ops.iszero v && slt_int (lit .i64 0) bitsLost && ((many && !odd) || (!many && odd)) then
      ops.ldexp (ops.nextfloat v (ops.cmpZero t)) bias else ops.ldexp v bias) =
      Fl.roundRat (signed s n) (2^(1074+(j+lost))) s := by
  dsimp only
  intro hlo hhi hcarry hcmp
  let ops := fma64Ops m
  let q := rq n (2^j)
  let v : FV .f64 := Fl.packRounded s q ((j : Int)-1074)
  let bitsLost := sub_int (sub_int (neg_int bias) (ops.exponent v)) (lit .i64 1022)
  let odd := decide ((ops.bits v).val % 2 = 1)
  change 2^52 ≤ q at hlo
  change q < 2^53 at hhi
  have hqlo : 2^FTy.f64.fmt.sb ≤ q := by change 2^52 ≤ q; omega
  have hqhi : q < 2^(FTy.f64.fmt.sb+1) := by change q < 2^53; omega
  have hv : v.isfinite = true := (fmaNormalPackedRat (g := FTy.f64.fmt) s q ((j : Int)-1074)
    hqlo hqhi (by change 0 < (j : Int)-1074+1023+52; omega)
    (by change (j : Int)-1074+1023+52 < 2047; omega)).1
  have hkey : v.key = signed s (q*2^j) :=
    fmaPackedKeyOnGrid .f64 s q j ⟨hqlo, Nat.le_of_lt hqhi⟩ hv
  have hpos : 0 < q*2^j := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hm : v.magnitude ≠ 0 := by
    intro h
    have H := congrArg Int.natAbs hkey
    rw [signed_natAbs, mfKeyNatAbs, h, magKey_zero] at H
    omega
  have hlog : (q*2^j).log2 = 52+j := by
    have hl := Nat.mul_le_mul_right (2^j) (show 2^52 ≤ q by omega)
    have hh := Nat.mul_lt_mul_of_pos_right (show q < 2^53 by omega) (Nat.two_pow_pos j)
    rw [← Nat.pow_add] at hl hh
    have hl' := (Nat.le_log2 (Nat.ne_of_gt hpos)).2 hl
    have hh' := (Nat.log2_lt (Nat.ne_of_gt hpos)).2 hh
    omega
  have hExp := mfExponentLog v hv hm
  rw [← mfKeyNatAbs, hkey, signed_natAbs, hlog] at hExp
  change JuliaLean.base.math.exponentFiniteNonzero v + 1023+52-1 = (↑(52+j) : Int) at hExp
  have hLost : bitsLost.val = lost := by
    change (sub_int (sub_int (neg_int bias) ((fma64Ops m).exponent v)) (lit .i64 1022)).val = lost
    rw [fmaFloat64BitsLostVal m bias v hb hv hm, hb']
    omega
  have hzero : ops.iszero v = false := by
    change iszero_float v = false
    rw [iszero_float_eq]
    exact beq_eq_false_iff_ne.mpr hm
  have hlt : slt_int (lit .i64 0) bitsLost = true := by
    rw [slt_int_eq rfl, hLost]
    exact decide_eq_true (show 0 < (lost : Int) by omega)
  have heq : eq_int bitsLost (lit .i64 1) = decide (lost = 1) := by
    rw [eq_int_eq, hLost]
    change decide ((lost : Int) = 1) = _
    simp only [show ((lost : Int) = 1) ↔ lost = 1 by omega]
  have hguard : (!ops.iszero v && slt_int (lit .i64 0) bitsLost &&
      ((!eq_int bitsLost (lit .i64 1) && !odd) || (eq_int bitsLost (lit .i64 1) && odd))) =
      (if lost = 1 then odd else !odd) := by
    rw [hzero, hlt, heq]
    by_cases h : lost = 1 <;> simp [h]
  change (if !ops.iszero v && slt_int (lit .i64 0) bitsLost &&
      ((!eq_int bitsLost (lit .i64 1) && !odd) || (!!eq_int bitsLost (lit .i64 1) && odd)) then
      ops.ldexp (ops.nextfloat v (ops.cmpZero t)) bias else ops.ldexp v bias) = _
  rw [Bool.not_not, hguard]
  change (if (if lost = 1 then odd else !odd) then
      ldexp64 m (nextfloat_step v (cmpZero64 t)) bias.val else ldexp64 m v bias.val) = _
  rw [hBias]
  have h := fmaFloat64ScaleWithResidual m s n j lost t hn hlost hj hle hgrid hlo hhi hcarry hcmp
  let a := if lost = 1 then odd else !odd
  change ldexp64 m (if a then nextfloat_step v (cmpZero64 t) else v) _ = _ at h
  change (if a then ldexp64 m (nextfloat_step v (cmpZero64 t)) _ else ldexp64 m v _) = _
  cases ha : a <;> simpa only [ha, Bool.false_eq_true, ite_false, ite_true] using h

open JuliaLean.Bindings.base.math (Machine fma64Ops ldexp64 cmpZero64) in
open JuliaLean.base.int (neg_int sub_int slt_int eq_int lit) in
open JuliaLean.Proofs.base.int (eq_int_eq slt_int_eq) in
open JuliaLean.Proofs.base.math (mfExponentLog mfKeyNatAbs) in
open JuliaLean.Proofs.base.float (magKey_zero iszero_float_eq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
private theorem fmaFloat64ScaledUnderflowCarry (m : Machine) (bias : JInt .i64)
    (s : Bool) (n j lost : Nat) (t : FV .f64)
    (hn : 0 < n) (hlost : 0 < lost) (hj : j < 2045) (hle : n.log2 < 52+(j+lost))
    (hq : rq n (2^j) = 2^53) (hnhi : n < 2^53*2^j)
    (hb : -2046 ≤ (neg_int bias).val ∧ (neg_int bias).val ≤ 2148)
    (hb' : (neg_int bias).val = (j+lost : Nat)) (hBias : bias.val = -((j+lost : Nat) : Int))
    (hcmp : (cmpZero64 t).val = (if s then ((2^53*2^j : Nat) : Int)-(n : Int)
      else (n : Int)-((2^53*2^j : Nat) : Int)).sign) :
    let ops := fma64Ops m
    let v : FV .f64 := Fl.packRounded s (2^53) ((j : Int)-1074)
    let bitsLost := sub_int (sub_int (neg_int bias) (ops.exponent v)) (lit .i64 1022)
    let many := !eq_int bitsLost (lit .i64 1)
    let odd := decide ((ops.bits v).val % 2 = 1)
    (if !ops.iszero v && slt_int (lit .i64 0) bitsLost && ((many && !odd) || (!many && odd)) then
      ops.ldexp (ops.nextfloat v (ops.cmpZero t)) bias else ops.ldexp v bias) =
      Fl.roundRat (signed s n) (2^(1074+(j+lost))) s := by
  let ops := fma64Ops m
  let k := (j : Int)-1074
  let v : FV .f64 := Fl.packRounded s (2^53) k
  let w : FV .f64 := Fl.packRounded s (2^53-1) k
  let bitsLost := sub_int (sub_int (neg_int bias) (ops.exponent v)) (lit .i64 1022)
  let odd := decide ((ops.bits v).val % 2 = 1)
  have hE₀ : 0 ≤ k + (FTy.f64.fmt.bias : Int) + FTy.f64.fmt.sb := by
    change 0 ≤ (j : Int)-1074+1023+52
    omega
  have hE₁ : k+1 + (FTy.f64.fmt.bias : Int) + FTy.f64.fmt.sb < FTy.f64.fmt.emax := by
    change (j : Int)-1074+1+1023+52 < 2047
    omega
  have hCarry := fmaNormalCarry .f64 s k hE₀ hE₁
  have hPack : v = Fl.packRounded s (2^52) (k+1) := hCarry.1
  have hBits : v.toBits = w.toBits+1 := hCarry.2
  obtain ⟨hv, hsv, _⟩ := fmaNormalPackedRat (g := FTy.f64.fmt) s (2^52) (k+1)
    (by decide) (by decide) (by omega) hE₁
  rw [← hPack] at hv hsv
  have hkey : v.key = signed s (2^53*2^j) := fmaPackedKeyOnGrid .f64 s _ j ⟨by decide, by decide⟩ hv
  have hm : v.magnitude ≠ 0 := by
    intro h
    have H := congrArg Int.natAbs hkey
    rw [signed_natAbs, mfKeyNatAbs, h, magKey_zero] at H
    exact (Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.two_pow_pos _))) H.symm
  have hExp := mfExponentLog v hv hm
  rw [← mfKeyNatAbs, hkey, signed_natAbs, ← Nat.pow_add, Nat.log2_two_pow] at hExp
  change JuliaLean.base.math.exponentFiniteNonzero v + 1023+52-1 = (↑(53+j) : Int) at hExp
  have hLost : bitsLost.val = (lost : Int)-1 := by
    change (sub_int (sub_int (neg_int bias) ((fma64Ops m).exponent v)) (lit .i64 1022)).val = _
    rw [fmaFloat64BitsLostVal m bias v hb hv hm, hb']
    omega
  have hzero : ops.iszero v = false := by
    change iszero_float v = false
    rw [iszero_float_eq]
    exact beq_eq_false_iff_ne.mpr hm
  have hodd : odd = false := by
    have h := (fmaNormalWordEven .f64 s (2^52) (k+1) (by decide) (by decide) hE₁).mpr (by decide)
    change (bitcast_from_float FTy.f64.uintTy (Fl.packRounded s (2^52) (k+1) : FV .f64)).val % 2 = 0 at h
    rw [← hPack] at h
    change decide ((bitcast_from_float FTy.f64.uintTy v).val % 2 = 1) = false
    exact decide_eq_false (by omega)
  have hGuard : (!ops.iszero v && slt_int (lit .i64 0) bitsLost &&
      ((!eq_int bitsLost (lit .i64 1) && !odd) || (!!eq_int bitsLost (lit .i64 1) && odd))) =
      decide (2 < lost) := by
    rw [hzero, hodd, slt_int_eq rfl, eq_int_eq, hLost]
    change (true && decide (0 < (lost : Int)-1) &&
      ((!decide ((lost : Int)-1 = 1) && true) || (!!decide ((lost : Int)-1 = 1) && false))) = _
    by_cases h : 2 < lost
    · simp [h, show (1 : Int) < lost by omega, show (lost : Int)-1 ≠ 1 by omega]
    · by_cases h₁ : lost = 1
      · simp [h₁]
      · simp [show lost = 2 by omega]
  have hStep := fmaFloat64StepFromResidual v t s n (2^53*2^j) hv (Nat.pos_of_ne_zero hm) hsv hcmp
  rw [if_pos hnhi] at hStep
  have hNext : nextfloat_step v (cmpZero64 t) = w := by
    have hw : w.toBits < 2^FTy.f64.fmt.width := w.bits.isLt
    rw [hStep, fmaBitcastAdd, show (v.toBits : Int)+(-1) = (w.toBits : Int) by omega]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, approxOfBits]
  change (if !ops.iszero v && slt_int (lit .i64 0) bitsLost &&
      ((!eq_int bitsLost (lit .i64 1) && !odd) || (!!eq_int bitsLost (lit .i64 1) && odd)) then
      ops.ldexp (ops.nextfloat v (ops.cmpZero t)) bias else ops.ldexp v bias) = _
  rw [hGuard]
  change (if decide (2 < lost) then ldexp64 m (nextfloat_step v (cmpZero64 t)) bias.val
    else ldexp64 m v bias.val) = _
  rw [hNext, hBias]
  have h := fmaLdexp64RoundedCarrySubnormal m s n j lost hn hlost hj hle hq hnhi
  by_cases h₁ : 2 < lost
  · simpa only [h₁, decide_true, ite_true, w] using h
  · simpa only [h₁, decide_false, Bool.false_eq_true, ite_false, v] using h

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.base.math (mfExponentLog mfKeyNatAbs mfReprKey) in
open JuliaLean.base.math (exponentFiniteNonzero) in
private theorem fmaFloat64RoundedExponentLower (N : Int) (s : Bool)
    (hlo : 52 ≤ N.natAbs.log2) (hhi : N.natAbs.log2 < 2098)
    (hf : (Fl.roundRat N (2^1074) s : FV .f64).isfinite = true) :
    let v : FV .f64 := Fl.roundRat N (2^1074) s
    v.isfinite = true ∧ v.magnitude ≠ 0 ∧
      (N.natAbs.log2 : Int)-1074 ≤ exponentFiniteNonzero v := by
  dsimp only
  let v : FV .f64 := Fl.roundRat N (2^1074) s
  let k := N.natAbs.log2
  have hn : N.natAbs ≠ 0 := by
    intro hz
    rw [hz, Nat.log2_zero] at hlo
    omega
  change v.isfinite = true at hf
  have hcap : N.natAbs < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
    rw [← Nat.pow_add]
    change N.natAbs < 2^2098
    exact (Nat.log2_lt hn).mp (by omega)
  have hkcap : 2^k < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
    rw [← Nat.pow_add]
    change 2^k < 2^2098
    exact Nat.pow_lt_pow_right (by decide) (by dsimp only [k]; omega)
  have hKey : 2^k ≤ v.key.natAbs :=
    (fmaRoundKeyProjection (T := .f64) N s hcap hf _ (mfReprKey .f64 (2^k) 1 k
      (Nat.one_mul _).symm (by decide) hkcap)).1 (Nat.log2_self_le hn)
  have hm : v.magnitude ≠ 0 := by
    intro hz
    rw [mfKeyNatAbs, hz, magKey_zero] at hKey
    exact Nat.not_le_of_gt (Nat.two_pow_pos k) hKey
  have he := mfExponentLog v hf hm
  rw [← mfKeyNatAbs] at he
  change exponentFiniteNonzero v + 1023 + 52 - 1 = (v.key.natAbs.log2 : Int) at he
  have hp := Nat.two_pow_pos k
  have hlog := (Nat.le_log2 (show v.key.natAbs ≠ 0 by omega)).mpr hKey
  refine ⟨hf, hm, ?_⟩
  change (k : Int)-1074 ≤ exponentFiniteNonzero v
  omega

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.base.math (mfExponentLog mfKeyNatAbs mfRoundRatSignbit) in
private theorem fmaLdexp64PreservesRoundedOverflow (m : Machine) (N e : Int) (s : Bool)
    (hlo : 52 ≤ N.natAbs.log2) (hhi : N.natAbs.log2 < 2098)
    (hf : (Fl.roundRat N (2^1074) s : FV .f64).isfinite = true)
    (hover : 1024 ≤ (N.natAbs.log2 : Int)+e-1074) :
    let v : FV .f64 := Fl.roundRat N (2^1074) s
    ldexp64 m v e = (Fl.roundRat (N*((2^e.toNat : Nat) : Int))
      (2^1074*2^(-e).toNat) s : FV .f64) := by
  dsimp only
  let v : FV .f64 := Fl.roundRat N (2^1074) s
  obtain ⟨hv, hm, hE⟩ := fmaFloat64RoundedExponentLower N s hlo hhi hf
  have hx := mfExponentLog v hv hm
  rw [← mfKeyNatAbs] at hx
  change JuliaLean.base.math.exponentFiniteNonzero v + 1023+52-1 = (v.key.natAbs.log2 : Int) at hx
  have hk : v.key ≠ 0 := fun h => hm (JuliaLean.Proofs.base.math.mfMagZeroOfKey v h)
  have hn : N ≠ 0 := by
    intro h
    simp only [h, Int.natAbs_zero, Nat.log2_zero] at hlo
    omega
  have hshift := Int.toNat_sub_toNat_neg e
  change (e.toNat : Int)-((-e).toNat : Int) = e at hshift
  have hOverN : 2098+(-e).toNat ≤ N.natAbs.log2+e.toNat := by omega
  have hOverV : 2098+(-e).toNat ≤ v.key.natAbs.log2+e.toNat := by
    change (N.natAbs.log2 : Int)-1074 ≤ JuliaLean.base.math.exponentFiniteNonzero v at hE
    omega
  have hs : decide (v.key < 0) = decide (N < 0) := by
    have hs := mfRoundRatSignbit .f64 N 1074 s hn
    change v.signbit = decide (N < 0) at hs
    rw [← hs]
    rcases h : v.signbit with _ | _
    · exact decide_eq_false (Int.not_lt.mpr ((JuliaLean.Proofs.base.math.mfKeySign v).2 h))
    · exact decide_eq_true (show v.key < 0 from by
        have ht := (JuliaLean.Proofs.base.math.mfKeySign v).1 h
        omega)
  rw [fmaLdexp64Key m v e hv, ← Nat.pow_add, fmaFloat64ScaledInfinity _ _ _ _ hk hOverV,
    fmaFloat64ScaledInfinity _ _ _ _ hn hOverN, hs]

open JuliaLean.Proofs.base.float in
private theorem fmaFiniteEqKeys {T : FTy} (x y : FV T) (hy : y.isfinite = true)
    (h : Fl.eq x y = true) : x.isfinite = true ∧ x.key = y.key := by
  unfold Fl.eq at h
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2 with hb | hz
  · have he := approxExt (beq_iff_eq.mp hb)
    rw [he]
    exact ⟨hy, rfl⟩
  · obtain ⟨hxz, hyz⟩ := Bool.and_eq_true_iff.mp hz
    have hm : x.magnitude = 0 := beq_iff_eq.mp hxz
    have hi : x.isfinite = true := (TruncProofs.isfinite_iff_mag x).2 (by
      rw [hm]
      cases T <;> decide)
    exact ⟨hi, (FloatRoundDirections.finite_zero_key x hxz).trans
      (FloatRoundDirections.finite_zero_key y hyz).symm⟩

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Proofs.base.math (mfRoundKey mfValueRepr) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
private theorem fmaFloat64AddendRoundTripNonpositive (m : Machine) (z : FV .f64) (e : Int)
    (hz : z.isfinite = true) (he : e ≤ 0) (hd : (ldexp64 m z (-e)).isfinite = true) :
    Fl.eq (ldexp64 m (ldexp64 m z (-e)) e) z = true := by
  let d := ldexp64 m z (-e)
  let p : Nat := 2^(-e).toNat
  have hK : d.key = z.key*(p : Int) := fmaLdexp64NonnegativeExactKey m z (-e) hz (by omega) hd
  have hR : ldexp64 m d e = (Fl.roundRat z.key (2^1074) d.signbit : FV .f64) := by
    rw [fmaLdexp64Key m d e hd, show e.toNat = 0 by omega, Nat.pow_zero, Int.natCast_one, Int.mul_one, hK]
    exact roundRat_common_factor _ _ p _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  obtain ⟨hf, hk⟩ := mfRoundKey .f64 z.key 1074 d.signbit z.key rfl (mfValueRepr z hz)
  rw [hR, Fl.eq_key (approxFiniteNotNan hf) (approxFiniteNotNan hz), hk]
  exact decide_eq_true rfl

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Proofs.base.math (mfRoundKey mfValueRepr mfReprKey mfKeyNatAbs mfFiniteKeyMax) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_mul signed_natAbs) in
private theorem fmaFloat64AddendRoundTripOnGrid (m : Machine) (z : FV .f64) (e : Int)
    (hz : z.isfinite = true) (he : 0 < e) (hg : e.toNat ≤ z.expField-1) :
    Fl.eq (ldexp64 m (ldexp64 m z (-e)) e) z = true := by
  let a := z.frac+2^52
  let k := z.expField-1-e.toNat
  let c := signed z.signbit (a*2^k)
  let d := ldexp64 m z (-e)
  have hs : z.expField ≠ 0 := by omega
  have hk : k+e.toNat = z.expField-1 := by dsimp only [k]; omega
  have hK : c*((2^e.toNat : Nat) : Int) = z.key := by
    dsimp only [c]
    rw [signed_mul, Nat.mul_assoc, ← Nat.pow_add, hk, fmaNormalFloat64Key z hs]
  have ha : a < 2^53 := by
    have H : z.frac < 2^52 := Nat.mod_lt _ (Nat.two_pow_pos _)
    dsimp only [a]
    omega
  have hAbs := congrArg Int.natAbs hK
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hAbs
  have hCap := mfFiniteKeyMax z hz
  rw [← mfKeyNatAbs] at hCap
  have hc := mfReprKey .f64 c.natAbs a k (signed_natAbs _ _) ha
    (Nat.lt_of_le_of_lt (by rw [← hAbs]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hCap)
  have hdEq : d = Fl.roundRat z.key (2^(1074+e.toNat)) z.signbit := by
    dsimp only [d]
    rw [fmaLdexp64Key m z (-e) hz, show (-e).toNat = 0 by omega,
      Int.neg_neg, Nat.pow_zero, Int.natCast_one, Int.mul_one, ← Nat.pow_add]
  have hExact : z.key*(FTy.f64.fmt.den : Int) = c*((2^(1074+e.toNat) : Nat) : Int) := by
    rw [← hK, Nat.pow_add, Int.natCast_mul,
      show FTy.f64.fmt.den = (2:Nat)^1074 from rfl]
    ac_rfl
  obtain ⟨hdf, hdk⟩ := mfRoundKey .f64 z.key (1074+e.toNat) z.signbit c hExact hc
  rw [← hdEq] at hdf hdk
  have hR : ldexp64 m d e = Fl.roundRat z.key (2^1074) d.signbit := by
    rw [fmaLdexp64Key m d e hdf, show (-e).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one, hdk, hK]
  obtain ⟨hf, hk⟩ := mfRoundKey .f64 z.key 1074 d.signbit z.key rfl (mfValueRepr z hz)
  change Fl.eq (ldexp64 m d e) z = true
  rw [hR, Fl.eq_key (approxFiniteNotNan hf) (approxFiniteNotNan hz), hk]
  exact decide_eq_true rfl

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (two_mul_Float64 fma_emulated_Float64 fmaEmulatedFinish) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
open JuliaLean.Proofs.base.math (mfKeySign) in
open JuliaLean.Derived.Topic4.Group20 (group20FiniteFlags) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
theorem fmaFloat64ExactHeadWhenScaleTestsPass (m : Machine) (x y z : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hp : (mul_float x y).isfinite = true)
    (hp₀ : (mul_float x y).key ≠ 0) (hz₀ : z.key ≠ 0) :
    let ops := fma64Ops m
    let r := add_float (mul_float x y) z
    ops.isless (ops.abs x) ops.pow2_neg969 = false →
    ops.isless (ops.abs y) ops.pow2_neg969 = false →
    ops.isless (ops.abs (mul_float x y))
      (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false →
    r.isfinite = true → r.key = (mul_float x y).key + z.key →
    fmaResultSpec .f64 x y z (fma_emulated_Float64 ops x y z) := by
  dsimp only
  intro hX hY hP hfin hsum
  let ops := fma64Ops m
  let pair := two_mul_Float64 ops x y
  let r := add_float pair.1 z
  let F := FTy.f64.fmt.den
  have hi : pair.1 = mul_float x y := fmaTwoMulHigh ops x y
  obtain ⟨hh, hl, hk⟩ := fmaTwoMulWhenScaleTestsPass m x y hw hx hy hp hX hY hP
  have hpf : pair.1.key ≠ 0 := hi ▸ hp₀
  have hr : r.isfinite = true := by dsimp only [r]; rwa [hi]
  have hR : r.key = pair.1.key+z.key := by dsimp only [r]; rwa [hi]
  have hs : ops.isfinite (ops.add pair.1 z) = true := (approxFinite r).trans hr
  have hcut : ops.isless (ops.abs pair.1) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false :=
    hi ▸ hP
  change ops.isless (ops.abs x) ops.pow2_neg969 = false at hX
  change ops.isless (ops.abs y) ops.pow2_neg969 = false at hY
  have hpart : fma_emulated_Float64 ops x y z = fmaEmulatedFinish ops pair.1 pair.2 z := by
    unfold fma_emulated_Float64
    change (if !ops.isfinite (ops.add pair.1 z) ||
      ops.isless (ops.abs pair.1) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) ||
      ops.isless (ops.abs x) ops.pow2_neg969 ||
      ops.isless (ops.abs y) ops.pow2_neg969 then _ else _) = _
    simp only [hs, hcut, hX, hY, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false] <;> rfl
  have hA : add_float r pair.2 = Fl.roundRat (r.key+pair.2.key) F (r.signbit && pair.2.signbit) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false r pair.2 hr hl
  have hzSign : (Fl.roundRat (r.key+pair.2.key) F (r.signbit && pair.2.signbit) : FV .f64) =
      Fl.roundRat (r.key+pair.2.key) F false := by
    by_cases hzero : r.key+pair.2.key = 0
    · have hs : (r.signbit && pair.2.signbit) = false := by
        cases hr' : r.signbit <;> cases hl' : pair.2.signbit <;> try rfl
        have h₁ := (mfKeySign r).1 hr'
        have h₂ := (mfKeySign pair.2).1 hl'
        have hrK : pair.1.key+z.key = 0 := by omega
        have hz' : r = Fl.zero false := fmaAddOfCancelKeys pair.1 z hh hz hz₀ hrK
        rw [hz'] at hr'
        cases hr'
      rw [hs]
    · exact floatCheckFlRoundRatZeroSign _ _ _ _ _ hzero
  have hKey : (r.key+pair.2.key)*(F : Int) = x.key*y.key+z.key*(F : Int) := by
    change (pair.1.key+pair.2.key)*(F : Int) = x.key*y.key at hk
    rw [hR, show pair.1.key+z.key+pair.2.key = pair.1.key+pair.2.key+z.key by ac_rfl, Int.add_mul, hk]
  obtain ⟨hxN, hxI⟩ := group20FiniteFlags x hx
  obtain ⟨hyN, hyI⟩ := group20FiniteFlags y hy
  obtain ⟨hzN, hzI⟩ := group20FiniteFlags z hz
  have hzz : z.iszero = false := by
    cases he : z.iszero
    · rfl
    · have hm : z.magnitude = 0 := beq_iff_eq.mp he
      exact (hz₀ (by simp [Fl.key, hm, JuliaLean.Proofs.base.float.magKey_zero])).elim
  simp only [fmaResultSpec, hxN, hyN, hzN, hxI, hyI, hzI, hzz, Bool.false_and, Bool.and_false,
    Bool.false_or, Bool.false_eq_true, ite_false]
  rw [hpart, fmaFinishExactHead m pair.1 pair.2 z hh hl hz hpf hz₀ hr hR, hA, hzSign]
  calc
    _ = Fl.roundRat ((r.key+pair.2.key)*(F : Int)) (F*F) false :=
      (roundRat_common_factor _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)).symm
    _ = _ := by
      rw [hKey]
      simpa only [Int.natCast_mul, Int.mul_assoc] using fmaRoundProductSumKeys .f64 x y z false hx hy hz

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (fma_emulated_Float64) in
theorem fmaFloat64BalancedCancellationWhenScaleTestsPass (m : Machine) (x y z : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hp : (mul_float x y).isfinite = true)
    (hp₀ : (mul_float x y).key ≠ 0)
    (hs : (mul_float x y).signbit ≠ z.signbit)
    (hpz : (mul_float x y).key.natAbs ≤ 2*z.key.natAbs)
    (hzp : z.key.natAbs ≤ 2*(mul_float x y).key.natAbs) :
    let ops := fma64Ops m
    ops.isless (ops.abs x) ops.pow2_neg969 = false →
    ops.isless (ops.abs y) ops.pow2_neg969 = false →
    ops.isless (ops.abs (mul_float x y))
      (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false →
    fmaResultSpec .f64 x y z (fma_emulated_Float64 ops x y z) := by
  dsimp only
  intro hX hY hP
  have hz₀ : z.key ≠ 0 := by omega
  obtain ⟨hfin, hsum⟩ := fmaBalancedAddKeys (mul_float x y) z hp hz hs hpz hzp
  exact fmaFloat64ExactHeadWhenScaleTestsPass m x y z hw hx hy hz hp hp₀ hz₀ hX hY hP hfin hsum

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (fma_emulated_Float64) in
open JuliaLean.Proofs.base.math (mfMagZeroOfKey) in
open JuliaLean.Derived.Topic4.Group20 (group20FiniteFlags) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
private theorem fmaFloat64OfExactFastHead (m : Machine) (x y z : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx₀ : x.iszero = false) (hy₀ : y.iszero = false) :
    let ops := fma64Ops m
    let p := mul_float x y
    let r := add_float p z
    p.isfinite = true → p.key ≠ 0 →
    ops.isless (ops.abs x) ops.pow2_neg969 = false →
    ops.isless (ops.abs y) ops.pow2_neg969 = false →
    ops.isless (ops.abs p) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false →
    r.isfinite = true → r.key = p.key+z.key →
    fmaResultSpec .f64 x y z (fma_emulated_Float64 ops x y z) := by
  dsimp only
  intro hp hp₀ hX hY hP hr hk
  by_cases hz₀ : z.key = 0
  · have nonzero (v : FV .f64) (hv : v.iszero = false) : v.key ≠ 0 := by
      intro he
      simp only [Fl.iszero, mfMagZeroOfKey v he, beq_self_eq_true] at hv
      cases hv
    have hpz : (mul_float x y).iszero = false := by
      cases h : (mul_float x y).iszero
      · rfl
      · exact (hp₀ (by simp [Fl.key, show (mul_float x y).magnitude = 0 from beq_iff_eq.mp h,
          JuliaLean.Proofs.base.float.magKey_zero])).elim
    have hzz : z.iszero = true := by simp only [Fl.iszero, mfMagZeroOfKey z hz₀, beq_self_eq_true]
    rw [fmaZeroRepr .f64 z hzz, fmaFloat64ZeroAddendWhenScaleTestsPass m x y _ hw hx hy
      hp hpz (nonzero x hx₀) (nonzero y hy₀) hX hY hP]
    rw [← fmaZeroRepr .f64 z hzz]
    obtain ⟨hxn, hxi⟩ := group20FiniteFlags x hx
    obtain ⟨hyn, hyi⟩ := group20FiniteFlags y hy
    obtain ⟨hzn, hzi⟩ := group20FiniteFlags z hz
    simp only [fmaResultSpec, hxn, hxi, hyn, hyi, hzn, hzi, hx₀, hy₀, Bool.false_or,
      Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false, Int.natCast_mul, Int.mul_assoc]
    have hsum := fmaRoundProductSumKeys .f64 x y z false hx hy hz
    simp only [Int.natCast_mul, Int.mul_assoc] at hsum
    rw [← hsum, hz₀, Int.zero_mul, Int.add_zero, fmaMulRoundKeys x y hx hy]
    exact floatCheckFlRoundRatZeroSign _ _ _ _ _ (Int.mul_ne_zero (nonzero x hx₀) (nonzero y hy₀))
  · exact fmaFloat64ExactHeadWhenScaleTestsPass m x y z hw hx hy hz hp hp₀ hz₀ hX hY hP hr hk

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_gt_iff) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient roundAdjusted_preservesCut) in
theorem fmaRoundTranslatedOdd (a n d t : Nat) (hd : 0 < d) (ht : 0 < t) (htEven : t%2 = 0) :
    rq (a*(2*t)+roundOddQuotient n d) (2*t) =
      rq (a*(d*(2*t))+n) (d*(2*t)) := by
  let u := roundOddQuotient n d
  have hg : 0 < 2*t := Nat.mul_pos (by decide) ht
  have hgd : 0 < d*(2*t) := Nat.mul_pos hd hg
  have compare (k : Nat) : k < rq (a*(2*t)+u) (2*t) ↔
      k < rq (a*(d*(2*t))+n) (d*(2*t)) := by
    rw [rq_gt_iff _ _ _ hg, rq_gt_iff _ _ _ hgd]
    by_cases hk : k < a
    · have hf : 2*k+1 < 2*a := by omega
      have h₁ := Nat.mul_lt_mul_of_pos_right hf hg
      have h₂ := Nat.mul_lt_mul_of_pos_right hf hgd
      simp only [Nat.mul_assoc] at h₁ h₂
      exact iff_of_true (Or.inl (by rw [Nat.mul_add]; omega))
        (Or.inl (by rw [Nat.mul_add]; omega))
    · have hka : a ≤ k := by omega
      let m := (2*(k-a)+1)*t
      have hm : m%2 = 0 := by
        dsimp only [m]
        rw [Nat.mul_mod, htEven, Nat.mul_zero, Nat.zero_mod]
      obtain ⟨hgt, hlt⟩ := roundAdjusted_preservesCut 0 n d m hd hm
      change (m < u ↔ m*d < n) at hgt
      change (u < m ↔ n < m*d) at hlt
      have heq : u = m ↔ n = m*d := by omega
      have h₁ : (2*k+1)*(2*t) = 2*(a*(2*t))+2*m := by
        rw [show 2*k+1 = 2*a+(2*(k-a)+1) by omega, Nat.add_mul]
        dsimp only [m]
        ac_rfl
      have h₂ : (2*k+1)*(d*(2*t)) = 2*(a*(d*(2*t)))+2*(m*d) := by
        calc
          _ = ((2*k+1)*(2*t))*d := by ac_rfl
          _ = _ := by rw [h₁, Nat.add_mul]; ac_rfl
      rw [h₁, h₂, Nat.mul_add, Nat.mul_add]
      simp only [show 2*(a*(2*t))+2*m < 2*(a*(2*t))+2*u ↔ m < u by omega,
        show 2*(a*(d*(2*t)))+2*(m*d) < 2*(a*(d*(2*t)))+2*n ↔ m*d < n by omega,
        show 2*(a*(2*t))+2*u = 2*(a*(2*t))+2*m ↔ u = m by omega,
        show 2*(a*(d*(2*t)))+2*n = 2*(a*(d*(2*t)))+2*(m*d) ↔ n = m*d by omega,
        hgt, heq]
  change rq (a*(2*t)+u) (2*t) = rq (a*(d*(2*t))+n) (d*(2*t))
  have h₁ := compare (rq (a*(2*t)+u) (2*t))
  have h₂ := compare (rq (a*(d*(2*t))+n) (d*(2*t)))
  omega

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_gt_iff) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient roundAdjusted_preservesCut) in
theorem fmaRoundTranslatedOddSub (a n d t : Nat)
    (hd : 0 < d) (ht : 0 < t) (htEven : t%2 = 0)
    (hu : roundOddQuotient n d ≤ a*(2*t)) (hn : n ≤ a*(d*(2*t))) :
    rq (a*(2*t)-roundOddQuotient n d) (2*t) =
      rq (a*(d*(2*t))-n) (d*(2*t)) := by
  let u := roundOddQuotient n d
  have hg : 0 < 2*t := Nat.mul_pos (by decide) ht
  have hgd : 0 < d*(2*t) := Nat.mul_pos hd hg
  change u ≤ a*(2*t) at hu
  have compare (k : Nat) : k < rq (a*(2*t)-u) (2*t) ↔
      k < rq (a*(d*(2*t))-n) (d*(2*t)) := by
    rw [rq_gt_iff _ _ _ hg, rq_gt_iff _ _ _ hgd]
    by_cases hk : k < a
    · let m := (2*(a-k)-1)*t
      have hm : m%2 = 0 := by
        dsimp only [m]
        rw [Nat.mul_mod, htEven, Nat.mul_zero, Nat.zero_mod]
      obtain ⟨hgt, hlt⟩ := roundAdjusted_preservesCut 0 n d m hd hm
      change (m < u ↔ m*d < n) at hgt
      change (u < m ↔ n < m*d) at hlt
      have heq : u = m ↔ n = m*d := by omega
      have h₁ : (2*k+1)*(2*t)+2*m = 2*(a*(2*t)) := by
        calc
          _ = ((2*k+1)+(2*(a-k)-1))*(2*t) := by
            rw [Nat.add_mul (2*k+1) (2*(a-k)-1)]
            dsimp only [m]
            ac_rfl
          _ = _ := by
            rw [show (2*k+1)+(2*(a-k)-1) = 2*a by omega, Nat.mul_assoc]
      have h₂ : (2*k+1)*(d*(2*t))+2*(m*d) = 2*(a*(d*(2*t))) := by
        calc
          _ = ((2*k+1)*(2*t)+2*m)*d := by
            rw [Nat.add_mul ((2*k+1)*(2*t)) (2*m)]
            ac_rfl
          _ = _ := by rw [h₁]; ac_rfl
      have hlt₁ : (2*k+1)*(2*t) < 2*(a*(2*t)-u) ↔ u < m := by omega
      have hlt₂ : (2*k+1)*(d*(2*t)) < 2*(a*(d*(2*t))-n) ↔ n < m*d := by omega
      have heq₁ : 2*(a*(2*t)-u) = (2*k+1)*(2*t) ↔ u = m := by omega
      have heq₂ : 2*(a*(d*(2*t))-n) = (2*k+1)*(d*(2*t)) ↔ n = m*d := by omega
      simp only [hlt₁, hlt₂, heq₁, heq₂, hlt, heq]
    · have hf : 2*a < 2*k+1 := by omega
      have h₁ := Nat.mul_lt_mul_of_pos_right hf hg
      have h₂ := Nat.mul_lt_mul_of_pos_right hf hgd
      simp only [Nat.mul_assoc] at h₁ h₂
      exact iff_of_false (by omega) (by omega)
  change rq (a*(2*t)-u) (2*t) = rq (a*(d*(2*t))-n) (d*(2*t))
  have h₁ := compare (rq (a*(2*t)-u) (2*t))
  have h₂ := compare (rq (a*(d*(2*t))-n) (d*(2*t)))
  omega

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundQuotient_common_factor) in
theorem fmaTranslatedOddDyadic (a n j k : Nat) (hj : j+2 ≤ k) :
    let u := roundOddQuotient n (2^j)*2^j
    let A := a*2^k
    rq (A+u) (2^k) = rq (A+n) (2^k) ∧
    (u ≤ A → n ≤ A → rq (A-u) (2^k) = rq (A-n) (2^k)) := by
  dsimp only
  let d : Nat := 2^j
  let t : Nat := 2^(k-j-1)
  let q := roundOddQuotient n d
  have hd : 0 < d := Nat.two_pow_pos _
  have ht : 0 < t := Nat.two_pow_pos _
  have htEven : t%2 = 0 := Nat.mod_eq_zero_of_dvd
    (Nat.pow_dvd_pow 2 (show 1 ≤ k-j-1 by omega))
  have hg : 2^k = d*(2*t) := by
    dsimp only [d,t]
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1
    omega
  constructor
  · change rq (a*2^k+q*d) (2^k) = rq (a*2^k+n) (2^k)
    rw [hg]
    calc
      _ = rq ((a*(2*t)+q)*d) ((2*t)*d) := by rw [Nat.add_mul]; congr 1 <;> ac_rfl
      _ = rq (a*(2*t)+q) (2*t) := roundQuotient_common_factor _ _ _ hd
      _ = _ := fmaRoundTranslatedOdd a n d t hd ht htEven
  · intro hu hn
    change q*d ≤ a*2^k at hu
    rw [hg] at hu hn
    have hu' : q ≤ a*(2*t) := by
      apply Nat.le_of_mul_le_mul_right _ hd
      calc
        q*d ≤ a*(d*(2*t)) := hu
        _ = (a*(2*t))*d := by ac_rfl
    change rq (a*2^k-q*d) (2^k) = rq (a*2^k-n) (2^k)
    rw [hg]
    calc
      _ = rq ((a*(2*t)-q)*d) ((2*t)*d) := by rw [Nat.sub_mul]; congr 1 <;> ac_rfl
      _ = rq (a*(2*t)-q) (2*t) := roundQuotient_common_factor _ _ _ hd
      _ = _ := fmaRoundTranslatedOddSub a n d t hd ht htEven hu' hn

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
theorem fmaRoundRatTranslatedOddDyadic (s subtract : Bool) (a n j k : Nat) (z₁ z₂ : Bool)
    (hj : j+2 ≤ k) :
    let u := roundOddQuotient n (2^j)*2^j
    let A := a*2^k
    let V := if subtract then A-u else A+u
    let W := if subtract then A-n else A+n
    (subtract = true → u ≤ A ∧ n ≤ A) →
    V ≠ 0 → W ≠ 0 →
    V < 2^2098 → W < 2^2098 →
    V.log2-52 = k → W.log2-52 = k →
    (Fl.roundRat (signed s V) (2^1074) z₁ : FV .f64) =
      (Fl.roundRat (signed s W) (2^1074) z₂ : FV .f64) := by
  dsimp only
  intro hsub hv hw hvCap hwCap hvGrid hwGrid
  let u := roundOddQuotient n (2^j)*2^j
  let A := a*2^k
  let V := if subtract then A-u else A+u
  let W := if subtract then A-n else A+n
  change V ≠ 0 at hv
  change W ≠ 0 at hw
  change V < 2^2098 at hvCap
  change W < 2^2098 at hwCap
  change V.log2-52 = k at hvGrid
  change W.log2-52 = k at hwGrid
  have packed (X : Nat) (z : Bool) (hX : X ≠ 0) (hXcap : X < 2^2098) (hg : X.log2-52 = k) :
      (Fl.roundRat (signed s X) (2^1074) z : FV .f64) =
        Fl.packRounded s (rq X (2^k)) ((k : Int)-1074) := by
    have hn : signed s X ≠ 0 := by
      intro hz
      have H := signed_natAbs s X
      rw [hz, Int.natAbs_zero] at H
      exact hX H.symm
    have hc : (signed s X).natAbs < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
      rw [signed_natAbs, ← Nat.pow_add]
      exact hXcap
    have hsign : decide (signed s X < 0) = s := by
      cases s <;> simp only [signed, Bool.false_eq_true, ite_true, ite_false,
        decide_eq_false_iff_not, decide_eq_true_eq] <;> omega
    have H := fmaRoundKeyPacked (T := .f64) (signed s X) z hn hc
    dsimp only at H
    rw [signed_natAbs, hsign] at H
    change _ = Fl.packRounded s (rq X (2^(X.log2-52))) (((X.log2-52 : Nat) : Int)-1074) at H
    rwa [hg] at H
  change (Fl.roundRat (signed s V) (2^1074) z₁ : FV .f64) =
    (Fl.roundRat (signed s W) (2^1074) z₂ : FV .f64)
  rw [packed V z₁ hv hvCap hvGrid, packed W z₂ hw hwCap hwGrid]
  have hq : rq V (2^k) = rq W (2^k) := by
    obtain ⟨ha, hb⟩ := fmaTranslatedOddDyadic a n j k hj
    cases subtract
    · exact ha
    · exact hb (hsub rfl).1 (hsub rfl).2
  rw [hq]

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_gt_iff rq_lower_bound) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs signed_negative) in
private theorem fma64RoundJustAboveBinade (s z : Bool) (X k : Nat) (hk : k < 2046)
    (hlo : 2^53*2^k ≤ X) (hhi : X < 2^53*2^k+2^k) :
    (Fl.roundRat (signed s X) (2^1074) z : FV .f64) =
      Fl.packRounded s (2^52) (((k+1 : Nat) : Int)-1074) := by
  let g := 2^k
  have hg : 0 < g := Nat.two_pow_pos _
  change 2^53*g ≤ X at hlo
  change X < 2^53*g+g at hhi
  have hX : 0 < X := by omega
  have hn : signed s X ≠ 0 := by
    intro h
    have hh := signed_natAbs s X
    rw [h, Int.natAbs_zero] at hh
    omega
  have hL : 2^(53+k) ≤ X := by rw [Nat.pow_add]; exact hlo
  have hH : X < 2^(54+k) := by
    rw [Nat.pow_add]
    change X < 2^54*g
    omega
  have hj : X.log2 = 53+k := by
    have hl := (Nat.le_log2 (Nat.ne_of_gt hX)).2 hL
    have hh := (Nat.log2_lt (Nat.ne_of_gt hX)).2 hH
    omega
  by_cases he : k = 2045
  · have hb : 2098+0 ≤ (signed s X).natAbs.log2+0 := by
      rw [signed_natAbs, hj]; omega
    have h := fmaFloat64ScaledInfinity (signed s X) 0 0 z hn hb
    simp only [Nat.add_zero, Nat.pow_zero, Int.natCast_one, Int.mul_one, signed_negative s X hX] at h
    rw [h, he]
    cases s <;> decide
  have hCap : (signed s X).natAbs < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
    rw [signed_natAbs, ← Nat.pow_add]
    change X < 2^2098
    exact Nat.lt_of_lt_of_le hH (Nat.pow_le_pow_right (by decide) (by omega))
  have hPack := fmaRoundKeyPacked (T := .f64) (signed s X) z hn hCap
  dsimp only at hPack
  rw [signed_natAbs, signed_negative s X hX] at hPack
  change (Fl.roundRat (signed s X) (2^1074) z : FV .f64) =
    Fl.packRounded s (rq X (2^(X.log2-52))) (((X.log2-52 : Nat) : Int)-1074) at hPack
  rw [hPack, hj, show 53+k-52 = k+1 by omega]
  have hq : rq X (2^(k+1)) = 2^52 := by
    rw [Nat.pow_succ', show 2^k = g from rfl]
    refine Nat.le_antisymm (Nat.le_of_not_gt ?_) ?_
    · change ¬2^52 < rq X (2*g)
      rw [rq_gt_iff X (2*g) (2^52) (Nat.mul_pos (by decide) hg)]
      omega
    · apply rq_lower_bound _ _ _ (Nat.mul_pos (by decide) hg)
      omega
  rw [hq]

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fmaEmulatedFinish fma_correction) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
private theorem fmaFloat64FinishOfOddRound (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h) :
    let r := add_float h c
    let N := h.key+l.key+c.key-r.key
    let n := N.natAbs
    let u := roundOddQuotient n (2^(n.log2-52))*2^(n.log2-52)
    r.isfinite = true → 2^52 ≤ n →
    (∀ z, (Fl.roundRat (r.key+signed (decide (N < 0)) u) FTy.f64.fmt.den z : FV .f64) =
      Fl.roundRat (h.key+l.key+c.key) (2^1074) false) →
    fmaEmulatedFinish (fma64Ops m) h l c = Fl.roundRat (h.key+l.key+c.key) (2^1074) false := by
  dsimp only
  intro hr hn hround
  let ops := fma64Ops m
  let r := add_float h c
  let adj := fma_correction ops h l c r
  obtain ⟨ha, haKey⟩ := fmaFloat64CorrectionNormalKey m h l c hh hl hc hp hr hn
  change add_float r adj = _
  have heq := fmaAddSubRoundKeys false r adj hr ha
  simp only [Bool.false_eq_true, ite_false, Int.one_mul] at heq
  rw [heq, haKey]
  exact hround (r.signbit && adj.signbit)

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fmaEmulatedFinish) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
theorem fmaFloat64FinishOnCommonGrid (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h)
    (s : Bool) (a k : Nat) :
    let r := add_float h c
    let N := h.key+l.key+c.key-r.key
    let n := N.natAbs
    let j := n.log2-52
    let u := roundOddQuotient n (2^j)*2^j
    let A := a*2^k
    let sub := s != decide (N < 0)
    let V := if sub then A-u else A+u
    let W := if sub then A-n else A+n
    r.isfinite = true → r.key = signed s A → 2^52 ≤ n → j+2 ≤ k →
    (sub = true → u ≤ A ∧ n ≤ A) → V ≠ 0 → W ≠ 0 →
    V < 2^2098 → W < 2^2098 → V.log2-52 = k → W.log2-52 = k →
    fmaEmulatedFinish (fma64Ops m) h l c =
      (Fl.roundRat (h.key+l.key+c.key) (2^1074) false : FV .f64) := by
  dsimp only
  intro hr hrKey hn hj hsub hv hw hvCap hwCap hvGrid hwGrid
  let r := add_float h c
  let N := h.key+l.key+c.key-r.key
  let n := N.natAbs
  let j := n.log2-52
  let u := roundOddQuotient n (2^j)*2^j
  let A := a*2^k
  let t := decide (N < 0)
  let sub := s != t
  let V := if sub then A-u else A+u
  let W := if sub then A-n else A+n
  change r.key = signed s A at hrKey
  have hN : N = signed t n := by
    change N = signed (decide (N < 0)) N.natAbs
    by_cases H : N < 0 <;>
      simp only [H, signed, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;> omega
  have combine (t' : Bool) (B : Nat) (hb : (s != t') = true → B ≤ A) :
      signed s A+signed t' B = signed s (if s != t' then A-B else A+B) := by
    cases s <;> cases t'
    · change (A : Int)+(B : Int) = ((A+B : Nat) : Int)
      omega
    · have hBA := hb rfl
      change (A : Int)-(B : Int) = ((A-B : Nat) : Int)
      omega
    · have hBA := hb rfl
      change -(A : Int)+(B : Int) = -((A-B : Nat) : Int)
      omega
    · change -(A : Int)-(B : Int) = -((A+B : Nat) : Int)
      omega
  have lhs : r.key+signed t u = signed s V := by
    rw [hrKey]
    exact combine t u (fun H => (hsub H).1)
  have rhs : h.key+l.key+c.key = signed s W := by
    calc
      _ = r.key+N := by dsimp only [N]; omega
      _ = signed s W := by rw [hrKey, hN]; exact combine t n (fun H => (hsub H).2)
  apply fmaFloat64FinishOfOddRound m h l c hh hl hc hp hr hn
  intro z
  change (Fl.roundRat (r.key+signed t u) FTy.f64.fmt.den z : FV .f64) = _
  rw [show FTy.f64.fmt.den = (2:Nat)^1074 from rfl, lhs, rhs]
  exact fmaRoundRatTranslatedOddDyadic s sub a n j k z false hj
    hsub hv hw hvCap hwCap hvGrid hwGrid


open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
private def Fma64CommonGrid (h l c : FV .f64) : Prop :=
  let r := add_float h c
  let N := h.key+l.key+c.key-r.key
  let n := N.natAbs
  let j := n.log2-52
  let u := roundOddQuotient n (2^j)*2^j
  ∃ s : Bool, ∃ a k : Nat,
    let A := a*2^k
    let sub := s != decide (N < 0)
    let V := if sub then A-u else A+u
    let W := if sub then A-n else A+n
    r.key = signed s A ∧ 2^52 ≤ n ∧ j+2 ≤ k ∧
    (sub = true → u ≤ A ∧ n ≤ A) ∧ V ≠ 0 ∧ W ≠ 0 ∧
    V < 2^2098 ∧ W < 2^2098 ∧ V.log2-52 = k ∧ W.log2-52 = k

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient roundAdjusted_preservesCut) in
private theorem fma64CommonGridOfHead (h l c : FV .f64) (s : Bool) (a k : Nat)
    (ha : 2^52 ≤ a) (ha' : a < 2^53) (hk : k < 2046) :
    let r := add_float h c
    let N := h.key+l.key+c.key-r.key
    r.key = signed s (a*2^k) → 2^52 ≤ N.natAbs → N.natAbs < 2^k →
    Fma64CommonGrid h l c := by
  dsimp only
  intro hr hnlo hnhi
  let r := add_float h c
  let N := h.key+l.key+c.key-r.key
  let n := N.natAbs
  let j := n.log2-52
  let u := roundOddQuotient n (2^j)*2^j
  let g : Nat := 2^k
  let A := a*g
  let sub := s != decide (N < 0)
  have h₀ : n ≠ 0 := by change 2^52 ≤ n at hnlo; omega
  have hn : n < g := hnhi
  have hj : j+2 ≤ k := by
    have hlog := (Nat.log2_lt h₀).2 hn
    have hlogLo : 52 ≤ n.log2 := (Nat.le_log2 h₀).2 hnlo
    dsimp only [j]
    omega
  have hg : g = 2^(k-j)*2^j := by
    change 2^k = 2^(k-j)*2^j
    rw [← Nat.pow_add, Nat.sub_add_cancel (show j ≤ k by omega)]
  have hu : u < g := by
    have hp : 1 ≤ k-j := by omega
    have hEven : 2^(k-j)%2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hp)
    rw [hg] at hn ⊢
    exact Nat.mul_lt_mul_of_pos_right
      ((roundAdjusted_preservesCut 0 n (2^j) (2^(k-j)) (Nat.two_pow_pos _) hEven).2.mpr hn)
      (Nat.two_pow_pos _)
  have gpos : 0 < g := Nat.two_pow_pos _
  by_cases hCross : a = 2^52 ∧ sub = true
  · have hlog := (Nat.log2_lt h₀).2 hn
    have hlogLo := (Nat.le_log2 h₀).2 (show 2^52 ≤ n from hnlo)
    have hj' : j+2 ≤ k-1 := by dsimp only [j]; omega
    have hA : A = 2^52*g := by dsimp only [A]; rw [hCross.1]
    have hA₀ : 2^51*g+g ≤ A := by
      calc
        2^51*g+g = (2^51+1)*g := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ A := hA ▸ Nat.mul_le_mul_right g (by decide : 2^51+1 ≤ (2:Nat)^52)
    have hu₀ : 0 < u := by
      apply Nat.mul_pos _ (Nat.two_pow_pos _)
      exact (roundAdjusted_preservesCut 0 n (2^j) 0 (Nat.two_pow_pos _) rfl).1.mpr
        (by simpa only [Nat.zero_mul] using Nat.pos_of_ne_zero h₀)
    have sumBelow (v : Nat) (hlo : 0 < v) (hhi : v < g) :
        A-v ≠ 0 ∧ A-v < 2^2098 ∧ (A-v).log2-52 = k-1 := by
      have hL : 2^51*g ≤ A-v := by omega
      have hU : A-v < 2^52*g := by omega
      have hpos : 0 < A-v := by omega
      change 2^51*2^k ≤ A-v at hL
      change A-v < 2^52*2^k at hU
      rw [← Nat.pow_add] at hL hU
      have hlow := (Nat.le_log2 (Nat.ne_of_gt hpos)).2 hL
      have hhigh := (Nat.log2_lt (Nat.ne_of_gt hpos)).2 hU
      exact ⟨Nat.ne_of_gt hpos,
        Nat.lt_of_lt_of_le hU (Nat.pow_le_pow_right (by decide) (by omega)), by omega⟩
    obtain ⟨hv, hvCap, hvGrid⟩ := sumBelow u hu₀ hu
    obtain ⟨hw, hwCap, hwGrid⟩ := sumBelow n (Nat.pos_of_ne_zero h₀) hn
    have hRegrid : (a*2)*2^(k-1) = A := by
      change (a*2)*2^(k-1) = a*2^k
      rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ, show (k-1).succ = k by omega]
    refine ⟨s, a*2, k-1, ?_, hnlo, hj', ?_, ?_⟩
    · simpa only [hRegrid] using hr
    · intro _
      rw [hRegrid]
      change u ≤ A ∧ n ≤ A
      omega
    · rw [hRegrid]
      change (if sub then A-u else A+u) ≠ 0 ∧ (if sub then A-n else A+n) ≠ 0 ∧
        (if sub then A-u else A+u) < 2^2098 ∧ (if sub then A-n else A+n) < 2^2098 ∧
        (if sub then A-u else A+u).log2-52 = k-1 ∧ (if sub then A-n else A+n).log2-52 = k-1
      simp only [hCross.2, ite_true]
      exact ⟨hv, hw, hvCap, hwCap, hvGrid, hwGrid⟩
  have hA₀ : 2^52*g ≤ A := Nat.mul_le_mul_right g ha
  have hA₂ : A+g ≤ 2^53*g := by
    calc
      A+g = (a+1)*g := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right g (by omega)
  have sum (v : Nat) (hv : v < g) :
      let S := if sub then A-v else A+v
      S ≠ 0 ∧ S < 2^2098 ∧ S.log2-52 = k := by
    dsimp only
    let S := if sub then A-v else A+v
    have hsLo : 2^52*g ≤ S := by
      unfold S
      split
      · rename_i hs
        have ha₁ : 2^52 < a := by
          apply Nat.lt_of_le_of_ne ha
          intro he
          exact hCross ⟨he.symm, hs⟩
        have hA₁ : (2^52+1)*g ≤ A := Nat.mul_le_mul_right g (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hA₁
        omega
      · omega
    have hsHi : S < 2^53*g := by
      unfold S; split <;> omega
    have hz : S ≠ 0 := by omega
    refine ⟨hz, ?_, ?_⟩
    · have hp : (2 : Nat)^53*g ≤ 2^2098 := by
        change (2 : Nat)^53*2^k ≤ 2^2098
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_lt_of_le hsHi hp
    · change S.log2-52 = k
      change 2^52*2^k ≤ S at hsLo
      change S < 2^53*2^k at hsHi
      rw [← Nat.pow_add] at hsLo hsHi
      have hlo := (Nat.le_log2 hz).2 hsLo
      have hhi := (Nat.log2_lt hz).2 hsHi
      omega
  obtain ⟨hv, hvCap, hvGrid⟩ := sum u hu
  obtain ⟨hw, hwCap, hwGrid⟩ := sum n hn
  have hGA : g ≤ A := by omega
  exact ⟨s, a, k, hr, hnlo, hj, fun _ =>
    ⟨Nat.le_trans (Nat.le_of_lt hu) hGA, Nat.le_trans (Nat.le_of_lt hn) hGA⟩,
    hv, hw, hvCap, hwCap, hvGrid, hwGrid⟩

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient roundAdjusted_preservesCut) in
private theorem fma64CommonGridOfMargin (h l c : FV .f64) (s : Bool) (a k : Nat)
    (ha : 2^52 ≤ a) (ha' : a < 2^53) (hk : k < 2046) :
    let r := add_float h c
    let N := h.key+l.key+c.key-r.key
    r.key = signed s (a*2^k) → 2^52 ≤ N.natAbs → N.natAbs < 2*2^k →
    (if s != decide (N < 0) then 2^52+2 ≤ a else a+2 ≤ 2^53) →
    Fma64CommonGrid h l c := by
  dsimp only
  intro hr hlo hhi hMargin
  let r := add_float h c
  let N := h.key+l.key+c.key-r.key
  let n := N.natAbs
  let j := n.log2-52
  let d := 2^j
  let u := roundOddQuotient n d*d
  let g := 2^k
  let A := a*g
  let sub := s != decide (N < 0)
  change (if sub then 2^52+2 ≤ a else a+2 ≤ 2^53) at hMargin
  change 2^52 ≤ n at hlo
  change n < 2*g at hhi
  have hn : n ≠ 0 := by omega
  have hnlog : n.log2 < k+1 := (Nat.log2_lt hn).2 (by
    rw [Nat.pow_succ']
    exact hhi)
  have h52 := (Nat.le_log2 hn).2 hlo
  have hj : j+2 ≤ k := by dsimp only [j]; omega
  have hg : 2*g = 2^(k+1-j)*d := by
    change 2*2^k = 2^(k+1-j)*2^j
    rw [← Nat.pow_succ', ← Nat.pow_add, Nat.sub_add_cancel (show j ≤ k+1 by omega)]
  have hu : u < 2*g := by
    have he : 2^(k+1-j)%2 = 0 := Nat.mod_eq_zero_of_dvd
      (Nat.pow_dvd_pow 2 (show 1 ≤ k+1-j by omega))
    rw [hg] at hhi ⊢
    exact Nat.mul_lt_mul_of_pos_right
      ((roundAdjusted_preservesCut 0 n d (2^(k+1-j)) (Nat.two_pow_pos _) he).2.mpr hhi)
      (Nat.two_pow_pos _)
  have hG : 0 < g := Nat.two_pow_pos _
  have hL : 2^52*g ≤ A := Nat.mul_le_mul_right g ha
  have hR : A < 2^53*g := Nat.mul_lt_mul_of_pos_right ha' hG
  have sum (b : Nat) (hb : b < 2*g) :
      let S := if sub then A-b else A+b
      S ≠ 0 ∧ S < 2^2098 ∧ S.log2-52 = k := by
    let S := if sub then A-b else A+b
    have hlo : 2^52*g ≤ S := by
      unfold S
      split
      · rename_i hs
        have hm : 2^52+2 ≤ a := by simpa only [if_pos hs] using hMargin
        have hLM := Nat.mul_le_mul_right g hm
        rw [Nat.add_mul] at hLM
        change 2^52*g+2*g ≤ A at hLM
        omega
      · omega
    have hhi : S < 2^53*g := by
      unfold S
      split
      · omega
      · rename_i hs
        have hm : a+2 ≤ 2^53 := by simpa only [if_neg hs] using hMargin
        have hRM := Nat.mul_le_mul_right g hm
        rw [Nat.add_mul] at hRM
        change A+2*g ≤ 2^53*g at hRM
        omega
    have hS : S ≠ 0 := by have := Nat.two_pow_pos k; omega
    change 2^52*2^k ≤ S at hlo
    change S < 2^53*2^k at hhi
    rw [← Nat.pow_add] at hlo hhi
    have hlogLo := (Nat.le_log2 hS).2 hlo
    have hlogHi := (Nat.log2_lt hS).2 hhi
    change S ≠ 0 ∧ S < 2^2098 ∧ S.log2-52 = k
    exact ⟨hS, Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega)), by omega⟩
  obtain ⟨hv, hvCap, hvGrid⟩ := sum u hu
  obtain ⟨hw, hwCap, hwGrid⟩ := sum n hhi
  refine ⟨s, a, k, hr, hlo, hj, fun _ => ?_, hv, hw, hvCap, hwCap, hvGrid, hwGrid⟩
  change u ≤ A ∧ n ≤ A
  omega

open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient roundAdjusted_preservesCut) in
private theorem fma64OddMagnitudeCut (n j k t : Nat) (hk : j+1 ≤ k) :
    let u := roundOddQuotient n (2^j)*2^j
    (t*2^k < u ↔ t*2^k < n) ∧ (u < t*2^k ↔ n < t*2^k) := by
  dsimp only
  let d := 2^j
  let q := t*2^(k-j)
  have hg : t*2^k = q*d := by
    dsimp only [q, d]
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (show j ≤ k by omega)]
  have hEven : q%2 = 0 := by
    have he : 2^(k-j)%2 = 0 := Nat.mod_eq_zero_of_dvd
      (Nat.pow_dvd_pow 2 (show 1 ≤ k-j by omega))
    dsimp only [q]
    rw [Nat.mul_mod, he, Nat.mul_zero, Nat.zero_mod]
  have hpos : 0 < d := Nat.two_pow_pos _
  obtain ⟨ha, hb⟩ := roundAdjusted_preservesCut 0 n d q hpos hEven
  rw [hg]
  exact ⟨(Nat.mul_lt_mul_right hpos).trans ha, (Nat.mul_lt_mul_right hpos).trans hb⟩

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
private theorem fma64SignedOddCut (N K : Int) (j k : Nat)
    (hn : N ≠ 0) (hGrid : ((2^k : Nat) : Int) ∣ K) (hj : j+1 ≤ k) :
    (signed (decide (N < 0)) (roundOddQuotient N.natAbs (2^j)*2^j)-K).sign = (N-K).sign := by
  let n := N.natAbs
  let u := roundOddQuotient n (2^j)*2^j
  have hu : 0 < u := by
    have h := (fma64OddMagnitudeCut n j k 0 hj).1
    simpa only [Nat.zero_mul, u] using h.mpr (by rw [Nat.zero_mul]; omega)
  have hd := Int.natAbs_dvd_natAbs.mpr hGrid
  rw [Int.natAbs_natCast] at hd
  obtain ⟨a, ha⟩ := hd
  have hK : a*2^k = K.natAbs := by rw [ha, Nat.mul_comm]
  have h := fma64OddMagnitudeCut n j k a hj
  change (a*2^k < u ↔ a*2^k < n) ∧ (u < a*2^k ↔ n < a*2^k) at h
  rw [hK] at h
  let R := signed (decide (N < 0)) u
  change (R-K).sign = (N-K).sign
  have hOrder : (R < K ↔ N < K) ∧ (K < R ↔ K < N) := by
    by_cases hN : N < 0
    · have hR : R = -(u : Int) := by simp only [R, signed, decide_eq_true hN, ite_true]
      have hn' : (n : Int) = -N := Int.ofNat_natAbs_of_nonpos (by omega)
      by_cases hK : K < 0
      · have hk' : (K.natAbs : Int) = -K := Int.ofNat_natAbs_of_nonpos (by omega)
        omega
      · omega
    · have hR : R = (u : Int) := by simp only [R, signed, decide_eq_false hN, Bool.false_eq_true, ite_false]
      have hn' : (n : Int) = N := Int.ofNat_natAbs_of_nonneg (by omega)
      by_cases hK : K < 0
      · omega
      · have hk' : (K.natAbs : Int) = K := Int.ofNat_natAbs_of_nonneg (by omega)
        omega
  by_cases hlt : N < K
  · rw [Int.sign_eq_neg_one_of_neg (by have := hOrder.1.mpr hlt; omega),
      Int.sign_eq_neg_one_of_neg (by omega : N-K < 0)]
  by_cases hgt : K < N
  · rw [Int.sign_eq_one_of_pos (by have := hOrder.2.mpr hgt; omega),
      Int.sign_eq_one_of_pos (by omega : 0 < N-K)]
  have hRN : R = K := by
    have h₁ := mt hOrder.1.mp hlt
    have h₂ := mt hOrder.2.mp hgt
    omega
  rw [hRN, show N = K by omega]

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
private theorem fma64CommonGridBelowHead (h l c : FV .f64) (s : Bool) (a k : Nat)
    (ha : 2^52 ≤ a) (hk : k < 2046) :
    let r := add_float h c
    let N := h.key+l.key+c.key-r.key
    r.key = signed s (a*2^k) → 2^52 ≤ N.natAbs → N.natAbs < 2*2^k →
    (s != decide (N < 0)) = true → (a-2^52)*2^k < N.natAbs →
    Fma64CommonGrid h l c := by
  dsimp only
  intro hr hlo hhi hSub hCut
  let r := add_float h c
  let N := h.key+l.key+c.key-r.key
  let n := N.natAbs
  let j := n.log2-52
  let u := roundOddQuotient n (2^j)*2^j
  let g := 2^k
  let A := a*g
  let C := (a-2^52)*g
  change 2^52 ≤ n at hlo
  change n < 2*g at hhi
  change C < n at hCut
  have hn : n ≠ 0 := by omega
  have hlog : n.log2 < k+1 := (Nat.log2_lt hn).2 (by rw [Nat.pow_succ']; exact hhi)
  have hlogLo := (Nat.le_log2 hn).2 (show 2^52 ≤ n from hlo)
  have hj : j+2 ≤ k-1 := by dsimp only [j]; omega
  have hk₀ : 0 < k := by omega
  have hu : u < 2*g := (fma64OddMagnitudeCut n j k 2 (by omega)).2.mpr hhi
  have huC : C < u := (fma64OddMagnitudeCut n j k (a-2^52) (by omega)).1.mpr hCut
  have hA : A = C+2^52*g := by
    change a*g = (a-2^52)*g+2^52*g
    rw [← Nat.add_mul, Nat.sub_add_cancel ha]
  have hpos : 0 < g := Nat.two_pow_pos _
  have sum (b : Nat) (hb : b < 2*g) (hbC : C < b) :
      A-b ≠ 0 ∧ A-b < 2^2098 ∧ (A-b).log2-52 = k-1 := by
    let S := A-b
    have hLo : 2^51*g ≤ S := by change 2^51*g ≤ A-b; omega
    have hHi : S < 2^52*g := by change A-b < 2^52*g; omega
    have hS : S ≠ 0 := by omega
    change 2^51*2^k ≤ S at hLo
    change S < 2^52*2^k at hHi
    rw [← Nat.pow_add] at hLo hHi
    have hm := (Nat.le_log2 hS).2 hLo
    have hM := (Nat.log2_lt hS).2 hHi
    change S ≠ 0 ∧ S < 2^2098 ∧ S.log2-52 = k-1
    exact ⟨hS, Nat.lt_of_lt_of_le hHi (Nat.pow_le_pow_right (by decide) (by omega)), by omega⟩
  obtain ⟨hv, hvC, hvG⟩ := sum u hu huC
  obtain ⟨hw, hwC, hwG⟩ := sum n hhi hCut
  have hgrid : (a*2)*2^(k-1) = A := by
    change (a*2)*2^(k-1) = a*2^k
    rw [Nat.mul_assoc, ← Nat.pow_succ', show (k-1).succ = k by omega]
  refine ⟨s, a*2, k-1, ?_, hlo, hj, ?_, ?_⟩
  · simpa only [hgrid] using hr
  · intro _
    rw [hgrid]
    change u ≤ A ∧ n ≤ A
    omega
  · let V := if s != decide (N < 0) then (a*2)*2^(k-1)-u else (a*2)*2^(k-1)+u
    let W := if s != decide (N < 0) then (a*2)*2^(k-1)-n else (a*2)*2^(k-1)+n
    change V ≠ 0 ∧ W ≠ 0 ∧ V < 2^2098 ∧ W < 2^2098 ∧ V.log2-52 = k-1 ∧ W.log2-52 = k-1
    change (s != decide (N < 0)) = true at hSub
    have hV : V = A-u := by dsimp only [V]; rw [hgrid, if_pos hSub]
    have hW : W = A-n := by dsimp only [W]; rw [hgrid, if_pos hSub]
    rw [hV, hW]
    exact ⟨hv, hw, hvC, hwC, hvG, hwG⟩

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
private def Fma64UpperCarry (h l c : FV .f64) : Prop :=
  let r := add_float h c
  let N := h.key+l.key+c.key-r.key
  ∃ k : Nat, k < 2046 ∧ 2^52 ≤ N.natAbs ∧
    r.key = signed (decide (N < 0)) ((2^53-1)*2^k) ∧
    2^k < N.natAbs ∧ N.natAbs < 2*2^k

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fmaEmulatedFinish) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
private theorem fmaFloat64FinishOfUpperCarry (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h)
    (hr : (add_float h c).isfinite = true) (H : Fma64UpperCarry h l c) :
    fmaEmulatedFinish (fma64Ops m) h l c = Fl.roundRat (h.key+l.key+c.key) (2^1074) false := by
  let r := add_float h c
  let N := h.key+l.key+c.key-r.key
  let n := N.natAbs
  let j := n.log2-52
  let u := roundOddQuotient n (2^j)*2^j
  let s := decide (N < 0)
  obtain ⟨k, hk, hn, hrK, hL, hU⟩ := H
  let g := 2^k
  let A := (2^53-1)*g
  change 2^52 ≤ n at hn
  change g < n at hL
  change n < 2*g at hU
  change r.key = signed s A at hrK
  have hn₀ : n ≠ 0 := by omega
  have hlog := (Nat.log2_lt hn₀).2 (show n < 2^(k+1) by rw [Nat.pow_succ']; exact hU)
  have hlogLo := (Nat.le_log2 hn₀).2 (show 2^52 ≤ n from hn)
  have hj : j+1 ≤ k := by dsimp only [j]; omega
  have hlow : g < u := by
    have he := (fma64OddMagnitudeCut n j k 1 hj).1
    rw [Nat.one_mul] at he
    exact he.mpr hL
  have hhigh : u < 2*g := (fma64OddMagnitudeCut n j k 2 hj).2.mpr hU
  have hSigned : signed s n = N := by
    dsimp only [s, n]
    by_cases he : N < 0 <;>
      simp only [he, signed, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;> omega
  have hAdd (b : Nat) : signed s A+signed s b = signed s (A+b) := by
    generalize s = t
    cases t <;> simp only [signed, Bool.false_eq_true, ite_true, ite_false, Int.natCast_add] <;> omega
  have hFull : h.key+l.key+c.key = r.key+N := by dsimp only [N]; omega
  have hRound (b : Nat) (hlo : g < b) (hhi : b < 2*g) (z : Bool) :
      (Fl.roundRat (signed s (A+b)) (2^1074) z : FV .f64) =
        Fl.packRounded s (2^52) (((k+1 : Nat) : Int)-1074) := by
    apply fma64RoundJustAboveBinade s z (A+b) k hk
    · change 2^53*g ≤ A+b
      dsimp only [A]
      omega
    · change A+b < 2^53*g+g
      dsimp only [A]
      omega
  apply fmaFloat64FinishOfOddRound m h l c hh hl hc hp hr hn
  intro z
  change (Fl.roundRat (r.key+signed s u) FTy.f64.fmt.den z : FV .f64) = _
  rw [hFull, ← hSigned, hrK, hAdd, hAdd, show FTy.f64.fmt.den = (2:Nat)^1074 from rfl]
  exact (hRound u hlow hhigh z).trans (hRound n hL hU false).symm

open JuliaLean.Proofs.base.math (mfKeyNatAbs mfKeySign mfReprKey) in
open JuliaLean.Proofs.base.float in
private theorem fmaFloat64HeadExponentOrBalanced (h c : FV .f64)
    (hh : h.isfinite = true) (hc : c.isfinite = true)
    (hr : (add_float h c).isfinite = true) :
    h.expField ≤ (add_float h c).expField+1 ∨
      (h.signbit ≠ c.signbit ∧ h.key.natAbs ≤ 2*c.key.natAbs ∧
        c.key.natAbs ≤ 2*h.key.natAbs) := by
  let r := add_float h c
  change h.expField ≤ r.expField+1 ∨ _
  by_cases he : h.expField ≤ r.expField+1
  · exact Or.inl he
  by_cases hb : h.signbit ≠ c.signbit ∧ h.key.natAbs ≤ 2*c.key.natAbs ∧
      c.key.natAbs ≤ 2*h.key.natAbs
  · exact Or.inr hb
  exfalso
  let j := h.expField-2
  let X : Nat := 2^52*2^j
  have hhe : 0 < h.expField := by omega
  have hH := magKey_ge FTy.f64.fmt h.magnitude
    (by rw [← Fl.expField_eq]; omega)
  rw [← mfKeyNatAbs, ← Fl.expField_eq] at hH
  change 2^52*2^(h.expField-1) ≤ h.key.natAbs at hH
  rw [show h.expField-1 = j+1 by dsimp only [j]; omega, Nat.pow_succ 2 j] at hH
  have hH' : 2*X ≤ h.key.natAbs := by
    simpa only [X, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hH
  have hR := magKey_lt FTy.f64.fmt r.magnitude
  rw [← mfKeyNatAbs, ← Fl.expField_eq] at hR
  change r.key.natAbs < 2^52*2^r.expField at hR
  have hR' : r.key.natAbs < X := Nat.lt_of_lt_of_le hR
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by dsimp only [j]; omega)))
  let N := h.key+c.key
  have hX : X ≤ N.natAbs := by
    have hpos : (0 : Int) < X := Int.natCast_pos.mpr
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    have hu : N ≤ (N.natAbs : Int) := Int.le_natAbs
    have hd : -N ≤ (N.natAbs : Int) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -N))
    dsimp only [N] at hu hd
    change X ≤ (h.key+c.key).natAbs
    cases hs : h.signbit <;> cases cs : c.signbit
    · have ha := Int.ofNat_natAbs_of_nonneg ((mfKeySign h).2 hs)
      have hc' := Int.ofNat_natAbs_of_nonneg ((mfKeySign c).2 cs)
      omega
    · have ha := Int.ofNat_natAbs_of_nonneg ((mfKeySign h).2 hs)
      have hc' := Int.ofNat_natAbs_of_nonpos ((mfKeySign c).1 cs)
      have hn : ¬(h.key.natAbs ≤ 2*c.key.natAbs ∧ c.key.natAbs ≤ 2*h.key.natAbs) :=
        fun ht => hb ⟨by rw [hs, cs]; decide, ht.1, ht.2⟩
      omega
    · have ha := Int.ofNat_natAbs_of_nonpos ((mfKeySign h).1 hs)
      have hc' := Int.ofNat_natAbs_of_nonneg ((mfKeySign c).2 cs)
      have hn : ¬(h.key.natAbs ≤ 2*c.key.natAbs ∧ c.key.natAbs ≤ 2*h.key.natAbs) :=
        fun ht => hb ⟨by rw [hs, cs]; decide, ht.1, ht.2⟩
      omega
    · have ha := Int.ofNat_natAbs_of_nonpos ((mfKeySign h).1 hs)
      have hc' := Int.ofNat_natAbs_of_nonpos ((mfKeySign c).1 cs)
      omega
  have hXpos : 0 < X := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hN : N ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero] at hX
    omega
  have hEq : r = (Fl.roundRat N FTy.f64.fmt.den (h.signbit && c.signbit) : FV .f64) := by
    simpa only [Bool.false_eq_true, ite_false, Int.one_mul] using fmaAddSubRoundKeys false h c hh hc
  have hfin : (Fl.roundRat N FTy.f64.fmt.den (h.signbit && c.signbit) : FV .f64).isfinite = true :=
    hEq ▸ hr
  have hcap := (fmaFinite64RoundKeyBounds N _ hN hfin).1
  have cap : 2^52*2^2046 = (2:Nat)^2098 := by rw [← Nat.pow_add]
  have hc' : N.natAbs < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
    change N.natAbs < 2^52*2^2046
    rwa [cap]
  have hrep := mfReprKey .f64 X (2^52) j rfl (by decide) (Nat.lt_of_le_of_lt hX hc')
  have hp := (fmaRoundKeyProjection N (h.signbit && c.signbit) hc' hfin X hrep).1 hX
  rw [← hEq] at hp
  omega

open JuliaLean.Proofs.base.math (mfMagKeyNormal) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
private theorem fma64CommonGridOfHeadFields (h l c : FV .f64) :
    let r := add_float h c
    let N := h.key+l.key+c.key-r.key
    r.isfinite = true → 0 < r.expField →
    2^52 ≤ N.natAbs → N.natAbs < 2^(r.expField-1) →
    Fma64CommonGrid h l c := by
  dsimp only
  intro hr hE hNlo hNhi
  let r := add_float h c
  let a := r.frac+2^52
  let k := r.expField-1
  change 0 < r.expField at hE
  obtain ⟨hm, hfrac⟩ := TruncProofs.mag_decomp r
  change r.frac < 2^52 at hfrac
  have hexp := RemainderProofs.finite_exp_lt r hr
  change r.expField < 2047 at hexp
  have hrKey : r.key = signed r.signbit (a*2^k) := by
    unfold Fl.key signed
    rw [hm, mfMagKeyNormal .f64 r.expField r.frac (by omega) hfrac]
    rfl
  exact fma64CommonGridOfHead h l c r.signbit a k
    (by dsimp only [a]; omega) (by dsimp only [a]; omega)
    (by dsimp only [k]; omega) hrKey hNlo hNhi

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.Proofs.base.math (mfReprKey mfRoundKey mfMagZeroOfKey mfValueRepr) in
open JuliaLean.Proofs.base.float in
private theorem fma64FinishCaseOfHead (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h) :
    let ops := fma64Ops m
    let r := add_float h c
    let e := if ops.isless (ops.abs c) (ops.abs h) then
      add_float (sub_float h r) c else add_float (sub_float c r) h
    let s := add_float e l
    r.isfinite = true → 0 < r.expField →
    (r.key ≠ 0 ∧ s.key = e.key+l.key) ∨ Fma64CommonGrid h l c ∨ Fma64UpperCarry h l c := by
  dsimp only
  intro hr hE
  let ops := fma64Ops m
  let r := add_float h c
  let e := if ops.isless (ops.abs c) (ops.abs h) then
    add_float (sub_float h r) c else add_float (sub_float c r) h
  let N := h.key+l.key+c.key-r.key
  let k := r.expField-1
  change r.isfinite = true at hr
  change 0 < r.expField at hE
  have hb := fmaFloat64ResidualBoundByHead h l c hh hc hp hr
  have hbound :
      (∃ M, M < NextProofs.infMag .f64 ∧ magKey FTy.f64.fmt M = N.natAbs) ∨
        Fma64CommonGrid h l c ∨ Fma64UpperCarry h l c := by
    by_cases hsmall : N.natAbs < 2^52
    · exact Or.inl (mfReprKey .f64 N.natAbs N.natAbs 0 (by simp)
        (Nat.lt_trans hsmall (by decide)) (Nat.lt_trans hsmall (by decide)))
    have hNlo : 2^52 ≤ N.natAbs := Nat.le_of_not_gt hsmall
    change 2*N.natAbs ≤ 2^k + 2^(h.expField-1) at hb
    by_cases hEq : N.natAbs = 2^k
    · apply Or.inl
      have hEmax := RemainderProofs.finite_exp_lt r hr
      change r.expField < 2047 at hEmax
      have hcap : N.natAbs < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
        rw [hEq, ← Nat.pow_add]
        change 2^k < 2^2098
        exact Nat.pow_lt_pow_right (by decide) (by dsimp only [k]; omega)
      exact mfReprKey .f64 N.natAbs 1 k (by rw [hEq, Nat.one_mul]) (by decide) hcap
    by_cases hNhi : N.natAbs < 2^k
    · exact Or.inr (Or.inl (fma64CommonGridOfHeadFields h l c hr hE hNlo hNhi))
    let sub := r.signbit != decide (N < 0)
    rcases fmaFloat64HeadExponentOrBalanced h c hh hc hr with hOrd | ⟨hS, hhc, hch⟩
    case inr =>
      apply Or.inl
      have hsum := (fmaBalancedAddKeys h c hh hc hS hhc hch).2
      change r.key = h.key+c.key at hsum
      have he : N = l.key := by dsimp only [N]; omega
      rw [he]
      exact mfValueRepr l hl
    change h.expField ≤ r.expField+1 at hOrd
    have hle : 2^(h.expField-1) ≤ 2*2^k := by
      rw [← Nat.pow_succ']
      apply Nat.pow_le_pow_right (by decide)
      dsimp only [k]
      omega
    have hB : N.natAbs < 2*2^k := by
      have hP := Nat.two_pow_pos k
      omega
    let a := r.frac+2^52
    obtain ⟨hm, hF⟩ := TruncProofs.mag_decomp r
    change r.frac < 2^52 at hF
    have he := RemainderProofs.finite_exp_lt r hr
    change r.expField < 2047 at he
    have hKey : r.key = JuliaLean.Derived.Topic10.Group1.SmallExact.signed r.signbit (a*2^k) := by
      unfold Fl.key JuliaLean.Derived.Topic10.Group1.SmallExact.signed
      rw [hm, JuliaLean.Proofs.base.math.mfMagKeyNormal .f64 r.expField r.frac (by omega) hF]
      rfl
    have hA : 2^52 ≤ a := by dsimp only [a]; omega
    have hA' : a < 2^53 := by dsimp only [a]; omega
    have hK : k < 2046 := by dsimp only [k]; omega
    apply Or.inr
    by_cases hs : sub = true
    · apply Or.inl
      by_cases hlow : 2 ≤ r.frac
      · apply fma64CommonGridOfMargin h l c r.signbit a k hA hA' hK hKey hNlo hB
        change (if sub then 2^52+2 ≤ a else a+2 ≤ 2^53)
        rw [if_pos hs]
        dsimp only [a]
        omega
      · apply fma64CommonGridBelowHead h l c r.signbit a k hA hK hKey hNlo hB hs
        change (r.frac+2^52-2^52)*2^k < N.natAbs
        rw [Nat.add_sub_cancel]
        have hCut := Nat.mul_le_mul_right (2^k) (show r.frac ≤ 1 by omega)
        rw [Nat.one_mul] at hCut
        omega
    · by_cases hup : r.frac+2 ≤ 2^52
      case neg =>
        apply Or.inr
        have ha : a = 2^53-1 := by dsimp only [a]; omega
        have hs' : r.signbit = decide (N < 0) := by
          change ¬(r.signbit != decide (N < 0)) = true at hs
          cases hR : r.signbit <;> cases hN : decide (N < 0) <;> simp_all
        rw [ha, hs'] at hKey
        have hn' : 2^k < N.natAbs := by omega
        exact ⟨k, hK, hNlo, hKey, hn', hB⟩
      apply Or.inl
      apply fma64CommonGridOfMargin h l c r.signbit a k hA hA' hK hKey hNlo hB
      change (if sub then 2^52+2 ≤ a else a+2 ≤ 2^53)
      rw [if_neg hs]
      dsimp only [a]
      omega
  rcases hbound with hExact | hgrid
  case inr => exact Or.inr hgrid
  left
  refine ⟨?_, ?_⟩
  · intro hz
    have hm := mfMagZeroOfKey r hz
    rw [Fl.expField_eq, hm] at hE
    simp at hE
  obtain ⟨hef, hek⟩ := fmaFloat64OrderedErrorFinite m h c hh hc hr
  change e.isfinite = true at hef
  change e.key = h.key+c.key-r.key at hek
  have hN : e.key+l.key = N := by dsimp only [N]; omega
  change (add_float e l).key = e.key+l.key
  have hsum := fmaAddSubRoundKeys false e l hef hl
  simp only [Bool.false_eq_true, ite_false, Int.one_mul] at hsum
  rw [hsum, hN]
  exact (mfRoundKey .f64 N 1074 _ N rfl hExact).2

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fmaEmulatedFinish) in
open JuliaLean.Proofs.base.math (mfKeySign) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
private theorem fmaFloat64FinishOfExactNonzeroHead (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hh₀ : h.key ≠ 0) (hc₀ : c.key ≠ 0) (hr : (add_float h c).isfinite = true)
    (hk : (add_float h c).key = h.key+c.key) :
    fmaEmulatedFinish (fma64Ops m) h l c =
      Fl.roundRat (h.key+l.key+c.key) FTy.f64.fmt.den false := by
  let r := add_float h c
  let N := h.key+l.key+c.key
  change r.key = h.key+c.key at hk
  have hsum : r.key+l.key = N := by dsimp only [N]; omega
  rw [fmaFinishExactHead m h l c hh hl hc hh₀ hc₀ hr hk]
  have ha := fmaAddSubRoundKeys false r l hr hl
  simp only [Bool.false_eq_true, ite_false, Int.one_mul, hsum] at ha
  rw [ha]
  change (Fl.roundRat N FTy.f64.fmt.den (r.signbit && l.signbit) : FV .f64) = _
  by_cases hn : N = 0
  · have hsign : (r.signbit && l.signbit) = false := by
      by_cases h0 : r.key = 0
      · have hz := fmaAddOfCancelKeys h c hh hc hc₀ (hk.symm.trans h0)
        change r = Fl.zero false at hz
        rw [hz, show (Fl.zero false : FV .f64).signbit = false by decide, Bool.false_and]
      · cases hR : r.signbit <;> cases hL : l.signbit <;> try rfl
        have hrNeg := (mfKeySign r).1 hR
        have hlNeg := (mfKeySign l).1 hL
        omega
    rw [hsign]
  · exact floatCheckFlRoundRatZeroSign _ _ _ _ false hn

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fmaEmulatedFinish fma_correction) in
open JuliaLean.Proofs.base.math (mfKeySign) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
private theorem fmaFloat64FinishFromCase (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h) :
    let ops := fma64Ops m
    let r := add_float h c
    let e := if ops.isless (ops.abs c) (ops.abs h) then
      add_float (sub_float h r) c else add_float (sub_float c r) h
    let s := add_float e l
    r.isfinite = true →
    ((r.key ≠ 0 ∧ s.key = e.key+l.key) ∨ Fma64CommonGrid h l c ∨
      0 < r.expField) →
    fmaEmulatedFinish ops h l c = Fl.roundRat (h.key+l.key+c.key) FTy.f64.fmt.den false := by
  dsimp only
  intro hr hcase
  let ops := fma64Ops m
  let r := add_float h c
  let e := if ops.isless (ops.abs c) (ops.abs h) then
    add_float (sub_float h r) c else add_float (sub_float c r) h
  let s := add_float e l
  have hcase' : (r.key ≠ 0 ∧ s.key = e.key+l.key) ∨ Fma64CommonGrid h l c ∨ Fma64UpperCarry h l c := by
    rcases hcase with h | h | hE
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact fma64FinishCaseOfHead m _ l c hh hl hc hp hr hE
  rcases hcase' with ⟨hr₀, hsk⟩ | hgrid | hUpper
  · have hs : s.isfinite = true := (fmaFloat64CorrectionSumBound m h l c hh hl hc hp hr).1
    have ⟨_, hek⟩ := fmaFloat64OrderedErrorFinite m h c hh hc hr
    change e.key = h.key+c.key-r.key at hek
    have hsKey : s.key = h.key+l.key+c.key-r.key := by omega
    have hcorr : fma_correction ops h l c r = s := by
      have hf := fmaFloat64CorrectionFromKey m h l c hh hl hc hr hs
      change fma_correction ops h l c r =
        (if decide (s.key ≠ h.key+l.key+c.key-r.key) && decide ((ops.bits s).val % 2 = 0)
          then _ else s) at hf
      have hn : ¬s.key ≠ h.key+l.key+c.key-r.key := fun he => he hsKey
      simpa only [decide_eq_false hn, Bool.false_and, Bool.false_eq_true, ite_false] using hf
    change ops.add r (fma_correction ops h l c r) = _
    rw [hcorr]
    change add_float r s = _
    have ha := fmaAddSubRoundKeys false r s hr hs
    simp only [Bool.false_eq_true, ite_false, Int.one_mul] at ha
    rw [ha]
    have hsum : r.key+s.key = h.key+l.key+c.key := by omega
    by_cases hn : r.key+s.key = 0
    · have hsign : (r.signbit && s.signbit) = false := by
        cases hrS : r.signbit <;> cases hsS : s.signbit <;> try rfl
        have hrK := (mfKeySign r).1 hrS
        have hsK := (mfKeySign s).1 hsS
        omega
      rw [hsign, hsum]
    · rw [floatCheckFlRoundRatZeroSign _ _ _ _ false hn, hsum]
  · obtain ⟨sgn, a, k, hrKey, hn, hj, hsub, hv, hw', hvCap, hwCap, hvGrid, hwGrid⟩ := hgrid
    exact fmaFloat64FinishOnCommonGrid m h l c hh hl hc hp sgn a k hr hrKey hn hj
      hsub hv hw' hvCap hwCap hvGrid hwGrid
  · exact fmaFloat64FinishOfUpperCarry m h l c hh hl hc hp hr hUpper

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fmaEmulatedFinish) in
open JuliaLean.Proofs.base.math (mfMagZeroOfKey) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
private theorem fmaFloat64FinishOfFiniteHead (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h)
    (hn : h.key+l.key ≠ 0) (hr : (add_float h c).isfinite = true) :
    fmaEmulatedFinish (fma64Ops m) h l c =
      Fl.roundRat (h.key+l.key+c.key) FTy.f64.fmt.den false := by
  by_cases he : 0 < (add_float h c).expField
  · exact fmaFloat64FinishFromCase m h l c hh hl hc hp hr (Or.inr (Or.inr he))
  have hh₀ : h.key ≠ 0 := by
    intro hk
    have hE : h.expField = 0 := by rw [Fl.expField_eq, mfMagZeroOfKey h hk]; decide
    have hf : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64).isfinite = true := hp.symm ▸ hh
    have hb := fmaFloat64ErrorByRoundedExponent (h.key+l.key) h.signbit hf
    dsimp only at hb
    rw [hp, hE, show (0:Nat)-1 = 0 by decide, Nat.pow_zero] at hb
    omega
  by_cases hc₀ : c.key = 0
  · have hhZ : h.iszero = false := by
      cases hz : h.iszero
      · rfl
      · exact (hh₀ (JuliaLean.Proofs.base.float.FloatRoundDirections.finite_zero_key h hz)).elim
    have hcZ : c.iszero = true := by simp only [Fl.iszero, mfMagZeroOfKey c hc₀, beq_self_eq_true]
    have hf : fmaEmulatedFinish (fma64Ops m) h l c = add_float h l := by
      calc
        _ = fmaEmulatedFinish (fma64Ops m) h l (Fl.zero c.signbit) :=
          congrArg (fmaEmulatedFinish (fma64Ops m) h l) (fmaZeroRepr .f64 c hcZ)
        _ = _ := fmaFinishZeroAddend m h l c.signbit hh hl hhZ
    rw [hf, hc₀, Int.add_zero]
    have ha := fmaAddSubRoundKeys false h l hh hl
    simp only [Bool.false_eq_true, ite_false, Int.one_mul] at ha
    exact ha.trans (floatCheckFlRoundRatZeroSign _ _ _ _ false hn)
  exact fmaFloat64FinishOfExactNonzeroHead m h l c hh hl hc hh₀ hc₀ hr
    (fmaFloat64HeadExactAtBottom h c hh hc hr (by omega))

open JuliaLean.Bindings.base.math (Machine fma64Ops cmpZero64) in
open JuliaLean.base.floatfuncs (fma_correction fmaEmulatedFinish) in
open JuliaLean.Proofs.base.math (mfKeyNatAbs mfReprKey) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs) in
open JuliaLean.Proofs.base.floatfuncs (roundOddQuotient) in
private theorem fmaFloat64TailDirectionOfFiniteHead (m : Machine) (h l c : FV .f64)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hc : c.isfinite = true)
    (hp : (Fl.roundRat (h.key+l.key) (2^1074) h.signbit : FV .f64) = h)
    (hr : (add_float h c).isfinite = true) :
    let r := add_float h c
    let v := fmaEmulatedFinish (fma64Ops m) h l c
    let adj := fma_correction (fma64Ops m) h l c r
    let t := add_float (sub_float r v) adj
    let N := h.key+l.key+c.key
    N ≠ 0 → N.natAbs < 2^52*2^2046 → v.isfinite = true →
    v = Fl.roundRat N FTy.f64.fmt.den false →
    (cmpZero64 t).val = (N-v.key).sign := by
  dsimp only
  intro hn hcap hv hvEq
  let r := add_float h c
  let v := fmaEmulatedFinish (fma64Ops m) h l c
  let adj := fma_correction (fma64Ops m) h l c r
  let t := add_float (sub_float r v) adj
  let N := h.key+l.key+c.key
  let M := N-r.key
  change (cmpZero64 t).val = (N-v.key).sign
  have exactHead (he : r.key = h.key+c.key) : (cmpZero64 t).val = (N-v.key).sign := by
    obtain ⟨hf, hk, hz⟩ := fmaFloat64TailOfExactHead m h l c hh hl hc hp hr he hv hn
    rw [fmaCmpZero64OfKey t hf hz, hk]
  by_cases hrE : r.expField ≤ 1
  · exact exactHead (fmaFloat64HeadExactAtBottom h c hh hc hr hrE)
  rcases fmaFloat64HeadExponentOrBalanced h c hh hc hr with hOrd | ⟨hS, hhc, hch⟩
  case inr => exact exactHead (fmaBalancedAddKeys h c hh hc hS hhc hch).2
  let k := r.expField-1
  let G : Nat := 2^k
  have hG : 0 < G := Nat.two_pow_pos _
  have hRlo := magKey_ge FTy.f64.fmt r.magnitude (by rw [← Fl.expField_eq]; omega)
  rw [← mfKeyNatAbs, ← Fl.expField_eq] at hRlo
  change 2^52*G ≤ r.key.natAbs at hRlo
  have hr₀ : r.key ≠ 0 := by
    have := Nat.mul_pos (show 0 < 2^52 by decide) hG
    omega
  have finish (hf : adj.isfinite = true) (ho : adj.key.natAbs ≤ r.key.natAbs) :
      (cmpZero64 t).val = (r.key+adj.key-v.key).sign := by
    obtain ⟨hf', hk, hz⟩ := fmaFloat64FinishResidual m r adj hr hf hr₀ ho hv
    change t.key = r.key+adj.key-v.key at hk
    rw [fmaCmpZero64OfKey t hf' hz, hk]
  by_cases hsmall : M.natAbs < 2^52
  · obtain ⟨hf, hk⟩ := (fmaFloat64CorrectionExactOrOdd m h l c hh hl hc hp hr).1 hsmall
    change adj.key = M at hk
    have hR : 2^52 ≤ r.key.natAbs := Nat.le_trans (by omega) hRlo
    rw [finish hf (by rw [hk]; omega), hk, show r.key+M-v.key = N-v.key by dsimp only [M]; omega]
  have hM : 2^52 ≤ M.natAbs := Nat.le_of_not_gt hsmall
  have hM₀ : M ≠ 0 := by omega
  have hH : 2^(h.expField-1) ≤ 2*G := by
    change 2^(h.expField-1) ≤ 2*2^k
    rw [← Nat.pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    change h.expField ≤ r.expField+1 at hOrd
    dsimp only [k]
    omega
  have hErr := fmaFloat64ResidualBoundByHead h l c hh hc hp hr
  change 2*M.natAbs ≤ G + 2^(h.expField-1) at hErr
  have hB : M.natAbs < 2*G := by omega
  have hLog : M.natAbs.log2 < k+1 := (Nat.log2_lt (by omega)).mpr (by
    change M.natAbs < 2*2^k at hB
    rwa [← Nat.pow_succ'] at hB)
  let j := M.natAbs.log2-52
  have hJ : j+1 ≤ k-1 := by
    have := (Nat.le_log2 (by omega : M.natAbs ≠ 0)).mpr hM
    dsimp only [j]
    omega
  let g : Nat := 2^(k-1)
  let X : Nat := 2^52*g
  have hG' : G = 2*g := by
    change 2^k = 2*2^(k-1)
    rw [← Nat.pow_succ', show (k-1).succ = k by omega]
  have hX : X ≤ N.natAbs := by
    have hTri := Int.natAbs_add_le N (-M)
    rw [show N + -M = r.key by dsimp only [M]; omega, Int.natAbs_neg] at hTri
    change 2^52*g ≤ N.natAbs
    rw [hG', Nat.mul_comm 2 g, ← Nat.mul_assoc] at hRlo
    rw [hG'] at hB
    have hg : 0 < g := Nat.two_pow_pos _
    omega
  have hk : k < 2046 := by
    have he := RemainderProofs.finite_exp_lt r hr
    change r.expField < 2047 at he
    dsimp only [k]
    omega
  have hXR : ∃ B, B < NextProofs.infMag .f64 ∧ magKey FTy.f64.fmt B = X := by
    apply mfReprKey .f64 X (2^52) (k-1) rfl (by decide)
    change 2^52*2^(k-1) < 2^52*2^2046
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by omega)) (by decide)
  have hvAbs := (fmaRoundKeyProjection (T := .f64) N false hcap (hvEq ▸ hv) X hXR).1 hX
  rw [← hvEq] at hvAbs
  have hvE : k ≤ v.expField := by
    apply Nat.le_of_not_gt
    intro h
    have ht := magKey_lt FTy.f64.fmt v.magnitude
    rw [← mfKeyNatAbs, ← Fl.expField_eq] at ht
    change v.key.natAbs < 2^52*2^v.expField at ht
    have hL : 2^52*2^v.expField ≤ X :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.not_lt_of_ge hvAbs) (Nat.lt_of_lt_of_le ht hL)
  obtain ⟨hf, hAdjKey⟩ := fmaFloat64CorrectionNormalKey m h l c hh hl hc hp hr hM
  change adj.key = signed (decide (M < 0)) (roundOddQuotient M.natAbs (2^j)*2^j) at hAdjKey
  have hAdjB : adj.key.natAbs < 2*G := by
    rw [hAdjKey, signed_natAbs]
    exact (fma64OddMagnitudeCut M.natAbs j k 2 (by omega)).2.mpr hB
  have hGrid := Int.dvd_sub (fmaFloatKeyGrid v (k-1) (by omega))
    (fmaFloatKeyGrid r (k-1) (by dsimp only [k]; omega))
  rw [finish hf (by omega), show r.key+adj.key-v.key = adj.key-(v.key-r.key) by omega, hAdjKey]
  rw [fma64SignedOddCut M (v.key-r.key) j (k-1) hM₀ hGrid hJ]
  rw [show M-(v.key-r.key) = N-v.key by dsimp only [M]; omega]

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (two_mul_Float64) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
private theorem fmaFloat64SplitHeadRounded (m : Machine) (x y : FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hx₀ : x.key ≠ 0) (hy₀ : y.key ≠ 0) :
    let p := two_mul_Float64 (fma64Ops m) x y
    (p.1.key+p.2.key)*((2^1074 : Nat) : Int) = x.key*y.key →
    (Fl.roundRat (p.1.key+p.2.key) (2^1074) p.1.signbit : FV .f64) = p.1 := by
  dsimp only
  intro hk
  let p := two_mul_Float64 (fma64Ops m) x y
  let F := FTy.f64.fmt.den
  change (p.1.key+p.2.key)*(F : Int) = x.key*y.key at hk
  have hn : p.1.key+p.2.key ≠ 0 := by
    intro h
    rw [h, Int.zero_mul] at hk
    exact Int.mul_ne_zero hx₀ hy₀ hk.symm
  let σ := x.signbit != y.signbit
  calc
    _ = Fl.roundRat (p.1.key+p.2.key) F σ := floatCheckFlRoundRatZeroSign _ _ _ _ σ hn
    _ = Fl.roundRat ((p.1.key+p.2.key)*(F : Int)) (F*F) σ :=
      (roundRat_common_factor _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)).symm
    _ = mul_float x y := by rw [hk]; exact (fmaMulRoundKeys x y hx hy).symm
    _ = _ := (fmaTwoMulHigh (fma64Ops m) x y).symm

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed_natAbs) in
private theorem fma64FiniteKeyTop (x : FV .f64) (hx : x.isfinite = true) :
    x.key.natAbs ≤ (2^53-1)*2^2045 := by
  by_cases he : x.expField = 0
  · have hb := magKey_lt FTy.f64.fmt x.magnitude
    rw [← mfKeyNatAbs, ← Fl.expField_eq, he, Nat.pow_zero, Nat.mul_one] at hb
    change x.key.natAbs < 2^52 at hb
    exact Nat.le_trans (Nat.le_of_lt hb) (by decide)
  rw [fmaNormalFloat64Key x he, signed_natAbs]
  have hfrac : x.frac < 2^52 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hE := RemainderProofs.finite_exp_lt x hx
  change x.expField < 2047 at hE
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Proofs.RemainingGaps.RationalFinite (maxFiniteMagnitude roundRat_finite_of_maxFiniteBound) in
private theorem fmaLdexp64FiniteNonpositive (m : Machine) (z : FV .f64) (e : Int)
    (hz : z.isfinite = true) (he : e ≤ 0) : (ldexp64 m z e).isfinite = true := by
  rw [fmaLdexp64Key m z e hz, show e.toNat = 0 by omega, Nat.pow_zero, Int.natCast_one, Int.mul_one]
  apply roundRat_finite_of_maxFiniteBound .f64 _ _ _
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have hM : 2^1074*maxFiniteMagnitude .f64 = (2^53-1)*2^2045 := by
    change 2^1074*((2^53-1)*2^971) = (2^53-1)*2^2045
    rw [Nat.mul_left_comm (2^1074) (2^53-1), ← Nat.pow_add]
  have ho := fma64FiniteKeyTop z hz
  rw [← hM] at ho
  refine Nat.le_trans ho (Nat.mul_le_mul_right _ ?_)
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_gt_iff) in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundRat_finite_of_exponent) in
open JuliaLean.Proofs.RemainingGaps.RationalFinite (packRounded_finite_no_carry) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow) in
set_option maxHeartbeats 4800000 in
private theorem fma64RoundBelowOverflow (N : Int) (z : Bool)
    (hN : N.natAbs < (2^53-1)*2^2045+2^2044) :
    (Fl.roundRat N (2^1074) z : FV .f64).isfinite = true := by
  by_cases hn : N = 0
  · rw [hn, fmaRoundExactZero _ _ (Nat.two_pow_pos _)]
    exact (fmaZeroParts .f64 z).2.2.1
  have hn₀ : N.natAbs ≠ 0 := by omega
  by_cases hSmall : N.natAbs.log2 < 2097
  · apply roundRat_finite_of_exponent .f64 _ _ _ (Nat.two_pow_pos _)
    change Fl.floorLog2Rat N.natAbs (2^1074)+1 < 1024
    rw [floorLog2Rat_pow _ _ hn₀]
    omega
  let g : Nat := 2^2044
  have hg : 2^2045 = 2*g := by
    change 2^(Nat.succ 2044) = 2*2^2044
    rw [Nat.pow_succ']
  have hg₀ : 0 < g := Nat.two_pow_pos _
  change N.natAbs < (2^53-1)*2^2045+g at hN
  rw [hg] at hN
  have hN' : N.natAbs < 2^2098 := by
    have hPow : (2:Nat)^2098 = 2^53*(2*g) :=
      (Nat.pow_add 2 53 2045).trans (congrArg (2^53 * ·) hg)
    exact hPow.symm ▸ (show N.natAbs < 2^53*(2*g) by omega)
  have hCap : N.natAbs < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
    rw [← Nat.pow_add]
    exact hN'
  have hLog := (Nat.log2_lt hn₀).2 hN'
  let j := N.natAbs.log2-52
  let s := decide (N < 0)
  have hPack := fmaRoundKeyPacked (T := .f64) N z hn hCap
  change (Fl.roundRat N (2^1074) z : FV .f64) =
    Fl.packRounded s (rq N.natAbs (2^j)) ((j : Int)-1074) at hPack
  rw [hPack]
  have he : j = 2045 := by dsimp only [j]; omega
  apply packRounded_finite_no_carry .f64 s (rq N.natAbs (2^j)) ((j : Int)-1074)
  · change rq N.natAbs (2^j) < 2^53
    rw [he]
    have h : ¬(2^53-1 < rq N.natAbs (2^2045)) := by
      rw [hg, rq_gt_iff N.natAbs (2*g) (2^53-1) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))]
      omega
    omega
  · change -1074 ≤ (j : Int)-1074
    omega
  · change (j : Int)-1074+1023+52 < 2047
    omega

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_gt_iff) in
private theorem fma64RqNearExact (n d a : Nat) (hd : 0 < d)
    (hl : 2*(a*d) < 2*n+d) (hh : 2*n < 2*(a*d)+d) :
    rq n d = a := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    change ¬ a < rq n d
    rw [rq_gt_iff n d a hd, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  by_cases ha : a = 0
  · simp only [ha, Nat.zero_le]
  have ha' : a = (a-1).succ := by omega
  have h := (rq_gt_iff n d (a-1) hd).mpr
  have hId : (2*(a-1)+1)*d+d = 2*(a*d) := by
    calc
      _ = (2*(a-1)+1+1)*d := (by rw [Nat.add_mul, Nat.one_mul] : (2*(a-1)+1+1)*d = (2*(a-1)+1)*d+d).symm
      _ = (2*a)*d := by rw [show 2*(a-1)+1+1 = 2*a by omega]
      _ = _ := by rw [Nat.mul_assoc]
  have h' := h (Or.inl (by omega))
  omega

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.base.math (mfKeyNatAbs mfReprKey) in
private theorem fma64NextSmall (x : FV .f64) (K : Nat) (d : Bool)
    (hx : x.isfinite = true) (hK : K+1 < 2098) (hk : x.key.natAbs ≤ 2^K) :
    let v := nextfloat_step x (JInt.lit .i64 (if d then -1 else 1))
    v.isfinite = true ∧ v.key.natAbs ≤ 2^(K+1) := by
  dsimp only
  have hP : 2^(K+1) < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) hK
  obtain ⟨M, hM, hMK⟩ := mfReprKey .f64 (2^(K+1)) 1 (K+1) (by simp only [Nat.one_mul]) (by decide) hP
  have hm : x.magnitude < M := by
    apply Nat.lt_of_not_ge
    intro h
    have hLe := magKey_mono FTy.f64.fmt h
    rw [hMK, ← mfKeyNatAbs] at hLe
    exact (Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) (Nat.lt_succ_self K)))
      (Nat.le_trans hLe hk)
  have enc (s : Bool) (n : Nat) (hn : n ≤ M) :
      (NextProofs.encode .f64 s n).isfinite = true ∧ (NextProofs.encode .f64 s n).key.natAbs ≤ 2^(K+1) := by
    have hmn : n < NextProofs.infMag .f64 := Nat.lt_of_le_of_lt hn hM
    have he := NextProofs.mag_encode .f64 s (Nat.lt_trans hmn (NextProofs.infMag_lt_signMask .f64))
    refine ⟨(TruncProofs.isfinite_iff_mag _).mpr (he.symm ▸ hmn), ?_⟩
    rw [mfKeyNatAbs, he, ← hMK]
    exact magKey_mono _ hn
  have hnext : nextfloat_step x (JInt.lit .i64 (if d then -1 else 1)) = NextProofs.nextSpec x d 1 := by
    rw [NextProofs.nextfloat_step_eq]
    cases d <;> rfl
  rw [hnext]
  simp only [NextProofs.nextSpec, approxFiniteNotNan hx, Bool.false_eq_true, ite_false, NextProofs.walk]
  split
  · split <;> apply enc <;> omega
  · apply enc
    exact Nat.le_trans (Nat.min_le_left _ _) (by omega)

private theorem fma64NearGridExponent (l d g : Nat)
    (hlo : d ≤ l+1) (hhi : l < 53+g+d) (hg : g < 2046) :
    (l : Int)-d-1074 < 1024 ∧ -1076 ≤ (l : Int)-d-1074 ∧
      max ((l : Int)-d-1074-52) (-1074) = -1074+((l-(52+d) : Nat) : Int) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [Int.max_def]
  split <;> omega

open JuliaLean.Proofs.base.float (magKey_lt) in
open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed_natAbs log2_mul_pow) in
private theorem fma64KeyGridExponent (z : FV .f64) (hz : z.key ≠ 0) :
    z.key.natAbs.log2-52 = z.expField-1 := by
  by_cases he : z.expField = 0
  · have hZ := magKey_lt FTy.f64.fmt z.magnitude
    rw [← mfKeyNatAbs, ← Fl.expField_eq, he, Nat.pow_zero, Nat.mul_one] at hZ
    change z.key.natAbs < 2^52 at hZ
    have H := (Nat.log2_lt (Int.natAbs_ne_zero.mpr hz)).mpr hZ
    rw [he, Nat.zero_sub]
    exact Nat.sub_eq_zero_of_le (Nat.le_of_lt H)
  rw [fmaNormalFloat64Key z he, signed_natAbs, log2_mul_pow _ _ (by omega)]
  have hF : z.frac < 2^52 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hL : (z.frac+2^52).log2 = 52 := (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
  rw [hL, Nat.add_sub_cancel_left]

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.base.math (mfKeyNatAbs mfSignOfKey mfRoundRatOfKey mfFiniteKeyMax) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
private theorem fma64PackAtKeyGrid (z : FV .f64) (hz : z.isfinite = true) (hz₀ : z.key ≠ 0) :
    let g := z.expField-1
    z = Fl.packRounded z.signbit (rq z.key.natAbs (2^g)) ((g : Int)-1074) := by
  have hM : z.magnitude ≠ 0 := by
    intro h
    apply hz₀
    have H := mfKeyNatAbs z
    rw [h, magKey_zero] at H
    exact Int.natAbs_eq_zero.mp H
  have hEq := mfRoundRatOfKey .f64 z.key 1074 z.signbit z.signbit z.magnitude hM
    ((TruncProofs.isfinite_iff_mag z).mp hz) (by rfl)
  unfold NextProofs.encode at hEq
  rw [show (if z.signbit then NextProofs.signMask .f64 else 0)+z.magnitude = z.toBits from (Fl.bits_split z).1.symm,
    approxOfBits] at hEq
  have hb := mfFiniteKeyMax z hz
  rw [← mfKeyNatAbs] at hb
  have hRef := fmaRoundKeyPacked (T := .f64) z.key z.signbit hz₀ hb
  change (Fl.roundRat z.key (2^1074) z.signbit : FV .f64) =
    Fl.packRounded (decide (z.key < 0)) (rq z.key.natAbs (2^(z.key.natAbs.log2-52)))
      ((↑(z.key.natAbs.log2-52) : Int)-1074) at hRef
  rw [hEq, ← mfSignOfKey z hM, fma64KeyGridExponent z hz₀] at hRef
  exact hRef

open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
private theorem fma64PackAtFinerGrid (s : Bool) (A Z j g : Nat)
    (hgrid : Z = A*2^j) (he : j+1 = g) (hlo : 2^52*2^g ≤ Z)
    (hhi : A ≤ 2^53) (hg : g < 2046) :
    (Fl.packRounded s A ((j : Int)-1074) : FV .f64) =
      Fl.packRounded s (rq Z (2^g)) ((g : Int)-1074) := by
  have hg' : 2^g = 2*2^j := by rw [← he, Nat.pow_succ' (m := 2) (n := j)]
  have hp : 2^52*2^g = 2^53*2^j := by rw [hg', ← Nat.mul_assoc]
  rw [hp, hgrid] at hlo
  have hA : A = 2^53 := Nat.le_antisymm hhi ((Nat.mul_le_mul_right_iff (Nat.two_pow_pos j)).mp hlo)
  have hZ : Z = 2^52*2^g := by rw [hp, hgrid, hA]
  have hq : rq Z (2^g) = 2^52 := by rw [hZ]; exact Fl.roundQuotient_exact _ _ (Nat.two_pow_pos _)
  rw [hA, hq]
  have H := (fmaNormalCarry .f64 s ((j : Int)-1074)
    (by change 0 ≤ (j : Int)-1074+1023+52; omega)
    (by change (j : Int)-1074+1+1023+52 < 2047; omega)).1
  change (Fl.packRounded s (2*2^52) ((j : Int)-1074) : FV .f64) =
    Fl.packRounded s (2^52) ((j : Int)-1074+1) at H
  rw [show (2 : Nat)*2^52 = 2^53 by decide] at H
  simpa only [show (j : Int)-1074+1 = (g : Int)-1074 by omega] using H

private theorem fma64NearFineGridBound (n j d g : Nat) (hn : n ≠ 0) (he : j+1 = g)
    (hj : j = n.log2-(52+d)) (hlo : 52+(g-1)+d ≤ n.log2) :
    n < 2^53*(2^d*2^j) := by
  have h : n.log2.succ = 53+(d+j) := by omega
  have H := (Nat.log2_lt hn).mp (Nat.lt_succ_self n.log2)
  rw [h, Nat.pow_add 2 53 (d+j), Nat.pow_add 2 d j] at H
  exact H

open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs floorLog2Rat_pow) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_upper_bound) in
open JuliaLean.Proofs.base.math (mfKeyNatAbs mfKeySign) in
open JuliaLean.Proofs.base.float in
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 50000 in
private theorem fma64RoundNearDyadic (z : FV .f64) (N : Int) (d : Nat) (s : Bool)
    (hz : z.isfinite = true) (hz₀ : z.key ≠ 0)
    (hDist : 4*(N-z.key*((2^d : Nat) : Int)).natAbs < 2^d*2^(z.expField-1)) :
    (Fl.roundRat N (2^1074*2^d) s : FV .f64) = z := by
  let Z := z.key.natAbs
  let n := N.natAbs
  let D : Nat := 2^d
  let g := z.expField-1
  let G : Nat := 2^g
  let E := (N-z.key*(D : Int)).natAbs
  have hG : 0 < G := Nat.two_pow_pos _
  have hD : 0 < D := Nat.two_pow_pos _
  have hzA : 0 < Z := by dsimp only [Z]; omega
  have hZG : G ≤ Z := by
    by_cases he : z.expField = 0
    · dsimp only [G, g]; rw [he, Nat.zero_sub, Nat.pow_zero]; omega
    rw [show Z = _ from by unfold Z; rw [fmaNormalFloat64Key z he, signed_natAbs]]
    exact Nat.le_mul_of_pos_left _ (by have := Nat.two_pow_pos 52; omega)
  have hE : 4*E < G*D := by simpa only [E, G, D, g, Nat.mul_comm] using hDist
  have hZG' := Nat.mul_le_mul_right D hZG
  have hTri₁ := Int.natAbs_add_le (N-z.key*(D : Int)) (z.key*(D : Int))
  have hTri₂ := Int.natAbs_add_le N (-(N-z.key*(D : Int)))
  rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at hTri₁
  rw [show N + -(N-z.key*(D : Int)) = z.key*(D : Int) by omega, Int.natAbs_neg,
    Int.natAbs_mul, Int.natAbs_natCast] at hTri₂
  change n ≤ E+Z*D at hTri₁
  change Z*D ≤ n+E at hTri₂
  have hD' : D ≤ Z*D := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right D (show 1 ≤ Z by omega)
  have hTwo : D ≤ 2*n := by omega
  have hn : n ≠ 0 := by omega
  have hN : N ≠ 0 := by omega
  have hs : signed z.signbit n = N := by
    have hDiff : N-z.key*(D : Int) ≤ (E : Int) := Int.le_natAbs
    have hDiff' : -(N-z.key*(D : Int)) ≤ ((-(N-z.key*(D : Int))).natAbs : Int) := Int.le_natAbs
    rw [Int.natAbs_neg] at hDiff'
    change N-z.key*(D : Int) ≤ (E : Int) at hDiff
    change -(N-z.key*(D : Int)) ≤ (E : Int) at hDiff'
    cases hs : z.signbit
    · have hk := Int.ofNat_natAbs_of_nonneg ((mfKeySign z).2 hs)
      change (Z : Int) = z.key at hk
      rw [← hk, ← Int.natCast_mul] at hDiff hDiff'
      exact Int.ofNat_natAbs_of_nonneg (by omega)
    · have hk := Int.ofNat_natAbs_of_nonpos ((mfKeySign z).1 hs)
      change (Z : Int) = -z.key at hk
      have hK : z.key*(D : Int) = -((Z*D : Nat) : Int) := by rw [Int.natCast_mul, hk, Int.neg_mul, Int.neg_neg]
      rw [hK] at hDiff hDiff'
      have := Int.ofNat_natAbs_of_nonpos (show N ≤ 0 by omega)
      change -(n : Int) = N
      omega
  have hStep : Z+G ≤ 2^(53+g) := by
    rw [Nat.pow_add]
    by_cases he : z.expField = 0
    · have hB := magKey_lt FTy.f64.fmt z.magnitude
      rw [← mfKeyNatAbs, ← Fl.expField_eq, he, Nat.pow_zero, Nat.mul_one] at hB
      change Z < 2^52 at hB
      dsimp only [G, g]
      rw [he, Nat.zero_sub, Nat.pow_zero, Nat.mul_one]
      omega
    have hZ : Z = (z.frac+2^52)*G := by unfold Z; rw [fmaNormalFloat64Key z he, signed_natAbs]
    have hStepEq : (z.frac+2^52+1)*G = (z.frac+2^52)*G+G := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hZ, ← hStepEq]
    exact Nat.mul_le_mul_right G (by have h : z.frac < 2^52 := Nat.mod_lt _ (Nat.two_pow_pos _); omega)
  have hTop : n.log2 < 53+g+d := by
    apply (Nat.log2_lt hn).mpr
    rw [Nat.pow_add]
    change n < 2^(53+g)*D
    have hS := Nat.mul_le_mul_right D hStep
    rw [Nat.add_mul] at hS
    change Z*D+G*D ≤ 2^(53+g)*D at hS
    omega
  have hBot : 0 < g → 52+(g-1)+d ≤ n.log2 := by
    intro hg
    apply (Nat.le_log2 hn).mpr
    rw [Nat.pow_add, Nat.pow_add]
    have hZ := magKey_ge FTy.f64.fmt z.magnitude (by rw [← Fl.expField_eq]; dsimp only [g] at hg; omega)
    rw [← mfKeyNatAbs, ← Fl.expField_eq] at hZ
    change 2^52*G ≤ Z at hZ
    have hS := Nat.mul_le_mul_right D hZ
    let G' : Nat := 2^(g-1)
    have he : G = 2*G' := by
      change 2^g = 2*2^(g-1)
      rw [← Nat.pow_succ', show (g-1).succ = g by omega]
    have hpp : 0 < G'*D := Nat.mul_pos (Nat.two_pow_pos _) hD
    rw [he] at hS hE
    change 2^52*G'*D ≤ n
    have h₁ : 2^52*(2*G')*D = 2*(2^52*(G'*D)) := by ac_rfl
    have h₂ : 2*G'*D = 2*(G'*D) := by ac_rfl
    rw [h₁] at hS
    rw [h₂] at hE
    rw [Nat.mul_assoc]
    omega
  let j := n.log2-(52+d)
  have hj₁ : j ≤ g := by dsimp only [j]; omega
  have hj₂ : g ≤ j+1 := by
    by_cases hg : 0 < g
    · have := hBot hg
      dsimp only [j]
      omega
    · omega
  obtain ⟨a, ha⟩ := fmaFloatKeyGrid z j hj₁
  have hZA : Z = a.natAbs*2^j := by
    have h := congrArg Int.natAbs ha
    simpa only [Z, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm] using h
  let A := a.natAbs
  let P : Nat := D*2^j
  have hP : 0 < P := Nat.mul_pos hD (Nat.two_pow_pos _)
  have hAP : A*P = Z*D := by rw [hZA]; dsimp only [A, P]; ac_rfl
  have hGP : G*D ≤ 2*P := by
    dsimp only [G, P]
    rw [show 2*(D*2^j) = 2^(j+1)*D by rw [Nat.pow_succ']; ac_rfl]
    exact Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) hj₂)
  have hq : rq n P = A := fma64RqNearExact n P A hP
    (by rw [hAP]; omega) (by rw [hAP]; omega)
  have hnlo : d ≤ n.log2+1 := by
    have H := (Nat.le_log2 (n := 2*n) (by omega)).mpr hTwo
    rwa [Nat.log2_two_mul hn] at H
  have hzExp := RemainderProofs.finite_exp_lt z hz
  change z.expField < 2047 at hzExp
  have hJmax : g < 2046 := by dsimp only [g]; omega
  have hLog : Fl.floorLog2Rat n (D*2^1074) = (n.log2 : Int)-d-1074 := by
    dsimp only [D]
    rw [← Nat.pow_add, floorLog2Rat_pow _ _ hn]
    omega
  have hp := fmaRoundRatOnCoarseGrid FTy.f64.fmt z.signbit n D (-1074) j (by omega) hD
  dsimp only at hp
  simp only [show (-1074 : Int).toNat = 0 by decide, show (-(-1074 : Int)).toNat = 1074 by decide,
    Nat.pow_zero, Nat.mul_one] at hp
  rw [hLog] at hp
  obtain ⟨hhi, hlo, hk⟩ := fma64NearGridExponent n.log2 d g hnlo hTop hJmax
  change (n.log2 : Int)-d-1074 < 1024 →
    -1076 ≤ (n.log2 : Int)-d-1074 →
    max ((n.log2 : Int)-d-1074-52) (-1074) = -1074+(j : Int) →
    (Fl.roundRat (signed z.signbit n) (D*2^1074) z.signbit : FV .f64) =
      Fl.packRounded z.signbit (rq n P) (-1074+(j : Int)) at hp
  specialize hp hhi hlo hk
  rw [hs, Nat.mul_comm D, hq, show -1074+(j : Int) = (j : Int)-1074 by omega] at hp
  rw [floatCheckFlRoundRatZeroSign _ _ _ s z.signbit hN, hp]
  have hRef : z = Fl.packRounded z.signbit (rq Z (2^g)) ((g : Int)-1074) :=
    fma64PackAtKeyGrid z hz hz₀
  by_cases he : j = g
  · have hZP : rq Z (2^g) = A := by
      rw [← he, hZA]
      exact Fl.roundQuotient_exact _ _ (Nat.two_pow_pos _)
    rw [he, ← hZP]
    exact hRef.symm
  have hej : j+1 = g := by omega
  have hQ : A ≤ 2^53 := by
    have hgpos : 0 < g := by omega
    have hB : n < 2^53*P := fma64NearFineGridBound n j d g hn hej rfl (hBot hgpos)
    rw [← hq]
    exact rq_upper_bound _ _ _ hP hB
  have hExp : z.expField ≠ 0 := by
    intro h0
    have hg0 : g = 0 := by dsimp only [g]; rw [h0]
    omega
  have hZL := magKey_ge FTy.f64.fmt z.magnitude (by rw [← Fl.expField_eq]; exact hExp)
  rw [← mfKeyNatAbs, ← Fl.expField_eq] at hZL
  exact (fma64PackAtFinerGrid z.signbit A Z j g hZA hej hZL hQ hJmax).trans hRef.symm

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (fmaEmulatedFinish fma_correction) in
private theorem fmaFloat64FinishDominated (m : Machine) (h l z : FV .f64) (B K : Nat)
    (hh : h.isfinite = true) (hl : l.isfinite = true) (hz : z.isfinite = true)
    (hz₀ : z.key ≠ 0) (hB : B = 0 ∨ B = 2^K) (hK : K ≤ 1080)
    (hH : h.key.natAbs ≤ B) (hL : l.key.natAbs ≤ 2^15*B)
    (hCap : 2^19*B ≤ 2^1200) (hZ : B < z.key.natAbs)
    (hGap : 4*(2^19*B) < 2^(z.expField-1)) :
    fmaEmulatedFinish (fma64Ops m) h l z = z := by
  let ops := fma64Ops m
  let r := add_float h z
  let e := if ops.isless (ops.abs z) (ops.abs h) then
    add_float (sub_float h r) z else add_float (sub_float z r) h
  let s := add_float e l
  let adj := fma_correction ops h l z r
  have absorb (a : FV .f64) (ha : a.isfinite = true) (hab : a.key.natAbs ≤ 2^19*B) :
      add_float a z = z ∧ add_float z a = z := by
    have h := fma64RoundNearDyadic z (a.key+z.key) 0 (a.signbit && z.signbit) hz hz₀ (by
      simp only [Nat.pow_zero, Nat.one_mul, Int.natCast_one, Int.mul_one, Int.add_sub_cancel]
      omega)
    rw [Nat.pow_zero, Nat.mul_one] at h
    have h₁ := fmaAddSubRoundKeys false a z ha hz
    have h₂ := fmaAddSubRoundKeys false z a hz ha
    simp only [Bool.false_eq_true, ite_false, Int.one_mul] at h₁ h₂
    rw [Int.add_comm z.key, Bool.and_comm z.signbit] at h₂
    exact ⟨h₁.trans h, h₂.trans h⟩
  have hr : r = z := (absorb h hh (by omega)).1
  have hCmp : ops.isless (ops.abs z) (ops.abs h) = false := by
    rw [fmaAbsLessKey m z h hz hh, decide_eq_false (by omega)]
  have hSelf : sub_float z z = Fl.zero false := by
    simpa only [sub_float, jlSubFloat, approxFinish] using fmaSubSelf .f64 z hz
  have he : e = add_float (Fl.zero false) h := by dsimp only [e]; rw [hCmp, if_neg (by decide : ¬ false = true), hr, hSelf]
  have hF : e.isfinite = true ∧ e.key.natAbs ≤ 4*B := by
    rw [he]
    have hf := fma64AddSubSmallBound false (Fl.zero false) h (by decide) hh (by
      have hz : (Fl.zero false : FV .f64).key.natAbs = 0 := by decide
      omega)
    have h0 : (Fl.zero false : FV .f64).key.natAbs = 0 := by decide
    simp only [Bool.false_eq_true, ite_false, h0, Nat.zero_add] at hf
    exact ⟨hf.1, Nat.le_trans hf.2 (Nat.mul_le_mul_left _ hH)⟩
  have hS : s.isfinite = true ∧ s.key.natAbs ≤ 2^18*B := by
    have hf := fma64AddSubSmallBound false e l hF.1 hl (by have := hF.2; omega)
    change s.isfinite = true ∧ s.key.natAbs ≤ 4*(e.key.natAbs+l.key.natAbs) at hf
    exact ⟨hf.1, by have := hf.2; have := hF.2; omega⟩
  have hrf : r.isfinite = true := by rw [hr]; exact hz
  have hCorr := fmaFloat64CorrectionFromKey m h l z hh hl hz hrf hS.1
  change adj = (if decide (s.key ≠ h.key+l.key+z.key-r.key) && decide ((ops.bits s).val % 2 = 0) then
    nextfloat_step s (if s.key < h.key+l.key+z.key-r.key then JInt.lit .i64 1 else JInt.lit .i64 (-1))
    else s) at hCorr
  rw [hr, Int.add_sub_cancel] at hCorr
  have hAdj : adj.isfinite = true ∧ adj.key.natAbs ≤ 2^19*B := by
    rw [hCorr]
    rcases hB with hzero | hpow
    · have hKey₁ : h.key = 0 := by omega
      have hKey₂ : l.key = 0 := by omega
      have hKey₃ : s.key = 0 := by have := hS.2; omega
      simp only [hKey₁, hKey₂, hKey₃, Int.zero_add, ne_self_iff_false, decide_false,
        Bool.false_and, Bool.false_eq_true, ite_false]
      exact ⟨hS.1, Nat.zero_le _⟩
    split
    · let d := decide (¬ s.key < h.key+l.key)
      have hSmall : s.key.natAbs ≤ 2^(18+K) := by
        rw [Nat.pow_add, ← hpow]
        exact hS.2
      have H := fma64NextSmall s (18+K) d hS.1 (by omega) hSmall
      dsimp only at H
      have hE : 18+K+1 = 19+K := by omega
      rw [hE, Nat.pow_add, ← hpow] at H
      by_cases hlt : s.key < h.key+l.key
      · have hd : decide (¬ s.key < h.key+l.key) = false :=
          decide_eq_false (show ¬ (¬ s.key < h.key+l.key) from fun hn => hn hlt)
        simpa only [if_pos hlt, d, hd, Bool.false_eq_true, ite_false] using H
      · simpa only [if_neg hlt, d, decide_eq_true hlt, ite_true] using H
    · exact ⟨hS.1, by have := hS.2; omega⟩
  change add_float r adj = z
  rw [hr]
  exact (absorb adj hAdj.1 hAdj.2).2

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (two_mul_Float64) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed_natAbs) in
open JuliaLean.Proofs.base.math (mfReprKey) in
private theorem fmaFloat64NormalizedHeadFinite (m : Machine) (x y c : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.expField = 1023) (hy : y.expField = 1023)
    (hc : c.isfinite = true) :
    let q := two_mul_Float64 (fma64Ops m) x y
    (Fl.roundRat (q.1.key+q.2.key) (2^1074) q.1.signbit : FV .f64) = q.1 →
    (add_float q.1 c).isfinite = true ∧
      (q.1.key+q.2.key+c.key).natAbs < (2^53-1)*2^2045+2^2044 ∧
      (q.1.key+q.2.key).natAbs ≤ 2^1076 := by
  dsimp only
  intro hp
  let q := two_mul_Float64 (fma64Ops m) x y
  let N := q.1.key+q.2.key
  let B : Nat := 2^1076
  obtain ⟨_, hh, _, hk⟩ := fmaTwoMulNormalizedExact m x y hw hx hy
  have hf' (v : FV .f64) : v.frac < 2^52 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hs : N.natAbs ≤ B := by
    change (q.1.key+q.2.key).natAbs ≤ B
    rw [hk, signed_natAbs]
    have hxy : (x.frac+2^52)*(y.frac+2^52) ≤ (2^53 : Nat)*2^53 :=
      Nat.mul_le_mul (by have := hf' x; omega) (by have := hf' y; omega)
    calc
      _ ≤ (2^53*2^53)*2^970 := Nat.mul_le_mul_right _ hxy
      _ = B := by dsimp only [B]; rw [← Nat.pow_add, ← Nat.pow_add]
  have hB : B < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have hRep := mfReprKey .f64 B 1 1076 (by simp [B]) (by decide) hB
  have he : (Fl.roundRat N FTy.f64.fmt.den q.1.signbit : FV .f64) = q.1 := by
    rw [show FTy.f64.fmt.den = (2:Nat)^1074 from rfl]
    exact hp
  have hhKey := (fmaRoundKeyProjection N q.1.signbit (Nat.lt_of_le_of_lt hs hB)
    (he.symm ▸ hh) B hRep).2 hs
  rw [he] at hhKey
  have hcKey := fma64FiniteKeyTop c hc
  have hsKey := Int.natAbs_add_le q.1.key c.key
  have hGap : B < 2^2044 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hExact := Int.natAbs_add_le N c.key
  refine ⟨?_, ?_, hs⟩
  case refine_2 =>
    change (N+c.key).natAbs < (2^53-1)*2^2045+2^2044
    omega
  have hSum : (q.1.key+c.key).natAbs < (2^53-1)*2^2045+2^2044 := by omega
  have hRound := fmaAddSubRoundKeys false q.1 c hh hc
  simp only [Bool.false_eq_true, ite_false, Int.one_mul] at hRound
  rw [hRound, show FTy.f64.fmt.den = (2:Nat)^1074 from rfl]
  exact fma64RoundBelowOverflow _ _ hSum

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_gt_iff) in
private theorem fma64TopGridUnderflowQuotient (m : Machine) (z : FV .f64) (e P : Int)
    (hz : z.isfinite = true) (he : 2046 ≤ e) (hP : P.natAbs ≤ 2^1076)
    (hd : (ldexp64 m z e).isfinite = true) :
    rq (P+(ldexp64 m z e).key).natAbs (2^2045) + 1 < 2^53 := by
  let d := ldexp64 m z e
  let g : Nat := 2^2045
  have hg : 0 < g := Nat.two_pow_pos _
  have hk := fmaLdexp64NonnegativeExactKey m z e hz (by omega) hd
  have hDvd : 2*g ∣ d.key.natAbs := by
    change 2*g ∣ (ldexp64 m z e).key.natAbs
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    have hPow : 2*g = 2^2046 := by
      exact (Nat.pow_succ' (m := 2) (n := 2045)).symm
    rw [hPow]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
  obtain ⟨k, hk'⟩ := hDvd
  have hD : d.key.natAbs = (2*k)*g := hk'.trans (by ac_rfl)
  have hTop := fma64FiniteKeyTop d hd
  change d.key.natAbs ≤ (2^53-1)*g at hTop
  rw [hD] at hTop
  have hkTop : 2*k ≤ 2^53-1 := (Nat.mul_le_mul_right_iff hg).mp hTop
  have hT := Nat.mul_le_mul_right g (show 2*k ≤ 2^53-2 by omega)
  have hGap : 2*P.natAbs < g := by
    calc
      2*P.natAbs ≤ 2*2^1076 := Nat.mul_le_mul_left _ hP
      _ < g := by
        change 2*2^1076 < 2^2045
        rw [Nat.mul_comm 2, ← Nat.pow_succ]
        exact Nat.pow_lt_pow_right (by decide) (by decide)
  change rq (P+d.key).natAbs g + 1 < 2^53
  suffices rq (P+d.key).natAbs g ≤ 2^53-2 by omega
  apply Nat.le_of_not_gt
  change ¬ 2^53-2 < rq (P+d.key).natAbs g
  rw [rq_gt_iff (P+d.key).natAbs g (2^53-2) hg]
  have habs := Int.natAbs_add_le P d.key
  rw [hD] at habs
  rw [show (2*(2^53-2)+1 : Nat)*g = 2*((2^53-2)*g)+g by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]]
  omega

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (two_mul_Float64) in
open JuliaLean.Proofs.base.float (magKey_lt) in
open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed_natAbs) in
private theorem fmaFloat64NormalizedSumLower (m : Machine) (x y c : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.expField = 1023) (hy : y.expField = 1023) :
    let q := two_mul_Float64 (fma64Ops m) x y
    let P := q.1.key+q.2.key
    let N := P+c.key
    N = 0 ∨ 970 ≤ N.natAbs.log2 := by
  dsimp only
  let q := two_mul_Float64 (fma64Ops m) x y
  let P := q.1.key+q.2.key
  let N := P+c.key
  change N = 0 ∨ 970 ≤ N.natAbs.log2
  by_cases hN : N = 0
  · exact Or.inl hN
  apply Or.inr
  apply (Nat.le_log2 (show N.natAbs ≠ 0 by omega)).2
  obtain ⟨_, _, _, hk⟩ := fmaTwoMulNormalizedExact m x y hw hx hy
  change P = _ at hk
  by_cases hc : c.key.natAbs < 2^1073
  · have hP : 2^1074 ≤ P.natAbs := by
      rw [hk, signed_natAbs]
      have hxy : (2^52:Nat)*2^52 ≤ (x.frac+2^52)*(y.frac+2^52) :=
        Nat.mul_le_mul (by omega) (by omega)
      have H := Nat.mul_le_mul_right (2^970) hxy
      rwa [← Nat.pow_add, ← Nat.pow_add] at H
    have hRest := Int.natAbs_add_le N (-c.key)
    rw [show N + -c.key = P by dsimp only [N]; omega, Int.natAbs_neg] at hRest
    have hA : 2^1073 ≤ N.natAbs := by
      change 2^(1073+1) ≤ P.natAbs at hP
      rw [Nat.pow_succ'] at hP
      omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hA
  have hce : 1022 ≤ c.expField := by
    have hlt := magKey_lt FTy.f64.fmt c.magnitude
    rw [← mfKeyNatAbs, ← Fl.expField_eq, ← Nat.pow_add] at hlt
    change c.key.natAbs < 2^(52+c.expField) at hlt
    apply Nat.le_of_not_gt
    intro he
    have hb : 2^(52+c.expField) ≤ 2^1073 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdP : ((2^970 : Nat) : Int) ∣ P := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [hk, signed_natAbs, Int.natAbs_natCast]
    exact ⟨_, Nat.mul_comm _ _⟩
  have hd := Int.natAbs_dvd_natAbs.mpr (Int.dvd_add hdP (fmaFloatKeyGrid c 970 (by omega)))
  rw [Int.natAbs_natCast] at hd
  exact Nat.le_of_dvd (by omega) hd

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (two_mul_Float64 fma_emulated_Float64 fmaEmulatedFinish) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
open JuliaLean.Derived.Topic4.Group20 (group20FiniteFlags) in
private theorem fmaFloat64OfFastCorrection (m : Machine) (x y z : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx₀ : x.iszero = false) (hy₀ : y.iszero = false) :
    let ops := fma64Ops m
    let p := two_mul_Float64 ops x y
    let r := add_float p.1 z
    let e := if ops.isless (ops.abs z) (ops.abs p.1) then
      add_float (sub_float p.1 r) z else add_float (sub_float z r) p.1
    let s := add_float e p.2
    (mul_float x y).isfinite = true →
    ops.isless (ops.abs x) ops.pow2_neg969 = false →
    ops.isless (ops.abs y) ops.pow2_neg969 = false →
    ops.isless (ops.abs p.1) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false →
    r.isfinite = true →
    ((r.key ≠ 0 ∧ s.key = e.key+p.2.key) ∨ Fma64CommonGrid p.1 p.2 z ∨
      0 < r.expField) →
    fmaResultSpec .f64 x y z (fma_emulated_Float64 ops x y z) := by
  dsimp only
  intro hp hX hY hP hr hcase
  let ops := fma64Ops m
  let p := two_mul_Float64 ops x y
  let F := FTy.f64.fmt.den
  have hi : p.1 = mul_float x y := fmaTwoMulHigh ops x y
  have hP' : ops.isless (ops.abs (mul_float x y)) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) =
      false := hi ▸ hP
  obtain ⟨hh, hl, hk⟩ := fmaTwoMulWhenScaleTestsPass m x y hw hx hy hp hX hY hP'
  have hfin : ops.isfinite (ops.add p.1 z) = true := (approxFinite (add_float p.1 z)).trans hr
  have hpart : fma_emulated_Float64 ops x y z = fmaEmulatedFinish ops p.1 p.2 z := by
    unfold fma_emulated_Float64
    change (if !ops.isfinite (ops.add p.1 z) ||
      ops.isless (ops.abs p.1) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) ||
      ops.isless (ops.abs x) ops.pow2_neg969 || ops.isless (ops.abs y) ops.pow2_neg969
      then _ else _) = _
    change ops.isless (ops.abs x) ops.pow2_neg969 = false at hX
    change ops.isless (ops.abs y) ops.pow2_neg969 = false at hY
    change ops.isless (ops.abs p.1) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false at hP
    simp only [hfin, hP, hX, hY, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false] <;> rfl
  have nonzero (v : FV .f64) (hv : v.iszero = false) : v.key ≠ 0 := by
    intro he
    simp only [Fl.iszero, JuliaLean.Proofs.base.math.mfMagZeroOfKey v he, beq_self_eq_true] at hv
    cases hv
  change (p.1.key+p.2.key)*(F : Int) = x.key*y.key at hk
  have hpRound := fmaFloat64SplitHeadRounded m x y hx hy (nonzero x hx₀) (nonzero y hy₀) hk
  have hrnd := fmaFloat64FinishFromCase m p.1 p.2 z hh hl hz hpRound hr hcase
  have hKey : (p.1.key+p.2.key+z.key)*(F : Int) = x.key*y.key+z.key*(F : Int) := by
    rw [Int.add_mul, hk]
  obtain ⟨hxn, hxi⟩ := group20FiniteFlags x hx
  obtain ⟨hyn, hyi⟩ := group20FiniteFlags y hy
  obtain ⟨hzn, hzi⟩ := group20FiniteFlags z hz
  simp only [fmaResultSpec, hxn, hxi, hyn, hyi, hzn, hzi, hx₀, hy₀, Bool.false_or,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
  rw [hpart, hrnd]
  calc
    _ = Fl.roundRat ((p.1.key+p.2.key+z.key)*(F : Int)) (F*F) false :=
      (roundRat_common_factor _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)).symm
    _ = _ := by
      rw [hKey]
      simpa only [Int.natCast_mul, Int.mul_assoc] using fmaRoundProductSumKeys .f64 x y z false hx hy hz

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
private def Fma64FastBranch (m : Machine) (x y z : FV .f64) : Prop :=
  let ops := fma64Ops m
  let p := mul_float x y
  (add_float p z).isfinite = true ∧
    ops.isless (ops.abs x) ops.pow2_neg969 = false ∧
    ops.isless (ops.abs y) ops.pow2_neg969 = false ∧
    ops.isless (ops.abs p) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) = false

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.floatfuncs (two_mul_Float64) in
private theorem fmaFloat64ScaleGuardOfNotFast (m : Machine) (x y z : FV .f64)
    (h : ¬Fma64FastBranch m x y z) :
    let ops := fma64Ops m
    let p := two_mul_Float64 ops x y
    (!ops.isfinite (ops.add p.1 z) ||
      ops.isless (ops.abs p.1) (ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)) ||
      ops.isless (ops.abs x) ops.pow2_neg969 ||
      ops.isless (ops.abs y) ops.pow2_neg969) = true := by
  let ops := fma64Ops m
  let p := mul_float x y
  let t := ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)
  let X := ops.isless (ops.abs x) ops.pow2_neg969
  let Y := ops.isless (ops.abs y) ops.pow2_neg969
  let P := ops.isless (ops.abs p) t
  let F := (add_float p z).isfinite
  have hh := fmaTwoMulHigh ops x y
  change (!ops.isfinite (ops.add (two_mul_Float64 ops x y).1 z) ||
    ops.isless (ops.abs (two_mul_Float64 ops x y).1) t || X || Y) = true
  rw [hh]
  change (!isfinite_IEEEFloat (add_float p z) || P || X || Y) = true
  rw [approxFinite]
  change (!F || P || X || Y) = true
  change ¬(F = true ∧ X = false ∧ Y = false ∧ P = false) at h
  by_cases hh : (!F || P || X || Y) = true
  · exact hh
  obtain ⟨hFX, hY⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hh)
  obtain ⟨hFP, hX⟩ := Bool.or_eq_false_iff.mp hFX
  obtain ⟨hF, hP⟩ := Bool.or_eq_false_iff.mp hFP
  have hF' : F = true := by cases F <;> simp_all
  exact (h ⟨hF', hX, hY, hP⟩).elim

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma) in
open JuliaLean.base.floatfuncs (two_mul_Float64 fma_emulated_Float64) in
private theorem fmaFloat64OfFastBranch (m : Machine) (x y z : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx₀ : x.iszero = false) (hy₀ : y.iszero = false)
    (H : Fma64FastBranch m x y z) :
    fmaResultSpec .f64 x y z (fma_emulated_Float64 (fma64Ops m) x y z) := by
  let ops := fma64Ops m
  let p := mul_float x y
  let r := add_float p z
  let v := ops.nextfloat ops.pow2_neg969 (JInt.lit .i64 1)
  obtain ⟨hr, hX, hY, hP⟩ := H
  change r.isfinite = true at hr
  change ops.isless (ops.abs p) v = false at hP
  have hp : p.isfinite = true := by
    cases hf : p.isfinite
    · have he := fmaAddNonfinite .f64 p z (Or.inl hf)
      have hr' : r.isfinite = false := by
        simpa only [r, add_float, jlAddFloat, approxFinish] using he
      rw [hr] at hr'
      cases hr'
    · rfl
  by_cases hE : 0 < r.expField
  · have he : (two_mul_Float64 ops x y).1 = p := fmaTwoMulHigh ops x y
    exact fmaFloat64OfFastCorrection m x y z hw hx hy hz hx₀ hy₀ hp hX hY (he.symm ▸ hP)
      (he.symm ▸ hr) (Or.inr (Or.inr (he.symm ▸ hE)))
  have hv : v.isfinite = true := by dsimp only [v, ops, fma64Ops]; decide
  have hvabs : ops.abs v = v := by dsimp only [v, ops, fma64Ops]; decide
  have hvk : 0 < v.key.natAbs := by dsimp only [v, ops, fma64Ops]; decide
  have hp₀ : p.key ≠ 0 := by
    rw [← hvabs, fmaAbsLessKey m p v hp hv] at hP
    have he := decide_eq_false_iff_not.mp hP
    omega
  have hrE : r.expField ≤ 1 := by omega
  exact fmaFloat64OfExactFastHead m x y z hw hx hy hz hx₀ hy₀ hp hp₀ hX hY hP hr
    (fmaFloat64HeadExactAtBottom p z hp hz hr hrE)

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma ldexp64) in
open JuliaLean.base.int (add_int sub_int neg_int slt_int and_int or_int not_int lit) in
private def Fma64ScaledNormal (m : Machine) (x y z : FV .f64) : Prop :=
  let ops := fma64Ops m
  let bias := add_int (ops.exponent x) (ops.exponent y)
  let d := ops.ldexp z (neg_int bias)
  let e := JuliaLean.base.math.exponentFiniteNonzero x + JuliaLean.base.math.exponentFiniteNonzero y
  0 ≤ e ∨ d.isfinite = true

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma ldexp64) in
open JuliaLean.base.int (add_int sub_int slt_int eq_int lit neg_int and_int or_int not_int) in
open JuliaLean.base.floatfuncs (two_mul_Float64 fma_emulated_Float64 fmaEmulatedFinish fma_correction copysign_Float64) in
open JuliaLean.Derived.Topic4.Group20 (group20FiniteFlags) in
open JuliaLean.Proofs.base.math (mfMagZeroOfKey mfKeySign mfKeyNatAbs) in
open JuliaLean.Proofs.base.float (magKey_lt RemainderProofs.copy_positive_metadata) in
open JuliaLean.Proofs.RemainingGaps.RoundTrip (roundRat_common_factor) in
open JuliaLean.Derived.Topic10.Group1 (floatCheckFlRoundRatZeroSign) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits (rq) in
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound (rq_upper_bound) in
private theorem fmaFloat64OfScaledNormal (m : Machine) (x y z : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx₀ : x.iszero = false) (hy₀ : y.iszero = false)
    (hFast : ¬Fma64FastBranch m x y z) (H : Fma64ScaledNormal m x y z) :
    fmaResultSpec .f64 x y z (fma_emulated_Float64 (fma64Ops m) x y z) := by
  let ops := fma64Ops m
  let bias := add_int (ops.exponent x) (ops.exponent y)
  let d := ops.ldexp z (neg_int bias)
  let c := if ops.equal (ops.ldexp d bias) z then d else copysign_Float64 ops.floatmin z
  let norm := fun a =>
    let b := if ops.issubnormal a then ops.mul a ops.pow2_52 else a
    ops.fromBits (or_int (and_int (ops.bits b) (not_int ops.exponentMask)) ops.exponentOne)
  let q := two_mul_Float64 ops (norm x) (norm y)
  let v := fmaEmulatedFinish ops q.1 q.2 c
  let N := q.1.key+q.2.key+c.key
  let e := JuliaLean.base.math.exponentFiniteNonzero x + JuliaLean.base.math.exponentFiniteNonzero y
  have nonzero (a : FV .f64) (ha : a.iszero = false) : a.magnitude ≠ 0 := by
    intro h
    simp only [Fl.iszero, h, beq_self_eq_true] at ha
    cases ha
  have hxm := nonzero x hx₀
  have hym := nonzero y hy₀
  obtain ⟨hE, hE'⟩ := fmaFloat64Bias m x y hx hy hxm hym
  change bias.val = e at hE
  change (neg_int bias).val = -e at hE'
  have hD : d = ldexp64 m z (-e) := by
    change ldexp64 m z (neg_int bias).val = _
    rw [hE']
  have hd : d.isfinite = true := by
    rcases H with he | hd
    · rw [hD]
      exact fmaLdexp64FiniteNonpositive m z (-e) hz (by omega)
    · exact hd
  have heqNonpos (he : e ≤ 0) : ops.equal (ops.ldexp d bias) z = true := by
    change Fl.eq (ldexp64 m d bias.val) z = true
    rw [hE, hD]
    exact fmaFloat64AddendRoundTripNonpositive m z e hz he (hD ▸ hd)
  have heqGrid (he : 0 < e) (hg : e.toNat ≤ z.expField-1) :
      ops.equal (ops.ldexp d bias) z = true := by
    change Fl.eq (ldexp64 m d bias.val) z = true
    rw [hE, hD]
    exact fmaFloat64AddendRoundTripOnGrid m z e hz he hg
  have hTiny : (copysign_Float64 ops.floatmin z).isfinite = true ∧
      (copysign_Float64 ops.floatmin z).key = signed z.signbit (2^52) := by
    obtain ⟨hf, _, hk⟩ := RemainderProofs.copy_positive_metadata
      floatmin_Float64 z (by decide) (by decide)
    change (copysign_Float64 ops.floatmin z).isfinite = true at hf
    change (copysign_Float64 ops.floatmin z).key = _ at hk
    rw [show floatmin_Float64.key = ((2^52 : Nat) : Int) by decide] at hk
    exact ⟨hf, hk⟩
  have hc : c.isfinite = true := by
    dsimp only [c]
    split
    · exact hd
    · exact hTiny.1
  obtain ⟨hnx, hfx, _⟩ := fmaNormalizeFloat64 m x hx hxm
  obtain ⟨hny, hfy, _⟩ := fmaNormalizeFloat64 m y hy hym
  change (norm x).expField = 1023 at hnx
  change (norm y).expField = 1023 at hny
  have hkey (a : FV .f64) (ha : a.expField = 1023) : a.key ≠ 0 := by
    intro hk
    rw [Fl.expField_eq, mfMagZeroOfKey a hk] at ha
    simp at ha
  obtain ⟨hh, hl, hk⟩ := fmaTwoMulNormalizedExactKeys m _ _ hw hnx hny
  have hp := fmaFloat64SplitHeadRounded m (norm x) (norm y) hfx hfy
    (hkey _ hnx) (hkey _ hny) hk
  obtain ⟨hr, hNcap, hProdBound⟩ := fmaFloat64NormalizedHeadFinite m (norm x) (norm y) c hw hnx hny hc hp
  change N.natAbs < (2^53-1)*2^2045+2^2044 at hNcap
  have hvRound : (Fl.roundRat N (2^1074) false : FV .f64).isfinite = true :=
    fma64RoundBelowOverflow N false hNcap
  have hNhi (hN : N ≠ 0) : N.natAbs.log2 < 2098 :=
    (Nat.log2_lt (by omega)).2 (fmaFinite64RoundKeyBounds N false hN hvRound).1
  have hround : v = Fl.roundRat N (2^1074) false := by
    have hprod : q.1.key+q.2.key ≠ 0 := by
      intro h
      change (q.1.key+q.2.key)*((2^1074 : Nat) : Int) = (norm x).key*(norm y).key at hk
      rw [h, Int.zero_mul] at hk
      exact (Int.mul_ne_zero (hkey _ hnx) (hkey _ hny)) hk.symm
    have hf := fmaFloat64FinishOfFiniteHead m q.1 q.2 c hh hl hc hp hprod hr
    rw [show FTy.f64.fmt.den = (2:Nat)^1074 from rfl] at hf
    exact hf
  have hxE := fmaExponentFloat64Bounds x hx hxm
  have hyE := fmaExponentFloat64Bounds y hy hym
  dsimp only at hxE hyE
  have hb : -2046 ≤ (neg_int bias).val ∧ (neg_int bias).val ≤ 2148 := by
    rw [hE']
    dsimp only [e]
    omega
  let r := ops.add q.1 c
  let t := ops.add (ops.sub r v) (fma_correction ops q.1 q.2 c r)
  let bitsLost := sub_int (sub_int (neg_int bias) (ops.exponent v)) (lit .i64 1022)
  let many := !eq_int bitsLost (lit .i64 1)
  let odd := decide ((ops.bits v).val % 2 = 1)
  have hsource : fma_emulated_Float64 ops x y z =
      (if !ops.iszero v && slt_int (lit .i64 0) bitsLost && ((many && !odd) || (!many && odd)) then
        ops.ldexp (ops.nextfloat v (ops.cmpZero t)) bias else ops.ldexp v bias) := by
    apply fmaFloat64ScaledSource m x y z (fmaFloat64ScaleGuardOfNotFast m x y z hFast)
    · change (isfinite_IEEEFloat z && (isfinite_IEEEFloat x && isfinite_IEEEFloat y)) = true
      rw [approxFinite z, approxFinite x, approxFinite y, hz, hx, hy]
      rfl
    · change (iszero_float x || iszero_float y) = false
      rw [JuliaLean.Proofs.base.float.iszero_float_eq x, JuliaLean.Proofs.base.float.iszero_float_eq y, hx₀, hy₀]
      rfl
    · exact (approxFinite d).trans hd
  have hmatch :
      (Fl.roundRat (N*((2^e.toNat : Nat) : Int)) (2^1074*2^(-e).toNat) false : FV .f64) =
        Fl.roundRat (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
          z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int)) (x.toRat.2*y.toRat.2*z.toRat.2) false := by
    by_cases heq : ops.equal (ops.ldexp d bias) z = true
    · have heq' : Fl.eq (ldexp64 m d e) z = true := by
        change Fl.eq (ldexp64 m d bias.val) z = true at heq
        rwa [hE] at heq
      obtain ⟨hdf, hdk⟩ := fmaFiniteEqKeys _ z hz heq'
      have hscaled := fmaFloat64ExactNormalizedSum m x y z hw hx hy hz hxm hym
      rw [hD] at hdf hdk
      have H := hscaled (hD ▸ hd) hdk hdf
      rw [← hD] at H
      simpa only [N, c, if_pos heq, Int.natCast_mul, Int.mul_assoc] using H
    have he : 0 < e := Int.lt_of_not_ge (fun h => heq (heqNonpos h))
    have hzKey : z.key ≠ 0 := by
      intro h
      apply heq
      have hZ : z = Fl.zero z.signbit :=
        fmaZeroRepr .f64 z (beq_iff_eq.mpr (mfMagZeroOfKey z h))
      change Fl.eq (ldexp64 m d bias.val) z = true
      rw [hE, hD, hZ, fmaLdexp64Zero, fmaLdexp64Zero]
      have hn := (fmaZeroParts .f64 z.signbit).1
      rw [Fl.eq_key hn hn, decide_eq_true rfl]
    have hzLo : 0 < z.key.natAbs := by omega
    have hzHi : z.key.natAbs < 2^52*2^e.toNat := by
      have H := magKey_lt FTy.f64.fmt z.magnitude
      rw [← mfKeyNatAbs, ← Fl.expField_eq] at H
      have hg : z.expField ≤ e.toNat := by
        have hNot : ¬ e.toNat ≤ z.expField-1 := fun h => heq (heqGrid he h)
        omega
      exact Nat.lt_of_lt_of_le H (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hg))
    let p := ((norm x).frac+2^52)*((norm y).frac+2^52)
    let s := (norm x).signbit != (norm y).signbit
    let P := q.1.key+q.2.key
    let F : Nat := 2^1074
    let A : Nat := 2^e.toNat
    have hP : P = signed s (p*2^970) :=
      (fmaTwoMulNormalizedExact m (norm x) (norm y) hw hnx hny).2.2.2
    have hplo : 2^104 ≤ p := by
      rw [show (104 : Nat) = 52+52 by decide, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    have hphi : p < 2^106 := by
      have hfrac (v : FV .f64) : v.frac+2^52 < 2^53 := by
        have h : v.frac < 2^52 := Nat.mod_lt _ (Nat.two_pow_pos 52)
        omega
      have h := Nat.mul_lt_mul_of_pos_right (hfrac (norm x)) (show 0 < (norm y).frac+2^52 by omega)
      exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (Nat.le_of_lt (hfrac (norm y))))
    have hZ : signed z.signbit z.key.natAbs = z.key := by
      cases hs : z.signbit
      · exact Int.ofNat_natAbs_of_nonneg ((mfKeySign z).2 hs)
      · have h := Int.ofNat_natAbs_of_nonpos ((mfKeySign z).1 hs)
        change -((z.key.natAbs : Nat) : Int) = z.key
        omega
    have hcKey : c.key = signed z.signbit (2^52) := by
      dsimp only [c]
      rw [if_neg heq]
      exact hTiny.2
    have hNeg : (-e).toNat = 0 := by omega
    obtain ⟨_, _, hPS⟩ := fmaNormalizedProductScale m x y hw hx hy hxm hym
    change P*(F : Int)*(A : Int) = x.key*y.key*((2^(-e).toNat : Nat) : Int) at hPS
    rw [hNeg, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hPS
    change (Fl.roundRat ((P+c.key)*(A : Int)) (F*2^(-e).toNat) false : FV .f64) = _
    rw [hNeg, Nat.pow_zero, Nat.mul_one, hcKey, hP]
    rw [fma64RoundTinyReplacement s z.signbit p e.toNat z.key.natAbs hplo hphi hzLo hzHi, hZ, ← hP]
    rw [← roundRat_common_factor _ _ F false (Nat.two_pow_pos _) (Nat.two_pow_pos _), Int.add_mul,
      show P*(A : Int)*(F : Int) = P*(F : Int)*(A : Int) by ac_rfl, hPS]
    exact fmaRoundProductSumKeys .f64 x y z false hx hy hz
  obtain ⟨hxn, hxi⟩ := group20FiniteFlags x hx
  obtain ⟨hyn, hyi⟩ := group20FiniteFlags y hy
  obtain ⟨hzn, hzi⟩ := group20FiniteFlags z hz
  simp only [fmaResultSpec, hxn, hxi, hyn, hyi, hzn, hzi, hx₀, hy₀, Bool.false_or,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
  have hlo' := fmaFloat64NormalizedSumLower m (norm x) (norm y) c hw hnx hny
  change N = 0 ∨ 970 ≤ N.natAbs.log2 at hlo'
  have hNlo (hN : N ≠ 0) : 52 ≤ N.natAbs.log2 :=
    Nat.le_trans (by decide) (hlo'.resolve_left hN)
  have hres : fma_emulated_Float64 ops x y z =
      (Fl.roundRat (N*((2^e.toNat : Nat) : Int)) (2^1074*2^(-e).toNat) false : FV .f64) := by
    have hcases : N = 0 ∨ (N ≠ 0 ∧ -1022 ≤ (N.natAbs.log2 : Int)+e-1074) ∨
        (N ≠ 0 ∧ (N.natAbs.log2 : Int)+e-1074 < -1022) := by
      by_cases hN : N = 0
      · exact Or.inl hN
      by_cases h : -1022 ≤ (N.natAbs.log2 : Int)+e-1074
      · exact Or.inr (Or.inl ⟨hN, h⟩)
      · exact Or.inr (Or.inr ⟨hN, Int.lt_of_not_ge h⟩)
    rcases hcases with hN | ⟨hN, helo⟩ | ⟨hN, hehi⟩
    · change N = 0 at hN
      have hv : v = Fl.zero false := by
        rw [hround, hN, fmaRoundExactZero _ _ (Nat.two_pow_pos _)]
      have hzero : ops.iszero v = true := hv.symm ▸ fmaSourceZero .f64 false
      rw [hsource, hzero]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      change ldexp64 m v bias.val = _
      rw [hv, hN, Int.zero_mul]
      have hf : (Fl.zero false : FV .f64).isfinite = true := by decide
      rw [fmaLdexp64Key m _ bias.val hf, hE, show (Fl.zero false : FV .f64).key = 0 by decide,
        show (Fl.zero false : FV .f64).signbit = false by decide, Int.zero_mul]
    · have ⟨hvf, hvm, hvE⟩ := fmaFloat64RoundedExponentLower N false (hNlo hN) (hNhi hN) hvRound
      have hLo := hNlo hN
      clear hNlo
      rw [← hround] at hvf hvm hvE
      have hbits : slt_int (lit .i64 0) bitsLost = false := by
        change slt_int (lit .i64 0)
          (sub_int (sub_int (neg_int bias) ((fma64Ops m).exponent v)) (lit .i64 1022)) = false
        rw [fmaFloat64BitsLost m bias v hb hvf hvm, hE']
        apply decide_eq_false
        change -1022 ≤ (N.natAbs.log2 : Int)+e-1074 at helo
        omega
      rw [hsource, hbits]
      simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
      change ldexp64 m v bias.val = _
      rw [hE, hround]
      by_cases h : (N.natAbs.log2 : Int)+e-1074 ≤ 1023
      · exact fmaLdexp64PreservesFiniteRoundedNormal m N e false hLo (hNhi hN) hvRound helo h
      · exact fmaLdexp64PreservesRoundedOverflow m N e false hLo (hNhi hN) hvRound (by omega)
    · let n := N.natAbs
      let j := n.log2-52
      let lost := (-e).toNat-j
      let a := rq n (2^j)
      let s := decide (N < 0)
      have hlo : 52 ≤ n.log2 := hNlo hN
      change (n.log2 : Int)+e-1074 < -1022 at hehi
      have hhi : n.log2 < 2098 := hNhi hN
      have hJ : (j : Int) < -e := by dsimp only [j]; omega
      have hTop (hJtop : j = 2045) : a+1 < 2^53 := by
        rw [hJtop] at hJ
        have he : 2046 ≤ -e := by omega
        have hq := fma64TopGridUnderflowQuotient m z (-e) (q.1.key+q.2.key) hz he hProdBound (hD ▸ hd)
        have hCD : c = d := if_pos (heqNonpos (by omega))
        rw [← hD, ← hCD] at hq
        change rq n (2^2045) + 1 < 2^53 at hq
        change rq n (2^j) + 1 < 2^53
        rwa [hJtop]
      have hj : j < 2046 := by dsimp only [j]; omega
      have hcarry : a+1 = 2^53 → j < 2045 := by
        by_cases h : j = 2045
        · have := hTop h
          omega
        · omega
      have hn : n ≠ 0 := by
        intro h
        rw [h, Nat.log2_zero] at hlo
        omega
      have hnhi : n < 2^53*2^j := by
        rw [← Nat.pow_add, show 53+j = n.log2+1 by dsimp only [j]; omega]
        exact (Nat.log2_lt hn).mp (by omega)
      have ha' : a ≤ 2^53 := rq_upper_bound _ _ _ (Nat.two_pow_pos _) hnhi
      have hgrid : 2^52*2^j ≤ n := by
        rw [← Nat.pow_add, show 52+j = n.log2 by dsimp only [j]; omega]
        exact Nat.log2_self_le hn
      have ha : 2^52 ≤ a :=
        JuliaLean.Derived.Topic10.Group1.Scalar.ProofRound.rq_lower_bound _ _ _ (Nat.two_pow_pos _) hgrid
      have hcap : n < 2^FTy.f64.fmt.sb*2^(FTy.f64.fmt.emax-1) := by
        rw [← Nat.pow_add]
        change n < 2^2098
        exact (Nat.log2_lt hn).1 (by omega)
      have hpack : v = Fl.packRounded s a ((j : Int)-1074) := by
        rw [hround]
        exact fmaRoundKeyPacked (T := .f64) N false hN hcap
      have hInt : ((-e).toNat : Int) = -e := Int.toNat_of_nonneg (by omega)
      have hlost : 0 < lost := by dsimp only [lost]; omega
      have hLost : j+lost = (-e).toNat := by dsimp only [lost]; omega
      have hNeg : e.toNat = 0 := by omega
      have hB : (neg_int bias).val = ((j+lost : Nat) : Int) := by rw [hE', hLost, hInt]
      have hBias : bias.val = -((j+lost : Nat) : Int) := by rw [hE, hLost, hInt]; omega
      have hSign : signed s n = N := by
        by_cases h : N < 0 <;>
          simp only [s, n, signed, h, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;>
          omega
      have hvf : v.isfinite = true := hround.symm ▸ hvRound
      have hDir : (JuliaLean.Bindings.base.math.cmpZero64 t).val = (N-v.key).sign :=
        fmaFloat64TailDirectionOfFiniteHead m q.1 q.2 c hh hl hc hp hr hN hcap hvf hround
      have hvKey : v.key = signed s (a*2^j) := by
        rw [hpack]
        exact fmaPackedKeyOnGrid .f64 s a j ⟨by change 2^52 ≤ a; omega,
          by change a ≤ 2^53; omega⟩ (hpack ▸ hvf)
      have htk' : (JuliaLean.Bindings.base.math.cmpZero64 t).val =
          (if s then ((a*2^j : Nat) : Int)-(n : Int)
            else (n : Int)-((a*2^j : Nat) : Int)).sign := by
        rw [hDir, ← hSign, hvKey]
        congr 1
        generalize s = b
        cases b <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] <;> omega
      let rescale := fun w : FV .f64 =>
        let k := sub_int (sub_int (neg_int bias) (ops.exponent w)) (lit .i64 1022)
        let many := !eq_int k (lit .i64 1)
        let odd := decide ((ops.bits w).val % 2 = 1)
        if !ops.iszero w && slt_int (lit .i64 0) k && ((many && !odd) || (!many && odd)) then
          ops.ldexp (ops.nextfloat w (ops.cmpZero t)) bias else ops.ldexp w bias
      have hel : n.log2 < 52+(j+lost) := by rw [hLost]; dsimp only [j] at hJ; omega
      have h : rescale (Fl.packRounded s a ((j : Int)-1074)) =
          (Fl.roundRat (signed s n) (2^(1074+(j+lost))) s : FV .f64) := by
        by_cases hEq : a = 2^53
        · have hj' : j < 2045 := by
            by_cases h : j = 2045
            · have := hTop h
              omega
            · omega
          rw [hEq] at htk' ⊢
          exact fmaFloat64ScaledUnderflowCarry m bias s n j lost t (Nat.pos_of_ne_zero hn)
            hlost hj' hel hEq hnhi hb hB hBias htk'
        · exact fmaFloat64ScaledUnderflow m bias s n j lost t (Nat.pos_of_ne_zero hn)
            hlost hj hel hgrid hb hB hBias ha (by omega) hcarry htk'
      change fma_emulated_Float64 ops x y z = rescale v at hsource
      refine hsource.trans ((congrArg rescale hpack).trans (h.trans ?_))
      rw [hSign, hLost, hNeg, Nat.pow_zero, Int.natCast_one, Int.mul_one, ← Nat.pow_add]
      exact floatCheckFlRoundRatZeroSign _ _ _ _ false hN
  rw [hres]
  simpa only [Int.natCast_mul, Int.mul_assoc] using hmatch

open JuliaLean.Bindings.base.math (Machine ldexp64) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (floorLog2Rat_pow log2_mul_pow) in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundRat_finite_of_exponent) in
private theorem fma64OverflowAddendScale (m : Machine) (z : FV .f64) (e : Int)
    (hz : z.isfinite = true) (he : e < 0) (hd : (ldexp64 m z (-e)).isfinite = false) :
    z.key ≠ 0 ∧ 2097+e ≤ (z.key.natAbs.log2 : Int) := by
  let d := (-e).toNat
  let N := z.key*((2^d : Nat) : Int)
  have H := fmaLdexp64Key m z (-e) hz
  rw [show (-(-e)).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at H
  change ldexp64 m z (-e) = Fl.roundRat N (2^1074) z.signbit at H
  rw [H] at hd
  have hz₀ : z.key ≠ 0 := by
    intro h
    have hN : N = 0 := by dsimp only [N]; rw [h, Int.zero_mul]
    rw [hN, fmaRoundExactZero _ _ (Nat.two_pow_pos _), (fmaZeroParts .f64 z.signbit).2.2.1] at hd
    cases hd
  refine ⟨hz₀, ?_⟩
  apply Int.le_of_not_gt
  intro h
  have hAbs : N.natAbs = z.key.natAbs*2^d := by dsimp only [N]; rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hlog : N.natAbs.log2 = z.key.natAbs.log2+d := by rw [hAbs, log2_mul_pow _ _ (by omega)]
  have hD : (d : Int) = -e := Int.toNat_of_nonneg (by omega)
  have hf := roundRat_finite_of_exponent .f64 N (2^1074) z.signbit (Nat.two_pow_pos _) (by
    rw [floorLog2Rat_pow _ _ (by rw [hAbs]; exact Nat.mul_ne_zero (by omega) (Nat.ne_of_gt (Nat.two_pow_pos _))),
      hlog, Int.natCast_add, hD]
    change (z.key.natAbs.log2 : Int)+(-e)-1074+1 < 1024
    omega)
  exact Bool.noConfusion (hf.symm.trans hd)

private theorem fma64ScaleProductBound (F X t : Nat) (e : Int)
    (h : X*2^(-e).toNat ≤ F*2^t) :
    X ≤ F*2^((t : Int)+e).toNat := by
  let k := ((t : Int)+e).toNat
  have hK : t ≤ k+(-e).toNat := by dsimp only [k]; omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hK
  apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos (-e).toNat)).mp
  change X*2^(-e).toNat ≤ (F*2^k)*2^(-e).toNat
  rw [Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.le_trans h (Nat.mul_le_mul_left F hp)

private theorem fma64ScaleProductTiny (F X t : Nat) (e : Int)
    (h : X*2^(-e).toNat < F*2^t) (he : t+2 ≤ (-e).toNat) : 4*X < F := by
  apply (Nat.mul_lt_mul_right (Nat.two_pow_pos (-e).toNat)).mp
  rw [Nat.mul_assoc]
  calc
    _ < 4*(F*2^t) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = F*2^(t+2) := by
      rw [Nat.pow_add 2 t 2]
      change 4*(F*2^t) = F*(2^t*4)
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left F (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) he)

open JuliaLean.Proofs.base.float (magKey_lt) in
open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
private theorem fma64NormalizedKeyBound (v : FV .f64) (hv : v.expField = 1023) :
    v.key.natAbs < 2^1075 := by
  have h := magKey_lt FTy.f64.fmt v.magnitude
  rw [← mfKeyNatAbs, ← Fl.expField_eq, hv, ← Nat.pow_add] at h
  exact h

open JuliaLean.Bindings.base.math (Machine fma64Ops) in
open JuliaLean.base.int (and_int or_int not_int) in
private theorem fma64NormalizedProductBound (m : Machine) (x y : FV .f64)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxm : x.magnitude ≠ 0) (hym : y.magnitude ≠ 0) :
    let e := JuliaLean.base.math.exponentFiniteNonzero x + JuliaLean.base.math.exponentFiniteNonzero y
    e < 0 → (x.key*y.key).natAbs*2^(-e).toNat < 2^1074*2^1076 := by
  intro e he
  let ops := fma64Ops m
  let norm := fun a =>
    let b := if ops.issubnormal a then ops.mul a ops.pow2_52 else a
    ops.fromBits (or_int (and_int (ops.bits b) (not_int ops.exponentMask)) ops.exponentOne)
  obtain ⟨hxExp, _, hxKey⟩ := fmaNormalizeFloat64 m x hx hxm
  obtain ⟨hyExp, _, hyKey⟩ := fmaNormalizeFloat64 m y hy hym
  have hk := fmaCombineDyadicScales (norm x).key (norm y).key x.key y.key
    (JuliaLean.base.math.exponentFiniteNonzero x) (JuliaLean.base.math.exponentFiniteNonzero y) hxKey hyKey
  change (norm x).key*(norm y).key*((2^e.toNat : Nat) : Int) =
    x.key*y.key*((2^(-e).toNat : Nat) : Int) at hk
  rw [show e.toNat = 0 by omega, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hk
  have h := congrArg Int.natAbs hk
  rw [Int.natAbs_mul (x.key*y.key), Int.natAbs_natCast, Int.natAbs_mul (norm x).key] at h
  rw [← h]
  calc
    _ < 2^1075*2^1075 := Nat.mul_lt_mul_of_lt_of_le
      (fma64NormalizedKeyBound (norm x) hxExp)
      (Nat.le_of_lt (fma64NormalizedKeyBound (norm y) hyExp)) (Nat.two_pow_pos _)
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add]

open JuliaLean.Bindings.base.math (Machine fma64Ops haveFma ldexp64) in
open JuliaLean.base.int (add_int neg_int) in
open JuliaLean.base.floatfuncs (two_mul_Float64 fma_emulated_Float64) in
open JuliaLean.Proofs.base.float (magKey_ge magKey_lt) in
open JuliaLean.Proofs.base.math (mfKeyNatAbs) in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed_natAbs log2_mul_pow) in
open JuliaLean.Derived.Topic4.Group20 (group20FiniteFlags) in
private theorem fmaFloat64OfOverflowedScaledAddend (m : Machine) (x y z : FV .f64)
    (hw : haveFma m .f64 = false) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) (hx₀ : x.iszero = false) (hy₀ : y.iszero = false)
    (hFast : ¬ Fma64FastBranch m x y z) (hScaled : ¬ Fma64ScaledNormal m x y z) :
    fmaResultSpec .f64 x y z (fma_emulated_Float64 (fma64Ops m) x y z) := by
  let ops := fma64Ops m
  let bias := add_int (ops.exponent x) (ops.exponent y)
  let d := ops.ldexp z (neg_int bias)
  let e := JuliaLean.base.math.exponentFiniteNonzero x + JuliaLean.base.math.exponentFiniteNonzero y
  have he : e < 0 := Int.lt_of_not_ge (fun h => hScaled (Or.inl h))
  have hd : d.isfinite = false := Bool.eq_false_iff.mpr (fun h => hScaled (Or.inr h))
  have nonzero (a : FV .f64) (h : a.iszero = false) : a.magnitude ≠ 0 := by
    intro h0
    simp only [Fl.iszero, h0, beq_self_eq_true] at h
    cases h
  have hxm := nonzero x hx₀
  have hym := nonzero y hy₀
  obtain ⟨_, hE⟩ := fmaFloat64Bias m x y hx hy hxm hym
  change (neg_int bias).val = -e at hE
  have hD : d = ldexp64 m z (-e) := by
    change ldexp64 m z (neg_int bias).val = _
    rw [hE]
  obtain ⟨hz₀, hzLo⟩ := fma64OverflowAddendScale m z e hz he (hD ▸ hd)
  let F : Nat := 2^1074
  let D : Nat := 2^(-e).toNat
  let X := (x.key*y.key).natAbs
  have hP : X*D < F*2^1076 := fma64NormalizedProductBound m x y hx hy hxm hym he
  let k := (1076+e).toNat
  let B := if e ≤ -1078 then 0 else 2^(k+1)
  have hk : k+1 ≤ 1080 := by dsimp only [k]; omega
  have hBound : X ≤ F*2^k := fma64ScaleProductBound F X 1076 e (Nat.le_of_lt hP)
  have hLow : e ≤ -1078 → 4*X < F := fun h => fma64ScaleProductTiny F X 1076 e hP (by omega)
  have hB : B = 0 ∨ B = 2^(k+1) := by dsimp only [B]; split <;> simp
  have hCap : 2^19*B ≤ 2^1200 := by
    rcases hB with h | h
    · rw [h, Nat.mul_zero]; exact Nat.zero_le _
    rw [h, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmul (a b : FV .f64) (ha : a.isfinite = true) (hb : b.isfinite = true)
      (ha' : a.key.natAbs ≤ x.key.natAbs) (hb' : b.key.natAbs ≤ y.key.natAbs) :
      (mul_float a b).isfinite = true ∧ (mul_float a b).key.natAbs ≤ B := by
    have h := Nat.mul_le_mul ha' hb'
    rw [← Int.natAbs_mul, ← Int.natAbs_mul] at h
    change (a.key*b.key).natAbs ≤ X at h
    rw [fmaMulRoundKeys a b ha hb]
    by_cases hL : e ≤ -1078
    · obtain ⟨hf, hkey⟩ := fma64RoundDyadicTiny (a.key*b.key) 1074 (a.signbit != b.signbit)
        (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 h) (hLow hL)))
      exact ⟨hf, by rw [hkey, Int.natAbs_zero]; exact Nat.zero_le _⟩
    have hN : (a.key*b.key).natAbs ≤ 2^(k+1074) := by
      rw [Nat.pow_add, Nat.mul_comm]
      exact Nat.le_trans h hBound
    simpa only [B, if_neg hL] using fma64RoundDyadicBound (a.key*b.key) 1074 k
      (a.signbit != b.signbit) (by omega) hN
  let p := two_mul_Float64 ops x y
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := fma64TwoMulOfSmallProducts m x y B hw hx hy
    (Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by decide : 16 ≤ 19))) hCap) hmul
  have hSpacing : 2^(z.expField-1) ≤ z.key.natAbs := by
    by_cases h : z.expField = 0
    · rw [h, Nat.zero_sub, Nat.pow_zero]; omega
    have H := magKey_ge FTy.f64.fmt z.magnitude (by rw [← Fl.expField_eq]; omega)
    rw [← mfKeyNatAbs, ← Fl.expField_eq] at H
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 52)) H
  have hg (h : ¬ e ≤ -1078) : k+22 < z.expField-1 := by
    have hE' : z.expField ≠ 0 := by
      intro h0
      have H := magKey_lt FTy.f64.fmt z.magnitude
      rw [← mfKeyNatAbs, ← Fl.expField_eq, h0, Nat.pow_zero, Nat.mul_one] at H
      change z.key.natAbs < 2^52 at H
      have := (Nat.log2_lt (by omega : z.key.natAbs ≠ 0)).mpr H
      omega
    have hlog := congrArg Nat.log2 (congrArg Int.natAbs (fmaNormalFloat64Key z hE'))
    rw [signed_natAbs, log2_mul_pow _ _ (by omega)] at hlog
    have hFrac : z.frac < 2^52 := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hF : (z.frac+2^52).log2 = 52 := (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
    rw [hF] at hlog
    dsimp only [k]
    omega
  have hGap : 4*(2^19*B) < 2^(z.expField-1) := by
    by_cases hL : e ≤ -1078
    · simp only [B, if_pos hL, Nat.mul_zero, Nat.two_pow_pos]
    rw [show B = 2^(k+1) by simp only [B, if_neg hL], ← Nat.pow_add]
    change 2^2*2^(19+(k+1)) < 2^(z.expField-1)
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by have := hg hL; omega)
  have hZ : B < z.key.natAbs :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 4) (Nat.two_pow_pos 19)))
      (Nat.lt_of_lt_of_le (by simpa only [Nat.mul_assoc] using hGap) hSpacing)
  have hDst : 4*X < F*2^(z.expField-1) := by
    by_cases hL : e ≤ -1078
    · exact Nat.lt_of_lt_of_le (hLow hL) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    calc
      _ ≤ 4*(F*2^k) := Nat.mul_le_mul_left _ hBound
      _ = F*2^(k+2) := by
        rw [Nat.pow_add 2 k 2]
        change 4*(F*2^k) = F*(2^k*4)
        ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by have := hg hL; omega))
        (Nat.two_pow_pos _)
  have hf := fmaFloat64FinishDominated m p.1 p.2 z B (k+1) hp₁ hp₂ hz hz₀ hB hk hp₃ hp₄ hCap hZ hGap
  have hSrc : fma_emulated_Float64 ops x y z = z := by
    refine (fmaFloat64FallbackSource m x y z (fmaFloat64ScaleGuardOfNotFast m x y z hFast) ?_ ?_ ?_ ?_).trans hf
    · change (isfinite_IEEEFloat z && (isfinite_IEEEFloat x && isfinite_IEEEFloat y)) = true
      rw [approxFinite z, approxFinite x, approxFinite y, hz, hx, hy] <;> rfl
    · change (iszero_float x || iszero_float y) = false
      rw [JuliaLean.Proofs.base.float.iszero_float_eq x, JuliaLean.Proofs.base.float.iszero_float_eq y, hx₀, hy₀] <;> rfl
    · exact (approxFinite d).trans hd
    · change isinf_IEEEFloat p.1 = false
      rw [JuliaLean.Proofs.base.float.isinf_IEEEFloat_eq]
      exact (group20FiniteFlags p.1 hp₁).2
  obtain ⟨hxn, hxi⟩ := group20FiniteFlags x hx
  obtain ⟨hyn, hyi⟩ := group20FiniteFlags y hy
  obtain ⟨hzn, hzi⟩ := group20FiniteFlags z hz
  simp only [fmaResultSpec, hxn, hxi, hyn, hyi, hzn, hzi, hx₀, hy₀, Bool.false_or,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
  rw [hSrc]
  have hnear := (fma64RoundNearDyadic z (x.key*y.key+z.key*(F : Int)) 1074 false hz hz₀
    (by change 4*((x.key*y.key+z.key*(F : Int))-z.key*(F : Int)).natAbs < F*2^(z.expField-1)
        rw [Int.add_sub_cancel]
        exact hDst)).symm
  have hresult := hnear.trans (fmaRoundProductSumKeys .f64 x y z false hx hy hz)
  simpa only [Int.natCast_mul, Int.mul_assoc] using hresult

open JuliaLean.Bindings.base.math in
theorem fmaSingleRounding_iff_remainingSoftware (m : Machine) :
    JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRounding ↔
      (∀ x y z : FV .f64,
        x.isfinite = true → y.isfinite = true → z.isfinite = true →
        x.iszero = false → y.iszero = false →
        ¬Fma64FastBranch { m with fmaWidths := [] } x y z →
        ¬Fma64ScaledNormal { m with fmaWidths := [] } x y z →
        fmaResultSpec .f64 x y z
          (JuliaLean.base.floatfuncs.fma_emulated_Float64 (fma64Ops { m with fmaWidths := [] }) x y z)) := by
  let base := { m with fmaWidths := [] }
  have hbase (T : FTy) : haveFma base T = false := by
    cases T <;> rfl
  have hw64 (m' : Machine) (h : haveFma m' .f64 = false) (x y z : FV .f64) :
      JuliaLean.base.floatfuncs.fma_IEEEFloat (floatFmaOps m') x y z =
        JuliaLean.base.floatfuncs.fma_emulated_Float64 (fma64Ops base) x y z := by
    change (if haveFma m' .f64 then jlFmaFloat x y z else
      JuliaLean.base.floatfuncs.fma_emulated_Float64 (fma64Ops m') x y z) = _
    rw [h, fmaFloat64SoftwareOpsEq m' base h (hbase .f64)]
    rfl
  have hwSmall (m' : Machine) (T : FTy) (hT : T = .f16 ∨ T = .f32)
      (h : haveFma m' T = false) (x y z : FV T) :
      JuliaLean.base.floatfuncs.fma_IEEEFloat (floatFmaOps m') x y z =
        JuliaLean.base.floatfuncs.fmaEmulatedSmall hT (fmaConcreteSmallOps T) x y z := by
    rcases hT with rfl | rfl <;>
      simp only [JuliaLean.base.floatfuncs.fma_IEEEFloat, floatFmaOps, h, Bool.false_eq_true,
        ite_false, smallFma16Ops, smallFma32Ops, fmaConcreteSmallOps,
        JuliaLean.base.floatfuncs.smallWidenedType, widen_Float16, widen_Float32]
  have hspec {T : FTy} (x y z out : FV T)
      (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true)
      (hz0 : z.iszero = false) :
      fmaResultSpec T x y z out ↔
        out = Fl.roundRat
          (x.toRat.1*y.toRat.1*(z.toRat.2 : Int) +
            z.toRat.1*((x.toRat.2*y.toRat.2 : Nat) : Int))
          (x.toRat.2*y.toRat.2*z.toRat.2) false := by
    obtain ⟨hxn, hxi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags x hx
    obtain ⟨hyn, hyi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags y hy
    obtain ⟨hzn, hzi⟩ := JuliaLean.Derived.Topic4.Group20.group20FiniteFlags z hz
    simp only [fmaResultSpec, hxn, hxi, hyn, hyi, hzn, hzi, hz0, Bool.false_or,
      Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false, Int.natCast_mul, Int.mul_assoc]
  constructor
  · intro h
    intro x y z _ _ _ _ _ _ _
    have hs : fmaResultSpec .f64 x y z
        (JuliaLean.base.floatfuncs.fma_IEEEFloat (floatFmaOps base) x y z) := h base .f64 x y z
    rwa [hw64 base (hbase .f64) x y z] at hs
  · intro h64
    have solve64 (x y z : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
        (hz : z.isfinite = true) (hx₀ : x.iszero = false) (hy₀ : y.iszero = false) :
        fmaResultSpec .f64 x y z
          (JuliaLean.base.floatfuncs.fma_emulated_Float64 (fma64Ops base) x y z) := by
      classical
      by_cases hc : Fma64FastBranch base x y z
      · exact fmaFloat64OfFastBranch base x y z (hbase _) hx hy hz hx₀ hy₀ hc
      · by_cases hs : Fma64ScaledNormal base x y z
        · exact fmaFloat64OfScaledNormal base x y z (hbase _) hx hy hz hx₀ hy₀ hc hs
        · exact h64 x y z hx hy hz hx₀ hy₀ hc hs
    apply fmaSingleRounding_iff_uncancelledEmulation.mpr
    intro m' T x y z hw hx hy hz hx0 hy0 hT
    rcases hT with rfl | ⟨hz0, hS⟩
    · rw [hw64 m' hw x y z]
      exact solve64 x y z hx hy hz hx0 hy0
    by_cases h64T : T = .f64
    · subst T
      rw [hw64 m' hw x y z]
      exact solve64 x y z hx hy hz hx0 hy0
    have hT : T = .f16 ∨ T = .f32 := by
      cases T
      · exact Or.inl rfl
      · exact Or.inr rfl
      · contradiction
    rw [hwSmall m' T hT hw x y z]
    apply (hspec x y z _ hx hy hz hz0).mpr
    exact fmaSmallOfNonzeroFinite hT x y z hx hy hz hx0 hy0 hz0 hS

open JuliaLean.Bindings.base.math (haveFma) in
theorem FmaSingleRounding_proven :
    JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRounding := by
  intro m
  have H := (fmaSingleRounding_iff_remainingSoftware m).mpr (by
    intro x y z hx hy hz hx₀ hy₀ hFast hScaled
    exact fmaFloat64OfOverflowedScaledAddend _ x y z (show haveFma { m with fmaWidths := [] } .f64 = false from rfl)
      hx hy hz hx₀ hy₀ hFast hScaled)
  exact H m

theorem FmaSingleRoundingReasonable_proven :
    JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRoundingReasonable :=
  JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRoundingReasonable_weaken FmaSingleRounding_proven

theorem FmaCorrectSourceBound_proven : JuliaLean.Proofs.base.floatfuncs.FmaCorrectSourceBound :=
  JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRounding_implies_FmaCorrectSourceBound FmaSingleRounding_proven

theorem FmaCorrectSourceBoundReasonable_proven : JuliaLean.Proofs.base.floatfuncs.FmaCorrectSourceBoundReasonable :=
  JuliaLean.Proofs.base.floatfuncs.FmaCorrectSourceBoundReasonable_weaken FmaCorrectSourceBound_proven

end JuliaLean.Derived.Topic4.Group18

namespace JuliaLean.Proofs.base.floatfuncsArchiveSectionA

open JuliaLean.Registry
def entries : List Entry := [
  { id := "floatfuncs-isapprox-symmetric-v2", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["isapprox"],
    statement := "For every Float16, Float32, and Float64 operand pair, same-format absolute and relative tolerances, and NaN policy, isapprox with norm=abs is symmetric, including nonfinite operands.",
    source := "base/floatfuncs.jl:166-190,230-237 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.floatfuncsArchiveSectionA.IsapproxIEEESymmetric, thm := some ``JuliaLean.Derived.Topic4.Group18.FloatfuncsIsapproxSymmetricV2_proven },
  { id := "floatfuncs-fma-exact-v2", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["fma"],
    statement := "For every IEEE format, input encoding, and runtime FMA capability, fma rounds the exact product-plus-sum once with the IEEE zero sign and NaN/infinity behavior.",
    source := "base/floatfuncs.jl:342-361,413-466 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.floatfuncsArchiveSectionA.FmaSingleRounding,
    thm := some ``JuliaLean.Derived.Topic4.Group18.FmaSingleRounding_proven,
    rprop := some ``FmaSingleRoundingReasonable,
    rweaken := some ``FmaSingleRoundingReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Derived.Topic4.Group18.FmaSingleRoundingReasonable_proven }
]
end JuliaLean.Proofs.base.floatfuncsArchiveSectionA
