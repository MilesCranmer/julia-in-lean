import JuliaLean.Proofs.base.twiceprecision.gaps.ieee
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.twiceprecision.gaps.SmallCases

open JuliaLean JuliaLean.base.float JuliaLean.base.range JuliaLean.base.twiceprecision
open JuliaLean.Promotion (Fl)
open JuliaLean.Reasonable
set_option exponentiation.threshold 2048

/-- Concrete small-float dispatch, using the supplied `linspace1` model.
Only exception kinds are specified; diagnostic formatting follows the supplied
Float64 dispatch convention.
Julia source: base/twiceprecision.jl:737-750 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _linspace1(::Type{T}, start, stop, len::Integer) where T<:IEEEFloat
    len >= 0 || throw(ArgumentError("range($start, stop=$stop, length=$len): negative length"))
    if len <= 1
        len == 1 && (start == stop || throw(ArgumentError("range($start, stop=$stop, length=$len): endpoints differ")))
        # Ensure that first(r)==start and last(r)==stop even for len==0
        # The output type must be consistent with steprangelen_hp
        if T<:Union{Float32,Float16}
            return StepRangeLen{T}(Float64(start), Float64(start) - Float64(stop), len, 1)
        else # T == Float64
            return StepRangeLen(TwicePrecision(start, zero(T)), TwicePrecision(start, -stop), len, 1)
        end
    end
    throw(ArgumentError("should only be called for len < 2, got $len"))
end
```
-/
def shortRange (T : FTy) (start stop : FV T) (len : JInt .i64) :
    JlX (IEEE.SmallRange T) :=
  linspace1 (jintOps .i64) (fvArithmetic T) (fun _ => "") (fun _ => "")
    (fun _ => true) Fl.convert (IEEE.make T)
    (fun _ _ _ _ => .error (.jl (.argumentError "inactive dispatch")))
    (fun msg _ _ _ => msg) start stop len

/-- The source explicitly requires these endpoints even when the range is empty.
The statement quantifies over all finite endpoints and both short lengths.
-/
def ShortEndpointsExact (T : FTy) : Prop :=
  ∀ (a b : FV T) (n : JInt .i64) (r : IEEE.SmallRange T),
    Spec.finite a → Spec.finite b → 0 ≤ n.val → n.val ≤ 1 →
    shortRange T a b n = .ok r →
    Spec.sameResult (IEEE.first T r) a ∧ Spec.sameResult (IEEE.last T r) b

def ShortEndpointsExactF16 : Prop := ShortEndpointsExact .f16

def ShortEndpointsExactF16Reasonable : Prop :=
  ∀ (a b : FV .f16) (n : JInt .i64) (r : IEEE.SmallRange .f16),
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    Spec.finite a → Spec.finite b → 0 ≤ n.val → n.val ≤ 1 →
    shortRange .f16 a b n = .ok r →
    Spec.sameResult (IEEE.first .f16 r) a ∧ Spec.sameResult (IEEE.last .f16 r) b

theorem shortEndpointsExactF16Reasonable_weaken :
    ShortEndpointsExactF16 → ShortEndpointsExactF16Reasonable :=
  fun h a b n r _ _ _ => h a b n r

section ShortEndpointsF16Proof

open JuliaLean.Proofs.base.float
open JuliaLean.Proofs.RemainingGaps

private theorem shortRangeF16_ok (a b : FV .f16) (n : JInt .i64) (r : IEEE.SmallRange .f16)
    (h0 : 0 ≤ n.val) (h1 : n.val ≤ 1) (h : shortRange .f16 a b n = .ok r) :
    r = ⟨Fl.convert a, sub_IEEEFloat (Fl.convert a) (Fl.convert b), n, Spec.i64 1⟩ ∧
      (n.val = 1 → eq_IEEEFloat a b = true) := by
  unfold shortRange linspace1 at h
  have hlt : JuliaLean.base.int.ltSame n (JuliaLean.base.int.lit .i64 0) = false := by
    change JuliaLean.base.int.ltSame n (Spec.i64 0) = false
    rw [Spec.ltI64, Spec.i64_zero]
    exact decide_eq_false (by omega)
  have hle : JuliaLean.base.int.leSame n (JuliaLean.base.int.lit .i64 1) = true := by
    change JuliaLean.base.int.leSame n (Spec.i64 1) = true
    rw [Spec.leI64, Spec.i64_one]
    exact decide_eq_true h1
  simp only [jintOps, fvArithmetic, hlt, hle, Bool.false_eq_true, ite_false, ite_true] at h
  have hmakeOk (hm : IEEE.make .f16 (Fl.convert a) (sub_IEEEFloat (Fl.convert a) (Fl.convert b))
      n (JuliaLean.base.int.lit .i64 1) = .ok r) :
      r = ⟨Fl.convert a, sub_IEEEFloat (Fl.convert a) (Fl.convert b), n, Spec.i64 1⟩ := by
    unfold IEEE.make at hm
    split at hm
    · cases hm
    · split at hm
      · exact (Except.ok.inj hm).symm
      · cases hm
  by_cases hn1 : n.val = 1
  · have heq : JuliaLean.base.int.eqSame n (JuliaLean.base.int.lit .i64 1) = true := by
      change JuliaLean.base.int.eqSame n (Spec.i64 1) = true
      rw [JuliaLean.Proofs.base.int.eqSame_eq, Spec.i64_one]
      exact decide_eq_true hn1
    cases hab : eq_IEEEFloat a b with
    | false =>
      simp only [heq, hab, Bool.not_false, ite_true] at h
      cases h
    | true =>
      simp only [heq, hab, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at h
      exact ⟨hmakeOk h, fun _ => rfl⟩
  · have heq : JuliaLean.base.int.eqSame n (JuliaLean.base.int.lit .i64 1) = false := by
      change JuliaLean.base.int.eqSame n (Spec.i64 1) = false
      rw [JuliaLean.Proofs.base.int.eqSame_eq, Spec.i64_one]
      exact decide_eq_false hn1
    simp only [heq, Bool.false_eq_true, ite_false] at h
    exact ⟨hmakeOk h, fun hbad => absurd hbad hn1⟩

private theorem f16_key_bound (x : FV .f16) (hx : x.isfinite = true) :
    x.key.natAbs < 2 ^ 40 := by
  have hemax : x.expField < 31 := by
    have he : x.expField < 2 ^ 5 := Nat.mod_lt _ (by decide)
    have hemaxEq : FTy.f16.fmt.emax = 31 := rfl
    have hne : x.expField ≠ 31 := by simpa only [Fl.isfinite, bne_iff_ne, hemaxEq] using hx
    omega
  have hfrac : x.frac < 2 ^ 10 := Nat.mod_lt _ (by decide)
  have hkf := EpsilonProofs.key_fields x
  have habs : x.key.natAbs =
      (x.frac + if x.expField = 0 then 0 else 2 ^ 10) * 2 ^ (x.expField - 1) := by
    have hsb : FTy.f16.fmt.sb = 10 := rfl
    rw [hkf, hsb]
    generalize ((x.frac + if x.expField = 0 then 0 else 2 ^ 10) *
      2 ^ (x.expField - 1) : Nat) = q
    cases x.signbit <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, Int.natAbs_neg, Int.natAbs_natCast]
  rw [habs]
  have h1 : x.frac + (if x.expField = 0 then 0 else 2 ^ 10) < 2 ^ 11 := by
    split <;> omega
  have h2 : 2 ^ (x.expField - 1) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : (x.frac + if x.expField = 0 then 0 else 2 ^ 10) * 2 ^ (x.expField - 1) <
      2 ^ 11 * 2 ^ 29 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ h2)
  simpa only [show (2 ^ 11 : Nat) * 2 ^ 29 = 2 ^ 40 by decide] using h3

private theorem f16_widen_key_eq (x : FV .f16) (hx : x.isfinite = true) :
    (Fl.convert x : F64).isfinite = true ∧
      (Fl.convert x : F64).toRat.1 * (2 ^ 24 : Int) = x.key * (Fl.convert x : F64).toRat.2 := by
  let y : F64 := Fl.convert x
  have hw := Fl.convert_widen_key JuliaLean.Promotion.good_half JuliaLean.Promotion.good_double
    (by decide) (by decide) (by decide) x
  have hy : y.isfinite = true := hw.2.2.1.trans hx
  refine ⟨hy, ?_⟩
  have hdx := (Fl.toRat_key JuliaLean.Promotion.good_half x hx).1
  have hkx := (Fl.toRat_key JuliaLean.Promotion.good_half x hx).2
  change x.toRat.1 * (FTy.f16.fmt.den : Int) = x.key * x.toRat.2 at hkx
  have hden : (FTy.f16.fmt.den : Int) = 2 ^ 24 := by decide
  rw [hden] at hkx
  have hc : y.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (y.toRat.2 : Int) := (hw.2.2.2.2 hx).2
  have hdxPos : 0 < x.toRat.2 := finite_denominator_positive x hx
  have hdx0 : (x.toRat.2 : Int) ≠ 0 := fun h0 => Nat.ne_of_gt hdxPos (Int.ofNat.inj h0)
  apply Int.eq_of_mul_eq_mul_right hdx0
  calc
    y.toRat.1 * (2 ^ 24 : Int) * x.toRat.2 = (y.toRat.1 * x.toRat.2) * (2 ^ 24 : Int) := by ac_rfl
    _ = (x.toRat.1 * y.toRat.2) * (2 ^ 24 : Int) := by rw [hc]
    _ = (x.toRat.1 * (2 ^ 24 : Int)) * y.toRat.2 := by ac_rfl
    _ = (x.key * x.toRat.2) * y.toRat.2 := by rw [hkx]
    _ = x.key * y.toRat.2 * x.toRat.2 := by ac_rfl

private theorem roundRat_dyadic24_exact (z : Int) (s : Bool) (hz : z.natAbs < 2 ^ 41) :
    (Fl.roundRat z (2 ^ 24) s : F64).isfinite = true ∧
      (Fl.roundRat z (2 ^ 24) s : F64).toRat.1 * (2 ^ 24 : Int) =
        z * (Fl.roundRat z (2 ^ 24) s : F64).toRat.2 := by
  let r : F64 := Fl.roundRat z (2 ^ 24) s
  change r.isfinite = true ∧ r.toRat.1 * (2 ^ 24 : Int) = z * r.toRat.2
  by_cases hz0 : z = 0
  · subst z
    have hr : r = Fl.zero s := by
      simp only [r, Fl.roundRat, beq_iff_eq, show (2 ^ 24 : Nat) ≠ 0 by decide, ite_false, ite_true]
    rw [hr]
    exact ⟨DivisionZero.zero_finite .f64 s, by
      rw [DivisionZero.zero_rat_numerator .f64 s, Int.zero_mul, Int.zero_mul]⟩
  · have hpos : 0 < z.natAbs := by omega
    let e := Fl.floorLog2Rat z.natAbs (2 ^ 24)
    have helo : -24 ≤ e := by
      have h := RoundTrip.exponent_ge_of_scaled z.natAbs (2 ^ 24) 0 (-24) (by decide) (by
        simp only [show (-24 : Int).toNat = 0 from rfl, show (-(-24 : Int)).toNat = 24 from rfl,
          Nat.pow_zero, Nat.mul_one]
        omega)
      omega
    have hehi : e < 17 := by
      apply RationalFinite.floorLog2Rat_lt_of_lt_pow z.natAbs (2 ^ 24) 17 hpos (by decide)
      have hpow : (2 ^ 24 : Nat) * 2 ^ 17 = 2 ^ 41 := by decide
      omega
    let k := max (e - 52) (-1074 : Int)
    have hkEq : k = e - 52 := by dsimp [k]; rw [Int.max_def]; split <;> omega
    have hk24 : k ≤ -24 := by omega
    have hklo : -1074 ≤ k := by omega
    have hkhi : k + 1 + 1023 + 52 < 2047 := by omega
    let q := RationalError.roundedPayload z.natAbs (2 ^ 24) k
    have hqeq : q = z.natAbs * 2 ^ ((-24 - k).toNat) := by
      have hd := RoundTrip.roundedPayload_dyadic z.natAbs (-24) k hk24
      simpa only [show (-24 : Int).toNat = 0 from rfl, show (-(-24 : Int)).toNat = 24 from rfl,
        Nat.pow_zero, Nat.mul_one] using hd
    have hq : q ≤ 2 ^ 53 :=
      RationalScale.scaled_roundQuotient_bound z.natAbs (2 ^ 24) 52 k (by decide) (by omega)
    have hnorm : 2 ^ 52 ≤ q ∨ k = -1074 :=
      RationalError.roundedPayload_normalized z.natAbs (2 ^ 24) 52 (-1074) hpos (by decide)
    have hrpack : r = Fl.packRounded (decide (z < 0)) q k := by
      have hsb : FTy.f64.fmt.sb = 52 := rfl
      have hbias : FTy.f64.fmt.bias = 1023 := rfl
      have hemax : FTy.f64.fmt.emax = 2047 := rfl
      simp only [r, Fl.roundRat, beq_iff_eq, show (2 ^ 24 : Nat) ≠ 0 by decide, hz0, ite_false,
        hsb, hbias, hemax]
      change (if e ≥ (2047 : Int) - 1023 then _ else
        if e < -((1023 : Int) + 52) - 1 then _ else _) = _
      rw [if_neg (by omega), if_neg (by omega)]
      rfl
    have hrf : r.isfinite = true := by
      rw [hrpack]
      exact FloatPacking.packRounded_finite .f64 _ q k hq hklo hkhi
    refine ⟨hrf, ?_⟩
    have hv := DecodedPacking.packRounded_value (f := FTy.f64.fmt) (decide (z < 0)) q k hq hklo hkhi hnorm
    rw [← hrpack] at hv
    have hk0 : k.toNat = 0 := by omega
    have hsign : DecodedPacking.signedMantissa (decide (z < 0)) q =
        z * ((2 ^ ((-24 - k).toNat) : Nat) : Int) := by
      rw [hqeq, DecodedPacking.signedMantissa]
      simp only [Int.natCast_mul]
      by_cases hneg : z < 0
      · simp only [decide_eq_true hneg, ite_true]
        rw [show (z.natAbs : Int) = -z by omega, Int.neg_mul, Int.neg_neg]
      · simp only [decide_eq_false hneg, Bool.false_eq_true, ite_false]
        rw [show (z.natAbs : Int) = z by omega]
    have hpowSplit : 2 ^ (-k).toNat = 2 ^ 24 * 2 ^ ((-24 - k).toNat) := by
      rw [← Nat.pow_add]
      exact congrArg (2 ^ ·) (by omega)
    rw [hsign, hk0, Nat.pow_zero, Int.natCast_one, Int.mul_one, hpowSplit, Int.natCast_mul] at hv
    have hposPow : ((2 ^ ((-24 - k).toNat) : Nat) : Int) ≠ 0 := by
      have hp : 0 < 2 ^ ((-24 - k).toNat) := Nat.pow_pos (by decide)
      omega
    apply Int.eq_of_mul_eq_mul_right hposPow
    calc
      r.toRat.1 * (2 ^ 24 : Int) * ((2 ^ ((-24 - k).toNat) : Nat) : Int)
          = r.toRat.1 * (((2 ^ 24 : Nat) : Int) * ((2 ^ ((-24 - k).toNat) : Nat) : Int)) := by
            rw [show ((2 ^ 24 : Nat) : Int) = (2 ^ 24 : Int) by rfl, Int.mul_assoc]
      _ = z * ((2 ^ ((-24 - k).toNat) : Nat) : Int) * r.toRat.2 := hv
      _ = z * r.toRat.2 * ((2 ^ ((-24 - k).toNat) : Nat) : Int) := by ac_rfl

private theorem f16_sub_neg_add_recover (a b : FV .f16) (ha : a.isfinite = true)
    (hb : b.isfinite = true) :
    let A : F64 := Fl.convert a
    let B : F64 := Fl.convert b
    let D : F64 := sub_IEEEFloat A B
    D.isfinite = true ∧
      Spec.numEq (Fl.convert (add_IEEEFloat A
        (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub (Spec.i64 0) (Spec.i64 1))) D)) :
          FV .f16) b := by
  let A : F64 := Fl.convert a
  let B : F64 := Fl.convert b
  let D : F64 := sub_IEEEFloat A B
  obtain ⟨hAf, hAk⟩ := f16_widen_key_eq a ha
  obtain ⟨hBf, hBk⟩ := f16_widen_key_eq b hb
  have hAd := finite_denominator_positive A hAf
  have hBd := finite_denominator_positive B hBf
  have haKey := f16_key_bound a ha
  have hbKey := f16_key_bound b hb
  have hDiffBound : (a.key - b.key).natAbs < 2 ^ 41 := by omega
  have hDeq : D = Fl.roundRat (a.key - b.key) (2 ^ 24) (A.signbit && !B.signbit) := by
    have hsub : D = Fl.roundRat (A.toRat.1 * (B.toRat.2 : Int) - B.toRat.1 * (A.toRat.2 : Int))
        (A.toRat.2 * B.toRat.2) (A.signbit && !B.signbit) :=
      EpsilonProofs.sub_finite_rational A B hAf hBf
    rw [hsub]
    have hnum : (A.toRat.1 * (B.toRat.2 : Int) - B.toRat.1 * (A.toRat.2 : Int)) * (2 ^ 24 : Int) =
        (a.key - b.key) * ((A.toRat.2 * B.toRat.2 : Nat) : Int) := by
      rw [Int.natCast_mul]
      calc
        (A.toRat.1 * (B.toRat.2 : Int) - B.toRat.1 * (A.toRat.2 : Int)) * (2 ^ 24 : Int)
            = (A.toRat.1 * (2 ^ 24 : Int)) * B.toRat.2 - (B.toRat.1 * (2 ^ 24 : Int)) * A.toRat.2 := by
              rw [Int.sub_mul]
              congr 1 <;> ac_rfl
        _ = (a.key * A.toRat.2) * B.toRat.2 - (b.key * B.toRat.2) * A.toRat.2 := by rw [hAk, hBk]
        _ = (a.key - b.key) * (A.toRat.2 * B.toRat.2) := by
              rw [Int.sub_mul]
              congr 1 <;> ac_rfl
    calc
      Fl.roundRat (A.toRat.1 * (B.toRat.2 : Int) - B.toRat.1 * (A.toRat.2 : Int)) (A.toRat.2 * B.toRat.2) _
          = Fl.roundRat ((A.toRat.1 * (B.toRat.2 : Int) - B.toRat.1 * (A.toRat.2 : Int)) * (2 ^ 24 : Int))
              ((A.toRat.2 * B.toRat.2) * 2 ^ 24) _ :=
            (RoundTrip.roundRat_common_factor _ _ (2 ^ 24) _ (Nat.mul_pos hAd hBd) (by decide)).symm
      _ = Fl.roundRat ((a.key - b.key) * ((A.toRat.2 * B.toRat.2 : Nat) : Int))
              (2 ^ 24 * (A.toRat.2 * B.toRat.2)) _ := by
            rw [hnum, Nat.mul_comm (A.toRat.2 * B.toRat.2) (2 ^ 24)]
      _ = Fl.roundRat (a.key - b.key) (2 ^ 24) _ :=
            RoundTrip.roundRat_common_factor _ (2 ^ 24) (A.toRat.2 * B.toRat.2) _
              (by decide) (Nat.mul_pos hAd hBd)
  obtain ⟨hDf, hDk⟩ := roundRat_dyadic24_exact (a.key - b.key) (A.signbit && !B.signbit) hDiffBound
  rw [← hDeq] at hDf hDk
  refine ⟨hDf, ?_⟩
  let m1 : F64 := floatOfInt .f64 (JuliaLean.base.int.sub (Spec.i64 0) (Spec.i64 1))
  have hm1Nan : m1.isnan = false := by decide +kernel
  have hm1Inf : m1.isinf = false := by decide +kernel
  have hm1Zero : m1.iszero = false := by decide +kernel
  have hm1Sign : m1.signbit = true := by decide +kernel
  have hm1Rat : m1.toRat.1 = -(m1.toRat.2 : Int) := by decide +kernel
  have hm1Den : 0 < m1.toRat.2 := by decide +kernel
  let P : F64 := mul_IEEEFloat m1 D
  have hPeq : P = Fl.roundRat (b.key - a.key) (2 ^ 24) (true != D.signbit) := by
    have hDd := finite_denominator_positive D hDf
    have hmul : P = Fl.roundRat (-D.toRat.1) D.toRat.2 (true != D.signbit) := by
      simp only [P, mul_IEEEFloat, mul_float, JuliaLean.C.jlMulFloat, DivisionZero.finish_ieee,
        JuliaLean.C.floatMul, hm1Nan, hm1Inf, hm1Zero, hm1Sign, hm1Rat,
        DivisionZero.finite_not_nan D hDf, DivisionZero.finite_not_inf D hDf,
        Bool.false_eq_true, Bool.false_and, Bool.false_or, ite_false]
      rw [Int.neg_mul, Int.mul_comm (m1.toRat.2 : Int), ← Int.neg_mul, Nat.mul_comm m1.toRat.2]
      exact RoundTrip.roundRat_common_factor _ _ _ _ hDd hm1Den
    rw [hmul]
    have hnum : (-D.toRat.1) * (2 ^ 24 : Int) = (b.key - a.key) * (D.toRat.2 : Int) := by
      have hneg := congrArg (fun t : Int => -t) hDk
      rw [← Int.neg_mul, ← Int.neg_mul, show -(a.key - b.key) = b.key - a.key by omega] at hneg
      exact hneg
    calc
      Fl.roundRat (-D.toRat.1) D.toRat.2 _
          = Fl.roundRat ((-D.toRat.1) * (2 ^ 24 : Int)) (D.toRat.2 * 2 ^ 24) _ :=
            (RoundTrip.roundRat_common_factor _ _ (2 ^ 24) _ hDd (by decide)).symm
      _ = Fl.roundRat ((b.key - a.key) * (D.toRat.2 : Int)) (2 ^ 24 * D.toRat.2) _ := by
            rw [hnum, Nat.mul_comm D.toRat.2 (2 ^ 24)]
      _ = Fl.roundRat (b.key - a.key) (2 ^ 24) _ :=
            RoundTrip.roundRat_common_factor _ (2 ^ 24) D.toRat.2 _ (by decide) hDd
  obtain ⟨hPf, hPk⟩ := roundRat_dyadic24_exact (b.key - a.key) (true != D.signbit) (by omega)
  rw [← hPeq] at hPf hPk
  have hPd := finite_denominator_positive P hPf
  let S : F64 := add_IEEEFloat A P
  have hSeq : S = Fl.roundRat B.toRat.1 B.toRat.2 (A.signbit && P.signbit) := by
    have hadd : S = Fl.roundRat (A.toRat.1 * P.toRat.2 + P.toRat.1 * A.toRat.2)
        (A.toRat.2 * P.toRat.2) (A.signbit && P.signbit) := by
      simp only [S, add_IEEEFloat, add_float, JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee,
        JuliaLean.C.floatAdd, DivisionZero.finite_not_nan A hAf, DivisionZero.finite_not_inf A hAf,
        DivisionZero.finite_not_nan P hPf, DivisionZero.finite_not_inf P hPf,
        Bool.false_eq_true, ite_false]
    rw [hadd]
    have hnum : (A.toRat.1 * P.toRat.2 + P.toRat.1 * A.toRat.2) * (2 ^ 24 : Int) =
        b.key * ((A.toRat.2 * P.toRat.2 : Nat) : Int) := by
      rw [Int.natCast_mul]
      calc
        (A.toRat.1 * P.toRat.2 + P.toRat.1 * A.toRat.2) * (2 ^ 24 : Int)
            = (A.toRat.1 * (2 ^ 24 : Int)) * P.toRat.2 + (P.toRat.1 * (2 ^ 24 : Int)) * A.toRat.2 := by
              rw [Int.add_mul]; congr 1 <;> ac_rfl
        _ = (a.key * A.toRat.2) * P.toRat.2 + ((b.key - a.key) * P.toRat.2) * A.toRat.2 := by
              rw [hAk, hPk]
        _ = (a.key + (b.key - a.key)) * (A.toRat.2 * P.toRat.2) := by
              rw [Int.add_mul]; congr 1 <;> ac_rfl
        _ = b.key * (A.toRat.2 * P.toRat.2) := by rw [show a.key + (b.key - a.key) = b.key by omega]
    calc
      Fl.roundRat (A.toRat.1 * P.toRat.2 + P.toRat.1 * A.toRat.2) (A.toRat.2 * P.toRat.2) _
          = Fl.roundRat ((A.toRat.1 * P.toRat.2 + P.toRat.1 * A.toRat.2) * (2 ^ 24 : Int))
              ((A.toRat.2 * P.toRat.2) * 2 ^ 24) _ :=
            (RoundTrip.roundRat_common_factor _ _ (2 ^ 24) _ (Nat.mul_pos hAd hPd) (by decide)).symm
      _ = Fl.roundRat (b.key * ((A.toRat.2 * P.toRat.2 : Nat) : Int))
              (2 ^ 24 * (A.toRat.2 * P.toRat.2)) _ := by
            rw [hnum, Nat.mul_comm (A.toRat.2 * P.toRat.2) (2 ^ 24)]
      _ = Fl.roundRat b.key (2 ^ 24) _ :=
            RoundTrip.roundRat_common_factor _ (2 ^ 24) (A.toRat.2 * P.toRat.2) _
              (by decide) (Nat.mul_pos hAd hPd)
      _ = Fl.roundRat (b.key * (B.toRat.2 : Int)) (2 ^ 24 * B.toRat.2) _ :=
            (RoundTrip.roundRat_common_factor _ (2 ^ 24) B.toRat.2 _ (by decide) hBd).symm
      _ = Fl.roundRat (B.toRat.1 * (2 ^ 24 : Int)) (B.toRat.2 * 2 ^ 24) _ := by
            rw [← hBk, Nat.mul_comm (2 ^ 24) B.toRat.2]
      _ = Fl.roundRat B.toRat.1 B.toRat.2 _ :=
            RoundTrip.roundRat_common_factor _ _ (2 ^ 24) _ hBd (by decide)
  change Spec.numEq (Fl.convert S : FV .f16) b
  rw [hSeq]
  by_cases hBz : B.toRat.1 = 0
  · have hrz (t : Bool) : (Fl.roundRat B.toRat.1 B.toRat.2 t : F64) = Fl.zero t := by
      simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hBd, hBz, ite_false, ite_true]
    have hBz' : B = Fl.zero B.signbit :=
      (RoundTrip.roundRat_toRat .f64 B hBf).symm.trans (hrz B.signbit)
    rw [hrz, ← IEEE.f16WidenNarrow b hb]
    change Spec.numEq (Fl.convert (Fl.zero (A.signbit && P.signbit) : F64) : FV .f16)
      (Fl.convert B : FV .f16)
    rw [hBz']
    generalize (A.signbit && P.signbit) = s1
    generalize B.signbit = s2
    cases s1 <;> cases s2 <;> decide +kernel
  · have hS_eq_B : (Fl.roundRat B.toRat.1 B.toRat.2 (A.signbit && P.signbit) : F64) = B := by
      calc
        _ = Fl.roundRat B.toRat.1 B.toRat.2 B.signbit := by
          simp only [Fl.roundRat, beq_iff_eq, hBz, ite_false]
        _ = B := RoundTrip.roundRat_toRat .f64 B hBf
    rw [hS_eq_B, IEEE.f16WidenNarrow b hb]
    have hbnan : b.isnan = false := DivisionZero.finite_not_nan b hb
    simp [Spec.numEq, eq_IEEEFloat, eq_float, JuliaLean.C.jlEqFloat, Fl.eq, hbnan]

private theorem eqF16_trans (x y z : FV .f16)
    (hxy : eq_IEEEFloat x y = true) (hyz : eq_IEEEFloat y z = true) :
    eq_IEEEFloat x z = true := by
  have notNaN (u v : FV .f16) (h : eq_IEEEFloat u v = true) : u.isnan = false ∧ v.isnan = false := by
    cases hu : u.isnan <;> cases hv : v.isnan <;>
      simp only [eq_IEEEFloat, eq_float, JuliaLean.C.jlEqFloat, Fl.eq, hu, hv,
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.false_eq_true] at h
    exact ⟨rfl, rfl⟩
  have ⟨hx, hy⟩ := notNaN x y hxy
  have ⟨_, hz⟩ := notNaN y z hyz
  change Fl.eq x y = true at hxy
  change Fl.eq y z = true at hyz
  change Fl.eq x z = true
  rw [Fl.eq_key hx hy, decide_eq_true_eq] at hxy
  rw [Fl.eq_key hy hz, decide_eq_true_eq] at hyz
  rw [Fl.eq_key hx hz, decide_eq_true_eq]
  exact hxy.trans hyz

theorem shortEndpointsExactF16_proven : ShortEndpointsExactF16 := by
  intro a b n r ha hb h0 h1 hr
  obtain ⟨hrEq, hab1⟩ := shortRangeF16_ok a b n r h0 h1 hr
  obtain ⟨hDf, hLast0⟩ := f16_sub_neg_add_recover a b ha hb
  have hAf : (Fl.convert a : F64).isfinite = true := (f16_widen_key_eq a ha).1
  have hFirst : Spec.sameResult (IEEE.first .f16 r) a := by
    rw [hrEq]
    have h := IEEE.indexCoreAtOffsetOne .f16 (Fl.convert a)
      (sub_IEEEFloat (Fl.convert a) (Fl.convert b)) n hAf hDf
    rw [IEEE.f16WidenNarrow a ha] at h
    exact h
  refine ⟨hFirst, ?_⟩
  by_cases hn1 : n.val = 1
  · have hnEq : n = Spec.i64 1 := Subtype.ext (hn1.trans Spec.i64_one.symm)
    have hLastEq : IEEE.last .f16 r = IEEE.first .f16 r := by
      rw [hrEq]
      simp only [IEEE.last, IEEE.first, hnEq]
    rw [hLastEq]
    obtain ⟨v, hv, hva⟩ := hFirst
    exact ⟨v, hv, eqF16_trans v a b hva (hab1 hn1)⟩
  · have hn0 : n.val = 0 := by omega
    have hnEq : n = Spec.i64 0 := Subtype.ext (hn0.trans Spec.i64_zero.symm)
    rw [hrEq, hnEq]
    exact ⟨_, rfl, hLast0⟩

theorem shortEndpointsExactF16Reasonable_proven : ShortEndpointsExactF16Reasonable :=
  shortEndpointsExactF16Reasonable_weaken shortEndpointsExactF16_proven

end ShortEndpointsF16Proof

def ShortEndpointsExactF32 : Prop := ShortEndpointsExact .f32

def emptyF32 : IEEE.SmallRange .f32 :=
  ⟨Fl.ofBits 0x3ff0000000000000, Fl.ofBits 0x3ff0000000000000,
    Spec.i64 0, Spec.i64 1⟩

def oneF32 : FV .f32 := Spec.literal .f32 1

def tinyF32 : FV .f32 := Spec.literal .f32 1 100000000000000000000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem emptyF32_constructed :
    shortRange .f32 oneF32 tinyF32 (Spec.i64 0) = .ok emptyF32 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem emptyF32_last : IEEE.last .f32 emptyF32 = .ok (Fl.zero false) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem shortEndpointsExactF32_refuted : ¬ ShortEndpointsExactF32 := by
  intro h
  have claimed := h oneF32 tinyF32 (Spec.i64 0) emptyF32
    (by decide) (by decide) (by decide) (by decide) emptyF32_constructed
  have hlast := claimed.2
  rw [emptyF32_last, Spec.sameResult_ok] at hlast
  have mismatch : ¬ Spec.numEq (Fl.zero false : FV .f32) tinyF32 := by decide
  exact mismatch hlast

def ShortEndpointsExactF32Reasonable : Prop :=
  ∀ (a b : FV .f32) (n : JInt .i64) (r : IEEE.SmallRange .f32),
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    Spec.finite a → Spec.finite b → 0 ≤ n.val → n.val ≤ 1 →
    shortRange .f32 a b n = .ok r →
    Spec.sameResult (IEEE.first .f32 r) a ∧ Spec.sameResult (IEEE.last .f32 r) b

theorem shortEndpointsExactF32Reasonable_weaken :
    ShortEndpointsExactF32 → ShortEndpointsExactF32Reasonable :=
  fun h a b n r _ _ _ => h a b n r

private def largeF32 : FV .f32 := Fl.ofBits 0x5d800000

private def emptyF32Large : IEEE.SmallRange .f32 :=
  ⟨Fl.ofBits 0x43b0000000000000, Fl.ofBits 0x43b0000000000000,
    Spec.i64 0, Spec.i64 1⟩

theorem shortEndpointsExactF32Reasonable_refuted : ¬ ShortEndpointsExactF32Reasonable := by
  intro h
  have hmake : shortRange .f32 largeF32 oneF32 (Spec.i64 0) = .ok emptyF32Large := by decide
  have hlast : IEEE.last .f32 emptyF32Large = .ok (Fl.zero false) := by decide
  have claimed := (h largeF32 oneF32 (Spec.i64 0) emptyF32Large
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hmake).2
  rw [hlast, Spec.sameResult_ok] at claimed
  exact (show ¬ Spec.numEq (Fl.zero false : FV .f32) oneF32 by decide) claimed

/-- Public witness: range(Float16(0.1), step=Float16(0.3), length=3419). -/
def halfTieRange : IEEE.SmallRange .f16 :=
  ⟨Fl.ofBits 0x3fb999999999999a, Fl.ofBits 0x3fd3333333333333,
    Spec.i64 3419, Spec.i64 1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem halfTie_grid :
    IEEE.grid .f16 (Spec.i64 1) (Spec.i64 3) (Spec.i64 3419) (Spec.i64 10) =
      .ok halfTieRange := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem halfTie_public :
    IEEE.startStep .f16 (Spec.literal .f16 1 10) (Spec.literal .f16 3 10)
      (Spec.i64 3419) = .ok halfTieRange := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem halfTie_index :
    IEEE.get .f16 halfTieRange (Spec.i64 3419) = .ok (Fl.ofBits 0x6401) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rationalGridRoundedF16_refuted : ¬ IEEE.RationalGridRoundedF16 := by
  intro h
  have noOverflow : ∀ j : Int, 1 ≤ j → j ≤ (Spec.i64 3419).val →
      IntTy.i64.min ≤ (Spec.i64 1).val + (j - 1) * (Spec.i64 3).val ∧
      (Spec.i64 1).val + (j - 1) * (Spec.i64 3).val ≤ IntTy.i64.max := by
    intro j hj hn
    change j ≤ 3419 at hn
    change -9223372036854775808 ≤ 1 + (j - 1) * 3 ∧
      1 + (j - 1) * 3 ≤ 9223372036854775807
    omega
  have claimed := h (Spec.i64 1) (Spec.i64 3) (Spec.i64 3419) (Spec.i64 10)
    (Spec.i64 3419) halfTieRange (by decide) (by decide) (by decide)
    noOverflow halfTie_grid
  rw [halfTie_index, Spec.sameResult_ok] at claimed
  have mismatch : ¬ Spec.numEq (Fl.ofBits 0x6401 : FV .f16)
      (Spec.round .f16 (Spec.rationalGrid (Spec.i64 1).val (Spec.i64 3).val
        (Spec.i64 10).val.toNat (Spec.i64 3419).val)) := by decide
  exact mismatch claimed

def singleTieRange : IEEE.SmallRange .f32 :=
  ⟨Fl.ofBits 0x3fd5555555555555, Fl.ofBits 0x3fd5555555555555,
    Spec.i64 50331657, Spec.i64 1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem singleTie_grid :
    IEEE.grid .f32 (Spec.i64 1) (Spec.i64 1) (Spec.i64 50331657) (Spec.i64 3) =
      .ok singleTieRange := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem singleTie_public :
    IEEE.startStep .f32 (Spec.literal .f32 1 3) (Spec.literal .f32 1 3)
      (Spec.i64 50331657) = .ok singleTieRange := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem singleTie_index :
    IEEE.get .f32 singleTieRange (Spec.i64 50331657) = .ok (Fl.ofBits 0x4b800001) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rationalGridRoundedF32_refuted : ¬ IEEE.RationalGridRoundedF32 := by
  intro h
  have noOverflow : ∀ j : Int, 1 ≤ j → j ≤ (Spec.i64 50331657).val →
      IntTy.i64.min ≤ (Spec.i64 1).val + (j - 1) * (Spec.i64 1).val ∧
      (Spec.i64 1).val + (j - 1) * (Spec.i64 1).val ≤ IntTy.i64.max := by
    intro j hj hn
    change j ≤ 50331657 at hn
    change -9223372036854775808 ≤ 1 + (j - 1) * 1 ∧
      1 + (j - 1) * 1 ≤ 9223372036854775807
    omega
  have claimed := h (Spec.i64 1) (Spec.i64 1) (Spec.i64 50331657) (Spec.i64 3)
    (Spec.i64 50331657) singleTieRange (by decide) (by decide) (by decide)
    noOverflow singleTie_grid
  rw [singleTie_index, Spec.sameResult_ok] at claimed
  have mismatch : ¬ Spec.numEq (Fl.ofBits 0x4b800001 : FV .f32)
      (Spec.round .f32 (Spec.rationalGrid (Spec.i64 1).val (Spec.i64 1).val
        (Spec.i64 3).val.toNat (Spec.i64 50331657).val)) := by decide
  exact mismatch claimed

def RationalGridRoundedReasonable (T : FTy) : Prop :=
  ∀ (a s n d i : IEEE.I64) (r : IEEE.SmallRange T),
    ReasonableJInt a → ReasonableJInt s → ReasonableJInt n → ReasonableJInt d →
    ReasonableJInt i → 0 < d.val → 0 ≤ n.val → Spec.validIndex n i →
    (∀ j : Int, 1 ≤ j → j ≤ n.val →
      IntTy.i64.min ≤ a.val + (j - 1) * s.val ∧
      a.val + (j - 1) * s.val ≤ IntTy.i64.max) →
    IEEE.grid T a s n d = .ok r →
    Spec.sameResult (IEEE.get T r i)
      (Spec.round T (Spec.rationalGrid a.val s.val d.val.toNat i.val))

def RationalGridRoundedF16Reasonable : Prop := RationalGridRoundedReasonable .f16
def RationalGridRoundedF32Reasonable : Prop := RationalGridRoundedReasonable .f32

private theorem rationalGridRoundedReasonable_weaken (T : FTy) :
    IEEE.RationalGridRounded T → RationalGridRoundedReasonable T :=
  fun h a s n d i r _ _ _ _ _ => h a s n d i r

theorem rationalGridRoundedF16Reasonable_weaken :
    IEEE.RationalGridRoundedF16 → RationalGridRoundedF16Reasonable :=
  rationalGridRoundedReasonable_weaken .f16

theorem rationalGridRoundedF32Reasonable_weaken :
    IEEE.RationalGridRoundedF32 → RationalGridRoundedF32Reasonable :=
  rationalGridRoundedReasonable_weaken .f32

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rationalGridRoundedF16Reasonable_refuted : ¬ RationalGridRoundedF16Reasonable := by
  intro h
  have noOverflow : ∀ j : Int, 1 ≤ j → j ≤ (Spec.i64 3419).val →
      IntTy.i64.min ≤ (Spec.i64 1).val + (j - 1) * (Spec.i64 3).val ∧
      (Spec.i64 1).val + (j - 1) * (Spec.i64 3).val ≤ IntTy.i64.max := by
    intro j hj hn
    change j ≤ 3419 at hn
    change -9223372036854775808 ≤ 1 + (j - 1) * 3 ∧
      1 + (j - 1) * 3 ≤ 9223372036854775807
    omega
  have claimed := h (Spec.i64 1) (Spec.i64 3) (Spec.i64 3419) (Spec.i64 10)
    (Spec.i64 3419) halfTieRange (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) noOverflow halfTie_grid
  rw [halfTie_index, Spec.sameResult_ok] at claimed
  exact (by decide : ¬ Spec.numEq (Fl.ofBits 0x6401 : FV .f16)
    (Spec.round .f16 (Spec.rationalGrid 1 3 10 3419))) claimed

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rationalGridRoundedF32Reasonable_refuted : ¬ RationalGridRoundedF32Reasonable := by
  intro h
  have noOverflow : ∀ j : Int, 1 ≤ j → j ≤ (Spec.i64 50331657).val →
      IntTy.i64.min ≤ (Spec.i64 1).val + (j - 1) * (Spec.i64 1).val ∧
      (Spec.i64 1).val + (j - 1) * (Spec.i64 1).val ≤ IntTy.i64.max := by
    intro j hj hn
    change j ≤ 50331657 at hn
    change -9223372036854775808 ≤ 1 + (j - 1) * 1 ∧
      1 + (j - 1) * 1 ≤ 9223372036854775807
    omega
  have claimed := h (Spec.i64 1) (Spec.i64 1) (Spec.i64 50331657) (Spec.i64 3)
    (Spec.i64 50331657) singleTieRange (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) noOverflow singleTie_grid
  rw [singleTie_index, Spec.sameResult_ok] at claimed
  exact (by decide : ¬ Spec.numEq (Fl.ofBits 0x4b800001 : FV .f32)
    (Spec.round .f32 (Spec.rationalGrid 1 1 3 50331657))) claimed

def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-small-short-endpoints-f16", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["_linspace1(::Type{Float16},...)"],
    statement := "Successful finite Float16 endpoint/length ranges of length zero or one preserve first and last.",
    source := "base/twiceprecision.jl:741: Ensure that first(r)==start and last(r)==stop even for len==0", status := .proven,
    prop := ``ShortEndpointsExactF16, thm := some ``shortEndpointsExactF16_proven,
    rprop := some ``ShortEndpointsExactF16Reasonable,
    rweaken := some ``shortEndpointsExactF16Reasonable_weaken,
    rstatus := .proven, rthm := some ``shortEndpointsExactF16Reasonable_proven,
    notes := "Every finite Float16 is an integer multiple of 2^-24 with key magnitude < 2^40, so Float64(a) - Float64(b) has magnitude < 2^41 * 2^-24 and is exact in Float64 (53-bit significand). Thus Float64(a) + (-1)*(Float64(a) - Float64(b)) recovers Float64(b) and narrows back to b." },
  { id := "gaps-small-short-endpoints-f32", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["_linspace1(::Type{Float32},...)"],
    statement := "Successful finite Float32 endpoint/length ranges of length zero or one preserve first and last.",
    source := "base/twiceprecision.jl:741: Ensure that first(r)==start and last(r)==stop even for len==0", status := .refuted,
    refutationEvidence := .runtime, prop := ``ShortEndpointsExactF32,
    thm := some ``shortEndpointsExactF32_refuted,
    rprop := some ``ShortEndpointsExactF32Reasonable,
    rweaken := some ``shortEndpointsExactF32Reasonable_weaken,
    rstatus := .refuted, rthm := some ``shortEndpointsExactF32Reasonable_refuted,
    notes := "Both range(1f0,stop=1f-20,length=0) and range(Float32(2)^60,stop=1f0,length=0) lose their supplied nonzero stop and return 0f0 from last. The second witness has reasonable inputs." },
  { id := "gaps-small-rational-rounded-f16", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["floatrange(::Type{Float16},...)", "range_start_step_length(::Float16,::Float16,::Int64)"],
    statement := "Without integer numerator overflow, rational Float16 grids equal single rounding of the exact rational value.",
    source := "base/twiceprecision.jl:379-392; strict correct-rounding candidate", status := .refuted,
    refutationEvidence := .runtime, prop := ``IEEE.RationalGridRoundedF16,
    thm := some ``rationalGridRoundedF16_refuted,
    rprop := some ``RationalGridRoundedF16Reasonable,
    rweaken := some ``rationalGridRoundedF16Reasonable_weaken,
    rstatus := .refuted, rthm := some ``rationalGridRoundedF16Reasonable_refuted,
    notes := "range(Float16(0.1),step=Float16(0.3),length=3419)[end] is 1025 instead of nearest-even rounding of 1025.5, which is 1026. Public-constructor reachability is checked by halfTie_public." },
  { id := "gaps-small-rational-rounded-f32", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["floatrange(::Type{Float32},...)", "range_start_step_length(::Float32,::Float32,::Int64)"],
    statement := "Without integer numerator overflow, rational Float32 grids equal single rounding of the exact rational value.",
    source := "base/twiceprecision.jl:379-392; strict correct-rounding candidate", status := .refuted,
    refutationEvidence := .runtime, prop := ``IEEE.RationalGridRoundedF32,
    thm := some ``rationalGridRoundedF32_refuted,
    rprop := some ``RationalGridRoundedF32Reasonable,
    rweaken := some ``rationalGridRoundedF32Reasonable_weaken,
    rstatus := .refuted, rthm := some ``rationalGridRoundedF32Reasonable_refuted,
    notes := "range(Float32(1/3),step=Float32(1/3),length=50331657)[end] is 16777218 instead of nearest-even rounding of 16777219, which is 16777220. Public-constructor reachability is checked by singleTie_public." }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.SmallCases
