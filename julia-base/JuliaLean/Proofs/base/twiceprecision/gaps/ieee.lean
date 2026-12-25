import JuliaLean.Proofs.base.twiceprecision.gaps.dispatch
import JuliaLean.Reasonable
import JuliaLean.Proofs.base.float
import JuliaLean.Proofs.base.math
import JuliaLean.Proofs.base.intfuncs
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip
import JuliaLean.Proofs.RemainingGaps.Arithmetic.DivisionZero
import JuliaLean.Proofs.RemainingGaps.Arithmetic.DivisionArguments
import JuliaLean.Proofs.RemainingGaps.Arithmetic.IntegerRounding
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Nearest
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RemainderSigned
import JuliaLean.Proofs.base.twiceprecision.gaps.round64

/-!
Concrete Float16/Float32 StepRangeLen dispatch. Julia stores Float64 reference
and step values for these element types (base/twiceprecision.jl:339). Every
arithmetic operation below calls the supplied machine arithmetic model.
-/

namespace JuliaLean.Proofs.base.twiceprecision.gaps.IEEE

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl)
open JuliaLean.base.range JuliaLean.base.twiceprecision

abbrev I64 := JInt .i64
abbrev SmallRange (T : FTy) := StepRangeLen (FV T) F64 F64 I64

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/range.jl:533-544 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    function StepRangeLen{T,R,S,L}(ref::R, step::S, len::Integer, offset::Integer = 1) where {T,R,S,L}
        if T <: Integer && !isinteger(ref + step)
            throw(ArgumentError("StepRangeLen{<:Integer} cannot have non-integer step"))
        end
        len = convert(L, len)
        len >= zero(len) || throw(ArgumentError("length cannot be negative, got $len"))
        offset = convert(L, offset)
        L1 = oneunit(typeof(len))
        L1 <= offset <= max(L1, len) || throw(ArgumentError("StepRangeLen: offset must be in [1,$len], got $offset"))
        return new(ref, step, len, offset)
    end
end
```
-/
def make (T : FTy) (ref step : F64) (len offset : I64) : JlX (SmallRange T) :=
  if JuliaLean.base.int.ltSame len (Spec.i64 0) then
    .error (.jl (.argumentError ("length cannot be negative, got " ++ toString len.val)))
  else if JuliaLean.base.int.leSame (Spec.i64 1) offset &&
      JuliaLean.base.int.leSame offset (JuliaLean.base.int.jmax (Spec.i64 1) len) then
    .ok ⟨ref, step, len, offset⟩
  else .error (.jl (.argumentError ("StepRangeLen: offset must be in [1," ++
    toString len.val ++ "], got " ++ toString offset.val)))

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/range.jl:986-989 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function unsafe_getindex(r::StepRangeLen{T}, i::Integer) where T
    u = oftype(r.offset, i) - r.offset
    convert(T, (r.ref + u*r.step))
end
```
-/
def indexCore (T : FTy) (r : SmallRange T) (i : I64) : JlX (FV T) :=
  letI : JConvert I64 I64 := ⟨fun x => .ok x⟩
  letI : HSub I64 I64 I64 := ⟨JuliaLean.base.int.sub⟩
  letI : HMul I64 F64 F64 := ⟨fun u s =>
    mul_IEEEFloat (floatOfInt .f64 u) s⟩
  letI : HAdd F64 F64 F64 := ⟨add_IEEEFloat⟩
  letI : JConvert (FV T) F64 := ⟨fun x => .ok (Fl.convert x)⟩
  unsafe_getindex_StepRangeLen r i

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/range.jl:952-956 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _getindex(v::AbstractRange, i::Integer)
    @boundscheck checkbounds(v, i)
    unsafe_getindex(v, i)
end

```
-/
def get (T : FTy) (r : SmallRange T) (i : I64) : JlX (FV T) :=
  if JuliaLean.base.int.leSame (Spec.i64 1) i &&
      JuliaLean.base.int.leSame i r.len then indexCore T r i
  else .error (.jl .boundsError)

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/range.jl:869-869 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
first(r::StepRangeLen) = unsafe_getindex(r, 1)
```
-/
def first (T : FTy) (r : SmallRange T) : JlX (FV T) := indexCore T r (Spec.i64 1)

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/range.jl:878-878 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
last(r::StepRangeLen) = unsafe_getindex(r, length(r))
```
-/
def last (T : FTy) (r : SmallRange T) : JlX (FV T) := indexCore T r r.len

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/twiceprecision.jl:349-353 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function steprangelen_hp(::Type{T}, ref::Tuple{Integer,Integer},
                         step::Tuple{Integer,Integer}, nb::Integer,
                         len::Integer, offset::Integer) where {T<:IEEEFloat}
    StepRangeLen{T}(ref[1]/ref[2], step[1]/step[2], len, offset)
end
```
-/
def hpRatio (T : FTy) {t : IntTy} (ref step : JInt t × JInt t)
    (nb len offset : I64) : JlX (SmallRange T) :=
  steprangelenHpRatioIEEE
    (fun a b => div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 b))
    (make T) ref step nb len offset

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/twiceprecision.jl:367-371 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function steprangelen_hp(::Type{T}, ref::F_or_FF,
                         step::F_or_FF, nb::Integer,
                         len::Integer, offset::Integer) where {T<:IEEEFloat}
    StepRangeLen{T}(asF64(ref), asF64(step), len, offset)
end
```
-/
def hpFloat (T : FTy) (ref step : FV T ⊕ (FV T × FV T))
    (nb len offset : I64) : JlX (SmallRange T) :=
  steprangelenHpFloatIEEE
    (fun x => match x with
      | .inl a => asF64Scalar Fl.convert a
      | .inr ab => asF64Pair Fl.convert ab)
    (make T) ref step nb len offset

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/twiceprecision.jl:251-256 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
nbitslen(r::StepRangeLen) = nbitslen(eltype(r), length(r), r.offset)
nbitslen(::Type{T}, len, offset) where {T<:IEEEFloat} =
    min(cld(precision(T), 2), nbitslen(len, offset))
# The +1 here is for safety, because the precision of the significand
# is 1 bit higher than the number that is explicitly stored.
nbitslen(len, offset) = len < 2 ? 0 : top_set_bit(max(offset-1, len-offset) - 1) + 1
```
-/
def nbits (T : FTy) (len offset : I64) : I64 :=
  nbitslenIEEE nbitslen0I64 (precision_Type_default T) (Spec.i64 2)
    cldI64 JuliaLean.base.int.jmin len offset

/-- A dispatch record for `floatrange` only. Its floating intermediates are
Float64 because the Julia divisions in that function divide integers.
The output element type is carried by `hpRatio` and `hpFloat`.
-/
def gridOps (T : FTy) : FloatRangeOps F64 I64 I64 I64 (SmallRange T) := {
  f64RangeOps with
  nbitslen := fun _ n o => nbits T n o,
  hpRatio := hpRatio T,
  hpFloat := fun a b _nb n o => make T a b n o
}

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/twiceprecision.jl:380-392 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function floatrange(::Type{T}, start_n::Integer, step_n::Integer, len::Integer, den::Integer) where T
    len = len + 0 # promote with Int
    if len < 2 || step_n == 0
        return steprangelen_hp(T, (start_n, den), (step_n, den), 0, len, oneunit(len))
    end
    # index of smallest-magnitude value
    L = typeof(len)
    imin = clamp(round(typeof(len), -start_n/step_n+1), oneunit(L), len)
    # Compute smallest-magnitude element to 2x precision
    ref_n = start_n+(imin-1)*step_n  # this shouldn't overflow, so don't check
    nb = nbitslen(T, len, imin)
    steprangelen_hp(T, (ref_n, den), (step_n, den), nb, len, imin)
end
```
-/
def grid (T : FTy) (start step len den : I64) : JlX (SmallRange T) :=
  Dispatch.floatrange (gridOps T) (FV T) id roundIntF64 clampI64
    (floatOfInt .f64) id (Spec.i64 1) start step len den

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/twiceprecision.jl:757-772 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function rat(x)
    y = x
    a = d = 1
    b = c = 0
    m = maxintfloat(narrow(typeof(x)), Int)
    while abs(y) <= m
        f = trunc(Int, y)
        y -= f
        a, c = f*a + c, a
        b, d = f*b + d, b
        max(abs(a), abs(b)) <= convert(Int,m) || return c, d
        oftype(x,a)/oftype(x,b) == x && break
        y = inv(y)
    end
    return a, b
end
```
-/
def ratSmall (T : FTy) (x : FV T) : JlX (I64 × I64) :=
  rat {
    float := fvArithmetic T,
    integer := jintOps .i64,
    bound := floatOfInt T (Spec.i64 2048),
    convertBound := fun _ => Spec.i64 2048,
    truncInt := fun y => JuliaLean.base.twiceprecision.liftJl (round_ToZero .i64 y),
    ofInt := floatOfInt T
  } x

/-- Concrete IEEE/Int64 dispatch of the supplied source model.
Julia source: base/twiceprecision.jl:450-466 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function range_start_step_length(a::T, st::T, len::Integer) where T<:IEEEFloat
    len = len + 0 # promote with Int
    start_n, start_d = rat(a)
    step_n, step_d = rat(st)
    if start_d != 0 && step_d != 0 &&
            T(start_n/start_d) == a && T(step_n/step_d) == st
        den = lcm_unchecked(start_d, step_d)
        m = maxintfloat(T, Int)
        if abs(den*a) <= m && abs(den*st) <= m &&
                rem(den, start_d) == 0 && rem(den, step_d) == 0
            start_n *= div(den, start_d)
            step_n *= div(den, step_d)
            return floatrange(T, start_n, step_n, len, den)
        end
    end
    steprangelen_hp(T, a, st, 0, len, 1)
end
```
-/
def startStep (T : FTy) (a st : FV T) (len : I64) : JlX (SmallRange T) := do
  let (startN, startD) ← ratSmall T a
  let (stepN, stepD) ← ratSmall T st
  let convertedRatio := fun (n d : I64) =>
    (Fl.convert (div_IEEEFloat (floatOfInt .f64 n) (floatOfInt .f64 d)) : FV T)
  if !JuliaLean.base.int.eqSame startD (Spec.i64 0) &&
      !JuliaLean.base.int.eqSame stepD (Spec.i64 0) &&
      eq_IEEEFloat (convertedRatio startN startD) a &&
      eq_IEEEFloat (convertedRatio stepN stepD) st then
    let den ← lcmUncheckedI64 startD stepD
    let m := floatOfInt T (Spec.i64 (if T = .f16 then 2048 else 16777216))
    if le_IEEEFloat (abs_IEEEFloat (mul_IEEEFloat (floatOfInt T den) a)) m &&
        le_IEEEFloat (abs_IEEEFloat (mul_IEEEFloat (floatOfInt T den) st)) m then
      let rdStart ← JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.int.remSame den startD)
      if JuliaLean.base.int.eqSame rdStart (Spec.i64 0) then
        let rdStep ← JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.int.remSame den stepD)
        if JuliaLean.base.int.eqSame rdStep (Spec.i64 0) then
          let ds ← JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.int.divSame den startD)
          let dt ← JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.int.divSame den stepD)
          return ← grid T (JuliaLean.base.int.mulSame startN ds)
            (JuliaLean.base.int.mulSame stepN dt) len den
  hpFloat T (.inl a) (.inl st) (Spec.i64 0) len (Spec.i64 1)

/-- Metadata law for a successfully constructed range, independent of its values. -/
def ConstructorLength : Prop :=
  ∀ T ref step n offset r, make T ref step n offset = .ok r → r.len = n

theorem constructorLength : ConstructorLength := by
  intro T ref step n offset r h
  unfold make at h
  split at h
  · cases h
  · split at h
    · cases h
      rfl
    · cases h

/-- Finite starting values supplied to successful, nonempty public constructors
should be recovered by indexing the first element. No precision bound is assumed.
-/
def StartExact (T : FTy) : Prop :=
  ∀ (a st : FV T) (n : I64) (r : SmallRange T),
    Spec.finite a → Spec.finite st → 1 ≤ n.val →
    startStep T a st n = .ok r → Spec.sameResult (get T r (Spec.i64 1)) a

def StartExactF16 : Prop := StartExact .f16

def StartExactF16Reasonable : Prop :=
  ∀ (a st : FV .f16) (n : I64) (r : SmallRange .f16),
    JuliaLean.Reasonable.ReasonableFl a → JuliaLean.Reasonable.ReasonableFl st →
    JuliaLean.Reasonable.ReasonableJInt n →
    Spec.finite a → Spec.finite st → 1 ≤ n.val →
    startStep .f16 a st n = .ok r → Spec.sameResult (get .f16 r (Spec.i64 1)) a

theorem StartExactF16Reasonable_weaken : StartExactF16 → StartExactF16Reasonable := by
  intro full a st n r _ _ _ ha hst hn hr
  exact full a st n r ha hst hn hr

def StartExactF32 : Prop := StartExact .f32

def StartExactF32Reasonable : Prop :=
  ∀ (a st : FV .f32) (n : I64) (r : SmallRange .f32),
    JuliaLean.Reasonable.ReasonableFl a → JuliaLean.Reasonable.ReasonableFl st →
    JuliaLean.Reasonable.ReasonableJInt n →
    Spec.finite a → Spec.finite st → 1 ≤ n.val →
    startStep .f32 a st n = .ok r → Spec.sameResult (get .f32 r (Spec.i64 1)) a

theorem StartExactF32Reasonable_weaken : StartExactF32 → StartExactF32Reasonable := by
  intro full a st n r _ _ _ ha hst hn hr
  exact full a st n r ha hst hn hr

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps in
private theorem getAtReference (T : FTy) (ref st : F64) (n : I64)
    (hn : 1 ≤ n.val) (href : ref.isfinite = true) (hst : st.isfinite = true) :
    Spec.sameResult (get T ⟨ref, st, n, Spec.i64 1⟩ (Spec.i64 1)) (Fl.convert ref) := by
  let zero : F64 := Fl.zero (false != st.signbit)
  have hn' : JuliaLean.base.int.leSame (Spec.i64 1) n = true := by
    rw [Spec.leI64, Spec.i64_one]
    exact decide_eq_true hn
  have hfz : floatOfInt .f64 (JuliaLean.base.int.sub (Spec.i64 1) (Spec.i64 1)) =
      (Fl.zero false : F64) := by decide +kernel
  have hm : mul_IEEEFloat (Fl.zero false : F64) st = zero := by
    change JuliaLean.C.finishFloat (JuliaLean.C.floatMul (Fl.zero false : F64) st) = _
    rw [finishFloat_eq (T := .f64)]
    have hd : 0 < (Fl.zero false : F64).toRat.2 * st.toRat.2 :=
      Nat.mul_pos (by decide +kernel) (Fl.toRat_key JuliaLean.Promotion.good_double st hst).1
    simp only [JuliaLean.C.floatMul, DivisionZero.zero_not_nan .f64 false,
      DivisionZero.zero_not_inf .f64 false, Fl.isnan_of_finite hst, Fl.isinf_of_finite hst,
      Bool.false_eq_true, Bool.false_and, Bool.false_or, ite_false, DecodedPacking.zero_numerator,
      Int.zero_mul, Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_true]
    rfl
  have ha : add_IEEEFloat ref zero = Fl.roundRat ref.toRat.1 ref.toRat.2
      (ref.signbit && zero.signbit) := by
    change JuliaLean.C.finishFloat (JuliaLean.C.floatAdd ref zero) = _
    rw [finishFloat_eq (T := .f64)]
    simp only [JuliaLean.C.floatAdd, Fl.isnan_of_finite href, Fl.isinf_of_finite href,
      show zero.isnan = false from DivisionZero.zero_not_nan .f64 _,
      show zero.isinf = false from DivisionZero.zero_not_inf .f64 _,
      Bool.false_eq_true, ite_false, show zero.toRat.1 = 0 from DecodedPacking.zero_numerator _,
      Int.zero_mul, Int.add_zero]
    have hd (s : Bool) : 0 < (Fl.zero s : F64).toRat.2 := by
      cases s <;> decide +kernel
    exact RoundTrip.roundRat_common_factor _ _ _ _
      (Fl.toRat_key JuliaLean.Promotion.good_double ref href).1 (hd _)
  have hidx : get T ⟨ref, st, n, Spec.i64 1⟩ (Spec.i64 1) =
      .ok (Fl.convert (add_IEEEFloat ref zero)) := by
    have hself : JuliaLean.base.int.leSame (Spec.i64 1) (Spec.i64 1) = true := by decide
    simp only [get, hself, hn', Bool.true_and, ite_true]
    change (Except.ok (Fl.convert (add_IEEEFloat ref
      (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub (Spec.i64 1) (Spec.i64 1))) st))) :
      JlX (FV T)) = _
    rw [hfz, hm]
  rw [hidx, Spec.sameResult_ok, ha]
  by_cases hr : ref.toRat.1 = 0
  · have hd : ref.toRat.2 ≠ 0 :=
      Nat.ne_of_gt (Fl.toRat_key JuliaLean.Promotion.good_double ref href).1
    have hz (s : Bool) : (Fl.roundRat ref.toRat.1 ref.toRat.2 s : F64) = Fl.zero s := by
      rw [Fl.roundRat, if_neg (by simpa only [beq_iff_eq] using hd)]
      simp only [hr, beq_self_eq_true, ite_true]
    have hre := (hz ref.signbit).symm.trans (RoundTrip.roundRat_toRat .f64 ref href)
    simp only [hz]
    generalize (ref.signbit && zero.signbit) = s
    rw [← hre]
    generalize ref.signbit = t
    cases T <;> cases s <;> cases t <;> decide +kernel
  · have he (s : Bool) : (Fl.roundRat ref.toRat.1 ref.toRat.2 s : F64) = ref := by
      calc
        _ = Fl.roundRat ref.toRat.1 ref.toRat.2 ref.signbit := by
          simp only [Fl.roundRat, beq_iff_eq, hr, ite_false]
        _ = ref := RoundTrip.roundRat_toRat .f64 ref href
    rw [he]
    have hnan := RationalRounding.convert_not_nan .f64 (match T with
      | .f16 => .f16 | .f32 => .f32 | .f64 => .f64) ref (Fl.isnan_of_finite href)
    have hnT : (Fl.convert ref : FV T).isnan = false := by
      cases T <;> exact hnan
    change Fl.eq (Fl.convert ref : FV T) (Fl.convert ref : FV T) = true
    simp [Fl.eq, hnT]

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps in
private theorem f32WidenNarrow (x : FV .f32) (hx : x.isfinite = true) :
    (Fl.convert (Fl.convert x : F64) : FV .f32) = x := by
  let y : F64 := Fl.convert x
  have hw := Fl.convert_widen_key JuliaLean.Promotion.good_single JuliaLean.Promotion.good_double
    (by decide) (by decide) (by decide) x
  have hy : y.isfinite = true := hw.2.2.1.trans hx
  have hdy := (Fl.toRat_key JuliaLean.Promotion.good_double y hy).1
  have hdx := (Fl.toRat_key JuliaLean.Promotion.good_single x hx).1
  have hdx' : (x.toRat.2 : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hdx)
  have hdy' : (y.toRat.2 : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hdy)
  have hx0 : (x.toRat.2 == 0) ≠ true := fun h => Nat.ne_of_gt hdx (eq_of_beq h)
  have hy0 : (y.toRat.2 == 0) ≠ true := fun h => Nat.ne_of_gt hdy (eq_of_beq h)
  have hc : y.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (y.toRat.2 : Int) := (hw.2.2.2.2 hx).2
  have hconv₁ : y = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
    change Fl.convert x = _
    simp only [Fl.convert, show (FTy.f64.fmt == FTy.f32.fmt) = false by decide,
      Fl.isnan_of_finite hx, Fl.isinf_of_finite hx, Bool.false_eq_true, ite_false]
  have hconv₂ : (Fl.convert y : FV .f32) = Fl.roundRat y.toRat.1 y.toRat.2 y.signbit := by
    simp only [Fl.convert, show (FTy.f32.fmt == FTy.f64.fmt) = false by decide,
      Fl.isnan_of_finite hy, Fl.isinf_of_finite hy, Bool.false_eq_true, ite_false]
  change (Fl.convert y : FV .f32) = x
  rw [hconv₂]
  by_cases hz : x.toRat.1 = 0
  · have hn : y.toRat.1 = 0 := by
      rw [hz, Int.zero_mul] at hc
      exact (Int.mul_eq_zero.mp hc).resolve_right hdx'
    have hyz : y = Fl.zero x.signbit := by
      rw [hconv₁, Fl.roundRat, if_neg hx0]
      simp only [hz, beq_self_eq_true, ite_true]
    have hs : y.signbit = x.signbit := by rw [hyz]; exact DivisionZero.zero_sign .f64 _
    rw [hs, Fl.roundRat, if_neg hy0]
    simp only [hn, beq_self_eq_true, ite_true]
    have he : (Fl.roundRat x.toRat.1 x.toRat.2 x.signbit : FV .f32) = x :=
      RoundTrip.roundRat_toRat .f32 x hx
    rw [Fl.roundRat, if_neg hx0] at he
    simpa only [hz, beq_self_eq_true, ite_true] using he
  · have hn : y.toRat.1 ≠ 0 := by
      intro he
      rw [he, Int.zero_mul] at hc
      exact hz ((Int.mul_eq_zero.mp hc.symm).resolve_right hdy')
    have hs : (Fl.roundRat y.toRat.1 y.toRat.2 y.signbit : FV .f32) =
        Fl.roundRat y.toRat.1 y.toRat.2 x.signbit := by
      simp only [Fl.roundRat, beq_iff_eq, hn, ite_false]
    calc
      _ = Fl.roundRat y.toRat.1 y.toRat.2 x.signbit := hs
      _ = (Fl.roundRat (y.toRat.1 * (x.toRat.2 : Int)) (y.toRat.2 * x.toRat.2)
          x.signbit : FV .f32) :=
        (RoundTrip.roundRat_common_factor y.toRat.1 y.toRat.2 x.toRat.2 _ hdy hdx).symm
      _ = (Fl.roundRat (x.toRat.1 * (y.toRat.2 : Int)) (x.toRat.2 * y.toRat.2)
          x.signbit : FV .f32) := by rw [hc, Nat.mul_comm]
      _ = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit :=
        RoundTrip.roundRat_common_factor x.toRat.1 x.toRat.2 y.toRat.2 _ hdx hdy
      _ = x := RoundTrip.roundRat_toRat .f32 x hx

/-- The scalar fallback stores a widened start at index one. -/
theorem startExactF32_scalar (a st : FV .f32) (n : I64) (r : SmallRange .f32)
    (ha : a.isfinite = true) (hst : st.isfinite = true) (hn : 1 ≤ n.val)
    (hr : hpFloat .f32 (.inl a) (.inl st) (Spec.i64 0) n (Spec.i64 1) = .ok r) :
    Spec.sameResult (get .f32 r (Spec.i64 1)) a := by
  let a' : F64 := Fl.convert a
  let st' : F64 := Fl.convert st
  change make .f32 a' st' n (Spec.i64 1) = .ok r at hr
  have he : r = ⟨a', st', n, Spec.i64 1⟩ := by
    unfold make at hr
    split at hr
    · cases hr
    · split at hr
      · exact (Except.ok.inj hr).symm
      · cases hr
  have hf (x : FV .f32) (hx : x.isfinite = true) : (Fl.convert x : F64).isfinite = true :=
    (Fl.convert_widen_key JuliaLean.Promotion.good_single JuliaLean.Promotion.good_double
      (by decide) (by decide) (by decide) x).2.2.1.trans hx
  rw [he, ← f32WidenNarrow a ha]
  exact getAtReference .f32 a' st' n hn (hf a ha) (hf st hst)

private theorem startBindOk {A B : Type} (x : JlX A) (f : A → JlX B) (b : B)
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem startLiftOk {A : Type} (x : Jl A) (a : A)
    (h : JuliaLean.base.twiceprecision.liftJl x = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b =>
    change Except.ok b = Except.ok a at h
    rw [Except.ok.inj h]

/-- In a successful range, either the scalar fallback was used or the rational
constructors accepted both Float32 round trips before choosing the grid. -/
theorem startStepF32_cases (a st : FV .f32) (n : I64) (r : SmallRange .f32)
    (h : startStep .f32 a st n = .ok r) :
    hpFloat .f32 (.inl a) (.inl st) (Spec.i64 0) n (Spec.i64 1) = .ok r ∨
      ∃ an ad sn sd d am sm : I64,
        ratSmall .f32 a = .ok (an, ad) ∧ ratSmall .f32 st = .ok (sn, sd) ∧
        eq_IEEEFloat (Fl.convert (div_IEEEFloat (floatOfInt .f64 an) (floatOfInt .f64 ad))) a = true ∧
        eq_IEEEFloat (Fl.convert (div_IEEEFloat (floatOfInt .f64 sn) (floatOfInt .f64 sd))) st = true ∧
        ad.val ≠ 0 ∧ sd.val ≠ 0 ∧ lcmUncheckedI64 ad sd = .ok d ∧
        d.val.tmod ad.val = 0 ∧ d.val.tmod sd.val = 0 ∧
        JuliaLean.base.int.divSame d ad = .ok am ∧ JuliaLean.base.int.divSame d sd = .ok sm ∧
        grid .f32 (JuliaLean.base.int.mulSame an am) (JuliaLean.base.int.mulSame sn sm) n d = .ok r := by
  unfold startStep at h
  rcases startBindOk _ _ _ h with ⟨⟨an, ad⟩, ha, h⟩
  rcases startBindOk _ _ _ h with ⟨⟨sn, sd⟩, hs, h⟩
  dsimp only at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true] at hg
    rcases startBindOk _ _ _ h with ⟨d, hd, h⟩
    try dsimp only at h
    simp only [reduceCtorEq, ite_true, ite_false] at h
    split at h
    · rcases startBindOk _ _ _ h with ⟨ra, hra, h⟩
      try dsimp only at h
      split at h
      · rename_i hra0
        rcases startBindOk _ _ _ h with ⟨rs, hrs, h⟩
        try dsimp only at h
        split at h
        · rename_i hrs0
          rcases startBindOk _ _ _ h with ⟨qa, hqa, h⟩
          rcases startBindOk _ _ _ h with ⟨qs, hqs, h⟩
          have neZero (x : I64)
              (hx : (!JuliaLean.base.int.eqSame x (Spec.i64 0)) = true) : x.val ≠ 0 := by
            intro h0
            have he : x = Spec.i64 0 := Subtype.ext (h0.trans Spec.i64_zero.symm)
            rw [he] at hx
            revert hx
            decide
          have remZero (x z : I64)
              (hz : JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.int.remSame d x) = .ok z)
              (h0 : JuliaLean.base.int.eqSame z (Spec.i64 0) = true) : d.val.tmod x.val = 0 := by
            rw [JuliaLean.Proofs.base.int.remSame_eq] at hz
            split at hz
            · cases hz
            · have hzz := startLiftOk _ _ hz
              rw [← Except.ok.inj hzz] at h0
              have hm := JuliaLean.Proofs.base.int.tmod_between d.val x.val
              have hd := d.property
              have hrng : IntTy.i64.min ≤ d.val.tmod x.val ∧ d.val.tmod x.val ≤ IntTy.i64.max := by
                have he : IntTy.i64.min ≤ 0 ∧ 0 ≤ IntTy.i64.max := by decide
                by_cases h : 0 ≤ d.val
                · have hh := hm.1 h
                  omega
                · have hh := hm.2 (by omega)
                  omega
              change JuliaLean.base.int.eq_int _ _ = true at h0
              rw [JuliaLean.Proofs.base.int.eq_int_eq, decide_eq_true_eq, Spec.i64_zero] at h0
              change wrapInt .i64 (d.val.tmod x.val) = 0 at h0
              rwa [wrapInt_of_inRange .i64 _ hrng] at h0
          exact Or.inr ⟨an, ad, sn, sd, d, qa, qs, ha, hs, hg.1.2, hg.2,
            neZero ad hg.1.1.1, neZero sd hg.1.1.2, hd, remZero ad ra hra hra0,
            remZero sd rs hrs hrs0, startLiftOk _ _ hqa, startLiftOk _ _ hqs, h⟩
        · exact Or.inl h
      · exact Or.inl h
    · exact Or.inl h
  · exact Or.inl h

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps in
private theorem smallRatio_roundSigned (a d : I64)
    (ha : a.val.natAbs ≤ 2^53) (hd : d.val ≠ 0) (hda : d.val.natAbs ≤ 2^53) :
    div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d) =
      Fl.roundRat (if d.val < 0 then -a.val else a.val) d.val.natAbs
        ((floatOfInt .f64 a).signbit != (floatOfInt .f64 d).signbit) := by
  let x := floatOfInt .f64 a
  let y := floatOfInt .f64 d
  have hx : x.isfinite = true ∧ x.toRat.1 = a.val * x.toRat.2 := by
    dsimp only [x]
    rw [floatOfInt_roundRat]
    exact IntegerRounding.roundRat_integer .f64 a.val false ha
  have hy : y.isfinite = true ∧ y.toRat.1 = d.val * y.toRat.2 := by
    dsimp only [y]
    rw [floatOfInt_roundRat]
    exact IntegerRounding.roundRat_integer .f64 d.val false hda
  have hyD : 0 < y.toRat.2 := finite_denominator_positive y hy.1
  have hs : y.toRat.1 < 0 ↔ d.val < 0 := by
    calc
      _ ↔ d.val * (y.toRat.2 : Int) < 0 * (y.toRat.2 : Int) := by
        rw [hy.2, Int.zero_mul]
      _ ↔ _ := Int.mul_lt_mul_right (Int.natCast_pos.mpr hyD)
  have hyz : y.iszero = false := by
    cases hz : y.iszero
    · rfl
    · have hn := DivisionZero.numerator_of_iszero .f64 y hz
      rw [hy.2, Int.mul_eq_zero] at hn
      rcases hn with h | h <;> omega
  change div_IEEEFloat x y = _
  rw [DivisionArguments.div_eq_roundRat .f64 x y hx.1 hy.1 hyz]
  let c := x.toRat.2 * y.toRat.2
  have hc : 0 < c := Nat.mul_pos (finite_denominator_positive x hx.1)
    (finite_denominator_positive y hy.1)
  have hnum : DivisionArguments.normalizedNumerator (T := .f64) x y =
      (if d.val < 0 then -a.val else a.val) * (c : Int) := by
    unfold DivisionArguments.normalizedNumerator
    by_cases hneg : d.val < 0
    · simp only [if_pos hneg, if_pos (hs.mpr hneg), hx.2, c, Int.natCast_mul,
        Int.mul_assoc, Int.neg_mul]
    · simp only [if_neg hneg, if_neg (fun h => hneg (hs.mp h)), hx.2, c,
        Int.natCast_mul, Int.mul_assoc]
  have hden : DivisionArguments.normalizedDenominator (T := .f64) x y = d.val.natAbs * c := by
    unfold DivisionArguments.normalizedDenominator
    rw [hy.2, Int.natAbs_mul, Int.natAbs_natCast]
    dsimp only [c]
    ac_rfl
  rw [hnum, hden]
  exact RoundTrip.roundRat_common_factor _ _ _ _ (by omega) hc

private theorem smallRatio_round (a d : I64)
    (ha : a.val.natAbs ≤ 2^53) (hd : 0 < d.val) (hda : d.val.natAbs ≤ 2^53) :
    div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d) =
      Fl.roundRat a.val d.val.toNat
        ((floatOfInt .f64 a).signbit != (floatOfInt .f64 d).signbit) := by
  rw [smallRatio_roundSigned a d ha (by omega) hda, if_neg (by omega : ¬ d.val < 0)]
  exact congrArg (fun t => Fl.roundRat a.val t _) (by omega : d.val.natAbs = d.val.toNat)

open JuliaLean.Proofs.RemainingGaps in
/-- Multiplying both small integer fields by a positive factor preserves the
stored Float64 ratio. Zero signs are left to the numerical equality check. -/
theorem smallRatio_scale (a d an dn : I64) (k : Nat)
    (ha : a.val.natAbs ≤ 2^53) (hd : 0 < d.val) (hda : d.val.natAbs ≤ 2^53)
    (han : an.val.natAbs ≤ 2^53) (hdn : 0 < dn.val) (hdna : dn.val.natAbs ≤ 2^53)
    (hk : 0 < k) (hac : an.val = a.val * (k : Int)) (hdc : dn.val = d.val * (k : Int))
    (hnz : a.val ≠ 0) :
    div_IEEEFloat (floatOfInt .f64 an) (floatOfInt .f64 dn) =
      div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d) := by
  rw [smallRatio_round an dn han hdn hdna, smallRatio_round a d ha hd hda, hac, hdc]
  rw [Int.toNat_mul (Int.le_of_lt hd) (Int.natCast_nonneg k), Int.toNat_natCast]
  rw [RoundTrip.roundRat_common_factor _ _ _ _ (by omega) hk]
  exact JuliaLean.Proofs.base.float.roundRat_zeroSign_irrel _ _ _ _ hnz

open JuliaLean.Proofs.RemainingGaps in
theorem smallRatio_scaleSigned (a d an dn : I64) (k : Int)
    (ha : a.val.natAbs ≤ 2^53) (hd : d.val ≠ 0) (hda : d.val.natAbs ≤ 2^53)
    (han : an.val.natAbs ≤ 2^53) (hdna : dn.val.natAbs ≤ 2^53)
    (hk : k ≠ 0) (hac : an.val = a.val * k) (hdc : dn.val = d.val * k)
    (hnz : a.val ≠ 0) :
    div_IEEEFloat (floatOfInt .f64 an) (floatOfInt .f64 dn) =
      div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d) := by
  have hdn : dn.val ≠ 0 := hdc ▸ Int.mul_ne_zero hd hk
  rw [smallRatio_roundSigned an dn han hdn hdna, smallRatio_roundSigned a d ha hd hda,
    hac, hdc, Int.natAbs_mul]
  have negTest (x t : Int) (ht : 0 < t) : x * t < 0 ↔ x < 0 := by
    calc
      _ ↔ x * t < 0 * t := by rw [Int.zero_mul]
      _ ↔ _ := Int.mul_lt_mul_right ht
  have he : (if d.val * k < 0 then -(a.val * k) else a.val * k) =
      (if d.val < 0 then -a.val else a.val) * k.natAbs := by
    by_cases hp : 0 < k
    · simp only [negTest _ _ hp, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hp)]
      split <;> simp only [Int.neg_mul]
    · have hp' : 0 < -k := by omega
      rw [← Int.neg_mul_neg d.val k, ← Int.neg_mul_neg a.val k,
        Int.ofNat_natAbs_of_nonpos (by omega)]
      simp only [negTest _ _ hp']
      by_cases hneg : d.val < 0
      · simp only [hneg, show ¬ -d.val < 0 by omega, ite_true, ite_false]
      · simp only [hneg, show -d.val < 0 by omega, ite_true, ite_false, Int.neg_mul, Int.neg_neg]
  rw [he, RoundTrip.roundRat_common_factor _ _ _ _ (by omega) (by omega)]
  apply JuliaLean.Proofs.base.float.roundRat_zeroSign_irrel
  split <;> omega

open JuliaLean.Proofs.RemainingGaps in
private theorem smallRatio_finite (a d : I64)
    (ha : a.val.natAbs ≤ 2^53) (hd : d.val ≠ 0) (hda : d.val.natAbs ≤ 2^53) :
    (div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d)).isfinite = true := by
  rw [smallRatio_roundSigned a d ha hd hda]
  apply RationalRounding.roundRat_finite_of_exponent .f64
  · omega
  · have he := RationalScale.floorLog2Rat_le
      (if d.val < 0 then -a.val else a.val).natAbs d.val.natAbs
    have habs : (if d.val < 0 then -a.val else a.val).natAbs = a.val.natAbs := by
      split <;> simp only [Int.natAbs_neg]
    have ha' : a.val.natAbs.log2 ≤ 53 := by
      by_cases hz : a.val.natAbs = 0
      · simp [hz]
      · have hb : a.val.natAbs < 2^54 := by omega
        have hc := (Nat.log2_lt hz).mpr hb
        omega
    change _ + 1 < (1024 : Int)
    rw [habs] at he ⊢
    omega

open JuliaLean.Proofs.RemainingGaps in
/-- A rational constructor at offset one recovers its checked narrow start
when the integer fields convert exactly to Float64. -/
theorem startExactF32_ratioAtOne (an sn d n nb : I64) (a : FV .f32) (r : SmallRange .f32)
    (ha : a.isfinite = true) (hn : 1 ≤ n.val) (hd : d.val ≠ 0)
    (hA : an.val.natAbs ≤ 2^53) (hS : sn.val.natAbs ≤ 2^53) (hD : d.val.natAbs ≤ 2^53)
    (hc : eq_IEEEFloat (Fl.convert (div_IEEEFloat (floatOfInt .f64 an) (floatOfInt .f64 d))) a = true)
    (hr : hpRatio .f32 (an, d) (sn, d) nb n (Spec.i64 1) = .ok r) :
    Spec.sameResult (get .f32 r (Spec.i64 1)) a := by
  let ref := div_IEEEFloat (floatOfInt .f64 an) (floatOfInt .f64 d)
  let st := div_IEEEFloat (floatOfInt .f64 sn) (floatOfInt .f64 d)
  let b : FV .f32 := Fl.convert ref
  change make .f32 ref st n (Spec.i64 1) = .ok r at hr
  have he : r = ⟨ref, st, n, Spec.i64 1⟩ := by
    unfold make at hr
    split at hr
    · cases hr
    · split at hr
      · exact (Except.ok.inj hr).symm
      · cases hr
  have hf := smallRatio_finite an d hA hd hD
  rw [he]
  obtain ⟨value, hv, hval⟩ := getAtReference .f32 ref st n hn hf (smallRatio_finite sn d hS hd hD)
  refine ⟨value, hv, ?_⟩
  change Fl.eq value b = true at hval
  change Fl.eq b a = true at hc
  change Fl.eq value a = true
  have hb : b.isnan = false := RationalRounding.convert_not_nan .f64 .f32 ref (Fl.isnan_of_finite hf)
  have hvalue : value.isnan = false := by
    cases h : value.isnan
    · rfl
    · simp [Fl.eq, h] at hval
  have han := Fl.isnan_of_finite ha
  rw [Fl.eq_key hvalue hb, decide_eq_true_eq] at hval
  rw [Fl.eq_key hb han, decide_eq_true_eq] at hc
  rw [Fl.eq_key hvalue han, decide_eq_true_eq]
  exact hval.trans hc

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps in
set_option maxRecDepth 4096 in
private theorem truncRatSmallBound (y : FV .f32) (f : I64)
    (hb : le_IEEEFloat (abs_IEEEFloat y) (floatOfInt .f32 (Spec.i64 2048)) = true)
    (hf : round_ToZero .i64 y = .ok f) : f.val.natAbs ≤ 2048 := by
  rw [TruncProofs.round_ToZero_eq] at hf
  split at hf
  · rename_i hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨hyf, hyr⟩ := hy
    have he := Except.ok.inj hf
    have hfv : f.val = y.truncVal := by
      rw [← he]
      exact wrapInt_of_inRange .i64 _ hyr
    let m := abs_IEEEFloat y
    let u := floatOfInt .f32 (Spec.i64 2048)
    have hm : m.isfinite = true := RemainderSigned.abs_finite .f32 y hyf
    have hu : u.isnan = false := by decide +kernel
    have huk : u.key = 2048 * (FTy.f32.fmt.den : Int) := by decide +kernel
    have hk : m.key = (y.key.natAbs : Int) := by
      have hfields := RemainderSigned.abs_fields .f32 y hyf
      change m.expField = y.expField ∧ m.frac = y.frac ∧ m.signbit = false at hfields
      rw [EpsilonProofs.key_fields m, EpsilonProofs.key_fields y,
        hfields.1, hfields.2.1, hfields.2.2]
      generalize ((y.frac + if y.expField = 0 then 0 else 2 ^ FTy.f32.fmt.sb) *
        2 ^ (y.expField - 1) : Nat) = q
      cases y.signbit <;> simp only [Bool.false_eq_true, ite_true, ite_false,
        Int.natAbs_neg, Int.natAbs_natCast]
    change le_IEEEFloat m u = true at hb
    rw [le_IEEEFloat_key m u (Fl.isnan_of_finite hm) hu, decide_eq_true_eq, hk, huk] at hb
    have hden : 0 < FTy.f32.fmt.den := FTy.f32.fmt.den_pos
    have hB : y.key.natAbs ≤ 2048 * FTy.f32.fmt.den := Int.ofNat_le.mp hb
    have hky := (Fl.toRat_key JuliaLean.Promotion.good_single y hyf).2
    change y.toRat.1 * (FTy.f32.fmt.den : Int) = y.key * y.toRat.2 at hky
    have hv : y.toRat.1.natAbs * FTy.f32.fmt.den = y.key.natAbs * y.toRat.2 := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hky
    rw [hfv, Fl.truncVal, Int.natAbs_tdiv, Int.natAbs_natCast]
    apply Nat.div_le_of_le_mul
    refine Nat.le_of_mul_le_mul_right (c := FTy.f32.fmt.den) ?_ hden
    rw [hv]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right y.toRat.2 hB
  · cases hf

private def ratSmallF32Ops : RatOps (FV .f32) I64 where
  float := fvArithmetic .f32
  integer := jintOps .i64
  bound := floatOfInt .f32 (Spec.i64 2048)
  convertBound := fun _ => Spec.i64 2048
  truncInt := fun y => JuliaLean.base.twiceprecision.liftJl (round_ToZero .i64 y)
  ofInt := floatOfInt .f32

open JuliaLean.Proofs.base.int in
private theorem ratSmallF32_update (f a c : I64)
    (hf : f.val.natAbs ≤ 2048) (ha : a.val.natAbs ≤ 2048) (hc : c.val.natAbs ≤ 2048) :
    (ratSmallF32Ops.integer.abs
      (ratSmallF32Ops.integer.add (ratSmallF32Ops.integer.mul f a) c)).val =
    ((ratSmallF32Ops.integer.add (ratSmallF32Ops.integer.mul f a) c).val.natAbs : Int) := by
  have hp := mul_natAbs_le hf ha
  have hpRange : IntTy.i64.min ≤ f.val * a.val ∧ f.val * a.val ≤ IntTy.i64.max := by
    change -9223372036854775808 ≤ f.val * a.val ∧ f.val * a.val ≤ 9223372036854775807
    omega
  have hsum : (f.val * a.val + c.val).natAbs ≤ 4196352 := by omega
  have hsRange : IntTy.i64.min ≤ f.val * a.val + c.val ∧ f.val * a.val + c.val ≤ IntTy.i64.max := by
    change -9223372036854775808 ≤ f.val * a.val + c.val ∧
      f.val * a.val + c.val ≤ 9223372036854775807
    omega
  change (JuliaLean.base.int.abs (JuliaLean.base.int.add (JuliaLean.base.int.mulSame f a) c)).val =
    ((JuliaLean.base.int.add (JuliaLean.base.int.mulSame f a) c).val.natAbs : Int)
  rw [abs_val]
  have hadd : (JuliaLean.base.int.add (JuliaLean.base.int.mulSame f a) c).val =
      f.val * a.val + c.val := by
    change (JuliaLean.base.int.add_int (JuliaLean.base.int.mulSame f a) c).val = _
    rw [add_int_val, mulSame_val, wrapInt_of_inRange .i64 _ hpRange,
      wrapInt_of_inRange .i64 _ hsRange]
  rw [hadd]
  have hmin : f.val * a.val + c.val ≠ IntTy.i64.min := by
    change f.val * a.val + c.val ≠ -9223372036854775808
    omega
  simp only [hmin, and_false, ite_false]

open JuliaLean.Proofs.base.int in
set_option maxHeartbeats 3000000 in
private theorem ratSmallF32_loopBound (fuel : Nat) (x y : FV .f32)
    (a b c d n outD : I64) (ha : a.val.natAbs ≤ 2048) (hb : b.val.natAbs ≤ 2048)
    (hc : c.val.natAbs ≤ 2048) (hd : d.val.natAbs ≤ 2048)
    (h : JuliaLean.base.twiceprecision.ratLoop fuel ratSmallF32Ops x y a b c d = .ok (n, outD)) :
    n.val.natAbs ≤ 2048 ∧ outD.val.natAbs ≤ 2048 := by
  induction fuel generalizing y a b c d with
  | zero => cases h
  | succ k ih =>
    unfold JuliaLean.base.twiceprecision.ratLoop at h
    split at h
    · cases h
      exact ⟨ha, hb⟩
    · rename_i hy
      have hY : le_IEEEFloat (abs_IEEEFloat y) (floatOfInt .f32 (Spec.i64 2048)) = true := by
        change ¬ (!le_IEEEFloat (abs_IEEEFloat y) (floatOfInt .f32 (Spec.i64 2048))) = true at hy
        cases he : le_IEEEFloat (abs_IEEEFloat y) (floatOfInt .f32 (Spec.i64 2048)) <;> simp_all
      rcases startBindOk _ _ _ h with ⟨f, hf, h⟩
      have hF := truncRatSmallBound y f hY (startLiftOk _ _ hf)
      dsimp only at h
      split at h
      · cases h
        exact ⟨ha, hb⟩
      · rename_i hbnd
        let a' := ratSmallF32Ops.integer.add (ratSmallF32Ops.integer.mul f a) c
        let b' := ratSmallF32Ops.integer.add (ratSmallF32Ops.integer.mul f b) d
        let A := JuliaLean.base.int.abs a'
        let B := JuliaLean.base.int.abs b'
        change ¬ (!JuliaLean.base.int.leSame
          (JuliaLean.base.int.remT .i64 (JuliaLean.base.int.jmax A B)) (Spec.i64 2048)) = true at hbnd
        have hh : JuliaLean.base.int.leSame
            (JuliaLean.base.int.remT .i64 (JuliaLean.base.int.jmax A B)) (Spec.i64 2048) = true := by
          cases he : JuliaLean.base.int.leSame
            (JuliaLean.base.int.remT .i64 (JuliaLean.base.int.jmax A B)) (Spec.i64 2048) <;> simp_all
        rw [Spec.leI64, decide_eq_true_eq, remT_val] at hh
        have hw : wrapInt .i64 (JuliaLean.base.int.jmax A B).val =
            (JuliaLean.base.int.jmax A B).val :=
          wrapInt_val (t := .i64) (JuliaLean.base.int.jmax A B)
        rw [hw, jmax_val] at hh
        have hA : A.val = (a'.val.natAbs : Int) := ratSmallF32_update f a c hF ha hc
        have hB : B.val = (b'.val.natAbs : Int) := ratSmallF32_update f b d hF hb hd
        have hh' : a'.val.natAbs ≤ 2048 ∧ b'.val.natAbs ≤ 2048 := by
          change max A.val B.val ≤ (2048 : Int) at hh
          rw [hA, hB] at hh
          omega
        split at h
        · cases h
          exact hh'
        · exact ih _ a' b' a b hh'.1 hh'.2 ha hb h

/-- Every successful Float32 continued-fraction return has small integers.
The bound also excludes the one signed integer whose absolute value wraps. -/
theorem ratSmallF32_bound (x : FV .f32) (n d : I64)
    (h : ratSmall .f32 x = .ok (n, d)) : n.val.natAbs ≤ 2048 ∧ d.val.natAbs ≤ 2048 :=
  ratSmallF32_loopBound 100 x x (Spec.i64 1) (Spec.i64 0) (Spec.i64 0) (Spec.i64 1) n d
    (by decide) (by decide) (by decide) (by decide) h

/-- A rational with a small numerator cannot equal a binary rounding
midpoint whose odd significand exceeds the numerator. -/
theorem smallRatio_midpoint_separation (a d p q : Nat)
    (ha : 0 < a) (hq : a < 2*q + 1) :
    2 * (a * 2^p) ≠ d * (2*q + 1) := by
  intro h
  have hc : Nat.Coprime (2*q + 1) 2 := by
    apply Nat.Coprime.symm
    change Nat.gcd 2 (2*q + 1) = 1
    rw [show Nat.gcd 2 (2*q + 1) = Nat.gcd ((2*q + 1) % 2) 2 from Nat.gcd_succ 1 _,
      show (2*q + 1) % 2 = 1 by omega, Nat.gcd_one_left]
  have he : a * 2^(p+1) = (2*q + 1) * d := by
    simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hd : 2*q + 1 ∣ a := (hc.pow_right (p+1)).dvd_of_dvd_mul_right ⟨d, he⟩
  exact (Nat.not_le_of_gt hq) (Nat.le_of_dvd ha hd)

open JuliaLean.Proofs.RemainingGaps in
/-- After scaling to the target binade, an error strictly below half a unit
of the rational denominator cannot cross either adjacent rounding midpoint. -/
theorem smallRatio_round_stable (a d p n' d' : Nat)
    (ha : 0 < a) (hd : 0 < d) (hd' : 0 < d')
    (hq : a + 2 ≤ 2 * Fl.roundQuotient (a * 2^p) d)
    (hclose : 2 * ((n' * d : Nat) - (a * 2^p) * d') < d' ∧
      2 * (((a * 2^p) * d' : Nat) - n' * d) < d') :
    Fl.roundQuotient n' d' = Fl.roundQuotient (a * 2^p) d := by
  let n := a * 2^p
  let q := Fl.roundQuotient n d
  let q' := Fl.roundQuotient n' d'
  change a + 2 ≤ 2*q at hq
  change 2 * (n' * d - n * d') < d' ∧ 2 * (n * d' - n' * d) < d' at hclose
  have ⟨hlo, hhi⟩ := RationalRounding.roundQuotient_half_error n d hd
  change 2*n ≤ (2*q + 1)*d at hlo
  change 2*q*d ≤ 2*n + d at hhi
  have hgapU : 2*n + 1 ≤ (2*q + 1)*d := by
    have ht := smallRatio_midpoint_separation a d p q ha (by omega)
    rw [Nat.mul_comm d] at ht
    omega
  have hgapL : 2*q*d + 1 ≤ 2*n + d := by
    have hpre : 2*(q - 1) + 1 + 1 = 2*q := by omega
    have ht := smallRatio_midpoint_separation a d p (q - 1) ha (by omega)
    rw [Nat.mul_comm d] at ht
    have hc := congrArg (fun t => t*d) hpre
    rw [Nat.add_mul, Nat.one_mul] at hc
    omega
  have hu := Nat.mul_le_mul_right d' hgapU
  have hl := Nat.mul_le_mul_right d' hgapL
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hu hl
  have hu' : 2*n'*d < (2*q*d' + d')*d := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d' d]
    omega
  have hl' : 2*q*d'*d < (2*n' + d')*d := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d' d]
    omega
  have H₁ := Nat.lt_of_mul_lt_mul_right hu'
  have H₂ := Nat.lt_of_mul_lt_mul_right hl'
  have J := RationalRounding.roundQuotient_half_error n' d' hd'
  change 2*n' ≤ (2*q' + 1)*d' ∧ 2*q'*d' ≤ 2*n' + d' at J
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at H₁ H₂ J
  have H₁' : 2 * ((q : Int) * d' - n') < d' := by omega
  have H₂' : 2 * ((n' : Int) - (q : Int) * d') < d' := by omega
  have J₁ : 2 * ((q' : Int) * d' - n') ≤ d' := by omega
  have J₂ : 2 * ((n' : Int) - (q' : Int) * d') ≤ d' := by omega
  exact Int.ofNat_inj.mp (NearestInteger.integer_unique_of_half_error _ _ _ _
    (Int.natCast_pos.mpr hd') J₁ J₂ H₁' H₂')

open JuliaLean.Proofs.RemainingGaps in
private theorem smallRatio_scaledError (a d p n' d' : Nat)
    (hD : d ≤ 2048) (hd' : 0 < d')
    (hhi : a*2^p < d*2^24)
    (hclose : 2^37*(n'*d - a*d') ≤ a*d' ∧ 2^37*(a*d' - n'*d) ≤ a*d') :
    4*((n'*2^p)*d - (a*2^p)*d') < d' ∧
      4*((a*2^p)*d' - (n'*2^p)*d) < d' := by
  have hbound : a*2^p < 2^35 := by
    exact Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul_right (2^24) hD)
  have hnear (x : Nat) (h : 2^37*x ≤ a*d') : 4*(x*2^p) < d' := by
    have h₁ := Nat.mul_le_mul_right (2^p) h
    have h₂ := Nat.mul_lt_mul_of_pos_right hbound hd'
    have h₃ : 2^37*(x*2^p) ≤ (a*2^p)*d' := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h₁
    have h₄ : 2^37*(x*2^p) < 2^35*d' := Nat.lt_of_le_of_lt h₃ h₂
    rw [show (2^37 : Nat) = 2^35*4 by decide, Nat.mul_assoc] at h₄
    exact Nat.lt_of_mul_lt_mul_left h₄
  constructor
  · simpa only [Nat.sub_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hnear _ hclose.1
  · simpa only [Nat.sub_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hnear _ hclose.2

open JuliaLean.Proofs.RemainingGaps in
private theorem smallRatio_relativeStable (a d p n' d' : Nat)
    (ha : 0 < a) (hA : a ≤ 2048) (hd : 0 < d) (hd' : 0 < d')
    (hlo : d*2^23 ≤ a*2^p)
    (hclose : 4*((n'*2^p)*d - (a*2^p)*d') < d' ∧
      4*((a*2^p)*d' - (n'*2^p)*d) < d') :
    Fl.roundQuotient (n'*2^p) d' = Fl.roundQuotient (a*2^p) d := by
  have hq := RationalScale.roundQuotient_ge_of_le (a*2^p) d (2^23) hd hlo
  exact smallRatio_round_stable a d p (n'*2^p) d' ha hd hd' (by omega) ⟨by omega, by omega⟩

open JuliaLean.Proofs.RemainingGaps in
private theorem round32_scaled (n : Int) (d p : Nat) (s : Bool)
    (hd : 0 < d) (hp : p ≤ 149)
    (hlo : d*2^23 ≤ n.natAbs*2^p) (hhi : n.natAbs*2^p < d*2^24) :
    (Fl.roundRat n d s : FV .f32) =
      Fl.packRounded (decide (n < 0)) (Fl.roundQuotient (n.natAbs*2^p) d) (-(p : Int)) := by
  have hn : n ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero, Nat.zero_mul] at hlo
    exact Nat.not_le_of_gt (Nat.mul_pos hd (by decide)) hlo
  have hh₁ : (-(p : Int)).toNat = 0 := by omega
  have hh₂ : (-(-(p : Int))).toNat = p := by simp
  have he₁ := RoundTrip.exponent_ge_of_scaled n.natAbs d 23 (-(p : Int)) hd (by
    simpa only [hh₁, hh₂, Nat.pow_zero, Nat.mul_one] using hlo)
  have he₂ : Fl.floorLog2Rat n.natAbs d < (24 : Int) - p := by
    apply Classical.byContradiction
    intro hc
    have hh := RationalScale.scaled_numerator_ge n.natAbs d 24 (-(p : Int)) (by omega) hd (by omega)
    simp only [hh₁, hh₂, Nat.pow_zero, Nat.mul_one] at hh
    omega
  have he : Fl.floorLog2Rat n.natAbs d = 23 - (p : Int) := by omega
  have hs : FTy.f32.fmt.sb = 23 := rfl
  have hb : FTy.f32.fmt.bias = 127 := rfl
  have hm : FTy.f32.fmt.emax = 255 := rfl
  simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, hn, ite_false, he, hs, hb, hm]
  change (if 23 - (p : Int) ≥ 128 then _ else if 23 - (p : Int) < -151 then _ else _) = _
  rw [if_neg (by omega : ¬ 23 - (p : Int) ≥ 128),
    if_neg (by omega : ¬ 23 - (p : Int) < -151),
    show max (23 - (p : Int) - (↑(23 : Nat))) (1 - (↑(127 : Nat) : Int) - ↑(23 : Nat)) =
      -(p : Int) by rw [Int.max_def]; split <;> omega]
  cases p with
  | zero => simp
  | succ p => simp only [show ¬ 0 ≤ -(↑(p+1) : Int) by omega, ite_false, Int.neg_neg, Int.toNat_natCast]

open JuliaLean.Proofs.RemainingGaps in
set_option maxRecDepth 8192 in
private theorem smallRatio_round32_stable (x y : Int) (d d' p : Nat) (s t : Bool)
    (hd : 0 < d) (hd' : 0 < d') (hD : d ≤ 2048) (hp : p < 149)
    (hA : x.natAbs ≤ 2048) (hs : decide (y < 0) = decide (x < 0))
    (hlo : d*2^23 ≤ x.natAbs*2^p) (hhi : x.natAbs*2^p < d*2^24)
    (hclose : 2^37*(y.natAbs*d - x.natAbs*d') ≤ x.natAbs*d' ∧
      2^37*(x.natAbs*d' - y.natAbs*d) ≤ x.natAbs*d') :
    (Fl.roundRat y d' t : FV .f32) = Fl.roundRat x d s := by
  let a := x.natAbs
  let b := y.natAbs
  let A := a*2^p
  let B := b*2^p
  have hA0 : 0 < a := by
    by_cases h : a = 0
    · have H : d*2^23 ≤ a*2^p := hlo
      rw [h, Nat.zero_mul] at H
      have ht := Nat.mul_pos hd (by decide : 0 < (2^23 : Nat))
      omega
    · omega
  obtain ⟨hU, hL⟩ := smallRatio_scaledError a d p b d' hD hd' hhi hclose
  change 4*(B*d - A*d') < d' at hU
  change 4*(A*d' - B*d) < d' at hL
  change d*2^23 ≤ A at hlo
  have hhi' : B < d'*2^24 := by
    apply Classical.byContradiction
    intro h
    have h₁ := Nat.mul_le_mul_right d (Nat.le_of_not_gt h)
    have h₂ := Nat.mul_le_mul_right d' (show A+1 ≤ d*2^24 from hhi)
    rw [Nat.add_mul, Nat.one_mul] at h₂
    rw [show d'*2^24*d = d*2^24*d' by ac_rfl] at h₁
    omega
  rw [round32_scaled x d p s hd (by omega) hlo hhi]
  by_cases hB : d'*2^23 ≤ B
  · rw [round32_scaled y d' p t hd' (by omega) hB hhi', hs]
    exact congrArg (fun q => Fl.packRounded (decide (x < 0)) q (-(p : Int)))
      (smallRatio_relativeStable a d p b d' hA0 hA hd hd' hlo ⟨hU, hL⟩)
  have hAeq : A = d*2^23 := by
    by_cases h : A = d*2^23
    · exact h
    · have hh : d*2^23 < A := Nat.lt_of_le_of_ne hlo (fun h' => h h'.symm)
      have hsuc : d*2^23+1 ≤ A := Nat.succ_le_of_lt hh
      have h₂ := Nat.mul_le_mul_right d' hsuc
      rw [Nat.add_mul, Nat.one_mul] at h₂
      have h₁ := Nat.mul_le_mul_right d (Nat.le_of_lt (Nat.lt_of_not_ge hB))
      rw [show d'*2^23*d = d*2^23*d' by ac_rfl] at h₁
      omega
  have hgap : 4*(d'*2^23 - B) < d' := by
    rw [hAeq, show d*2^23*d' = d'*2^23*d by ac_rfl, ← Nat.sub_mul, ← Nat.mul_assoc] at hL
    have hm := Nat.mul_le_mul_left (4*(d'*2^23 - B)) (show 1 ≤ d by omega)
    rw [Nat.mul_one] at hm
    exact Nat.lt_of_le_of_lt hm hL
  have hl₂ : d'*2^23 ≤ b*2^(p+1) := by
    rw [show 2^(p+1) = (2^p : Nat)*2 from Nat.pow_succ 2 p, ← Nat.mul_assoc]
    change d'*2^23 ≤ B*2
    have hm : d' ≤ d'*2^23 := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left d' (by decide : 1 ≤ (2^23 : Nat))
    generalize d'*2^23 = m at hm hgap ⊢
    omega
  have hu₂ : b*2^(p+1) < d'*2^24 := by
    rw [show 2^(p+1) = (2^p : Nat)*2 from Nat.pow_succ 2 p, ← Nat.mul_assoc]
    change B*2 < d'*2^24
    have hh := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hB) (by decide : 0 < (2 : Nat))
    simpa only [Nat.mul_assoc, show (2^23 : Nat)*2 = 2^24 by decide] using hh
  have hq : Fl.roundQuotient (b*2^(p+1)) d' = 2^24 := by
    let N := b*2^(p+1)
    let c := Fl.roundQuotient N d'
    have he : N = 2*B := by dsimp only [N, B]; rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have h₁ : 2 * ((2^24 : Int) * d' - N) < (d' : Int) := by
      rw [he, Int.natCast_mul]
      omega
    have h₂ : 2 * (N - (2^24 : Int) * d') < (d' : Int) := by
      rw [he, Int.natCast_mul]
      omega
    obtain ⟨hlo', hhi'⟩ := RationalRounding.roundQuotient_half_error N d' hd'
    change 2*N ≤ (2*c + 1)*d' at hlo'
    change 2*c*d' ≤ 2*N + d' at hhi'
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hlo' hhi'
    have hh₁ : 2*((c : Int)*d' - N) ≤ d' := by omega
    have hh₂ : 2*((N : Int) - (c : Int)*d') ≤ d' := by omega
    exact Int.ofNat_inj.mp (NearestInteger.integer_unique_of_half_error _ _ _ _
      (Int.natCast_pos.mpr hd') hh₁ hh₂ h₁ h₂)
  rw [round32_scaled y d' (p+1) t hd' (by omega) hl₂ hu₂, hq, hs]
  change (Fl.packRounded (decide (x < 0)) (2^24) (-((p+1 : Nat) : Int)) : FV .f32) =
    Fl.packRounded (decide (x < 0)) (Fl.roundQuotient A d) (-(p : Int))
  rw [hAeq, Nat.mul_comm d, RationalRounding.roundQuotient_exact _ d hd]
  simp only [Fl.packRounded, show FTy.f32.fmt.sb = 23 by rfl,
    show (2^24 : Nat) / 2 = 2^23 by decide, show ¬ ((2^24 : Nat) == 0) = true by decide,
    show ¬ ((2^23 : Nat) == 0) = true by decide, ite_false,
    show (2^24 : Nat) ≥ 2^24 by decide, show ¬ (2^23 : Nat) ≥ 2^24 by decide, ite_true,
    show -((↑(p+1) : Int)) + 1 = -(p : Int) by omega]

open JuliaLean.Proofs.RemainingGaps in
private theorem smallRatio_relativeError (a d : I64)
    (ha : a.val.natAbs ≤ 2^53) (hd : d.val ≠ 0) (hda : d.val.natAbs ≤ 2^53) :
    let q := div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d)
    q.isfinite = true ∧
      2^53 * (q.toRat.1 * d.val - a.val * q.toRat.2).natAbs ≤ a.val.natAbs * q.toRat.2 := by
  let D := d.val.natAbs
  let N := if d.val < 0 then -a.val else a.val
  let s := (floatOfInt .f64 a).signbit != (floatOfInt .f64 d).signbit
  let q : F64 := Fl.roundRat N D s
  have hm : N.natAbs = a.val.natAbs := by
    unfold N
    split <;> simp only [Int.natAbs_neg]
  have hD : 0 < D := by dsimp only [D]; omega
  have hN : N.natAbs ≤ 2^53 := hm ▸ ha
  have hlog (n : Nat) (h : n ≤ 2^53) : n.log2 ≤ 53 := by
    by_cases hz : n = 0
    · simp [hz]
    · have hj : n < 2^54 := by omega
      have hk := (Nat.log2_lt hz).mpr hj
      omega
  have hf : q.isfinite = true := by
    apply RationalRounding.roundRat_finite_of_exponent .f64 N D s hD
    have he := RationalScale.floorLog2Rat_le N.natAbs D
    have h := hlog _ hN
    change _ + 1 < (1024 : Int)
    omega
  rw [smallRatio_roundSigned a d ha hd hda]
  change q.isfinite = true ∧ _
  refine ⟨hf, ?_⟩
  have hE : 2^53 * (q.toRat.1 * (D : Int) - N * q.toRat.2).natAbs ≤ N.natAbs * q.toRat.2 := by
    by_cases hz : N = 0
    · have hq : q = Fl.zero s := by
        simp only [q, hz, Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hD, ite_false, ite_true]
      simp only [hq, hz, DecodedPacking.zero_numerator, Int.zero_mul, Int.sub_self,
        Int.natAbs_zero, Nat.mul_zero, Nat.zero_mul, Nat.le_refl]
    · have he : -1022 ≤ Fl.floorLog2Rat N.natAbs D := by
        have h := hlog D hda
        unfold Fl.floorLog2Rat
        dsimp only
        split <;> omega
      exact round64_relativeError N D s hz hD he hf
  rw [hm] at hE
  by_cases h : d.val < 0
  · have hval : (D : Int) = -d.val := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)
    have he : q.toRat.1 * (D : Int) - N * q.toRat.2 =
        -(q.toRat.1 * d.val - a.val * q.toRat.2) := by
      rw [hval, show N = -a.val from if_pos h]
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_sub]
      omega
    rwa [he, Int.natAbs_neg] at hE
  · have hval : (D : Int) = d.val := Int.ofNat_natAbs_of_nonneg (by omega)
    rwa [hval, show N = a.val from if_neg h] at hE

open JuliaLean.Proofs.RemainingGaps in
private theorem gridRound64_absolute (n : Int) (d k : Nat) (s : Bool)
    (hd : 0 < d) (hk : 1 ≤ k ∧ k ≤ 52) (hn : n.natAbs < d * 2^k) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧
      2^(54-k) * (r.toRat.1 * (d : Int) - n * r.toRat.2).natAbs ≤ d * r.toRat.2 := by
  let r : F64 := Fl.roundRat n d s
  have he : Fl.floorLog2Rat n.natAbs d < (k : Int) := by
    by_cases hz : n = 0
    · subst n
      have h := RationalScale.floorLog2Rat_le 0 d
      have h0 : Nat.log2 0 = 0 := rfl
      change Fl.floorLog2Rat 0 d < (k : Int)
      rw [h0] at h
      omega
    · exact RationalFinite.floorLog2Rat_lt_of_lt_pow _ _ _ (by omega) hd hn
  have hf : r.isfinite = true := by
    apply RationalRounding.roundRat_finite_of_exponent .f64 n d s hd
    change _ + 1 < (1024 : Int)
    omega
  refine ⟨hf, ?_⟩
  let e := RationalError.roundingScale FTy.f64.fmt n d
  have hE : e ≤ (k : Int) - 53 := by
    change max (Fl.floorLog2Rat n.natAbs d - 52) (-1074) ≤ _
    rw [Int.max_def]
    split <;> omega
  have herr := RationalError.roundRat_half_spacing_abs .f64 n d s hd hf
  change 2 * (r.toRat.1 * (d : Int) - n * r.toRat.2).natAbs * 2^(-e).toNat ≤
    d * r.toRat.2 * 2^e.toNat at herr
  rw [show e.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at herr
  have hp : 2^(53-k) ≤ 2^(-e).toNat :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 54-k = (53-k)+1 by omega, Nat.pow_succ]
  exact Nat.le_trans (by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_left (2 * (r.toRat.1 * (d : Int) - n * r.toRat.2).natAbs) hp) herr

open JuliaLean.Proofs.base.int in
open JuliaLean.Proofs.base.intfuncs in
/-- The common denominator selected from the continued fractions is nonzero
and fits exactly in Float64, regardless of the signs of the input denominators. -/
theorem smallRatio_commonDenominator (a b d : I64)
    (ha : a.val.natAbs ≤ 2048) (hb : b.val.natAbs ≤ 2048)
    (ha0 : a.val ≠ 0) (hb0 : b.val ≠ 0)
    (h : lcmUncheckedI64 a b = .ok d) :
    d.val = a.val * b.val.tdiv (gcdMath a.val b.val) ∧
    d.val ≠ 0 ∧ d.val.natAbs ≤ 4194304 := by
  let g := Nat.gcd a.val.natAbs b.val.natAbs
  have hapos : 0 < a.val.natAbs := by omega
  have hbpos : 0 < b.val.natAbs := by omega
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hapos
  have hgl : g ≤ b.val.natAbs := Nat.le_of_dvd hbpos (Nat.gcd_dvd_right _ _)
  have hfit : JuliaLean.Proofs.base.intfuncs.fits .i64 (gcdMath a.val b.val) := by
    change -9223372036854775808 ≤ (g : Int) ∧ (g : Int) ≤ 9223372036854775807
    omega
  have hgcd := opusBinGcd.gcdExact_proven .i64 a b
  change ExactOrOverflow (JuliaLean.base.intfuncs.gcd_BitInteger a b) (gcdMath a.val b.val) at hgcd
  unfold ExactOrOverflow at hgcd
  rw [if_pos hfit] at hgcd
  obtain ⟨g', hG, hv⟩ := hgcd
  change g'.val = (g : Int) at hv
  have hg0 : g'.val ≠ 0 := by omega
  have hgn : g'.val ≠ -1 := by omega
  have hdiv := divSame_eq b g'
  simp only [hg0, hgn, and_false, or_false, ite_false] at hdiv
  let q := b.val.tdiv g'.val
  have hq : q.natAbs = b.val.natAbs / g := by
    simp only [q, Int.natAbs_tdiv, hv, Int.natAbs_natCast]
    rfl
  have hqB : q.natAbs ≤ 2048 := by
    rw [hq]
    exact Nat.le_trans (Nat.div_le_self _ _) hb
  have hq0 : q ≠ 0 := by
    have hqP : 0 < q.natAbs := by
      rw [hq]
      exact Nat.div_pos hgl hg
    omega
  have hqF : IntTy.i64.min ≤ q ∧ q ≤ IntTy.i64.max := by
    change -9223372036854775808 ≤ q ∧ q ≤ 9223372036854775807
    omega
  have hbound := mul_natAbs_le ha hqB
  have hprodF : IntTy.i64.min ≤ a.val * q ∧ a.val * q ≤ IntTy.i64.max := by
    change -9223372036854775808 ≤ a.val * q ∧ a.val * q ≤ 9223372036854775807
    omega
  unfold lcmUncheckedI64 lcmUnchecked at h
  simp only [jintOps, hG, hdiv, JuliaLean.base.twiceprecision.liftJl, Bind.bind,
    Except.bind, Pure.pure, Except.pure] at h
  have he := Except.ok.inj h
  have hdv : d.val = a.val * q := by
    rw [← he, mulSame_val]
    change wrapInt .i64 (a.val * wrapInt .i64 q) = _
    rw [wrapInt_of_inRange .i64 _ hqF, wrapInt_of_inRange .i64 _ hprodF]
  refine ⟨?_, ?_, ?_⟩
  · change d.val = a.val * b.val.tdiv (g : Int)
    simpa only [q, hv] using hdv
  · rw [hdv]
    exact Int.mul_ne_zero ha0 hq0
  · rw [hdv]
    exact hbound

open JuliaLean.Proofs.base.int in
private theorem smallRatio_scaledFields (a d big k : I64)
    (ha : a.val.natAbs ≤ 2048) (hd : d.val ≠ 0) (hbig : big.val.natAbs ≤ 4194304)
    (hb0 : big.val ≠ 0)
    (hr : big.val.tmod d.val = 0)
    (h : JuliaLean.base.int.divSame big d = .ok k) :
    big.val = d.val * k.val ∧ k.val ≠ 0 ∧
    (JuliaLean.base.int.mulSame a k).val = a.val * k.val ∧
    (JuliaLean.base.int.mulSame a k).val.natAbs ≤ 8589934592 := by
  have hmin : big.val ≠ IntTy.i64.min := by
    change big.val ≠ -9223372036854775808
    omega
  rw [divSame_eq] at h
  simp only [hd, hmin, false_and, and_false, or_false, ite_false] at h
  let q := big.val.tdiv d.val
  have hq : q.natAbs ≤ 4194304 :=
    Nat.le_trans (Int.natAbs_tdiv_le_natAbs _ _) hbig
  have hqF : IntTy.i64.min ≤ q ∧ q ≤ IntTy.i64.max := by
    change -9223372036854775808 ≤ q ∧ q ≤ 9223372036854775807
    omega
  have hk : k.val = q := by
    rw [← Except.ok.inj h]
    exact wrapInt_of_inRange .i64 _ hqF
  have hscale : d.val * k.val = big.val := by
    rw [hk]
    exact Int.mul_tdiv_cancel_of_tmod_eq_zero hr
  have hk0 : k.val ≠ 0 := by
    intro h0
    rw [h0, Int.mul_zero] at hscale
    exact hb0 hscale.symm
  have hbound : (a.val * k.val).natAbs ≤ 8589934592 := mul_natAbs_le ha (hk.symm ▸ hq)
  have hprod : (JuliaLean.base.int.mulSame a k).val = a.val * k.val := by
    rw [mulSame_val]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ a.val * k.val ∧ a.val * k.val ≤ 9223372036854775807
    omega
  exact ⟨hscale.symm, hk0, hprod, hprod.symm ▸ hbound⟩

private theorem gridF32_cases (a s n d : I64) (r : SmallRange .f32)
    (h : grid .f32 a s n d = .ok r) :
    hpRatio .f32 (a, d) (s, d) (Spec.i64 0) n (Spec.i64 1) = .ok r ∨
    ∃ j : I64, s.val ≠ 0 ∧
      roundIntF64 (add_IEEEFloat (div_IEEEFloat
        (floatOfInt .f64 (JuliaLean.base.int.neg a)) (floatOfInt .f64 s)) (one_float .f64)) = .ok j ∧
      let o := clampI64 j (Spec.i64 1) n
      let t := JuliaLean.base.int.sub o (Spec.i64 1)
      let ref := JuliaLean.base.int.add a (JuliaLean.base.int.mulSame t s)
      hpRatio .f32 (ref, d) (s, d) (nbits .f32 n o) n o = .ok r := by
  unfold grid Dispatch.floatrange at h
  dsimp only [id] at h
  split at h
  · exact Or.inl h
  · rename_i hc
    obtain ⟨j, hj, hr⟩ := startBindOk _ _ _ h
    have hs : s.val ≠ 0 := by
      intro hz
      apply hc
      have he : JuliaLean.base.int.eqSame s (Spec.i64 0) = true := by
        rw [JuliaLean.Proofs.base.int.eqSame_eq, Spec.i64_zero, decide_eq_true_eq]
        exact hz
      change (_ || JuliaLean.base.int.eqSame s (Spec.i64 0)) = true
      rw [he, Bool.or_true]
    exact Or.inr ⟨j, hs, hj, hr⟩

private theorem getF32_rationalIndex (a s n d i nb : I64) (r : SmallRange .f32)
    (hn : 1 ≤ n.val)
    (h : hpRatio .f32 (a, d) (s, d) nb n i = .ok r) :
    get .f32 r (Spec.i64 1) =
      .ok (Fl.convert (add_IEEEFloat (div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d))
        (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub (Spec.i64 1) i))
          (div_IEEEFloat (floatOfInt .f64 s) (floatOfInt .f64 d))))) := by
  let x := div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d)
  let y := div_IEEEFloat (floatOfInt .f64 s) (floatOfInt .f64 d)
  change make .f32 x y n i = .ok r at h
  have hr : r = ⟨x, y, n, i⟩ := by
    unfold make at h
    split at h
    · cases h
    · split at h
      · exact (Except.ok.inj h).symm
      · cases h
  rw [hr]
  have h11 : JuliaLean.base.int.leSame (Spec.i64 1) (Spec.i64 1) = true := by decide
  have h1n : JuliaLean.base.int.leSame (Spec.i64 1) n = true := by
    rw [Spec.leI64, Spec.i64_one, decide_eq_true_eq]
    exact hn
  simp only [get, h11, h1n, Bool.true_and, ite_true]
  rfl

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps in
private theorem gridRoundInt_halfError (x : F64) (i : I64)
    (hf : x.isfinite = true) (hx : x.toRat.1.natAbs ≤ 2^52 * x.toRat.2)
    (h : roundIntF64 x = .ok i) :
    2 * (i.val * (x.toRat.2 : Int) - x.toRat.1) ≤ x.toRat.2 ∧
      2 * (x.toRat.1 - i.val * (x.toRat.2 : Int)) ≤ x.toRat.2 := by
  let j := NearestInteger.nearestInt x.toRat.1 x.toRat.2
  have hd := finite_denominator_positive x hf
  have hj := NearestInteger.nearestInt_half_error x.toRat.1 x.toRat.2 hd
  change 2 * (j * (x.toRat.2 : Int) - x.toRat.1) ≤ x.toRat.2 ∧
    2 * (x.toRat.1 - j * (x.toRat.2 : Int)) ≤ x.toRat.2 at hj
  have hJ : j.natAbs ≤ 2^53 := by
    have hle := RationalFinite.roundQuotient_le_of_le x.toRat.1.natAbs x.toRat.2
      (2^52) hd (by simpa only [Nat.mul_comm] using hx)
    unfold j NearestInteger.nearestInt
    split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
  let r : F64 := round_Nearest_llvm x
  have er : r = Fl.roundRat j 1 x.signbit := by
    by_cases hz : x.iszero = true
    · have hn := DivisionZero.numerator_of_iszero .f64 x hz
      have hj0 : j = 0 := by
        dsimp only [j]
        rw [hn]
        simpa only [Int.zero_mul] using NearestInteger.nearestInt_exact 0 x.toRat.2 hd
      rw [hj0]
      apply NearestInteger.source_round_nearest_selects_all .f64 x 0 hf <;>
        simpa only [Int.zero_mul, hn, Int.sub_self, Int.mul_zero] using Int.natCast_pos.mpr hd
    · exact (FloatRoundDirections.roundNearestLLVMCase x).2.1 hf (Bool.eq_false_iff.mpr hz)
  have hv : r.isfinite = true ∧ r.toRat.1 = j * r.toRat.2 := by
    rw [er]
    exact IntegerRounding.roundRat_integer_base .f64 j x.signbit hJ
  have ht : r.truncVal = j := by
    unfold Fl.truncVal
    rw [hv.2, Int.mul_tdiv_cancel]
    have hd := finite_denominator_positive r hv.1
    omega
  change JuliaLean.base.twiceprecision.liftJl (intOfFloat .i64 r) = .ok i at h
  have hh := startLiftOk _ _ h
  rw [TruncProofs.intOfFloat_eq] at hh
  split at hh
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hi : i.val = r.truncVal := by
      rw [← Except.ok.inj hh]
      exact wrapInt_of_inRange .i64 _ hb.2
    rwa [hi, ht]
  · cases hh

private theorem gridOffset_error (a b q x j : Int) (D Q : Nat)
    (hd : 0 < D) (hq : 0 < Q) (hb : b ≠ 0)
    (hdiv : 8 * (q*b + a*Q).natAbs ≤ Q)
    (hadd : 8 * (x*Q - (q + Q)*D).natAbs ≤ Q*D)
    (hint : 2 * (j*D - x).natAbs ≤ D) :
    4 * ((j-1)*b + a).natAbs ≤ 3 * b.natAbs := by
  let E := (j-1)*b + a
  let U := q*b + a*Q
  let V := x*Q - (q+Q)*D
  let W := j*D - x
  have hE : E * D * Q = U * D + V*b + W*b*Q := by
    dsimp only [E, U, V, W]
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.one_mul,
      Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have h := Int.natAbs_add_le (U * D + V*b) (W*b*Q)
  have h' := Int.natAbs_add_le (U * D) (V*b)
  have h₁ : E.natAbs*D*Q ≤ U.natAbs*D + V.natAbs*b.natAbs + W.natAbs*b.natAbs*Q := by
    rw [← hE] at h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h h'
    omega
  have hb1 : 1 ≤ b.natAbs := by omega
  have hdiv' : 8*(U.natAbs*D) ≤ b.natAbs*D*Q := by
    have hU : 8*U.natAbs ≤ b.natAbs*Q := Nat.le_trans hdiv (by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right Q hb1)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right D hU
  have hadd' : 8*(V.natAbs*b.natAbs) ≤ b.natAbs*D*Q := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right b.natAbs hadd
  have hint' : 2*(W.natAbs*b.natAbs*Q) ≤ b.natAbs*D*Q := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right (b.natAbs*Q) hint
  have hbound : 4*(E.natAbs*D*Q) ≤ 3*(b.natAbs*D*Q) := by omega
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using hbound) hq) hd

open JuliaLean.Proofs.base.int in
open JuliaLean.Proofs.base.math in
open JuliaLean.Proofs.RemainingGaps in
set_option maxHeartbeats 2500000 in
private theorem gridOffset_rounding (a s j : I64)
    (ha : a.val.natAbs ≤ 2^33) (hs : s.val.natAbs ≤ 2^33) (hs0 : s.val ≠ 0)
    (hj : roundIntF64 (add_IEEEFloat (div_IEEEFloat
      (floatOfInt .f64 (JuliaLean.base.int.neg a)) (floatOfInt .f64 s)) (one_float .f64)) = .ok j) :
    4 * ((j.val-1)*s.val + a.val).natAbs ≤ 3*s.val.natAbs := by
  let a' := JuliaLean.base.int.neg a
  let q := div_IEEEFloat (floatOfInt .f64 a') (floatOfInt .f64 s)
  let Q := q.toRat.2
  let x := add_IEEEFloat q (one_float .f64)
  let D := x.toRat.2
  have hva : a'.val = -a.val := by
    change (JuliaLean.base.int.neg_int a).val = _
    rw [neg_int_val]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ -a.val ∧ -a.val ≤ 9223372036854775807
    omega
  obtain ⟨hqf, hdiv⟩ := smallRatio_relativeError a' s (by rw [hva, Int.natAbs_neg]; omega)
    hs0 (by omega)
  change q.isfinite = true at hqf
  change 2^53 * (q.toRat.1 * s.val - a'.val * Q).natAbs ≤ a'.val.natAbs * Q at hdiv
  rw [hva, Int.natAbs_neg, Int.neg_mul, Int.sub_neg] at hdiv
  let U := (q.toRat.1 * s.val + a.val * Q).natAbs
  change 2^53 * U ≤ a.val.natAbs * Q at hdiv
  have hQ := finite_denominator_positive q hqf
  have hdiv' : 8*U ≤ Q := by
    have h := Nat.le_trans hdiv (Nat.mul_le_mul_right Q ha)
    have hs : 2^53 * U = 2^33 * (2^20 * U) := by
      rw [← Nat.mul_assoc, show (2^33 : Nat)*2^20 = 2^53 by decide]
    rw [hs] at h
    have hh := Nat.le_of_mul_le_mul_left h (by decide : 0 < (2^33 : Nat))
    omega
  have hqmag : q.toRat.1.natAbs ≤ (2^33+1)*Q := by
    have h := Int.natAbs_sub_le (q.toRat.1 * s.val + a.val * Q) (a.val * Q)
    rw [Int.add_sub_cancel] at h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    change q.toRat.1.natAbs * s.val.natAbs ≤ U + a.val.natAbs * Q at h
    have hs1 : 1 ≤ s.val.natAbs := by omega
    have hle := Nat.mul_le_mul_left q.toRat.1.natAbs hs1
    simp only [Nat.mul_one] at hle
    have ham := Nat.mul_le_mul_right Q ha
    rw [Nat.add_mul, Nat.one_mul]
    omega
  let N := q.toRat.1 + Q
  have hN : N.natAbs < Q*2^34 := by
    have h := Int.natAbs_add_le q.toRat.1 (Q : Int)
    simp only [Int.natAbs_natCast] at h
    change N.natAbs ≤ q.toRat.1.natAbs + Q at h
    omega
  have hxval : x = Fl.roundRat N Q (q.signbit && (one_float .f64).signbit) := by
    let o := one_float .f64
    have ho : o.isfinite = true := by decide +kernel
    have hO : o.toRat.1 = (o.toRat.2 : Int) := by decide +kernel
    have hD := finite_denominator_positive o ho
    change add_float q o = _
    rw [mfAddRat q o hqf ho, Int.one_mul, hO, Int.mul_comm (o.toRat.2 : Int), ← Int.add_mul]
    exact RoundTrip.roundRat_common_factor N Q o.toRat.2 _ hQ hD
  obtain ⟨hxf, hadd⟩ := gridRound64_absolute N Q 34
    (q.signbit && (one_float .f64).signbit) hQ (by decide) hN
  rw [← hxval] at hxf hadd
  let V := (x.toRat.1 * Q - N * D).natAbs
  change 2^20 * V ≤ Q*D at hadd
  have hD := finite_denominator_positive x hxf
  have hxmag : x.toRat.1.natAbs ≤ 2^52*D := by
    have h := Int.natAbs_add_le (x.toRat.1 * Q - N * D) (N * D)
    rw [Int.sub_add_cancel] at h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    change x.toRat.1.natAbs * Q ≤ V + N.natAbs * D at h
    have h₁ : V ≤ Q*D := by omega
    have h₂ := Nat.mul_le_mul_right D (Nat.le_of_lt hN)
    apply Nat.le_of_mul_le_mul_right (c := Q) _ hQ
    calc
      _ ≤ (Q*D) + (Q*2^34)*D := by omega
      _ ≤ ((2^52)*D)*Q := by
        rw [show Q*D + Q*2^34*D = (2^34+1)*(D*Q) by
          simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          exact Nat.add_comm _ _]
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
  have hh := gridRoundInt_halfError x j hxf hxmag hj
  apply gridOffset_error a.val s.val q.toRat.1 x.toRat.1 j.val D Q hD hQ hs0 hdiv'
  · change 8*V ≤ Q*D
    omega
  · by_cases ht : 0 ≤ j.val*(D : Int)-x.toRat.1
    · exact_mod_cast (show (2 : Int) * (↑(j.val * (D : Int) - x.toRat.1).natAbs : Int) ≤ D by
        rw [Int.ofNat_natAbs_of_nonneg ht]
        exact hh.1)
    · exact_mod_cast (show (2 : Int) * (↑(j.val * (D : Int) - x.toRat.1).natAbs : Int) ≤ D by
        rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_sub]
        exact hh.2)

private theorem gridOffset_size (a : Int) (b t u : Nat)
    (hb : 0 < b) (hu : 0 < u) (hut : u ≤ t)
    (h : 4 * ((t * b : Nat) + a).natAbs ≤ 3*b) :
    u*b ≤ 4*a.natAbs ∧ ((u*b : Nat) + a).natAbs ≤ 3*a.natAbs := by
  have htb := Nat.mul_le_mul_right b hut
  have hub : b ≤ u*b := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right b (show 1 ≤ u by omega)
  have ha : a < 0 := by
    apply Classical.byContradiction
    intro hneg
    have hn : 0 ≤ ((t*b : Nat) : Int) + a := by omega
    have hk := Int.ofNat_natAbs_of_nonneg hn
    omega
  have han := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt ha)
  have hs : (u*b : Nat) ≤ 4*a.natAbs := by omega
  refine ⟨hs, ?_⟩
  generalize u * b = m at hs ⊢
  omega

private theorem gridClamp_index (j n : I64) (hn : 1 ≤ n.val) :
    let o := clampI64 j (Spec.i64 1) n
    1 ≤ o.val ∧ o.val ≤ n.val ∧ (1 < o.val → o.val ≤ j.val) := by
  dsimp only
  unfold clampI64
  simp only [Spec.ltI64, Spec.i64_one, decide_eq_true_eq]
  split
  · omega
  · split
    · simp only [Spec.i64_one]
      omega
    · omega

private theorem gridOffset_clamped (a s j n : I64)
    (hn : 1 ≤ n.val) (hs : s.val ≠ 0)
    (hj : 4 * ((j.val-1)*s.val + a.val).natAbs ≤ 3*s.val.natAbs) :
    let o := clampI64 j (Spec.i64 1) n
    ((o.val-1)*s.val).natAbs ≤ 4*a.val.natAbs ∧
      ((o.val-1)*s.val + a.val).natAbs ≤ 3*a.val.natAbs := by
  let o := clampI64 j (Spec.i64 1) n
  have ho := gridClamp_index j n hn
  change 1 ≤ o.val ∧ o.val ≤ n.val ∧ (1 < o.val → o.val ≤ j.val) at ho
  change ((o.val-1)*s.val).natAbs ≤ 4*a.val.natAbs ∧
      ((o.val-1)*s.val + a.val).natAbs ≤ 3*a.val.natAbs
  by_cases h : o.val = 1
  · simp only [h, Int.sub_self, Int.zero_mul, Int.zero_add, Int.natAbs_zero]
    omega
  let u := (o.val-1).toNat
  let t := (j.val-1).toNat
  let b := s.val.natAbs
  have hob : 1 < o.val := by omega
  have hjo := ho.2.2 hob
  have hu : (u : Int) = o.val-1 := by dsimp only [u]; omega
  have ht : (t : Int) = j.val-1 := by dsimp only [t]; omega
  have hub : 0 < u := by omega
  have hut : u ≤ t := by omega
  have hbp : 0 < b := by dsimp only [b]; omega
  by_cases hb : 0 ≤ s.val
  · have he : (b : Int) = s.val := Int.ofNat_natAbs_of_nonneg hb
    have htb : ((t*b : Nat) : Int) = (j.val-1)*s.val := by
      rw [Int.natCast_mul, ht, he]
    have hub' : ((u*b : Nat) : Int) = (o.val-1)*s.val := by
      rw [Int.natCast_mul, hu, he]
    obtain ⟨h₁, h₂⟩ := gridOffset_size a.val b t u hbp hub hut (htb.symm ▸ hj)
    rw [← hub', Int.natAbs_natCast]
    exact ⟨h₁, h₂⟩
  · have he : (b : Int) = -s.val := Int.ofNat_natAbs_of_nonpos (by omega)
    have hval (g : Nat) (v : Int) (hg : (g : Int) = v) :
        ((g*b : Nat) : Int) = -(v*s.val) := by
      rw [Int.natCast_mul, he, hg, Int.mul_neg]
    have htb : (((t*b : Nat) : Int) + -a.val).natAbs = ((j.val-1)*s.val + a.val).natAbs := by
      rw [hval t _ ht, ← Int.neg_add, Int.natAbs_neg]
    obtain ⟨h₁, h₂⟩ := gridOffset_size (-a.val) b t u hbp hub hut (htb.symm ▸ hj)
    rw [Int.natAbs_neg] at h₁ h₂
    have hue := hval u _ hu
    rw [hue, ← Int.neg_add, Int.natAbs_neg] at h₂
    rw [← Int.natAbs_neg ((o.val-1)*s.val), ← hue, Int.natAbs_natCast]
    exact ⟨h₁, h₂⟩

open JuliaLean.Proofs.base.int in
private theorem gridIndexArithmetic (a s o : I64)
    (ho : 1 ≤ o.val) (ha : a.val.natAbs ≤ 2^33)
    (hm : ((o.val - 1) * s.val).natAbs ≤ 2^35) :
    let t := JuliaLean.base.int.sub o (Spec.i64 1)
    let u := JuliaLean.base.int.sub (Spec.i64 1) o
    let ref := JuliaLean.base.int.add a (JuliaLean.base.int.mulSame t s)
    t.val = o.val - 1 ∧ u.val = 1 - o.val ∧
      ref.val = a.val + (o.val - 1) * s.val := by
  let t := JuliaLean.base.int.sub o (Spec.i64 1)
  let u := JuliaLean.base.int.sub (Spec.i64 1) o
  have hmax := o.property.2
  change o.val ≤ 9223372036854775807 at hmax
  have subVal (x y : I64) : (JuliaLean.base.int.sub x y).val = wrapInt .i64 (x.val - y.val) :=
    sub_int_val x y
  have ht : t.val = o.val - 1 := by
    rw [show t.val = _ from subVal o (Spec.i64 1), Spec.i64_one]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ o.val - 1 ∧ o.val - 1 ≤ 9223372036854775807
    omega
  have hu : u.val = 1 - o.val := by
    rw [show u.val = _ from subVal (Spec.i64 1) o, Spec.i64_one]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ 1 - o.val ∧ 1 - o.val ≤ 9223372036854775807
    omega
  refine ⟨ht, hu, ?_⟩
  change (JuliaLean.base.int.add_int a (JuliaLean.base.int.mulSame t s)).val = _
  rw [add_int_val, mulSame_val, ht, wrapInt_of_inRange .i64 ((o.val - 1) * s.val) (by
    change -9223372036854775808 ≤ (o.val - 1) * s.val ∧
      (o.val - 1) * s.val ≤ 9223372036854775807
    omega)]
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ a.val + (o.val - 1) * s.val ∧
    a.val + (o.val - 1) * s.val ≤ 9223372036854775807
  omega

private theorem gridF32_recentered (a s n d : I64) (r : SmallRange .f32)
    (hn : 1 ≤ n.val) (ha : a.val.natAbs ≤ 2^33) (hs : s.val.natAbs ≤ 2^33)
    (h : grid .f32 a s n d = .ok r) :
    hpRatio .f32 (a, d) (s, d) (Spec.i64 0) n (Spec.i64 1) = .ok r ∨
    ∃ (u ref : I64) (v : Int),
      ref.val = a.val - v ∧ v = u.val * s.val ∧
      v.natAbs ≤ 4*a.val.natAbs ∧ ref.val.natAbs ≤ 3*a.val.natAbs ∧
      u.val.natAbs ≤ 4*a.val.natAbs ∧
      get .f32 r (Spec.i64 1) =
        .ok (Fl.convert (add_IEEEFloat (div_IEEEFloat (floatOfInt .f64 ref) (floatOfInt .f64 d))
          (mul_IEEEFloat (floatOfInt .f64 u)
            (div_IEEEFloat (floatOfInt .f64 s) (floatOfInt .f64 d))))) := by
  obtain hc | ⟨j, hs0, hj, hr⟩ := gridF32_cases a s n d r h
  · exact Or.inl hc
  let o := clampI64 j (Spec.i64 1) n
  let u := JuliaLean.base.int.sub (Spec.i64 1) o
  let t := JuliaLean.base.int.sub o (Spec.i64 1)
  let ref := JuliaLean.base.int.add a (JuliaLean.base.int.mulSame t s)
  let v := u.val*s.val
  have ho : 1 ≤ o.val := (gridClamp_index j n hn).1
  obtain ⟨hm, hR⟩ := gridOffset_clamped a s j n hn hs0 (gridOffset_rounding a s j ha hs hs0 hj)
  change ((o.val-1)*s.val).natAbs ≤ 4*a.val.natAbs at hm
  change ((o.val-1)*s.val + a.val).natAbs ≤ 3*a.val.natAbs at hR
  obtain ⟨_, hu, href⟩ := gridIndexArithmetic a s o ho ha (by omega)
  change u.val = 1-o.val at hu
  change ref.val = a.val + (o.val-1)*s.val at href
  have hv : v = -((o.val-1)*s.val) := by
    dsimp only [v]
    rw [hu, ← Int.neg_mul, Int.neg_sub]
  have hvm : v.natAbs ≤ 4*a.val.natAbs := by rwa [hv, Int.natAbs_neg]
  refine Or.inr ⟨u, ref, v, ?_, rfl, hvm, ?_, ?_, getF32_rationalIndex ref s n d o _ r hn hr⟩
  · rw [href, hv, Int.sub_neg]
  · rwa [href, Int.add_comm]
  · have h₁ : 1 ≤ s.val.natAbs := by omega
    have h₂ : u.val.natAbs ≤ u.val.natAbs * s.val.natAbs := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left u.val.natAbs h₁
    change (u.val*s.val).natAbs ≤ _ at hvm
    rw [Int.natAbs_mul] at hvm
    exact Nat.le_trans h₂ hvm

open JuliaLean.Proofs.RemainingGaps in
private theorem gridRound64_compose (n a : Int) (d b C : Nat) (s : Bool)
    (hd : 0 < d) (hb : 0 < b) (hB : b ≤ 2^22) (hA : a.natAbs ≤ 2^35)
    (hC : C ≤ 32) (he : 2^53*(n*(b : Int) - a*d).natAbs ≤ C*a.natAbs*d) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧
      2^53*(r.toRat.1*b - a*r.toRat.2).natAbs ≤ (C+2)*a.natAbs*r.toRat.2 := by
  let r : F64 := Fl.roundRat n d s
  let E := (n*(b : Int) - a*d).natAbs
  let A := a.natAbs
  change 2^53*E ≤ C*A*d at he
  have hEm : E ≤ A*d := by
    have h := Nat.mul_le_mul_right (A*d) (show C ≤ 2^53 by omega)
    rw [← Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans he h) (by decide : 0 < (2^53 : Nat))
  have hN : n.natAbs*b ≤ 2*A*d := by
    have h := Int.natAbs_add_le (n*(b : Int) - a*d) (a*d)
    rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
    change n.natAbs*b ≤ E + A*d at h
    rw [Nat.mul_assoc]
    omega
  have hNd : n.natAbs ≤ 2^36*d := by
    have h := Nat.mul_le_mul_left n.natAbs (show 1 ≤ b by omega)
    have h' := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hA)
    simp only [Nat.mul_one] at h
    exact Nat.le_trans h (Nat.le_trans hN h')
  have hf : r.isfinite = true := by
    apply RationalRounding.roundRat_finite_of_exponent .f64 n d s hd
    change _ + 1 < (1024 : Int)
    by_cases hz : n = 0
    · subst n
      have h := RationalScale.floorLog2Rat_le 0 d
      change Fl.floorLog2Rat 0 d + 1 < (1024 : Int)
      simp only [Nat.log2_zero] at h
      omega
    · have H : n.natAbs < d*2^37 := by
        have hh := Nat.mul_lt_mul_of_pos_right (by decide : (2^36 : Nat) < 2^37) hd
        exact Nat.lt_of_le_of_lt hNd (by simpa only [Nat.mul_comm (2^37) d] using hh)
      have H := RationalFinite.floorLog2Rat_lt_of_lt_pow _ _ 37 (by omega) hd H
      omega
  refine ⟨hf, ?_⟩
  let D := r.toRat.2
  let F := (r.toRat.1*(d : Int) - n*D).natAbs
  have hF : 2^53*F*b ≤ 2*A*d*D := by
    by_cases hz : n = 0
    · have hr : r = Fl.zero s := by
        simp only [r, Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, hz, ite_false, ite_true]
      simp only [F, hr, hz, DecodedPacking.zero_numerator, Int.zero_mul, Int.sub_self,
        Int.natAbs_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_le]
    · by_cases hn : -1022 ≤ Fl.floorLog2Rat n.natAbs d
      · have h := Nat.mul_le_mul_right b (round64_relativeError n d s hz hd hn hf)
        change 2^53*F*b ≤ (n.natAbs*D)*b at h
        rw [Nat.mul_right_comm n.natAbs D b] at h
        exact Nat.le_trans h (Nat.mul_le_mul_right D hN)
      · have ha0 : 1 ≤ A := by
          by_cases ha : A = 0
          · rw [ha, Nat.mul_zero, Nat.zero_mul] at hN
            have h := Nat.mul_pos (show 0 < n.natAbs by omega) hb
            omega
          · omega
        have h := RationalError.roundRat_half_spacing_abs .f64 n d s hd hf
        have hk : RationalError.roundingScale FTy.f64.fmt n d = -1074 := by
          change max (Fl.floorLog2Rat n.natAbs d - 52) (-1074) = -1074
          rw [Int.max_def]
          split <;> omega
        change 2*F*2^(-(RationalError.roundingScale FTy.f64.fmt n d)).toNat ≤
          d*D*2^(RationalError.roundingScale FTy.f64.fmt n d).toNat at h
        rw [hk] at h
        change 2*F*2^1074 ≤ d*D*1 at h
        rw [Nat.mul_one] at h
        have h₁ : 2^53*b ≤ 2^1075 := by
          exact Nat.le_trans (Nat.mul_le_mul_left (2^53) hB)
            (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
        have h₂ : 2^53*F*b ≤ 2*F*2^1074 := by
          calc
            _ = (2^53*b)*F := by ac_rfl
            _ ≤ 2^1075*F := Nat.mul_le_mul_right F h₁
            _ = _ := by
              have rearrange (g : Nat) : (g*2)*F = 2*F*g := by ac_rfl
              exact (congrArg (fun g : Nat => g*F) (Nat.pow_succ 2 1074)).trans (rearrange (2^1074))
        have h₃ : d*D ≤ 2*A*d*D := by
          simpa only [Nat.one_mul, Nat.mul_assoc] using
            Nat.mul_le_mul_right (d*D) (show 1 ≤ 2*A by omega)
        exact Nat.le_trans h₂ (Nat.le_trans h h₃)
  let R := (r.toRat.1*(b : Int) - a*D).natAbs
  have hval : (r.toRat.1*(b : Int) - a*D)*d =
      (r.toRat.1*d - n*D)*b + (n*b - a*d)*D := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hR := Int.natAbs_add_le ((r.toRat.1*d - n*D)*b) ((n*b - a*d)*D)
  rw [← hval] at hR
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hR
  change R*d ≤ F*b + E*D at hR
  have h₁ : (2^53*R)*d ≤ (2^53*F)*b + (2^53*E)*D := by
    simpa only [Nat.mul_add, Nat.mul_assoc] using Nat.mul_le_mul_left (2^53) hR
  have h₂ : (2^53*E)*D ≤ (C*A*D)*d := by
    rw [Nat.mul_right_comm (C*A) D d]
    exact Nat.mul_le_mul_right D he
  apply Nat.le_of_mul_le_mul_right (c := d) _ hd
  change (2^53*R)*d ≤ ((C+2)*A*D)*d
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm (2*A) D d]
  omega

open JuliaLean.Proofs.base.math in
open JuliaLean.Proofs.RemainingGaps in
set_option maxHeartbeats 4000000 in
private theorem gridF32_evaluationError (a ref u s d : I64) (v : Int)
    (hd0 : d.val ≠ 0) (hd : d.val.natAbs ≤ 2^22)
    (ha : a.val.natAbs ≤ 2^33) (hs : s.val.natAbs ≤ 2^33)
    (href : ref.val = a.val - v) (hv : v = u.val*s.val)
    (hvB : v.natAbs ≤ 4*a.val.natAbs) (hrB : ref.val.natAbs ≤ 3*a.val.natAbs)
    (hu : u.val.natAbs ≤ 4*a.val.natAbs) :
    let x := div_IEEEFloat (floatOfInt .f64 ref) (floatOfInt .f64 d)
    let y := div_IEEEFloat (floatOfInt .f64 s) (floatOfInt .f64 d)
    let z := add_IEEEFloat x (mul_IEEEFloat (floatOfInt .f64 u) y)
    z.isfinite = true ∧
      2^53*(z.toRat.1*d.val - a.val*z.toRat.2).natAbs ≤ 17*a.val.natAbs*z.toRat.2 := by
  let x := div_IEEEFloat (floatOfInt .f64 ref) (floatOfInt .f64 d)
  let y := div_IEEEFloat (floatOfInt .f64 s) (floatOfInt .f64 d)
  let w := floatOfInt .f64 u
  let p := mul_IEEEFloat w y
  let z := add_IEEEFloat x p
  let b := d.val.natAbs
  let norm (i : Int) := if d.val < 0 then -i else i
  have hnabs (i : Int) : (norm i).natAbs = i.natAbs := by
    unfold norm
    split <;> simp only [Int.natAbs_neg]
  have hnorm (k r : Int) (D : Nat) :
      (r*(b : Int) - norm k*D).natAbs = (r*d.val - k*D).natAbs := by
    by_cases hh : d.val < 0
    · change (r*(d.val.natAbs : Int) - (if d.val < 0 then -k else k)*D).natAbs = _
      rw [if_pos hh, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hh), Int.mul_neg, Int.neg_mul,
        show -(r*d.val) - -(k*D) = -(r*d.val - k*D) by omega, Int.natAbs_neg]
    · change (r*(d.val.natAbs : Int) - (if d.val < 0 then -k else k)*D).natAbs = _
      rw [if_neg hh, Int.ofNat_natAbs_of_nonneg (by omega)]
  have hnSum : norm ref.val + norm v = norm a.val := by
    unfold norm
    split <;> omega
  have hb : 0 < b := by dsimp only [b]; omega
  obtain ⟨hxf, hx⟩ := smallRatio_relativeError ref d (by omega) hd0 (by omega)
  obtain ⟨hyf, hy⟩ := smallRatio_relativeError s d (by omega) hd0 (by omega)
  have hw : w.isfinite = true ∧ w.toRat.1 = u.val*w.toRat.2 := by
    dsimp only [w]
    rw [JuliaLean.Proofs.base.float.floatOfInt_roundRat]
    apply IntegerRounding.roundRat_integer .f64 u.val false
    change u.val.natAbs ≤ 2^53
    omega
  change x.isfinite = true at hxf
  change y.isfinite = true at hyf
  let Q := y.toRat.2
  let P := w.toRat.2
  let N := w.toRat.1*y.toRat.1
  have hQ := finite_denominator_positive y hyf
  have hP := finite_denominator_positive w hw.1
  have hp : p = Fl.roundRat N (P*Q) (w.signbit != y.signbit) := by
    change mul_float w y = _
    rw [mfMulRat w y hw.1 hyf]
  have hye : 2^53*(y.toRat.1*d.val - s.val*Q).natAbs ≤ s.val.natAbs*Q := hy
  have hpE : 2^53*(N*(b : Int) - norm v*(P*Q : Nat)).natAbs ≤ (norm v).natAbs*(P*Q) := by
    have hval : N*d.val-v*(P*Q : Nat) = (y.toRat.1*d.val-s.val*Q)*u.val*P := by
      dsimp only [N, P, Q]
      rw [hw.2, hv, Int.natCast_mul]
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hnorm, hval, hnabs, hv, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right (u.val.natAbs*P) hye
  obtain ⟨hpf, hpe⟩ := gridRound64_compose N (norm v) (P*Q) b 1 (w.signbit != y.signbit)
    (Nat.mul_pos hP hQ) hb hd (by rw [hnabs]; omega) (by decide) (by simpa only [Nat.one_mul] using hpE)
  rw [← hp] at hpf hpe
  let D₁ := x.toRat.2
  let D₂ := p.toRat.2
  let M := x.toRat.1*D₂ + p.toRat.1*D₁
  let E₁ := (x.toRat.1*(b : Int) - norm ref.val*D₁).natAbs
  let E₂ := (p.toRat.1*(b : Int) - norm v*D₂).natAbs
  have hxE : 2^53*E₁ ≤ ref.val.natAbs*D₁ := by
    dsimp only [E₁, D₁]
    rw [hnorm]
    exact hx
  have hpE' : 2^53*E₂ ≤ 3*v.natAbs*D₂ := by
    rw [hnabs] at hpe
    exact hpe
  have hM : 2^53*(M*(b : Int) - norm a.val*(D₁*D₂ : Nat)).natAbs ≤
      15*(norm a.val).natAbs*(D₁*D₂) := by
    have he : M*(b : Int) - norm a.val*(D₁*D₂ : Nat) =
        (x.toRat.1*b - norm ref.val*D₁)*D₂ + (p.toRat.1*b - norm v*D₂)*D₁ := by
      dsimp only [M]
      rw [← hnSum, Int.natCast_mul]
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
        Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    rw [he, hnabs]
    have h := Int.natAbs_add_le ((x.toRat.1*(b : Int) - norm ref.val*D₁)*D₂)
      ((p.toRat.1*(b : Int) - norm v*D₂)*D₁)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    change _ ≤ E₁*D₂ + E₂*D₁ at h
    calc
      _ ≤ (2^53*E₁)*D₂ + (2^53*E₂)*D₁ := by
        simpa only [Nat.mul_add, Nat.mul_assoc] using Nat.mul_le_mul_left (2^53) h
      _ ≤ (ref.val.natAbs*D₁)*D₂ + (3*v.natAbs*D₂)*D₁ := by
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hxE) (Nat.mul_le_mul_right _ hpE')
      _ = (ref.val.natAbs + 3*v.natAbs)*(D₁*D₂) := by
        rw [Nat.add_mul, Nat.mul_right_comm (3*v.natAbs) D₂ D₁, Nat.mul_assoc, Nat.mul_assoc]
      _ ≤ _ := by
        have hb' : ref.val.natAbs + 3*v.natAbs ≤ 15*a.val.natAbs := by omega
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (D₁*D₂) hb'
  have hz : z = Fl.roundRat M (D₁*D₂) (x.signbit && p.signbit) := by
    change add_float x p = _
    rw [mfAddRat x p hxf hpf, Int.one_mul]
  change z.isfinite = true ∧ 2^53*(z.toRat.1*d.val - a.val*z.toRat.2).natAbs ≤
    17*a.val.natAbs*z.toRat.2
  rw [hz]
  obtain ⟨hf, he⟩ := gridRound64_compose M (norm a.val) (D₁*D₂) b 15 (x.signbit && p.signbit)
    (Nat.mul_pos (finite_denominator_positive x hxf) (finite_denominator_positive p hpf))
    hb hd (by rw [hnabs]; omega) (by decide) hM
  rw [hnorm, hnabs] at he
  exact ⟨hf, he⟩

open JuliaLean.Proofs.RemainingGaps in
set_option maxRecDepth 4096 in
private theorem smallRatio_narrow (q : F64) (a : Int) (b : Nat)
    (hf : q.isfinite = true) (ha : a.natAbs ≤ 2048) (hb : 0 < b) (hB : b ≤ 2048)
    (he : 2^37*(q.toRat.1*(b : Int) - a*q.toRat.2).natAbs ≤ a.natAbs*q.toRat.2) :
    Fl.eq (Fl.convert q : FV .f32) (Fl.roundRat a b false) = true := by
  let r := q.toRat.1
  let D := q.toRat.2
  have hD := finite_denominator_positive q hf
  have hconv : (Fl.convert q : FV .f32) = Fl.roundRat r D q.signbit := by
    simp only [Fl.convert, show (FTy.f32.fmt == FTy.f64.fmt) = false by decide,
      Fl.isnan_of_finite hf, Fl.isinf_of_finite hf, Bool.false_eq_true, ite_false, r, D]
  rw [hconv]
  by_cases hz : a = 0
  · change 2^37*(r*(b : Int) - a*D).natAbs ≤ a.natAbs*D at he
    rw [hz, Int.zero_mul, Int.sub_zero, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_zero, Nat.zero_mul] at he
    have hr : r = 0 := by
      by_cases hr : r = 0
      · exact hr
      · have hh := Nat.mul_pos (by decide : 0 < (2^37 : Nat))
          (Nat.mul_pos (show 0 < r.natAbs by omega) hb)
        omega
    rw [hr, hz]
    have hDb : D ≠ 0 := by omega
    simp only [Fl.roundRat, beq_iff_eq, hDb, Nat.ne_of_gt hb, ite_false, ite_true]
    cases q.signbit <;> decide +kernel
  have ha0 : 0 < a.natAbs := by omega
  let E := (r*(b : Int) - a*D).natAbs
  change 2^37*E ≤ a.natAbs*D at he
  have hE : E < a.natAbs*D := by
    have h := Nat.mul_pos ha0 hD
    change 0 < a.natAbs*D at h
    omega
  have hb' : (0 : Int) < b := Int.natCast_pos.mpr hb
  have hd' : (0 : Int) < D := Int.natCast_pos.mpr hD
  have hsign : decide (r < 0) = decide (a < 0) := by
    have hE' := Int.ofNat_lt.mpr hE
    change (E : Int) < (a.natAbs*D : Nat) at hE'
    rw [Int.natCast_mul] at hE'
    by_cases hs : a < 0 <;> by_cases hr : r < 0
    · simp only [hs, hr, decide_true]
    · have h₁ := Int.mul_nonneg (show 0 ≤ r by omega) (Int.le_of_lt hb')
      have h₂ := Int.mul_neg_of_neg_of_pos hs hd'
      have h₃ : 0 ≤ r*(b : Int) - a*D := by omega
      rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hs)] at hE'
      have h₄ := Int.ofNat_natAbs_of_nonneg h₃
      change (E : Int) = _ at h₄
      rw [h₄, Int.neg_mul] at hE'
      omega
    · have h₁ := Int.mul_nonneg (show 0 ≤ a by omega) (Int.le_of_lt hd')
      have h₂ := Int.mul_neg_of_neg_of_pos hr hb'
      have h₃ : r*(b : Int) - a*D ≤ 0 := by omega
      rw [Int.ofNat_natAbs_of_nonneg (show 0 ≤ a by omega)] at hE'
      have h₄ := Int.ofNat_natAbs_of_nonpos h₃
      change (E : Int) = _ at h₄
      rw [h₄, Int.neg_sub] at hE'
      omega
    · simp only [hs, hr, decide_false]
  have hU := Int.natAbs_add_le (r*(b : Int) - a*D) (a*D)
  rw [Int.sub_add_cancel] at hU
  have hL := Int.natAbs_sub_le (r*(b : Int)) (r*(b : Int) - a*D)
  rw [Int.sub_sub_self] at hL
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hU hL
  have hclose : 2^37*(r.natAbs*b - a.natAbs*D) ≤ a.natAbs*D ∧
      2^37*(a.natAbs*D - r.natAbs*b) ≤ a.natAbs*D := by
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) he,
      Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) he⟩
  let e := Fl.floorLog2Rat a.natAbs b
  have hl : -11 ≤ e := by
    have hh := Nat.mul_le_mul_right (2^11) (show 1 ≤ a.natAbs by omega)
    exact RoundTrip.exponent_ge_of_scaled a.natAbs b 0 (-11) hb (by
      simpa only [show (-11 : Int).toNat = 0 from rfl, show (-(-11 : Int)).toNat = 11 from rfl,
        Nat.pow_zero, Nat.mul_one] using
        (Nat.le_trans hB (by simpa only [Nat.one_mul] using hh) : b ≤ a.natAbs*2^11))
  have hu : e ≤ 11 := by
    have h := RationalScale.floorLog2Rat_le a.natAbs b
    have hh := (Nat.log2_lt (by omega : a.natAbs ≠ 0)).mpr (by omega : a.natAbs < 2^12)
    omega
  let p := (23 - e).toNat
  have hpV : (p : Int) = 23-e := by dsimp only [p]; omega
  have hp : p < 149 := by omega
  have hP : (-(p : Int)).toNat = 0 := by omega
  have hP' : (-(-(p : Int))).toNat = p := by simp
  have hlo := RationalScale.scaled_numerator_ge a.natAbs b 23 (-(p : Int)) ha0 hb (by omega)
  have hhi := RationalScale.scaled_numerator_lt a.natAbs b 23 (-(p : Int)) hb (by omega)
  simp only [hP, hP', Nat.pow_zero, Nat.mul_one, show (23 : Nat)+1=24 by decide] at hlo hhi
  rw [smallRatio_round32_stable a r b D p false q.signbit hb hD hB hp ha hsign hlo hhi hclose]
  have hn : (Fl.roundRat a b false : FV .f32).isnan = false :=
    RationalRounding.roundRat_not_nan .f32 a b false hb
  rw [Fl.eq_key hn hn]
  exact decide_eq_true rfl

private theorem eqF32_trans (a b c : FV .f32) (hab : Fl.eq a b = true) (hbc : Fl.eq b c = true) :
    Fl.eq a c = true := by
  have notNaN (x y : FV .f32) (h : Fl.eq x y = true) : x.isnan = false ∧ y.isnan = false := by
    cases hx : x.isnan <;> cases hy : y.isnan <;>
      simp only [Fl.eq, hx, hy, Bool.not_true, Bool.not_false, Bool.true_and,
        Bool.false_and, Bool.and_false, Bool.false_eq_true] at h
    exact ⟨rfl, rfl⟩
  have ⟨ha, hb⟩ := notNaN a b hab
  have ⟨_, hc⟩ := notNaN b c hbc
  rw [Fl.eq_key ha hb, decide_eq_true_eq] at hab
  rw [Fl.eq_key hb hc, decide_eq_true_eq] at hbc
  rw [Fl.eq_key ha hc, decide_eq_true_eq]
  exact hab.trans hbc

open JuliaLean.Proofs.RemainingGaps in
set_option maxHeartbeats 4000000 in
private theorem smallRatio_match (a d an dn : I64) (z : F64) (k : Int)
    (ha : a.val.natAbs ≤ 2048) (hd : d.val ≠ 0) (hD : d.val.natAbs ≤ 2048)
    (hk : k ≠ 0) (han : an.val = a.val*k) (hdn : dn.val = d.val*k)
    (hf : z.isfinite = true)
    (he : 2^53*(z.toRat.1*dn.val - an.val*z.toRat.2).natAbs ≤ 17*an.val.natAbs*z.toRat.2) :
    Fl.eq (Fl.convert z : FV .f32)
      (Fl.convert (div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d))) = true := by
  let b := d.val.natAbs
  let N := if d.val < 0 then -a.val else a.val
  have hn : N.natAbs = a.val.natAbs := by
    unfold N
    split <;> simp only [Int.natAbs_neg]
  have H (r : F64) : (r.toRat.1*(b : Int) - N*r.toRat.2).natAbs =
      (r.toRat.1*d.val - a.val*r.toRat.2).natAbs := by
    by_cases neg : d.val < 0
    · change (r.toRat.1*(d.val.natAbs : Int) - (if d.val < 0 then -a.val else a.val)*r.toRat.2).natAbs = _
      rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt neg), if_pos neg, Int.mul_neg, Int.neg_mul,
        show -(r.toRat.1*d.val) - -(a.val*r.toRat.2) =
          -(r.toRat.1*d.val - a.val*r.toRat.2) by omega, Int.natAbs_neg]
    · change (r.toRat.1*(d.val.natAbs : Int) - (if d.val < 0 then -a.val else a.val)*r.toRat.2).natAbs = _
      rw [Int.ofNat_natAbs_of_nonneg (by omega), if_neg neg]
  have hb : 0 < b := by dsimp only [b]; omega
  have hred : z.toRat.1*dn.val - an.val*z.toRat.2 =
      (z.toRat.1*d.val - a.val*z.toRat.2)*k := by
    rw [han, hdn, Int.sub_mul]
    congr 1 <;> ac_rfl
  rw [hred, han, Int.natAbs_mul, Int.natAbs_mul] at he
  have he' : 2^53*(z.toRat.1*d.val - a.val*z.toRat.2).natAbs ≤ 17*a.val.natAbs*z.toRat.2 := by
    apply Nat.le_of_mul_le_mul_right (c := k.natAbs) _ (by omega)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using he
  have reduce (m n : Nat) (h : 2^53*m ≤ 17*n) : 2^37*m ≤ n := by
    have hh : 2^53*m = (2^37*m)*2^16 := by
      calc
        _ = (2^37*2^16)*m := by rw [← Nat.pow_add]
        _ = _ := by ac_rfl
    rw [hh] at h
    omega
  have hEz : 2^37*(z.toRat.1*(b : Int) - N*z.toRat.2).natAbs ≤ N.natAbs*z.toRat.2 := by
    rw [H, hn]
    apply reduce
    simpa only [Nat.mul_assoc] using he'
  have hz := smallRatio_narrow z N b hf (hn ▸ ha) hb hD hEz
  let q := div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d)
  obtain ⟨hqf, hqe⟩ := smallRatio_relativeError a d (by omega) hd (by omega)
  change 2^53*(q.toRat.1*d.val - a.val*q.toRat.2).natAbs ≤ a.val.natAbs*q.toRat.2 at hqe
  have hQ : 2^37*(q.toRat.1*(b : Int) - N*q.toRat.2).natAbs ≤ N.natAbs*q.toRat.2 := by
    rw [H, hn]
    exact reduce _ _ (by omega)
  have hq := smallRatio_narrow q N b hqf (hn ▸ ha) hb hD hQ
  let t : FV .f32 := Fl.roundRat N b false
  have ht : t.isnan = false := RationalRounding.roundRat_not_nan .f32 N b false hb
  have hqNaN := RationalRounding.convert_not_nan .f64 .f32 q (Fl.isnan_of_finite hqf)
  change Fl.eq (Fl.convert q : FV .f32) t = true at hq
  have hsym : Fl.eq t (Fl.convert q : FV .f32) = true := by
    let c : FV .f32 := Fl.convert q
    have he := Fl.eq_key (x := c) (y := t) hqNaN ht
    have hkey : c.key = t.key := of_decide_eq_true (he.symm.trans hq)
    exact (Fl.eq_key (x := t) (y := c) ht hqNaN).trans (decide_eq_true hkey.symm)
  exact eqF32_trans _ _ _ hz hsym

set_option maxHeartbeats 4000000 in
theorem startExactF32_proven : StartExactF32 := by
  intro a st n r ha hs hn h
  obtain hF | ⟨an, ad, sn, sd, d, am, sm, hA, hS, hca, _, had, hsd,
      hlcm, hremA, hremS, hdivA, hdivS, hg⟩ := startStepF32_cases a st n r h
  · exact startExactF32_scalar a st n r ha hs hn hF
  obtain ⟨haN, haD⟩ := ratSmallF32_bound a an ad hA
  obtain ⟨hsN, hsD⟩ := ratSmallF32_bound st sn sd hS
  obtain ⟨_, hd0, hd⟩ := smallRatio_commonDenominator ad sd d haD hsD had hsd hlcm
  obtain ⟨hdA, hk, haP, haB⟩ := smallRatio_scaledFields an ad d am haN had hd hd0 hremA hdivA
  obtain ⟨_, _, _, hsB⟩ := smallRatio_scaledFields sn sd d sm hsN hsd hd hd0 hremS hdivS
  let a' := JuliaLean.base.int.mulSame an am
  let s' := JuliaLean.base.int.mulSame sn sm
  have ha' : a'.val.natAbs ≤ 2^33 := haB
  have hs' : s'.val.natAbs ≤ 2^33 := hsB
  have hd' : d.val.natAbs ≤ 2^22 := hd
  change Fl.eq (Fl.convert (div_IEEEFloat (floatOfInt .f64 an) (floatOfInt .f64 ad))) a = true at hca
  have matchStart (z : F64) (hf : z.isfinite = true)
      (he : 2^53*(z.toRat.1*d.val - a'.val*z.toRat.2).natAbs ≤ 17*a'.val.natAbs*z.toRat.2) :
      Fl.eq (Fl.convert z : FV .f32) a = true :=
    eqF32_trans _ _ _ (smallRatio_match an ad a' d z am.val haN had haD hk haP hdA hf he) hca
  obtain h₁ | ⟨u, ref, v, href, hv, hV, hR, hU, hi⟩ := gridF32_recentered a' s' n d r hn ha' hs' hg
  · let z := div_IEEEFloat (floatOfInt .f64 a') (floatOfInt .f64 d)
    obtain ⟨hf, he⟩ := smallRatio_relativeError a' d (by omega) hd0 (by omega)
    change 2^53*(z.toRat.1*d.val - a'.val*z.toRat.2).natAbs ≤ a'.val.natAbs*z.toRat.2 at he
    have he' : 2^53*(z.toRat.1*d.val - a'.val*z.toRat.2).natAbs ≤ 17*a'.val.natAbs*z.toRat.2 := by
      rw [Nat.mul_assoc]
      omega
    exact startExactF32_ratioAtOne a' s' d n (Spec.i64 0) a r ha hn hd0
      (by omega) (by omega) (by omega) (matchStart z hf he') h₁
  · let z := add_IEEEFloat (div_IEEEFloat (floatOfInt .f64 ref) (floatOfInt .f64 d))
      (mul_IEEEFloat (floatOfInt .f64 u)
        (div_IEEEFloat (floatOfInt .f64 s') (floatOfInt .f64 d)))
    obtain ⟨hf, he⟩ := gridF32_evaluationError a' ref u s' d v hd0 hd' ha' hs' href hv hV hR hU
    exact ⟨Fl.convert z, hi, matchStart z hf he⟩

theorem startExactF32Reasonable_proven : StartExactF32Reasonable :=
  StartExactF32Reasonable_weaken startExactF32_proven

/-! ### Proof of `StartExactF16` and `StartExactF16Reasonable` -/

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps in
theorem indexCoreAtOffsetOne (T : FTy) (ref st : F64) (n : I64)
    (href : ref.isfinite = true) (hst : st.isfinite = true) :
    Spec.sameResult (indexCore T ⟨ref, st, n, Spec.i64 1⟩ (Spec.i64 1)) (Fl.convert ref) := by
  let zero : F64 := Fl.zero (false != st.signbit)
  have hfz : floatOfInt .f64 (JuliaLean.base.int.sub (Spec.i64 1) (Spec.i64 1)) =
      (Fl.zero false : F64) := by decide +kernel
  have hm : mul_IEEEFloat (Fl.zero false : F64) st = zero := by
    change JuliaLean.C.finishFloat (JuliaLean.C.floatMul (Fl.zero false : F64) st) = _
    rw [finishFloat_eq (T := .f64)]
    have hd : 0 < (Fl.zero false : F64).toRat.2 * st.toRat.2 :=
      Nat.mul_pos (by decide +kernel) (Fl.toRat_key JuliaLean.Promotion.good_double st hst).1
    simp only [JuliaLean.C.floatMul, DivisionZero.zero_not_nan .f64 false,
      DivisionZero.zero_not_inf .f64 false, Fl.isnan_of_finite hst, Fl.isinf_of_finite hst,
      Bool.false_eq_true, Bool.false_and, Bool.false_or, ite_false, DecodedPacking.zero_numerator,
      Int.zero_mul, Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_true]
    rfl
  have ha : add_IEEEFloat ref zero = Fl.roundRat ref.toRat.1 ref.toRat.2
      (ref.signbit && zero.signbit) := by
    change JuliaLean.C.finishFloat (JuliaLean.C.floatAdd ref zero) = _
    rw [finishFloat_eq (T := .f64)]
    simp only [JuliaLean.C.floatAdd, Fl.isnan_of_finite href, Fl.isinf_of_finite href,
      show zero.isnan = false from DivisionZero.zero_not_nan .f64 _,
      show zero.isinf = false from DivisionZero.zero_not_inf .f64 _,
      Bool.false_eq_true, ite_false, show zero.toRat.1 = 0 from DecodedPacking.zero_numerator _,
      Int.zero_mul, Int.add_zero]
    have hd (s : Bool) : 0 < (Fl.zero s : F64).toRat.2 := by
      cases s <;> decide +kernel
    exact RoundTrip.roundRat_common_factor _ _ _ _
      (Fl.toRat_key JuliaLean.Promotion.good_double ref href).1 (hd _)
  have hidx : indexCore T ⟨ref, st, n, Spec.i64 1⟩ (Spec.i64 1) =
      .ok (Fl.convert (add_IEEEFloat ref zero)) := by
    change (Except.ok (Fl.convert (add_IEEEFloat ref
      (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub (Spec.i64 1) (Spec.i64 1))) st))) :
      JlX (FV T)) = _
    rw [hfz, hm]
  rw [hidx, Spec.sameResult_ok, ha]
  by_cases hr : ref.toRat.1 = 0
  · have hd : ref.toRat.2 ≠ 0 :=
      Nat.ne_of_gt (Fl.toRat_key JuliaLean.Promotion.good_double ref href).1
    have hz (s : Bool) : (Fl.roundRat ref.toRat.1 ref.toRat.2 s : F64) = Fl.zero s := by
      rw [Fl.roundRat, if_neg (by simpa only [beq_iff_eq] using hd)]
      simp only [hr, beq_self_eq_true, ite_true]
    have hre := (hz ref.signbit).symm.trans (RoundTrip.roundRat_toRat .f64 ref href)
    simp only [hz]
    generalize (ref.signbit && zero.signbit) = s
    rw [← hre]
    generalize ref.signbit = t
    cases T <;> cases s <;> cases t <;> decide +kernel
  · have he (s : Bool) : (Fl.roundRat ref.toRat.1 ref.toRat.2 s : F64) = ref := by
      calc
        _ = Fl.roundRat ref.toRat.1 ref.toRat.2 ref.signbit := by
          simp only [Fl.roundRat, beq_iff_eq, hr, ite_false]
        _ = ref := RoundTrip.roundRat_toRat .f64 ref href
    rw [he]
    have hnan := RationalRounding.convert_not_nan .f64 (match T with
      | .f16 => .f16 | .f32 => .f32 | .f64 => .f64) ref (Fl.isnan_of_finite href)
    have hnT : (Fl.convert ref : FV T).isnan = false := by
      cases T <;> exact hnan
    change Fl.eq (Fl.convert ref : FV T) (Fl.convert ref : FV T) = true
    simp [Fl.eq, hnT]

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps in
theorem f16WidenNarrow (x : FV .f16) (hx : x.isfinite = true) :
    (Fl.convert (Fl.convert x : F64) : FV .f16) = x := by
  let y : F64 := Fl.convert x
  have hw := Fl.convert_widen_key JuliaLean.Promotion.good_half JuliaLean.Promotion.good_double
    (by decide) (by decide) (by decide) x
  have hy : y.isfinite = true := hw.2.2.1.trans hx
  have hdy := (Fl.toRat_key JuliaLean.Promotion.good_double y hy).1
  have hdx := (Fl.toRat_key JuliaLean.Promotion.good_half x hx).1
  have hdx' : (x.toRat.2 : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hdx)
  have hdy' : (y.toRat.2 : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hdy)
  have hx0 : (x.toRat.2 == 0) ≠ true := fun h => Nat.ne_of_gt hdx (eq_of_beq h)
  have hy0 : (y.toRat.2 == 0) ≠ true := fun h => Nat.ne_of_gt hdy (eq_of_beq h)
  have hc : y.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (y.toRat.2 : Int) := (hw.2.2.2.2 hx).2
  have hconv₁ : y = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
    change Fl.convert x = _
    simp only [Fl.convert, show (FTy.f64.fmt == FTy.f16.fmt) = false by decide,
      Fl.isnan_of_finite hx, Fl.isinf_of_finite hx, Bool.false_eq_true, ite_false]
  have hconv₂ : (Fl.convert y : FV .f16) = Fl.roundRat y.toRat.1 y.toRat.2 y.signbit := by
    simp only [Fl.convert, show (FTy.f16.fmt == FTy.f64.fmt) = false by decide,
      Fl.isnan_of_finite hy, Fl.isinf_of_finite hy, Bool.false_eq_true, ite_false]
  change (Fl.convert y : FV .f16) = x
  rw [hconv₂]
  by_cases hz : x.toRat.1 = 0
  · have hn : y.toRat.1 = 0 := by
      rw [hz, Int.zero_mul] at hc
      exact (Int.mul_eq_zero.mp hc).resolve_right hdx'
    have hyz : y = Fl.zero x.signbit := by
      rw [hconv₁, Fl.roundRat, if_neg hx0]
      simp only [hz, beq_self_eq_true, ite_true]
    have hs : y.signbit = x.signbit := by rw [hyz]; exact DivisionZero.zero_sign .f64 _
    rw [hs, Fl.roundRat, if_neg hy0]
    simp only [hn, beq_self_eq_true, ite_true]
    have he : (Fl.roundRat x.toRat.1 x.toRat.2 x.signbit : FV .f16) = x :=
      RoundTrip.roundRat_toRat .f16 x hx
    rw [Fl.roundRat, if_neg hx0] at he
    simpa only [hz, beq_self_eq_true, ite_true] using he
  · have hn : y.toRat.1 ≠ 0 := by
      intro he
      rw [he, Int.zero_mul] at hc
      exact hz ((Int.mul_eq_zero.mp hc.symm).resolve_right hdy')
    have hs : (Fl.roundRat y.toRat.1 y.toRat.2 y.signbit : FV .f16) =
        Fl.roundRat y.toRat.1 y.toRat.2 x.signbit := by
      simp only [Fl.roundRat, beq_iff_eq, hn, ite_false]
    calc
      _ = Fl.roundRat y.toRat.1 y.toRat.2 x.signbit := hs
      _ = (Fl.roundRat (y.toRat.1 * (x.toRat.2 : Int)) (y.toRat.2 * x.toRat.2)
          x.signbit : FV .f16) :=
        (RoundTrip.roundRat_common_factor y.toRat.1 y.toRat.2 x.toRat.2 _ hdy hdx).symm
      _ = (Fl.roundRat (x.toRat.1 * (y.toRat.2 : Int)) (x.toRat.2 * y.toRat.2)
          x.signbit : FV .f16) := by rw [hc, Nat.mul_comm]
      _ = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit :=
        RoundTrip.roundRat_common_factor x.toRat.1 x.toRat.2 y.toRat.2 _ hdx hdy
      _ = x := RoundTrip.roundRat_toRat .f16 x hx

theorem startExactF16_scalar (a st : FV .f16) (n : I64) (r : SmallRange .f16)
    (ha : a.isfinite = true) (hst : st.isfinite = true) (hn : 1 ≤ n.val)
    (hr : hpFloat .f16 (.inl a) (.inl st) (Spec.i64 0) n (Spec.i64 1) = .ok r) :
    Spec.sameResult (get .f16 r (Spec.i64 1)) a := by
  let a' : F64 := Fl.convert a
  let st' : F64 := Fl.convert st
  change make .f16 a' st' n (Spec.i64 1) = .ok r at hr
  have he : r = ⟨a', st', n, Spec.i64 1⟩ := by
    unfold make at hr
    split at hr
    · cases hr
    · split at hr
      · exact (Except.ok.inj hr).symm
      · cases hr
  have hf (x : FV .f16) (hx : x.isfinite = true) : (Fl.convert x : F64).isfinite = true :=
    (Fl.convert_widen_key JuliaLean.Promotion.good_half JuliaLean.Promotion.good_double
      (by decide) (by decide) (by decide) x).2.2.1.trans hx
  rw [he, ← f16WidenNarrow a ha]
  exact getAtReference .f16 a' st' n hn (hf a ha) (hf st hst)

theorem startStepF16_cases (a st : FV .f16) (n : I64) (r : SmallRange .f16)
    (h : startStep .f16 a st n = .ok r) :
    hpFloat .f16 (.inl a) (.inl st) (Spec.i64 0) n (Spec.i64 1) = .ok r ∨
      ∃ an ad sn sd d am sm : I64,
        ratSmall .f16 a = .ok (an, ad) ∧ ratSmall .f16 st = .ok (sn, sd) ∧
        eq_IEEEFloat (Fl.convert (div_IEEEFloat (floatOfInt .f64 an) (floatOfInt .f64 ad))) a = true ∧
        eq_IEEEFloat (Fl.convert (div_IEEEFloat (floatOfInt .f64 sn) (floatOfInt .f64 sd))) st = true ∧
        ad.val ≠ 0 ∧ sd.val ≠ 0 ∧ lcmUncheckedI64 ad sd = .ok d ∧
        d.val.tmod ad.val = 0 ∧ d.val.tmod sd.val = 0 ∧
        JuliaLean.base.int.divSame d ad = .ok am ∧ JuliaLean.base.int.divSame d sd = .ok sm ∧
        grid .f16 (JuliaLean.base.int.mulSame an am) (JuliaLean.base.int.mulSame sn sm) n d = .ok r := by
  unfold startStep at h
  rcases startBindOk _ _ _ h with ⟨⟨an, ad⟩, ha, h⟩
  rcases startBindOk _ _ _ h with ⟨⟨sn, sd⟩, hs, h⟩
  dsimp only at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true] at hg
    rcases startBindOk _ _ _ h with ⟨d, hd, h⟩
    try dsimp only at h
    simp only [reduceCtorEq, ite_true, ite_false] at h
    split at h
    · rcases startBindOk _ _ _ h with ⟨ra, hra, h⟩
      try dsimp only at h
      split at h
      · rename_i hra0
        rcases startBindOk _ _ _ h with ⟨rs, hrs, h⟩
        try dsimp only at h
        split at h
        · rename_i hrs0
          rcases startBindOk _ _ _ h with ⟨qa, hqa, h⟩
          rcases startBindOk _ _ _ h with ⟨qs, hqs, h⟩
          have neZero (x : I64)
              (hx : (!JuliaLean.base.int.eqSame x (Spec.i64 0)) = true) : x.val ≠ 0 := by
            intro h0
            have he : x = Spec.i64 0 := Subtype.ext (h0.trans Spec.i64_zero.symm)
            rw [he] at hx
            revert hx
            decide
          have remZero (x z : I64)
              (hz : JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.int.remSame d x) = .ok z)
              (h0 : JuliaLean.base.int.eqSame z (Spec.i64 0) = true) : d.val.tmod x.val = 0 := by
            rw [JuliaLean.Proofs.base.int.remSame_eq] at hz
            split at hz
            · cases hz
            · have hzz := startLiftOk _ _ hz
              rw [← Except.ok.inj hzz] at h0
              have hm := JuliaLean.Proofs.base.int.tmod_between d.val x.val
              have hd := d.property
              have hrng : IntTy.i64.min ≤ d.val.tmod x.val ∧ d.val.tmod x.val ≤ IntTy.i64.max := by
                have he : IntTy.i64.min ≤ 0 ∧ 0 ≤ IntTy.i64.max := by decide
                by_cases h : 0 ≤ d.val
                · have hh := hm.1 h
                  omega
                · have hh := hm.2 (by omega)
                  omega
              change JuliaLean.base.int.eq_int _ _ = true at h0
              rw [JuliaLean.Proofs.base.int.eq_int_eq, decide_eq_true_eq, Spec.i64_zero] at h0
              change wrapInt .i64 (d.val.tmod x.val) = 0 at h0
              rwa [wrapInt_of_inRange .i64 _ hrng] at h0
          exact Or.inr ⟨an, ad, sn, sd, d, qa, qs, ha, hs, hg.1.2, hg.2,
            neZero ad hg.1.1.1, neZero sd hg.1.1.2, hd, remZero ad ra hra hra0,
            remZero sd rs hrs hrs0, startLiftOk _ _ hqa, startLiftOk _ _ hqs, h⟩
        · exact Or.inl h
      · exact Or.inl h
    · exact Or.inl h
  · exact Or.inl h

open JuliaLean.Proofs.RemainingGaps in
theorem startExactF16_ratioAtOne (an sn d n nb : I64) (a : FV .f16) (r : SmallRange .f16)
    (ha : a.isfinite = true) (hn : 1 ≤ n.val) (hd : d.val ≠ 0)
    (hA : an.val.natAbs ≤ 2^53) (hS : sn.val.natAbs ≤ 2^53) (hD : d.val.natAbs ≤ 2^53)
    (hc : eq_IEEEFloat (Fl.convert (div_IEEEFloat (floatOfInt .f64 an) (floatOfInt .f64 d))) a = true)
    (hr : hpRatio .f16 (an, d) (sn, d) nb n (Spec.i64 1) = .ok r) :
    Spec.sameResult (get .f16 r (Spec.i64 1)) a := by
  let ref := div_IEEEFloat (floatOfInt .f64 an) (floatOfInt .f64 d)
  let st := div_IEEEFloat (floatOfInt .f64 sn) (floatOfInt .f64 d)
  let b : FV .f16 := Fl.convert ref
  change make .f16 ref st n (Spec.i64 1) = .ok r at hr
  have he : r = ⟨ref, st, n, Spec.i64 1⟩ := by
    unfold make at hr
    split at hr
    · cases hr
    · split at hr
      · exact (Except.ok.inj hr).symm
      · cases hr
  have hf := smallRatio_finite an d hA hd hD
  rw [he]
  obtain ⟨value, hv, hval⟩ := getAtReference .f16 ref st n hn hf (smallRatio_finite sn d hS hd hD)
  refine ⟨value, hv, ?_⟩
  change Fl.eq value b = true at hval
  change Fl.eq b a = true at hc
  change Fl.eq value a = true
  have hb : b.isnan = false := RationalRounding.convert_not_nan .f64 .f16 ref (Fl.isnan_of_finite hf)
  have hvalue : value.isnan = false := by
    cases h : value.isnan
    · rfl
    · simp [Fl.eq, h] at hval
  have han := Fl.isnan_of_finite ha
  rw [Fl.eq_key hvalue hb, decide_eq_true_eq] at hval
  rw [Fl.eq_key hb han, decide_eq_true_eq] at hc
  rw [Fl.eq_key hvalue han, decide_eq_true_eq]
  exact hval.trans hc

open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps in
set_option maxRecDepth 4096 in
private theorem truncRatSmallBoundF16 (y : FV .f16) (f : I64)
    (hb : le_IEEEFloat (abs_IEEEFloat y) (floatOfInt .f16 (Spec.i64 2048)) = true)
    (hf : round_ToZero .i64 y = .ok f) : f.val.natAbs ≤ 2048 := by
  rw [TruncProofs.round_ToZero_eq] at hf
  split at hf
  · rename_i hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨hyf, hyr⟩ := hy
    have he := Except.ok.inj hf
    have hfv : f.val = y.truncVal := by
      rw [← he]
      exact wrapInt_of_inRange .i64 _ hyr
    let m := abs_IEEEFloat y
    let u := floatOfInt .f16 (Spec.i64 2048)
    have hm : m.isfinite = true := RemainderSigned.abs_finite .f16 y hyf
    have hu : u.isnan = false := by decide +kernel
    have huk : u.key = 2048 * (FTy.f16.fmt.den : Int) := by decide +kernel
    have hk : m.key = (y.key.natAbs : Int) := by
      have hfields := RemainderSigned.abs_fields .f16 y hyf
      change m.expField = y.expField ∧ m.frac = y.frac ∧ m.signbit = false at hfields
      rw [EpsilonProofs.key_fields m, EpsilonProofs.key_fields y,
        hfields.1, hfields.2.1, hfields.2.2]
      generalize ((y.frac + if y.expField = 0 then 0 else 2 ^ FTy.f16.fmt.sb) *
        2 ^ (y.expField - 1) : Nat) = q
      cases y.signbit <;> simp only [Bool.false_eq_true, ite_true, ite_false,
        Int.natAbs_neg, Int.natAbs_natCast]
    change le_IEEEFloat m u = true at hb
    rw [le_IEEEFloat_key m u (Fl.isnan_of_finite hm) hu, decide_eq_true_eq, hk, huk] at hb
    have hden : 0 < FTy.f16.fmt.den := FTy.f16.fmt.den_pos
    have hB : y.key.natAbs ≤ 2048 * FTy.f16.fmt.den := Int.ofNat_le.mp hb
    have hky := (Fl.toRat_key JuliaLean.Promotion.good_half y hyf).2
    change y.toRat.1 * (FTy.f16.fmt.den : Int) = y.key * y.toRat.2 at hky
    have hv : y.toRat.1.natAbs * FTy.f16.fmt.den = y.key.natAbs * y.toRat.2 := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hky
    rw [hfv, Fl.truncVal, Int.natAbs_tdiv, Int.natAbs_natCast]
    apply Nat.div_le_of_le_mul
    refine Nat.le_of_mul_le_mul_right (c := FTy.f16.fmt.den) ?_ hden
    rw [hv]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right y.toRat.2 hB
  · cases hf

private def ratSmallF16Ops : RatOps (FV .f16) I64 where
  float := fvArithmetic .f16
  integer := jintOps .i64
  bound := floatOfInt .f16 (Spec.i64 2048)
  convertBound := fun _ => Spec.i64 2048
  truncInt := fun y => JuliaLean.base.twiceprecision.liftJl (round_ToZero .i64 y)
  ofInt := floatOfInt .f16

open JuliaLean.Proofs.base.int in
set_option maxHeartbeats 3000000 in
private theorem ratSmallF16_loopBound (fuel : Nat) (x y : FV .f16)
    (a b c d n outD : I64) (ha : a.val.natAbs ≤ 2048) (hb : b.val.natAbs ≤ 2048)
    (hc : c.val.natAbs ≤ 2048) (hd : d.val.natAbs ≤ 2048)
    (h : JuliaLean.base.twiceprecision.ratLoop fuel ratSmallF16Ops x y a b c d = .ok (n, outD)) :
    n.val.natAbs ≤ 2048 ∧ outD.val.natAbs ≤ 2048 := by
  induction fuel generalizing y a b c d with
  | zero => cases h
  | succ k ih =>
    unfold JuliaLean.base.twiceprecision.ratLoop at h
    split at h
    · cases h
      exact ⟨ha, hb⟩
    · rename_i hy
      have hY : le_IEEEFloat (abs_IEEEFloat y) (floatOfInt .f16 (Spec.i64 2048)) = true := by
        change ¬ (!le_IEEEFloat (abs_IEEEFloat y) (floatOfInt .f16 (Spec.i64 2048))) = true at hy
        cases he : le_IEEEFloat (abs_IEEEFloat y) (floatOfInt .f16 (Spec.i64 2048)) <;> simp_all
      rcases startBindOk _ _ _ h with ⟨f, hf, h⟩
      have hF := truncRatSmallBoundF16 y f hY (startLiftOk _ _ hf)
      dsimp only at h
      split at h
      · cases h
        exact ⟨ha, hb⟩
      · rename_i hbnd
        let a' := ratSmallF16Ops.integer.add (ratSmallF16Ops.integer.mul f a) c
        let b' := ratSmallF16Ops.integer.add (ratSmallF16Ops.integer.mul f b) d
        let A := JuliaLean.base.int.abs a'
        let B := JuliaLean.base.int.abs b'
        change ¬ (!JuliaLean.base.int.leSame
          (JuliaLean.base.int.remT .i64 (JuliaLean.base.int.jmax A B)) (Spec.i64 2048)) = true at hbnd
        have hh : JuliaLean.base.int.leSame
            (JuliaLean.base.int.remT .i64 (JuliaLean.base.int.jmax A B)) (Spec.i64 2048) = true := by
          cases he : JuliaLean.base.int.leSame
            (JuliaLean.base.int.remT .i64 (JuliaLean.base.int.jmax A B)) (Spec.i64 2048) <;> simp_all
        rw [Spec.leI64, decide_eq_true_eq, remT_val] at hh
        have hw : wrapInt .i64 (JuliaLean.base.int.jmax A B).val =
            (JuliaLean.base.int.jmax A B).val :=
          wrapInt_val (t := .i64) (JuliaLean.base.int.jmax A B)
        rw [hw, jmax_val] at hh
        have hA : A.val = (a'.val.natAbs : Int) := ratSmallF32_update f a c hF ha hc
        have hB : B.val = (b'.val.natAbs : Int) := ratSmallF32_update f b d hF hb hd
        have hh' : a'.val.natAbs ≤ 2048 ∧ b'.val.natAbs ≤ 2048 := by
          change max A.val B.val ≤ (2048 : Int) at hh
          rw [hA, hB] at hh
          omega
        split at h
        · cases h
          exact hh'
        · exact ih _ a' b' a b hh'.1 hh'.2 ha hb h

theorem ratSmallF16_bound (x : FV .f16) (n d : I64)
    (h : ratSmall .f16 x = .ok (n, d)) : n.val.natAbs ≤ 2048 ∧ d.val.natAbs ≤ 2048 :=
  ratSmallF16_loopBound 100 x x (Spec.i64 1) (Spec.i64 0) (Spec.i64 0) (Spec.i64 1) n d
    (by decide) (by decide) (by decide) (by decide) h

private theorem gridF16_cases (a s n d : I64) (r : SmallRange .f16)
    (h : grid .f16 a s n d = .ok r) :
    hpRatio .f16 (a, d) (s, d) (Spec.i64 0) n (Spec.i64 1) = .ok r ∨
    ∃ j : I64, s.val ≠ 0 ∧
      roundIntF64 (add_IEEEFloat (div_IEEEFloat
        (floatOfInt .f64 (JuliaLean.base.int.neg a)) (floatOfInt .f64 s)) (one_float .f64)) = .ok j ∧
      let o := clampI64 j (Spec.i64 1) n
      let t := JuliaLean.base.int.sub o (Spec.i64 1)
      let ref := JuliaLean.base.int.add a (JuliaLean.base.int.mulSame t s)
      hpRatio .f16 (ref, d) (s, d) (nbits .f16 n o) n o = .ok r := by
  unfold grid Dispatch.floatrange at h
  dsimp only [id] at h
  split at h
  · exact Or.inl h
  · rename_i hc
    obtain ⟨j, hj, hr⟩ := startBindOk _ _ _ h
    have hs : s.val ≠ 0 := by
      intro hz
      apply hc
      have he : JuliaLean.base.int.eqSame s (Spec.i64 0) = true := by
        rw [JuliaLean.Proofs.base.int.eqSame_eq, Spec.i64_zero, decide_eq_true_eq]
        exact hz
      change (_ || JuliaLean.base.int.eqSame s (Spec.i64 0)) = true
      rw [he, Bool.or_true]
    exact Or.inr ⟨j, hs, hj, hr⟩

private theorem getF16_rationalIndex (a s n d i nb : I64) (r : SmallRange .f16)
    (hn : 1 ≤ n.val)
    (h : hpRatio .f16 (a, d) (s, d) nb n i = .ok r) :
    get .f16 r (Spec.i64 1) =
      .ok (Fl.convert (add_IEEEFloat (div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d))
        (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub (Spec.i64 1) i))
          (div_IEEEFloat (floatOfInt .f64 s) (floatOfInt .f64 d))))) := by
  let x := div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d)
  let y := div_IEEEFloat (floatOfInt .f64 s) (floatOfInt .f64 d)
  change make .f16 x y n i = .ok r at h
  have hr : r = ⟨x, y, n, i⟩ := by
    unfold make at h
    split at h
    · cases h
    · split at h
      · exact (Except.ok.inj h).symm
      · cases h
  rw [hr]
  have h11 : JuliaLean.base.int.leSame (Spec.i64 1) (Spec.i64 1) = true := by decide
  have h1n : JuliaLean.base.int.leSame (Spec.i64 1) n = true := by
    rw [Spec.leI64, Spec.i64_one, decide_eq_true_eq]
    exact hn
  simp only [get, h11, h1n, Bool.true_and, ite_true]
  rfl

private theorem gridF16_recentered (a s n d : I64) (r : SmallRange .f16)
    (hn : 1 ≤ n.val) (ha : a.val.natAbs ≤ 2^33) (hs : s.val.natAbs ≤ 2^33)
    (h : grid .f16 a s n d = .ok r) :
    hpRatio .f16 (a, d) (s, d) (Spec.i64 0) n (Spec.i64 1) = .ok r ∨
    ∃ (u ref : I64) (v : Int),
      ref.val = a.val - v ∧ v = u.val * s.val ∧
      v.natAbs ≤ 4*a.val.natAbs ∧ ref.val.natAbs ≤ 3*a.val.natAbs ∧
      u.val.natAbs ≤ 4*a.val.natAbs ∧
      get .f16 r (Spec.i64 1) =
        .ok (Fl.convert (add_IEEEFloat (div_IEEEFloat (floatOfInt .f64 ref) (floatOfInt .f64 d))
          (mul_IEEEFloat (floatOfInt .f64 u)
            (div_IEEEFloat (floatOfInt .f64 s) (floatOfInt .f64 d))))) := by
  obtain hc | ⟨j, hs0, hj, hr⟩ := gridF16_cases a s n d r h
  · exact Or.inl hc
  let o := clampI64 j (Spec.i64 1) n
  let u := JuliaLean.base.int.sub (Spec.i64 1) o
  let t := JuliaLean.base.int.sub o (Spec.i64 1)
  let ref := JuliaLean.base.int.add a (JuliaLean.base.int.mulSame t s)
  let v := u.val*s.val
  have ho : 1 ≤ o.val := (gridClamp_index j n hn).1
  obtain ⟨hm, hR⟩ := gridOffset_clamped a s j n hn hs0 (gridOffset_rounding a s j ha hs hs0 hj)
  change ((o.val-1)*s.val).natAbs ≤ 4*a.val.natAbs at hm
  change ((o.val-1)*s.val + a.val).natAbs ≤ 3*a.val.natAbs at hR
  obtain ⟨_, hu, href⟩ := gridIndexArithmetic a s o ho ha (by omega)
  change u.val = 1-o.val at hu
  change ref.val = a.val + (o.val-1)*s.val at href
  have hv : v = -((o.val-1)*s.val) := by
    dsimp only [v]
    rw [hu, ← Int.neg_mul, Int.neg_sub]
  have hvm : v.natAbs ≤ 4*a.val.natAbs := by rwa [hv, Int.natAbs_neg]
  refine Or.inr ⟨u, ref, v, ?_, rfl, hvm, ?_, ?_, getF16_rationalIndex ref s n d o _ r hn hr⟩
  · rw [href, hv, Int.sub_neg]
  · rwa [href, Int.add_comm]
  · have h₁ : 1 ≤ s.val.natAbs := by omega
    have h₂ : u.val.natAbs ≤ u.val.natAbs * s.val.natAbs := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left u.val.natAbs h₁
    change (u.val*s.val).natAbs ≤ _ at hvm
    rw [Int.natAbs_mul] at hvm
    exact Nat.le_trans h₂ hvm

open JuliaLean.Proofs.RemainingGaps in
private theorem smallRatio_scaledError16 (a d p n' d' : Nat)
    (hD : d ≤ 2048) (hd' : 0 < d')
    (hhi : a*2^p < d*2^11)
    (hclose : 2^37*(n'*d - a*d') ≤ a*d' ∧ 2^37*(a*d' - n'*d) ≤ a*d') :
    4*((n'*2^p)*d - (a*2^p)*d') < d' ∧
      4*((a*2^p)*d' - (n'*2^p)*d) < d' := by
  have hbound : a*2^p < 2^22 := by
    exact Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul_right (2^11) hD)
  have hnear (x : Nat) (h : 2^37*x ≤ a*d') : 4*(x*2^p) < d' := by
    have h₁ := Nat.mul_le_mul_right (2^p) h
    have h₂ := Nat.mul_lt_mul_of_pos_right hbound hd'
    have h₃ : 2^37*(x*2^p) ≤ (a*2^p)*d' := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h₁
    have h₄ : 2^37*(x*2^p) < 2^22*d' := Nat.lt_of_le_of_lt h₃ h₂
    rw [show (2^37 : Nat) = 2^22*(2^13*4) by decide, Nat.mul_assoc] at h₄
    have h₅ := Nat.lt_of_mul_lt_mul_left h₄
    omega
  constructor
  · simpa only [Nat.sub_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hnear _ hclose.1
  · simpa only [Nat.sub_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hnear _ hclose.2

open JuliaLean.Proofs.RemainingGaps in
private theorem smallRatio_relativeStable16 (a d p n' d' : Nat)
    (ha : 0 < a) (hA : a ≤ 2048) (hd : 0 < d) (hd' : 0 < d')
    (hlo : d*2^10 ≤ a*2^p)
    (hclose : 4*((n'*2^p)*d - (a*2^p)*d') < d' ∧
      4*((a*2^p)*d' - (n'*2^p)*d) < d') :
    Fl.roundQuotient (n'*2^p) d' = Fl.roundQuotient (a*2^p) d := by
  let n := a * 2^p
  let q := Fl.roundQuotient n d
  let q' := Fl.roundQuotient (n'*2^p) d'
  have hq : 2^10 ≤ q := RationalScale.roundQuotient_ge_of_le n d (2^10) hd hlo
  have ⟨hloq, hhiq⟩ := RationalRounding.roundQuotient_half_error n d hd
  change 2*n ≤ (2*q + 1)*d at hloq
  change 2*q*d ≤ 2*n + d at hhiq
  have hgapU : 2*n + 1 ≤ (2*q + 1)*d := by
    have ht := smallRatio_midpoint_separation a d p q ha (by omega)
    rw [Nat.mul_comm d] at ht
    omega
  have hgapL : 2*q*d + 1 ≤ 2*n + d := by
    by_cases hqmin : q = 2^10
    · rw [hqmin]
      have hnd : 2^10 * d ≤ n := by simpa only [Nat.mul_comm] using hlo
      omega
    · have hpre : 2*(q - 1) + 1 + 1 = 2*q := by omega
      have ht := smallRatio_midpoint_separation a d p (q - 1) ha (by omega)
      rw [Nat.mul_comm d] at ht
      have hc := congrArg (fun t => t*d) hpre
      rw [Nat.add_mul, Nat.one_mul] at hc
      omega
  have hu := Nat.mul_le_mul_right d' hgapU
  have hl := Nat.mul_le_mul_right d' hgapL
  dsimp only [n] at hu hl
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hu hl hclose
  have hu' : 2 * (n' * (2 ^ p * d)) < 2 * (q * (d * d')) + d * d' := by omega
  have hl' : 2 * (q * (d * d')) < 2 * (n' * (2 ^ p * d)) + d * d' := by omega
  have hu'' : (2 * (n' * 2 ^ p)) * d < (2 * q * d' + d') * d := by
    rw [Nat.add_mul]
    have hL : (2 * (n' * 2 ^ p)) * d = 2 * (n' * (2 ^ p * d)) := by ac_rfl
    have hR1 : (2 * q * d') * d = 2 * (q * (d * d')) := by ac_rfl
    have hR2 : d' * d = d * d' := Nat.mul_comm d' d
    rw [hL, hR1, hR2]
    exact hu'
  have hl'' : (2 * q * d') * d < (2 * (n' * 2 ^ p) + d') * d := by
    rw [Nat.add_mul]
    have hL : (2 * q * d') * d = 2 * (q * (d * d')) := by ac_rfl
    have hR1 : (2 * (n' * 2 ^ p)) * d = 2 * (n' * (2 ^ p * d)) := by ac_rfl
    have hR2 : d' * d = d * d' := Nat.mul_comm d' d
    rw [hL, hR1, hR2]
    exact hl'
  have H₁ := Nat.lt_of_mul_lt_mul_right hu''
  have H₂ := Nat.lt_of_mul_lt_mul_right hl''
  have J := RationalRounding.roundQuotient_half_error (n'*2^p) d' hd'
  change 2*(n'*2^p) ≤ (2*q' + 1)*d' ∧ 2*q'*d' ≤ 2*(n'*2^p) + d' at J
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at H₁ H₂ J
  have H₁' : 2 * ((q : Int) * d' - (n'*2^p : Nat)) < d' := by omega
  have H₂' : 2 * (((n'*2^p : Nat) : Int) - (q : Int) * d') < d' := by omega
  have J₁ : 2 * ((q' : Int) * d' - (n'*2^p : Nat)) ≤ d' := by omega
  have J₂ : 2 * (((n'*2^p : Nat) : Int) - (q' : Int) * d') ≤ d' := by omega
  exact Int.ofNat_inj.mp (NearestInteger.integer_unique_of_half_error _ _ _ _
    (Int.natCast_pos.mpr hd') J₁ J₂ H₁' H₂')

open JuliaLean.Proofs.RemainingGaps in
private theorem round16_scaled (n : Int) (d p : Nat) (s : Bool)
    (hd : 0 < d) (hp : p ≤ 24)
    (hlo : d*2^10 ≤ n.natAbs*2^p) (hhi : n.natAbs*2^p < d*2^11) :
    (Fl.roundRat n d s : FV .f16) =
      Fl.packRounded (decide (n < 0)) (Fl.roundQuotient (n.natAbs*2^p) d) (-(p : Int)) := by
  have hn : n ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero, Nat.zero_mul] at hlo
    exact Nat.not_le_of_gt (Nat.mul_pos hd (by decide)) hlo
  have hh₁ : (-(p : Int)).toNat = 0 := by omega
  have hh₂ : (-(-(p : Int))).toNat = p := by simp
  have he₁ := RoundTrip.exponent_ge_of_scaled n.natAbs d 10 (-(p : Int)) hd (by
    simpa only [hh₁, hh₂, Nat.pow_zero, Nat.mul_one] using hlo)
  have he₂ : Fl.floorLog2Rat n.natAbs d < (11 : Int) - p := by
    apply Classical.byContradiction
    intro hc
    have hh := RationalScale.scaled_numerator_ge n.natAbs d 11 (-(p : Int)) (by omega) hd (by omega)
    simp only [hh₁, hh₂, Nat.pow_zero, Nat.mul_one] at hh
    omega
  have he : Fl.floorLog2Rat n.natAbs d = 10 - (p : Int) := by omega
  have hs : FTy.f16.fmt.sb = 10 := rfl
  have hb : FTy.f16.fmt.bias = 15 := rfl
  have hm : FTy.f16.fmt.emax = 31 := rfl
  simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, hn, ite_false, he, hs, hb, hm]
  change (if 10 - (p : Int) ≥ 16 then _ else if 10 - (p : Int) < -26 then _ else _) = _
  rw [if_neg (by omega : ¬ 10 - (p : Int) ≥ 16),
    if_neg (by omega : ¬ 10 - (p : Int) < -26),
    show max (10 - (p : Int) - (↑(10 : Nat))) (1 - (↑(15 : Nat) : Int) - ↑(10 : Nat)) =
      -(p : Int) by rw [Int.max_def]; split <;> omega]
  cases p with
  | zero => simp
  | succ p => simp only [show ¬ 0 ≤ -(↑(p+1) : Int) by omega, ite_false, Int.neg_neg, Int.toNat_natCast]

open JuliaLean.Proofs.RemainingGaps in
set_option maxRecDepth 8192 in
private theorem smallRatio_round16_stable (x y : Int) (d d' p : Nat) (s t : Bool)
    (hd : 0 < d) (hd' : 0 < d') (hD : d ≤ 2048) (hp : p < 24)
    (hA : x.natAbs ≤ 2048) (hs : decide (y < 0) = decide (x < 0))
    (hlo : d*2^10 ≤ x.natAbs*2^p) (hhi : x.natAbs*2^p < d*2^11)
    (hclose : 2^37*(y.natAbs*d - x.natAbs*d') ≤ x.natAbs*d' ∧
      2^37*(x.natAbs*d' - y.natAbs*d) ≤ x.natAbs*d') :
    (Fl.roundRat y d' t : FV .f16) = Fl.roundRat x d s := by
  let a := x.natAbs
  let b := y.natAbs
  let A := a*2^p
  let B := b*2^p
  have hA0 : 0 < a := by
    by_cases h : a = 0
    · have H : d*2^10 ≤ a*2^p := hlo
      rw [h, Nat.zero_mul] at H
      have ht := Nat.mul_pos hd (by decide : 0 < (2^10 : Nat))
      omega
    · omega
  obtain ⟨hU, hL⟩ := smallRatio_scaledError16 a d p b d' hD hd' hhi hclose
  change 4*(B*d - A*d') < d' at hU
  change 4*(A*d' - B*d) < d' at hL
  change d*2^10 ≤ A at hlo
  have hhi' : B < d'*2^11 := by
    apply Classical.byContradiction
    intro h
    have h₁ := Nat.mul_le_mul_right d (Nat.le_of_not_gt h)
    have h₂ := Nat.mul_le_mul_right d' (show A+1 ≤ d*2^11 from hhi)
    rw [Nat.add_mul, Nat.one_mul] at h₂
    rw [show d'*2^11*d = d*2^11*d' by ac_rfl] at h₁
    omega
  rw [round16_scaled x d p s hd (by omega) hlo hhi]
  by_cases hB : d'*2^10 ≤ B
  · rw [round16_scaled y d' p t hd' (by omega) hB hhi', hs]
    exact congrArg (fun q => Fl.packRounded (decide (x < 0)) q (-(p : Int)))
      (smallRatio_relativeStable16 a d p b d' hA0 hA hd hd' hlo ⟨hU, hL⟩)
  have hAeq : A = d*2^10 := by
    by_cases h : A = d*2^10
    · exact h
    · have hh : d*2^10 < A := Nat.lt_of_le_of_ne hlo (fun h' => h h'.symm)
      have hsuc : d*2^10+1 ≤ A := Nat.succ_le_of_lt hh
      have h₂ := Nat.mul_le_mul_right d' hsuc
      rw [Nat.add_mul, Nat.one_mul] at h₂
      have h₁ := Nat.mul_le_mul_right d (Nat.le_of_lt (Nat.lt_of_not_ge hB))
      rw [show d'*2^10*d = d*2^10*d' by ac_rfl] at h₁
      omega
  have hgap : 4*(d'*2^10 - B) < d' := by
    rw [hAeq, show d*2^10*d' = d'*2^10*d by ac_rfl, ← Nat.sub_mul, ← Nat.mul_assoc] at hL
    have hm := Nat.mul_le_mul_left (4*(d'*2^10 - B)) (show 1 ≤ d by omega)
    rw [Nat.mul_one] at hm
    exact Nat.lt_of_le_of_lt hm hL
  have hl₂ : d'*2^10 ≤ b*2^(p+1) := by
    rw [show 2^(p+1) = (2^p : Nat)*2 from Nat.pow_succ 2 p, ← Nat.mul_assoc]
    change d'*2^10 ≤ B*2
    have hm : d' ≤ d'*2^10 := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left d' (by decide : 1 ≤ (2^10 : Nat))
    generalize d'*2^10 = m at hm hgap ⊢
    omega
  have hu₂ : b*2^(p+1) < d'*2^11 := by
    rw [show 2^(p+1) = (2^p : Nat)*2 from Nat.pow_succ 2 p, ← Nat.mul_assoc]
    change B*2 < d'*2^11
    have hh := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hB) (by decide : 0 < (2 : Nat))
    simpa only [Nat.mul_assoc, show (2^10 : Nat)*2 = 2^11 by decide] using hh
  have hq : Fl.roundQuotient (b*2^(p+1)) d' = 2^11 := by
    let N := b*2^(p+1)
    let c := Fl.roundQuotient N d'
    have he : N = 2*B := by dsimp only [N, B]; rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have h₁ : 2 * ((2^11 : Int) * d' - N) < (d' : Int) := by
      rw [he, Int.natCast_mul]
      omega
    have h₂ : 2 * (N - (2^11 : Int) * d') < (d' : Int) := by
      rw [he, Int.natCast_mul]
      omega
    obtain ⟨hlo', hhi'⟩ := RationalRounding.roundQuotient_half_error N d' hd'
    change 2*N ≤ (2*c + 1)*d' at hlo'
    change 2*c*d' ≤ 2*N + d' at hhi'
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hlo' hhi'
    have hh₁ : 2*((c : Int)*d' - N) ≤ d' := by omega
    have hh₂ : 2*((N : Int) - (c : Int)*d') ≤ d' := by omega
    exact Int.ofNat_inj.mp (NearestInteger.integer_unique_of_half_error _ _ _ _
      (Int.natCast_pos.mpr hd') hh₁ hh₂ h₁ h₂)
  rw [round16_scaled y d' (p+1) t hd' (by omega) hl₂ hu₂, hq, hs]
  change (Fl.packRounded (decide (x < 0)) (2^11) (-((p+1 : Nat) : Int)) : FV .f16) =
    Fl.packRounded (decide (x < 0)) (Fl.roundQuotient A d) (-(p : Int))
  rw [hAeq, Nat.mul_comm d, RationalRounding.roundQuotient_exact _ d hd]
  simp only [Fl.packRounded, show FTy.f16.fmt.sb = 10 by rfl,
    show (2^11 : Nat) / 2 = 2^10 by decide, show ¬ ((2^11 : Nat) == 0) = true by decide,
    show ¬ ((2^10 : Nat) == 0) = true by decide, ite_false,
    show (2^11 : Nat) ≥ 2^11 by decide, show ¬ (2^10 : Nat) ≥ 2^11 by decide, ite_true,
    show -((↑(p+1) : Int)) + 1 = -(p : Int) by omega]

open JuliaLean.Proofs.RemainingGaps in
private theorem smallRatio_round16_2048 (a r : Int) (D : Nat) (t : Bool)
    (hD : 0 < D) (hA : a.natAbs = 2048) (hsign : decide (r < 0) = decide (a < 0))
    (hclose : 2^37*(r.natAbs - 2048*D) ≤ 2048*D ∧ 2^37*(2048*D - r.natAbs) ≤ 2048*D) :
    (Fl.roundRat r D t : FV .f16) = Fl.roundRat a 1 false := by
  have haPack : (Fl.roundRat a 1 false : FV .f16) = Fl.packRounded (decide (a < 0)) 1024 1 := by
    have hcases : a = 2048 ∨ a = -2048 := by omega
    rcases hcases with rfl | rfl <;> decide +kernel
  have hU : 2*(r.natAbs - 2048*D) < D := by omega
  have hL : 2*(2048*D - r.natAbs) < D := by omega
  have hrpos : 0 < r.natAbs := by omega
  have hrnz : r ≠ 0 := by omega
  rw [haPack]
  by_cases hge : 2048 * D ≤ r.natAbs
  · have hlo : D * 2^11 ≤ r.natAbs := by omega
    have hhi : r.natAbs < D * 2^12 := by omega
    have he₁ : (11 : Int) ≤ Fl.floorLog2Rat r.natAbs D := by
      have h := RoundTrip.exponent_ge_of_scaled r.natAbs D 11 0 hD (by
        simpa only [Int.toNat_zero, Int.neg_zero, Nat.pow_zero, Nat.mul_one] using hlo)
      omega
    have he₂ : Fl.floorLog2Rat r.natAbs D < (12 : Int) :=
      RationalFinite.floorLog2Rat_lt_of_lt_pow r.natAbs D 12 hrpos hD hhi
    have he : Fl.floorLog2Rat r.natAbs D = 11 := by omega
    have hq : Fl.roundQuotient r.natAbs (D * 2) = 1024 := by
      let c := Fl.roundQuotient r.natAbs (D * 2)
      obtain ⟨hlo', hhi'⟩ := RationalRounding.roundQuotient_half_error r.natAbs (D * 2) (by omega)
      change 2*r.natAbs ≤ (2*c + 1)*(D * 2) at hlo'
      change 2*c*(D * 2) ≤ 2*r.natAbs + (D * 2) at hhi'
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hlo' hhi'
      have hh₁ : 2*((c : Int)*(D * 2 : Nat) - r.natAbs) ≤ (D * 2 : Nat) := by omega
      have hh₂ : 2*((r.natAbs : Int) - (c : Int)*(D * 2 : Nat)) ≤ (D * 2 : Nat) := by omega
      have h₁ : 2*((1024 : Int)*(D * 2 : Nat) - r.natAbs) < (D * 2 : Nat) := by omega
      have h₂ : 2*((r.natAbs : Int) - (1024 : Int)*(D * 2 : Nat)) < (D * 2 : Nat) := by omega
      exact Int.ofNat_inj.mp (NearestInteger.integer_unique_of_half_error _ _ _ _
        (by omega : (0 : Int) < (D * 2 : Nat)) hh₁ hh₂ h₁ h₂)
    have hs : FTy.f16.fmt.sb = 10 := rfl
    have hb : FTy.f16.fmt.bias = 15 := rfl
    have hm : FTy.f16.fmt.emax = 31 := rfl
    simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hD, hrnz, ite_false, he, hs, hb, hm]
    change (if (11 : Int) ≥ 16 then _ else if (11 : Int) < -26 then _ else _) = _
    rw [if_neg (by decide : ¬ (11 : Int) ≥ 16), if_neg (by decide : ¬ (11 : Int) < -26),
      show max ((11 : Int) - (↑(10 : Nat))) (1 - (↑(15 : Nat) : Int) - ↑(10 : Nat)) = 1 by decide]
    simp only [show (0 : Int) ≤ 1 by decide, ite_true, show (1 : Int).toNat = 1 by rfl,
      Nat.pow_one, hq, hsign]
  · have hlo : D * 2^10 ≤ r.natAbs * 2^0 := by simp only [Nat.pow_zero, Nat.mul_one]; omega
    have hhi : r.natAbs * 2^0 < D * 2^11 := by simp only [Nat.pow_zero, Nat.mul_one]; omega
    rw [round16_scaled r D 0 t hD (by decide) hlo hhi]
    have hq : Fl.roundQuotient (r.natAbs * 2^0) D = 2048 := by
      simp only [Nat.pow_zero, Nat.mul_one]
      let c := Fl.roundQuotient r.natAbs D
      obtain ⟨hlo', hhi'⟩ := RationalRounding.roundQuotient_half_error r.natAbs D hD
      change 2*r.natAbs ≤ (2*c + 1)*D at hlo'
      change 2*c*D ≤ 2*r.natAbs + D at hhi'
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hlo' hhi'
      have hh₁ : 2*((c : Int)*D - r.natAbs) ≤ D := by omega
      have hh₂ : 2*((r.natAbs : Int) - (c : Int)*D) ≤ D := by omega
      have h₁ : 2*((2048 : Int)*D - r.natAbs) < D := by omega
      have h₂ : 2*((r.natAbs : Int) - (2048 : Int)*D) < D := by omega
      exact Int.ofNat_inj.mp (NearestInteger.integer_unique_of_half_error _ _ _ _
        (Int.natCast_pos.mpr hD) hh₁ hh₂ h₁ h₂)
    rw [hq, hsign]
    cases decide (a < 0) <;> decide +kernel

open JuliaLean.Proofs.RemainingGaps in
set_option maxRecDepth 4096 in
private theorem smallRatio_narrow16 (q : F64) (a : Int) (b : Nat)
    (hf : q.isfinite = true) (ha : a.natAbs ≤ 2048) (hb : 0 < b) (hB : b ≤ 2048)
    (he : 2^37*(q.toRat.1*(b : Int) - a*q.toRat.2).natAbs ≤ a.natAbs*q.toRat.2) :
    Fl.eq (Fl.convert q : FV .f16) (Fl.roundRat a b false) = true := by
  let r := q.toRat.1
  let D := q.toRat.2
  have hD := finite_denominator_positive q hf
  have hconv : (Fl.convert q : FV .f16) = Fl.roundRat r D q.signbit := by
    simp only [Fl.convert, show (FTy.f16.fmt == FTy.f64.fmt) = false by decide,
      Fl.isnan_of_finite hf, Fl.isinf_of_finite hf, Bool.false_eq_true, ite_false, r, D]
  rw [hconv]
  by_cases hz : a = 0
  · change 2^37*(r*(b : Int) - a*D).natAbs ≤ a.natAbs*D at he
    rw [hz, Int.zero_mul, Int.sub_zero, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_zero, Nat.zero_mul] at he
    have hr : r = 0 := by
      by_cases hr : r = 0
      · exact hr
      · have hh := Nat.mul_pos (by decide : 0 < (2^37 : Nat))
          (Nat.mul_pos (show 0 < r.natAbs by omega) hb)
        omega
    rw [hr, hz]
    have hDb : D ≠ 0 := by omega
    simp only [Fl.roundRat, beq_iff_eq, hDb, Nat.ne_of_gt hb, ite_false, ite_true]
    cases q.signbit <;> decide +kernel
  have ha0 : 0 < a.natAbs := by omega
  let E := (r*(b : Int) - a*D).natAbs
  change 2^37*E ≤ a.natAbs*D at he
  have hE : E < a.natAbs*D := by
    have h := Nat.mul_pos ha0 hD
    change 0 < a.natAbs*D at h
    omega
  have hb' : (0 : Int) < b := Int.natCast_pos.mpr hb
  have hd' : (0 : Int) < D := Int.natCast_pos.mpr hD
  have hsign : decide (r < 0) = decide (a < 0) := by
    have hE' := Int.ofNat_lt.mpr hE
    change (E : Int) < (a.natAbs*D : Nat) at hE'
    rw [Int.natCast_mul] at hE'
    by_cases hs : a < 0 <;> by_cases hr : r < 0
    · simp only [hs, hr, decide_true]
    · have h₁ := Int.mul_nonneg (show 0 ≤ r by omega) (Int.le_of_lt hb')
      have h₂ := Int.mul_neg_of_neg_of_pos hs hd'
      have h₃ : 0 ≤ r*(b : Int) - a*D := by omega
      rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hs)] at hE'
      have h₄ := Int.ofNat_natAbs_of_nonneg h₃
      change (E : Int) = _ at h₄
      rw [h₄, Int.neg_mul] at hE'
      omega
    · have h₁ := Int.mul_nonneg (show 0 ≤ a by omega) (Int.le_of_lt hd')
      have h₂ := Int.mul_neg_of_neg_of_pos hr hb'
      have h₃ : r*(b : Int) - a*D ≤ 0 := by omega
      rw [Int.ofNat_natAbs_of_nonneg (show 0 ≤ a by omega)] at hE'
      have h₄ := Int.ofNat_natAbs_of_nonpos h₃
      change (E : Int) = _ at h₄
      rw [h₄, Int.neg_sub] at hE'
      omega
    · simp only [hs, hr, decide_false]
  have hU := Int.natAbs_add_le (r*(b : Int) - a*D) (a*D)
  rw [Int.sub_add_cancel] at hU
  have hL := Int.natAbs_sub_le (r*(b : Int)) (r*(b : Int) - a*D)
  rw [Int.sub_sub_self] at hL
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hU hL
  have hclose : 2^37*(r.natAbs*b - a.natAbs*D) ≤ a.natAbs*D ∧
      2^37*(a.natAbs*D - r.natAbs*b) ≤ a.natAbs*D := by
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) he,
      Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) he⟩
  let e := Fl.floorLog2Rat a.natAbs b
  have hl : -11 ≤ e := by
    have hh := Nat.mul_le_mul_right (2^11) (show 1 ≤ a.natAbs by omega)
    exact RoundTrip.exponent_ge_of_scaled a.natAbs b 0 (-11) hb (by
      simpa only [show (-11 : Int).toNat = 0 from rfl, show (-(-11 : Int)).toNat = 11 from rfl,
        Nat.pow_zero, Nat.mul_one] using
        (Nat.le_trans hB (by simpa only [Nat.one_mul] using hh) : b ≤ a.natAbs*2^11))
  have hu : e ≤ 11 := by
    have h := RationalScale.floorLog2Rat_le a.natAbs b
    have hh := (Nat.log2_lt (by omega : a.natAbs ≠ 0)).mpr (by omega : a.natAbs < 2^12)
    omega
  have hn : (Fl.roundRat a b false : FV .f16).isnan = false :=
    RationalRounding.roundRat_not_nan .f16 a b false hb
  by_cases he11 : e = 11
  · have hge := RationalScale.scaled_numerator_ge a.natAbs b 11 0 ha0 hb (by omega)
    simp only [Int.toNat_zero, Int.neg_zero, Nat.pow_zero, Nat.mul_one] at hge
    have hA2048 : a.natAbs = 2048 := by omega
    have hb1 : b = 1 := by omega
    subst hb1
    simp only [hA2048, Nat.mul_one] at hclose
    rw [smallRatio_round16_2048 a r D q.signbit hD hA2048 hsign hclose]
    rw [Fl.eq_key hn hn]
    exact decide_eq_true rfl
  · let p := (10 - e).toNat
    have hpV : (p : Int) = 10 - e := by dsimp only [p]; omega
    have hp : p < 24 := by omega
    have hP : (-(p : Int)).toNat = 0 := by omega
    have hP' : (-(-(p : Int))).toNat = p := by simp
    have hlo := RationalScale.scaled_numerator_ge a.natAbs b 10 (-(p : Int)) ha0 hb (by omega)
    have hhi := RationalScale.scaled_numerator_lt a.natAbs b 10 (-(p : Int)) hb (by omega)
    simp only [hP, hP', Nat.pow_zero, Nat.mul_one, show (10 : Nat)+1=11 by decide] at hlo hhi
    rw [smallRatio_round16_stable a r b D p false q.signbit hb hD hB hp ha hsign hlo hhi hclose]
    rw [Fl.eq_key hn hn]
    exact decide_eq_true rfl

private theorem eqF16_trans (a b c : FV .f16) (hab : Fl.eq a b = true) (hbc : Fl.eq b c = true) :
    Fl.eq a c = true := by
  have notNaN (x y : FV .f16) (h : Fl.eq x y = true) : x.isnan = false ∧ y.isnan = false := by
    cases hx : x.isnan <;> cases hy : y.isnan <;>
      simp only [Fl.eq, hx, hy, Bool.not_true, Bool.not_false, Bool.true_and,
        Bool.false_and, Bool.and_false, Bool.false_eq_true] at h
    exact ⟨rfl, rfl⟩
  have ⟨ha, hb⟩ := notNaN a b hab
  have ⟨_, hc⟩ := notNaN b c hbc
  rw [Fl.eq_key ha hb, decide_eq_true_eq] at hab
  rw [Fl.eq_key hb hc, decide_eq_true_eq] at hbc
  rw [Fl.eq_key ha hc, decide_eq_true_eq]
  exact hab.trans hbc

open JuliaLean.Proofs.RemainingGaps in
set_option maxHeartbeats 4000000 in
private theorem smallRatio_match16 (a d an dn : I64) (z : F64) (k : Int)
    (ha : a.val.natAbs ≤ 2048) (hd : d.val ≠ 0) (hD : d.val.natAbs ≤ 2048)
    (hk : k ≠ 0) (han : an.val = a.val*k) (hdn : dn.val = d.val*k)
    (hf : z.isfinite = true)
    (he : 2^53*(z.toRat.1*dn.val - an.val*z.toRat.2).natAbs ≤ 17*an.val.natAbs*z.toRat.2) :
    Fl.eq (Fl.convert z : FV .f16)
      (Fl.convert (div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d))) = true := by
  let b := d.val.natAbs
  let N := if d.val < 0 then -a.val else a.val
  have hn : N.natAbs = a.val.natAbs := by
    unfold N
    split <;> simp only [Int.natAbs_neg]
  have H (r : F64) : (r.toRat.1*(b : Int) - N*r.toRat.2).natAbs =
      (r.toRat.1*d.val - a.val*r.toRat.2).natAbs := by
    by_cases neg : d.val < 0
    · change (r.toRat.1*(d.val.natAbs : Int) - (if d.val < 0 then -a.val else a.val)*r.toRat.2).natAbs = _
      rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt neg), if_pos neg, Int.mul_neg, Int.neg_mul,
        show -(r.toRat.1*d.val) - -(a.val*r.toRat.2) =
          -(r.toRat.1*d.val - a.val*r.toRat.2) by omega, Int.natAbs_neg]
    · change (r.toRat.1*(d.val.natAbs : Int) - (if d.val < 0 then -a.val else a.val)*r.toRat.2).natAbs = _
      rw [Int.ofNat_natAbs_of_nonneg (by omega), if_neg neg]
  have hb : 0 < b := by dsimp only [b]; omega
  have hred : z.toRat.1*dn.val - an.val*z.toRat.2 =
      (z.toRat.1*d.val - a.val*z.toRat.2)*k := by
    rw [han, hdn, Int.sub_mul]
    congr 1 <;> ac_rfl
  rw [hred, han, Int.natAbs_mul, Int.natAbs_mul] at he
  have he' : 2^53*(z.toRat.1*d.val - a.val*z.toRat.2).natAbs ≤ 17*a.val.natAbs*z.toRat.2 := by
    apply Nat.le_of_mul_le_mul_right (c := k.natAbs) _ (by omega)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using he
  have reduce (m n : Nat) (h : 2^53*m ≤ 17*n) : 2^37*m ≤ n := by
    have hh : 2^53*m = (2^37*m)*2^16 := by
      calc
        _ = (2^37*2^16)*m := by rw [← Nat.pow_add]
        _ = _ := by ac_rfl
    rw [hh] at h
    omega
  have hEz : 2^37*(z.toRat.1*(b : Int) - N*z.toRat.2).natAbs ≤ N.natAbs*z.toRat.2 := by
    rw [H, hn]
    apply reduce
    simpa only [Nat.mul_assoc] using he'
  have hz := smallRatio_narrow16 z N b hf (hn ▸ ha) hb hD hEz
  let q := div_IEEEFloat (floatOfInt .f64 a) (floatOfInt .f64 d)
  obtain ⟨hqf, hqe⟩ := smallRatio_relativeError a d (by omega) hd (by omega)
  change 2^53*(q.toRat.1*d.val - a.val*q.toRat.2).natAbs ≤ a.val.natAbs*q.toRat.2 at hqe
  have hQ : 2^37*(q.toRat.1*(b : Int) - N*q.toRat.2).natAbs ≤ N.natAbs*q.toRat.2 := by
    rw [H, hn]
    exact reduce _ _ (by omega)
  have hq := smallRatio_narrow16 q N b hqf (hn ▸ ha) hb hD hQ
  let t : FV .f16 := Fl.roundRat N b false
  have ht : t.isnan = false := RationalRounding.roundRat_not_nan .f16 N b false hb
  have hqNaN := RationalRounding.convert_not_nan .f64 .f16 q (Fl.isnan_of_finite hqf)
  change Fl.eq (Fl.convert q : FV .f16) t = true at hq
  have hsym : Fl.eq t (Fl.convert q : FV .f16) = true := by
    let c : FV .f16 := Fl.convert q
    have he := Fl.eq_key (x := c) (y := t) hqNaN ht
    have hkey : c.key = t.key := of_decide_eq_true (he.symm.trans hq)
    exact (Fl.eq_key (x := t) (y := c) ht hqNaN).trans (decide_eq_true hkey.symm)
  exact eqF16_trans _ _ _ hz hsym

set_option maxHeartbeats 4000000 in
theorem startExactF16_proven : StartExactF16 := by
  intro a st n r ha hs hn h
  obtain hF | ⟨an, ad, sn, sd, d, am, sm, hA, hS, hca, _, had, hsd,
      hlcm, hremA, hremS, hdivA, hdivS, hg⟩ := startStepF16_cases a st n r h
  · exact startExactF16_scalar a st n r ha hs hn hF
  obtain ⟨haN, haD⟩ := ratSmallF16_bound a an ad hA
  obtain ⟨hsN, hsD⟩ := ratSmallF16_bound st sn sd hS
  obtain ⟨_, hd0, hd⟩ := smallRatio_commonDenominator ad sd d haD hsD had hsd hlcm
  obtain ⟨hdA, hk, haP, haB⟩ := smallRatio_scaledFields an ad d am haN had hd hd0 hremA hdivA
  obtain ⟨_, _, _, hsB⟩ := smallRatio_scaledFields sn sd d sm hsN hsd hd hd0 hremS hdivS
  let a' := JuliaLean.base.int.mulSame an am
  let s' := JuliaLean.base.int.mulSame sn sm
  have ha' : a'.val.natAbs ≤ 2^33 := haB
  have hs' : s'.val.natAbs ≤ 2^33 := hsB
  have hd' : d.val.natAbs ≤ 2^22 := hd
  change Fl.eq (Fl.convert (div_IEEEFloat (floatOfInt .f64 an) (floatOfInt .f64 ad))) a = true at hca
  have matchStart (z : F64) (hf : z.isfinite = true)
      (he : 2^53*(z.toRat.1*d.val - a'.val*z.toRat.2).natAbs ≤ 17*a'.val.natAbs*z.toRat.2) :
      Fl.eq (Fl.convert z : FV .f16) a = true :=
    eqF16_trans _ _ _ (smallRatio_match16 an ad a' d z am.val haN had haD hk haP hdA hf he) hca
  obtain h₁ | ⟨u, ref, v, href, hv, hV, hR, hU, hi⟩ := gridF16_recentered a' s' n d r hn ha' hs' hg
  · let z := div_IEEEFloat (floatOfInt .f64 a') (floatOfInt .f64 d)
    obtain ⟨hf, he⟩ := smallRatio_relativeError a' d (by omega) hd0 (by omega)
    change 2^53*(z.toRat.1*d.val - a'.val*z.toRat.2).natAbs ≤ a'.val.natAbs*z.toRat.2 at he
    have he' : 2^53*(z.toRat.1*d.val - a'.val*z.toRat.2).natAbs ≤ 17*a'.val.natAbs*z.toRat.2 := by
      rw [Nat.mul_assoc]
      omega
    exact startExactF16_ratioAtOne a' s' d n (Spec.i64 0) a r ha hn hd0
      (by omega) (by omega) (by omega) (matchStart z hf he') h₁
  · let z := add_IEEEFloat (div_IEEEFloat (floatOfInt .f64 ref) (floatOfInt .f64 d))
      (mul_IEEEFloat (floatOfInt .f64 u)
        (div_IEEEFloat (floatOfInt .f64 s') (floatOfInt .f64 d)))
    obtain ⟨hf, he⟩ := gridF32_evaluationError a' ref u s' d v hd0 hd' ha' hs' href hv hV hR hU
    exact ⟨Fl.convert z, hi, matchStart z hf he⟩

theorem startExactF16Reasonable_proven : StartExactF16Reasonable :=
  StartExactF16Reasonable_weaken startExactF16_proven

/-- Mathematical specification of the rational grid constructor. This is the
strict correctly-rounded candidate; no undocumented error allowance is inserted.
The no-overflow condition states that the exact endpoint numerators remain Int64.
-/
def RationalGridRounded (T : FTy) : Prop :=
  ∀ (a s n d i : I64) (r : SmallRange T),
    0 < d.val → 0 ≤ n.val → Spec.validIndex n i →
    (∀ j : Int, 1 ≤ j → j ≤ n.val →
      IntTy.i64.min ≤ a.val + (j - 1) * s.val ∧
      a.val + (j - 1) * s.val ≤ IntTy.i64.max) →
    grid T a s n d = .ok r →
    Spec.sameResult (get T r i)
      (Spec.round T (Spec.rationalGrid a.val s.val d.val.toNat i.val))

def RationalGridRoundedF16 : Prop := RationalGridRounded .f16

def RationalGridRoundedF32 : Prop := RationalGridRounded .f32

/-- Bounds checks are required to reject every integer outside the index interval. -/
def RejectsOutside : Prop :=
  ∀ T (r : SmallRange T) i,
    (i.val < 1 ∨ r.len.val < i.val) →
    get T r i = .error (.jl .boundsError)

theorem rejectsOutside : RejectsOutside := by
  intro T r i h
  have bad : ¬ (1 ≤ i.val ∧ i.val ≤ r.len.val) := by omega
  simp [get, Spec.leI64, Spec.i64_one, bad]

/-- `RejectsOutside` restricted to reasonable stored fields and indices. -/
def RejectsOutsideReasonable : Prop :=
  ∀ (T : FTy) (r : SmallRange T) (i : I64),
    JuliaLean.Reasonable.ReasonableFl r.ref →
    JuliaLean.Reasonable.ReasonableFl r.step →
    JuliaLean.Reasonable.ReasonableJInt r.len →
    JuliaLean.Reasonable.ReasonableJInt r.offset →
    JuliaLean.Reasonable.ReasonableJInt i →
    (i.val < 1 ∨ r.len.val < i.val) →
    get T r i = .error (.jl .boundsError)

theorem RejectsOutsideReasonable_weaken : RejectsOutside → RejectsOutsideReasonable := by
  intro h T r i _ _ _ _ _ hi
  exact h T r i hi

theorem rejectsOutsideReasonable : RejectsOutsideReasonable :=
  RejectsOutsideReasonable_weaken rejectsOutside

def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-small-constructor-length", juliaFile := "base/range.jl",
    juliaFns := ["StepRangeLen{Float16,Float64,Float64}", "StepRangeLen{Float32,Float64,Float64}"],
    statement := "Successful Float16/Float32 range construction preserves the requested Int64 length.",
    source := "base/range.jl:511-522; constructor length contract", status := .proven,
    prop := ``ConstructorLength, thm := some ``constructorLength },
  { id := "gaps-small-rejects-outside", juliaFile := "base/range.jl",
    juliaFns := ["getindex(::StepRangeLen, ::Int64)"],
    statement := "Every Int64 index below 1 or above the range length returns BoundsError.",
    source := "base/range.jl:952-956; indexing bounds contract", status := .proven,
    prop := ``RejectsOutside, thm := some ``rejectsOutside,
    rprop := some ``RejectsOutsideReasonable,
    rweaken := some ``RejectsOutsideReasonable_weaken,
    rstatus := .proven, rthm := some ``rejectsOutsideReasonable },
  { id := "gaps-small-start-exact-f16", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range_start_step_length(::Float16,::Float16,::Int64)"],
    statement := "Successful nonempty finite Float16 start/step ranges recover the supplied start.",
    source := "base/range.jl:515-522; base/twiceprecision.jl:450-466", status := .proven,
    prop := ``StartExactF16, thm := some ``startExactF16_proven,
    rprop := some ``StartExactF16Reasonable, rweaken := some ``StartExactF16Reasonable_weaken,
    rstatus := .proven, rthm := some ``startExactF16Reasonable_proven,
    notes := "Proved across scalar fallback, offset-1 rational range, and recentered Float64 grid, including the exact boundary ratio 2048/1 (e=11) and either sign of the rational denominator." },
  { id := "gaps-small-start-exact-f32", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range_start_step_length(::Float32,::Float32,::Int64)"],
    statement := "Successful nonempty finite Float32 start/step ranges recover the supplied start.",
    source := "base/range.jl:515-522; base/twiceprecision.jl:450-466", status := .proven,
    prop := ``StartExactF32, thm := some ``startExactF32_proven,
    rprop := some ``StartExactF32Reasonable, rweaken := some ``StartExactF32Reasonable_weaken,
    rstatus := .proven, rthm := some ``startExactF32Reasonable_proven }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.IEEE
