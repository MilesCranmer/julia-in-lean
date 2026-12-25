import JuliaLean.Proofs.base.rational.DivgcdEffectsProofs
import JuliaLean.Proofs.base.rational.ConversionTiers
import JuliaLean.Proofs.base.rational.NativeOutcomeProofs
import JuliaLean.Proofs.base.rational.RemainingPart2
import JuliaLean.Proofs.base.rational.FloatComparisonModelGap
import JuliaLean.Proofs.base.rational.ComplexIntegerDivisionPart2
import JuliaLean.Proofs.base.rational.ParseEffectsProof
import JuliaLean.Proofs.base.rational.ArithmeticExactProof
import JuliaLean.Proofs.base.rational.ArithmeticModelGap
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.rational
open JuliaLean.Registry
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational JuliaLean.Reasonable

private def tierFloat {F : Type} : Layer4.FloatParameters F → F → Prop
  | .ieee _ _, x => ReasonableFl x

namespace Layer4

def fromFloatRepresentableReasonable : Prop :=
  ∀ {T F : Type} (i : IntegerParameters T) (f : FloatParameters F)
    (showF : F → String) (x : F) (q : Rational T),
    tierFloat f x → ReasonableInt (rn i q) → ReasonableInt (rd i q) →
    f.isnan x = false ∧ f.isinf x = false →
    Represents i q (f.ratio x).1 (f.ratio x).2 →
    exactFromFloat i f showF x = some (.ok q)

theorem fromFloatRepresentableReasonable_weaken :
    from_float_representable → fromFloatRepresentableReasonable :=
  fun h _ _ i f showF x q _ _ _ hx hq => h i f showF x q hx hq

def rationalizeToleranceReasonable : Prop :=
  ∀ {T F Tol : Type} (i : IntegerParameters T)
    (f : FloatParameters F) (tf : FloatParameters Tol)
    (showTol : Tol → String) (x : F) (tol : Tol),
    tierFloat f x → tierFloat tf tol →
    f.isnan x = false ∧ f.isinf x = false →
    0 ≤ (tf.ratio tol).1 ∧ 0 < (tf.ratio tol).2 →
    (i.ops.isUnsignedOrBool = true → f.negative x = false) →
    ∃ q, approx i f tf showTol x tol = some (.ok q) ∧
      Canonical i q ∧ Within i f tf q x tol

theorem rationalizeToleranceReasonable_weaken :
    rationalize_tolerance → rationalizeToleranceReasonable :=
  fun h _ _ _ i f tf showTol x tol _ _ hx ht hu => h i f tf showTol x tol hx ht hu

attribute [local instance] instDecidableEqExceptTJlErrorOption

set_option maxRecDepth 10000 in
private theorem tierApproxSound {T F : Type} (ops : RatIntOps T)
    (gtF : F → F → Bool) (subF addF mulF cldF : F → F → F)
    (divremF : F → F → F × F) (convertTF : F → Jl T)
    (leTwo : F → Bool) (gtHalf : T → F → Bool)
    (exactDivide : T → T → Jl (Rational T)) (fuel : Nat)
    (s : GenericRatState T F) (result : Jl (Rational T))
    (h : genericRationalizeSteps ops gtF subF addF mulF cldF divremF convertTF
      leTwo gtHalf exactDivide fuel s = some result) :
    genericRationalizeWhile ops gtF subF addF mulF cldF divremF convertTF
      leTwo gtHalf exactDivide s = some result := by
  induction fuel generalizing s with
  | zero => cases h
  | succ fuel ih =>
    rw [genericRationalizeWhile.eq_1]
    cases hgt : gtF s.r s.nt <;>
      simp only [genericRationalizeSteps, hgt, Bool.false_eq_true, if_false, if_true] at h ⊢
    · exact h
    · cases hc : genericConvergentStep ops convertTF s.a s.p s.q s.pp s.qq with
      | error e => simpa only [hc] using h
      | ok pair =>
        rcases pair with ⟨np, nq⟩
        simp only [hc] at h ⊢
        exact ih _ h

set_option maxRecDepth 10000 in
private theorem tierApprox128 (neg : Bool) :
    approx (.bits .i8) (.ieee .f64 dummyIEEEPair) (.ieee .f64 dummyIEEEPair) reprStr
      (Fl.ofInt (if neg then -128 else 128)) (JuliaLean.base.float.zero_float .f64) =
      some (.ok (⟨JInt.lit .i8 (if neg then -127 else 127), JInt.lit .i8 1⟩ : Rat .i8)) := by
  cases neg <;> dsimp [approx, rationalizeAbstractFloatSource, ExceptT.bind,
    ExceptT.bindCont, ExceptT.mk, ExceptT.pure] <;>
    apply tierApproxSound (fuel := 100) <;> decide +kernel

set_option maxRecDepth 10000 in
theorem fromFloatRepresentableReasonable_refuted : ¬ fromFloatRepresentableReasonable := by
  intro h
  let f := FloatParameters.ieee .f64 dummyIEEEPair
  let x : JuliaLean.base.float.FV .f64 := Fl.ofInt (-128)
  let q : Rat .i8 := ⟨JInt.lit .i8 (-128), JInt.lit .i8 1⟩
  have hbad := h (.bits .i8) f reprStr x q
    (show ReasonableFl x by decide) (by decide) (by decide) (by decide)
    ⟨⟨by decide, by decide⟩, by decide, fun _ => by decide, fun hd => absurd hd (by decide)⟩
  have hne : exactFromFloat (.bits .i8) f reprStr x ≠ some (.ok q) := by
    dsimp only [exactFromFloat, rationalOfFloatSource, FloatParameters.zero]
    rw [show approx (.bits .i8) f f reprStr x (JuliaLean.base.float.zero_float .f64) = _
      from tierApprox128 true]
    decide +kernel
  exact hne hbad

set_option maxRecDepth 10000 in
theorem rationalizeToleranceReasonable_refuted : ¬ rationalizeToleranceReasonable := by
  intro h
  let f := FloatParameters.ieee .f64 dummyIEEEPair
  let x : JuliaLean.base.float.FV .f64 := Fl.ofInt 128
  let tol := JuliaLean.base.float.zero_float .f64
  obtain ⟨q, hq, _, hb⟩ := h (.bits .i8) f f reprStr x tol
    (show ReasonableFl x by decide) (show ReasonableFl tol by decide)
    (by decide) (by decide) (by intro hu; cases hu)
  rw [show approx (.bits .i8) f f reprStr x tol = _
    from tierApprox128 false] at hq
  injection hq with hok
  injection hok with heq
  subst heq
  unfold Within at hb
  revert hb
  decide +kernel

end Layer4

namespace Layer5
open Layer4

def rationalInputToleranceReasonable : Prop :=
  ∀ (t s : IntTy) {W : Type} (wide : Widening s .i64 W)
    (o : JuliaLean.base.math.IEEEOps .f32 × JuliaLean.base.math.IEEEOps .f64)
    (showTol : JuliaLean.base.float.FV .f64 → String)
    (x : Rat s) (tol : JuliaLean.base.float.FV .f64) (hx : Normalized x),
    ReasonableJInt x.num → ReasonableJInt x.den → ReasonableFl tol →
    let i := IntegerParameters.bits t
    let f := FloatParameters.ieee .f64 o
    let run := toleranceRun t s wide o showTol x tol
    (t.signed = false → x.num.val < 0 → run = some (.error (.overflowError "cannot negate unsigned number"))) ∧
    ((t.signed = false → 0 ≤ x.num.val) →
      (FitsPair i x.num.val x.den.val → ∃ q, run = some (.ok q) ∧
        Normalized q ∧ q.num.val = x.num.val ∧ q.den.val = x.den.val) ∧
      (¬ FitsPair i x.num.val x.den.val →
        ((f.isnan tol = false ∧ f.isinf tol = false ∧
          JuliaLean.base.float.le_IEEEFloat (epsilonHalf f (abstractFloat (.bits s) x)) tol = true ∧
          JuliaLean.base.float.isfinite_IEEEFloat (abstractFloat (.bits s) x) = true) →
          ∃ q, run = some (.ok q) ∧ Canonical i q ∧ rd i q > 0 ∧
            (rn i q*x.den.val-x.num.val*rd i q).natAbs*(f.ratio tol).2 ≤
              (f.ratio tol).1.toNat*(rd i q).toNat*x.den.val.toNat) ∧
        ((JuliaLean.base.float.isfinite_IEEEFloat (abstractFloat (.bits s) x) = false ∨
          JuliaLean.base.float.le_IEEEFloat (epsilonHalf f (abstractFloat (.bits s) x)) tol = false) →
          ∃ message, run = some (.error (.inexactError message)))))

theorem rationalInputToleranceReasonable_weaken :
    rational_input_tolerance → rationalInputToleranceReasonable :=
  fun h t s _ wide o showTol x tol hx _ _ _ => h t s wide o showTol x tol hx

set_option maxRecDepth 10000 in
theorem rationalInputToleranceReasonable_refuted : ¬ rationalInputToleranceReasonable := by
  intro h
  let f := FloatParameters.ieee .f64 dummyIEEEPair
  let wide : Widening .i16 .i64 (JInt (IntTy.i32.promote .i128)) :=
    .same .i16 .i64 .i32 .i128 rfl rfl rfl
  let x : Rat .i16 := ⟨JInt.lit .i16 128, JInt.lit .i16 1⟩
  let tol := epsilonHalf f (abstractFloat (.bits .i16) x)
  have h1 := ((h .i8 .i16 wide dummyIEEEPair reprStr x tol ⟨by decide, by decide⟩
    (by decide) (by decide) (by decide +kernel)).2
    (fun hu => absurd hu (by decide))).2 (by unfold FitsPair IntegerParameters.fits x; decide)
  obtain ⟨q, hq, _, _, hb⟩ := h1.1 ⟨by decide, by decide, by decide, by decide⟩
  have hrun : toleranceRun .i8 .i16 wide dummyIEEEPair reprStr x tol =
      some (.ok (⟨JInt.lit .i8 127, JInt.lit .i8 1⟩ : Rat .i8)) := by
    dsimp [f, wide, x, tol, toleranceRun, rationalizeRatToleranceGeneric, convertRat, convertRatSource,
      ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure, Option.bind]
    dsimp [approx, rationalizeAbstractFloatSource, ExceptT.bind, ExceptT.bindCont,
      ExceptT.mk, ExceptT.pure]
    apply Layer4.tierApproxSound (fuel := 100)
    decide +kernel
  rw [hrun] at hq
  injection hq with hok
  injection hok with heq
  subst heq
  revert hb
  decide +kernel

def documentedInfiniteTruncationReasonable : Prop :=
  ∀ (t s : IntTy) (x : Rat s) (hx : Normalized x) (hinf : x.den.val = 0),
    ReasonableJInt x.num → ReasonableJInt x.den →
    ∀ copySign convertInf, IsInexact (integerRound t s copySign convertInf x .toZero)

theorem documentedInfiniteTruncationReasonable_weaken :
    documented_infinite_truncation → documentedInfiniteTruncationReasonable :=
  fun h t s x hx hinf _ _ => h t s x hx hinf

theorem documentedInfiniteTruncationReasonable_refuted :
    ¬ documentedInfiniteTruncationReasonable := by
  intro h
  let x : Rat .i64 := ⟨JInt.lit .i64 1, JInt.lit .i64 0⟩
  have hx : Normalized x := by unfold Normalized x; decide
  obtain ⟨_, hb⟩ := h .i64 .i64 x hx rfl (by decide) (by decide)
    (fun q _ => q) (fun _ => .error .divideError)
  have hrun : integerRound .i64 .i64 (fun q _ => q) (fun _ => .error .divideError)
      x .toZero = .error .divideError := rfl
  rw [hrun] at hb
  cases hb

end Layer5

def IntegerToleranceExtensionReasonable : Prop :=
  (∀ (α β : Type) (one : α → α) (unsafeCtor : α → α → β) (x : α),
    rationalizeIntegerGeneric (rationalFromIntegerGeneric unsafeCtor one) x () = unsafeCtor x (one x)) ∧
  ∀ (t : IntTy) (x tolerance : Int), ReasonableInt x → ReasonableInt tolerance → 0 ≤ tolerance →
    (∃ q, t.min ≤ q ∧ q ≤ t.max ∧ (x - q).natAbs ≤ tolerance.toNat) →
    ∃ r,
      rationalizeIntegerTypedSource (JInt t) (jintOps t)
        (fun m => decide (m < 0)) (fun m => decide (m < t.min))
        (fun m => decide (t.max < m)) (fun m => JInt.convert (t.name) t m) (fun _ => 1)
        x tolerance = .ok r ∧
      0 < r.den.val ∧
      (x * r.den.val - r.num.val).natAbs ≤ tolerance.toNat * r.den.val.natAbs

theorem integerToleranceExtensionReasonable_weaken :
    IntegerToleranceExtension → IntegerToleranceExtensionReasonable :=
  fun h => ⟨h.1, fun t x tol _ _ => h.2 t x tol⟩

theorem integerToleranceExtensionReasonable_refuted : ¬ IntegerToleranceExtensionReasonable := by
  intro h
  obtain ⟨r, hr, hd, _⟩ := h.2 .i8 128 1 (by decide) (by decide) (by decide)
    ⟨127, by decide, by decide, by decide⟩
  have actual : rationalizeIntegerTypedSource (JInt .i8) (jintOps .i8)
      (fun m => decide (m < 0)) (fun m => decide (m < IntTy.i8.min))
      (fun m => decide (IntTy.i8.max < m)) (fun m => JInt.convert (IntTy.i8.name) .i8 m)
      (fun _ => 1) (128 : Int) (1 : Int) = .ok ⟨JInt.lit .i8 1, JInt.lit .i8 0⟩ := by decide
  rw [actual] at hr
  cases hr
  exact absurd hd (by decide)

namespace Layer6
open Layer4

def finiteNonintegerRoundingReasonable : Prop :=
  ∀ (t s : IntTy) (f : JuliaLean.base.float.FTy)
    (x : Rat s) (hx : Normalized x) (hd : 0 < x.den.val) (mode : Rounding),
    ReasonableJInt x.num → ReasonableJInt x.den →
    ∀ (copySign : Rat s → JInt s → Jl (Rat s)) rationalInf floatInf,
    let answer := rounded x.num.val x.den.val mode
    let rr := roundRatTypedSource (Rat t) (jintOps s).iszero false
      (JInt.lit s 1) (JInt.lit s 0) copySign rationalInf
      (fun a b r => JuliaLean.base.div.divBitIntegerMode a b (sourceMode r))
      (rationalIntAsSource (JInt t) (JuliaLean.base.int.convert t) (fun _ => JInt.lit s 1)) x mode
    let fr := roundRatTypedSource (JuliaLean.base.float.FV f) (jintOps s).iszero false
      (JInt.lit s 1) (JInt.lit s 0) copySign floatInf
      (fun a b r => JuliaLean.base.div.divBitIntegerMode a b (sourceMode r))
      (fun n => .ok (JuliaLean.base.float.floatOfInt f n)) x mode
    ((t.min ≤ answer ∧ answer ≤ t.max) → ExactResult (.bits t) rr answer 1) ∧
    (¬ (t.min ≤ answer ∧ answer ≤ t.max) → IsInexact rr) ∧
    (∃ out, fr = .ok out ∧ TargetRounding f out x.num.val x.den.val mode)

theorem finiteNonintegerRoundingReasonable_weaken :
    finite_noninteger_rounding → finiteNonintegerRoundingReasonable :=
  fun h t s f x hx hd mode _ _ => h t s f x hx hd mode

theorem finiteNonintegerRoundingReasonable_refuted : ¬ finiteNonintegerRoundingReasonable := by
  intro h
  have hx : Normalized roundDownCounterexample := by unfold Normalized roundDownCounterexample; decide
  obtain ⟨out, hrun, hround⟩ := (h .i8 .i64 .f16 roundDownCounterexample hx
    (by decide) .down (by decide) (by decide)
    (fun _ _ => .error .divideError) (fun _ => .error .divideError)
    (fun _ => .error .divideError)).2.2
  have hout : Except.ok (JuliaLean.base.float.floatOfInt .f16 (JInt.lit .i64 2051)) =
      Except.ok out := hrun
  cases hout
  have hlo := hround.2.1
  exact (by decide +kernel : ¬ compareExtended
    (targetPair (JuliaLean.base.float.floatOfInt .f16 (JInt.lit .i64 2051))).1
    (targetPair (JuliaLean.base.float.floatOfInt .f16 (JInt.lit .i64 2051))).2
    roundDownCounterexample.num.val roundDownCounterexample.den.val ≤ 0) hlo

end Layer6

def entries : List JuliaLean.Registry.Entry := [
  { id := "rational-input-approximation-tolerance", juliaFile := "base/rational.jl"
    juliaFns := ["rationalize(::Type{T},x::Rational,tol::Real)"]
    statement := "For normalized finite rational inputs and nonnegative finite tolerance, a successful rationalize result is finite and differs from its rational input by no more than tol."
    source := "base/rational.jl:326-333; rational approximation tolerance"
    status := .refuted, prop := ``Layer5.rational_input_tolerance, thm := some ``Layer5.rational_input_tolerance_refuted
    rprop := some ``Layer5.rationalInputToleranceReasonable
    rweaken := some ``Layer5.rationalInputToleranceReasonable_weaken
    rstatus := .refuted, rthm := some ``Layer5.rationalInputToleranceReasonable_refuted
    issue := "duplicate #52335, duplicate #64269, related #61297"
    notes := "Target nightly returns 127//1 for rationalize(Int8,128//1;tol=eps(128.0)/2), with error 1 exceeding tolerance 2^-46; release 1.13.2 returns 1//0." },

  { id := "rational-complex-numerator-value", juliaFile := "base/rational.jl"
    juliaFns := ["numerator(::Complex{<:Rational})"]
    statement := "Complex rational numerator components scale their original numerators to the least common denominator, with no change in either exact rational value."
    source := "base/rational.jl:362-367; common-denominator representation"
    status := .proven, prop := ``Layer4.complex_numerator, thm := some ``Layer4.complex_numerator_proven },
  { id := "rational-complex-integer-power-value", juliaFile := "base/rational.jl"
    juliaFns := ["^(::Complex{<:Rational},::Integer)"]
    statement := "Nonnegative complex integer powers have the exact Gaussian power ratio; negative powers have the exact corresponding power ratio of the computed inverse, assuming integer negation is representable and the external squaring routine's numerical contract."
    source := "base/rational.jl:637-639; complex exponentiation"
    status := .proven, prop := ``ComplexIntegerPowerValue, thm := some ``JuliaLean.Derived.Topic4.Group19.RationalComplexIntegerPowerValue_proven },

  { id := "rational-rounded-quotient-value", juliaFile := "base/rational.jl"
    juliaFns := ["div(::Rational,::Integer,::RoundingMode)", "div(::Integer,::Rational,::RoundingMode)", "div(::Rational,::Rational,::RoundingMode)"]
    statement := "Every successful rounded quotient equals integer rounding applied to the original exact cross-products, for every rounding mode, assuming the external integer rounding method's positive-scale invariance."
    source := "base/rational.jl:586-598; rounded division"
    status := .proven, prop := ``Layer5.rounded_quotients, thm := some ``Layer5.rounded_quotients_proven },

  { id := "rational-complex-equality-value", juliaFile := "base/rational.jl"
    juliaFns := ["==(::Complex,::Rational)", "==(::Rational,::Complex)"]
    statement := "For normalized finite real components, complex-rational equality holds exactly when the imaginary component is zero and the real cross-products agree."
    source := "base/rational.jl:583-584; complex equality"
    status := .proven, prop := ``Layer5.complex_equality, thm := some ``Layer5.complex_equality_proven },

  { id := "rational-unit-range-length-value", juliaFile := "base/rational.jl"
    juliaFns := ["length(::AbstractUnitRange{<:Rational})"]
    statement := "For aligned finite endpoints separated by k integer steps, successful length is k+1 whenever the endpoint subtraction and addition preserve their mathematical values."
    source := "base/rational.jl:704-712; inclusive unit-range length"
    status := .proven, prop := ``RationalUnitRangeLength, thm := some ``JuliaLean.Derived.Topic4.Group19.RationalUnitRangeLengthValue_proven },
  { id := "rational-finite-half-integer-hash", juliaFile := "base/rational.jl"
    juliaFns := ["hash(::Rational{<:BitInteger64},::UInt)"]
    statement := "For every normalized half-integer rational and finite Float64 with the same exact value, the rational and float hashes agree at every BitInteger64 component type."
    source := "base/rational.jl:679-702"
    status := .proven, prop := ``JuliaLean.Statements.rational.Layer11.hash_value, thm := some ``JuliaLean.Proofs.base.rational.HashHalfProof.hash_value_proven },

  { id := "rational-io-display-parse-errors", juliaFile := "base/rational.jl"
    juliaFns := ["read(::IO,::Type{Rational{T}})", "parse(::Type{Rational{T}},::AbstractString)"]
    statement := "Binary rational reads propagate either word-read failure unchanged. When splitting, component parsing, and rational construction succeed, parsing returns that same reduced rational for the exact parsed ratio, including a leading second slash."
    source := "base/rational.jl:167-171,175-187"
    status := .proven, prop := ``JuliaLean.Statements.rational.Layer16.io_read_parse, thm := some ``JuliaLean.Proofs.base.rational.IOParseProof.io_read_parse_proven },


  { id := "rational-complex-integer-quotient", juliaFile := "base/rational.jl"
    juliaFns := ["//(x::Complex{<:Integer},y::Complex{<:Integer})"]
    statement := "Every successful complex integer quotient is reduced in each component and has exact real value (ac+bd)/(c²+d²) and imaginary value (bc-ad)/(c²+d²)."
    source := "base/rational.jl:144-152; complex division identity"
    status := .proven, prop := ``Layer4.complex_quotient, thm := some ``Layer4.complex_quotient_proven },

  { id := "rational-integer-power-value", juliaFile := "base/rational.jl"
    juliaFns := ["^(x::Rational,n::Integer)"]
    statement := "For normalized finite nonzero rationals, integer powers have numerator/denominator ratio x.num^n/x.den^n, reversed for negative n, assuming the external power-by-squaring method's numerical contract."
    source := "base/rational.jl:628-630; integer exponentiation"
    status := .proven, prop := ``RationalIntegerPowerValue, thm := some ``JuliaLean.Derived.Topic4.Group19.RationalIntegerPowerValue_proven },

  { id := "rational-finite-float-equality", juliaFile := "base/rational.jl"
    juliaFns := ["==(x::AbstractFloat,q::Rational)", "==(q::Rational,x::AbstractFloat)"]
    statement := "For every IEEE format, finite equality rejects rational denominators with more than one set bit and agrees with exact float/integer equality when the denominator is one."
    source := "base/rational.jl:521-529"
    status := .proven, prop := ``JuliaLean.Statements.rational.Layer11.float_equality, thm := some ``JuliaLean.Proofs.base.rational.FloatEqualityProof.float_equality_proven },

  { id := "rational-generic-numeric-values", juliaFile := "base/rational.jl"
    juliaFns := ["unsafe_rational(::Type{T},num,den)", "Rational{T}(x::Rational)", "-(x::Rational)"]
    statement := "Value-preserving integer conversions preserve both rational components, and successful generic unary negation reverses the numerator's value while retaining the denominator."
    source := "base/rational.jl:14,190-192,400"
    status := .proven, prop := ``Layer5.conversion_and_unary, thm := some ``Layer5.conversion_and_unary_proven },

  { id := "rational-integer-rationalize-range", juliaFile := "base/rational.jl"
    juliaFns := ["rationalize(::Type{T},x::Integer;kvs...)", "Rational{T}(x::Integer)"]
    statement := "Integer rationalization rejects negative unsigned inputs, maps out-of-range signed integers to the corresponding infinity, and preserves in-range integers as normalized denominator-one rationals."
    source := "base/rational.jl:193-195,335-342"
    status := .proven, prop := ``Accepted.prop_rational_integer_rationalize_range, thm := some ``Accepted.prop_rational_integer_rationalize_range_proven },

  { id := "intarith-rational-infinity-sub", juliaFile := "base/rational.jl"
    juliaFns := ["-(::Rational,::Rational)", "-(::Rational{<:Unsigned})"]
    statement := "Subtracting a finite unsigned rational from positive infinity preserves infinity."
    source := "invariant: +infinity minus a finite value is +infinity"
    status := .refuted, prop := ``Layer4.infinity_sub, thm := some ``JuliaLean.Derived.Topic4.Group19.IntarithRationalInfinitySub_refuted
    rprop := some ``JuliaLean.Proofs.base.rational.Layer4.infinity_subReasonable,
    rweaken := some ``JuliaLean.Proofs.base.rational.Layer4.infinity_subReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.Proofs.base.rational.Layer4.infinity_subReasonable_refuted,
    issue := "none found (queries: Rational unsigned infinity subtraction; rational infinity; rational unsigned)"
    notes := "The infinity shortcut negates the finite unsigned operand and throws OverflowError." },
  { id := "intarith-rational-normalize-before-convert", juliaFile := "base/rational.jl"
    juliaFns := ["Rational{T}(::Integer,::Integer)"]
    statement := "Construction succeeds whenever the normalized reduced rational fits the target component type."
    source := "base/rational.jl:3-7; Rational Numbers manual"
    status := .refuted, prop := ``Layer3.normalize_before_convert, thm := some ``Layer3.normalize_before_convert_refuted
    rprop := some ``JuliaLean.Proofs.base.rational.Layer3.normalize_before_convertReasonable,
    rweaken := some ``JuliaLean.Proofs.base.rational.Layer3.normalize_before_convertReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.Proofs.base.rational.Layer3.normalize_before_convertReasonable_refuted,
    issue := "none found; related #32443 (sign of typemin rationals). Queries (JuliaLang/julia, gh search issues): 'Rational typemin InexactError', 'Rational constructor negative denominator typemin', 'rational -typemin numerator', 'Rational{Int8} InexactError', 'checked_den overflow Rational constructor', 'Rational{T}(num, den) InexactError negative denominator', 'Rational typemin', 'Rational InexactError', 'Rational constructor overflow', 'Rational negative denominator', 'rational typemin': no results; 'checked_den': #49757, #32024 (unrelated); 'divgcd Rational': #51730, #51731 (unrelated); 'Rational overflow': #32443 (related, same-type sign); 'Rational Int8': #64269, #55820, #51730, #51731, #7135, #1552, #1554, #1470, #10781 (unrelated)"
    notes := "The typed constructor converts the positive reduced numerator before normalizing the denominator sign." },
  { id := "intarith-rational-infinite-rounding", juliaFile := "base/rational.jl"
    juliaFns := ["round", "floor", "ceil", "trunc"]
    statement := "Rounding infinite rationals to any BitInteger throws DivideError for all rounding modes."
    source := "base/rational.jl:614-619; integer division by zero"
    status := .proven, prop := ``InfiniteRoundingRejected, thm := some ``JuliaLean.Derived.Topic4.Group19.IntarithRationalInfiniteRounding_proven },
  { id := "intarith-rational-trunc-exact", juliaFile := "base/rational.jl"
    juliaFns := ["trunc", "round(::Type{T},::Rational,RoundToZero)"]
    statement := "Every positive-denominator rational truncates exactly to its mathematical quotient in its component type, including typemin numerators."
    source := "base/rational.jl:614-619; base/div.jl:5-13"
    status := .proven, prop := ``Layer5.typed_integer_rounding, thm := some ``Layer5.typed_integer_rounding_proven },
  { id := "promotion-cmp-rational-signed-zero", juliaFile := "base/rational.jl"
    juliaFns := ["cmp(::AbstractFloat,::Rational)", "cmp(::Rational,::AbstractFloat)"]
    statement := "cmp between a float and a normalized Rational follows the isless total order."
    source := "cmp docstring, base/operators.jl:508-511"
    status := .refuted, prop := ``Layer22.cmpRationalFloatIsless, thm := some ``JuliaLean.Derived.Topic3.Group3.PromotionCmpRationalSignedZero_refuted
    rprop := some ``CmpRationalFloatIslessReasonable,
    rweaken := some ``cmpRationalFloatIslessReasonable_weaken,
    rstatus := .refuted, rthm := some ``cmpRationalFloatIslessReasonable_refuted,
    issue := "duplicate #64167 (queries: cmp rational float; cmp signed zero; cmp(-0.0, 0//1))"
    notes := "The generated cmp methods use numerical equality for the two signed zeros." },
  { id := "promotion-rational-from-float-exact", juliaFile := "base/rational.jl"
    juliaFns := ["Rational{T}(::AbstractFloat)"]
    statement := "Rational{T}(x) for finite float x returns only a rational exactly equal to x."
    source := "base/rational.jl:3-7; Rationals are checked for overflow"
    status := .refuted, prop := ``Layer4.from_float_exact, thm := some ``Layer4.from_float_exact_refuted
    rprop := some ``JuliaLean.Proofs.base.rational.Layer4.from_float_exactReasonable,
    rweaken := some ``JuliaLean.Proofs.base.rational.Layer4.from_float_exactReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.Proofs.base.rational.Layer4.from_float_exactReasonable_refuted,
    issue := "related #63403, related #61297 (queries: Rational{Int32} Float32 overflow; Rational float conversion inexact)"
    notes := "Nightly regression: Rational{Int32}(2f0^31) returns 2147483647//1 instead of throwing InexactError on overflow (release 1.13.2 throws)." },
  { id := "promotion-rational-from-float-representable", juliaFile := "base/rational.jl"
    juliaFns := ["Rational{T}(::AbstractFloat)", "rationalize(::Type{T}, ::AbstractFloat)"]
    statement := "Rational{T}(x) succeeds with the exact value whenever finite x equals a normalized Rational{T}."
    source := "convert docstring, base/essentials.jl:424; base/rational.jl:3-7"
    status := .refuted, prop := ``Layer4.from_float_representable, thm := some ``Layer4.from_float_representable_refuted
    rprop := some ``Layer4.fromFloatRepresentableReasonable
    rweaken := some ``Layer4.fromFloatRepresentableReasonable_weaken
    rstatus := .refuted, rthm := some ``Layer4.fromFloatRepresentableReasonable_refuted
    issue := "related #49848, related #49803, related #63121 (queries: rationalize typemin; Rational Int8 -128 Float64 representable)"
    notes := "The semiconvergent fallback for -128.0 selects -127//1 and Rational{Int8}(-128.0) throws InexactError." },
  { id := "promotion-float-from-rational-nearest", juliaFile := "base/rational.jl"
    juliaFns := ["Float64(::Rational)", "Float32(::Rational)", "Float16(::Rational)"]
    statement := "Float64(q) for a normalized finite Rational q is the nearest binary64 value, ties to even."
    source := "convert docstring, base/essentials.jl:443-445"
    status := .refuted, prop := ``Layer4.to_float_nearest, thm := some ``Layer4.to_float_nearest_refuted
    rprop := some ``Layer4.toFloatNearestReasonable, rweaken := some ``Layer4.toFloatNearestReasonable_weaken,
    rstatus := .refuted, rthm := some ``Layer4.toFloatNearestReasonable_refuted
    issue := "duplicate PR #49749, related #45213 (queries: Float64 Rational nearest rounding)"
    notes := "Float64 converts numerator and denominator separately before dividing." },
  { id := "promotion-trunc-rational-infinite-error", juliaFile := "base/rational.jl"
    juliaFns := ["trunc(::Type{<:Integer}, ::Rational)", "round(::Type{<:Integer}, ::Rational)"]
    statement := "trunc(T, x) throws InexactError for the infinite rationals ±1//0, whose truncation is not representable."
    source := "trunc docstring, base/rounding.jl:423-424"
    status := .refuted, prop := ``Layer5.documented_infinite_truncation, thm := some ``Layer5.documented_infinite_truncation_refuted
    rprop := some ``Layer5.documentedInfiniteTruncationReasonable
    rweaken := some ``Layer5.documentedInfiniteTruncationReasonable_weaken
    rstatus := .refuted, rthm := some ``Layer5.documentedInfiniteTruncationReasonable_refuted
    issue := "none found (queries: trunc Rational infinity InexactError; round Rational DivideError)"
    notes := "The rational rounding path delegates to integer division by zero and throws DivideError." },
  { id := "numberscov-rationalize-integer-tolerance", juliaFile := "base/rational.jl"
    juliaFns := ["rationalize(::Type{T}, ::Integer; tol)"]
    statement := "The integer rationalize overload returns the exact default Rational constructor result when tol is omitted, and for every nonnegative integer tolerance returns a finite Rational{T} within tolerance whenever a representable finite approximation exists."
    source := "base/rational.jl:325-341; doc/src/manual/complex-and-rational-numbers.md:184-210"
    status := .refuted, prop := ``IntegerToleranceExtension, thm := some ``integerToleranceExtension_refuted
    rprop := some ``IntegerToleranceExtensionReasonable
    rweaken := some ``integerToleranceExtensionReasonable_weaken
    rstatus := .refuted, rthm := some ``integerToleranceExtensionReasonable_refuted
    issue := "duplicate issue #52335, related #64269; see bugs/numberscov-rationalize-integer-tolerance.yaml"
    notes := "The Integer overload ignores tol; rationalize(Int8,128;tol=1) returns 1//0 despite representable 127//1 being within tolerance." },
  { id := "rational-floating-approximation-tolerance", juliaFile := "base/rational.jl"
    juliaFns := ["rationalize(::Type{T}, x::AbstractFloat, tol::Real)"]
    statement := "For finite floating inputs and nonnegative finite tolerance, a successful rationalize result is finite and differs from x by no more than tol."
    source := "base/rational.jl:238-243: result differs from x by no more than tol"
    status := .refuted, prop := ``Layer4.rationalize_tolerance, thm := some ``Layer4.rationalize_tolerance_refuted
    rprop := some ``Layer4.rationalizeToleranceReasonable
    rweaken := some ``Layer4.rationalizeToleranceReasonable_weaken
    rstatus := .refuted, rthm := some ``Layer4.rationalizeToleranceReasonable_refuted
    issue := "duplicate #52335, duplicate #64269, related #61297"
    notes := "rationalize(Int8, 128.0; tol=0.0) returns 127//1 on nightly (error 1) and 1//0 on 1.13.2 (error Inf), exceeding tol." },
  { id := "rational-zero-over-zero-rejected", juliaFile := "base/rational.jl"
    juliaFns := ["Rational{T}(::Integer,::Integer)", "//(::Integer,::Integer)"]
    statement := "Every fixed-width Rational constructor rejects the indeterminate 0//0 with ArgumentError."
    source := "base/rational.jl:31-46; Rational Numbers manual"
    status := .proven, prop := ``Layer4.constructor_nonfinite, thm := some ``Layer4.constructor_nonfinite_proven },
  { id := "rational-components-roundtrip", juliaFile := "base/rational.jl"
    juliaFns := ["unsafe_rational(::Type{T}, num, den)", "numerator(::Rational)", "denominator(::Rational)", "decompose(::Rational)"]
    statement := "Rebuilding a Rational from its numerator and denominator preserves its stored pair, and decompose returns (numerator(x), 0, denominator(x))."
    source := "numerator and denominator docstrings, base/rational.jl:9-15,346-384,678"
    status := .proven, prop := ``Layer4.components_reconstruct, thm := some ``Layer4.components_reconstruct_proven },
  { id := "rational-inverse-zero-infinity", juliaFile := "base/rational.jl"
    juliaFns := ["inv(::Rational)"]
    statement := "The inverse of a finite zero Rational is an infinite Rational with the original denominator as numerator."
    source := "base/rational.jl:503; Rational extended arithmetic"
    status := .proven, prop := ``Layer3.inverse_spec, thm := some ``Layer3.inverse_spec_proven },
  { id := "rational-integer-comparison-exact", juliaFile := "base/rational.jl"
    juliaFns := ["==(::Rational,::Integer)", "==(::Integer,::Rational)", "<(::Rational,::Integer)", "<(::Integer,::Rational)", "<=(::Rational,::Integer)", "<=(::Integer,::Rational)"]
    statement := "Comparisons with an integer use exact denominator-one equality and cross-products for positive-denominator rationals."
    source := "base/rational.jl:514-519"
    status := .proven, prop := ``Layer3.integer_comparisons, thm := some ``Layer3.integer_comparisons_proven },
  { id := "rational-float-comparison-exact", juliaFile := "base/rational.jl"
    juliaFns := ["cmp(::Rational,::AbstractFloat)", "cmp(::AbstractFloat,::Rational)", "<(::Rational,::AbstractFloat)", "<(::AbstractFloat,::Rational)", "<=(::Rational,::AbstractFloat)", "<=(::AbstractFloat,::Rational)"]
    statement := "For finite Float64 values, rational comparisons use the exact integer ratio of the float."
    source := "base/rational.jl:531-580"
    status := .proven, prop := ``Layer22.rationalFloatComparisonsExact,
    thm := some ``rationalFloatComparisonsExact_proven,
    rprop := some ``RationalFloatComparisonsExactReasonable,
    rweaken := some ``RationalFloatComparisonsExactReasonable_weaken,
    rstatus := .proven, rthm := some ``rationalFloatComparisonsExactReasonable_proven,
    notes := "The 128-bit component types use arbitrary-precision cross-products. The fixed-width comparison proof covers the remaining types." },
  { id := "rational-floor-ceil-division", juliaFile := "base/rational.jl"
    juliaFns := ["floor(::Type{T},::Rational)", "ceil(::Type{T},::Rational)", "round(::Type{T},::Rational,RoundDown)", "round(::Type{T},::Rational,RoundUp)"]
    statement := "With positive denominator, rational floor and ceiling agree with integer floor and ceiling division at every component width."
    source := "base/rational.jl:614-619; base/div.jl"
    status := .proven, prop := ``Layer5.typed_integer_rounding, thm := some ``Layer5.typed_integer_rounding_proven },
  { id := "rational-float-conversion-roundtrip", juliaFile := "base/rational.jl"
    juliaFns := ["Rational{T}(::AbstractFloat)"]
    statement := "Successful Float64 rationalization produces coprime components with canonical zero n=0,d=1 and infinity |n|=1,d=0; exact conversion also round-trips to an IEEE-equal Float64."
    source := "base/rational.jl:218-222"
    status := .proven, prop := ``JuliaLean.Statements.rational.Layer11.float_roundtrip, thm := some ``JuliaLean.Proofs.base.rational.FloatRoundTripProof.float_roundtrip_proven },
  { id := "rational-rational-comparisons", juliaFile := "base/rational.jl"
    juliaFns := ["==(::Rational,::Rational)", "<(::Rational,::Rational)", "<=(::Rational,::Rational)"]
    statement := "Rational equality compares stored pairs; order compares numerators directly for equal denominators and exact cross-products otherwise."
    source := "base/rational.jl:507-511"
    status := .proven, prop := ``Layer3.rational_comparisons, thm := some ``Layer3.rational_comparisons_proven }
  , { id := "rational-constructor-normalized-positive", juliaFile := "base/rational.jl"
      juliaFns := ["Rational{T}(::Integer,::Integer)", "//(::Integer,::Integer)"]
      statement := "Every successful construction from a positive denominator returns a reduced rational with positive denominator."
      source := "base/rational.jl:30-46,91"
      status := .proven, prop := ``Layer4.constructor_outcomes, thm := some ``Layer4.constructor_outcomes_proven }
  , { id := "rational-arithmetic-exact", juliaFile := "base/rational.jl"
      juliaFns := ["+(::Rational,::Rational)", "-(::Rational,::Rational)", "*(::Rational,::Rational)", "//(::Rational,::Rational)", "//(::Rational,::Integer)", "//(::Integer,::Rational)", "*(::Rational,::Integer)", "*(::Integer,::Rational)", "+(::Rational,::Integer)", "-(::Rational,::Integer)", "+(::Integer,::Rational)", "-(::Integer,::Rational)", "fma(::Rational,::Rational,::Rational)"]
      statement := "Checked rational and mixed Rational/Integer arithmetic, including integer-left methods, preserve exact ratios and positive reduced denominators when required intermediates fit; division of a zero-denominator rational by a negative integer reverses the numerator's sign, and failures follow Julia's source order."
      source := "base/rational.jl:93-114,415-440,460-494,505"
      status := .proven, prop := ``JuliaLean.Statements.rational.Layer11.prop_rational_arithmetic_exact,
      thm := some ``Layer11.rationalArithmeticExact_proven,
      rprop := some ``JuliaLean.Statements.rational.Layer11.RationalArithmeticExactReasonable,
      rweaken := some ``JuliaLean.Statements.rational.Layer11.RationalArithmeticExactReasonable_weaken,
      rstatus := .proven, rthm := some ``Layer11.rationalArithmeticExactReasonable_proven }
  , { id := "rational-unary-predicates-exact", juliaFile := "base/rational.jl"
      juliaFns := ["+(::Rational)", "-(::Rational)", "-(::Rational{<:BitSigned})", "-(::Rational{<:Unsigned})", "-%(::Rational)", "abs(::Rational)", "sign(::Rational)", "signbit(::Rational)", "typemin(::Type{Rational{<:Signed}})", "typemin(::Type{Rational{<:Integer}})", "typemax(::Type{Rational{<:Integer}})", "isinteger(::Rational)", "ispow2(::Rational)", "iszero(::Rational)", "isone(::Rational)", "Bool(::Rational)", "(::Type{T})(::Rational) where T<:Integer", "Rational(::Integer)", "Rational{T}(::Rational)", "Rational{T}(::Integer)", "*(::Bool,::Rational)"]
      statement := "Unary rational operations, sign and finiteness predicates, extremal values, integer/boolean conversions, and Bool strong-zero multiplication obey their documented contracts."
      source := "base/rational.jl:50,190-202,387-413,497-499,641-642"
      status := .proven, prop := ``Layer4.unary_spec, thm := some ``Layer4.unary_spec_proven }
  , { id := "rational-wrapping-and-remainder-exact", juliaFile := "base/rational.jl"
      juliaFns := ["+%(::Rational,::Rational)", "-%(::Rational,::Rational)", "rem(::Rational,::Rational)", "mod(::Rational,::Rational)", "rem(::Rational,::Integer)", "mod(::Rational,::Integer)", "rem(::Integer,::Rational)", "mod(::Integer,::Rational)", "round(::Type{T},::Rational{Bool},::RoundingMode)", "checked_length(::AbstractUnitRange{<:Rational})"]
      statement := "Wrapping rational addition and subtraction, rational remainders, Bool-rational rounding, and checked rational unit-range length preserve reduced positive-denominator invariants and exact boundary cases."
      source := "base/rational.jl:424-431,442-458,474-480,621-626,713-720"
      status := .proven, prop := ``Layer5.wrapping,
      thm := some ``Layer5.wrapping_proven }
  , { id := "rational-gcd-lcm-gcdx-exact", juliaFile := "base/rational.jl"
      juliaFns := ["gcd(::Rational,::Rational)", "lcm(::Rational,::Rational)", "gcdx(::Rational,::Rational)", "^(::Rational,::Integer)", "^(::Complex{<:Rational},::Bool)", "==(::AbstractFloat,::Rational)", "==(::Rational,::AbstractFloat)"]
      statement := "Rational gcd, lcm, integer/boolean powers, and float-rational equality methods reject mixed finite/infinite inputs and compute exact componentwise results."
      source := "base/rational.jl:521-529,628-636,650-674"
      status := .proven, prop := ``Layer4.gcd_lcm, thm := some ``Layer4.gcd_lcm_proven }
  , { id := "rational-complex-and-io-exact", juliaFile := "base/rational.jl"
      juliaFns := ["_complex_exact_inv(::Complex)", "_complex_exact_inv(::Complex{<:Integer})", "//(::Complex{<:Integer},::Complex{<:Integer})", "show(::IO,::Rational)", "read(::IO,::Type{Rational{T}})", "parse(::Type{Rational{T}},::AbstractString)", "numerator(::Complex{<:Rational})", "==(::Complex,::Rational)", "==(::Rational,::Complex)", "div(::Rational,::Integer,::RoundingMode)", "div(::Integer,::Rational,::RoundingMode)", "div(::Rational,::Rational,::RoundingMode)", "^(::Complex{<:Rational},::Integer)", "hash(::Rational{<:BitInteger64},::UInt)", "length(::AbstractUnitRange{<:Rational})"]
      statement := "Complex inverses and quotients preserve exact values; complex numerators share a common denominator; equality and powers preserve numerical values; display, read and parse obey their I/O contracts; rounded quotients, finite hashes and unit-range lengths preserve their mathematical meanings."
      source := "base/rational.jl:120-187,326-333,362-367,583-598,637-639,679-712"
      status := .proven, prop := ``RationalComplexAndIoExact,
      thm := some ``JuliaLean.Derived.Topic4.Group19.RationalComplexAndIoExact_proven }
  , { id := "rational-exact-division", juliaFile := "base/rational.jl"
      juliaFns := ["//(x::Rational, y::Rational)"]
      statement := "All native Integer widths, both infinities, zero divisors, failed component conversions and intermediate overflow. No arithmetic law is assumed"
      source := "base/rational.jl:106"
      status := .proven, prop := ``Layer3.exact_division, thm := some ``Layer3.exact_division_proven }
  , { id := "rational-numerator-typemin-overflow", juliaFile := "base/rational.jl"
      juliaFns := ["-(x::Rational{T<:BitSigned})"]
      statement := "Negation is an involution where representable, including every signed width"
      source := "base/rational.jl:402"
      status := .proven, prop := ``Layer3.signed_negation_involution, thm := some ``Layer3.signed_negation_involution_proven }
  , { id := "rational-bool-conversion", juliaFile := "base/rational.jl"
      juliaFns := ["Bool(x::Rational)"]
      statement := "A Boolean conversion accepts only 0 and 1"
      source := "base/rational.jl:199"
      status := .proven, prop := ``Layer3.bool_conversion, thm := some ``Layer3.bool_conversion_proven }
  , { id := "rational-integer-conversion", juliaFile := "base/rational.jl"
      juliaFns := ["(::Type{T})(x::Rational) where {T<:Integer}"]
      statement := "Infinite and fractional rationals are inexact; exact integers must also fit the target"
      source := "base/rational.jl:201"
      status := .proven, prop := ``Layer3.integer_conversion, thm := some ``Layer3.integer_conversion_proven }
  , { id := "rational-small-float-no-spurious-overflow", juliaFile := "base/rational.jl"
      juliaFns := ["Float16(x::Rational{<:Union{Int16,Int32,Int64,UInt16,UInt32,UInt64}})", "Float16(x::Rational{<:Union{Int128,UInt128}})", "Float32(x::Rational{<:Union{Int128,UInt128}})"]
      statement := "Exercises every special Float16/Float32 method rather than only the generic conversion"
      source := "base/rational.jl:211,213,215; convert docstring, base/essentials.jl:443-445"
      status := .refuted, prop := ``Layer3.small_float_conversion, thm := some ``Layer3.small_float_conversion_refuted
      rprop := some ``JuliaLean.Proofs.base.rational.Layer3.small_float_conversionReasonable
      rweaken := some ``JuliaLean.Proofs.base.rational.Layer3.small_float_conversionReasonable_weaken
      rstatus := .refuted
      rthm := some ``JuliaLean.Proofs.base.rational.Layer3.small_float_conversionReasonable_refuted
      issue := "duplicate PR #49749, related #45213 (queries: Float16 Rational double rounding; Float64 Rational nearest rounding)"
      notes := "Float16(Int32(16801791)//Int32(16777216)) double-rounds via Float32 to Float16(1.002) instead of nearest Float16(1.001)." }
  , { id := "rational-from-integer-generic", juliaFile := "base/rational.jl"
      juliaFns := ["Rational(n::Integer)"]
      statement := "The untyped public constructor embeds every native integer"
      source := "base/rational.jl:50"
      status := .proven, prop := ``Layer4.integer_generic, thm := some ``Layer4.integer_generic_proven }
  , { id := "rational-bit-constructor-total", juliaFile := "base/rational.jl"
      juliaFns := ["Rational{T}(num::Integer, den::Integer)"]
      statement := "Each native pair has its complete numerical outcome"
      source := "base/rational.jl:31"
      status := .proven, prop := ``Layer4.native_constructor, thm := some ``Layer4.native_constructor_proven }
  , { id := "rational-checked-arithmetic-overflow", juliaFile := "base/rational.jl"
      juliaFns := ["+(x::Rational, y::Rational)", "-(x::Rational, y::Rational)"]
      statement := "All promoted signedness pairs, finite operands, conversion errors, and every arithmetic overflow intermediate"
      source := "base/rational.jl:415,433"
      status := .proven, prop := ``Layer4.checked_overflow, thm := some ``Layer4.checked_overflow_proven }
  , { id := "rational-unsigned-negation-overflow", juliaFile := "base/rational.jl"
      juliaFns := ["-(x::Rational{T<:Unsigned})"]
      statement := "Unsigned negation is an involution exactly on the zero rational, as characterized by normalized numeric value"
      source := "base/rational.jl:408"
      status := .proven, prop := ``Layer4.unsigned_negation, thm := some ``Layer4.unsigned_negation_proven }
  , { id := "rational-multiplication-exact", juliaFile := "base/rational.jl"
      juliaFns := ["*(x::Rational, y::Rational)"]
      statement := "Rational multiplication represents the exact product on success, including finite and infinite inputs; failed promotions, zero-times-infinity and unrepresentable checked products may return an unspecified error."
      source := "base/rational.jl:482-494"
      status := .proven, prop := ``JuliaLean.Statements.rational.Layer11.multiplication_exact,
      thm := some ``Layer11.multiplication_exact_proven }
  , { id := "rational-mixed-arithmetic", juliaFile := "base/rational.jl"
      juliaFns := ["+(x::Rational, y::Integer)", "-(x::Rational, y::Integer)", "*(x::Rational, y::Integer)", "//(x::Rational, y::Integer)", "/(x::Rational, y::Integer)", "+(x::Integer, y::Rational)", "-(x::Integer, y::Rational)", "*(x::Integer, y::Rational)", "//(x::Integer, y::Rational)", "/(x::Integer, y::Rational)"]
      statement := "For native fixed-width integer components, public mixed Rational/Integer and Integer/Rational `+`, `-`, `*`, `//`, and `/` methods preserve exact extended-rational results whenever source-ordered conversions and checked intermediates succeed; otherwise they throw an error. Dividing an infinite rational by a negative integer returns the opposite-signed infinity when it succeeds."
      source := "base/rational.jl:93-114,415-440,460-494,501-502"
      status := .proven, prop := ``JuliaLean.Statements.rational.Layer21.mixed_arithmetic,
      thm := some ``MixedProof.mixed_arithmetic_proven }
  , { id := "rational-mixed-left-value", juliaFile := "base/rational.jl"
      juliaFns := ["+(y::Integer, x::Rational)", "-(y::Integer, x::Rational)"]
      statement := "Integer-left addition and subtraction succeed with exact extended-rational values when the promoted operands and checked results fit; failed calls promise only an error."
      source := "base/rational.jl:469-470"
      status := .proven, prop := ``JuliaLean.Statements.rational.Layer17.mixed_left_value,
      thm := some ``Layer17.mixed_left_value_proven }
  , { id := "rational-remainder-value", juliaFile := "base/rational.jl"
      juliaFns := ["rem(x::Rational, y::Rational)", "mod(x::Rational, y::Rational)"]
      statement := "Required exact remainders and all zero-divisor, infinite-input, conversion, and intermediate-overflow outcomes"
      source := "base/rational.jl:453"
      status := .proven, prop := ``Layer4.remainders, thm := some ``Layer4.remainders_proven }
  , { id := "rational-mixed-scalar-remainder", juliaFile := "base/rational.jl"
      juliaFns := ["rem(x::Rational, y::Integer)", "mod(x::Rational, y::Integer)", "rem(y::Integer, x::Rational)", "mod(y::Integer, x::Rational)"]
      statement := "Every fitting nonzero scalar divisor requires success, without assuming any successful model execution"
      source := "base/rational.jl:462,476"
      status := .proven, prop := ``Layer4.scalar_remainders, thm := some ``Layer4.scalar_remainders_proven }
  , { id := "rational-gcd-lcm-mixed-infinity-error", juliaFile := "base/rational.jl"
      juliaFns := ["gcd(x::Rational, y::Rational)", "lcm(x::Rational, y::Rational)"]
      statement := "Public mixed-domain errors are accompanied by the independent arithmetic formula on the remaining domain"
      source := "base/rational.jl:650,656"
      status := .proven, prop := ``Layer4.gcd_lcm_infinite, thm := some ``Layer4.gcd_lcm_infinite_proven }
  , { id := "rational-mixed-gcd-lcm", juliaFile := "base/rational.jl"
      juliaFns := ["gcd(x::Rational, y::Rational)", "lcm(x::Rational, y::Rational)"]
      statement := "Mixed-sign native gcd/lcm dispatch computes the rational gcd and lcm values when their component results fit; mismatched finite/infinite inputs and unrepresentable results return an unspecified error."
      source := "base/rational.jl:650,656"
      status := .refuted, prop := ``JuliaLean.Statements.rational.Layer11.mixed_gcd_lcm, thm := some ``JuliaLean.Proofs.base.rational.Layer11.mixed_gcd_lcm_refuted
      rprop := some ``JuliaLean.Statements.rational.Layer11.mixed_gcd_lcmReasonable
      rweaken := some ``JuliaLean.Statements.rational.Layer11.mixed_gcd_lcmReasonable_weaken
      rstatus := .refuted
      rthm := some ``JuliaLean.Statements.rational.Layer11.mixed_gcd_lcmReasonable_refuted
      issue := "related #59660 (queries: gcd typemin; gcd InexactError; gcd unsigned signed; gcd typemin unsigned; _promote_mixed_signs; gcd signed unsigned InexactError; Rational gcd UInt8 InexactError; gcd Rational mixed signed unsigned; promote_typeof gcd UInt8; lcm typemin unsigned InexactError; Rational lcm UInt8 InexactError)" }
  , { id := "rational-gcdx-bezout", juliaFile := "base/rational.jl"
      juliaFns := ["gcdx(x::Rational, y::Rational)"]
      statement := "For finite positive-denominator pairs with nonzero numerator gcd and representable gcd/lcm, every returned gcdx result represents the rational gcd and satisfies the signed exact or unsigned modulo-2^bits Bezout identity; if both integer idiv products fit the component type, gcdx returns a result. Zero and infinite pairs retain their documented results; mixed finite/infinite pairs return an error."
      source := "base/rational.jl:662-674; base/intfuncs.jl:196-204,255-256"
      status := .refuted, prop := ``JuliaLean.Statements.rational.Layer14.gcdx_bezout,
      thm := some ``Layer14.gcdx_bezout_refuted
      rprop := some ``JuliaLean.Statements.rational.Layer14.gcdx_bezoutReasonable
      rweaken := some ``JuliaLean.Statements.rational.Layer14.gcdx_bezoutReasonable_weaken
      rstatus := .refuted
      rthm := some ``JuliaLean.Statements.rational.Layer14.gcdx_bezoutReasonable_refuted
      issue := "No matching issues or PRs for gcdx Rational Bezout; broad gcdx Rational overflow results were unrelated: issues #35125 and #33781, PRs #35374 and #60153." }
  , { id := "rationalize-negative-tolerance", juliaFile := "base/rational.jl"
      juliaFns := ["rationalize(::Type{T}, x::AbstractFloat, tol::Real) where T<:Integer"]
      statement := "Errors are observed directly, without a termination or successful-result hypothesis"
      source := "base/rational.jl:256"
      status := .proven, prop := ``Layer4.rationalize_negative_tolerance, thm := some ``Layer4.rationalize_negative_tolerance_proven }
  , { id := "rationalize-unsigned-negative", juliaFile := "base/rational.jl"
      juliaFns := ["rationalize(::Type{T}, x::AbstractFloat, tol::Real) where T<:Integer"]
      statement := "Applies to every unsigned target"
      source := "base/rational.jl:256"
      status := .proven, prop := ``Layer4.rationalize_unsigned_negative, thm := some ``Layer4.rationalize_unsigned_negative_proven }
  , { id := "rationalize-infinity", juliaFile := "base/rational.jl"
      juliaFns := ["rationalize(::Type{T}, x::AbstractFloat, tol::Real) where T<:Integer"]
      statement := "Canonical signed infinities do not enter the loop"
      source := "base/rational.jl:256"
      status := .proven, prop := ``Layer4.rationalize_infinity, thm := some ``Layer4.rationalize_infinity_proven }
  , { id := "rationalize-nan", juliaFile := "base/rational.jl"
      juliaFns := ["rationalize(::Type{T}, x::AbstractFloat, tol::Real) where T<:Integer"]
      statement := "NaN cannot be a Rational"
      source := "base/rational.jl:256"
      status := .proven, prop := ``Layer4.rationalize_nan, thm := some ``Layer4.rationalize_nan_proven }
  , { id := "rational-manual-float-identity", juliaFile := "base/rational.jl"
      juliaFns := ["AbstractFloat(x::Rational)"]
      statement := "For native integers of any two types, except a == 0 and b ≤ 0, every successful a//b converts to a Float64 equal under isequal to a/b."
      source := "base/rational.jl:49,91; base/int.jl:102-104; doc/src/manual/complex-and-rational-numbers.md:256-263"
      status := .refuted, prop := ``JuliaLean.Statements.rational.Layer11.manual_float_identity,
      thm := some ``JuliaLean.Proofs.base.rational.Layer11.manual_float_identity_refuted,
      rprop := some ``JuliaLean.Statements.rational.Layer11.manual_float_identityReasonable
      rweaken := some ``JuliaLean.Statements.rational.Layer11.manual_float_identityReasonable_weaken
      rstatus := .proven, rthm := some ``RemainingPart2.manual_float_identityRegisteredReasonable_proven
      issue := "No matching JuliaLang/julia issues or PRs for searches: 'float(a//b) a/b identity', 'rational float conversion isequal manual', and 'float rational double rounding'." }
  , { id := "rational-power-of-two", juliaFile := "base/rational.jl"
      juliaFns := ["ispow2(x::Rational)"]
      statement := "The installed bit-count implementation recognizes exactly positive integer powers of two in a normalized rational"
      source := "base/rational.jl:397"
      status := .proven, prop := ``Layer4.power_of_two, thm := some ``Layer4.power_of_two_proven }
  , { id := "rational-sign-and-extrema", juliaFile := "base/rational.jl"
      juliaFns := ["sign(x::Rational)", "typemin(::Type{Rational{T<:Signed}})", "typemin(::Type{Rational{T<:Integer}})", "typemax(::Type{Rational{T<:Integer}})"]
      statement := "Native signed and unsigned extrema bound every normalized finite or infinite value. Sign's pure callback mismatch is recorded separately"
      source := "base/rational.jl:387,392,393,394"
      status := .proven, prop := ``Layer4.extrema_bounds, thm := some ``Layer4.extrema_bounds_proven }
  , { id := "rational-mixed-integer-division", juliaFile := "base/rational.jl"
      juliaFns := ["//(x::Integer, y::Rational)", "div(x::Integer, y::Rational, r::RoundingMode)"]
      statement := "Exact division has required success on independent fitting intermediates, not a successful-result hypothesis"
      source := "base/rational.jl:102,590"
      status := .proven, prop := ``Layer4.integer_rational_exact, thm := some ``Layer4.integer_rational_exact_proven }
  , { id := "rational-io-read-value", juliaFile := "base/rational.jl"
      juliaFns := ["read(s::IO, ::Type{Rational{T}}) where T<:Integer"]
      statement := "Real binary IO must consume two native UInt64s and return their normalized ratio; a zero pair rejects after consuming both words"
      source := "base/rational.jl:167"
      status := .proven, prop := ``Layer4.binary_read, thm := some ``Layer4.binary_read_proven }
  , { id := "rational-fma-value", juliaFile := "base/rational.jl"
      juliaFns := ["fma(x::Rational, y::Rational, z::Rational)"]
      statement := "Julia's fused rational operation calls checked rational multiplication followed by addition. Failed promotion, zero gcds, and unrepresentable checked products return errors. Successful products represent the exact extended product, and addition follows its extended-value contract. Positive input denominators ensure that successful results represent the exact product-plus-sum."
      source := "base/rational.jl:505"
      status := .proven, prop := ``JuliaLean.Statements.rational.Layer12.rational_fma_value,
      thm := some ``FmaProof.rational_fma_value_proven }
  , { id := "rational-mixed-rounded-quotient", juliaFile := "base/rational.jl"
      juliaFns := ["div(x::Rational, y::Integer, r::RoundingMode)", "div(x::Rational, y::Rational, r::RoundingMode)", "div(x::Integer, y::Rational, r::RoundingMode)"]
      statement := "Julia rational.jl:594-598 uses heterogeneous divgcd before homogeneous products; Julia rational.jl:586-593. Same-signed heterogeneous scalar division includes checked-product conversion failures and final rounded-result overflow. The remaining mixed-signedness modes are a separate dependency limitation"
      source := "base/rational.jl:586,594,590"
      status := .proven, prop := ``Accepted.prop_rational_mixed_rounded_quotient,
      thm := some ``Accepted.prop_rational_mixed_rounded_quotient_proven }
  , { id := "rational-bool-rounding", juliaFile := "base/rational.jl"
      juliaFns := ["round(::Type{T}, x::Rational{Bool}, r::RoundingMode)", "round(::Type{T}, x::Rational{Bool})"]
      statement := "Valid Rational{Bool} values and rounding modes are covered. Integer and Bool targets return the numerator when the denominator is true and leave error types unspecified otherwise; Rational and Float16/32/64 targets use the installed non-integer rounding contract."
      source := "base/rational.jl:199,514,621-625"
      status := .proven,
      prop := ``JuliaLean.Statements.rational.Layer12.prop_rational_bool_rounding,
      thm := some ``Layer12.prop_rational_bool_rounding_layer12_proven }
  , { id := "rational-native-typed-integer-construction", juliaFile := "base/rational.jl"
      juliaFns := ["Rational{T}(x::Integer) where T<:Integer"]
      statement := "The constructor at Julia rational.jl:193 preserves value and rejects a target which cannot represent its source integer"
      source := "base/rational.jl:193"
      status := .proven, prop := ``Layer5.typed_integer_construction, thm := some ``Layer5.typed_integer_construction_proven }
  , { id := "rational-native-bool-value", juliaFile := "base/rational.jl"
      juliaFns := ["Bool(x::Rational)"]
      statement := "The rational-bool-conversion statement is unchanged; this standalone native-dispatch statement also characterizes rejection by represented value"
      source := "base/rational.jl:199"
      status := .proven, prop := ``Layer5.native_bool_value, thm := some ``Layer5.native_bool_value_proven }
  , { id := "rational-native-integer-value", juliaFile := "base/rational.jl"
      juliaFns := ["(::Type{T})(x::Rational) where {T<:Integer}"]
      statement := "Exact conversion is independent of component width and the target signedness"
      source := "base/rational.jl:201"
      status := .proven, prop := ``Layer5.native_integer_value, thm := some ``Layer5.native_integer_value_proven }
  , { id := "rational-native-integer-rationalize", juliaFile := "base/rational.jl"
      juliaFns := ["rationalize(::Type{T}, x::Integer; kvs...) where {T<:Integer}"]
      statement := "Native comparisons use int.lt on the actual source and target types; no mathematical comparison callback stands in for them"
      source := "base/rational.jl:335"
      status := .proven, prop := ``Layer5.native_integer_rationalize, thm := some ``Layer5.native_integer_rationalize_proven }
  , { id := "rational-native-extended-division", juliaFile := "base/rational.jl"
      juliaFns := ["//(x::Rational, y::Rational)"]
      statement := "The full extended domain supplements the finite-only round-four theorem without rewriting the round-three rational-exact-division proposition"
      source := "base/rational.jl:106"
      status := .proven, prop := ``Layer5.extended_exact_division, thm := some ``Layer5.extended_exact_division_proven }
  , { id := "rational-native-rational-equality", juliaFile := "base/rational.jl"
      juliaFns := ["==(x::Rational, y::Rational)"]
      statement := "Stored native components are compared by the actual heterogeneous integer methods, and the specification uses the represented extended values"
      source := "base/rational.jl:507"
      status := .proven, prop := ``Layer5.native_rational_equality, thm := some ``Layer5.native_rational_equality_proven }
  , { id := "rational-native-rational-order", juliaFile := "base/rational.jl"
      juliaFns := ["<(x::Rational, y::Rational)", "<=(x::Rational, y::Rational)"]
      statement := "The widemul result retains its native widened type throughout comparison"
      source := "base/rational.jl:508,510"
      status := .proven, prop := ``Layer5.native_rational_order, thm := some ``Layer5.native_rational_order_proven }
  , { id := "rational-native-integer-equality", juliaFile := "base/rational.jl"
      juliaFns := ["==(x::Rational, y::Integer)"]
      statement := "The finite and infinite domains are both specified without a division callback"
      source := "base/rational.jl:514"
      status := .proven, prop := ``Layer5.native_integer_equality, thm := some ``Layer5.native_integer_equality_proven }
  , { id := "rational-native-integer-order", juliaFile := "base/rational.jl"
      juliaFns := ["<(x::Rational, y::Integer)", "<(x::Integer, y::Rational)", "<=(x::Rational, y::Integer)", "<=(x::Integer, y::Rational)"]
      statement := "Native widemul dispatch supplies all four comparisons for finite or infinite rationals; the 128-bit-to-BigInt boundary is recorded in the coverage table"
      source := "base/rational.jl:516,517,518,519"
      status := .proven, prop := ``Layer5.native_integer_order, thm := some ``Layer5.native_integer_order_proven }
  , { id := "rational-native-four-type-termination", juliaFile := "base/rational.jl"
      juliaFns := ["//(x::Complex{<:Integer}, y::Complex{<:Integer})"]
      statement := "This separate source-backed type-computation obligation justifies eliminating Option from primitive promotion; it is not an assumed numerical callee law"
      source := "base/rational.jl:144"
      status := .proven, prop := ``Layer5.four_type_termination, thm := some ``Layer5.four_type_termination_proven }
  , { id := "rational-mixed-remainder-value", juliaFile := "base/rational.jl"
      juliaFns := ["rem(x::Rational, y::Rational)", "mod(x::Rational, y::Rational)", "+(x::Rational, y::Integer)", "-(x::Rational, y::Integer)"]
      statement := "All active checked multiplications use checkedMulMixedBits, with fallible promotion before multiplication. Type transports preserve the callee result"
      source := "base/rational.jl:453,462"
      status := .proven, prop := ``Layer6.mixed_remainders, thm := some ``Layer6.mixed_remainders_proven }
  , { id := "rational-rounding-native-noninteger-targets", juliaFile := "base/rational.jl"
      juliaFns := ["round(::Type{T}, x::Rational{Tr}, r::RoundingMode)", "round(::Type{T}, x::Rational{Tr})"]
      statement := "Rounding to an IEEE target must honor r on that target's representable integers, including infinity. The source's two-stage conversion is tested against this full documentation promise and is not adopted as the specification"
      source := "base/rational.jl:614"
      status := .refuted, prop := ``Layer6.finite_noninteger_rounding,
      thm := some ``Layer6.finite_noninteger_rounding_refuted,
      rprop := some ``Layer6.finiteNonintegerRoundingReasonable
      rweaken := some ``Layer6.finiteNonintegerRoundingReasonable_weaken
      rstatus := .refuted, rthm := some ``Layer6.finiteNonintegerRoundingReasonable_refuted
      issue := "none found (queries: round Float16 Rational; Rational RoundDown float; round rational float directed; PR #49749 concerns nearest rational-to-float construction)",
      notes := "Pinned base/rounding.jl:352 quotes: 'When rounding to a floating point type, will round to integers representable by that type (and Inf) rather than true integers.' Line 347 says the mode controls direction. Pinned rational.jl:614-619 calls div(..., r) before convert(T, ...). Failures: RoundDown 2051 -> 2052 and 4099 -> 4100; RoundUp 2049 -> 2048. Neighbors: RoundDown 2049 -> 2048, 4097 -> 4096, and Float32 16777217 -> 16777216. Reproduced on release and nightly; repro/rational-rounding-native-noninteger-targets.jl." }
  , { id := "rational-io-read-unsigned-native", juliaFile := "base/rational.jl"
      juliaFns := ["read(s::IO, ::Type{Rational{T}}) where T<:Integer"]
      statement := "UInt8 uses its actual byte reader. All four unsigned multibyte widths use the existing generic loader with actual native shifts, bit-or and bitcasts"
      source := "base/rational.jl:167"
      status := .proven, prop := ``Layer6.binary_unsigned_read, thm := some ``Layer6.binary_unsigned_read_proven }
  , { id := "rational-integer-power-nonnegative", juliaFile := "base/rational.jl"
      juliaFns := ["^(x::Rational, n::Integer)"]
      statement := "A nonnegative native exponent never reaches power_by_squaring's negation `-x` (the fallible `-(::Rational)`, which throws OverflowError for a typemin numerator of a signed type and for a nonzero unsigned rational). Eager squaring and every multiplication remain real source calls."
      source := "base/rational.jl:628"
      status := .proven, prop := ``Layer6.nonnegative_integer_power,
      thm := some ``JuliaLean.Derived.Topic4.Group19.RationalIntegerPowerNonnegative_proven }
]
end JuliaLean.Proofs.base.rational

namespace JuliaLean.Proofs.base.rational

open JuliaLean.Registry
open JuliaLean JuliaLean.base.rational JuliaLean.base.rational.Models1Group20

def entriesModels1Group20 : List JuliaLean.Registry.Entry := [
  { id := "rational-divgcd-native", juliaFile := "base/rational.jl",
    juliaFns := ["divgcd(x::TX, y::TY)::Tuple{TX, TY} where {TX<:Integer, TY<:Integer}"],
    statement := "For every pair of native integer types and values, divgcd rejects only the zero pair with DivideError and otherwise returns original-type quotients whose positive gcd scales back to both inputs and whose gcd is one.",
    source := "base/rational.jl:52-62", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.DivgcdNativeCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20DivgcdNative_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-integer-complex-division", juliaFile := "base/rational.jl",
    juliaFns := ["//(x::Integer, y::Complex{<:Integer})"],
    statement := "Native integer/complex exact division preserves the mathematical complex quotient whenever the actual checked intermediates fit; all input types and values, promotion failures, zero divisors and checked overflows remain in the contract domain.",
    source := "base/rational.jl:64-91,141-143", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.IntegerComplexDivisionCorrect,
    thm := some ``Models1Group20.IntegerComplexDivisionCorrect_proven,
    rprop := some ``Models1Group20.IntegerComplexDivisionCorrectReasonable,
    rweaken := some ``Models1Group20.IntegerComplexDivisionCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group20.IntegerComplexDivisionCorrectReasonable_proven,
    notes := "Covers promotion, zero divisors, checked intermediates and normalization." },
  { id := "rational-complex-integer-division", juliaFile := "base/rational.jl",
    juliaFns := ["//(x::Complex{<:Integer}, y::Complex{<:Integer})"],
    statement := "For every native component-type pair, complex integer exact division either returns both normalized components of the mathematical quotient or has the independently characterized InexactError, DivideError or checked OverflowError.",
    source := "base/rational.jl:64-91,144-152", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.ComplexIntegerDivisionCorrect,
    thm := some ``Models1Group20.ComplexIntegerDivisionCorrect_proven,
    rprop := some ``Models1Group20.ComplexIntegerDivisionCorrectReasonable,
    rweaken := some ``Models1Group20.ComplexIntegerDivisionCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group20.ComplexIntegerDivisionCorrectReasonable_proven,
    notes := "Covers four-component promotion, zero divisors, every checked intermediate and both normalized components." },
  { id := "rational-complex-integer-scalar-division", juliaFile := "base/rational.jl",
    juliaFns := ["//(x::Complex, y::Real)"],
    statement := "For every native complex-integer component type and native integer scalar type, exact division preserves promotion failures and real-before-imaginary error order, rejects zero/zero, reports normalization overflow when the exact canonical fraction is unrepresentable, and otherwise returns both exact normalized component values, including signed rational infinities.",
    source := "base/rational.jl:116; base/rational.jl:20-49,64-91; doc/src/manual/complex-and-rational-numbers.md:184-210,283-305", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.ComplexIntegerScalarDivisionCorrect,
    thm := some ``Models1Group20.ComplexIntegerScalarDivisionCorrect_proven,
    rprop := some ``Models1Group20.ComplexIntegerScalarDivisionCorrectReasonable,
    rweaken := some ``Models1Group20.ComplexIntegerScalarDivisionCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``Models1Group20.ComplexIntegerScalarDivisionCorrectReasonable_proven,
    notes := "Composes the exact constructor outcomes in real-before-imaginary order." },
  { id := "rational-native-rational-complex-division", juliaFile := "base/rational.jl",
    juliaFns := ["//(x::Number, y::Complex)"],
    statement := "For every normalized native rational scalar and native-rational complex divisor, independent mathematical checked-stage conditions exactly separate successful exact complex quotients from DivideError, InexactError or OverflowError; conjugation and squared-magnitude overflow precede later promotions. Finite and infinite inputs are included.",
    source := "base/rational.jl:106-140,402-422,482-486; base/complex.jl:280-282,345; doc/src/manual/complex-and-rational-numbers.md:184-305", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RationalComplexDivisionCorrect, thm := some ``RemainingPart2.RationalComplexDivisionCorrect_proven,
    rprop := some ``Models1Group20.RationalComplexDivisionCorrectReasonable,
    rweaken := some ``Models1Group20.RationalComplexDivisionCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``RemainingPart2.RationalComplexDivisionCorrectReasonable_registered_proven },
  { id := "rational-integer-promotion", juliaFile := "base/rational.jl",
    juliaFns := ["promote_rule(::Type{Rational{T}}, ::Type{S}) where {T<:Integer,S<:Integer}"],
    statement := "For every Bool/native integer component pair, rational-integer promotion terminates with the Base.Rational type whose component follows the manual width and signedness rules.",
    source := "base/rational.jl:230 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RationalIntegerPromotion, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalIntegerPromotion_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-rational-promotion", juliaFile := "base/rational.jl",
    juliaFns := ["promote_rule(::Type{Rational{T}}, ::Type{Rational{S}}) where {T<:Integer,S<:Integer}"],
    statement := "For every Bool/native integer rational component pair, rational-rational promotion terminates with a Rational type having the independently specified promoted component width and signedness.",
    source := "base/rational.jl:231 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RationalRationalPromotion, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalRationalPromotion_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-float-promotion", juliaFile := "base/rational.jl",
    juliaFns := ["promote_rule(::Type{Rational{T}}, ::Type{S}) where {T<:Integer,S<:AbstractFloat}"],
    statement := "For all Bool/native integer rational component types and IEEE float types, promotion terminates at exactly the concrete floating type.",
    source := "base/rational.jl:232 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RationalFloatPromotion, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalFloatPromotion_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-type-widening", juliaFile := "base/rational.jl",
    juliaFns := ["widen(::Type{Rational{T}}) where {T}"],
    statement := "Native rational type widening doubles component width below128 and preserves signedness and original values, yields the BigInt component type at128, and retains MethodError for Bool.",
    source := "base/rational.jl:234 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RationalWidening, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalTypeWidening_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-rationalize-complex-native-typed", juliaFile := "base/rational.jl",
    juliaFns := ["rationalize(::Type{T}, x::Complex; kvs...) where {T<:Integer}"],
    statement := "Typed rationalization of complex native integers preserves each representable component exactly, saturates values outside the target integer range to canonical signed infinities, and rejects any negative component for an unsigned target.",
    source := "base/rational.jl:322 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.ComplexIntegerRationalizeTyped, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalizeComplexNativeTyped_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-rationalize-complex-native-default", juliaFile := "base/rational.jl",
    juliaFns := ["rationalize(x::Complex; kvs...)"],
    statement := "Default complex-native-integer rationalization returns Int64-component rationals, preserving fitting values and using correctly signed canonical infinities for values outside Int64 range.",
    source := "base/rational.jl:323 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.ComplexIntegerRationalizeDefault, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalizeComplexNativeDefault_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-rationalize-integer-keywords", juliaFile := "base/rational.jl",
    juliaFns := ["rationalize(x::Integer; kvs...)"],
    statement := "Default native integer and Bool rationalization preserves the original component type and exact finite value and ignores every keyword payload.",
    source := "base/rational.jl:334 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.IntegerRationalizeKeywords, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalizeIntegerKeywords_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-rationalize-bool-keywords", juliaFile := "base/rational.jl",
    juliaFns := ["rationalize(x::Integer; kvs...)"],
    statement := "Default native integer and Bool rationalization preserves the original component type and exact finite value and ignores every keyword payload.",
    source := "base/rational.jl:334 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.BooleanRationalizeKeywords, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalizeBoolKeywords_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-native-integer-denominator", juliaFile := "base/rational.jl",
    juliaFns := ["denominator(x::Union{Integer,Complex{<:Integer}})"],
    statement := "Every native integer has a positive denominator of numerical value one in its original native integer type.",
    source := "base/rational.jl:369-383; base/number.jl:405-406; base/complex.jl:42", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.NativeIntegerDenominatorOne, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20NativeIntegerDenominator_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-bool-denominator", juliaFile := "base/rational.jl",
    juliaFns := ["denominator(x::Union{Integer,Complex{<:Integer}})"],
    statement := "Both Boolean inputs have denominator true, preserving the Boolean result type.",
    source := "base/rational.jl:369-383; base/number.jl:405-406; base/complex.jl:42", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.BooleanDenominatorOne, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20BoolDenominator_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-native-complex-integer-denominator", juliaFile := "base/rational.jl",
    juliaFns := ["denominator(x::Union{Integer,Complex{<:Integer}})"],
    statement := "Every complex value with native integer fields has denominator 1+0im in the original native component type.",
    source := "base/rational.jl:369-383; base/number.jl:405-406; base/complex.jl:42", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.NativeComplexIntegerDenominatorOne, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20NativeComplexIntegerDenominator_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-rationalize-bottom-methoderror", juliaFile := "base/rational.jl",
    juliaFns := ["rationalize(::Type{Union{}}, slurp...; kwargs...)"],
    statement := "Rationalization to the bottom type rejects every positional and keyword tuple with MethodError naming rationalize.",
    source := "base/rational.jl:343", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RationalizeBottomMethodError, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalizeBottomMethoderror_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-bool-unary-plus", juliaFile := "base/rational.jl",
    juliaFns := ["+(x::Rational)"],
    statement := "Unary plus on every Rational{Bool}, including raw unsafe values, produces Rational{Int64} and preserves both component values.",
    source := "base/rational.jl:399; base/bool.jl:140", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.UnaryPlusBoolRationalComponents, thm := some ``JuliaLean.Proofs.base.rational.Models1Group20.UnaryPlusBoolRationalComponents_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-bool-unary-minus", juliaFile := "base/rational.jl",
    juliaFns := ["-(x::Rational)"],
    statement := "Unary minus on every Rational{Bool} produces Rational{Int64}, negates the numerator value, and preserves the denominator value.",
    source := "base/rational.jl:400; base/bool.jl:142", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.UnaryMinusBoolRationalComponents, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalBoolUnaryMinus_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-bool-wrapping-minus", juliaFile := "base/rational.jl",
    juliaFns := ["-%(x::Rational)"],
    statement := "Wrapping minus on every Rational{Bool} produces Rational{Int64}, with exact negated numerator and unchanged denominator because all Boolean inputs fit.",
    source := "base/rational.jl:413; base/bool.jl:143", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.WrappingMinusBoolRationalComponents, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalBoolWrappingMinus_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-bool-times-native", juliaFile := "base/rational.jl",
    juliaFns := ["*(x::Bool, y::T)::promote_type(Bool,T) where T<:Rational", "*(y::Rational, x::Bool)"],
    statement := "For every native integer component type and every raw rational input, multiplying by true preserves the input and multiplying by false returns normalized finite zero, in either argument order.",
    source := "base/rational.jl:495-500; base/number.jl:271,363", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.BoolNativeRationalMultiplication, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalBoolTimesNative_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-bool-times-bool", juliaFile := "base/rational.jl",
    juliaFns := ["*(x::Bool, y::T)::promote_type(Bool,T) where T<:Rational", "*(y::Rational, x::Bool)"],
    statement := "For all four raw Rational{Bool} component pairs, Bool multiplication preserves Rational{Bool}, returns the input for true, and returns false//true for false, in either order.",
    source := "base/rational.jl:495-500; base/bool.jl:140-143,170; base/number.jl:271,363", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.BoolBoolRationalMultiplication, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalBoolTimesBool_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-rem-integer-native", juliaFile := "base/rational.jl",
    juliaFns := ["rem(x::Rational, y::Integer)"],
    statement := "For every normalized native rational and native integer, rem preserves the exact truncating remainder and denominator whenever the checked product is representable and nonzero; failed promotion, product overflow and zero divisor/infinite input receive their respective InexactError, OverflowError and DivideError classes.",
    source := "base/rational.jl:460-466; base/int.jl:278-279", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RationalRemIntegerNativeCorrect, thm := some ``RemainingPart2.RationalRemIntegerNativeCorrect_proven,
    rprop := some ``Models1Group20.RationalRemIntegerNativeCorrectReasonable,
    rweaken := some ``Models1Group20.RationalRemIntegerNativeCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``RemainingPart2.RationalRemIntegerNativeCorrectReasonable_registered_proven },
  { id := "rational-mod-integer-native", juliaFile := "base/rational.jl",
    juliaFns := ["mod(x::Rational, y::Integer)"],
    statement := "For every normalized native rational and native integer, mod preserves the exact floor remainder and denominator whenever the checked product is representable and nonzero, with full conversion, overflow and zero-divisor exception coverage across mixed signedness.",
    source := "base/rational.jl:460-466; base/int.jl:335-351", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RationalModIntegerNativeCorrect, thm := some ``RemainingPart2.RationalModIntegerNativeCorrect_proven,
    rprop := some ``Models1Group20.RationalModIntegerNativeCorrectReasonable,
    rweaken := some ``Models1Group20.RationalModIntegerNativeCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``RemainingPart2.RationalModIntegerNativeCorrectReasonable_registered_proven },
  { id := "rational-integer-rem-rational-native", juliaFile := "base/rational.jl",
    juliaFns := ["rem(y::Integer, x::Rational)"],
    statement := "Native integer/rational rem returns the exact normalized truncating remainder for every finite nonzero rational divisor once checked multiplication fits; it classifies preceding conversion/overflow failures, zero divisor DivideError, and the source infinite-divisor ArgumentError.",
    source := "base/rational.jl:474-480; base/int.jl:278-279", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.IntegerRemRationalNativeCorrect, thm := some ``RemainingPart2.IntegerRemRationalNativeCorrect_proven,
    rprop := some ``Models1Group20.IntegerRemRationalNativeCorrectReasonable,
    rweaken := some ``Models1Group20.IntegerRemRationalNativeCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``RemainingPart2.IntegerRemRationalNativeCorrectReasonable_registered_proven },
  { id := "rational-integer-mod-rational-native", juliaFile := "base/rational.jl",
    juliaFns := ["mod(y::Integer, x::Rational)"],
    statement := "Native integer/rational mod returns the exact normalized floor remainder across all signedness and width pairs, with complete checked-conversion, product-overflow, zero-divisor and infinite-divisor error cases.",
    source := "base/rational.jl:474-480; base/int.jl:335-351", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.IntegerModRationalNativeCorrect, thm := some ``RemainingPart2.IntegerModRationalNativeCorrect_proven,
    rprop := some ``Models1Group20.IntegerModRationalNativeCorrectReasonable,
    rweaken := some ``Models1Group20.IntegerModRationalNativeCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``RemainingPart2.IntegerModRationalNativeCorrectReasonable_registered_proven },
  { id := "rational-native-complex-rational-equality", juliaFile := "base/rational.jl",
    juliaFns := ["==(z::Complex , x::Rational)"],
    statement := "For every native integer-component complex value and normalized native rational, equality holds exactly when the imaginary component is zero, the rational is finite, and the real component equals its mathematical value.",
    source := "base/rational.jl:583; doc/src/manual/complex-and-rational-numbers.md:177-248", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.NativeComplexRationalEquality, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20NativeComplexRationalEquality_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-native-complex-equality", juliaFile := "base/rational.jl",
    juliaFns := ["==(x::Rational, z::Complex )"],
    statement := "The reverse equality overload compares all represented native complex/rational values by the independent mathematical value condition, including rejection of nonreal complex values and infinite rationals.",
    source := "base/rational.jl:584; doc/src/manual/complex-and-rational-numbers.md:177-248", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RationalNativeComplexEquality, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RationalNativeComplexEquality_proven,
    notes := "Explicit specialization only; no whole-method coverage claim." },
  { id := "rational-gcdx-native", juliaFile := "base/rational.jl",
    juliaFns := ["gcdx(x::Rational, y::Rational)"],
    statement := "Every native component-type pair and normalized finite or infinite input pair has the source-ordered ArgumentError, InexactError, OverflowError or DomainError outcome, or a required successful normalized rational gcd with correctly typed direct coefficients or modular Bezout coefficients for the wrapped local-idiv inputs.",
    source := "base/rational.jl:650-655,662-674; base/intfuncs.jl:194-234,276-285", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.NativeRationalGcdxCorrect, thm := some ``RemainingPart2.NativeRationalGcdxCorrect_proven,
    rprop := some ``Models1Group20.NativeRationalGcdxCorrectReasonable,
    rweaken := some ``Models1Group20.NativeRationalGcdxCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``RemainingPart2.NativeRationalGcdxCorrectReasonable_registered_proven },
  { id := "rational-gcdx-idiv-native", juliaFile := "base/rational.jl",
    juliaFns := ["idiv(x, c) [local to gcdx(::Rational, ::Rational)]"],
    statement := "Every normalized native rational pair has ordered integer-division failures or a required successful local-idiv value equal to the product of mathematical truncating quotients modulo the actual promoted output width, including multiplication overflow.",
    source := "base/rational.jl:670; base/int.jl:275-276,353-358,1092-1100", status := .proven,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.NativeGcdxIdivCorrect, thm := some ``RemainingPart2.NativeGcdxIdivCorrect_proven,
    rprop := some ``Models1Group20.NativeGcdxIdivCorrectReasonable,
    rweaken := some ``Models1Group20.NativeGcdxIdivCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``RemainingPart2.NativeGcdxIdivCorrectReasonable_registered_proven }
]
  ++ JuliaLean.Proofs.base.rational.Models1Group20.roundedDivisionEntries
  ++ JuliaLean.Proofs.base.rational.Models1Group20.remainingEntries
  ++ JuliaLean.Proofs.base.rational.Models1Group20.remainingRangeEntries
  ++ JuliaLean.Proofs.base.rational.Models1Group20.complexPowerEntries

end JuliaLean.Proofs.base.rational
namespace JuliaLean.Proofs.base.rational

open JuliaLean.Registry

def entriesModels2Group10 : List Entry := [





  { id := "rational-checked-den-effects", juliaFile := "base/rational.jl", juliaFns := ["checked_den(::Type{T}, num::T, den::T) where T<:Integer",
      "checked_den(num::T, den::T) where T<:Integer"], statement := "Typed checked_den checks the sign result as Bool, retains selected errors and worlds, gives denominator negation priority, and delays its selected constructor until both required negations succeed. The same-type wrapper invokes its selected typed overload exactly once and preserves its recorded outcome and final world.", source := "base/rational.jl:20-27; internal type-check, exception-priority, call-count and effect-order invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.CheckedDenEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.checkedDenEffects_proven,
    notes := "All represented inputs, result types, mutable worlds and selected dispatch implementations remain unrestricted; no selected-callee correctness law is assumed." },


  { id := "rational-same-native", juliaFile := "base/rational.jl", juliaFns := ["Rational(n::T, d::T) where {T<:Integer}"], statement := "For every native component type and input pair, same-type Rational construction rejects zero/zero with ArgumentError, returns the mathematically reduced pair with nonnegative denominator whenever its sign-normalized components fit, and otherwise raises OverflowError; finite values and signed infinities are included.", source := "base/rational.jl:30-48; doc/src/manual/complex-and-rational-numbers.md:184-210,283-305", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalSameNative, thm := some ``Models2Group10.RationalSameNative_proven,
    rprop := some ``Models2Group10.RationalSameNativeReasonable,
    rweaken := some ``Models2Group10.RationalSameNativeReasonable_weaken,
    rstatus := .proven, rthm := some ``Models2Group10.RationalSameNativeReasonable_proven,
    notes := "Connects the native constructor to canonical gcd quotients, sign normalization and representability." },
  { id := "rational-same-effects", juliaFile := "base/rational.jl", juliaFns := ["Rational(n::T, d::T) where {T<:Integer}"], statement := "The selected Rational{T} constructor is called exactly once, and its failure preserves the exact error and resulting mutable world, for arbitrary Integer component representations and constructor dispatch implementations.", source := "base/rational.jl:48; dispatch-call-count and error/effect-preservation invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalSameEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalSameEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },



  { id := "rational-integer-effects", juliaFile := "base/rational.jl", juliaFns := ["Rational(n::Integer)"], statement := "For arbitrary stateful Integer dispatch, including one methods whose result type differs from the input, a failed one call preserves its exact error and world. One is invoked once and selected unsafe construction at most once, with both invoked once on success.", source := "base/rational.jl:50; dispatch-call-count and error/effect-preservation invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalIntegerEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalIntegerEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-divgcd-native-pair", juliaFile := "base/rational.jl", juliaFns := ["divgcd(x::TX, y::TY)::Tuple{TX, TY} where {TX<:Integer, TY<:Integer}"], statement := "For all ordered native integer type pairs and values, divgcd returns original-type components with coprime magnitudes, preserved respective signs, the same cross-product ratio and no increased magnitude. It fails exactly at the zero pair, raising DivideError.", source := "base/rational.jl:53-62; base/essentials.jl:652-667; doc/src/manual/mathematical-operations.md:624; independent reduced-pair invariant", status := .proven, prop := ``Models2Group10.DivgcdNativeReduction,
    thm := some ``Models2Group10.divgcdNativeReduction_proven,
    rprop := some ``Models2Group10.DivgcdNativeReductionReasonable,
    rweaken := some ``Models2Group10.DivgcdNativeReductionReasonable_weaken,
    rstatus := .proven, rthm := some ``Models2Group10.DivgcdNativeReductionReasonable_proven,
    notes := "The bridge to dgBits includes runtime type membership and both delayed return conversions." },
  { id := "rational-divgcd-effects", juliaFile := "base/rational.jl", juliaFns := ["divgcd(x::TX, y::TY)::Tuple{TX, TY} where {TX<:Integer, TY<:Integer}"], statement := "Across all selected callees and worlds, divgcd preserves first-magnitude and second-division failures, delays return conversion until both quotients exist, and obeys independent call-count and partial-order bounds. Base tuple conversion lets a later conversion exception take priority over an earlier malformed result; final type errors preserve completed conversion effects. Custom tuple conversion is selected before Base shortcuts and its wrong-type result raises TypeError.", source := "base/rational.jl:59-62; base/essentials.jl:652-667; base/ntuple.jl:65-73; doc/src/manual/conversion-and-promotion.md:101-109; independent effect-order and exception-priority invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.DivgcdEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.divgcdEffects_proven,
    rprop := some ``Models2Group10.DivgcdEffectsReasonable,
    rweaken := some ``Models2Group10.DivgcdEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``Models2Group10.DivgcdEffectsReasonable_proven,
    notes := "The theorem covers success and partial traces, including delayed element assertions and custom dispatch." },

  { id := "rational-exact-integers-effects", juliaFile := "base/rational.jl", juliaFns := ["//(n::Integer, d::Integer)"], statement := "For arbitrary stateful Integer constructor dispatch and unrestricted result types, exact division invokes the selected Rational constructor exactly once and preserves its failure's exact error and resulting mutable world.", source := "base/rational.jl:91; selected-constructor single-call and failure/effect-preservation invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.ExactIntegersEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.exactIntegersEffects_proven,
    notes := "Every represented type, input, world and selected constructor is quantified without correctness laws; call counters occur only in the specification." },
















  { id := "rational-array-exact-division-effects", juliaFile := "base/rational.jl", juliaFns := ["//(X::AbstractArray, y::Number)"], statement := "For all represented array/scalar handles and selected broadcast implementations, dotted exact division invokes broadcasted once with the fixed // function and original arguments, then materialize at most once on the exact resulting value after preparation. Success preserves the recorded materialize result; selected errors and final worlds are retained exactly, including custom eager broadcasting and materialization effects.", source := "base/rational.jl:154; base/broadcast.jl:783-805,859,921-922; doc/src/manual/interfaces.md:460-484,648-659; doc/src/manual/functions.md:1099-1105,1167-1169; independent argument/handle/outcome/world provenance and call-order invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.ArrayExactDivisionEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.arrayExactDivisionEffects_proven,
    notes := "The selected broadcasted and materialize calls retain unrestricted intermediate types, custom eager results, array handles, axes, aliases and mutable worlds without shape or allocator laws." },
  { id := "rational-read-effects", juliaFile := "base/rational.jl", juliaFns := ["read(s::IO, ::Type{Rational{T}}) where T<:Integer"], statement := "For all represented IO streams, Integer component descriptors, raw read returns, quotient methods, mutable worlds and errors, rational input reads the same stream/type at most twice and only then divides the actual first and second values in that order. Success performs both reads and one division and preserves its result/world; failure preserves the first exact error/world and call index, makes no later call, and retains prior IO effects.", source := "base/rational.jl:167-171; base/io.jl:237-243; independent read-argument, result, ordering and first-failure provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalReadEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalReadEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-write-effects", juliaFile := "base/rational.jl", juliaFns := ["write(s::IO, z::Rational)"], statement := "For every represented IO handle, raw Rational field pair, selected variadic writer, result type, mutable world and error type, rational output makes exactly one selected call on the original stream with the stored numerator and denominator in that order. Success preserves the actual result/world; failure preserves the exact exception and partial-output world, with no retry, normalization or rollback.", source := "base/rational.jl:172-174,361,384; base/io.jl:266-280; independent stored-field, single-call and outcome-provenance invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalWriteEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalWriteEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-parse-effects", juliaFile := "base/rational.jl", juliaFns := ["parse(::Type{Rational{T}}, s::AbstractString) where T<:Integer"], statement := "For every represented AbstractString input, valid Integer component descriptor, selected implementation, return carrier and mutable world, rational parsing preserves the exact literals, target and original singleton text; both annotated indices precede the startswith condition, optional chop precedes numerator parsing, and denominator parsing precedes the selected quotient. Intermediate results flow unchanged without parse-result assertions. Success preserves the chosen final result/world; the first selected failure or source condition TypeError preserves its world and call index and prevents later calls.", source := "base/rational.jl:175-187; doc/src/devdocs/boundscheck.md:11-36,126; independent selected-call/literal/target/result/order and failure-provenance invariants",
    status := .proven, prop := ``Models2Group10.RationalParseEffects,
    thm := some ``Models2Group10.rationalParseEffects_proven,
    rprop := some ``Models2Group10.RationalParseEffectsReasonable,
    rweaken := some ``Models2Group10.RationalParseEffectsReasonable_weaken,
    rstatus := .proven, rthm := some ``Models2Group10.rationalParseEffectsReasonable_proven,
    notes := "The effect contract already keeps every selected callee and represented input unrestricted, so both tiers use the same proposition." },

  { id := "rational-conversion-effects", juliaFile := "base/rational.jl", juliaFns := ["Rational{T}(x::Rational) where T<:Integer"], statement := "For arbitrary selected conversion/construction and worlds, original numerator conversion has first error priority, two explicit conversions precede successful storage, and the selected final result/world or immutable first exception/world is preserved without later selected calls.", source := "base/rational.jl:190-192; independent counts, dependencies and outcome provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalConversionEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalConversionEffects_proven,
    notes := "Original targets, changing converted values, mutation and arbitrary final results remain unrestricted; no selected-callee correctness laws are assumed." },

  { id := "rational-typed-integer-rational-effects", juliaFile := "base/rational.jl", juliaFns := ["Rational{T}(x::Integer) where T<:Integer"], statement := "Arbitrary selected methods retain first input-constructor failure priority, one between conversions, storage last, and exact final result/world or immutable first error/world without later calls.", source := "base/rational.jl:193-195; independent counts, dependencies and outcome provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.TypedIntegerRationalEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.typedIntegerRationalEffects_proven,
    notes := "Type-changing effectful calls and arbitrary results remain unrestricted; private observation state records counts and first failure without imposing callee laws." },
  { id := "rational-bool-native", juliaFile := "base/rational.jl", juliaFns := ["Bool(x::Rational)"], statement := "For every native Integer component type and every raw Rational value, Bool returns false exactly for stored 0/1, true exactly for stored 1/1, and raises the Bool InexactError exactly otherwise. Unsafe unreduced values, zero denominators and 0/0 are included.", source := "base/rational.jl:199-200,514; actual installed heterogeneous integer equality and Rational/Integer equality", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalBoolNative, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalBoolNative_proven, notes := "Proved for the complete represented domain." },
  { id := "rational-bool-effects", juliaFile := "base/rational.jl", juliaFns := ["Bool(x::Rational)"], statement := "For every selected equality implementation and state, Rational Bool conversion retains the original Rational and native Int64 literals, checks each predicate at its conditional, short-circuits after a true zero comparison, preserves selected exceptions and worlds, and raises only the source condition TypeError or final Bool InexactError locally.", source := "base/rational.jl:199-200; base/boot.jl:539-543; independent call-count, argument identity, lazy dependency and outcome/world provenance invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalBoolEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalBoolEffects_proven, notes := "All selected equality callbacks are quantified without correctness laws. Both conditional Bool assertions are explicit; no early second comparison, component-typed literal replacement or callback for the known InexactError constructor. Existing JlError preserves class and function name only. No proofs. Compiler unavailable: unchecked." },
  { id := "rational-integer-from-rational-native", juliaFile := "base/rational.jl", juliaFns := ["(::Type{T})(x::Rational) where {T<:Integer}"], statement := "For every native Integer target/source and every raw Rational value, conversion succeeds exactly when its stored denominator is one and its original numerator fits the target, preserving that numerator. All remaining cases raise InexactError; a nonunit denominator uses the original target's type name.", source := "base/rational.jl:201-202,396; base/runtime_internals.jl:487; base/int.jl:83-159; actual installed integer equality and conversion", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.IntegerFromRationalNative, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.integerFromRationalNative_proven,
    notes := "Includes all raw native field/type pairs, unsafe unreduced values, zero denominators, 0/0 and range errors; target names use immutable IntTy.name metadata." },
  { id := "rational-integer-from-rational-effects", juliaFile := "base/rational.jl", juliaFns := ["(::Type{T})(x::Rational) where {T<:Integer}"], statement := "For every selected integrality, conversion and Symbol-returning name implementation, Integer conversion checks the predicate, chooses exactly one lazy branch, preserves the original target and numerator, enforces the explicit returned-value assertion, and retains selected errors/worlds or the locally constructed target-named InexactError.", source := "base/rational.jl:201-202; base/runtime_internals.jl:470-488; base/boot.jl:539-543; independent count, branch-exclusion, argument, result, first-error and world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.IntegerFromRationalEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.integerFromRationalEffects_proven,
    notes := "Arbitrary selected effects and malformed predicate/conversion returns are included. The documented Symbol-returning nameof protocol uses the shared String representation; InexactError construction preserves its class and target name." },
  { id := "rational-abstract-float-effects", juliaFile := "base/rational.jl", juliaFns := ["AbstractFloat(x::Rational)"], statement := "For every raw Rational field pair, selected float/division implementation, represented return type and mutable world, numerator conversion precedes denominator conversion and division receives their actual values in order. Success retains the accepted division result/world after the actual AbstractFloat assertion. The first selected failure or final wrong-type TypeError retains its world and prevents later calls.", source := "base/rational.jl:204; doc/src/manual/complex-and-rational-numbers.md:246-280; independent argument/order/result/error/world and final-assertion invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalAbstractFloatEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalAbstractFloatEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-typed-float-effects", juliaFile := "base/rational.jl", juliaFns := ["(::Type{T})(x::Rational{S}) where T<:AbstractFloat where S"], statement := "For every represented AbstractFloat target, Rational component descriptor, raw field pair, selected implementation and mutable world, promotion receives the original target/source descriptors first. Both component conversions use its actual result in numerator/denominator order, division receives their actual values, and final conversion uses the original target and actual quotient. Success preserves the accepted final result/world; the first selected failure or final ::T TypeError preserves its world and call-prefix index.", source := "base/rational.jl:205-208; doc/src/manual/conversion-and-promotion.md:101-127,203-240; independent descriptor/field/result/order and error/world invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalTypedFloatEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalTypedFloatEffects_proven,
    notes := "Promotion and all conversion/division calls retain arbitrary results and effects. The installed final type assertion follows conversion to the original target; no numerical or selected-callee laws are assumed." },
  { id := "rational-big-effects", juliaFile := "base/rational.jl", juliaFns := ["big(q::Rational)"], statement := "For every selected big and unsafe_rational implementation, Rational big conversion reads its actual numerator then denominator, completes both ordered conversions before construction, and passes their exact returned values. The final selected result or first selected exception is retained with its world, with no later calls after failure.", source := "base/rational.jl:226,361,384; base/gmp.jl:475-492; independent call limits, argument/result dependencies, first-error index and world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalBigEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalBigEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-complex-rational-big-effects", juliaFile := "base/rational.jl", juliaFns := ["big(z::Complex{<:Rational{<:Integer}})"], statement := "For every represented Integer component and selected target-constructor implementation, complex Rational big conversion invokes exactly once the fixed Complex{Rational{BigInt}} constructor with the complete original input, retaining its actual result or exception and final world.", source := "base/rational.jl:228; base/gmp.jl:475-492; independent descriptor/input identity, exactly-once and outcome/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.BigComplexRationalEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.bigComplexRationalEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-float-promotion-effects", juliaFile := "base/rational.jl", juliaFns := ["promote_rule(::Type{Rational{T}}, ::Type{S}) where {T<:Integer,S<:AbstractFloat}"], statement := "For all represented Integer and AbstractFloat type descriptors, selected promote_type implementations, arbitrary result carriers, mutable worlds and errors, rational/float promotion makes exactly one selected call with the original Rational component descriptor T followed by the original float descriptor S. It preserves the actual success result/world or first error/world/call index, without wrapping, asserting, retrying or rolling back.", source := "base/rational.jl:232; independent descriptor-argument, single-call and actual-outcome provenance invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalFloatPromotionEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalFloatPromotionEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-rationalize-real-default-effects", juliaFile := "base/rational.jl", juliaFns := ["rationalize(x::Real; kvs...)"], statement := "For every represented Real input, collected keyword bundle and selected typed scalar implementation, default rationalize forwards exactly once to the Int64 target with the original input and unchanged keywords, preserving the actual selected result or exception and final world.", source := "base/rational.jl:321; doc/src/manual/functions.md:849-860; independent fixed-target, input/keyword identity, exactly-once and outcome/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalizeRealDefaultEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalizeRealDefaultEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-rationalize-complex-typed-effects", juliaFile := "base/rational.jl", juliaFns := ["rationalize(::Type{T}, x::Complex; kvs...) where {T<:Integer}"], statement := "For every Integer target, Complex Real-component input, collected keyword bundle and selected implementation, typed complex rationalization calls the scalar method on the real then imaginary field with the same original target and keywords. Construction receives both actual results only after both calls finish; its actual result or the first selected exception/world is retained.", source := "base/rational.jl:322; base/complex.jl:13-16; doc/src/manual/functions.md:849-860; independent bounded counts, keyword/target/field identities, result dependencies and first-error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalizeComplexEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalizeComplexEffects_proven, notes := "Actual installed Complex fields; scalar dispatch depends on unfixed Real components and Integer target, and final Complex constructor dispatch depends on actual unfixed scalar results. Keywords are valid already-collected immutable data, not a callable implementation. Arbitrary effects, aliases, errors and changing intermediate/final types remain represented; no numeric law, native-only specialization, purity premise or proof. Shared observer helpers also support source323. Compiler unavailable: unchecked." },
  { id := "rational-rationalize-complex-default-effects", juliaFile := "base/rational.jl", juliaFns := ["rationalize(x::Complex; kvs...)"], statement := "For every Complex Real-component input, collected keyword bundle and selected implementation, default complex rationalization uses Int64 on both ordered scalar calls, preserves original fields and complete keywords, constructs only from their actual returned values, and retains the constructor result or first selected exception with its final world.", source := "base/rational.jl:323; doc/src/manual/functions.md:849-860; independent fixed-target, bounded-count, field/keyword identity, result-order and first-error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalizeComplexDefaultEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalizeComplexDefaultEffects_proven, notes := "The complete own body makes two distinct scalar calls with fixed Int64, rather than dispatching through the typed Complex wrapper. Shared RationalizeComplexOps and private observer helpers from source322 retain arbitrary Real components, changing results, effects and aliases. No keyword filtering/default expression, numeric correctness law, native-only premise or proof is introduced. Compiler unavailable: unchecked." },

  { id := "rational-rationalize-rational-keywords-effects", juliaFile := "base/rational.jl", juliaFns := ["rationalize(x::Rational{T}; kvs...) where {T<:Integer}"], statement := "For every represented Integer component descriptor, raw Rational value, collected keyword bundle, selected typed rationalization implementation and mutable world, the wrapper calls exactly once with original T, complete original value and unchanged keywords, preserving the actual selected success result/world or first exception/world/index.", source := "base/rational.jl:325; doc/src/manual/functions.md:849-860; independent original-descriptor/input/keyword, exactly-once and outcome/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalizeRationalKeywordsEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalizeRationalKeywordsEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },


  { id := "rational-rationalize-integer-default-effects", juliaFile := "base/rational.jl", juliaFns := ["rationalize(x::Integer; kvs...)"], statement := "For every Integer value, collected keyword bundle and selected Rational constructor, default integer rationalization constructs once from the original value and retains the actual selected result or exception with its final world. Changing the ignored keyword bundle cannot affect the outcome or world.", source := "base/rational.jl:334; doc/src/manual/functions.md:849-860; independent argument identity, exactly-once, outcome/world provenance and keyword independence", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalizeIntegerDefaultEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalizeIntegerDefaultEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-integer-like-denominator-effects", juliaFile := "base/rational.jl", juliaFns := ["denominator(x::Union{Integer,Complex{<:Integer}})"], statement := "For every represented Integer or Complex-of-Integer value and selected one implementation, denominator invokes that method exactly once on the complete original input and preserves its actual success result/world or first exception/world/index, including changed result types and mutable handles.", source := "base/rational.jl:369-383; independent exactly-once, original-argument and outcome/world invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.IntegerLikeDenominatorEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.integerLikeDenominatorEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },

  { id := "rational-sign-effects", juliaFile := "base/rational.jl", juliaFns := ["sign(x::Rational)"], statement := "For every raw Rational value and selected sign/oftype implementation, sign evaluates the original numerator once, then passes the actual result and complete original Rational to selected oftype. It preserves the final selected result or first selected exception with its world and stopping call index.", source := "base/rational.jl:387; base/essentials.jl:718; independent argument, result, bounded-call, data-dependency and first-error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalSignEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalSignEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-signbit-native", juliaFile := "base/rational.jl", juliaFns := ["signbit(x::Rational)"], statement := "For every native Integer component and every raw Rational field pair, signbit using actual native integer dispatch returns true exactly when the stored numerator is mathematically negative, regardless of the denominator.", source := "base/rational.jl:388; base/int.jl:183-184; actual installed signbit and independent integer comparison", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalSignbitNative, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalSignbitNative_proven, notes := "Proved for the complete represented domain." },
  { id := "rational-signbit-effects", juliaFile := "base/rational.jl", juliaFns := ["signbit(x::Rational)"], statement := "For every selected component signbit implementation and raw Rational, the wrapper calls once with the original numerator and retains the actual unrestricted result or exception/world. Changing only the denominator cannot change that outcome or final world from the same initial world.", source := "base/rational.jl:388; independent exactly-once, numerator/result/world provenance and two-input denominator independence", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalSignbitEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalSignbitEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-abs-effects", juliaFile := "base/rational.jl", juliaFns := ["abs(x::Rational)"], statement := "For every raw Rational and selected checked_abs/unsafe_rational implementations, absolute value checks the original numerator once before construction, passes the actual returned numerator with the untouched original denominator, and retains the final selected result or first selected exception/world with no later calls.", source := "base/rational.jl:390; independent bounded counts, actual numerator/denominator/result dependencies and first-error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalAbsEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalAbsEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-signed-minimum-effects", juliaFile := "base/rational.jl", juliaFns := ["typemin(::Type{Rational{T}}) where {T<:Signed}"], statement := "For every admitted Signed component target and selected implementation, rational typemin evaluates one, negates its actual result, then evaluates zero before typed unsafe construction. Every target is original; construction receives actual values in order. Independent bounds and prerequisite counts preserve source ordering, and actual success/result/world or the first selected exception/world/index is retained.", source := "base/rational.jl:392; independent target, value-dependency, count/order and first-error/world invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalSignedMinimumEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalSignedMinimumEffects_proven, notes := "Selected calls depend on unfixed Signed target or actual intermediate result types. The explicit target-bearing unsafe constructor is distinct from typemin. Arbitrary effects, changing result types, aliases and errors remain represented without native constants, normalization assumptions or callee laws. Historical extrema model/properties remain unchanged. No proof; compiler unavailable: unchecked." },
  { id := "rational-integer-minimum-effects", juliaFile := "base/rational.jl", juliaFns := ["typemin(::Type{Rational{T}}) where {T<:Integer}"], statement := "For every admitted Integer target and selected implementation of the fallback method, rational typemin evaluates zero before one and then invokes typed unsafe construction on the original target and actual ordered values. Independent count, target, dependency and outcome invariants preserve the selected result/world or first exception/world/index without further calls.", source := "base/rational.jl:393; independent target identity, bounded-call, prerequisite and result/error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalIntegerMinimumEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalIntegerMinimumEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-integer-maximum-effects", juliaFile := "base/rational.jl", juliaFns := ["typemax(::Type{Rational{T}}) where {T<:Integer}"], statement := "For every admitted Integer target and selected implementation, rational typemax evaluates one before zero and passes both actual results in order with the original target to typed unsafe construction. Independent call and argument invariants retain its actual result/world or first selected exception/world/index, including type-changing and effectful custom methods.", source := "base/rational.jl:394; independent target identity, ordered prerequisites, actual values and outcome/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalIntegerMaximumEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalIntegerMaximumEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-isinteger-native", juliaFile := "base/rational.jl", juliaFns := ["isinteger(x::Rational)"], statement := "For every native Integer component width and every raw Rational pair, isinteger returns true exactly when its stored denominator is one, independent of its numerator and without first normalizing unsafe nonreduced pairs.", source := "base/rational.jl:396; actual installed mixed Integer equality against native Int64 one", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalIsIntegerNative, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalIsIntegerNative_proven, notes := "Proved for the complete represented domain." },
  { id := "rational-isinteger-effects", juliaFile := "base/rational.jl", juliaFns := ["isinteger(x::Rational)"], statement := "For every selected equality implementation and raw Rational input, one call compares the actual stored denominator with Int64 one and preserves its unrestricted return or exception/world. Changing only the numerator cannot change the result, exception or world.", source := "base/rational.jl:396; independent literal/field argument, exactly-once, outcome/world and numerator-independence invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalIsIntegerEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalIsIntegerEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-ispow2-native", juliaFile := "base/rational.jl", juliaFns := ["ispow2(x::Rational)"], statement := "For every native Integer component type and every raw Rational pair, actual native ispow2/Bool-& dispatch returns true exactly when both stored fields are positive integer powers of two.", source := "base/rational.jl:397; base/intfuncs.jl:624; base/bool.jl:14; independent mathematical powers-of-two characterization", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalPow2Native, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalPow2Native_proven, notes := "Actual installed native predicates and Bool bitwise operation, with full raw-field domain and no normalization/purity/callee law. Compiler unavailable: unchecked." },
  { id := "rational-ispow2-effects", juliaFile := "base/rational.jl", juliaFns := ["ispow2(x::Rational)"], statement := "For all selected component predicates and bitwise-& implementations, Rational ispow2 eagerly evaluates numerator then denominator predicates even for false or non-Bool first results, then passes their actual values to &. It preserves the selected result or first selected error/world and performs no absent Bool assertion.", source := "base/rational.jl:397; independent eager second-error, argument/result dependencies, bounded counts and first-error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalPow2Effects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalPow2Effects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-unary-plus-effects", juliaFile := "base/rational.jl", juliaFns := ["+(x::Rational)"], statement := "For every raw Rational and selected unary-plus/unsafe-constructor implementations, unary plus is actually called once on the original numerator before construction with its actual changing result and original denominator. The actual constructor result/world or first selected exception/world/index is retained.", source := "base/rational.jl:399; base/bool.jl:140; independent argument, bounded-call, actual intermediate/output and first-error/world invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalPlusEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalPlusEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-generic-negate-effects", juliaFile := "base/rational.jl", juliaFns := ["-(x::Rational)"], statement := "For every represented input and selected operation of the declared generic Rational negation method, unary minus is called once on the original numerator before selected unsafe construction with its actual changing result and original denominator. The actual final result/world or first selected exception/world/index is retained.", source := "base/rational.jl:400; base/bool.jl:142; independent bounded-call, original-field, actual intermediate/output and first-error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalNegateEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalNegateEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-unsigned-negation-effects", juliaFile := "base/rational.jl", juliaFns := ["-(x::Rational{T}) where T<:Unsigned"], statement := "For every represented Unsigned component target, raw Rational and selected zero/inequality implementation, zero receives the original target and inequality compares the original numerator with that actual result. False returns the original Rational; true raises the fixed unsigned-negation OverflowError; a non-Bool result raises TypeError after comparison effects. First selected failures retain their exact exception/world/index.", source := "base/rational.jl:408-411,236; installed throwNegateUnsignedSource and Bool assertion; independent target/value, bounded-count and branch/error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalUnsignedNegationEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalUnsignedNegationEffects_proven, notes := "Unfixed Unsigned families, changing zero result types, actual != dispatch and non-Bool results remain represented. The known throw is the installed source236 model, lifted only into ArrayError. Successful return is the complete original Rational with all raw fields/handles; no storage or denominator normalization occurs. No native-only, numerical/purity/callee law or proof. Compiler unavailable: unchecked." },
  { id := "rational-wrapping-negation-effects", juliaFile := "base/rational.jl", juliaFns := ["-%(x::Rational)"], statement := "For every raw Rational and selected wrapping-minus/unsafe-constructor implementation, wrapping negation runs once on the original numerator before construction on its actual returned value and original denominator. The actual final result/world or first selected exception/world/index is retained, including type-changing custom and Boolean components.", source := "base/rational.jl:413; base/bool.jl:143; independent original-field, actual-result, ordered-call and first-error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalWrappingNegationEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalWrappingNegationEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },




  { id := "rational-integer-generated-effects", juliaFile := "base/rational.jl", juliaFns := ["+(x::Rational, y::Integer)", "-(x::Rational, y::Integer)", "rem(x::Rational, y::Integer)", "mod(x::Rational, y::Integer)"], statement := "For all four generated Rational/Integer operations and every raw Rational, scalar Integer, selected implementation and world, the checked denominator/scalar product precedes the exact generated operation on original numerator and actual product. Its actual result and original denominator reach unsafe construction, preserving the constructor result/world or first selected exception/world/index.", source := "base/rational.jl:460-466 including generator mapping; independent function-token, original-operand, actual-result, call-order and error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalIntegerScalarEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalIntegerScalarEffects_proven, notes := "The fixed token maps public +/- to checked_add/checked_sub and preserves rem/mod. Checked product, arithmetic result and final result have distinct carriers; no forced common promotion, same-signedness restriction or native-only specialization. All selected effects and heterogeneous return types remain explicit. No callee correctness laws or proofs. Compiler unavailable: unchecked." },
  { id := "rational-integer-rational-checked-effects", juliaFile := "base/rational.jl", juliaFns := ["+(y::Integer, x::Rational)", "-(y::Integer, x::Rational)"], statement := "For both generated Integer/Rational add and subtract methods, every selected implementation first checks the original denominator times the original Integer, then combines that actual product with the original numerator using the correct fixed checked operator, then invokes unsafe construction with the actual result and original denominator. Actual result/world or first selected error/world/index is preserved.", source := "base/rational.jl:469-471; generator467-473; independent operator/operand, actual-value, call-order and first-error/world invariants", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.IntegerRationalCheckedEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.integerRationalCheckedEffects_proven, notes := "Product, combined numerator and final result carriers are unrestricted; no common promotion, native-only assumption, arithmetic correctness law or normalization premise. Both generated bodies have fixed operator tokens. Shared IntegerRationalOperation observation helpers are specification-only and also support source476. No proofs; compiler unavailable: unchecked." },
  { id := "rational-integer-rational-remainder-effects", juliaFile := "base/rational.jl", juliaFns := ["rem(y::Integer, x::Rational)", "mod(y::Integer, x::Rational)"], statement := "For both generated Integer/Rational rem and mod methods, checked multiplication of original denominator and Integer precedes the correct fixed remainder operation on actual product and original numerator. Normal Rational construction then receives its actual heterogeneous result and original denominator, preserving the selected result/world or first exception/world/index.", source := "base/rational.jl:476-478; generator474-480; independent operator/operand identity, actual-result, count/order and failure/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.IntegerRationalRemainderEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.integerRationalRemainderEffects_proven, notes := "Heterogeneous rem/mod are not replaced by common-type promotion, and normal Rational construction is not replaced by unsafe storage. Uses fixed RationalRemainderOperator identities from source453 and private IntegerRationalOperation observations from source469. All raw inputs and selected effects/type changes are admitted without numeric/callee laws. No proofs; compiler unavailable: unchecked." },



  { id := "rational-bool-right-effects", juliaFile := "base/rational.jl", juliaFns := ["*(y::Rational, x::Bool)"], statement := "For every raw Rational, Boolean and selected Bool-left multiplication implementation, the right-Bool wrapper calls once with original Bool then original Rational and retains the actual unrestricted result or exception and final world.", source := "base/rational.jl:500; independent original-argument/order, exactly-once and actual result/error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalBoolRightEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalBoolRightEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-slash-union-effects", juliaFile := "base/rational.jl", juliaFns := ["/(x::Rational, y::Union{Rational, Integer})"], statement := "For every raw Rational and admitted Rational-or-Integer divisor, slash invokes the distinct selected exact-division method exactly once with both original operands in order and retains its actual unrestricted result or exception/world.", source := "base/rational.jl:501; independent original-argument/order, exactly-once and actual result/error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalSlashUnionEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalSlashUnionEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-integer-rational-slash-effects", juliaFile := "base/rational.jl", juliaFns := ["/(x::Integer, y::Rational)"], statement := "For every Integer and raw Rational, slash calls the distinct selected exact-division method once on original Integer then original Rational, retaining its actual changing result or exception and final world.", source := "base/rational.jl:502; independent original-argument/order, exactly-once and actual result/error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.IntegerRationalSlashEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.integerRationalSlashEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-inverse-effects", juliaFile := "base/rational.jl", juliaFns := ["inv(x::Rational{T}) where {T}"], statement := "For every raw Rational and selected checked_den implementation, inverse passes actual original denominator then numerator exactly once and preserves the actual unrestricted result or exception and final world.", source := "base/rational.jl:503; independent original-argument/order, exactly-once and actual result/error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalInverseEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalInverseEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-fma-effects", juliaFile := "base/rational.jl", juliaFns := ["fma(x::Rational, y::Rational, z::Rational)"], statement := "For every raw Rational triple and arbitrary selected multiplication/addition, original x/y multiply once and their actual changing result reaches addition with original z once, only after multiplication completes. Success retains actual addition result/world; either first error retains its world/index and stops all later calls. No numeric fusion or rounding law is assumed.", source := "base/rational.jl:505; independent original-operand, actual-product, call-time prerequisite and first-outcome/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalFmaEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalFmaEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-equality-effects", juliaFile := "base/rational.jl", juliaFns := ["==(x::Rational, y::Rational)"], statement := "For every raw Rational pair and selected equality/& implementation, original denominator equality runs first and numerator equality runs eagerly after every successful first result, including false or non-Bool. The actual ordered comparison results reach selected &, preserving its result/world or the first selected exception/world/index. No Bool assertion or normalization is introduced.", source := "base/rational.jl:507; independent actual argument pairs, changing return values, bounded/prerequisite counts and first-error/world provenance", status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models2Group10.RationalEqualityEffects, thm := some ``JuliaLean.Proofs.base.rational.Models2Group10.rationalEqualityEffects_proven, notes := "Proved for the complete represented domain; no selected-callee correctness law is assumed." },
  { id := "rational-identity-value", juliaFile := "base/rational.jl",
    juliaFns := ["Rational(x::Rational)"],
    statement := "Rational construction from a Rational preserves its canonical finite value.",
    source := "base/rational.jl:197-197 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.identityValue, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.identityValue_proven },
  { id := "rational-integer-numerator-value", juliaFile := "base/rational.jl",
    juliaFns := ["numerator(x::Union{Integer,Complex{<:Integer}})"],
    statement := "Integer and complex-integer numerators preserve their integer coordinates.",
    source := "base/rational.jl:360-360 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.integerNumeratorValue, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.integerNumeratorValue_proven },
  { id := "rational-integer-equality-selected", juliaFile := "base/rational.jl",
    juliaFns := ["==(x::Rational, y::Integer )"],
    statement := "Integer equality has its exact numeric meaning and preserves the first selected error and completed state changes.",
    source := "base/rational.jl:514-514 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.integerEquality, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.integerEquality_proven },
  { id := "rational-integer-left-equality-selected", juliaFile := "base/rational.jl",
    juliaFns := ["==(x::Integer , y::Rational)"],
    statement := "Reverse integer equality has its exact numeric meaning and preserves the selected error and state.",
    source := "base/rational.jl:515-515 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.integerEqualityReverse, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.integerEqualityReverse_proven },
  { id := "rational-integer-less-selected", juliaFile := "base/rational.jl",
    juliaFns := ["<( x::Rational, y::Integer )"],
    statement := "Strict rational/integer comparison has its exact numeric meaning and never evaluates the relation after widened multiplication fails.",
    source := "base/rational.jl:516-516 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.lessInteger, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.lessInteger_proven },
  { id := "rational-integer-left-less-selected", juliaFile := "base/rational.jl",
    juliaFns := ["<( x::Integer , y::Rational)"],
    statement := "Strict integer/rational comparison has its exact numeric meaning and retains a widened-product failure with its final state.",
    source := "base/rational.jl:517-517 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.integerLess, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.integerLess_proven },
  { id := "rational-integer-less-equal-selected", juliaFile := "base/rational.jl",
    juliaFns := ["<=(x::Rational, y::Integer )"],
    statement := "Nonstrict rational/integer comparison retains exact numeric comparisons and multiplication-failure priority.",
    source := "base/rational.jl:518-518 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.lessEqualInteger, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.lessEqualInteger_proven },
  { id := "rational-integer-left-less-equal-selected", juliaFile := "base/rational.jl",
    juliaFns := ["<=(x::Integer , y::Rational)"],
    statement := "Nonstrict integer/rational comparison retains exact numeric comparisons and multiplication-failure priority.",
    source := "base/rational.jl:519-519 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.integerLessEqual, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.integerLessEqual_proven },
  { id := "rational-float-equality-reverse-selected", juliaFile := "base/rational.jl",
    juliaFns := ["==(q::Rational, x::AbstractFloat)"],
    statement := "Reverse float equality retains the finite dyadic comparison contract and selected errors with their state.",
    source := "base/rational.jl:529-529 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.floatEqualityReverse, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.floatEqualityReverse_proven },
  { id := "rational-complex-equality-selected", juliaFile := "base/rational.jl",
    juliaFns := ["==(z::Complex , x::Rational)"],
    statement := "Complex equality has the exact real-value contract and evaluates the real getter eagerly after any successful isreal result.",
    source := "base/rational.jl:583-583 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.complexEquality, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.complexEquality_proven },
  { id := "rational-complex-equality-reverse-selected", juliaFile := "base/rational.jl",
    juliaFns := ["==(x::Rational, z::Complex )"],
    statement := "Reverse complex equality retains exact real-value equality and the eager real-getter error even after a false first result.",
    source := "base/rational.jl:584-584 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.complexEqualityReverse, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.complexEqualityReverse_proven },
  { id := "rational-compatibility-division-selected", juliaFile := "base/rational.jl",
    juliaFns := ["div(x::T, y::T, r::RoundingMode) where {T<:Rational}"],
    statement := "Compatibility division retains the mathematical rounded quotient and the exact selected invoke error and final state.",
    source := "base/rational.jl:602-603 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.compatibilityDivision, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.compatibilityDivision_proven },
  { id := "rational-default-division-selected", juliaFile := "base/rational.jl",
    juliaFns := ["div(x::$S, y::$T)"],
    statement := "Default division rounds toward zero for all generated argument combinations and preserves selected errors and state.",
    source := "base/rational.jl:606-606 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.defaultDivision, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.defaultDivision_proven },
  { id := "rational-default-floor-selected", juliaFile := "base/rational.jl",
    juliaFns := ["fld(x::$S, y::$T)"],
    statement := "Default floor division rounds downward for all generated argument combinations and preserves selected errors and state.",
    source := "base/rational.jl:607-607 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.defaultFloor, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.defaultFloor_proven },
  { id := "rational-default-ceiling-selected", juliaFile := "base/rational.jl",
    juliaFns := ["cld(x::$S, y::$T)"],
    statement := "Default ceiling division rounds upward for all generated argument combinations and preserves selected errors and state.",
    source := "base/rational.jl:608-608 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.defaultCeiling, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.defaultCeiling_proven },
  { id := "rational-default-rounding-selected", juliaFile := "base/rational.jl",
    juliaFns := ["round(x::Rational, r::RoundingMode=RoundNearest)"],
    statement := "Default rational rounding retains the mathematical rounding contract and exact selected errors with their final state.",
    source := "base/rational.jl:612-612 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .refuted, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.defaultRounding, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.defaultRounding_refuted,
    rprop := some ``JuliaLean.Proofs.base.rational.MethodContracts.defaultRoundingReasonable,
    rweaken := some ``JuliaLean.Proofs.base.rational.MethodContracts.defaultRoundingReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.Proofs.base.rational.MethodContracts.defaultRoundingReasonable_refuted,
    issue := "PR #34658 (closed, related): JuliaLang/julia unsigned infinity round OverflowError" },
  { id := "rational-number-power-exponent-effects", juliaFile := "base/rational.jl",
    juliaFns := ["^(x::Number, y::Rational)"],
    statement := "A failed rational-exponent quotient prevents exponentiation and retains the actual exception and completed state changes.",
    source := "base/rational.jl:632-632 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.numberPower, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.numberPower_proven },
  { id := "rational-float-power-exponent-effects", juliaFile := "base/rational.jl",
    juliaFns := ["^(x::T, y::Rational) where {T<:AbstractFloat}"],
    statement := "A failed rational-exponent conversion prevents exponentiation and retains its actual exception and final state.",
    source := "base/rational.jl:633-633 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.floatPower, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.floatPower_proven },
  { id := "rational-complex-power-exponent-effects", juliaFile := "base/rational.jl",
    juliaFns := ["^(z::Complex{T}, p::Rational) where {T<:Real}"],
    statement := "A failed one(T) call prevents every subsequent exponent-preparation and power call, retaining the exception and final state.",
    source := "base/rational.jl:634-634 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.complexPower, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.complexPower_proven },
  { id := "rational-zero-denominator-independent", juliaFile := "base/rational.jl",
    juliaFns := ["iszero(x::Rational)"],
    statement := "The zero test is independent of the denominator and characterizes zero native numerators.",
    source := "base/rational.jl:641-641 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.zeroValue, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.zeroValue_proven },
  { id := "rational-one-eager-predicate-effects", juliaFile := "base/rational.jl",
    juliaFns := ["isone(x::Rational)"],
    statement := "Rational isone evaluates its denominator predicate after every successful numerator predicate, retaining the second error and state.",
    source := "base/rational.jl:642-642 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.oneEffects, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.oneEffects_proven },
  { id := "rational-interpolation-left-error-priority", juliaFile := "base/rational.jl",
    juliaFns := ["lerpi(j::Integer, d::Integer, a::Rational, b::Rational)"],
    statement := "Interpolation preserves a left-quotient failure and its state without evaluating any operation on the right operand.",
    source := "base/rational.jl:644-646 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.interpolation, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.interpolation_proven },
  { id := "rational-floating-type-selected", juliaFile := "base/rational.jl",
    juliaFns := ["float(::Type{Rational{T}}) where {T<:Integer}"],
    statement := "Native rational floating types are Float64; arbitrary selected floating-type failures retain their exact error and state.",
    source := "base/rational.jl:648-648 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.floatingType, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.floatingType_proven },
  { id := "rational-complex-equality-recursive-cycle", juliaFile := "base/rational.jl", juliaFns := ["==(z::Complex , x::Rational)"],
    statement := "Same-method reentry through a type-changing selected result can diverge; a repeated identity cycle has no finite result.",
    source := "base/rational.jl:583", status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.complexEqualityCycle, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.complexEqualityCycle_proven,
    notes := "A more-specific real method for Complex over a custom Real component can return the original Complex and reselect this equality method." },
  { id := "rational-number-power-recursive-cycle", juliaFile := "base/rational.jl", juliaFns := ["^(x::Number, y::Rational)"],
    statement := "Same-method reentry through a type-changing selected result can diverge; a repeated identity cycle has no finite result.",
    source := "base/rational.jl:632", status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.numberPowerCycle, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.numberPowerCycle_proven },
  { id := "rational-float-power-recursive-cycle", juliaFile := "base/rational.jl", juliaFns := ["^(x::T, y::Rational) where {T<:AbstractFloat}"],
    statement := "Same-method reentry through a type-changing selected result can diverge; a repeated identity cycle has no finite result.",
    source := "base/rational.jl:633", status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.floatPowerCycle, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.floatPowerCycle_proven,
    notes := "The call site does not assert the result type of custom conversion. The cycle uses a custom convert that returns the original Rational." },
  { id := "rational-complex-power-recursive-cycle", juliaFile := "base/rational.jl", juliaFns := ["^(z::Complex{T}, p::Rational) where {T<:Real}"],
    statement := "Same-method reentry through a type-changing selected result can diverge; a repeated identity cycle has no finite result.",
    source := "base/rational.jl:634", status := .proven, prop := ``JuliaLean.Proofs.base.rational.MethodContracts.complexPowerCycle, thm := some ``JuliaLean.Proofs.base.rational.MethodContracts.complexPowerCycle_proven }
]

end JuliaLean.Proofs.base.rational
