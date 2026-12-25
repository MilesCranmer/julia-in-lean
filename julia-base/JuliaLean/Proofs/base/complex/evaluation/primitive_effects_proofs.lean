import JuliaLean.Proofs.base.complex.ieee.integer_conversions
import JuliaLean.Proofs.base.complex.evaluation.constructors_predicates
import JuliaLean.Proofs.base.complex.evaluation.exp_log_bases
import JuliaLean.Proofs.base.complex.evaluation.arccosh_arctanh

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9
open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

theorem imaginaryRealEffects_proven : ImaginaryRealEffects := by
  intro E S A Result ops x s
  cases h : (ops.zero x).run s
  simp [EarlyOneCallSpec, earlyRun, imaginaryReal, earlyObserve, ExceptT.run, ExceptT.mk] at h ⊢
  simp [h]

theorem constructorTypedComplexEffects_proven : ConstructorTypedComplexEffects := by
  intro E S A Result ops z s
  cases h : (ops.construct z.re z.im).run s
  simp only [ExceptT.run] at h
  simp [EarlyOneCallSpec, earlyRun, complexTypedComplex, nativeComponents, earlyObserve,
    real_Complex, imag_Complex, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.run,
    ExceptT.mk, ExceptT.bindCont, StateT.bind, StateT.pure, h]

theorem constructorTypedRealEffects_proven : ConstructorTypedRealEffects := by
  intro E S A Result ops x s
  cases h : (ops.construct x (JInt.lit .i64 0)).run s
  simp only [ExceptT.run] at h
  simp [EarlyOneCallSpec, earlyRun, complexTypedReal, earlyObserve, ExceptT.run, ExceptT.mk, h]
  rfl

theorem constructorRealEffects_proven : ConstructorRealEffects := by
  intro E S A Zero Result ops x s
  cases h : (ops.zero x).run s with
  | mk outcome after =>
    simp only [ExceptT.run] at h
    cases outcome with
    | error e =>
      simp [earlyRun, complexReal, EarlyTwoCallsSpec, bind, pure, ExceptT.bind,
        ExceptT.pure, StateT.bind, StateT.pure, ExceptT.run, ExceptT.mk,
        ExceptT.bindCont, earlyObserve, h]
    | ok a =>
      cases h2 : (ops.construct x a).run after with
      | mk result after2 =>
        simp only [ExceptT.run] at h2
        cases result <;> simp [earlyRun, complexReal, EarlyTwoCallsSpec, bind, pure,
          ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure, ExceptT.run,
          ExceptT.mk, ExceptT.bindCont, earlyObserve, h, h2]

theorem realImaginaryEffects_proven : RealImaginaryEffects := by
  intro E S A R I ops x s
  cases h : (ops.real x).run s with
  | mk outcome after =>
    simp only [ExceptT.run] at h
    cases outcome with
    | error e =>
      simp [earlyRun, realImaginary, EarlyTwoCallsSpec, bind, pure, ExceptT.bind,
        ExceptT.pure, StateT.bind, StateT.pure, ExceptT.run, ExceptT.mk,
        ExceptT.bindCont, earlyObserve, h]
    | ok a =>
      cases h2 : (ops.imag x).run after with
      | mk result after2 =>
        simp only [ExceptT.run] at h2
        cases result <;> simp [earlyRun, realImaginary, EarlyTwoCallsSpec, bind, pure,
          ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure, ExceptT.run,
          ExceptT.mk, ExceptT.bindCont, earlyObserve, h, h2]

theorem realTypeQueryEffects_proven : RealTypeQueryEffects := by
  intro E S Tag Value ops t s
  cases h : (ops.zero t).run s with
  | mk outcome after =>
    simp only [ExceptT.run] at h
    cases outcome with
    | error e =>
      simp [earlyRun, realTypeQuery, EarlyTwoCallsSpec, bind, pure, ExceptT.bind,
        ExceptT.pure, StateT.bind, StateT.pure, ExceptT.run, ExceptT.mk,
        ExceptT.bindCont, earlyObserve, h]
    | ok a =>
      cases h2 : (ops.real a).run after with
      | mk result after2 =>
        simp only [ExceptT.run] at h2
        cases result <;> simp [earlyRun, realTypeQuery, EarlyTwoCallsSpec, bind, pure,
          ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure, ExceptT.run,
          ExceptT.mk, ExceptT.bindCont, earlyObserve, h, h2]

theorem nativeRealParts_proven : NativeRealParts := by
  constructor
  · intro t x
    have hz : (JInt.lit t 0).val = 0 := by cases t <;> decide
    simp [imaginaryReal, realImaginary, imag_Real, real_Real, zero_JInt, hz,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    exact hz
  · intro x
    simp [imaginaryReal, realImaginary, imag_Real, real_Real, zero_F64,
      F64.zero, F64.toBits, F64.ofBits, Fl64.pzero,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem nativeIntegerClassification_proven : NativeIntegerClassification := by
  intro t z
  simp [earlyIntegerPredicateOps, integerComplex, finiteComplex, nanComplex,
    infiniteComplex, zeroComplex, oneComplex, nativeComponents, predicateAnd,
    predicateOr, iszero_JInt, isone_JInt, isinteger_JInt, isfinite_JInt,
    isnan_JInt, isinf_JInt, isRealComplex, real_Complex, imag_Complex,
    bind, Except.bind, pure, Except.pure]

theorem arcCoshNegativePiBits_proven : ArcCoshNegativePiBits := by
  unfold ArcCoshNegativePiBits
  decide

end JuliaLean.Proofs.base.complex.Models2Group9


namespace JuliaLean.Proofs.base.complex.Models2Group9
open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

theorem finiteComplexEffects_proven : FiniteComplexEffects := by
  intro E S A Other ops z s
  cases h : (ops.isfinite z.re).run s with
  | mk first after =>
    simp only [ExceptT.run] at h
    cases first with
    | error e =>
      simp [earlyRun, finiteComplex, earlyTracePredicates, nativeComponents,
        real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
        bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
        ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, h]
    | ok a =>
      cases h2 : (ops.isfinite z.im).run after with
      | mk second after2 =>
        simp only [ExceptT.run] at h2
        cases second with
        | error e =>
          simp [earlyRun, finiteComplex, earlyTracePredicates, nativeComponents,
            real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
            bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
            ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, h, h2]
        | ok b =>
          cases h3 : (ops.andOther a b).run after2 with
          | mk third after3 =>
            simp only [ExceptT.run] at h3
            cases a <;> cases b <;>
              simp [earlyRun, finiteComplex, earlyTracePredicates, nativeComponents,
                real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
                bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
                ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, EarlyBooleanResult,
                h, h2, h3]


theorem nanComplexEffects_proven : NaNComplexEffects := by
  intro E S A Other ops z s
  cases h : (ops.isnan z.re).run s with
  | mk first after =>
    simp only [ExceptT.run] at h
    cases first with
    | error e =>
      simp [earlyRun, nanComplex, earlyTracePredicates, nativeComponents,
        real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
        bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
        ExceptT.bindCont, predicateOr, EarlyPredicateSpec, h]
    | ok a =>
      cases h2 : (ops.isnan z.im).run after with
      | mk second after2 =>
        simp only [ExceptT.run] at h2
        cases second with
        | error e =>
          simp [earlyRun, nanComplex, earlyTracePredicates, nativeComponents,
            real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
            bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
            ExceptT.bindCont, predicateOr, EarlyPredicateSpec, h, h2]
        | ok b =>
          cases h3 : (ops.orOther a b).run after2 with
          | mk third after3 =>
            simp only [ExceptT.run] at h3
            cases a <;> cases b <;>
              simp [earlyRun, nanComplex, earlyTracePredicates, nativeComponents,
                real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
                bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
                ExceptT.bindCont, predicateOr, EarlyPredicateSpec, EarlyBooleanResult,
                h, h2, h3]


theorem infiniteComplexEffects_proven : InfiniteComplexEffects := by
  intro E S A Other ops z s
  cases h : (ops.isinf z.re).run s with
  | mk first after =>
    simp only [ExceptT.run] at h
    cases first with
    | error e =>
      simp [earlyRun, infiniteComplex, earlyTracePredicates, nativeComponents,
        real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
        bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
        ExceptT.bindCont, predicateOr, EarlyPredicateSpec, h]
    | ok a =>
      cases h2 : (ops.isinf z.im).run after with
      | mk second after2 =>
        simp only [ExceptT.run] at h2
        cases second with
        | error e =>
          simp [earlyRun, infiniteComplex, earlyTracePredicates, nativeComponents,
            real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
            bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
            ExceptT.bindCont, predicateOr, EarlyPredicateSpec, h, h2]
        | ok b =>
          cases h3 : (ops.orOther a b).run after2 with
          | mk third after3 =>
            simp only [ExceptT.run] at h3
            cases a <;> cases b <;>
              simp [earlyRun, infiniteComplex, earlyTracePredicates, nativeComponents,
                real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
                bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
                ExceptT.bindCont, predicateOr, EarlyPredicateSpec, EarlyBooleanResult,
                h, h2, h3]


theorem zeroComplexEffects_proven : ZeroComplexEffects := by
  intro E S A Other ops z s
  cases h : (ops.iszero z.re).run s with
  | mk first after =>
    simp only [ExceptT.run] at h
    cases first with
    | error e =>
      simp [earlyRun, zeroComplex, earlyTracePredicates, nativeComponents,
        real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
        bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
        ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, h]
    | ok a =>
      cases h2 : (ops.iszero z.im).run after with
      | mk second after2 =>
        simp only [ExceptT.run] at h2
        cases second with
        | error e =>
          simp [earlyRun, zeroComplex, earlyTracePredicates, nativeComponents,
            real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
            bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
            ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, h, h2]
        | ok b =>
          cases h3 : (ops.andOther a b).run after2 with
          | mk third after3 =>
            simp only [ExceptT.run] at h3
            cases a <;> cases b <;>
              simp [earlyRun, zeroComplex, earlyTracePredicates, nativeComponents,
                real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
                bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
                ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, EarlyBooleanResult,
                h, h2, h3]


theorem oneComplexEffects_proven : OneComplexEffects := by
  intro E S A Other ops z s
  cases h : (ops.isone z.re).run s with
  | mk first after =>
    simp only [ExceptT.run] at h
    cases first with
    | error e =>
      simp [earlyRun, oneComplex, earlyTracePredicates, nativeComponents,
        real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
        bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
        ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, h]
    | ok a =>
      cases h2 : (ops.iszero z.im).run after with
      | mk second after2 =>
        simp only [ExceptT.run] at h2
        cases second with
        | error e =>
          simp [earlyRun, oneComplex, earlyTracePredicates, nativeComponents,
            real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
            bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
            ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, h, h2]
        | ok b =>
          cases h3 : (ops.andOther a b).run after2 with
          | mk third after3 =>
            simp only [ExceptT.run] at h3
            cases a <;> cases b <;>
              simp [earlyRun, oneComplex, earlyTracePredicates, nativeComponents,
                real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
                bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
                ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, EarlyBooleanResult,
                h, h2, h3]


theorem integerComplexEffects_proven : IntegerComplexEffects := by
  intro E S A Other ops z s
  cases hr : ops.isreal with
  | inherited iszero =>
    cases h : (iszero z.im).run s with
    | mk first after =>
      simp only [ExceptT.run] at h
      cases first with
      | error e =>
        simp [earlyRun, integerComplex, earlyTracePredicates, nativeComponents,
          real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
          bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
          ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, isRealComplex, earlyIntegerFirstInput, hr, h]
      | ok a =>
        cases h2 : (ops.isinteger z.re).run after with
        | mk second after2 =>
          simp only [ExceptT.run] at h2
          cases second with
          | error e =>
            simp [earlyRun, integerComplex, earlyTracePredicates, nativeComponents,
              real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
              bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
              ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, isRealComplex, earlyIntegerFirstInput, hr, h, h2]
          | ok b =>
            cases h3 : (ops.andOther a b).run after2 with
            | mk third after3 =>
              simp only [ExceptT.run] at h3
              cases a <;> cases b <;>
                simp [earlyRun, integerComplex, earlyTracePredicates, nativeComponents,
                  real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
                  bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
                  ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, isRealComplex, earlyIntegerFirstInput, hr, EarlyBooleanResult,
                  h, h2, h3]
  | selectedCustom call =>
    cases h : (call z).run s with
    | mk first after =>
      simp only [ExceptT.run] at h
      cases first with
      | error e =>
        simp [earlyRun, integerComplex, earlyTracePredicates, nativeComponents,
          real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
          bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
          ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, isRealComplex, earlyIntegerFirstInput, hr, h]
      | ok a =>
        cases h2 : (ops.isinteger z.re).run after with
        | mk second after2 =>
          simp only [ExceptT.run] at h2
          cases second with
          | error e =>
            simp [earlyRun, integerComplex, earlyTracePredicates, nativeComponents,
              real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
              bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
              ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, isRealComplex, earlyIntegerFirstInput, hr, h, h2]
          | ok b =>
            cases h3 : (ops.andOther a b).run after2 with
            | mk third after3 =>
              simp only [ExceptT.run] at h3
              cases a <;> cases b <;>
                simp [earlyRun, integerComplex, earlyTracePredicates, nativeComponents,
                  real_Complex, imag_Complex, earlyObserve, ExceptT.run, ExceptT.mk,
                  bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind, StateT.pure,
                  ExceptT.bindCont, predicateAnd, EarlyPredicateSpec, isRealComplex, earlyIntegerFirstInput, hr, EarlyBooleanResult,
                  h, h2, h3]

end JuliaLean.Proofs.base.complex.Models2Group9



namespace JuliaLean.Proofs.base.complex.Models2Group9
open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9
open scoped Lean.Order

theorem complexRealConversionEffects_proven : ComplexRealConversionEffects := by
  intro E S A T NotBool NotT ops z s
  cases hr : ops.isreal with
  | inherited iszero =>
    cases h : (iszero z.im).run s with
    | mk first after =>
      simp only [ExceptT.run] at h
      cases h2 : (ops.construct z.re).run after with
      | mk second after2 =>
        simp only [ExceptT.run] at h2
        cases first with
        | error e =>
          simp [earlyRun, realFromComplex, earlyTraceRealConversion, earlyRealCheckInput,
            EarlyRealConversionSpec, EarlyCheckedResult, nativeComponents, isRealComplex,
            real_Complex, imag_Complex, earlyObserve, assertChecked, ExceptT.run,
            ExceptT.mk, bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind,
            StateT.pure, ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw, hr, h]
        | ok condition =>
          cases condition with
          | rejected bad =>
            simp [earlyRun, realFromComplex, earlyTraceRealConversion, earlyRealCheckInput,
              EarlyRealConversionSpec, EarlyCheckedResult, nativeComponents, isRealComplex,
              real_Complex, imag_Complex, earlyObserve, assertChecked, ExceptT.run,
              ExceptT.mk, bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind,
              StateT.pure, ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw, hr, h]
          | accepted b =>
            cases b <;> cases second with
            | error e =>
              simp [earlyRun, realFromComplex, earlyTraceRealConversion, earlyRealCheckInput,
                EarlyRealConversionSpec, EarlyCheckedResult, nativeComponents, isRealComplex,
                real_Complex, imag_Complex, earlyObserve, assertChecked, ExceptT.run,
                ExceptT.mk, bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind,
                StateT.pure, ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw, hr, h, h2]
            | ok value =>
              cases value <;>
                simp [earlyRun, realFromComplex, earlyTraceRealConversion, earlyRealCheckInput,
                  EarlyRealConversionSpec, EarlyCheckedResult, nativeComponents, isRealComplex,
                  real_Complex, imag_Complex, earlyObserve, assertChecked, ExceptT.run,
                  ExceptT.mk, bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind,
                  StateT.pure, ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw, hr, h, h2]
  | selectedCustom call =>
    cases h : (call z).run s with
    | mk first after =>
      simp only [ExceptT.run] at h
      cases h2 : (ops.construct z.re).run after with
      | mk second after2 =>
        simp only [ExceptT.run] at h2
        cases first with
        | error e =>
          simp [earlyRun, realFromComplex, earlyTraceRealConversion, earlyRealCheckInput,
            EarlyRealConversionSpec, EarlyCheckedResult, nativeComponents, isRealComplex,
            real_Complex, imag_Complex, earlyObserve, assertChecked, ExceptT.run,
            ExceptT.mk, bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind,
            StateT.pure, ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw, hr, h]
        | ok condition =>
          cases condition with
          | rejected bad =>
            simp [earlyRun, realFromComplex, earlyTraceRealConversion, earlyRealCheckInput,
              EarlyRealConversionSpec, EarlyCheckedResult, nativeComponents, isRealComplex,
              real_Complex, imag_Complex, earlyObserve, assertChecked, ExceptT.run,
              ExceptT.mk, bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind,
              StateT.pure, ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw, hr, h]
          | accepted b =>
            cases b <;> cases second with
            | error e =>
              simp [earlyRun, realFromComplex, earlyTraceRealConversion, earlyRealCheckInput,
                EarlyRealConversionSpec, EarlyCheckedResult, nativeComponents, isRealComplex,
                real_Complex, imag_Complex, earlyObserve, assertChecked, ExceptT.run,
                ExceptT.mk, bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind,
                StateT.pure, ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw, hr, h, h2]
            | ok value =>
              cases value <;>
                simp [earlyRun, realFromComplex, earlyTraceRealConversion, earlyRealCheckInput,
                  EarlyRealConversionSpec, EarlyCheckedResult, nativeComponents, isRealComplex,
                  real_Complex, imag_Complex, earlyObserve, assertChecked, ExceptT.run,
                  ExceptT.mk, bind, pure, ExceptT.bind, ExceptT.pure, StateT.bind,
                  StateT.pure, ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw, hr, h, h2]

theorem middleBoolShow_proven : MiddleBoolShow := by
  constructor
  · intro E State IO Result ops io z state
    cases h : (ops.print io (show_Complex_Bool z)).run state with
    | none =>
      simp [showBoolComplex, MiddleObserve, MiddleObserveInfo, MiddleAudit, h]
    | some outcome =>
      cases outcome with
      | error failure =>
        rcases failure with ⟨error, after⟩
        simp [showBoolComplex, MiddleObserve, MiddleObserveInfo, MiddleAudit,
          MiddlePrefix, MiddleOnePath, MiddleLabels, MiddleNoLocalError, h]
        exact ⟨[], by simp⟩
      | ok result =>
        rcases result with ⟨value, after⟩
        simp [showBoolComplex, MiddleObserve, MiddleObserveInfo, MiddleAudit,
          MiddleOnePath, MiddleLabels, MiddleLastState, h]
  · intro r i
    cases r <;> cases i <;> rfl

theorem middlePublicConstructors_proven : MiddlePublicConstructors := by
  refine ⟨middlePublicConstructorsAudit_proven, ?_, ?_⟩
  · intro t x
    change x.val = x.val ∧ (JInt.lit t 0).val = 0
    exact ⟨rfl, JuliaLean.Derived.Topic10.Group1.ctorZeroValue t⟩
  · intro t s x y
    have checked := JuliaLean.Derived.Topic10.Group1.ctorIntegerPair t s x y
    change MiddleConstructorObservation _ _ _
      (JuliaLean.base.complex.Models1Group19.complexIntPair x y)
    generalize JuliaLean.base.complex.Models1Group19.complexIntPair x y = result at checked ⊢
    cases result with
    | ok value => exact checked
    | error error =>
      cases error <;>
        simpa [MiddleConstructorObservation, Models1Group19.IntPairObservation,
          Models1Group19.FitsInt] using checked

theorem middleFlipSign_proven : MiddleFlipSign := by
  refine ⟨middleFlipSignAudit_proven, ?_⟩
  intro t s x y
  have wrapMod (a : Int) : wrapInt t a % (2 ^ t.bits : Int) = a % (2 ^ t.bits : Int) := by
    simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using wrapInt_emod_self t a
  by_cases hy : y.val < 0 <;>
    simp [flipSignComplex, MiddleNativeFlipOps, nativeIfElse, signbit_JInt,
      bind, hy, Int.not_lt.mp, neg_Complex, neg_JInt, jint_neg_val, wrapMod,
      real_Complex, imag_Complex]

theorem nativeIntegerConstructorFields_proven : NativeIntegerConstructorFields := by
  have zeroWrap (t : IntTy) : wrapInt t 0 = 0 := by cases t <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x
    simpa [complexReal, zero_JInt, EarlyIntegerPairObservation, EarlyIntegerFits,
      Models1Group19.IntPairObservation, Models1Group19.FitsInt,
      JuliaLean.Derived.Topic10.Group1.ctorZeroValue, zeroWrap, bind, Except.bind] using
      JuliaLean.Derived.Topic10.Group1.ctorIntegerPair t t x (JInt.lit t 0)
  · intro t s x
    simpa [complexTypedReal, constructTypedComplex,
      EarlyIntegerPairObservation, EarlyIntegerFits, Models1Group19.IntPairObservation,
      Models1Group19.FitsInt, JuliaLean.Derived.Topic10.Group1.ctorZeroValue, zeroWrap] using
      JuliaLean.Derived.Topic10.Group1.ctorCheckedPair t x.val 0
  · intro t s z
    simpa [complexTypedComplex, earlyTypedIntegerOps, nativeComponents,
      constructTypedComplex, real_Complex, imag_Complex, bind, Except.bind,
      pure, Except.pure, EarlyIntegerPairObservation, EarlyIntegerFits,
      Models1Group19.IntPairObservation, Models1Group19.FitsInt] using
      JuliaLean.Derived.Topic10.Group1.ctorCheckedPair t z.re.val z.im.val
  · intro t s z
    by_cases hi : z.im.val = 0 <;>
      by_cases hf : t.min ≤ z.re.val ∧ z.re.val ≤ t.max <;>
        simp [realFromComplex, isRealComplex, nativeComponents, iszero_JInt,
          real_Complex, imag_Complex, assertChecked, earlyLiftJl, JInt.convert,
          EarlyIntegerFits, bind, Except.bind, pure, Except.pure, Except.map,
          throwThe, MonadExceptOf.throw, hi, hf] <;> omega

private theorem wrapModSelf (t : IntTy) (a : Int) :
    wrapInt t a % (2 ^ t.bits : Int) = a % (2 ^ t.bits : Int) := by
  simpa using wrapInt_emod_self t a

theorem middleNativeIntegerArithmetic_proven : MiddleNativeIntegerArithmetic := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t z
    simp [positiveComplex, negativeComplex, negativeWrapComplex, MiddleIntegerUnary,
      MiddleIntegerConstruct, Complex_Real_Real, nativeComponents, real_Complex,
      imag_Complex, pos_JInt, neg_JInt, MiddleModularPair,
      bind, Except.bind, pure, Except.pure, wrapModSelf]
  · intro t z w
    simp [addComplex, subtractComplex, addWrapComplex, subtractWrapComplex,
      multiplyComplex, multiplyWrapComplex, MiddleIntegerBinary, MiddleIntegerMultiply,
      MiddleIntegerConstruct, Complex_Real_Real, nativeComponents, real_Complex,
      imag_Complex, add_JInt, sub_JInt, mul_JInt, MiddleModularPair,
      bind, Except.bind, pure, Except.pure, wrapModSelf]
  · intro t z
    simp [squaredNormComplex, nativeComponents, real_Complex, imag_Complex,
      add_JInt, mul_JInt, MiddleModularScalar, bind, Except.bind, pure, Except.pure,
      wrapModSelf, Int.pow_succ]
  · intro t a b c
    simp [mulsubSameType, neg_JInt, muladd_JInt, MiddleModularScalar,
      bind, Except.bind, wrapModSelf, Int.sub_eq_add_neg]

theorem middleNativeIntegerEquality_proven : MiddleNativeIntegerEquality := by
  have zeroWrap (t : IntTy) : wrapInt t 0 = 0 := by cases t <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro t z w
    simp [equalComplex, nativeComponents, real_Complex, imag_Complex,
      MiddlePredicateTruth, bind, Except.bind, pure, Except.pure]
    constructor
    · rintro ⟨hr, hi⟩
      apply Complex.ext <;> apply Subtype.ext <;> assumption
    · intro h
      cases h
      simp
  · intro t x z
    by_cases hi : z.im.val = 0 <;>
      simp [equalRealComplex, isRealComplex, nativeComponents, real_Complex,
        imag_Complex, assertChecked, iszero_JInt, MiddlePredicateTruth,
        bind, Except.bind, pure, Except.pure, hi] <;>
      (constructor <;> intro h <;> first | exact Subtype.ext h.symm | exact congrArg Subtype.val h.symm)
  · intro t x z
    simp [isequalRealComplex, nativeComponents, real_Complex, imag_Complex,
      assertChecked, zero_JInt, MiddleBoolTruth, zeroWrap,
      bind, Except.bind, pure, Except.pure]
    constructor
    · rintro ⟨hr, hi⟩
      exact ⟨hr.symm, hi.symm⟩
    · rintro ⟨hr, hi⟩
      exact ⟨hr.symm, hi.symm⟩

theorem complexRealConversionThrowIdentity_proven : ComplexRealConversionThrowIdentity := by
  intro E State A T NotBool NotT Name ops target parts name make z state
  dsimp only
  rw [realFromComplexFull.eq_def (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))]
  rfl

theorem complexArrayFalsePredicate_proven : ComplexArrayFalsePredicate := by
  intro E State Tag Array NotBool Value ops element array state
  dsimp only
  rw [complexArray.eq_def (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))]
  rfl

theorem nativeIntegerRecursiveClassification_proven : NativeIntegerRecursiveClassification := by
  intro t z
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integerComplexFull.eq_def (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT Unit Option) (ε := Error Unit))]
    refine ⟨iszero_JInt z.im && isinteger_JInt z.re, rfl, ?_⟩
    simp [iszero_JInt, isinteger_JInt]
  · rw [finiteComplexFull.eq_def (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT Unit Option) (ε := Error Unit))]
    refine ⟨isfinite_JInt z.re && isfinite_JInt z.im, rfl, ?_⟩
    simp [isfinite_JInt]
  · rw [nanComplexFull.eq_def (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT Unit Option) (ε := Error Unit))]
    refine ⟨isnan_JInt z.re || isnan_JInt z.im, rfl, ?_⟩
    simp [isnan_JInt]
  · rw [infiniteComplexFull.eq_def (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT Unit Option) (ε := Error Unit))]
    refine ⟨isinf_JInt z.re || isinf_JInt z.im, rfl, ?_⟩
    simp [isinf_JInt]
  · rw [zeroComplexFull.eq_def (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT Unit Option) (ε := Error Unit))]
    refine ⟨iszero_JInt z.re && iszero_JInt z.im, rfl, ?_⟩
    simp [iszero_JInt]
  · rw [oneComplexFull.eq_def (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT Unit Option) (ε := Error Unit))]
    refine ⟨isone_JInt z.re && iszero_JInt z.im, rfl, ?_⟩
    simp [isone_JInt, iszero_JInt]

theorem recursiveFiniteCycleDiverges_proven : RecursiveFiniteCycleDiverges := by
  intro E State ops state
  dsimp only
  let z : Complex Bool := ⟨false, false⟩
  let parts : ComponentOps (RootM E State) Bool :=
    { real := fun _ => pure true, imag := fun _ => pure true }
  let target : Bool → PredicateTarget Bool :=
    fun value => if value then .inherited z else .selectedOther
  have hno : ∀ (w : Complex Bool) (s : State)
      (out : Except (Error E) (PredicateValue Unit) × State),
      (finiteComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT State Option) (ε := Error E))
        ops target w parts) s = some out → False := by
    refine finiteComplexFull.fixpoint_induct
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT State Option) (ε := Error E))
      ops target parts
      (fun f => ∀ w s out, f w s = some out → False) ?_ ?_
    · exact Lean.Order.admissible_pi_apply
        (P := fun (w : Complex Bool) (h : RootM E State (PredicateValue Unit)) =>
          ∀ s out, h s = some out → False)
        (fun _ => Lean.Order.admissible_pi_apply
          (P := fun (s : State) (o : Option (Except (Error E) (PredicateValue Unit) × State)) =>
            ∀ out, o = some out → False)
          (fun _ => Lean.Order.admissible_pi
            (P := fun o out => o = some out → False)
            (fun out => Lean.Order.Option.admissible_eq_some False out)))
    · intro f ih w s out h
      cases hfz : f z s with
      | none =>
        simp [finiteComplex, target, parts, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
          StateT.bind, pure, ExceptT.pure, StateT.pure, Option.bind, hfz] at h
      | some res => exact ih z s res hfz
  cases h : (finiteComplexFull
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT State Option) (ε := Error E))
      ops target z parts) state with
  | none => rfl
  | some out => exact False.elim (hno z state out h)

theorem complexArrayCycleDiverges_proven : ComplexArrayCycleDiverges := by
  intro E State concreteMetadata complexOther convert state
  dsimp only
  let element : ArrayElementType Bool := ⟨false, concreteMetadata⟩
  let ops : ArrayComplexOps (RootM E State) Bool (fun _ => Unit) Unit Empty :=
    { isConcrete := fun _ => pure (.boolean true)
      notOther := Empty.elim
      zero := fun _ => pure ⟨true, ()⟩
      complexTarget := fun _ => .inherited element ()
      complexOther, convert }
  have hno : ∀ (el : ArrayElementType Bool) (arr : Unit) (s : State)
      (out : Except (Error E) (Sigma (fun _ : Bool => Unit)) × State),
      (complexArray (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT State Option) (ε := Error E))
        ops el arr) s = some out → False := by
    refine complexArray.fixpoint_induct (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT State Option) (ε := Error E))
      ops
      (fun f => ∀ el arr s out, f el arr s = some out → False) ?_ ?_
    · exact Lean.Order.admissible_pi_apply
        (P := fun (el : ArrayElementType Bool) (g : Unit → RootM E State (Sigma (fun _ : Bool => Unit))) =>
          ∀ arr s out, g arr s = some out → False)
        (fun _ => Lean.Order.admissible_pi_apply
          (P := fun (arr : Unit) (h : RootM E State (Sigma (fun _ : Bool => Unit))) =>
            ∀ s out, h s = some out → False)
          (fun _ => Lean.Order.admissible_pi_apply
            (P := fun (s : State) (o : Option (Except (Error E) (Sigma (fun _ : Bool => Unit)) × State)) =>
              ∀ out, o = some out → False)
            (fun _ => Lean.Order.admissible_pi
              (P := fun o out => o = some out → False)
              (fun out => Lean.Order.Option.admissible_eq_some False out))))
    · intro f ih el arr s out h
      cases hfel : f element () s with
      | none =>
        simp [ops, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
          StateT.bind, pure, ExceptT.pure, StateT.pure, Option.bind, hfel] at h
      | some res => exact ih element () s res hfel
  cases h : (complexArray (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT State Option) (ε := Error E))
      ops element ()) state with
  | none => rfl
  | some out => exact False.elim (hno element () state out h)

theorem exponentialBaseCycleDiverges_proven : ExponentialBaseCycleDiverges := by
  intro E Ref State Target view ops heap state
  dsimp only
  let z : Complex Bool := ⟨false, false⟩
  let looping := { ops with
    floatValue := fun _ => pure true
    real := fun _ => pure true
    same := fun value => if value then some ((), z) else none }
  have hbase : ∀ (lit : JInt .i64),
      (exponentialBaseComplex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (FieldHeap Ref Bool) (StateT State Option)) (ε := Error E))
        view looping lit () z).run heap state = none := by
    intro lit
    have hno : ∀ (t : Unit) (w : Complex Bool) (hp : FieldHeap Ref Bool) (st : State)
        (out : (Except (Error E) Bool × FieldHeap Ref Bool) × State),
        (exponentialBaseComplex (E := E)
          (monotoneBind := Lean.Order.instMonoBindExceptT
            (m := StateT (FieldHeap Ref Bool) (StateT State Option)) (ε := Error E))
          view looping lit t w) hp st = some out → False := by
      refine exponentialBaseComplex.fixpoint_induct (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (FieldHeap Ref Bool) (StateT State Option)) (ε := Error E))
        view looping lit
        (fun f => ∀ t w hp st out, f t w hp st = some out → False) ?_ ?_
      · exact Lean.Order.admissible_pi_apply
          (P := fun (t : Unit) (g : Complex Bool → FieldM E Ref Bool State Bool) =>
            ∀ w hp st out, g w hp st = some out → False)
          (fun _ => Lean.Order.admissible_pi_apply
            (P := fun (w : Complex Bool) (h : FieldM E Ref Bool State Bool) =>
              ∀ hp st out, h hp st = some out → False)
            (fun _ => Lean.Order.admissible_pi_apply
              (P := fun (hp : FieldHeap Ref Bool) (k : State → Option ((Except (Error E) Bool × FieldHeap Ref Bool) × State)) =>
                ∀ st out, k st = some out → False)
              (fun _ => Lean.Order.admissible_pi_apply
                (P := fun (st : State) (o : Option ((Except (Error E) Bool × FieldHeap Ref Bool) × State)) =>
                  ∀ out, o = some out → False)
                (fun _ => Lean.Order.admissible_pi
                  (P := fun o out => o = some out → False)
                  (fun out => Lean.Order.Option.admissible_eq_some False out)))))
      · intro f ih t w hp st out h
        cases hf : f () z hp st with
        | none =>
          simp [looping, bind, ExceptT.bind, ExceptT.mk,
            ExceptT.bindCont, StateT.bind, pure, ExceptT.pure, StateT.pure, Option.bind, hf] at h
        | some res => exact ih () z hp st res hf
    cases h : (exponentialBaseComplex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (FieldHeap Ref Bool) (StateT State Option)) (ε := Error E))
        view looping lit () z) heap state with
    | none => exact h
    | some out => exact False.elim (hno () z heap state out h)
  exact ⟨hbase (JInt.lit .i64 2), hbase (JInt.lit .i64 10)⟩

theorem logComplexRecursiveCycle_proven : LogComplexRecursiveCycle := by
  intro E Ref Other State ops view heap state
  dsimp only
  let original : Complex Bool := ⟨false, false⟩
  let cyclic : LogComplexOps (FieldM E Ref Bool State) Bool Bool Other :=
    { ops with
      float := fun _ => pure false
      real := fun _ => pure false
      typeOf := id
      convert := fun _ number => pure (decide (number.val = 2))
      divide := fun _ _ => pure false
      sameLog := fun value => if value then some original else none }
  have hno : ∀ (w : Complex Bool) (hp : FieldHeap Ref Bool) (st : State)
      (out : (Except (Error E) Bool × FieldHeap Ref Bool) × State),
      (logComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (FieldHeap Ref Bool) (StateT State Option)) (ε := Error E))
        view cyclic w) hp st = some out → False := by
    refine logComplexFull.fixpoint_induct (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref Bool) (StateT State Option)) (ε := Error E))
      view cyclic
      (fun f => ∀ w hp st out, f w hp st = some out → False) ?_ ?_
    · exact Lean.Order.admissible_pi_apply
        (P := fun (w : Complex Bool) (h : FieldM E Ref Bool State Bool) =>
          ∀ hp st out, h hp st = some out → False)
        (fun _ => Lean.Order.admissible_pi_apply
          (P := fun (hp : FieldHeap Ref Bool) (k : State → Option ((Except (Error E) Bool × FieldHeap Ref Bool) × State)) =>
            ∀ st out, k st = some out → False)
          (fun _ => Lean.Order.admissible_pi_apply
            (P := fun (st : State) (o : Option ((Except (Error E) Bool × FieldHeap Ref Bool) × State)) =>
              ∀ out, o = some out → False)
            (fun _ => Lean.Order.admissible_pi
              (P := fun o out => o = some out → False)
              (fun out => Lean.Order.Option.admissible_eq_some False out))))
    · intro f ih w hp st out h
      have h2 : wrapInt IntTy.i64 2 = 2 := by decide
      cases hf : f original hp st with
      | none =>
        simp [cyclic, h2, bind, ExceptT.bind, ExceptT.mk,
          ExceptT.bindCont, StateT.bind, pure, ExceptT.pure, StateT.pure, Option.bind, hf] at h
      | some res => exact ih original hp st res hf
  cases h : (logComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref Bool) (StateT State Option)) (ε := Error E))
      view cyclic original) heap state with
  | none => exact h
  | some out => exact False.elim (hno original heap state out h)

theorem logNearUnitShortCircuits_proven : LogNearUnitShortCircuits := by
  intro E Ref Tag V Other State ops k beta rho t1 t2 product heap state
  exact ⟨rfl, rfl, rfl⟩


local instance {E State : Type} : Lean.Order.MonoBind (MiddleRuntime E State) :=
  Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E)


private theorem recursiveRuntimeBind {E S A B : Type} (action : MiddleRuntime E S A)
    (next : A → MiddleRuntime E S B) (state : S) :
    (action >>= next) state =
      match action state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => next value final := by
  cases h : action state with
  | none => simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
      ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]
  | some output =>
    obtain ⟨outcome, final⟩ := output
    cases outcome <;>
      simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
        ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]

private def traceConcat (left right : List String → Prop) (word : List String) : Prop :=
  ∃ a b, word = a ++ b ∧ left a ∧ right b

private theorem traceConcat_inhabited {left right : List String → Prop}
    (hl : ∃ word, left word) (hr : ∃ word, right word) :
    ∃ word, traceConcat left right word := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  exact ⟨a ++ b, a, b, rfl, ha, hb⟩

private def traceSegment {E State A : Type} (allowed : List String → Prop)
    (initial : State) (outcome : Except E A) (final : State)
    (history : List (MiddleCall E State)) : Prop :=
  match outcome with
  | .ok _ => allowed (MiddleLabels history) ∧
      (∀ call ∈ history, call.failure = none) ∧ MiddleLastState initial final history
  | .error error => MiddlePrefix allowed (MiddleLabels history) ∧
      ∃ earlier last, history = earlier ++ [last] ∧
        (∀ call ∈ earlier, call.failure = none) ∧
        last.failure = some error ∧ final = last.after

private def traceSuffixResult {E State A : Type} (allowed : List String → Prop)
    (world : MiddleWorld E State)
    (result : Except E A × MiddleWorld E State) : Prop :=
  ∃ suffix, result.2.2 = world.2 ++ suffix ∧
    traceSegment allowed world.1 result.1 result.2.1 suffix

private def traceSuffix {E State A : Type} (allowed : List String → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A) : Prop :=
  ∀ world result, action world = some result → traceSuffixResult allowed world result

private theorem traceSuffix_admissible {E State A : Type} (allowed : List String → Prop) :
    Lean.Order.admissible (traceSuffix (E := E) (State := State) (A := A) allowed) := by
  unfold traceSuffix
  exact Lean.Order.admissible_pi_apply
    (fun world run => ∀ result, run = some result → traceSuffixResult allowed world result)
    (fun world => Lean.Order.admissible_pi _ (fun result =>
      Lean.Order.Option.admissible_eq_some _ result))

private theorem traceSegment_mono {E State A : Type}
    {left right : List String → Prop} (h : ∀ labels, left labels → right labels)
    {initial final : State} {outcome : Except E A} {history : List (MiddleCall E State)}
    (ha : traceSegment left initial outcome final history) :
    traceSegment right initial outcome final history := by
  cases outcome with
  | ok value => exact ⟨h _ ha.1, ha.2⟩
  | error error =>
      obtain ⟨suffix, hsuffix⟩ := ha.1
      exact ⟨⟨suffix, h _ hsuffix⟩, ha.2⟩

private theorem traceSuffix_mono {E State A : Type}
    {left right : List String → Prop} (h : ∀ labels, left labels → right labels)
    {action : MiddleRuntime E (MiddleWorld E State) A}
    (ha : traceSuffix left action) : traceSuffix right action := by
  intro world result hrun
  obtain ⟨suffix, hhistory, hsegment⟩ := ha world result hrun
  exact ⟨suffix, hhistory, traceSegment_mono h hsegment⟩

private theorem traceLastState_append {E State : Type} {initial middle final : State}
    {left right : List (MiddleCall E State)}
    (hleft : MiddleLastState initial middle left)
    (hright : MiddleLastState middle final right) :
    MiddleLastState initial final (left ++ right) := by
  cases hlast : right.getLast? with
  | none =>
      have hnil : right = [] := List.getLast?_eq_none_iff.mp hlast
      subst right
      have hfinal : final = middle := hright
      subst final
      simpa using hleft
  | some receipt =>
      simpa [MiddleLastState, List.getLast?_append, hlast] using hright

private theorem traceSegment_after_success {E State A B : Type}
    {left right : List String → Prop} {initial middle final : State}
    {a : A} {outcome : Except E B} {xs ys : List (MiddleCall E State)}
    (hx : traceSegment left initial (.ok a) middle xs)
    (hy : traceSegment right middle outcome final ys) :
    traceSegment (traceConcat left right) initial outcome final (xs ++ ys) := by
  cases outcome with
  | ok value =>
      refine ⟨⟨MiddleLabels xs, MiddleLabels ys, ?_, hx.1, hy.1⟩, ?_,
        traceLastState_append hx.2.2 hy.2.2⟩
      · simp [MiddleLabels]
      · intro receipt hreceipt
        rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
        · exact hx.2.1 receipt hreceipt
        · exact hy.2.1 receipt hreceipt
  | error error =>
      rcases hy with ⟨⟨completion, hcompletion⟩, earlier, last, hhistory, hgood, herror, hstate⟩
      refine ⟨⟨completion, MiddleLabels xs, MiddleLabels ys ++ completion, ?_, hx.1, hcompletion⟩,
        xs ++ earlier, last, ?_, ?_, herror, hstate⟩
      · simp [MiddleLabels, List.append_assoc]
      · simp only [hhistory, List.append_assoc]
      · intro receipt hreceipt
        rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
        · exact hx.2.1 receipt hreceipt
        · exact hgood receipt hreceipt

private theorem traceSegment_error_left {E State A B : Type}
    {left right : List String → Prop} {initial final : State} {error : E}
    {history : List (MiddleCall E State)} (inhabitedRight : ∃ word, right word)
    (h : traceSegment (A := A) left initial (.error error) final history) :
    traceSegment (A := B) (traceConcat left right) initial (.error error) final history := by
  rcases h with ⟨⟨completion, hcompletion⟩, herror⟩
  obtain ⟨word, hword⟩ := inhabitedRight
  refine ⟨⟨completion ++ word, MiddleLabels history ++ completion, word, ?_, hcompletion, hword⟩,
    herror⟩
  simp only [List.append_assoc]

private theorem traceSuffix_bind {E State A B : Type}
    (left right : List String → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A)
    (next : A → MiddleRuntime E (MiddleWorld E State) B)
    (hleft : traceSuffix left action)
    (hright : ∀ value, traceSuffix right (next value))
    (inhabitedRight : ∃ word, right word) :
    traceSuffix (traceConcat left right) (action >>= next) := by
  intro world result hrun
  rw [recursiveRuntimeBind] at hrun
  cases hfirst : action world with
  | none => simp [hfirst] at hrun
  | some firstResult =>
      obtain ⟨xs, hxs, hleftSegment⟩ := hleft world firstResult hfirst
      rcases firstResult with ⟨firstOutcome, middle, middleHistory⟩
      dsimp only at hxs hleftSegment
      cases firstOutcome with
      | error error =>
          simp only [hfirst, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hxs, traceSegment_error_left inhabitedRight hleftSegment⟩
      | ok value =>
          simp only [hfirst] at hrun
          obtain ⟨ys, hys, hrightSegment⟩ := hright value _ _ hrun
          refine ⟨xs ++ ys, ?_, traceSegment_after_success hleftSegment hrightSegment⟩
          simpa only [hxs, List.append_assoc] using hys

private theorem traceSuffix_map {E State A B : Type} (allowed : List String → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A) (f : A → B)
    (h : traceSuffix allowed action) :
    traceSuffix allowed (do let value ← action; pure (f value)) := by
  intro world result hrun
  rw [recursiveRuntimeBind] at hrun
  cases ha : action world with
  | none => simp [ha] at hrun
  | some oldResult =>
      obtain ⟨suffix, hhistory, hsegment⟩ := h world oldResult ha
      rcases oldResult with ⟨outcome, after⟩
      cases outcome <;> simp only [ha, Option.some.injEq, Pure.pure, ExceptT.pure, ExceptT.mk, StateT.pure] at hrun <;>
        subst result <;> exact ⟨suffix, hhistory, hsegment⟩

private theorem traceSuffix_observe {E State A : Type} (label : String)
    (info : A → String) (action : MiddleM E State A) :
    traceSuffix (fun labels => labels = [label])
      (MiddleToRuntime (MiddleObserveInfo label info action)) := by
  intro world result hrun
  rcases world with ⟨state, beforeLog⟩
  cases ha : action.run state with
  | none => simp [MiddleToRuntime, MiddleObserveInfo, ha] at hrun
  | some oldResult =>
      cases oldResult with
      | error error =>
          rcases error with ⟨error, after⟩
          simp only [MiddleToRuntime, MiddleObserveInfo, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, some error, after, ""⟩], rfl, ?_⟩
          refine ⟨⟨[], rfl⟩, [], _, rfl, ?_, rfl, rfl⟩
          simp
      | ok value =>
          rcases value with ⟨value, after⟩
          simp only [MiddleToRuntime, MiddleObserveInfo, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, none, after, info value⟩], rfl, ?_⟩
          simp [traceSegment, MiddleLabels, MiddleLastState]

private theorem traceSuffix_audit {E State A : Type} (allowed : List String → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A)
    (state : State) (h : traceSuffix allowed action) :
    MiddleAudit allowed MiddleNoLocalError state (MiddleRunRuntime action (state, [])) := by
  cases hr : action (state, []) with
  | none => simp [MiddleRunRuntime, ExceptT.run, hr, MiddleAudit]
  | some result =>
      obtain ⟨suffix, hhistory, hsegment⟩ := h (state, []) result hr
      simp only [List.nil_append] at hhistory
      rcases result with ⟨outcome, final, history⟩
      dsimp only at hhistory hsegment
      subst history
      cases outcome with
      | ok value => simpa [MiddleRunRuntime, ExceptT.run, hr, MiddleAudit, traceSegment] using hsegment
      | error error =>
          change MiddlePrefix allowed (MiddleLabels suffix) ∧ _ at hsegment
          have haudit : MiddleAudit (A := A) allowed MiddleNoLocalError state
              (some (.error (error, (final, suffix)))) :=
            ⟨hsegment.1, Or.inl hsegment.2⟩
          simpa [MiddleRunRuntime, ExceptT.run, hr] using haudit

private def runtimeTotal {E State A : Type} (action : MiddleRuntime E State A) : Prop :=
  ∀ state, ∃ result, action state = some result

private theorem runtimeTotal_bind {E State A B : Type}
    (action : MiddleRuntime E State A) (next : A → MiddleRuntime E State B)
    (ha : runtimeTotal action) (hb : ∀ value, runtimeTotal (next value)) :
    runtimeTotal (action >>= next) := by
  intro state
  obtain ⟨⟨outcome, after⟩, hrun⟩ := ha state
  cases outcome with
  | error error => exact ⟨(.error error, after), by simp [recursiveRuntimeBind, hrun]⟩
  | ok value =>
      obtain ⟨result, hnext⟩ := hb value after
      exact ⟨result, by simp [recursiveRuntimeBind, hrun, hnext]⟩

private theorem runtimeTotal_observe {E State A : Type} (label : String)
    (action : MiddleM E State A) (h : MiddleTotal action) :
    runtimeTotal (MiddleRuntimeObserve label action) := by
  intro world
  obtain ⟨outcome, hrun⟩ := h world.1
  cases outcome with
  | error error =>
      rcases error with ⟨error, after⟩
      exact ⟨(.error error, (after, world.2 ++ [⟨label, some error, after, ""⟩])),
        by simp [MiddleRuntimeObserve, MiddleToRuntime, MiddleObserve, MiddleObserveInfo, hrun]⟩
  | ok value =>
      rcases value with ⟨value, after⟩
      exact ⟨(.ok value, (after, world.2 ++ [⟨label, none, after, ""⟩])),
        by simp [MiddleRuntimeObserve, MiddleToRuntime, MiddleObserve, MiddleObserveInfo, hrun]⟩

private def binaryScalarPath (labels : List String) : Prop :=
  ∃ tree, labels = MiddleBinaryHistory tree

private theorem binaryScalarPath_nonempty : ∃ labels, binaryScalarPath labels :=
  ⟨["scalar"], .leaf, rfl⟩

private theorem binaryComplete_to_scalar :
    ∀ labels, MiddleBinaryCompletePath labels → binaryScalarPath labels := by
  intro labels h
  obtain ⟨left, right, h⟩ := h
  exact ⟨.node left right, h⟩

private theorem binaryRecursive_suffix {E State A B Scalar Result : Type}
    (ops : BinaryConstructOps (MiddleM E State) A B Scalar Result)
    (dispatch : BinaryRecursiveDispatch A B Scalar Result)
    (partsA : ComponentOps (MiddleM E State) A) (partsB : ComponentOps (MiddleM E State) B) :
    ∀ z w, traceSuffix MiddleBinaryCompletePath
      (binaryComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E State) Option) (ε := E))
        ({ scalar := fun a b => MiddleRuntimeObserve "scalar" (ops.scalar a b)
           construct := fun r i => MiddleRuntimeObserve "construct" (ops.construct r i) } :
          BinaryConstructOps (MiddleRuntime E (MiddleWorld E State)) A B Scalar Result)
        dispatch z w (MiddleRuntimeParts partsA "realA" "imagA")
          (MiddleRuntimeParts partsB "realB" "imagB")) := by
  apply binaryComplexRecursive.fixpoint_induct
    (motive := fun recursive => ∀ z w, traceSuffix MiddleBinaryCompletePath (recursive z w))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (run : Complex B → MiddleRuntime E (MiddleWorld E State) Result) => ∀ w, traceSuffix MiddleBinaryCompletePath (run w))
      (fun z => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex B) (run : MiddleRuntime E (MiddleWorld E State) Result) => traceSuffix MiddleBinaryCompletePath run)
        (fun w => traceSuffix_admissible _))
  · intro recursive ih z w
    let leaf : A → B → MiddleRuntime E (MiddleWorld E State) Scalar := fun a b =>
      match dispatch.same a b with
      | some (nextA, nextB) => do
          let result ← recursive nextA nextB
          pure (dispatch.embed result)
      | none => MiddleRuntimeObserve "scalar" (ops.scalar a b)
    have hleaf : ∀ a b, traceSuffix binaryScalarPath (leaf a b) := by
      intro a b
      dsimp only [leaf]
      cases hsame : dispatch.same a b with
      | none =>
          apply traceSuffix_mono (fun labels h => ⟨.leaf, h⟩)
          exact traceSuffix_observe "scalar" (fun _ => "") (ops.scalar a b)
      | some next =>
          rcases next with ⟨nextA, nextB⟩
          exact traceSuffix_mono binaryComplete_to_scalar
            (traceSuffix_map _ (recursive nextA nextB) dispatch.embed (ih nextA nextB))
    let path6 := fun labels : List String => labels = ["construct"]
    let path5 := traceConcat binaryScalarPath path6
    let path4 := traceConcat (fun labels => labels = ["imagB"]) path5
    let path3 := traceConcat (fun labels => labels = ["imagA"]) path4
    let path2 := traceConcat binaryScalarPath path3
    let path1 := traceConcat (fun labels => labels = ["realB"]) path2
    let path0 := traceConcat (fun labels => labels = ["realA"]) path1
    have hi6 : ∃ labels, path6 labels := ⟨["construct"], rfl⟩
    have hi5 := traceConcat_inhabited binaryScalarPath_nonempty hi6
    have hi4 := traceConcat_inhabited (left := fun labels => labels = ["imagB"])
      ⟨["imagB"], rfl⟩ hi5
    have hi3 := traceConcat_inhabited (left := fun labels => labels = ["imagA"])
      ⟨["imagA"], rfl⟩ hi4
    have hi2 := traceConcat_inhabited binaryScalarPath_nonempty hi3
    have hi1 := traceConcat_inhabited (left := fun labels => labels = ["realB"])
      ⟨["realB"], rfl⟩ hi2
    have hbody : traceSuffix path0
        (do
          let zr ← MiddleRuntimeObserve "realA" (partsA.real z)
          let wr ← MiddleRuntimeObserve "realB" (partsB.real w)
          let r ← leaf zr wr
          let zi ← MiddleRuntimeObserve "imagA" (partsA.imag z)
          let wi ← MiddleRuntimeObserve "imagB" (partsB.imag w)
          let i ← leaf zi wi
          MiddleRuntimeObserve "construct" (ops.construct r i)) := by
      apply traceSuffix_bind _ _ _ _
        (traceSuffix_observe "realA" (fun _ => "") (partsA.real z)) _ hi1
      intro zr
      apply traceSuffix_bind _ _ _ _
        (traceSuffix_observe "realB" (fun _ => "") (partsB.real w)) _ hi2
      intro wr
      apply traceSuffix_bind _ _ _ _ (hleaf zr wr) _ hi3
      intro r
      apply traceSuffix_bind _ _ _ _
        (traceSuffix_observe "imagA" (fun _ => "") (partsA.imag z)) _ hi4
      intro zi
      apply traceSuffix_bind _ _ _ _
        (traceSuffix_observe "imagB" (fun _ => "") (partsB.imag w)) _ hi5
      intro wi
      apply traceSuffix_bind _ _ _ _ (hleaf zi wi) _ hi6
      intro i
      exact traceSuffix_observe "construct" (fun _ => "") (ops.construct r i)
    have pathProof : ∀ labels, path0 labels → MiddleBinaryCompletePath labels := by
      intro labels hlabels
      rcases hlabels with ⟨a0, rest0, he0, rfl, h1⟩
      rcases h1 with ⟨a1, rest1, he1, rfl, h2⟩
      rcases h2 with ⟨a2, rest2, he2, ⟨left, hl⟩, h3⟩
      rcases h3 with ⟨a3, rest3, he3, rfl, h4⟩
      rcases h4 with ⟨a4, rest4, he4, rfl, h5⟩
      rcases h5 with ⟨a5, rest5, he5, ⟨right, hr⟩, h6⟩
      refine ⟨left, right, ?_⟩
      simp only [path6, List.cons_append, List.nil_append, he0, he1, he2, he3, he4,
        he5, hl, hr, h6, MiddleBinaryHistory, List.append_assoc]
    have haudit := traceSuffix_mono pathProof hbody
    refine Eq.mp (congrArg (traceSuffix _) ?_) haudit
    simp only [MiddleRuntimeParts]
    repeat
      first
      | rfl
      | (apply congrArg (fun k => _ >>= k); funext value)
      | (split <;> simp only [leaf, *, bind_assoc, pure_bind])
private theorem binaryRecursive_total {E State A B Scalar Result : Type}
    (ops : BinaryConstructOps (MiddleM E State) A B Scalar Result)
    (dispatch : BinaryRecursiveDispatch A B Scalar Result)
    (partsA : ComponentOps (MiddleM E State) A) (partsB : ComponentOps (MiddleM E State) B)
    (hdispatch : ∀ a b, dispatch.same a b = none)
    (hpartsA : MiddlePartsTotal partsA) (hpartsB : MiddlePartsTotal partsB)
    (hscalar : ∀ a b, MiddleTotal (ops.scalar a b))
    (hconstruct : ∀ r i, MiddleTotal (ops.construct r i)) (z : Complex A) (w : Complex B) :
    runtimeTotal
      (binaryComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E State) Option) (ε := E))
        ({ scalar := fun a b => MiddleRuntimeObserve "scalar" (ops.scalar a b)
           construct := fun r i => MiddleRuntimeObserve "construct" (ops.construct r i) } :
          BinaryConstructOps (MiddleRuntime E (MiddleWorld E State)) A B Scalar Result)
        dispatch z w (MiddleRuntimeParts partsA "realA" "imagA")
          (MiddleRuntimeParts partsB "realB" "imagB")) := by
  rw [binaryComplexRecursive]
  simp only [hdispatch, MiddleRuntimeParts]
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "realA" _ (hpartsA.1 z))
  intro zr
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "realB" _ (hpartsB.1 w))
  intro wr
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "scalar" _ (hscalar zr wr))
  intro r
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "imagA" _ (hpartsA.2 z))
  intro zi
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "imagB" _ (hpartsB.2 w))
  intro wi
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "scalar" _ (hscalar zi wi))
  intro i
  exact runtimeTotal_observe "construct" _ (hconstruct r i)

private theorem binaryRecursive_loop_none {E State Scalar Result : Type}
    (ops : BinaryConstructOps (MiddleRuntime E State)
      MiddleRecursiveValue MiddleRecursiveValue Scalar Result)
    (embed : Result → Scalar) (state : State) :
    binaryComplexRecursive
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      ops { same := MiddleDecodePair, embed := embed }
      MiddleLoopValue MiddleLoopValue MiddleLoopParts MiddleLoopParts state = none := by
  have hbad : ∀ z w, z = MiddleLoopValue → w = MiddleLoopValue → ∀ state result,
      binaryComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
        ops { same := MiddleDecodePair, embed := embed } z w
        MiddleLoopParts MiddleLoopParts state = some result → False := by
    apply binaryComplexRecursive.fixpoint_induct
      (motive := fun (recursive : Complex MiddleRecursiveValue → Complex MiddleRecursiveValue → MiddleRuntime E State Result) => ∀ z w, z = MiddleLoopValue → w = MiddleLoopValue →
        ∀ state result, recursive z w state = some result → False)
    · exact Lean.Order.admissible_pi_apply
        (P := fun (z : Complex MiddleRecursiveValue)
          (r : Complex MiddleRecursiveValue → MiddleRuntime E State Result) =>
          ∀ w, z = MiddleLoopValue → w = MiddleLoopValue → ∀ s out, r w s = some out → False)
        (fun z => Lean.Order.admissible_pi_apply
          (P := fun (w : Complex MiddleRecursiveValue) (r : MiddleRuntime E State Result) =>
            z = MiddleLoopValue → w = MiddleLoopValue → ∀ s out, r s = some out → False)
          (fun w => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _ (fun _ =>
            Lean.Order.admissible_pi_apply
              (P := fun (_ : State) (r : Option (Except E Result × State)) =>
                ∀ out, r = some out → False)
              (fun _ => Lean.Order.admissible_pi _ (fun out =>
                Lean.Order.Option.admissible_eq_some False out))))))
    · intro recursive ih z w hz hw initial result hrun
      subst z
      subst w
      unfold MiddleLoopValue at *
      cases hrecursive : recursive ⟨.realAtom, .realAtom⟩ ⟨.realAtom, .realAtom⟩ initial with
      | none =>
          simp [MiddleLoopParts, MiddleLoopValue, MiddleDecodePair, MiddleDecodeComplex,
            recursiveRuntimeBind, bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, hrecursive] at hrun
      | some recursiveResult =>
          exact ih MiddleLoopValue MiddleLoopValue rfl rfl initial recursiveResult hrecursive
  cases hrun : binaryComplexRecursive
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      ops { same := MiddleDecodePair, embed := embed }
      MiddleLoopValue MiddleLoopValue MiddleLoopParts MiddleLoopParts state with
  | none => rfl
  | some result =>
      exact False.elim (hbad MiddleLoopValue MiddleLoopValue rfl rfl state result hrun)

private theorem middleBinaryBodyAudit : MiddleBinaryAudit := by
  intro E State A B Scalar Result ops partsA partsB z w state
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [addComplex, subtractComplex, addWrapComplex, subtractWrapComplex,
      MiddleObserveBinary, MiddleObserveParts]
    middle_observe_steps
    all_goals finish_middle_audit

private theorem middleBinaryRecursiveAudit : MiddleBinaryRecursiveAudit := by
  intro E State A B Scalar Result ops dispatch partsA partsB z w state
  have haudit := traceSuffix_audit MiddleBinaryCompletePath _ state
    (binaryRecursive_suffix ops dispatch partsA partsB z w)
  have htotal : MiddleNoNewDivergence
      ((∀ a b, dispatch.same a b = none) ∧ MiddlePartsTotal partsA ∧ MiddlePartsTotal partsB ∧
        (∀ a b, MiddleTotal (ops.scalar a b)) ∧ (∀ r i, MiddleTotal (ops.construct r i)))
      (MiddleRunRuntime
        (binaryComplexRecursive
          (monotoneBind := Lean.Order.instMonoBindExceptT
            (m := StateT (MiddleWorld E State) Option) (ε := E))
          ({ scalar := fun a b => MiddleRuntimeObserve "scalar" (ops.scalar a b)
             construct := fun r i => MiddleRuntimeObserve "construct" (ops.construct r i) } :
            BinaryConstructOps (MiddleRuntime E (MiddleWorld E State)) A B Scalar Result)
          dispatch z w (MiddleRuntimeParts partsA "realA" "imagA")
            (MiddleRuntimeParts partsB "realB" "imagB")) (state, [])) := by
    intro hnone hfinite
    obtain ⟨⟨outcome, world⟩, hsome⟩ := binaryRecursive_total ops dispatch partsA partsB
      hfinite.1 hfinite.2.1 hfinite.2.2.1 hfinite.2.2.2.1 hfinite.2.2.2.2 z w (state, [])
    cases outcome <;> simp [MiddleRunRuntime, ExceptT.run, hsome] at hnone
  exact ⟨⟨haudit, htotal⟩, ⟨haudit, htotal⟩, ⟨haudit, htotal⟩, ⟨haudit, htotal⟩⟩

private theorem middleBinaryRecursiveDivergence : MiddleBinaryRecursiveDivergence := by
  intro E State Scalar Result ops embed state
  have hnone := binaryRecursive_loop_none ops embed state
  simpa [addComplexFull, subtractComplexFull, addWrapComplexFull, subtractWrapComplexFull,
    MiddleRunRuntime, ExceptT.run, hnone]

-- Abstract effect carriers contain no numeric input binder in this statement.

private def multiplyScalarPath (labels : List String) : Prop :=
  ∃ tree, labels = MiddleMultiplyHistory tree

private theorem multiplyScalarPath_nonempty : ∃ labels, multiplyScalarPath labels :=
  ⟨["multiply"], .leaf, rfl⟩

private theorem multiplyComplete_to_scalar :
    ∀ labels, MiddleMultiplyCompletePath labels → multiplyScalarPath labels := by
  intro labels h
  obtain ⟨rr, ii, ri, ir, h⟩ := h
  exact ⟨.node rr ii ri ir, h⟩

private theorem multiplyRecursive_suffix {E State A B Product R I Result : Type}
    (ops : MultiplyConstructOps (MiddleM E State) A B Product R I Result)
    (dispatch : MultiplyRecursiveDispatch A B Product Result)
    (partsA : ComponentOps (MiddleM E State) A) (partsB : ComponentOps (MiddleM E State) B) :
    ∀ z w, traceSuffix MiddleMultiplyCompletePath
      (multiplyComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E State) Option) (ε := E))
        ({ multiply := fun a b => MiddleRuntimeObserve "multiply" (ops.multiply a b)
           subtract := fun a b => MiddleRuntimeObserve "subtract" (ops.subtract a b)
           add := fun a b => MiddleRuntimeObserve "add" (ops.add a b)
           construct := fun r i => MiddleRuntimeObserve "construct" (ops.construct r i) } :
          MultiplyConstructOps (MiddleRuntime E (MiddleWorld E State)) A B Product R I Result)
        dispatch z w (MiddleRuntimeParts partsA "realA" "imagA")
          (MiddleRuntimeParts partsB "realB" "imagB")) := by
  apply multiplyComplexRecursive.fixpoint_induct
    (motive := fun recursive => ∀ z w, traceSuffix MiddleMultiplyCompletePath (recursive z w))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (run : Complex B → MiddleRuntime E (MiddleWorld E State) Result) => ∀ w, traceSuffix MiddleMultiplyCompletePath (run w))
      (fun z => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex B) (run : MiddleRuntime E (MiddleWorld E State) Result) => traceSuffix MiddleMultiplyCompletePath run)
        (fun w => traceSuffix_admissible _))
  · intro recursive ih z w
    let leaf : A → B → MiddleRuntime E (MiddleWorld E State) Product := fun a b =>
      match dispatch.same a b with
      | some (nextA, nextB) => do
          let result ← recursive nextA nextB
          pure (dispatch.embed result)
      | none => MiddleRuntimeObserve "multiply" (ops.multiply a b)
    have hleaf : ∀ a b, traceSuffix multiplyScalarPath (leaf a b) := by
      intro a b
      dsimp only [leaf]
      cases hsame : dispatch.same a b with
      | none =>
          apply traceSuffix_mono (fun labels h => ⟨.leaf, h⟩)
          exact traceSuffix_observe "multiply" (fun _ => "") (ops.multiply a b)
      | some next =>
          rcases next with ⟨nextA, nextB⟩
          exact traceSuffix_mono multiplyComplete_to_scalar
            (traceSuffix_map _ (recursive nextA nextB) dispatch.embed (ih nextA nextB))
    let path14 := fun labels : List String => labels = ["construct"]
    let path13 := traceConcat (fun labels => labels = ["add"]) path14
    let path12 := traceConcat multiplyScalarPath path13
    let path11 := traceConcat (fun labels => labels = ["realB"]) path12
    let path10 := traceConcat (fun labels => labels = ["imagA"]) path11
    let path9 := traceConcat multiplyScalarPath path10
    let path8 := traceConcat (fun labels => labels = ["imagB"]) path9
    let path7 := traceConcat (fun labels => labels = ["realA"]) path8
    let path6 := traceConcat (fun labels => labels = ["subtract"]) path7
    let path5 := traceConcat multiplyScalarPath path6
    let path4 := traceConcat (fun labels => labels = ["imagB"]) path5
    let path3 := traceConcat (fun labels => labels = ["imagA"]) path4
    let path2 := traceConcat multiplyScalarPath path3
    let path1 := traceConcat (fun labels => labels = ["realB"]) path2
    let path0 := traceConcat (fun labels => labels = ["realA"]) path1
    have hi14 : ∃ labels, path14 labels := ⟨["construct"], rfl⟩
    have hi13 := traceConcat_inhabited (left := fun labels => labels = ["add"])
      ⟨["add"], rfl⟩ hi14
    have hi12 := traceConcat_inhabited multiplyScalarPath_nonempty hi13
    have hi11 := traceConcat_inhabited (left := fun labels => labels = ["realB"])
      ⟨["realB"], rfl⟩ hi12
    have hi10 := traceConcat_inhabited (left := fun labels => labels = ["imagA"])
      ⟨["imagA"], rfl⟩ hi11
    have hi9 := traceConcat_inhabited multiplyScalarPath_nonempty hi10
    have hi8 := traceConcat_inhabited (left := fun labels => labels = ["imagB"])
      ⟨["imagB"], rfl⟩ hi9
    have hi7 := traceConcat_inhabited (left := fun labels => labels = ["realA"])
      ⟨["realA"], rfl⟩ hi8
    have hi6 := traceConcat_inhabited (left := fun labels => labels = ["subtract"])
      ⟨["subtract"], rfl⟩ hi7
    have hi5 := traceConcat_inhabited multiplyScalarPath_nonempty hi6
    have hi4 := traceConcat_inhabited (left := fun labels => labels = ["imagB"])
      ⟨["imagB"], rfl⟩ hi5
    have hi3 := traceConcat_inhabited (left := fun labels => labels = ["imagA"])
      ⟨["imagA"], rfl⟩ hi4
    have hi2 := traceConcat_inhabited multiplyScalarPath_nonempty hi3
    have hi1 := traceConcat_inhabited (left := fun labels => labels = ["realB"])
      ⟨["realB"], rfl⟩ hi2
    have hbody : traceSuffix path0
        (do
          let zr1 ← MiddleRuntimeObserve "realA" (partsA.real z)
          let wr1 ← MiddleRuntimeObserve "realB" (partsB.real w)
          let rr ← leaf zr1 wr1
          let zi1 ← MiddleRuntimeObserve "imagA" (partsA.imag z)
          let wi1 ← MiddleRuntimeObserve "imagB" (partsB.imag w)
          let ii ← leaf zi1 wi1
          let r ← MiddleRuntimeObserve "subtract" (ops.subtract rr ii)
          let zr2 ← MiddleRuntimeObserve "realA" (partsA.real z)
          let wi2 ← MiddleRuntimeObserve "imagB" (partsB.imag w)
          let ri ← leaf zr2 wi2
          let zi2 ← MiddleRuntimeObserve "imagA" (partsA.imag z)
          let wr2 ← MiddleRuntimeObserve "realB" (partsB.real w)
          let ir ← leaf zi2 wr2
          let i ← MiddleRuntimeObserve "add" (ops.add ri ir)
          MiddleRuntimeObserve "construct" (ops.construct r i)) := by
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "realA" (fun _ => "") (partsA.real z)) _ hi1
      intro zr1
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "realB" (fun _ => "") (partsB.real w)) _ hi2
      intro wr1
      apply traceSuffix_bind _ _ _ _ (hleaf zr1 wr1) _ hi3
      intro rr
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "imagA" (fun _ => "") (partsA.imag z)) _ hi4
      intro zi1
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "imagB" (fun _ => "") (partsB.imag w)) _ hi5
      intro wi1
      apply traceSuffix_bind _ _ _ _ (hleaf zi1 wi1) _ hi6
      intro ii
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "subtract" (fun _ => "") (ops.subtract rr ii)) _ hi7
      intro r
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "realA" (fun _ => "") (partsA.real z)) _ hi8
      intro zr2
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "imagB" (fun _ => "") (partsB.imag w)) _ hi9
      intro wi2
      apply traceSuffix_bind _ _ _ _ (hleaf zr2 wi2) _ hi10
      intro ri
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "imagA" (fun _ => "") (partsA.imag z)) _ hi11
      intro zi2
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "realB" (fun _ => "") (partsB.real w)) _ hi12
      intro wr2
      apply traceSuffix_bind _ _ _ _ (hleaf zi2 wr2) _ hi13
      intro ir
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "add" (fun _ => "") (ops.add ri ir)) _ hi14
      intro i
      exact traceSuffix_observe "construct" (fun _ => "") (ops.construct r i)
    have pathProof : ∀ labels, path0 labels → MiddleMultiplyCompletePath labels := by
      intro labels hlabels
      rcases hlabels with ⟨a0, rest0, he0, rfl, h1⟩
      rcases h1 with ⟨a1, rest1, he1, rfl, h2⟩
      rcases h2 with ⟨a2, rest2, he2, ⟨rrTree, ht2⟩, h3⟩
      rcases h3 with ⟨a3, rest3, he3, rfl, h4⟩
      rcases h4 with ⟨a4, rest4, he4, rfl, h5⟩
      rcases h5 with ⟨a5, rest5, he5, ⟨iiTree, ht5⟩, h6⟩
      rcases h6 with ⟨a6, rest6, he6, rfl, h7⟩
      rcases h7 with ⟨a7, rest7, he7, rfl, h8⟩
      rcases h8 with ⟨a8, rest8, he8, rfl, h9⟩
      rcases h9 with ⟨a9, rest9, he9, ⟨riTree, ht9⟩, h10⟩
      rcases h10 with ⟨a10, rest10, he10, rfl, h11⟩
      rcases h11 with ⟨a11, rest11, he11, rfl, h12⟩
      rcases h12 with ⟨a12, rest12, he12, ⟨irTree, ht12⟩, h13⟩
      rcases h13 with ⟨a13, rest13, he13, rfl, h14⟩
      refine ⟨rrTree, iiTree, riTree, irTree, ?_⟩
      simp only [path14, List.cons_append, List.nil_append, he0, he1, he2, he3, he4, he5,
        he6, he7, he8, he9, he10, he11, he12, he13, ht2, ht5, ht9, ht12, h14,
        MiddleMultiplyHistory, List.append_assoc]
    have haudit := traceSuffix_mono pathProof hbody
    refine Eq.mp (congrArg (traceSuffix _) ?_) haudit
    simp only [MiddleRuntimeParts]
    repeat
      first
      | rfl
      | (apply congrArg (fun k => _ >>= k); funext value)
      | (split <;> simp only [leaf, *, bind_assoc, pure_bind])
private theorem multiplyRecursive_total {E State A B Product R I Result : Type}
    (ops : MultiplyConstructOps (MiddleM E State) A B Product R I Result)
    (dispatch : MultiplyRecursiveDispatch A B Product Result)
    (partsA : ComponentOps (MiddleM E State) A) (partsB : ComponentOps (MiddleM E State) B)
    (hdispatch : ∀ a b, dispatch.same a b = none)
    (hpartsA : MiddlePartsTotal partsA) (hpartsB : MiddlePartsTotal partsB)
    (hmultiply : ∀ a b, MiddleTotal (ops.multiply a b))
    (hsubtract : ∀ a b, MiddleTotal (ops.subtract a b))
    (hadd : ∀ a b, MiddleTotal (ops.add a b))
    (hconstruct : ∀ r i, MiddleTotal (ops.construct r i)) (z : Complex A) (w : Complex B) :
    runtimeTotal
      (multiplyComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E State) Option) (ε := E))
        ({ multiply := fun a b => MiddleRuntimeObserve "multiply" (ops.multiply a b)
           subtract := fun a b => MiddleRuntimeObserve "subtract" (ops.subtract a b)
           add := fun a b => MiddleRuntimeObserve "add" (ops.add a b)
           construct := fun r i => MiddleRuntimeObserve "construct" (ops.construct r i) } :
          MultiplyConstructOps (MiddleRuntime E (MiddleWorld E State)) A B Product R I Result)
        dispatch z w (MiddleRuntimeParts partsA "realA" "imagA")
          (MiddleRuntimeParts partsB "realB" "imagB")) := by
  rw [multiplyComplexRecursive]
  simp only [hdispatch, MiddleRuntimeParts]
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "realA" _ (hpartsA.1 z))
  intro zr1
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "realB" _ (hpartsB.1 w))
  intro wr1
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "multiply" _ (hmultiply zr1 wr1))
  intro rr
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "imagA" _ (hpartsA.2 z))
  intro zi1
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "imagB" _ (hpartsB.2 w))
  intro wi1
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "multiply" _ (hmultiply zi1 wi1))
  intro ii
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "subtract" _ (hsubtract rr ii))
  intro r
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "realA" _ (hpartsA.1 z))
  intro zr2
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "imagB" _ (hpartsB.2 w))
  intro wi2
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "multiply" _ (hmultiply zr2 wi2))
  intro ri
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "imagA" _ (hpartsA.2 z))
  intro zi2
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "realB" _ (hpartsB.1 w))
  intro wr2
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "multiply" _ (hmultiply zi2 wr2))
  intro ir
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "add" _ (hadd ri ir))
  intro i
  exact runtimeTotal_observe "construct" _ (hconstruct r i)

private theorem multiplyRecursive_loop_none {E State Product R I Result : Type}
    (ops : MultiplyConstructOps (MiddleRuntime E State)
      MiddleRecursiveValue MiddleRecursiveValue Product R I Result)
    (embed : Result → Product) (state : State) :
    multiplyComplexRecursive
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      ops { same := MiddleDecodePair, embed := embed }
      MiddleLoopValue MiddleLoopValue MiddleLoopParts MiddleLoopParts state = none := by
  have hbad : ∀ z w, z = MiddleLoopValue → w = MiddleLoopValue → ∀ state result,
      multiplyComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
        ops { same := MiddleDecodePair, embed := embed } z w
        MiddleLoopParts MiddleLoopParts state = some result → False := by
    apply multiplyComplexRecursive.fixpoint_induct
      (motive := fun (recursive : Complex MiddleRecursiveValue → Complex MiddleRecursiveValue → MiddleRuntime E State Result) => ∀ z w, z = MiddleLoopValue → w = MiddleLoopValue →
        ∀ state result, recursive z w state = some result → False)
    · exact Lean.Order.admissible_pi_apply
        (P := fun (z : Complex MiddleRecursiveValue)
          (r : Complex MiddleRecursiveValue → MiddleRuntime E State Result) =>
          ∀ w, z = MiddleLoopValue → w = MiddleLoopValue → ∀ s out, r w s = some out → False)
        (fun z => Lean.Order.admissible_pi_apply
          (P := fun (w : Complex MiddleRecursiveValue) (r : MiddleRuntime E State Result) =>
            z = MiddleLoopValue → w = MiddleLoopValue → ∀ s out, r s = some out → False)
          (fun w => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _ (fun _ =>
            Lean.Order.admissible_pi_apply
              (P := fun (_ : State) (r : Option (Except E Result × State)) =>
                ∀ out, r = some out → False)
              (fun _ => Lean.Order.admissible_pi _ (fun out =>
                Lean.Order.Option.admissible_eq_some False out))))))
    · intro recursive ih z w hz hw initial result hrun
      subst z
      subst w
      unfold MiddleLoopValue at *
      cases hrecursive : recursive ⟨.realAtom, .realAtom⟩ ⟨.realAtom, .realAtom⟩ initial with
      | none =>
          simp [MiddleLoopParts, MiddleLoopValue, MiddleDecodePair, MiddleDecodeComplex,
            recursiveRuntimeBind, bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, hrecursive] at hrun
      | some recursiveResult =>
          exact ih MiddleLoopValue MiddleLoopValue rfl rfl initial recursiveResult hrecursive
  cases hrun : multiplyComplexRecursive
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      ops { same := MiddleDecodePair, embed := embed }
      MiddleLoopValue MiddleLoopValue MiddleLoopParts MiddleLoopParts state with
  | none => rfl
  | some result =>
      exact False.elim (hbad MiddleLoopValue MiddleLoopValue rfl rfl state result hrun)

local macro "finish_middle_long_audit" : tactic => `(tactic|
  (simp [MiddleAudit, MiddleNoLocalError, MiddlePrefix, MiddleOnePath,
      MiddleLabels, MiddleLastState, List.mem_cons]
   all_goals solve
   | refine ⟨[], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp
   | refine ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp))

private theorem middleMultiplyBodyAudit : MiddleMultiplyAudit := by
  intro E State A B Product R I Result ops partsA partsB z w state
  constructor
  all_goals
    dsimp only [multiplyComplex, multiplyWrapComplex, MiddleObserveMultiply, MiddleObserveParts]
    middle_observe_steps
    all_goals finish_middle_long_audit

private theorem middleMultiplyRecursiveAudit : MiddleMultiplyRecursiveAudit := by
  intro E State A B Product R I Result ops dispatch partsA partsB z w state
  have haudit := traceSuffix_audit MiddleMultiplyCompletePath _ state
    (multiplyRecursive_suffix ops dispatch partsA partsB z w)
  have htotal : MiddleNoNewDivergence
      ((∀ a b, dispatch.same a b = none) ∧ MiddlePartsTotal partsA ∧ MiddlePartsTotal partsB ∧
        (∀ a b, MiddleTotal (ops.multiply a b)) ∧ (∀ a b, MiddleTotal (ops.subtract a b)) ∧
        (∀ a b, MiddleTotal (ops.add a b)) ∧ (∀ r i, MiddleTotal (ops.construct r i)))
      (MiddleRunRuntime
        (multiplyComplexRecursive
          (monotoneBind := Lean.Order.instMonoBindExceptT
            (m := StateT (MiddleWorld E State) Option) (ε := E))
          ({ multiply := fun a b => MiddleRuntimeObserve "multiply" (ops.multiply a b)
             subtract := fun a b => MiddleRuntimeObserve "subtract" (ops.subtract a b)
             add := fun a b => MiddleRuntimeObserve "add" (ops.add a b)
             construct := fun r i => MiddleRuntimeObserve "construct" (ops.construct r i) } :
            MultiplyConstructOps (MiddleRuntime E (MiddleWorld E State)) A B Product R I Result)
          dispatch z w (MiddleRuntimeParts partsA "realA" "imagA")
            (MiddleRuntimeParts partsB "realB" "imagB")) (state, [])) := by
    intro hnone hfinite
    obtain ⟨⟨outcome, world⟩, hsome⟩ := multiplyRecursive_total ops dispatch partsA partsB
      hfinite.1 hfinite.2.1 hfinite.2.2.1 hfinite.2.2.2.1 hfinite.2.2.2.2.1
      hfinite.2.2.2.2.2.1 hfinite.2.2.2.2.2.2 z w (state, [])
    cases outcome <;> simp [MiddleRunRuntime, ExceptT.run, hsome] at hnone
  exact ⟨⟨haudit, htotal⟩, ⟨haudit, htotal⟩⟩

private theorem middleMultiplyRecursiveDivergence : MiddleMultiplyRecursiveDivergence := by
  intro E State Product R I Result ops embed state
  have hnone := multiplyRecursive_loop_none ops embed state
  simpa [multiplyComplexFull, multiplyWrapComplexFull, MiddleRunRuntime, ExceptT.run, hnone]

-- Abstract effect carriers contain no numeric input binder in this statement.

theorem MiddleBinaryCompleteReasonable_proven : MiddleBinaryCompleteReasonable :=
  ⟨middleBinaryBodyAudit, middleBinaryRecursiveAudit, middleBinaryRecursiveDivergence⟩

theorem MiddleBinaryComplete_proven : MiddleBinaryComplete :=
  MiddleBinaryCompleteReasonable_proven

theorem MiddleMultiplyCompleteReasonable_proven : MiddleMultiplyCompleteReasonable :=
  ⟨middleMultiplyBodyAudit, middleMultiplyRecursiveAudit, middleMultiplyRecursiveDivergence⟩

theorem MiddleMultiplyComplete_proven : MiddleMultiplyComplete :=
  MiddleMultiplyCompleteReasonable_proven

private def rootLabels {E State : Type} (history : List (RootReceipt E State)) : List String :=
  history.map (fun receipt => receipt.label)

private def rootSegment {E State A : Type} (allowed : List String → Prop)
    (initial : State) (outcome : Except (Error E) A) (final : State)
    (history : List (RootReceipt E State)) : Prop :=
  RootStateChain initial final history ∧
  match outcome with
  | .ok _ => allowed (rootLabels history) ∧ (∀ call ∈ history, call.failure = none)
  | .error error => MiddlePrefix allowed (rootLabels history) ∧
      ∃ earlier last, history = earlier ++ [last] ∧
        (∀ call ∈ earlier, call.failure = none) ∧ last.failure = some error

private def rootSuffixResult {E State A : Type} (allowed : List String → Prop)
    (world : RootWorld E State) (result : Except (Error E) A × RootWorld E State) : Prop :=
  ∃ suffix, result.2.2 = world.2 ++ suffix ∧
    rootSegment allowed world.1 result.1 result.2.1 suffix

private def rootSuffix {E State A : Type} (allowed : List String → Prop)
    (action : RootM E (RootWorld E State) A) : Prop :=
  ∀ world result, action world = some result → rootSuffixResult allowed world result

private theorem rootSuffix_admissible {E State A : Type} (allowed : List String → Prop) :
    Lean.Order.admissible (rootSuffix (E := E) (State := State) (A := A) allowed) := by
  unfold rootSuffix
  exact Lean.Order.admissible_pi_apply
    (P := fun (world : RootWorld E State) (o : Option (Except (Error E) A × RootWorld E State)) =>
      ∀ result, o = some result → rootSuffixResult allowed world result)
    (fun _ => Lean.Order.admissible_pi _ (fun result => Lean.Order.Option.admissible_eq_some _ result))

private theorem rootChain_append {E State : Type} {initial middle final : State}
    {xs ys : List (RootReceipt E State)}
    (hx : RootStateChain initial middle xs) (hy : RootStateChain middle final ys) :
    RootStateChain initial final (xs ++ ys) := by
  induction xs generalizing initial with
  | nil =>
      have h : middle = initial := hx
      subst middle
      exact hy
  | cons receipt rest ih =>
      exact ⟨hx.1, ih (initial := receipt.after) hx.2⟩

private theorem rootSegment_mono {E State A : Type}
    {left right : List String → Prop} (h : ∀ labels, left labels → right labels)
    {initial final : State} {outcome : Except (Error E) A}
    {history : List (RootReceipt E State)}
    (ha : rootSegment left initial outcome final history) :
    rootSegment right initial outcome final history := by
  refine ⟨ha.1, ?_⟩
  cases outcome with
  | ok value => exact ⟨h _ ha.2.1, ha.2.2⟩
  | error error =>
      obtain ⟨completion, hcompletion⟩ := ha.2.1
      exact ⟨⟨completion, h _ hcompletion⟩, ha.2.2⟩

private theorem rootSuffix_mono {E State A : Type}
    {left right : List String → Prop} (h : ∀ labels, left labels → right labels)
    {action : RootM E (RootWorld E State) A}
    (ha : rootSuffix left action) : rootSuffix right action := by
  intro world result hrun
  obtain ⟨suffix, hhistory, hsegment⟩ := ha world result hrun
  exact ⟨suffix, hhistory, rootSegment_mono h hsegment⟩

private theorem rootSegment_after_success {E State A B : Type}
    {left right : List String → Prop} {initial middle final : State}
    {a : A} {outcome : Except (Error E) B} {xs ys : List (RootReceipt E State)}
    (hx : rootSegment left initial (.ok a) middle xs)
    (hy : rootSegment right middle outcome final ys) :
    rootSegment (traceConcat left right) initial outcome final (xs ++ ys) := by
  refine ⟨rootChain_append hx.1 hy.1, ?_⟩
  cases outcome with
  | ok value =>
      refine ⟨⟨rootLabels xs, rootLabels ys, ?_, hx.2.1, hy.2.1⟩, ?_⟩
      · simp [rootLabels]
      · intro receipt hreceipt
        rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
        · exact hx.2.2 receipt hreceipt
        · exact hy.2.2 receipt hreceipt
  | error error =>
      rcases hy.2 with ⟨⟨completion, hcompletion⟩, earlier, last, hhistory, hgood, herror⟩
      refine ⟨⟨completion, rootLabels xs, rootLabels ys ++ completion, ?_, hx.2.1, hcompletion⟩,
        xs ++ earlier, last, ?_, ?_, herror⟩
      · simp [rootLabels, List.append_assoc]
      · simp only [hhistory, List.append_assoc]
      · intro receipt hreceipt
        rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
        · exact hx.2.2 receipt hreceipt
        · exact hgood receipt hreceipt

private theorem rootSegment_error_left {E State A B : Type}
    {left right : List String → Prop} {initial final : State} {error : Error E}
    {history : List (RootReceipt E State)} (inhabitedRight : ∃ word, right word)
    (h : rootSegment (A := A) left initial (.error error) final history) :
    rootSegment (A := B) (traceConcat left right) initial (.error error) final history := by
  rcases h with ⟨hchain, ⟨completion, hcompletion⟩, herror⟩
  obtain ⟨word, hword⟩ := inhabitedRight
  refine ⟨hchain, ⟨completion ++ word, rootLabels history ++ completion, word,
    ?_, hcompletion, hword⟩, herror⟩
  simp only [List.append_assoc]

private theorem rootSuffix_bind {E State A B : Type}
    (left right : List String → Prop)
    (action : RootM E (RootWorld E State) A)
    (next : A → RootM E (RootWorld E State) B)
    (hleft : rootSuffix left action)
    (hright : ∀ value, rootSuffix right (next value))
    (inhabitedRight : ∃ word, right word) :
    rootSuffix (traceConcat left right) (action >>= next) := by
  intro world result hrun
  rw [recursiveRuntimeBind] at hrun
  cases hfirst : action world with
  | none => simp [hfirst] at hrun
  | some firstResult =>
      obtain ⟨xs, hxs, hleftSegment⟩ := hleft world firstResult hfirst
      rcases firstResult with ⟨firstOutcome, middle, middleHistory⟩
      dsimp only at hxs hleftSegment
      cases firstOutcome with
      | error error =>
          simp only [hfirst, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hxs, rootSegment_error_left inhabitedRight hleftSegment⟩
      | ok value =>
          simp only [hfirst] at hrun
          obtain ⟨ys, hys, hrightSegment⟩ := hright value _ _ hrun
          refine ⟨xs ++ ys, ?_, rootSegment_after_success hleftSegment hrightSegment⟩
          simpa only [hxs, List.append_assoc] using hys

private theorem rootSuffix_pure {E State A : Type} (value : A) :
    rootSuffix (E := E) (State := State) (fun labels => labels = []) (pure value) := by
  intro world result hrun
  change some (.ok value, world) = some result at hrun
  cases hrun
  refine ⟨[], by simp, rfl, rfl, ?_⟩
  simp

private theorem rootSuffix_observe {E State A : Type} (label : String)
    (info : A → String) (action : RootM E State A) :
    rootSuffix (fun labels => labels = [label]) (rootObserveInfo label info action) := by
  intro world result hrun
  rcases world with ⟨state, beforeLog⟩
  cases ha : action state with
  | none => simp [rootObserveInfo, ha] at hrun
  | some oldResult =>
      rcases oldResult with ⟨outcome, after⟩
      cases outcome with
      | error error =>
          simp only [rootObserveInfo, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, "", some error, state, after⟩], rfl, ⟨rfl, rfl⟩,
            ⟨[], rfl⟩, [], _, rfl, ?_, rfl⟩
          simp
      | ok value =>
          simp only [rootObserveInfo, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, info value, none, state, after⟩], rfl, ⟨rfl, rfl⟩, rfl, ?_⟩
          simp

private def predicateLastPath (leaf combine : String) (labels : List String) : Prop :=
  ∃ last, labels.getLast? = some last ∧ (last = leaf ∨ last = combine)

private def predicateRootPath (first leaf combine : String) (labels : List String) : Prop :=
  labels.head? = some first ∧ predicateLastPath leaf combine labels

private theorem predicateLastPath_nonempty (leaf combine : String) :
    ∃ labels, predicateLastPath leaf combine labels :=
  ⟨[leaf], leaf, rfl, Or.inl rfl⟩

private theorem rootSuffix_predicate_audit {E State A : Type} (first leaf combine : String)
    (action : RootM E (RootWorld E State) A) (state : State)
    (h : rootSuffix (predicateRootPath first leaf combine) action) :
    RootRecursiveAudit first [leaf, combine] RootNoLocalError state (action (state, [])) := by
  cases hr : action (state, []) with
  | none => trivial
  | some result =>
      obtain ⟨suffix, hhistory, hsegment⟩ := h (state, []) result hr
      simp only [List.nil_append] at hhistory
      rcases result with ⟨outcome, final, history⟩
      dsimp only at hhistory hsegment
      subst history
      refine ⟨hsegment.1, ?_, ?_⟩
      · cases outcome with
        | ok value =>
            cases suffix with
            | nil =>
                have hh := hsegment.2.1.1
                simp [rootLabels] at hh
            | cons head tail =>
                refine ⟨head, tail, rfl, ?_⟩
                exact Option.some.inj hsegment.2.1.1
        | error error =>
            rcases hsegment.2.2 with ⟨earlier, last, hshape, hgood, hfailure⟩
            obtain ⟨completion, hcompletion⟩ := hsegment.2.1
            cases suffix with
            | nil => simp at hshape
            | cons head tail =>
                refine ⟨head, tail, rfl, ?_⟩
                exact Option.some.inj hcompletion.1
      · cases outcome with
        | ok value =>
            refine ⟨hsegment.2.2, ?_⟩
            obtain ⟨label, hlabel, hallowed⟩ := hsegment.2.1.2
            cases hlast : suffix.getLast? with
            | none =>
                simp [rootLabels, List.getLast?_map, hlast] at hlabel
            | some last =>
                have hlabel' : last.label = label := by
                  simpa [rootLabels, List.getLast?_map, hlast] using hlabel
                refine ⟨last, rfl, ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false]
                simpa only [hlabel'] using hallowed
        | error error =>
            rcases hsegment.2.2 with ⟨earlier, last, hshape, hgood, hfailure⟩
            exact ⟨earlier, last, hshape, hgood, Or.inl hfailure⟩

private theorem rootPredicate_body {E State A Other : Type}
    (leaf combine : String)
    (real imag : RootM E State A)
    (firstScalar secondScalar : A → RootM E (RootWorld E State) (PredicateValue Other))
    (join : PredicateValue Other → PredicateValue Other →
      RootM E (RootWorld E State) (PredicateValue Other))
    (hfirst : ∀ a, rootSuffix (fun _ => True) (firstScalar a))
    (hsecond : ∀ a, rootSuffix (predicateLastPath leaf combine) (secondScalar a))
    (hjoin : ∀ a b, rootSuffix (fun labels => labels = [] ∨ labels = [combine]) (join a b)) :
    rootSuffix (predicateRootPath "real" leaf combine)
      (do
        let r ← rootObserve "real" real
        let rp ← firstScalar r
        let i ← rootObserve "imag" imag
        let ip ← secondScalar i
        join rp ip) := by
  let path4 := fun labels : List String => labels = [] ∨ labels = [combine]
  let path3 := traceConcat (predicateLastPath leaf combine) path4
  let path2 := traceConcat (fun labels => labels = ["imag"]) path3
  let path1 := traceConcat (fun _ => True) path2
  let path0 := traceConcat (fun labels => labels = ["real"]) path1
  have hi4 : ∃ labels, path4 labels := ⟨[], Or.inl rfl⟩
  have hi3 := traceConcat_inhabited (predicateLastPath_nonempty leaf combine) hi4
  have hi2 := traceConcat_inhabited (left := fun labels => labels = ["imag"])
    ⟨["imag"], rfl⟩ hi3
  have hi1 := traceConcat_inhabited (left := fun _ => True) ⟨[], trivial⟩ hi2
  have hbody : rootSuffix path0
      (do
        let r ← rootObserve "real" real
        let rp ← firstScalar r
        let i ← rootObserve "imag" imag
        let ip ← secondScalar i
        join rp ip) := by
    apply rootSuffix_bind _ _ _ _ (rootSuffix_observe "real" (fun _ => "") real) _ hi1
    intro r
    apply rootSuffix_bind _ _ _ _ (hfirst r) _ hi2
    intro rp
    apply rootSuffix_bind _ _ _ _ (rootSuffix_observe "imag" (fun _ => "") imag) _ hi3
    intro i
    apply rootSuffix_bind _ _ _ _ (hsecond i) _ hi4
    intro ip
    exact hjoin rp ip
  apply rootSuffix_mono _ hbody
  intro labels hlabels
  rcases hlabels with ⟨a0, r0, he0, rfl, a1, r1, he1, hlast1,
    a2, r2, he2, rfl, a3, r3, he3, ⟨last, hlast, hallowed⟩, hjoinword⟩
  refine ⟨?_, ?_⟩
  · simp only [he0, List.singleton_append, List.head?_cons]
  · rcases hjoinword with rfl | rfl
    · refine ⟨last, ?_, hallowed⟩
      rw [he0, he1, he2, he3]
      simp only [List.getLast?_append, List.getLast?_singleton, List.getLast?_nil, hlast] <;> rfl
    · refine ⟨combine, ?_, Or.inr rfl⟩
      rw [he0, he1, he2, he3]
      simp only [List.getLast?_append, List.getLast?_singleton, List.getLast?_nil] <;> rfl

private theorem rootPredicate_and {E State A Other : Type}
    (ops : PredicateOps (RootM E State) A Other)
    (a b : PredicateValue Other) :
    rootSuffix (fun labels => labels = [] ∨ labels = ["and"])
      (predicateAnd (rootObservedPredicates ops) a b) := by
  cases a <;> cases b
  · exact rootSuffix_mono (fun _ h => Or.inl h) (rootSuffix_pure _)
  all_goals
    exact rootSuffix_mono (fun _ h => Or.inr h)
      (rootSuffix_observe "and" MiddlePredicateInfo _)

private theorem rootPredicate_or {E State A Other : Type}
    (ops : PredicateOps (RootM E State) A Other)
    (a b : PredicateValue Other) :
    rootSuffix (fun labels => labels = [] ∨ labels = ["or"])
      (predicateOr (rootObservedPredicates ops) a b) := by
  cases a <;> cases b
  · exact rootSuffix_mono (fun _ h => Or.inl h) (rootSuffix_pure _)
  all_goals
    exact rootSuffix_mono (fun _ h => Or.inr h)
      (rootSuffix_observe "or" MiddlePredicateInfo _)

private theorem rootPredicate_leaf {E State A : Type} (leaf combine : String)
    (info : A → String) (action : RootM E State A) :
    rootSuffix (predicateLastPath leaf combine) (rootObserveInfo leaf info action) := by
  apply rootSuffix_mono _ (rootSuffix_observe leaf info action)
  intro labels hlabels
  subst labels
  exact ⟨leaf, rfl, Or.inl rfl⟩

private theorem finiteRecursive_suffix {E State A Other : Type}
    (ops : PredicateOps (RootM E State) A Other) (target : A → PredicateTarget A)
    (parts : ComponentOps (RootM E State) A) :
    ∀ z, rootSuffix (predicateRootPath "real" "isfinite" "and")
      (finiteComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)) := by
  apply finiteComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (RootWorld E State) Option) (ε := Error E))
    (motive := fun recursive => ∀ z,
      rootSuffix (predicateRootPath "real" "isfinite" "and") (recursive z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (run : RootM E (RootWorld E State) (PredicateValue Other)) =>
        rootSuffix (predicateRootPath "real" "isfinite" "and") run)
      (fun _ => rootSuffix_admissible _)
  · intro recursive ih z
    let leaf : A → RootM E (RootWorld E State) (PredicateValue Other) := fun value =>
      match target value with
      | .inherited next => recursive next
      | .selectedOther => rootObserveInfo "isfinite" MiddlePredicateInfo (ops.isfinite value)
    have hleaf : ∀ value, rootSuffix (predicateLastPath "isfinite" "and") (leaf value) := by
      intro value
      dsimp only [leaf]
      cases htarget : target value with
      | inherited next => exact rootSuffix_mono (fun _ h => h.2) (ih next)
      | selectedOther => exact rootPredicate_leaf "isfinite" "and" MiddlePredicateInfo (ops.isfinite value)
    change rootSuffix (predicateRootPath "real" "isfinite" "and")
      (do
        let r ← rootObserve "real" (parts.real z)
        let rp ← leaf r
        let i ← rootObserve "imag" (parts.imag z)
        let ip ← leaf i
        predicateAnd (rootObservedPredicates ops) rp ip)
    apply rootPredicate_body "isfinite" "and"
    · intro value
      exact rootSuffix_mono (fun _ _ => trivial) (hleaf value)
    · exact hleaf
    · exact rootPredicate_and ops

private theorem nanRecursive_suffix {E State A Other : Type}
    (ops : PredicateOps (RootM E State) A Other) (target : A → PredicateTarget A)
    (parts : ComponentOps (RootM E State) A) :
    ∀ z, rootSuffix (predicateRootPath "real" "isnan" "or")
      (nanComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)) := by
  apply nanComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (RootWorld E State) Option) (ε := Error E))
    (motive := fun recursive => ∀ z,
      rootSuffix (predicateRootPath "real" "isnan" "or") (recursive z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (run : RootM E (RootWorld E State) (PredicateValue Other)) =>
        rootSuffix (predicateRootPath "real" "isnan" "or") run)
      (fun _ => rootSuffix_admissible _)
  · intro recursive ih z
    let leaf : A → RootM E (RootWorld E State) (PredicateValue Other) := fun value =>
      match target value with
      | .inherited next => recursive next
      | .selectedOther => rootObserveInfo "isnan" MiddlePredicateInfo (ops.isnan value)
    have hleaf : ∀ value, rootSuffix (predicateLastPath "isnan" "or") (leaf value) := by
      intro value
      dsimp only [leaf]
      cases htarget : target value with
      | inherited next => exact rootSuffix_mono (fun _ h => h.2) (ih next)
      | selectedOther => exact rootPredicate_leaf "isnan" "or" MiddlePredicateInfo (ops.isnan value)
    change rootSuffix (predicateRootPath "real" "isnan" "or")
      (do
        let r ← rootObserve "real" (parts.real z)
        let rp ← leaf r
        let i ← rootObserve "imag" (parts.imag z)
        let ip ← leaf i
        predicateOr (rootObservedPredicates ops) rp ip)
    apply rootPredicate_body "isnan" "or"
    · intro value
      exact rootSuffix_mono (fun _ _ => trivial) (hleaf value)
    · exact hleaf
    · exact rootPredicate_or ops

private theorem infiniteRecursive_suffix {E State A Other : Type}
    (ops : PredicateOps (RootM E State) A Other) (target : A → PredicateTarget A)
    (parts : ComponentOps (RootM E State) A) :
    ∀ z, rootSuffix (predicateRootPath "real" "isinf" "or")
      (infiniteComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)) := by
  apply infiniteComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (RootWorld E State) Option) (ε := Error E))
    (motive := fun recursive => ∀ z,
      rootSuffix (predicateRootPath "real" "isinf" "or") (recursive z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (run : RootM E (RootWorld E State) (PredicateValue Other)) =>
        rootSuffix (predicateRootPath "real" "isinf" "or") run)
      (fun _ => rootSuffix_admissible _)
  · intro recursive ih z
    let leaf : A → RootM E (RootWorld E State) (PredicateValue Other) := fun value =>
      match target value with
      | .inherited next => recursive next
      | .selectedOther => rootObserveInfo "isinf" MiddlePredicateInfo (ops.isinf value)
    have hleaf : ∀ value, rootSuffix (predicateLastPath "isinf" "or") (leaf value) := by
      intro value
      dsimp only [leaf]
      cases htarget : target value with
      | inherited next => exact rootSuffix_mono (fun _ h => h.2) (ih next)
      | selectedOther => exact rootPredicate_leaf "isinf" "or" MiddlePredicateInfo (ops.isinf value)
    change rootSuffix (predicateRootPath "real" "isinf" "or")
      (do
        let r ← rootObserve "real" (parts.real z)
        let rp ← leaf r
        let i ← rootObserve "imag" (parts.imag z)
        let ip ← leaf i
        predicateOr (rootObservedPredicates ops) rp ip)
    apply rootPredicate_body "isinf" "or"
    · intro value
      exact rootSuffix_mono (fun _ _ => trivial) (hleaf value)
    · exact hleaf
    · exact rootPredicate_or ops

private theorem zeroRecursive_suffix {E State A Other : Type}
    (ops : PredicateOps (RootM E State) A Other) (target : A → PredicateTarget A)
    (parts : ComponentOps (RootM E State) A) :
    ∀ z, rootSuffix (predicateRootPath "real" "iszero" "and")
      (zeroComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)) := by
  apply zeroComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (RootWorld E State) Option) (ε := Error E))
    (motive := fun recursive => ∀ z,
      rootSuffix (predicateRootPath "real" "iszero" "and") (recursive z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (run : RootM E (RootWorld E State) (PredicateValue Other)) =>
        rootSuffix (predicateRootPath "real" "iszero" "and") run)
      (fun _ => rootSuffix_admissible _)
  · intro recursive ih z
    let leaf : A → RootM E (RootWorld E State) (PredicateValue Other) := fun value =>
      match target value with
      | .inherited next => recursive next
      | .selectedOther => rootObserveInfo "iszero" MiddlePredicateInfo (ops.iszero value)
    have hleaf : ∀ value, rootSuffix (predicateLastPath "iszero" "and") (leaf value) := by
      intro value
      dsimp only [leaf]
      cases htarget : target value with
      | inherited next => exact rootSuffix_mono (fun _ h => h.2) (ih next)
      | selectedOther => exact rootPredicate_leaf "iszero" "and" MiddlePredicateInfo (ops.iszero value)
    change rootSuffix (predicateRootPath "real" "iszero" "and")
      (do
        let r ← rootObserve "real" (parts.real z)
        let rp ← leaf r
        let i ← rootObserve "imag" (parts.imag z)
        let ip ← leaf i
        predicateAnd (rootObservedPredicates ops) rp ip)
    apply rootPredicate_body "iszero" "and"
    · intro value
      exact rootSuffix_mono (fun _ _ => trivial) (hleaf value)
    · exact hleaf
    · exact rootPredicate_and ops

private theorem oneRecursive_suffix {E State A Other : Type}
    (ops : PredicateOps (RootM E State) A Other) (target : A → PredicateTarget A)
    (parts : ComponentOps (RootM E State) A) :
    ∀ z, rootSuffix (predicateRootPath "real" "iszero" "and")
      (oneComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)) := by
  apply oneComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (RootWorld E State) Option) (ε := Error E))
    (motive := fun recursive => ∀ z,
      rootSuffix (predicateRootPath "real" "iszero" "and") (recursive z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (run : RootM E (RootWorld E State) (PredicateValue Other)) =>
        rootSuffix (predicateRootPath "real" "iszero" "and") run)
      (fun _ => rootSuffix_admissible _)
  · intro recursive ih z
    let leaf : A → RootM E (RootWorld E State) (PredicateValue Other) := fun value =>
      match target value with
      | .inherited next => recursive next
      | .selectedOther => rootObserveInfo "isone" MiddlePredicateInfo (ops.isone value)
    have hfirst : ∀ value, rootSuffix (fun _ => True) (leaf value) := by
      intro value
      dsimp only [leaf]
      cases htarget : target value with
      | inherited next => exact rootSuffix_mono (fun _ _ => trivial) (ih next)
      | selectedOther =>
          exact rootSuffix_mono (fun _ _ => trivial)
            (rootSuffix_observe "isone" MiddlePredicateInfo (ops.isone value))
    change rootSuffix (predicateRootPath "real" "iszero" "and")
      (do
        let r ← rootObserve "real" (parts.real z)
        let rp ← leaf r
        let i ← rootObserve "imag" (parts.imag z)
        let ip ← rootObserveInfo "iszero" MiddlePredicateInfo (ops.iszero i)
        predicateAnd (rootObservedPredicates ops) rp ip)
    apply rootPredicate_body "iszero" "and"
    · exact hfirst
    · intro value
      exact rootPredicate_leaf "iszero" "and" MiddlePredicateInfo (ops.iszero value)
    · exact rootPredicate_and ops

private theorem integerRecursive_suffix {E State A Other : Type}
    (ops : PredicateOps (RootM E State) A Other) (target : A → PredicateTarget A)
    (parts : ComponentOps (RootM E State) A)
    (isrealCall : Complex A → RootM E State (PredicateValue Other)) :
    ∀ z, rootSuffix (predicateRootPath "isreal" "isinteger" "and")
      (integerComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (RootWorld E State) Option) (ε := Error E))
        (rootObservedPredicates ops) target z (rootObservedParts parts)
        (fun value => rootObserveInfo "isreal" MiddlePredicateInfo (isrealCall value))) := by
  apply integerComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (RootWorld E State) Option) (ε := Error E))
    (motive := fun recursive => ∀ z,
      rootSuffix (predicateRootPath "isreal" "isinteger" "and") (recursive z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (run : RootM E (RootWorld E State) (PredicateValue Other)) =>
        rootSuffix (predicateRootPath "isreal" "isinteger" "and") run)
      (fun _ => rootSuffix_admissible _)
  · intro recursive ih z
    let leaf : A → RootM E (RootWorld E State) (PredicateValue Other) := fun value =>
      match target value with
      | .inherited next => recursive next
      | .selectedOther => rootObserveInfo "isinteger" MiddlePredicateInfo (ops.isinteger value)
    have hleaf : ∀ value, rootSuffix (predicateLastPath "isinteger" "and") (leaf value) := by
      intro value
      dsimp only [leaf]
      cases htarget : target value with
      | inherited next => exact rootSuffix_mono (fun _ h => h.2) (ih next)
      | selectedOther => exact rootPredicate_leaf "isinteger" "and" MiddlePredicateInfo (ops.isinteger value)
    let path3 := fun labels : List String => labels = [] ∨ labels = ["and"]
    let path2 := traceConcat (predicateLastPath "isinteger" "and") path3
    let path1 := traceConcat (fun labels => labels = ["real"]) path2
    let path0 := traceConcat (fun labels => labels = ["isreal"]) path1
    have hi3 : ∃ labels, path3 labels := ⟨[], Or.inl rfl⟩
    have hi2 := traceConcat_inhabited (predicateLastPath_nonempty "isinteger" "and") hi3
    have hi1 := traceConcat_inhabited (left := fun labels => labels = ["real"])
      ⟨["real"], rfl⟩ hi2
    have hbody : rootSuffix path0
        (do
          let r ← rootObserveInfo "isreal" MiddlePredicateInfo (isrealCall z)
          let value ← rootObserve "real" (parts.real z)
          let i ← leaf value
          predicateAnd (rootObservedPredicates ops) r i) := by
      apply rootSuffix_bind _ _ _ _
        (rootSuffix_observe "isreal" MiddlePredicateInfo (isrealCall z)) _ hi1
      intro r
      apply rootSuffix_bind _ _ _ _
        (rootSuffix_observe "real" (fun _ => "") (parts.real z)) _ hi2
      intro value
      apply rootSuffix_bind _ _ _ _ (hleaf value) _ hi3
      intro i
      exact rootPredicate_and ops r i
    apply rootSuffix_mono _ hbody
    intro labels hlabels
    rcases hlabels with ⟨a0, r0, he0, rfl, a1, r1, he1, rfl,
      a2, r2, he2, ⟨last, hlast, hallowed⟩, hjoinword⟩
    refine ⟨?_, ?_⟩
    · simp only [he0, List.singleton_append, List.head?_cons]
    · rcases hjoinword with rfl | rfl
      · refine ⟨last, ?_, hallowed⟩
        rw [he0, he1, he2]
        simp only [List.getLast?_append, List.getLast?_singleton, List.getLast?_nil, hlast] <;> rfl
      · refine ⟨"and", ?_, Or.inr rfl⟩
        rw [he0, he1, he2]
        simp only [List.getLast?_append, List.getLast?_singleton, List.getLast?_nil] <;> rfl

/-- These signatures quantify abstract selected-method carriers. They expose
no machine-integer or floating-point input on which a numerical restriction
can be imposed, so each reasonable-input tier has the same statement. -/

theorem IntegerComplexRecursiveEffectsReasonable_proven :
    IntegerComplexRecursiveEffectsReasonable := by
  intro E State A Other ops target parts isrealCall z state
  exact rootSuffix_predicate_audit "isreal" "isinteger" "and" _ state
    (integerRecursive_suffix ops target parts isrealCall z)

theorem IntegerComplexRecursiveEffects_proven : IntegerComplexRecursiveEffects :=
  IntegerComplexRecursiveEffectsReasonable_proven

theorem FiniteComplexRecursiveEffectsReasonable_proven : FiniteComplexRecursiveEffectsReasonable := by
  intro E State A Other ops target parts z state
  exact rootSuffix_predicate_audit "real" "isfinite" "and" _ state
    (finiteRecursive_suffix ops target parts z)

theorem FiniteComplexRecursiveEffects_proven : FiniteComplexRecursiveEffects :=
  FiniteComplexRecursiveEffectsReasonable_proven

theorem NaNComplexRecursiveEffectsReasonable_proven : NaNComplexRecursiveEffectsReasonable := by
  intro E State A Other ops target parts z state
  exact rootSuffix_predicate_audit "real" "isnan" "or" _ state
    (nanRecursive_suffix ops target parts z)

theorem NaNComplexRecursiveEffects_proven : NaNComplexRecursiveEffects :=
  NaNComplexRecursiveEffectsReasonable_proven

theorem InfiniteComplexRecursiveEffectsReasonable_proven : InfiniteComplexRecursiveEffectsReasonable := by
  intro E State A Other ops target parts z state
  exact rootSuffix_predicate_audit "real" "isinf" "or" _ state
    (infiniteRecursive_suffix ops target parts z)

theorem InfiniteComplexRecursiveEffects_proven : InfiniteComplexRecursiveEffects :=
  InfiniteComplexRecursiveEffectsReasonable_proven

theorem ZeroComplexRecursiveEffectsReasonable_proven : ZeroComplexRecursiveEffectsReasonable := by
  intro E State A Other ops target parts z state
  exact rootSuffix_predicate_audit "real" "iszero" "and" _ state
    (zeroRecursive_suffix ops target parts z)

theorem ZeroComplexRecursiveEffects_proven : ZeroComplexRecursiveEffects :=
  ZeroComplexRecursiveEffectsReasonable_proven

theorem OneComplexRecursiveEffectsReasonable_proven : OneComplexRecursiveEffectsReasonable := by
  intro E State A Other ops target parts z state
  exact rootSuffix_predicate_audit "real" "iszero" "and" _ state
    (oneRecursive_suffix ops target parts z)

theorem OneComplexRecursiveEffects_proven : OneComplexRecursiveEffects :=
  OneComplexRecursiveEffectsReasonable_proven

private theorem recursiveBoolAnd_true (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem traceSuffix_pure {E State A : Type} (value : A) :
    traceSuffix (E := E) (State := State) (fun labels => labels = []) (pure value) := by
  intro world result hrun
  change some (.ok value, world) = some result at hrun
  cases hrun
  refine ⟨[], by simp, ?_⟩
  simp [traceSegment, MiddleLabels, MiddleLastState]

private def equalityGood {E State : Type} (history : List (MiddleCall E State)) : Prop :=
  ∀ call ∈ history, call.label = "equal" → call.detail = "true" ∨ call.detail = "false"

private def equalityTrue {E State : Type} (history : List (MiddleCall E State)) : Prop :=
  ∀ call ∈ history, call.label = "equal" → call.detail = "true"

private def equalityNoAnd {E State : Type} (history : List (MiddleCall E State)) : Prop :=
  ∀ call ∈ history, call.label ≠ "and"

private def equalityEvidence {E State Other : Type}
    (outcome : Except E (PredicateValue Other)) (history : List (MiddleCall E State)) : Prop :=
  equalityGood history → equalityNoAnd history ∧
    match outcome with
    | .error _ => True
    | .ok result => ∃ value : Bool, result = .boolean value ∧
        (value = true ↔ equalityTrue history)

private def equalityTruthSuffix {E State Other : Type}
    (action : MiddleRuntime E (MiddleWorld E State) (PredicateValue Other)) : Prop :=
  ∀ world result, action world = some result →
    ∃ suffix, result.2.2 = world.2 ++ suffix ∧ equalityEvidence result.1 suffix

private def equalityNeutralSuffix {E State A : Type}
    (action : MiddleRuntime E (MiddleWorld E State) A) : Prop :=
  ∀ world result, action world = some result →
    ∃ suffix, result.2.2 = world.2 ++ suffix ∧
      ∀ call ∈ suffix, call.label ≠ "equal" ∧ call.label ≠ "and"

private theorem equalityTruthSuffix_admissible {E State Other : Type} :
    Lean.Order.admissible (equalityTruthSuffix (E := E) (State := State) (Other := Other)) := by
  unfold equalityTruthSuffix
  exact Lean.Order.admissible_pi_apply
    (P := fun (world : MiddleWorld E State)
      (o : Option (Except E (PredicateValue Other) × MiddleWorld E State)) =>
      ∀ result, o = some result → ∃ suffix, result.2.2 = world.2 ++ suffix ∧ equalityEvidence result.1 suffix)
    (fun _ => Lean.Order.admissible_pi _ (fun result => Lean.Order.Option.admissible_eq_some _ result))

private theorem equalityGood_append {E State : Type} (xs ys : List (MiddleCall E State)) :
    equalityGood (xs ++ ys) ↔ equalityGood xs ∧ equalityGood ys := by
  constructor
  · intro h
    constructor
    · intro call hcall hlabel
      exact h call (List.mem_append.mpr (Or.inl hcall)) hlabel
    · intro call hcall hlabel
      exact h call (List.mem_append.mpr (Or.inr hcall)) hlabel
  · rintro ⟨hx, hy⟩ call hcall hlabel
    rcases List.mem_append.mp hcall with hcall | hcall
    · exact hx call hcall hlabel
    · exact hy call hcall hlabel

private theorem equalityTrue_append {E State : Type} (xs ys : List (MiddleCall E State)) :
    equalityTrue (xs ++ ys) ↔ equalityTrue xs ∧ equalityTrue ys := by
  constructor
  · intro h
    constructor
    · intro call hcall hlabel
      exact h call (List.mem_append.mpr (Or.inl hcall)) hlabel
    · intro call hcall hlabel
      exact h call (List.mem_append.mpr (Or.inr hcall)) hlabel
  · rintro ⟨hx, hy⟩ call hcall hlabel
    rcases List.mem_append.mp hcall with hcall | hcall
    · exact hx call hcall hlabel
    · exact hy call hcall hlabel

private theorem equalityNoAnd_append {E State : Type} {xs ys : List (MiddleCall E State)}
    (hx : equalityNoAnd xs) (hy : equalityNoAnd ys) : equalityNoAnd (xs ++ ys) := by
  intro call hcall
  rcases List.mem_append.mp hcall with hcall | hcall
  · exact hx call hcall
  · exact hy call hcall

private theorem equalityEvidence_boolean {E State Other : Type} (value : Bool)
    (history : List (MiddleCall E State))
    (he : equalityEvidence (E := E) (Other := Other) (.ok (.boolean value)) history)
    (hg : equalityGood history) :
    equalityNoAnd history ∧ (value = true ↔ equalityTrue history) := by
  obtain ⟨hn, answer, hvalue, htruth⟩ := he hg
  cases hvalue
  exact ⟨hn, htruth⟩

private theorem equalityEvidence_other {E State Other : Type} (value : Other)
    (history : List (MiddleCall E State))
    (he : equalityEvidence (E := E) (.ok (.other value)) history)
    (hg : equalityGood history) : False := by
  obtain ⟨_, answer, hvalue, _⟩ := he hg
  cases hvalue

private theorem equalityNeutral_observe {E State A : Type} (label : String)
    (info : A → String) (action : MiddleM E State A)
    (heq : label ≠ "equal") (hand : label ≠ "and") :
    equalityNeutralSuffix (MiddleToRuntime (MiddleObserveInfo label info action)) := by
  intro world result hrun
  rcases world with ⟨state, beforeLog⟩
  cases ha : action.run state with
  | none => simp [MiddleToRuntime, MiddleObserveInfo, ha] at hrun
  | some oldResult =>
      cases oldResult with
      | error pair =>
          rcases pair with ⟨error, after⟩
          simp only [MiddleToRuntime, MiddleObserveInfo, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, some error, after, ""⟩], rfl, ?_⟩
          simpa using And.intro heq hand
      | ok pair =>
          rcases pair with ⟨value, after⟩
          simp only [MiddleToRuntime, MiddleObserveInfo, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, none, after, info value⟩], rfl, ?_⟩
          simpa using And.intro heq hand

private theorem equalityLeaf_truth {E State Other : Type}
    (action : MiddleM E State (PredicateValue Other)) :
    equalityTruthSuffix (MiddleToRuntime (MiddleObserveInfo "equal" MiddlePredicateInfo action)) := by
  intro world result hrun
  rcases world with ⟨state, beforeLog⟩
  cases ha : action.run state with
  | none => simp [MiddleToRuntime, MiddleObserveInfo, ha] at hrun
  | some oldResult =>
      cases oldResult with
      | error pair =>
          rcases pair with ⟨error, after⟩
          simp only [MiddleToRuntime, MiddleObserveInfo, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨"equal", some error, after, ""⟩], rfl, ?_⟩
          simp [equalityEvidence, equalityGood]
      | ok pair =>
          rcases pair with ⟨value, after⟩
          simp only [MiddleToRuntime, MiddleObserveInfo, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨"equal", none, after, MiddlePredicateInfo value⟩], rfl, ?_⟩
          cases value with
          | other value => simp [equalityEvidence, equalityGood, MiddlePredicateInfo]
          | boolean value =>
              cases value <;> simp [equalityEvidence, equalityGood, equalityNoAnd,
                equalityTrue, MiddlePredicateInfo]

private theorem equalityNeutral_bind {E State A Other : Type}
    (action : MiddleRuntime E (MiddleWorld E State) A)
    (next : A → MiddleRuntime E (MiddleWorld E State) (PredicateValue Other))
    (ha : equalityNeutralSuffix action) (hb : ∀ value, equalityTruthSuffix (next value)) :
    equalityTruthSuffix (action >>= next) := by
  intro world result hrun
  rw [recursiveRuntimeBind] at hrun
  cases hfirst : action world with
  | none => simp [hfirst] at hrun
  | some firstResult =>
      obtain ⟨xs, hxs, hneutral⟩ := ha world firstResult hfirst
      rcases firstResult with ⟨outcome, middle, middleHistory⟩
      dsimp only at hxs hneutral
      have htrue : equalityTrue xs := by
        intro call hcall hlabel
        exact False.elim ((hneutral call hcall).1 hlabel)
      have hno : equalityNoAnd xs := fun call hcall => (hneutral call hcall).2
      cases outcome with
      | error error =>
          simp only [hfirst, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hxs, fun _ => ⟨hno, trivial⟩⟩
      | ok value =>
          simp only [hfirst] at hrun
          obtain ⟨ys, hys, hevidence⟩ := hb value _ _ hrun
          refine ⟨xs ++ ys, ?_, ?_⟩
          · simpa only [hxs, List.append_assoc] using hys
          · intro hgood
            obtain ⟨hyn, hyresult⟩ := hevidence ((equalityGood_append xs ys).mp hgood).2
            refine ⟨equalityNoAnd_append hno hyn, ?_⟩
            cases houtcome : result.1 with
            | error error => trivial
            | ok answer =>
                rw [houtcome] at hyresult
                obtain ⟨b, hb, htruth⟩ := hyresult
                refine ⟨b, hb, ?_⟩
                rw [equalityTrue_append]
                exact htruth.trans ⟨fun h => ⟨htrue, h⟩, And.right⟩

private theorem equalityTruth_conjunction {E State Other : Type}
    (left right : MiddleRuntime E (MiddleWorld E State) (PredicateValue Other))
    (selectedAnd : PredicateValue Other → PredicateValue Other → MiddleM E State (PredicateValue Other))
    (hl : equalityTruthSuffix left) (hr : equalityTruthSuffix right) :
    equalityTruthSuffix
      (do
        let r ← left
        let i ← right
        match r, i with
        | .boolean a, .boolean b => pure (.boolean (a && b))
        | _, _ => MiddleRuntimeObserve "and" (selectedAnd r i)) := by
  intro world result hrun
  rw [recursiveRuntimeBind] at hrun
  cases hleft : left world with
  | none => simp [hleft] at hrun
  | some leftResult =>
      obtain ⟨xs, hxs, hxe⟩ := hl world leftResult hleft
      rcases leftResult with ⟨leftOutcome, middle, middleHistory⟩
      dsimp only at hxs hxe
      cases leftOutcome with
      | error error =>
          simp only [hleft, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hxs, hxe⟩
      | ok r =>
          simp only [hleft] at hrun
          rw [recursiveRuntimeBind] at hrun
          cases hright : right (middle, middleHistory) with
          | none => simp [hright] at hrun
          | some rightResult =>
              obtain ⟨ys, hys, hye⟩ := hr _ rightResult hright
              rcases rightResult with ⟨rightOutcome, afterRight, rightHistory⟩
              dsimp only at hys hye
              cases rightOutcome with
              | error error =>
                  simp only [hright, Option.some.injEq] at hrun
                  subst result
                  refine ⟨xs ++ ys, ?_, ?_⟩
                  · simpa only [hxs, List.append_assoc] using hys
                  · intro hg
                    obtain ⟨hxg, hyg⟩ := (equalityGood_append xs ys).mp hg
                    exact ⟨equalityNoAnd_append (hxe hxg).1 (hye hyg).1, trivial⟩
              | ok i =>
                  simp only [hright] at hrun
                  cases r with
                  | boolean a =>
                      cases i with
                      | boolean b =>
                          change some (.ok (.boolean (a && b)), (afterRight, rightHistory)) = some result at hrun
                          cases hrun
                          refine ⟨xs ++ ys, ?_, ?_⟩
                          · simpa only [hxs, List.append_assoc] using hys
                          · intro hg
                            obtain ⟨hxg, hyg⟩ := (equalityGood_append xs ys).mp hg
                            obtain ⟨hxn, hxt⟩ := equalityEvidence_boolean a xs hxe hxg
                            obtain ⟨hyn, hyt⟩ := equalityEvidence_boolean b ys hye hyg
                            refine ⟨equalityNoAnd_append hxn hyn, a && b, rfl, ?_⟩
                            simp only [recursiveBoolAnd_true, equalityTrue_append]
                            exact and_congr hxt hyt
                      | other b =>
                          obtain ⟨zs, hzs, _⟩ := traceSuffix_observe "and" (fun _ => "")
                            (selectedAnd (.boolean a) (.other b)) _ _ hrun
                          refine ⟨xs ++ ys ++ zs, ?_, ?_⟩
                          · simpa only [hxs, hys, List.append_assoc] using hzs
                          · intro hg
                            have hyg := ((equalityGood_append xs ys).mp
                              ((equalityGood_append (xs ++ ys) zs).mp hg).1).2
                            exact False.elim (equalityEvidence_other b ys hye hyg)
                  | other a =>
                      obtain ⟨zs, hzs, _⟩ := traceSuffix_observe "and" (fun _ => "")
                        (selectedAnd (.other a) i) _ _ hrun
                      refine ⟨xs ++ ys ++ zs, ?_, ?_⟩
                      · simpa only [hxs, hys, List.append_assoc] using hzs
                      · intro hg
                        have hxg := ((equalityGood_append xs ys).mp
                          ((equalityGood_append (xs ++ ys) zs).mp hg).1).1
                        exact False.elim (equalityEvidence_other a xs hxe hxg)

private def equalityScalarPath (labels : List String) : Prop :=
  ∃ tree, labels = MiddleEqualityHistory tree

private theorem equalityScalarPath_nonempty : ∃ labels, equalityScalarPath labels :=
  ⟨["equal"], .leaf, rfl⟩

private theorem equalityComplete_to_scalar :
    ∀ labels, MiddleEqualityCompletePath labels → equalityScalarPath labels := by
  rintro labels ⟨left, right, selected, h⟩
  exact ⟨.node left right selected, h⟩

private theorem equalityJoin_suffix {E State Other : Type}
    (selectedAnd : PredicateValue Other → PredicateValue Other → MiddleM E State (PredicateValue Other))
    (r i : PredicateValue Other) :
    traceSuffix (fun labels => labels = [] ∨ labels = ["and"])
      (match r, i with
      | .boolean a, .boolean b => pure (.boolean (a && b))
      | _, _ => MiddleRuntimeObserve "and" (selectedAnd r i)) := by
  cases r <;> cases i
  · exact traceSuffix_mono (fun _ h => Or.inl h) (traceSuffix_pure _)
  all_goals
    exact traceSuffix_mono (fun _ h => Or.inr h) (traceSuffix_observe "and" (fun _ => "") _)

private theorem equalityRecursive_suffix {E State A B Other : Type}
    (ops : EqualityOps (MiddleM E State) A B Other) (dispatch : EqualityRecursiveDispatch A B)
    (partsA : ComponentOps (MiddleM E State) A) (partsB : ComponentOps (MiddleM E State) B) :
    ∀ z w, traceSuffix MiddleEqualityCompletePath
      (equalComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E State) Option) (ε := E))
        ({ equal := fun a b => MiddleToRuntime (MiddleObserveInfo "equal" MiddlePredicateInfo (ops.equal a b))
           andOther := fun a b => MiddleRuntimeObserve "and" (ops.andOther a b) } :
          EqualityOps (MiddleRuntime E (MiddleWorld E State)) A B Other)
        dispatch z w (MiddleRuntimeParts partsA "realA" "imagA")
          (MiddleRuntimeParts partsB "realB" "imagB")) := by
  apply equalComplexFull.fixpoint_induct
    (motive := fun recursive => ∀ z w, traceSuffix MiddleEqualityCompletePath (recursive z w))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (f : Complex B → MiddleRuntime E (MiddleWorld E State) (PredicateValue Other)) =>
        ∀ w, traceSuffix MiddleEqualityCompletePath (f w))
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex B) (f : MiddleRuntime E (MiddleWorld E State) (PredicateValue Other)) =>
          traceSuffix MiddleEqualityCompletePath f)
        (fun _ => traceSuffix_admissible _))
  · intro recursive ih z w
    let leaf : A → B → MiddleRuntime E (MiddleWorld E State) (PredicateValue Other) := fun a b =>
      match dispatch.same a b with
      | some (nextA, nextB) => recursive nextA nextB
      | none => MiddleToRuntime (MiddleObserveInfo "equal" MiddlePredicateInfo (ops.equal a b))
    have hleaf : ∀ a b, traceSuffix equalityScalarPath (leaf a b) := by
      intro a b
      dsimp only [leaf]
      cases hs : dispatch.same a b with
      | none =>
          exact traceSuffix_mono (fun _ h => ⟨.leaf, h⟩)
            (traceSuffix_observe "equal" MiddlePredicateInfo (ops.equal a b))
      | some pair =>
          rcases pair with ⟨nextA, nextB⟩
          exact traceSuffix_mono equalityComplete_to_scalar (ih nextA nextB)
    let path6 := fun labels : List String => labels = [] ∨ labels = ["and"]
    let path5 := traceConcat equalityScalarPath path6
    let path4 := traceConcat (fun labels => labels = ["imagB"]) path5
    let path3 := traceConcat (fun labels => labels = ["imagA"]) path4
    let path2 := traceConcat equalityScalarPath path3
    let path1 := traceConcat (fun labels => labels = ["realB"]) path2
    let path0 := traceConcat (fun labels => labels = ["realA"]) path1
    have hi6 : ∃ labels, path6 labels := ⟨[], Or.inl rfl⟩
    have hi5 := traceConcat_inhabited equalityScalarPath_nonempty hi6
    have hi4 := traceConcat_inhabited (left := fun labels => labels = ["imagB"]) ⟨["imagB"], rfl⟩ hi5
    have hi3 := traceConcat_inhabited (left := fun labels => labels = ["imagA"]) ⟨["imagA"], rfl⟩ hi4
    have hi2 := traceConcat_inhabited equalityScalarPath_nonempty hi3
    have hi1 := traceConcat_inhabited (left := fun labels => labels = ["realB"]) ⟨["realB"], rfl⟩ hi2
    have hbody : traceSuffix path0
        (do
          let zr ← MiddleRuntimeObserve "realA" (partsA.real z)
          let wr ← MiddleRuntimeObserve "realB" (partsB.real w)
          let r ← leaf zr wr
          let zi ← MiddleRuntimeObserve "imagA" (partsA.imag z)
          let wi ← MiddleRuntimeObserve "imagB" (partsB.imag w)
          let i ← leaf zi wi
          match r, i with
          | .boolean a, .boolean b => pure (.boolean (a && b))
          | _, _ => MiddleRuntimeObserve "and" (ops.andOther r i)) := by
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "realA" (fun _ => "") (partsA.real z)) _ hi1
      intro zr
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "realB" (fun _ => "") (partsB.real w)) _ hi2
      intro wr
      apply traceSuffix_bind _ _ _ _ (hleaf zr wr) _ hi3
      intro r
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "imagA" (fun _ => "") (partsA.imag z)) _ hi4
      intro zi
      apply traceSuffix_bind _ _ _ _ (traceSuffix_observe "imagB" (fun _ => "") (partsB.imag w)) _ hi5
      intro wi
      apply traceSuffix_bind _ _ _ _ (hleaf zi wi) _ hi6
      intro i
      exact equalityJoin_suffix ops.andOther r i
    have pathProof : ∀ labels, path0 labels → MiddleEqualityCompletePath labels := by
      intro labels hlabels
      rcases hlabels with ⟨a0, rest0, he0, rfl, a1, rest1, he1, rfl,
        a2, rest2, he2, ⟨left, hleft⟩, a3, rest3, he3, rfl,
        a4, rest4, he4, rfl, a5, rest5, he5, ⟨right, hright⟩, hjoin⟩
      rcases hjoin with rfl | rfl
      · refine ⟨left, right, false, ?_⟩
        simp [he0, he1, he2, he3, he4, he5, hleft, hright,
          MiddleEqualityHistory, List.append_assoc]
      · refine ⟨left, right, true, ?_⟩
        simp [he0, he1, he2, he3, he4, he5, hleft, hright,
          MiddleEqualityHistory, List.append_assoc]
    have haudit := traceSuffix_mono pathProof hbody
    refine Eq.mp (congrArg (traceSuffix MiddleEqualityCompletePath) ?_) haudit
    simp only [MiddleRuntimeParts, bind_assoc]
    repeat
      first
      | rfl
      | (apply congrArg (fun k => _ >>= k); funext value)
      | (split <;> simp only [leaf, *, bind_assoc, pure_bind])

private theorem equalityRecursive_truth {E State A B Other : Type}
    (ops : EqualityOps (MiddleM E State) A B Other) (dispatch : EqualityRecursiveDispatch A B)
    (partsA : ComponentOps (MiddleM E State) A) (partsB : ComponentOps (MiddleM E State) B) :
    ∀ z w, equalityTruthSuffix
      (equalComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E State) Option) (ε := E))
        ({ equal := fun a b => MiddleToRuntime (MiddleObserveInfo "equal" MiddlePredicateInfo (ops.equal a b))
           andOther := fun a b => MiddleRuntimeObserve "and" (ops.andOther a b) } :
          EqualityOps (MiddleRuntime E (MiddleWorld E State)) A B Other)
        dispatch z w (MiddleRuntimeParts partsA "realA" "imagA")
          (MiddleRuntimeParts partsB "realB" "imagB")) := by
  apply equalComplexFull.fixpoint_induct
    (motive := fun recursive => ∀ z w, equalityTruthSuffix (recursive z w))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (f : Complex B → MiddleRuntime E (MiddleWorld E State) (PredicateValue Other)) =>
        ∀ w, equalityTruthSuffix (f w))
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex B) (f : MiddleRuntime E (MiddleWorld E State) (PredicateValue Other)) =>
          equalityTruthSuffix f)
        (fun _ => equalityTruthSuffix_admissible))
  · intro recursive ih z w
    let leaf : A → B → MiddleRuntime E (MiddleWorld E State) (PredicateValue Other) := fun a b =>
      match dispatch.same a b with
      | some (nextA, nextB) => recursive nextA nextB
      | none => MiddleToRuntime (MiddleObserveInfo "equal" MiddlePredicateInfo (ops.equal a b))
    have hleaf : ∀ a b, equalityTruthSuffix (leaf a b) := by
      intro a b
      dsimp only [leaf]
      cases hs : dispatch.same a b with
      | none => exact equalityLeaf_truth (ops.equal a b)
      | some pair =>
          rcases pair with ⟨nextA, nextB⟩
          exact ih nextA nextB
    let left := do
      let zr ← MiddleRuntimeObserve "realA" (partsA.real z)
      let wr ← MiddleRuntimeObserve "realB" (partsB.real w)
      leaf zr wr
    let right := do
      let zi ← MiddleRuntimeObserve "imagA" (partsA.imag z)
      let wi ← MiddleRuntimeObserve "imagB" (partsB.imag w)
      leaf zi wi
    have hl : equalityTruthSuffix left := by
      apply equalityNeutral_bind _ _
        (equalityNeutral_observe "realA" (fun _ => "") (partsA.real z) (by decide) (by decide))
      intro zr
      apply equalityNeutral_bind _ _
        (equalityNeutral_observe "realB" (fun _ => "") (partsB.real w) (by decide) (by decide))
      intro wr
      exact hleaf zr wr
    have hr : equalityTruthSuffix right := by
      apply equalityNeutral_bind _ _
        (equalityNeutral_observe "imagA" (fun _ => "") (partsA.imag z) (by decide) (by decide))
      intro zi
      apply equalityNeutral_bind _ _
        (equalityNeutral_observe "imagB" (fun _ => "") (partsB.imag w) (by decide) (by decide))
      intro wi
      exact hleaf zi wi
    have hbody := equalityTruth_conjunction left right ops.andOther hl hr
    have haudit := hbody
    refine Eq.mp (congrArg (equalityTruthSuffix) ?_) haudit
    simp only [MiddleRuntimeParts, left, right, bind_assoc]
    repeat
      first
      | rfl
      | (apply congrArg (fun k => _ >>= k); funext value)
      | (split <;> simp only [left, right, leaf, *, bind_assoc, pure_bind])

private theorem middleDetails_all {E State : Type} (label : String)
    (history : List (MiddleCall E State)) (P : String → Prop) :
    (∀ value ∈ MiddleDetails label history, P value) ↔
      (∀ call ∈ history, call.label = label → P call.detail) := by
  constructor
  · intro h call hcall hlabel
    apply h call.detail
    apply List.mem_map.mpr
    refine ⟨call, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨hcall, by simp [hlabel]⟩
  · intro h value hvalue
    obtain ⟨call, hcall, rfl⟩ := List.mem_map.mp hvalue
    obtain ⟨hmem, hlabel⟩ := List.mem_filter.mp hcall
    exact h call hmem (by simpa using hlabel)

private theorem middleDetails_nil {E State : Type} (label : String)
    (history : List (MiddleCall E State))
    (h : ∀ call ∈ history, call.label ≠ label) : MiddleDetails label history = [] := by
  revert h
  induction history with
  | nil => intro h; rfl
  | cons call rest ih =>
      intro h
      have hhead := h call (by simp)
      have htail : ∀ receipt ∈ rest, receipt.label ≠ label := by
        intro receipt hreceipt
        exact h receipt (by simp [hreceipt])
      have hrest := ih htail
      simp only [MiddleDetails] at hrest ⊢
      simp [hhead, hrest]

private theorem equalityEvidence_frozen {E State Other : Type}
    (outcome : Except E (PredicateValue Other)) (history : List (MiddleCall E State))
    (h : equalityEvidence outcome history) :
    let truths := MiddleDetails "equal" history
    if truths ≠ [] ∧ (∀ value ∈ truths, value = "true" ∨ value = "false") then
      MiddleDetails "and" history = [] ∧
      (match outcome with
       | .ok result => ∃ value : Bool, result = .boolean value ∧
           (value = true ↔ ∀ leaf ∈ truths, leaf = "true")
       | .error _ => True)
    else True := by
  dsimp only
  split
  · rename_i hgood
    have hg : equalityGood history :=
      (middleDetails_all "equal" history (fun value => value = "true" ∨ value = "false")).mp hgood.2
    obtain ⟨hno, hvalue⟩ := h hg
    refine ⟨middleDetails_nil "and" history hno, ?_⟩
    cases outcome with
    | error error => trivial
    | ok result =>
        obtain ⟨answer, ha, ht⟩ := hvalue
        exact ⟨answer, ha, ht.trans (middleDetails_all "equal" history
          (fun value => value = "true")).symm⟩
  · trivial

private theorem equalityTruth_audit {E State Other : Type}
    (action : MiddleRuntime E (MiddleWorld E State) (PredicateValue Other)) (state : State)
    (h : equalityTruthSuffix action) :
    MiddleEqualityRecursiveTruth (MiddleRunRuntime action (state, [])) := by
  cases hr : action (state, []) with
  | none => simp [MiddleRunRuntime, ExceptT.run, hr, MiddleEqualityRecursiveTruth, MiddleOutcomeCheck]
  | some result =>
      obtain ⟨suffix, hhistory, he⟩ := h (state, []) result hr
      simp only [List.nil_append] at hhistory
      rcases result with ⟨outcome, final, history⟩
      dsimp only at hhistory he
      subst history
      have hh := equalityEvidence_frozen outcome suffix he
      cases outcome <;>
        simpa only [MiddleRunRuntime, ExceptT.run, hr, MiddleEqualityRecursiveTruth, MiddleOutcomeCheck] using hh

private theorem runtimeTotal_observeInfo {E State A : Type} (label : String)
    (info : A → String) (action : MiddleM E State A) (h : MiddleTotal action) :
    runtimeTotal (MiddleToRuntime (MiddleObserveInfo label info action)) := by
  intro world
  obtain ⟨outcome, hrun⟩ := h world.1
  cases outcome with
  | error error =>
      rcases error with ⟨error, after⟩
      exact ⟨(.error error, (after, world.2 ++ [⟨label, some error, after, ""⟩])),
        by simp [MiddleToRuntime, MiddleObserveInfo, hrun]⟩
  | ok value =>
      rcases value with ⟨value, after⟩
      exact ⟨(.ok value, (after, world.2 ++ [⟨label, none, after, info value⟩])),
        by simp [MiddleToRuntime, MiddleObserveInfo, hrun]⟩

private theorem equalityRecursive_total {E State A B Other : Type}
    (ops : EqualityOps (MiddleM E State) A B Other) (dispatch : EqualityRecursiveDispatch A B)
    (partsA : ComponentOps (MiddleM E State) A) (partsB : ComponentOps (MiddleM E State) B)
    (hdispatch : ∀ a b, dispatch.same a b = none)
    (hpartsA : MiddlePartsTotal partsA) (hpartsB : MiddlePartsTotal partsB)
    (hequal : ∀ a b, MiddleTotal (ops.equal a b))
    (hand : ∀ a b, MiddleTotal (ops.andOther a b)) (z : Complex A) (w : Complex B) :
    runtimeTotal
      (equalComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld E State) Option) (ε := E))
        ({ equal := fun a b => MiddleToRuntime (MiddleObserveInfo "equal" MiddlePredicateInfo (ops.equal a b))
           andOther := fun a b => MiddleRuntimeObserve "and" (ops.andOther a b) } :
          EqualityOps (MiddleRuntime E (MiddleWorld E State)) A B Other)
        dispatch z w (MiddleRuntimeParts partsA "realA" "imagA")
          (MiddleRuntimeParts partsB "realB" "imagB")) := by
  rw [equalComplexFull]
  simp only [hdispatch, MiddleRuntimeParts]
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "realA" _ (hpartsA.1 z))
  intro zr
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "realB" _ (hpartsB.1 w))
  intro wr
  apply runtimeTotal_bind _ _ (runtimeTotal_observeInfo "equal" MiddlePredicateInfo _ (hequal zr wr))
  intro r
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "imagA" _ (hpartsA.2 z))
  intro zi
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "imagB" _ (hpartsB.2 w))
  intro wi
  apply runtimeTotal_bind _ _ (runtimeTotal_observeInfo "equal" MiddlePredicateInfo _ (hequal zi wi))
  intro i
  cases r <;> cases i
  · intro world
    exact ⟨(_, world), rfl⟩
  all_goals exact runtimeTotal_observe "and" _ (hand _ _)

private theorem equalityRecursive_loop_none {E State Other : Type}
    (ops : EqualityOps (MiddleRuntime E State) MiddleRecursiveValue MiddleRecursiveValue Other)
    (state : State) :
    equalComplexFull
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      ops { same := MiddleDecodePair } MiddleLoopValue MiddleLoopValue
      MiddleLoopParts MiddleLoopParts state = none := by
  have hbad : ∀ z w, z = MiddleLoopValue → w = MiddleLoopValue → ∀ state result,
      equalComplexFull
        (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
        ops { same := MiddleDecodePair } z w MiddleLoopParts MiddleLoopParts state = some result → False := by
    apply equalComplexFull.fixpoint_induct
      (motive := fun (recursive : Complex MiddleRecursiveValue → Complex MiddleRecursiveValue → MiddleRuntime E State (PredicateValue Other)) => ∀ z w, z = MiddleLoopValue → w = MiddleLoopValue →
        ∀ state result, recursive z w state = some result → False)
    · exact Lean.Order.admissible_pi_apply
        (P := fun (z : Complex MiddleRecursiveValue)
          (r : Complex MiddleRecursiveValue → MiddleRuntime E State (PredicateValue Other)) =>
          ∀ w, z = MiddleLoopValue → w = MiddleLoopValue → ∀ s out, r w s = some out → False)
        (fun z => Lean.Order.admissible_pi_apply
          (P := fun (w : Complex MiddleRecursiveValue) (r : MiddleRuntime E State (PredicateValue Other)) =>
            z = MiddleLoopValue → w = MiddleLoopValue → ∀ s out, r s = some out → False)
          (fun w => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _ (fun _ =>
            Lean.Order.admissible_pi_apply
              (P := fun (_ : State) (r : Option (Except E (PredicateValue Other) × State)) =>
                ∀ out, r = some out → False)
              (fun _ => Lean.Order.admissible_pi _ (fun out =>
                Lean.Order.Option.admissible_eq_some False out))))))
    · intro recursive ih z w hz hw initial result hrun
      subst z
      subst w
      unfold MiddleLoopValue at *
      cases hr : recursive ⟨.realAtom, .realAtom⟩ ⟨.realAtom, .realAtom⟩ initial with
      | none =>
          simp [MiddleLoopParts, MiddleLoopValue, MiddleDecodePair, MiddleDecodeComplex,
            bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, hr] at hrun
      | some recursiveResult => exact ih MiddleLoopValue MiddleLoopValue rfl rfl initial recursiveResult hr
  cases hr : equalComplexFull
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := E))
      ops { same := MiddleDecodePair } MiddleLoopValue MiddleLoopValue
      MiddleLoopParts MiddleLoopParts state with
  | none => rfl
  | some result => exact False.elim (hbad _ _ rfl rfl state result hr)

private theorem equalityInfo_boolean {Other : Type} (value : PredicateValue Other) :
    (MiddlePredicateInfo value = "true" ∨ MiddlePredicateInfo value = "false") ↔
      ∃ b, value = .boolean b := by
  cases value with
  | boolean b => cases b <;> simp [MiddlePredicateInfo]
  | other value => simp [MiddlePredicateInfo]

private theorem middleEqualityBodyAudit : MiddleEqualityAudit := by
  intro E State A B Other ops partsA partsB z w state
  constructor
  · dsimp only [equalComplex, MiddleObserveParts]
    middle_observe_steps
    all_goals try (split <;> middle_observe_steps)
    all_goals
      first
      | (solve | simp [MiddleAudit, MiddleLabels, MiddleLastState, pure, ExceptT.pure,
          ExceptT.run, ExceptT.mk, StateT.pure, Pure.pure])
      | finish_middle_audit
  · dsimp only [equalComplex, MiddleObserveParts]
    middle_observe_steps
    all_goals try (split <;> middle_observe_steps)
    all_goals
      simp [MiddleEqualityGate, MiddleOutcomeCheck, MiddleDetails, MiddleLabels,
        pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, Pure.pure,
        recursiveBoolAnd_true] at *
    all_goals
      first
      | (solve | repeat' (split <;> simp_all [MiddlePredicateInfo, recursiveBoolAnd_true]))
      | (intro hreal
         obtain ⟨r, hr⟩ := (equalityInfo_boolean _).mp hreal
         rw [← not_or, equalityInfo_boolean]
         rintro ⟨i, hi⟩
         cases r <;> cases i <;> grind)

private theorem middleEqualityRecursiveAudit : MiddleEqualityRecursiveAudit := by
  intro E State A B Other ops dispatch partsA partsB z w state
  refine ⟨traceSuffix_audit MiddleEqualityCompletePath _ state
      (equalityRecursive_suffix ops dispatch partsA partsB z w),
    equalityTruth_audit _ state (equalityRecursive_truth ops dispatch partsA partsB z w), ?_⟩
  intro hnone hfinite
  obtain ⟨⟨outcome, world⟩, hsome⟩ := equalityRecursive_total ops dispatch partsA partsB
    hfinite.1 hfinite.2.1 hfinite.2.2.1 hfinite.2.2.2.1 hfinite.2.2.2.2 z w (state, [])
  cases outcome <;> simp [MiddleRunRuntime, ExceptT.run, hsome] at hnone

private theorem middleEqualityRecursiveDivergence : MiddleEqualityRecursiveDivergence := by
  intro E State Other ops state
  have hn := equalityRecursive_loop_none ops state
  simp [MiddleRunRuntime, ExceptT.run, hn]

theorem MiddleEqualityCompleteReasonable_proven : MiddleEqualityCompleteReasonable :=
  ⟨middleEqualityBodyAudit, middleEqualityRecursiveAudit, middleEqualityRecursiveDivergence⟩

theorem MiddleEqualityComplete_proven : MiddleEqualityComplete :=
  MiddleEqualityCompleteReasonable_proven

private def guardSegment {E State A : Type} (allowed : List String → Prop)
    (localError : E → MiddleCall E State → Prop)
    (initial : State) (outcome : Except E A) (final : State)
    (history : List (MiddleCall E State)) : Prop :=
  match outcome with
  | .ok _ => allowed (MiddleLabels history) ∧
      (∀ call ∈ history, call.failure = none) ∧ MiddleLastState initial final history
  | .error error => MiddlePrefix allowed (MiddleLabels history) ∧
      ∃ earlier last, history = earlier ++ [last] ∧
        (∀ call ∈ earlier, call.failure = none) ∧
        (last.failure = some error ∨ (last.failure = none ∧ localError error last)) ∧
        final = last.after

private def guardSuffix {E State A : Type} (allowed : List String → Prop)
    (localError : E → MiddleCall E State → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A) : Prop :=
  ∀ world result, action world = some result →
    ∃ suffix, result.2.2 = world.2 ++ suffix ∧
      guardSegment allowed localError world.1 result.1 result.2.1 suffix

private theorem guardSuffix_admissible {E State A : Type} (allowed : List String → Prop)
    (localError : E → MiddleCall E State → Prop) :
    Lean.Order.admissible (guardSuffix (A := A) allowed localError) := by
  unfold guardSuffix
  exact Lean.Order.admissible_pi_apply
    (P := fun (world : MiddleWorld E State)
      (o : Option (Except E A × MiddleWorld E State)) =>
      ∀ result, o = some result → ∃ suffix, result.2.2 = world.2 ++ suffix ∧ guardSegment allowed localError world.1 result.1 result.2.1 suffix)
    (fun _ => Lean.Order.admissible_pi _ (fun result => Lean.Order.Option.admissible_eq_some _ result))

private theorem guardSuffix_of_trace {E State A : Type} (allowed : List String → Prop)
    (localError : E → MiddleCall E State → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A) (h : traceSuffix allowed action) :
    guardSuffix allowed localError action := by
  intro world result hrun
  obtain ⟨suffix, hhistory, hsegment⟩ := h world result hrun
  refine ⟨suffix, hhistory, ?_⟩
  cases houtcome : result.1 with
  | ok value => simpa only [guardSegment, houtcome, traceSegment] using hsegment
  | error error =>
      rw [houtcome] at hsegment
      rcases hsegment with ⟨hprefix, earlier, last, hshape, hgood, hfailure, hstate⟩
      exact ⟨hprefix, earlier, last, hshape, hgood, Or.inl hfailure, hstate⟩

private theorem guardSegment_mono {E State A : Type}
    {left right : List String → Prop} {localError : E → MiddleCall E State → Prop}
    (h : ∀ labels, left labels → right labels)
    {initial final : State} {outcome : Except E A} {history : List (MiddleCall E State)}
    (ha : guardSegment left localError initial outcome final history) :
    guardSegment right localError initial outcome final history := by
  cases outcome with
  | ok value => exact ⟨h _ ha.1, ha.2⟩
  | error error =>
      obtain ⟨suffix, hsuffix⟩ := ha.1
      exact ⟨⟨suffix, h _ hsuffix⟩, ha.2⟩

private theorem guardSuffix_mono {E State A : Type}
    {left right : List String → Prop} {localError : E → MiddleCall E State → Prop}
    (h : ∀ labels, left labels → right labels)
    {action : MiddleRuntime E (MiddleWorld E State) A}
    (ha : guardSuffix left localError action) : guardSuffix right localError action := by
  intro world result hrun
  obtain ⟨suffix, hhistory, hsegment⟩ := ha world result hrun
  exact ⟨suffix, hhistory, guardSegment_mono h hsegment⟩

private theorem middleGood_append {E State : Type} {left right : List (MiddleCall E State)}
    (hl : ∀ receipt ∈ left, receipt.failure = none)
    (hr : ∀ receipt ∈ right, receipt.failure = none) :
    ∀ receipt ∈ left ++ right, receipt.failure = none := by
  intro receipt hreceipt
  rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
  · exact hl receipt hreceipt
  · exact hr receipt hreceipt

private theorem guardSegment_after_success {E State A B : Type}
    {left right : List String → Prop} {localError : E → MiddleCall E State → Prop}
    {initial middle final : State} {a : A} {outcome : Except E B}
    {xs ys : List (MiddleCall E State)}
    (hx : guardSegment left localError initial (.ok a) middle xs)
    (hy : guardSegment right localError middle outcome final ys) :
    guardSegment (traceConcat left right) localError initial outcome final (xs ++ ys) := by
  cases outcome with
  | ok value =>
      refine ⟨⟨MiddleLabels xs, MiddleLabels ys, ?_, hx.1, hy.1⟩,
        ?_, traceLastState_append hx.2.2 hy.2.2⟩
      · simp [MiddleLabels]
      · exact middleGood_append hx.2.1 hy.2.1
  | error error =>
      rcases hy with ⟨⟨completion, hcompletion⟩, earlier, last, hhistory, hgood, herror, hstate⟩
      refine ⟨⟨completion, MiddleLabels xs, MiddleLabels ys ++ completion, ?_, hx.1, hcompletion⟩,
        xs ++ earlier, last, ?_, ?_, herror, hstate⟩
      · simp [MiddleLabels, List.append_assoc]
      · simp only [hhistory, List.append_assoc]
      · exact middleGood_append hx.2.1 hgood

private theorem guardSegment_error_left {E State A B : Type}
    {left right : List String → Prop} {localError : E → MiddleCall E State → Prop}
    {initial final : State} {error : E} {history : List (MiddleCall E State)}
    (inhabitedRight : ∃ word, right word)
    (h : guardSegment (A := A) left localError initial (.error error) final history) :
    guardSegment (A := B) (traceConcat left right) localError initial (.error error) final history := by
  rcases h with ⟨⟨completion, hcompletion⟩, herror⟩
  obtain ⟨word, hword⟩ := inhabitedRight
  refine ⟨⟨completion ++ word, MiddleLabels history ++ completion, word, ?_, hcompletion, hword⟩,
    herror⟩
  simp only [List.append_assoc]

private theorem guardSuffix_bind {E State A B : Type} (left right : List String → Prop)
    (localError : E → MiddleCall E State → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A)
    (next : A → MiddleRuntime E (MiddleWorld E State) B)
    (hleft : guardSuffix left localError action)
    (hright : ∀ value, guardSuffix right localError (next value))
    (inhabitedRight : ∃ word, right word) :
    guardSuffix (traceConcat left right) localError (action >>= next) := by
  intro world result hrun
  rw [recursiveRuntimeBind] at hrun
  cases hfirst : action world with
  | none => simp [hfirst] at hrun
  | some firstResult =>
      obtain ⟨xs, hxs, hleftSegment⟩ := hleft world firstResult hfirst
      rcases firstResult with ⟨firstOutcome, middle, middleHistory⟩
      dsimp only at hxs hleftSegment
      cases firstOutcome with
      | error error =>
          simp only [hfirst, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hxs, guardSegment_error_left inhabitedRight hleftSegment⟩
      | ok value =>
          simp only [hfirst] at hrun
          obtain ⟨ys, hys, hrightSegment⟩ := hright value _ _ hrun
          refine ⟨xs ++ ys, ?_, guardSegment_after_success hleftSegment hrightSegment⟩
          simpa only [hxs, List.append_assoc] using hys

private theorem recursiveRuntimeThrow {E S A : Type} (error : E) (state : S) :
    (throwThe E error : MiddleRuntime E S A) state = some (.error error, state) := rfl

private theorem recursiveRuntimePure {E S A : Type} (value : A) (state : S) :
    (pure value : MiddleRuntime E S A) state = some (.ok value, state) := rfl

private theorem guardSuffix_checked {E State A Other : Type}
    (label context : String) (info : Checked A Other → String)
    (localError : Error E → MiddleCall (Error E) State → Prop)
    (action : MiddleM (Error E) State (Checked A Other))
    (hlocal : ∀ value after,
      localError (.typeError context) ⟨label, none, after, info (.rejected value)⟩) :
    guardSuffix (fun labels => labels = [label]) localError
      (do
        let checked ← MiddleToRuntime (MiddleObserveInfo label info action)
        assertChecked (E := E) context checked) := by
  intro world result hrun
  rcases world with ⟨state, beforeLog⟩
  rw [recursiveRuntimeBind] at hrun
  cases ha : action.run state with
  | none => simp [MiddleToRuntime, MiddleObserveInfo,  ha] at hrun
  | some oldResult =>
      cases oldResult with
      | error pair =>
          rcases pair with ⟨error, after⟩
          have hresult : result = (.error error,
              (after, beforeLog ++ [⟨label, some error, after, ""⟩])) := by
            simpa [MiddleToRuntime, MiddleObserveInfo,  ha] using hrun.symm
          subst result
          refine ⟨[⟨label, some error, after, ""⟩], rfl, ?_⟩
          exact ⟨⟨[], rfl⟩, [], _, rfl, by simp, Or.inl rfl, rfl⟩
      | ok pair =>
          rcases pair with ⟨checked, after⟩
          cases checked with
          | accepted value =>
              have hresult : result = (.ok value,
                  (after, beforeLog ++ [⟨label, none, after, info (.accepted value)⟩])) := by
                simpa [MiddleToRuntime, MiddleObserveInfo,  assertChecked, ExceptT.pure, ExceptT.mk, StateT.pure, Pure.pure, throwThe, ha] using hrun.symm
              subst result
              refine ⟨[⟨label, none, after, info (.accepted value)⟩], rfl, ?_⟩
              simp [guardSegment, MiddleLabels, MiddleLastState]
          | rejected value =>
              have hresult : result = (.error (.typeError context),
                  (after, beforeLog ++ [⟨label, none, after, info (.rejected value)⟩])) := by
                simpa [MiddleToRuntime, MiddleObserveInfo, assertChecked, recursiveRuntimeThrow, ha] using hrun.symm
              subst result
              refine ⟨[⟨label, none, after, info (.rejected value)⟩], rfl, ?_⟩
              exact ⟨⟨[], rfl⟩, [], _, rfl, by simp,
                Or.inr ⟨rfl, hlocal value after⟩, rfl⟩

private theorem guardSuffix_audit {E State A : Type} (allowed : List String → Prop)
    (localError : E → MiddleCall E State → Prop) (reportedError : E → List String → Prop)
    (hlocal : ∀ error earlier last,
      localError error last → reportedError error (MiddleLabels (earlier ++ [last])))
    (action : MiddleRuntime E (MiddleWorld E State) A)
    (state : State) (h : guardSuffix allowed localError action) :
    MiddleAudit allowed reportedError state (MiddleRunRuntime action (state, [])) := by
  cases hr : action (state, []) with
  | none => simp [MiddleRunRuntime, ExceptT.run, hr, MiddleAudit]
  | some result =>
      obtain ⟨suffix, hhistory, hsegment⟩ := h (state, []) result hr
      simp only [List.nil_append] at hhistory
      rcases result with ⟨outcome, final, history⟩
      dsimp only at hhistory hsegment
      subst history
      cases outcome with
      | ok value => simpa [MiddleRunRuntime, ExceptT.run, hr, MiddleAudit, guardSegment] using hsegment
      | error error =>
          rcases hsegment with ⟨hprefix, earlier, last, hshape, hgood, herror, hstate⟩
          have haudit : MiddleAudit (A := A) allowed reportedError state
              (some (.error (error, (final, suffix)))) := by
            refine ⟨hprefix, ?_⟩
            rcases herror with hselected | ⟨hsuccess, hnative⟩
            · exact Or.inl ⟨earlier, last, hshape, hgood, hselected, hstate⟩
            · refine Or.inr ⟨?_, ?_, ?_⟩
              · rw [hshape]
                intro receipt hreceipt
                rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
                · exact hgood receipt hreceipt
                · have heq : receipt = last := by simpa using hreceipt
                  subst receipt
                  exact hsuccess
              · rw [hshape]
                exact hlocal error earlier last hnative
              · simp [MiddleLastState, hshape, hstate]
          simpa [MiddleRunRuntime, ExceptT.run, hr] using haudit

private theorem middleRuntimeObserveInfoBind_eval {E State A B : Type}
    (label : String) (info : A → String) (action : MiddleM E State A)
    (next : A → MiddleRuntime E (MiddleWorld E State) B)
    (state : State) (history : List (MiddleCall E State)) :
    (MiddleToRuntime (MiddleObserveInfo label info action) >>= next) (state, history) =
      match action.run state with
      | none => none
      | some (.error (error, after)) =>
          some (.error error, (after, history ++ [⟨label, some error, after, ""⟩]))
      | some (.ok (value, after)) =>
          next value (after, history ++ [⟨label, none, after, info value⟩]) := by
  rw [recursiveRuntimeBind]
  cases h : action.run state with
  | none => simp [MiddleToRuntime, MiddleObserveInfo, h]
  | some result =>
      cases result <;> rename_i pair <;> cases pair <;>
        simp [MiddleToRuntime, MiddleObserveInfo, h]

private def memberLocal {E State : Type}
    (error : Error E) (last : MiddleCall (Error E) State) : Prop :=
  error = .typeError "&& condition" ∧ last.label = "isreal"

private def memberScalarPath (labels : List String) : Prop :=
  labels = ["contains"] ∨ MiddleMemberCompletePath labels

private def memberTailPath (labels : List String) : Prop :=
  labels = [] ∨ traceConcat (fun word => word = ["real"]) memberScalarPath labels

private theorem memberTail_complete :
    ∀ labels, traceConcat (fun word => word = ["isreal"]) memberTailPath labels →
      MiddleMemberCompletePath labels := by
  rintro labels ⟨head, tail, heq, rfl, htail⟩
  rcases htail with rfl | ⟨real, rest, htail, rfl, hrest⟩
  · exact ⟨.nonreal, by simp only [heq, MiddleMemberHistory]; rfl⟩
  · rcases hrest with rfl | ⟨tree, htree⟩
    · exact ⟨.selected, by simp only [heq, htail, MiddleMemberHistory]; rfl⟩
    · exact ⟨.recursive tree, by simp [heq, htail, htree, MiddleMemberHistory]⟩

private theorem memberRecursive_suffix {E State A Range NotBool Other : Type}
    (ops : MembershipRecursiveOps (MiddleM (Error E) State) A Range NotBool Other)
    (parts : ComponentOps (MiddleM (Error E) State) A) (range : Range) :
    ∀ z, guardSuffix MiddleMemberCompletePath memberLocal
      (memberComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error E) State) Option) (ε := Error E))
        ({ isreal := fun value => MiddleToRuntime (MiddleObserveInfo "isreal" MiddleCheckedInfo (ops.isreal value))
           contains := fun value r => MiddleRuntimeObserve "contains" (ops.contains value r)
           same := ops.same } :
          MembershipRecursiveOps (MiddleRuntime (Error E) (MiddleWorld (Error E) State))
            A Range NotBool Other)
        z range (MiddleRuntimeParts parts)) := by
  apply memberComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld (Error E) State) Option) (ε := Error E))
    (motive := fun recursive => ∀ z, guardSuffix MiddleMemberCompletePath memberLocal (recursive z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (f : MiddleRuntime (Error E) (MiddleWorld (Error E) State) (PredicateValue Other)) =>
        guardSuffix MiddleMemberCompletePath memberLocal f)
      (fun _ => guardSuffix_admissible _ _)
  · intro recursive ih z
    let leaf := fun value => match ops.same value range with
      | some next => recursive next
      | none => MiddleRuntimeObserve "contains" (ops.contains value range)
    have hleaf : ∀ value, guardSuffix memberScalarPath memberLocal (leaf value) := by
      intro value
      dsimp only [leaf]
      cases hs : ops.same value range with
      | some next => exact guardSuffix_mono (fun _ h => Or.inr h) (ih next)
      | none =>
          exact guardSuffix_mono (fun _ h => Or.inl h)
            (guardSuffix_of_trace _ memberLocal _
              (traceSuffix_observe "contains" (fun _ => "") (ops.contains value range)))
    have htail : ∀ condition : Bool, guardSuffix memberTailPath memberLocal
        (if condition then
          (do let value ← MiddleRuntimeObserve "real" (parts.real z); leaf value)
         else pure (.boolean false)) := by
      intro condition
      cases condition with
      | false =>
          exact guardSuffix_mono (fun _ h => Or.inl h)
            (guardSuffix_of_trace _ memberLocal _ (traceSuffix_pure _))
      | true =>
          apply guardSuffix_mono (fun _ h => Or.inr h)
          apply guardSuffix_bind _ _ memberLocal _ _
            (guardSuffix_of_trace _ memberLocal _
              (traceSuffix_observe "real" (fun _ => "") (parts.real z))) hleaf
          exact ⟨["contains"], Or.inl rfl⟩
    have hcondition := guardSuffix_checked "isreal" "&& condition" MiddleCheckedInfo
      memberLocal (ops.isreal z) (fun _ _ => ⟨rfl, rfl⟩)
    have hbody := guardSuffix_bind (fun labels => labels = ["isreal"]) memberTailPath memberLocal
      _ _ hcondition htail ⟨[], Or.inl rfl⟩
    have hcomplete := guardSuffix_mono memberTail_complete hbody
    refine Eq.mp (congrArg (guardSuffix MiddleMemberCompletePath memberLocal) ?_) hcomplete
    simp only [MiddleRuntimeParts, leaf, bind_assoc]
    rfl

private def memberGateResult {E State Other : Type}
    (outcome : Except (Error E) (PredicateValue Other))
    (history : List (MiddleCall (Error E) State)) : Prop :=
  MiddleDetails "isreal" history ≠ [] ∧
    match (MiddleDetails "isreal" history).getLast? with
    | some "false" => outcome = .ok (.boolean false) ∧ (MiddleLabels history).getLast? = some "isreal"
    | some "rejected" => outcome = .error (.typeError "&& condition") ∧
        (MiddleLabels history).getLast? = some "isreal"
    | some "true" => (MiddleLabels history).getLast? ≠ some "isreal"
    | _ => True

private def memberGateSuffix {E State Other : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) State) (PredicateValue Other)) : Prop :=
  ∀ world result, action world = some result →
    ∃ suffix, result.2.2 = world.2 ++ suffix ∧ memberGateResult result.1 suffix

private theorem memberGateSuffix_admissible {E State Other : Type} :
    Lean.Order.admissible (memberGateSuffix (E := E) (State := State) (Other := Other)) := by
  unfold memberGateSuffix
  exact Lean.Order.admissible_pi_apply
    (P := fun (world : MiddleWorld (Error E) State)
      (o : Option (Except (Error E) (PredicateValue Other) × MiddleWorld (Error E) State)) =>
      ∀ result, o = some result → ∃ suffix, result.2.2 = world.2 ++ suffix ∧ memberGateResult result.1 suffix)
    (fun _ => Lean.Order.admissible_pi _ (fun result => Lean.Order.Option.admissible_eq_some _ result))

private theorem listLast_prepend {A : Type} (left right : List A) (h : right ≠ []) :
    (left ++ right).getLast? = right.getLast? := by
  cases hr : right.getLast? with
  | none => exact False.elim (h (List.getLast?_eq_none_iff.mp hr))
  | some value => simp [List.getLast?_append, hr]

private theorem memberGate_prepend {E State Other : Type}
    (a b : MiddleCall (Error E) State) (outcome : Except (Error E) (PredicateValue Other))
    (history : List (MiddleCall (Error E) State))
    (ha : a.label = "isreal") (had : a.detail = "true") (hb : b.label = "real")
    (h : memberGateResult outcome history) : memberGateResult outcome (a :: b :: history) := by
  have hnonempty : history ≠ [] := by
    intro heq
    subst history
    exact h.1 rfl
  have hlabels : MiddleLabels history ≠ [] := by
    cases history with
    | nil => exact False.elim (hnonempty rfl)
    | cons head tail => simp [MiddleLabels]
  have hdetails : MiddleDetails "isreal" (a :: b :: history) =
      ["true"] ++ MiddleDetails "isreal" history := by
    simp [MiddleDetails, ha, had, hb]
  have hlabels' : MiddleLabels (a :: b :: history) =
      ["isreal", "real"] ++ MiddleLabels history := by
    simp [MiddleLabels, ha, hb]
  change _ ≠ [] ∧ _
  rw [hdetails, hlabels', listLast_prepend _ _ h.1, listLast_prepend _ _ hlabels]
  exact ⟨by simp, h.2⟩

private theorem memberRecursive_gate {E State A Range NotBool Other : Type}
    (ops : MembershipRecursiveOps (MiddleM (Error E) State) A Range NotBool Other)
    (parts : ComponentOps (MiddleM (Error E) State) A) (range : Range) :
    ∀ z, memberGateSuffix
      (memberComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error E) State) Option) (ε := Error E))
        ({ isreal := fun value => MiddleToRuntime (MiddleObserveInfo "isreal" MiddleCheckedInfo (ops.isreal value))
           contains := fun value r => MiddleRuntimeObserve "contains" (ops.contains value r)
           same := ops.same } :
          MembershipRecursiveOps (MiddleRuntime (Error E) (MiddleWorld (Error E) State))
            A Range NotBool Other)
        z range (MiddleRuntimeParts parts)) := by
  apply memberComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld (Error E) State) Option) (ε := Error E))
    (motive := fun recursive => ∀ z, memberGateSuffix (recursive z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex A) (f : MiddleRuntime (Error E) (MiddleWorld (Error E) State) (PredicateValue Other)) =>
        memberGateSuffix f)
      (fun _ => memberGateSuffix_admissible)
  · intro recursive ih z world result hrun
    rcases world with ⟨state, beforeLog⟩
    change
      (do
        let condition ← MiddleToRuntime (MiddleObserveInfo "isreal" MiddleCheckedInfo (ops.isreal z))
        if (← assertChecked (E := E) "&& condition" condition) then
          let real ← MiddleRuntimeObserve "real" (parts.real z)
          match ops.same real range with
          | some next => recursive next
          | none => MiddleRuntimeObserve "contains" (ops.contains real range)
        else pure (.boolean false)) (state, beforeLog) = some result at hrun
    rw [middleRuntimeObserveInfoBind_eval] at hrun
    cases hc : (ops.isreal z).run state with
    | none => simp [hc] at hrun
    | some conditionResult =>
        cases conditionResult with
        | error pair =>
            rcases pair with ⟨error, after⟩
            simp only [hc, Option.some.injEq] at hrun
            subst result
            refine ⟨[⟨"isreal", some error, after, ""⟩], rfl, ?_⟩
            simp [memberGateResult, MiddleDetails]
        | ok pair =>
            rcases pair with ⟨condition, afterCondition⟩
            simp only [hc] at hrun
            cases condition with
            | rejected value =>
                have hresult : result = (.error (.typeError "&& condition"),
                    (afterCondition, beforeLog ++ [⟨"isreal", none, afterCondition, "rejected"⟩])) := by
                  simpa [assertChecked, recursiveRuntimeBind, MiddleCheckedInfo, recursiveRuntimeThrow] using hrun.symm
                subst result
                refine ⟨[⟨"isreal", none, afterCondition, "rejected"⟩], rfl, ?_⟩
                simp [memberGateResult, MiddleDetails, MiddleLabels]
            | accepted condition =>
                cases condition with
                | false =>
                    have hresult : result = (.ok (.boolean false),
                        (afterCondition, beforeLog ++ [⟨"isreal", none, afterCondition, "false"⟩])) := by
                      simpa [assertChecked, pure_bind, MiddleCheckedInfo, recursiveRuntimePure] using hrun.symm
                    subst result
                    refine ⟨[⟨"isreal", none, afterCondition, "false"⟩], rfl, ?_⟩
                    simp [memberGateResult, MiddleDetails, MiddleLabels]
                | true =>
                    simp only [assertChecked, pure_bind, ite_true, MiddleCheckedInfo, MiddleRuntimeObserve, MiddleObserve] at hrun
                    rw [middleRuntimeObserveInfoBind_eval] at hrun
                    cases hg : (parts.real z).run afterCondition with
                    | none => simp [hg] at hrun
                    | some getterResult =>
                        cases getterResult with
                        | error pair =>
                            rcases pair with ⟨error, afterReal⟩
                            simp only [hg, Option.some.injEq] at hrun
                            subst result
                            refine ⟨[⟨"isreal", none, afterCondition, "true"⟩,
                              ⟨"real", some error, afterReal, ""⟩],
                              by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                            simp [memberGateResult, MiddleDetails, MiddleLabels]
                        | ok pair =>
                            rcases pair with ⟨real, afterReal⟩
                            simp only [hg] at hrun
                            cases hs : ops.same real range with
                            | some next =>
                                simp only [hs] at hrun
                                obtain ⟨suffix, hhistory, hgate⟩ := ih next _ _ hrun
                                refine ⟨⟨"isreal", none, afterCondition, "true"⟩ ::
                                  ⟨"real", none, afterReal, ""⟩ :: suffix, ?_, ?_⟩
                                · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hhistory
                                · exact memberGate_prepend _ _ _ _ rfl rfl rfl hgate
                            | none =>
                                simp only [hs] at hrun
                                cases hcontains : (ops.contains real range).run afterReal with
                                | none => simp [MiddleRuntimeObserve, MiddleToRuntime, MiddleObserve,
                                    MiddleObserveInfo, hcontains] at hrun
                                | some containsResult =>
                                    cases containsResult with
                                    | error pair =>
                                        rcases pair with ⟨error, afterContains⟩
                                        have hresult : result = (.error error,
                                            (afterContains, ((beforeLog ++ [⟨"isreal", none, afterCondition, "true"⟩]) ++
                                              [⟨"real", none, afterReal, ""⟩]) ++
                                                [⟨"contains", some error, afterContains, ""⟩])) := by
                                          simpa [MiddleRuntimeObserve, MiddleToRuntime, MiddleObserve,
                                            MiddleObserveInfo, hcontains] using hrun.symm
                                        subst result
                                        refine ⟨[⟨"isreal", none, afterCondition, "true"⟩,
                                          ⟨"real", none, afterReal, ""⟩,
                                          ⟨"contains", some error, afterContains, ""⟩],
                                          by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                                        simp [memberGateResult, MiddleDetails, MiddleLabels]
                                    | ok pair =>
                                        rcases pair with ⟨value, afterContains⟩
                                        have hresult : result = (.ok value,
                                            (afterContains, ((beforeLog ++ [⟨"isreal", none, afterCondition, "true"⟩]) ++
                                              [⟨"real", none, afterReal, ""⟩]) ++
                                                [⟨"contains", none, afterContains, ""⟩])) := by
                                          simpa [MiddleRuntimeObserve, MiddleToRuntime, MiddleObserve,
                                            MiddleObserveInfo, hcontains] using hrun.symm
                                        subst result
                                        refine ⟨[⟨"isreal", none, afterCondition, "true"⟩,
                                          ⟨"real", none, afterReal, ""⟩,
                                          ⟨"contains", none, afterContains, ""⟩],
                                          by simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
                                        simp [memberGateResult, MiddleDetails, MiddleLabels]

private theorem memberGate_audit {E State Other : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) State) (PredicateValue Other))
    (state : State) (h : memberGateSuffix action) :
    MiddleMembershipRecursiveGate (MiddleRunRuntime action (state, [])) := by
  cases hr : action (state, []) with
  | none => simp [MiddleRunRuntime, ExceptT.run, hr, MiddleMembershipRecursiveGate, MiddleOutcomeCheck]
  | some result =>
      obtain ⟨suffix, hhistory, hg⟩ := h (state, []) result hr
      simp only [List.nil_append] at hhistory
      rcases result with ⟨outcome, final, history⟩
      dsimp only at hhistory hg
      subst history
      cases outcome <;> simp only [MiddleRunRuntime, ExceptT.run, hr,
        MiddleMembershipRecursiveGate, MiddleOutcomeCheck] <;> exact hg.2

private theorem runtimeTotal_assertChecked {E State A Other : Type} (context : String)
    (value : Checked A Other) :
    runtimeTotal (assertChecked (m := MiddleRuntime (Error E) State) (E := E) context value) := by
  cases value <;> intro state <;> exact ⟨(_, state), rfl⟩

private theorem memberRecursive_total {E State A Range NotBool Other : Type}
    (ops : MembershipRecursiveOps (MiddleM (Error E) State) A Range NotBool Other)
    (parts : ComponentOps (MiddleM (Error E) State) A) (range : Range)
    (hsame : ∀ value r, ops.same value r = none)
    (hparts : MiddlePartsTotal parts)
    (hisreal : ∀ z, MiddleTotal (ops.isreal z))
    (hcontains : ∀ value r, MiddleTotal (ops.contains value r)) (z : Complex A) :
    runtimeTotal
      (memberComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error E) State) Option) (ε := Error E))
        ({ isreal := fun value => MiddleToRuntime (MiddleObserveInfo "isreal" MiddleCheckedInfo (ops.isreal value))
           contains := fun value r => MiddleRuntimeObserve "contains" (ops.contains value r)
           same := ops.same } :
          MembershipRecursiveOps (MiddleRuntime (Error E) (MiddleWorld (Error E) State))
            A Range NotBool Other)
        z range (MiddleRuntimeParts parts)) := by
  rw [memberComplexFull]
  simp only [hsame, MiddleRuntimeParts]
  apply runtimeTotal_bind _ _ (runtimeTotal_observeInfo "isreal" MiddleCheckedInfo _ (hisreal z))
  intro checked
  apply runtimeTotal_bind _ _ (runtimeTotal_assertChecked "&& condition" checked)
  intro condition
  cases condition with
  | false => intro world; exact ⟨(_, world), rfl⟩
  | true =>
      apply runtimeTotal_bind _ _ (runtimeTotal_observe "real" _ (hparts.1 z))
      intro real
      exact runtimeTotal_observe "contains" _ (hcontains real range)

private theorem memberRecursive_loop_none {E State Range NotBool Other : Type}
    (contains : MiddleRecursiveValue → Range → MiddleRuntime (Error E) State (PredicateValue Other))
    (range : Range) (state : State) :
    memberComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))
      ({ isreal := fun _ => pure (.accepted true)
         contains := contains
         same := fun value _ => MiddleDecodeComplex value } :
        MembershipRecursiveOps (MiddleRuntime (Error E) State) MiddleRecursiveValue Range NotBool Other)
      MiddleLoopValue range MiddleLoopParts state = none := by
  let ops : MembershipRecursiveOps (MiddleRuntime (Error E) State)
      MiddleRecursiveValue Range NotBool Other :=
    { isreal := fun _ => pure (.accepted true), contains := contains,
      same := fun value _ => MiddleDecodeComplex value }
  have hbad : ∀ z, z = MiddleLoopValue → ∀ state result,
      memberComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))
        ops z range MiddleLoopParts state = some result → False := by
    apply memberComplexFull.fixpoint_induct
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))
      (motive := fun (recursive : Complex MiddleRecursiveValue → MiddleRuntime (Error E) State (PredicateValue Other)) => ∀ z, z = MiddleLoopValue → ∀ state result,
        recursive z state = some result → False)
    · exact Lean.Order.admissible_pi_apply
        (P := fun (z : Complex MiddleRecursiveValue) (r : MiddleRuntime (Error E) State (PredicateValue Other)) =>
          z = MiddleLoopValue → ∀ s out, r s = some out → False)
        (fun _ => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi_apply
          (P := fun (_ : State) (r : Option (Except (Error E) (PredicateValue Other) × State)) =>
            ∀ out, r = some out → False)
          (fun _ => Lean.Order.admissible_pi _ (fun out => Lean.Order.Option.admissible_eq_some False out))))
    · intro recursive ih z hz initial result hrun
      subst z
      unfold MiddleLoopValue at *
      cases hr : recursive ⟨.realAtom, .realAtom⟩ initial with
      | none => simp [ops, MiddleLoopParts, MiddleLoopValue, MiddleDecodeComplex,
          assertChecked, bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, hr] at hrun
      | some recursiveResult => exact ih MiddleLoopValue rfl initial recursiveResult hr
  change memberComplexFull (E := E)
    (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))
    ops MiddleLoopValue range MiddleLoopParts state = none
  cases hr : memberComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))
      ops MiddleLoopValue range MiddleLoopParts state with
  | none => rfl
  | some result => exact False.elim (hbad _ rfl state result hr)

private theorem memberBodyBindAssoc {E S A B C : Type} (first : MiddleM E S A)
    (second : A → MiddleM E S B) (last : B → MiddleM E S C) :
    ((first >>= second) >>= last) = (first >>= fun value => second value >>= last) := by
  apply congrArg MiddleM.mk
  funext state
  cases h : first.run state with
  | none => simp [bind, h]
  | some result => cases result <;> rename_i pair <;> cases pair <;> simp [bind, h]

private theorem memberBodyPureBind {E S A B : Type} (value : A) (next : A → MiddleM E S B) :
    ((pure value : MiddleM E S A) >>= next) = next value := rfl

private theorem memberBodyThrowBind {E S A B : Type} (error : E) (next : A → MiddleM E S B) :
    ((throwThe E error : MiddleM E S A) >>= next) = (throwThe E error : MiddleM E S B) := rfl

private theorem middleMembershipBodyAudit : MiddleMembershipAudit := by
  intro E State A Range NotBool Other ops parts z range state
  rcases ops with ⟨target, contains⟩
  cases target <;> constructor
  all_goals
    dsimp only [memberComplex, MiddleObserveCheckedIsReal, isRealComplex,
      MiddleObserveParts, MiddleIsRealPath, MiddleObserve]
    repeat' (first
      | rw [memberBodyBindAssoc]
      | (rw [middleObserveInfoBindRun]; split)
      | (rw [middleObserveInfoRun]; split))
    all_goals repeat' (rename (Checked Bool _) => checked; cases checked)
    all_goals repeat' (rename Bool => b; cases b)
    all_goals try simp only [assertChecked, memberBodyPureBind, memberBodyThrowBind,
      Bool.false_eq_true, eq_self, ite_false, ite_true]
    all_goals repeat' (first
      | (rw [middleObserveInfoBindRun]; split)
      | (rw [middleObserveInfoRun]; split))
    all_goals
      first
      | (solve | simp [MiddleConditionGate, MiddleOutcomeCheck, MiddleDetails,
          MiddleLabels, MiddleCheckedInfo, MiddlePrefix, MiddleOnePath, pure, throwThe])
      | (solve | simp [MiddleAudit, MiddleNoLocalError, MiddlePrefix, MiddleOnePath,
          MiddleLabels, MiddleLastState, MiddleCheckedInfo, pure, throwThe])
      | (solve
          | refine ⟨⟨[], Or.inl rfl⟩, Or.inr ?_⟩
            simp [MiddleLabels, MiddleLastState, List.mem_cons])
      | (solve
          | simp [MiddleConditionGate, MiddleOutcomeCheck, MiddleDetails,
              MiddleLabels, MiddleCheckedInfo, MiddlePrefix, MiddleOnePath]
            first | exact ⟨[], rfl⟩ | exact ⟨["contains"], rfl⟩)
      | exact ⟨rfl, rfl⟩
      | finish_middle_audit

private theorem middleMembershipRecursiveAudit : MiddleMembershipRecursiveAudit := by
  intro E State A Range NotBool Other ops parts z range state
  refine ⟨?_, memberGate_audit _ state (memberRecursive_gate ops parts range z), ?_⟩
  · apply guardSuffix_audit MiddleMemberCompletePath memberLocal
      (fun error labels => error = .typeError "&& condition" ∧ labels.getLast? = some "isreal")
      _ _ state (memberRecursive_suffix ops parts range z)
    intro error earlier last hlocal
    exact ⟨hlocal.1, by simp [MiddleLabels, hlocal.2]⟩
  · intro hnone hfinite
    obtain ⟨⟨outcome, world⟩, hsome⟩ := memberRecursive_total ops parts range
      hfinite.1 hfinite.2.1 hfinite.2.2.1 hfinite.2.2.2 z (state, [])
    cases outcome <;> simp [MiddleRunRuntime, ExceptT.run, hsome] at hnone

private theorem middleMembershipRecursiveDivergence : MiddleMembershipRecursiveDivergence := by
  intro E State Range NotBool Other contains range state
  have hn := memberRecursive_loop_none (NotBool := NotBool) contains range state
  simp [MiddleRunRuntime, ExceptT.run, hn]

theorem MiddleMembershipCompleteReasonable_proven : MiddleMembershipCompleteReasonable :=
  ⟨middleMembershipBodyAudit, middleMembershipRecursiveAudit, middleMembershipRecursiveDivergence⟩

theorem MiddleMembershipComplete_proven : MiddleMembershipComplete :=
  MiddleMembershipCompleteReasonable_proven


private theorem guardSuffix_map {E State A B : Type} (allowed : List String → Prop)
    (localError : E → MiddleCall E State → Prop)
    (action : MiddleRuntime E (MiddleWorld E State) A) (f : A → B)
    (h : guardSuffix allowed localError action) :
    guardSuffix allowed localError (do let value ← action; pure (f value)) := by
  intro world result hrun
  rw [recursiveRuntimeBind] at hrun
  cases ha : action world with
  | none => simp [ha] at hrun
  | some oldResult =>
      obtain ⟨suffix, hhistory, hsegment⟩ := h world oldResult ha
      rcases oldResult with ⟨outcome, after⟩
      cases outcome <;> simp only [ha, recursiveRuntimePure, Option.some.injEq] at hrun <;>
        subst result <;> exact ⟨suffix, hhistory, hsegment⟩

private theorem assertChecked_after_accepted {E State A Other : Type}
    (context : String) (action : MiddleRuntime (Error E) State A) :
    (do
      let checked : Checked A Other ← do let value ← action; pure (.accepted value)
      assertChecked (E := E) context checked) = action := by
  simp [bind_assoc, assertChecked]

private def isequalLocal {E State : Type}
    (error : Error E) (last : MiddleCall (Error E) State) : Prop :=
  (error = .typeError "isequal(real)::Bool" ∧ last.label = "first") ∨
  (error = .typeError "isequal(imag)::Bool" ∧ last.label = "second")

private def isequalScalarPath (label : String) (labels : List String) : Prop :=
  ∃ tree, labels = MiddleIsequalHistory label tree

private theorem isequalScalarPath_nonempty (label : String) :
    ∃ labels, isequalScalarPath label labels := ⟨[label], .leaf, rfl⟩

private theorem isequalComplete_to_scalar (label : String) :
    ∀ labels, MiddleIsequalCompletePath labels → isequalScalarPath label labels := by
  rintro labels ⟨left, right, h⟩
  exact ⟨.node left right, h⟩

private theorem isequalRecursive_suffix {E State R A Zero NotBool1 NotBool2 : Type}
    (ops : RealIsequalOps (MiddleM (Error E) State) R A Zero NotBool1 NotBool2)
    (dispatch : IsequalRecursiveDispatch R A Zero) (parts : ComponentOps (MiddleM (Error E) State) A) :
    ∀ z w, guardSuffix MiddleIsequalCompletePath isequalLocal
      (isequalRealComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error E) State) Option) (ε := Error E))
        ({ first := fun a b => MiddleToRuntime (MiddleObserveInfo "first" MiddleCheckedInfo (ops.first a b))
           zero := fun a => MiddleRuntimeObserve "zero" (ops.zero a)
           second := fun a b => MiddleToRuntime (MiddleObserveInfo "second" MiddleCheckedInfo (ops.second a b)) } :
          RealIsequalOps (MiddleRuntime (Error E) (MiddleWorld (Error E) State))
            R A Zero NotBool1 NotBool2)
        dispatch z w (MiddleRuntimeParts parts)) := by
  apply JuliaLean.base.complex.Models2Group9.isequalRealComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld (Error E) State) Option) (ε := Error E))
    (motive := fun (recursive : R → Complex A → MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool) => ∀ z w, guardSuffix MiddleIsequalCompletePath isequalLocal (recursive z w))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : R) (run : Complex A → MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool) =>
        ∀ w, guardSuffix MiddleIsequalCompletePath isequalLocal (run w))
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex A) (run : MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool) =>
          guardSuffix MiddleIsequalCompletePath isequalLocal run)
        (fun _ => guardSuffix_admissible _ _))
  · intro recursive ih z w
    let first : R → A → MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool := fun a b => do
      let checked : Checked Bool NotBool1 ← match dispatch.first a b with
        | some (nextA, nextB) => do let value ← recursive nextA nextB; pure (.accepted value)
        | none => MiddleToRuntime (MiddleObserveInfo "first" MiddleCheckedInfo (ops.first a b))
      assertChecked (E := E) "isequal(real)::Bool" checked
    let second : Zero → A → MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool := fun a b => do
      let checked : Checked Bool NotBool2 ← match dispatch.second a b with
        | some (nextA, nextB) => do let value ← recursive nextA nextB; pure (.accepted value)
        | none => MiddleToRuntime (MiddleObserveInfo "second" MiddleCheckedInfo (ops.second a b))
      assertChecked (E := E) "isequal(imag)::Bool" checked
    have hfirst : ∀ a b, guardSuffix (isequalScalarPath "first") isequalLocal (first a b) := by
      intro a b
      dsimp only [first]
      cases hs : dispatch.first a b with
      | some pair =>
          rcases pair with ⟨nextA, nextB⟩
          simpa only [assertChecked_after_accepted] using
            guardSuffix_mono (isequalComplete_to_scalar "first") (ih nextA nextB)
      | none =>
          exact guardSuffix_mono (fun _ h => show isequalScalarPath "first" _ from ⟨.leaf, h⟩)
            (guardSuffix_checked "first" "isequal(real)::Bool" MiddleCheckedInfo isequalLocal
              (ops.first a b) (fun _ _ => Or.inl ⟨rfl, rfl⟩))
    have hsecond : ∀ a b, guardSuffix (isequalScalarPath "second") isequalLocal (second a b) := by
      intro a b
      dsimp only [second]
      cases hs : dispatch.second a b with
      | some pair =>
          rcases pair with ⟨nextA, nextB⟩
          simpa only [assertChecked_after_accepted] using
            guardSuffix_mono (isequalComplete_to_scalar "second") (ih nextA nextB)
      | none =>
          exact guardSuffix_mono (fun _ h => show isequalScalarPath "second" _ from ⟨.leaf, h⟩)
            (guardSuffix_checked "second" "isequal(imag)::Bool" MiddleCheckedInfo isequalLocal
              (ops.second a b) (fun _ _ => Or.inr ⟨rfl, rfl⟩))
    let path4 := isequalScalarPath "second"
    let path3 := traceConcat (fun labels => labels = ["imag"]) path4
    let path2 := traceConcat (fun labels => labels = ["zero"]) path3
    let path1 := traceConcat (isequalScalarPath "first") path2
    let path0 := traceConcat (fun labels => labels = ["real"]) path1
    have hi4 := isequalScalarPath_nonempty "second"
    have hi3 := traceConcat_inhabited (left := fun labels => labels = ["imag"]) ⟨["imag"], rfl⟩ hi4
    have hi2 := traceConcat_inhabited (left := fun labels => labels = ["zero"]) ⟨["zero"], rfl⟩ hi3
    have hi1 := traceConcat_inhabited (isequalScalarPath_nonempty "first") hi2
    have hbody : guardSuffix path0 isequalLocal
        (do
          let real ← MiddleRuntimeObserve "real" (parts.real w)
          let r ← first z real
          let zero ← MiddleRuntimeObserve "zero" (ops.zero z)
          let imag ← MiddleRuntimeObserve "imag" (parts.imag w)
          let i ← second zero imag
          pure (r && i)) := by
      apply guardSuffix_bind _ _ isequalLocal _ _
        (guardSuffix_of_trace _ isequalLocal _
          (traceSuffix_observe "real" (fun _ => "") (parts.real w))) _ hi1
      intro real
      apply guardSuffix_bind _ _ isequalLocal _ _ (hfirst z real) _ hi2
      intro r
      apply guardSuffix_bind _ _ isequalLocal _ _
        (guardSuffix_of_trace _ isequalLocal _
          (traceSuffix_observe "zero" (fun _ => "") (ops.zero z))) _ hi3
      intro zero
      apply guardSuffix_bind _ _ isequalLocal _ _
        (guardSuffix_of_trace _ isequalLocal _
          (traceSuffix_observe "imag" (fun _ => "") (parts.imag w))) _ hi4
      intro imag
      exact guardSuffix_map _ isequalLocal (second zero imag) (fun i => r && i) (hsecond zero imag)
    have hcomplete : guardSuffix MiddleIsequalCompletePath isequalLocal
        (do
          let real ← MiddleRuntimeObserve "real" (parts.real w)
          let r ← first z real
          let zero ← MiddleRuntimeObserve "zero" (ops.zero z)
          let imag ← MiddleRuntimeObserve "imag" (parts.imag w)
          let i ← second zero imag
          pure (r && i)) := by
      apply guardSuffix_mono _ hbody
      rintro labels ⟨a0, r0, he0, rfl, a1, r1, he1, ⟨left, hleft⟩,
        a2, r2, he2, rfl, a3, r3, he3, rfl, right, hright⟩
      refine ⟨left, right, ?_⟩
      simp [he0, he1, he2, he3, hleft, hright, MiddleIsequalHistory, List.append_assoc]
    refine Eq.mp (congrArg (guardSuffix MiddleIsequalCompletePath isequalLocal) ?_) hcomplete
    dsimp only [first, second, MiddleRuntimeParts]
    repeat' first
    | rfl
    | (apply congrArg (fun next => _ >>= next); funext value)
    | (split <;> simp_all only [bind_assoc, pure_bind])

private def isequalGood {E State : Type} (history : List (MiddleCall E State)) : Prop :=
  ∀ call ∈ history, (call.label = "first" ∨ call.label = "second") →
    call.detail = "true" ∨ call.detail = "false"

private def isequalTrue {E State : Type} (history : List (MiddleCall E State)) : Prop :=
  ∀ call ∈ history, (call.label = "first" ∨ call.label = "second") → call.detail = "true"

private def isequalTruthSuffix {E State : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool) : Prop :=
  ∀ world answer after, action world = some (.ok answer, after) →
    ∃ suffix, after.2 = world.2 ++ suffix ∧
      isequalGood suffix ∧ (answer = true ↔ isequalTrue suffix)

private def isequalNeutralSuffix {E State A : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) State) A) : Prop :=
  ∀ world value after, action world = some (.ok value, after) →
    ∃ suffix, after.2 = world.2 ++ suffix ∧
      ∀ call ∈ suffix, call.label ≠ "first" ∧ call.label ≠ "second"

private theorem isequalTruthSuffix_admissible {E State : Type} :
    Lean.Order.admissible (isequalTruthSuffix (E := E) (State := State)) := by
  unfold isequalTruthSuffix
  exact Lean.Order.admissible_pi_apply
    (P := fun (world : MiddleWorld (Error E) State) (out : Option (Except (Error E) Bool × MiddleWorld (Error E) State)) =>
      ∀ answer after, out = some (.ok answer, after) →
        ∃ suffix, after.2 = world.2 ++ suffix ∧ isequalGood suffix ∧
          (answer = true ↔ isequalTrue suffix))
    (fun _ => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _
      (fun _ => Lean.Order.Option.admissible_eq_some _ _)))

private theorem isequalGood_append {E State : Type} {xs ys : List (MiddleCall E State)}
    (hx : isequalGood xs) (hy : isequalGood ys) : isequalGood (xs ++ ys) := by
  intro call hcall hlabel
  rcases List.mem_append.mp hcall with hcall | hcall
  · exact hx call hcall hlabel
  · exact hy call hcall hlabel

private theorem isequalTrue_append {E State : Type} (xs ys : List (MiddleCall E State)) :
    isequalTrue (xs ++ ys) ↔ isequalTrue xs ∧ isequalTrue ys := by
  constructor
  · intro h
    constructor
    · intro call hcall hlabel
      exact h call (List.mem_append.mpr (Or.inl hcall)) hlabel
    · intro call hcall hlabel
      exact h call (List.mem_append.mpr (Or.inr hcall)) hlabel
  · rintro ⟨hx, hy⟩ call hcall hlabel
    rcases List.mem_append.mp hcall with hcall | hcall
    · exact hx call hcall hlabel
    · exact hy call hcall hlabel

private theorem isequalNeutral_observe {E State A : Type} (label : String)
    (action : MiddleM (Error E) State A) (hfirst : label ≠ "first") (hsecond : label ≠ "second") :
    isequalNeutralSuffix (MiddleRuntimeObserve label action) := by
  intro world value after hrun
  rcases world with ⟨state, beforeLog⟩
  cases ha : action.run state with
  | none => simp [MiddleRuntimeObserve, MiddleToRuntime, MiddleObserve, MiddleObserveInfo, ha] at hrun
  | some oldResult =>
      cases oldResult with
      | error pair =>
          rcases pair with ⟨error, final⟩
          simp [MiddleRuntimeObserve, MiddleToRuntime, MiddleObserve, MiddleObserveInfo, ha] at hrun
      | ok pair =>
          rcases pair with ⟨actual, final⟩
          have hh : (actual, (final, beforeLog ++ [⟨label, none, final, ""⟩])) = (value, after) := by
            simpa [MiddleRuntimeObserve, MiddleToRuntime, MiddleObserve, MiddleObserveInfo, ha] using hrun
          cases hh
          refine ⟨[⟨label, none, final, ""⟩], rfl, ?_⟩
          simpa using And.intro hfirst hsecond

private theorem isequalTruth_checked {E State Other : Type} (label context : String)
    (action : MiddleM (Error E) State (Checked Bool Other))
    (hlabel : label = "first" ∨ label = "second") :
    isequalTruthSuffix
      (do
        let checked ← MiddleToRuntime (MiddleObserveInfo label MiddleCheckedInfo action)
        assertChecked (E := E) context checked) := by
  intro world answer after hrun
  rcases world with ⟨state, beforeLog⟩
  rw [middleRuntimeObserveInfoBind_eval] at hrun
  cases ha : action.run state with
  | none => simp [ha] at hrun
  | some oldResult =>
      cases oldResult with
      | error pair =>
          rcases pair with ⟨error, final⟩
          simp [ha] at hrun
      | ok pair =>
          rcases pair with ⟨checked, final⟩
          cases checked with
          | rejected value =>
              simp [ha, assertChecked, recursiveRuntimeThrow] at hrun
          | accepted actual =>
              have hh : (actual, (final, beforeLog ++ [⟨label, none, final, MiddleCheckedInfo (.accepted actual : Checked Bool Other)⟩])) =
                  (answer, after) := by
                simpa [ha, assertChecked, recursiveRuntimePure] using hrun
              have hanswer := congrArg Prod.fst hh
              have hafter := congrArg Prod.snd hh
              dsimp only at hanswer hafter
              subst answer
              subst after
              refine ⟨[⟨label, none, final, MiddleCheckedInfo (.accepted actual : Checked Bool Other)⟩], rfl, ?_⟩
              rcases hlabel with rfl | rfl <;> cases actual <;>
                simp [isequalGood, isequalTrue, MiddleCheckedInfo]

private theorem isequalNeutral_bind {E State A : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) State) A)
    (next : A → MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool)
    (ha : isequalNeutralSuffix action) (hb : ∀ value, isequalTruthSuffix (next value)) :
    isequalTruthSuffix (action >>= next) := by
  intro world answer after hrun
  rw [recursiveRuntimeBind] at hrun
  cases hfirst : action world with
  | none => simp [hfirst] at hrun
  | some firstResult =>
      rcases firstResult with ⟨outcome, middle⟩
      cases outcome with
      | error error => simp [hfirst] at hrun
      | ok value =>
          simp only [hfirst] at hrun
          obtain ⟨xs, hxs, hneutral⟩ := ha world value middle hfirst
          obtain ⟨ys, hys, hgood, htrue⟩ := hb value middle answer after hrun
          have hxt : isequalTrue xs := by
            intro call hcall hlabel
            rcases hlabel with hfirst | hsecond
            · exact False.elim ((hneutral call hcall).1 hfirst)
            · exact False.elim ((hneutral call hcall).2 hsecond)
          have hxg : isequalGood xs := by
            intro call hcall hlabel
            exact Or.inl (hxt call hcall hlabel)
          refine ⟨xs ++ ys, ?_, isequalGood_append hxg hgood, ?_⟩
          · simpa only [hxs, List.append_assoc] using hys
          · rw [isequalTrue_append]
            exact htrue.trans ⟨fun h => ⟨hxt, h⟩, And.right⟩

private theorem isequalTruth_conjunction {E State : Type}
    (left right : MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool)
    (hl : isequalTruthSuffix left) (hr : isequalTruthSuffix right) :
    isequalTruthSuffix (do let r ← left; let i ← right; pure (r && i)) := by
  intro world answer after hrun
  rw [recursiveRuntimeBind] at hrun
  cases hleft : left world with
  | none => simp [hleft] at hrun
  | some leftResult =>
      rcases leftResult with ⟨outcome, middle⟩
      cases outcome with
      | error error => simp [hleft] at hrun
      | ok r =>
          simp only [hleft] at hrun
          obtain ⟨xs, hxs, hxg, hxt⟩ := hl world r middle hleft
          rw [recursiveRuntimeBind] at hrun
          cases hright : right middle with
          | none => simp [hright] at hrun
          | some rightResult =>
              rcases rightResult with ⟨outcome, final⟩
              cases outcome with
              | error error => simp [hright] at hrun
              | ok i =>
                  obtain ⟨ys, hys, hyg, hyt⟩ := hr middle i final hright
                  have hh : (r && i, final) = (answer, after) := by
                    simpa [recursiveRuntimePure, hright] using hrun
                  cases hh
                  refine ⟨xs ++ ys, ?_, isequalGood_append hxg hyg, ?_⟩
                  · simpa only [hxs, List.append_assoc] using hys
                  · simp only [recursiveBoolAnd_true, isequalTrue_append]
                    exact and_congr hxt hyt

private theorem isequalRecursive_truth {E State R A Zero NotBool1 NotBool2 : Type}
    (ops : RealIsequalOps (MiddleM (Error E) State) R A Zero NotBool1 NotBool2)
    (dispatch : IsequalRecursiveDispatch R A Zero) (parts : ComponentOps (MiddleM (Error E) State) A) :
    ∀ z w, isequalTruthSuffix
      (isequalRealComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error E) State) Option) (ε := Error E))
        ({ first := fun a b => MiddleToRuntime (MiddleObserveInfo "first" MiddleCheckedInfo (ops.first a b))
           zero := fun a => MiddleRuntimeObserve "zero" (ops.zero a)
           second := fun a b => MiddleToRuntime (MiddleObserveInfo "second" MiddleCheckedInfo (ops.second a b)) } :
          RealIsequalOps (MiddleRuntime (Error E) (MiddleWorld (Error E) State))
            R A Zero NotBool1 NotBool2)
        dispatch z w (MiddleRuntimeParts parts)) := by
  apply JuliaLean.base.complex.Models2Group9.isequalRealComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld (Error E) State) Option) (ε := Error E))
    (motive := fun (recursive : R → Complex A → MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool) => ∀ z w, isequalTruthSuffix (recursive z w))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : R) (run : Complex A → MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool) =>
        ∀ w, isequalTruthSuffix (run w))
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex A) (run : MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool) =>
          isequalTruthSuffix run)
        (fun _ => isequalTruthSuffix_admissible))
  · intro recursive ih z w
    let first : R → A → MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool := fun a b => do
      let checked : Checked Bool NotBool1 ← match dispatch.first a b with
        | some (nextA, nextB) => do let value ← recursive nextA nextB; pure (.accepted value)
        | none => MiddleToRuntime (MiddleObserveInfo "first" MiddleCheckedInfo (ops.first a b))
      assertChecked (E := E) "isequal(real)::Bool" checked
    let second : Zero → A → MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool := fun a b => do
      let checked : Checked Bool NotBool2 ← match dispatch.second a b with
        | some (nextA, nextB) => do let value ← recursive nextA nextB; pure (.accepted value)
        | none => MiddleToRuntime (MiddleObserveInfo "second" MiddleCheckedInfo (ops.second a b))
      assertChecked (E := E) "isequal(imag)::Bool" checked
    have hfirst : ∀ a b, isequalTruthSuffix (first a b) := by
      intro a b
      dsimp only [first]
      cases hs : dispatch.first a b with
      | some pair =>
          rcases pair with ⟨nextA, nextB⟩
          simpa only [assertChecked_after_accepted] using ih nextA nextB
      | none =>
          exact isequalTruth_checked "first" "isequal(real)::Bool"
            (ops.first a b) (Or.inl rfl)
    have hsecond : ∀ a b, isequalTruthSuffix (second a b) := by
      intro a b
      dsimp only [second]
      cases hs : dispatch.second a b with
      | some pair =>
          rcases pair with ⟨nextA, nextB⟩
          simpa only [assertChecked_after_accepted] using ih nextA nextB
      | none =>
          exact isequalTruth_checked "second" "isequal(imag)::Bool"
            (ops.second a b) (Or.inr rfl)
    let left := do
      let real ← MiddleRuntimeObserve "real" (parts.real w)
      first z real
    let right := do
      let zero ← MiddleRuntimeObserve "zero" (ops.zero z)
      let imag ← MiddleRuntimeObserve "imag" (parts.imag w)
      second zero imag
    have hl : isequalTruthSuffix left := by
      apply isequalNeutral_bind _ _ (isequalNeutral_observe "real" (parts.real w) (by decide) (by decide))
      intro real
      exact hfirst z real
    have hr : isequalTruthSuffix right := by
      apply isequalNeutral_bind _ _ (isequalNeutral_observe "zero" (ops.zero z) (by decide) (by decide))
      intro zero
      apply isequalNeutral_bind _ _ (isequalNeutral_observe "imag" (parts.imag w) (by decide) (by decide))
      intro imag
      exact hsecond zero imag
    have hbody := isequalTruth_conjunction left right hl hr
    refine Eq.mp (congrArg isequalTruthSuffix ?_) hbody
    simp only [left, right, first, second, MiddleRuntimeParts, bind_assoc]
    repeat' first
    | rfl
    | (apply congrArg (fun next => _ >>= next); funext value)
    | (split <;> simp_all only [bind_assoc, pure_bind])

private theorem isequalFilter_all {E State : Type}
    (history : List (MiddleCall E State)) (P : String → Prop) :
    (∀ call ∈ history.filter (fun call => call.label == "first" || call.label == "second"), P call.detail) ↔
    (∀ call ∈ history, (call.label = "first" ∨ call.label = "second") → P call.detail) := by
  constructor
  · intro h call hcall hlabel
    apply h call
    apply List.mem_filter.mpr
    exact ⟨hcall, by simpa using hlabel⟩
  · intro h call hcall
    obtain ⟨hmem, hlabel⟩ := List.mem_filter.mp hcall
    exact h call hmem (by simpa using hlabel)

private theorem isequalTruth_audit {E State : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) State) Bool)
    (state : State) (h : isequalTruthSuffix action) :
    MiddleIsequalRecursiveTruth (MiddleRunRuntime action (state, [])) := by
  cases hr : action (state, []) with
  | none => simp [MiddleRunRuntime, ExceptT.run, hr, MiddleIsequalRecursiveTruth]
  | some result =>
      rcases result with ⟨outcome, final⟩
      cases outcome with
      | error error => simp [MiddleRunRuntime, ExceptT.run, hr, MiddleIsequalRecursiveTruth]
      | ok answer =>
          obtain ⟨suffix, hhistory, hgood, htruth⟩ := h (state, []) answer final hr
          simp only [List.nil_append] at hhistory
          have hg := (isequalFilter_all suffix (fun detail => detail = "true" ∨ detail = "false")).mpr hgood
          have ht := htruth.trans (isequalFilter_all suffix (fun detail => detail = "true")).symm
          simpa only [MiddleRunRuntime, ExceptT.run, hr, MiddleIsequalRecursiveTruth, hhistory] using And.intro hg ht

private theorem isequalRecursive_total {E State R A Zero NotBool1 NotBool2 : Type}
    (ops : RealIsequalOps (MiddleM (Error E) State) R A Zero NotBool1 NotBool2)
    (dispatch : IsequalRecursiveDispatch R A Zero) (parts : ComponentOps (MiddleM (Error E) State) A)
    (hfirst : ∀ a b, dispatch.first a b = none) (hsecond : ∀ a b, dispatch.second a b = none)
    (hparts : MiddlePartsTotal parts) (hcall1 : ∀ a b, MiddleTotal (ops.first a b))
    (hzero : ∀ a, MiddleTotal (ops.zero a)) (hcall2 : ∀ a b, MiddleTotal (ops.second a b))
    (z : R) (w : Complex A) :
    runtimeTotal
      (isequalRealComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error E) State) Option) (ε := Error E))
        ({ first := fun a b => MiddleToRuntime (MiddleObserveInfo "first" MiddleCheckedInfo (ops.first a b))
           zero := fun a => MiddleRuntimeObserve "zero" (ops.zero a)
           second := fun a b => MiddleToRuntime (MiddleObserveInfo "second" MiddleCheckedInfo (ops.second a b)) } :
          RealIsequalOps (MiddleRuntime (Error E) (MiddleWorld (Error E) State))
            R A Zero NotBool1 NotBool2)
        dispatch z w (MiddleRuntimeParts parts)) := by
  rw [isequalRealComplexFull]
  simp only [hfirst, hsecond, MiddleRuntimeParts]
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "real" _ (hparts.1 w))
  intro real
  apply runtimeTotal_bind _ _ (runtimeTotal_observeInfo "first" MiddleCheckedInfo _ (hcall1 z real))
  intro checked1
  apply runtimeTotal_bind _ _ (runtimeTotal_assertChecked "isequal(real)::Bool" checked1)
  intro r
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "zero" _ (hzero z))
  intro zero
  apply runtimeTotal_bind _ _ (runtimeTotal_observe "imag" _ (hparts.2 w))
  intro imag
  apply runtimeTotal_bind _ _ (runtimeTotal_observeInfo "second" MiddleCheckedInfo _ (hcall2 zero imag))
  intro checked2
  apply runtimeTotal_bind _ _ (runtimeTotal_assertChecked "isequal(imag)::Bool" checked2)
  intro i world
  exact ⟨(_, world), rfl⟩

private theorem isequalRecursive_loop_none {E State R Zero NotBool1 NotBool2 : Type}
    (ops : RealIsequalOps (MiddleRuntime (Error E) State)
      R MiddleRecursiveValue Zero NotBool1 NotBool2)
    (value : R) (state : State) :
    isequalRealComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))
      ops
      { first := fun real other => (MiddleDecodeComplex other).map (fun z => (real, z))
        second := fun _ _ => none }
      value MiddleLoopValue MiddleLoopParts state = none := by
  let dispatch : IsequalRecursiveDispatch R MiddleRecursiveValue Zero :=
    { first := fun real other => (MiddleDecodeComplex other).map (fun z => (real, z)),
      second := fun _ _ => none }
  have hbad : ∀ z w, w = MiddleLoopValue → ∀ state result,
      isequalRealComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))
        ops dispatch z w MiddleLoopParts state = some result → False := by
    apply JuliaLean.base.complex.Models2Group9.isequalRealComplexFull.fixpoint_induct
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))
      (motive := fun (recursive : R → Complex MiddleRecursiveValue → MiddleRuntime (Error E) State Bool) => ∀ z w, w = MiddleLoopValue → ∀ state result,
        recursive z w state = some result → False)
    · exact Lean.Order.admissible_pi_apply
        (P := fun (_ : R) (run : Complex MiddleRecursiveValue → MiddleRuntime (Error E) State Bool) =>
          ∀ w, w = MiddleLoopValue → ∀ state result, run w state = some result → False)
        (fun _ => Lean.Order.admissible_pi_apply
          (P := fun w (run : MiddleRuntime (Error E) State Bool) =>
            w = MiddleLoopValue → ∀ state result, run state = some result → False)
          (fun _ => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi_apply
            (P := fun (_ : State) (out : Option (Except (Error E) Bool × State)) =>
              ∀ result, out = some result → False)
            (fun _ => Lean.Order.admissible_pi _ (fun _ => Lean.Order.Option.admissible_eq_some _ _)))))
    · intro recursive ih z w hw initial result hrun
      subst w
      cases hr : recursive z MiddleLoopValue initial with
      | none =>
        simp only [dispatch, MiddleLoopParts, MiddleLoopValue, MiddleDecodeComplex,
          recursiveRuntimeBind, recursiveRuntimePure, Option.map, hr] at hrun
        change recursive z ⟨.realAtom, .realAtom⟩ initial = none at hr
        simp only [hr] at hrun
        cases hrun
      | some recursiveResult => exact ih z MiddleLoopValue rfl initial recursiveResult hr
  change isequalRealComplexFull (E := E)
    (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))
    ops dispatch value MiddleLoopValue MiddleLoopParts state = none
  cases hr : isequalRealComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT (m := StateT State Option) (ε := Error E))
      ops dispatch value MiddleLoopValue MiddleLoopParts state with
  | none => rfl
  | some result => exact False.elim (hbad _ _ rfl state result hr)

private theorem isequalBodyThrowRun {E S A : Type} (error : E) (state : S) :
    (MonadExceptOf.throw error : MiddleM E S A).run state = some (.error (error, state)) := rfl

private theorem middleIsequalBodyAudit : MiddleRealIsequalAudit := by
  intro E State R A Zero NotBool1 NotBool2 ops parts z w state
  constructor
  all_goals
    dsimp only [isequalRealComplex, MiddleObserveParts]
    middle_observe_steps
    all_goals
      repeat' (first
        | (rename (Checked Bool _) => checked; cases checked)
        | (rename Bool => condition; cases condition))
      try simp only [assertChecked, memberBodyPureBind, memberBodyThrowBind, Bool.false_eq_true, eq_self, if_false, if_true]
      middle_observe_steps
      all_goals
        repeat' (first
          | (rename (Checked Bool _) => checked; cases checked)
          | (rename Bool => condition; cases condition))
        try simp only [assertChecked, memberBodyPureBind, memberBodyThrowBind, Bool.false_eq_true, eq_self, if_false, if_true]
        middle_observe_steps
        all_goals
          repeat' (first
            | (rw [memberBodyBindAssoc])
            | (rw [middleObserveInfoBindRun]; split)
            | (rw [middleObserveInfoRun]; split))
          all_goals repeat' (rename (Checked Bool _) => checked; cases checked)
          all_goals repeat' (rename Bool => condition; cases condition)
          all_goals try simp only [memberBodyPureBind, memberBodyThrowBind,
            Bool.false_eq_true, eq_self, if_false, if_true]
          all_goals try simp [bind, pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure,
            throwThe, ExceptT.bind, ExceptT.bindCont, StateT.bind]
          all_goals
            first
            | (solve | simp [isequalBodyThrowRun, MiddleIsequalGate, MiddleOutcomeCheck,
                MiddleDetails, MiddleLabels, MiddleCheckedInfo, recursiveBoolAnd_true])
            | (solve
                | refine ⟨⟨_, rfl⟩, Or.inr ?_⟩
                  <;> try simp [MiddleLabels, MiddleLastState, List.mem_cons]
                  <;> rfl)
            | assumption
            | rfl
            | (solve | simp_all [MiddleIsequalGate, MiddleOutcomeCheck, MiddleDetails,
                MiddleLabels, MiddleLastState, MiddleCheckedInfo, List.mem_cons])
            | finish_middle_audit

private theorem middleIsequalRecursiveAudit : MiddleIsequalRecursiveAudit := by
  intro E State R A Zero NotBool1 NotBool2 ops dispatch parts z w state
  refine ⟨?_, isequalTruth_audit _ state (isequalRecursive_truth ops dispatch parts z w), ?_⟩
  · apply guardSuffix_audit MiddleIsequalCompletePath isequalLocal
      (fun error labels =>
        (error = .typeError "isequal(real)::Bool" ∧ labels.getLast? = some "first") ∨
        (error = .typeError "isequal(imag)::Bool" ∧ labels.getLast? = some "second"))
      _ _ state (isequalRecursive_suffix ops dispatch parts z w)
    intro error earlier last hlocal
    rcases hlocal with ⟨herror, hlabel⟩ | ⟨herror, hlabel⟩
    · exact Or.inl ⟨herror, by simp [MiddleLabels, hlabel]⟩
    · exact Or.inr ⟨herror, by simp [MiddleLabels, hlabel]⟩
  · intro hnone hfinite
    obtain ⟨⟨outcome, world⟩, hsome⟩ := isequalRecursive_total ops dispatch parts
      hfinite.1 hfinite.2.1 hfinite.2.2.1 hfinite.2.2.2.1 hfinite.2.2.2.2.1
      hfinite.2.2.2.2.2 z w (state, [])
    cases outcome <;> simp [MiddleRunRuntime, ExceptT.run, hsome] at hnone

private theorem middleIsequalRecursiveDivergence : MiddleIsequalRecursiveDivergence := by
  intro E State R Zero NotBool1 NotBool2 ops value state
  have hn := isequalRecursive_loop_none ops value state
  simp [MiddleRunRuntime, ExceptT.run, hn]

theorem MiddleIsequalCompleteReasonable_proven : MiddleIsequalCompleteReasonable :=
  ⟨middleIsequalBodyAudit, middleIsequalRecursiveAudit, middleIsequalRecursiveDivergence⟩

theorem MiddleIsequalComplete_proven : MiddleIsequalComplete :=
  MiddleIsequalCompleteReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
