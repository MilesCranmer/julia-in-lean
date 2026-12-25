import JuliaLean.Proofs.base.rational.ArithmeticEffects

namespace JuliaLean.Proofs.base.rational.Models2Group10
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

theorem rationalFloatPromotionEffects_proven : RationalFloatPromotionEffects := by
  intro Error World IntegerType FloatType R ops componentType floatType initial
  unfold promoteRationalFloatType observeRationalFloatPromotion
  cases h : ops.promoteType componentType floatType initial <;> simp [h]

theorem rationalSignbitEffects_proven : RationalSignbitEffects := by
  constructor
  · intro Error World S R ops x initial
    unfold signbitRational observeRationalSignbitCall
    cases h : ops.signbit x.num initial <;> simp [h]
  · intro Error World S R ops numerator firstDenominator secondDenominator initial; rfl

theorem rationalIsIntegerEffects_proven : RationalIsIntegerEffects := by
  constructor
  · intro Error World T R ops x initial
    unfold isintegerRational observeSingleSelectedCall
    cases h : ops.equal x.den (JInt.lit .i64 1) initial <;>
      simp [SingleSelectedSuccess, SingleSelectedFailure, h]
  · intro Error World T R ops a b denominator initial; rfl

theorem rationalBoolRightEffects_proven : RationalBoolRightEffects := by
  intro Error World T R ops y x initial
  unfold multiplyRationalBoolRight observeSingleSelectedCall
  cases h : ops.multiply x y initial <;> simp [SingleSelectedSuccess, SingleSelectedFailure, h]

theorem rationalSlashUnionEffects_proven : RationalSlashUnionEffects := by
  intro Error World T Divisor R ops x y initial
  unfold slashRationalUnion observeSingleSelectedCall
  cases h : ops.exactDivide x y initial <;> simp [SingleSelectedSuccess, SingleSelectedFailure, h]

theorem integerRationalSlashEffects_proven : IntegerRationalSlashEffects := by
  intro Error World X T R ops x y initial
  unfold slashIntegerRational observeSingleSelectedCall
  cases h : ops.exactDivide x y initial <;> simp [SingleSelectedSuccess, SingleSelectedFailure, h]

theorem rationalInverseEffects_proven : RationalInverseEffects := by
  intro Error World T R ops x initial
  unfold inverseRational observeSingleSelectedCall
  cases h : ops.checkedDen x.den x.num initial <;> simp [SingleSelectedSuccess, SingleSelectedFailure, h]

theorem integerLikeDenominatorEffects_proven : IntegerLikeDenominatorEffects := by
  intro Error World X R ops x initial
  unfold denominatorIntegerLike observeSingleSelectedCall
  cases h : ops.one x initial <;> simp [SingleSelectedSuccess, SingleSelectedFailure, h]

theorem rationalIsIntegerNative_proven : RationalIsIntegerNative := by
  intro t x
  simp [isintegerRational, JuliaLean.Proofs.base.int.eq_eq]
  rfl

theorem bigComplexRationalEffects_proven : BigComplexRationalEffects := by
  intro Error World T R ops z initial
  unfold bigComplexRational observeBigComplexRationalCall
  cases h : ops.construct .complexRationalBigInt z initial <;>
    simp [BigComplexRationalObservationInvariant, h]

theorem rationalizeRealDefaultEffects_proven : RationalizeRealDefaultEffects := by
  intro Error World X Keywords R ops x keywords initial
  unfold rationalizeRealDefault observeRationalizeRealDefaultCall
  cases h : ops.rationalize .i64 x keywords initial <;>
    simp [RationalizeRealDefaultObservationInvariant, h]

theorem rationalizeRationalKeywordsEffects_proven : RationalizeRationalKeywordsEffects := by
  intro Error World ComponentType S Keywords R ops componentType x keywords initial
  unfold rationalizeRationalKeywords observeRationalizeRationalKeywords
  cases h : ops.rationalize componentType x keywords initial <;> simp [h]

theorem rationalizeIntegerDefaultEffects_proven : RationalizeIntegerDefaultEffects := by
  constructor
  · intro Error World X Keywords R ops x keywords initial
    unfold rationalizeIntegerDefault observeRationalizeIntegerDefaultCall
    cases h : ops.construct x initial <;>
      simp [RationalizeIntegerDefaultObservationInvariant, h]
  · intro Error World X R FirstKeywords SecondKeywords ops x first second initial; rfl

theorem rationalSignbitNative_proven : RationalSignbitNative := by
  intro t x
  unfold signbitRational JuliaLean.base.int.signbit
  split
  · exact (JuliaLean.Proofs.base.int.signPredicates_proven t x.num).1
  · next h =>
    have hf : t.signed = false := by cases ht : t.signed <;> simp_all
    exact (JuliaLean.Proofs.base.int.signPredicates_proven t x.num).2 hf |>.1

theorem rationalSignEffects_proven : RationalSignEffects := by
  constructor
  · intro Error World S Signed R ops x initial after error h
    simp [signRational, bind, EStateM.bind, h]
  · intro Error World S Signed R ops x initial
    cases h : ops.sign x.num initial with
    | error e after =>
      simp [signRational, observeRationalSignCalls, RationalSignObservationInvariant,
        bind, EStateM.bind, h]
    | ok signed after =>
      cases h2 : ops.oftype x signed after <;>
        simp [signRational, observeRationalSignCalls, RationalSignObservationInvariant,
          bind, EStateM.bind, h, h2]

theorem rationalFmaEffects_proven : RationalFmaEffects := by
  intro Error World X Y Z Product R ops x y z initial
  cases h : ops.multiply x y initial with
  | error e after =>
    simp [fmaRationals, observeRationalFma, observeRationalFmaStep,
      RationalFmaInvariant, bind, EStateM.bind, h]
  | ok product after =>
    cases h2 : ops.add product z after <;>
      simp [fmaRationals, observeRationalFma, observeRationalFmaStep,
        RationalFmaInvariant, bind, EStateM.bind, h, h2]

theorem rationalAbsEffects_proven : RationalAbsEffects := by
  constructor
  · intro Error World S Absolute R ops x initial after error h
    simp [absRational, bind, EStateM.bind, h]
  · intro Error World S Absolute R ops x initial
    cases h : ops.checkedAbs x.num initial with
    | error e after =>
      simp [absRational, observeRationalAbsCalls, RationalAbsObservationInvariant,
        bind, EStateM.bind, h]
    | ok numerator after =>
      cases h2 : ops.unsafeRational numerator x.den after <;>
        simp [absRational, observeRationalAbsCalls, RationalAbsObservationInvariant,
          bind, EStateM.bind, h, h2]

theorem rationalPlusEffects_proven : RationalPlusEffects := by
  intro Error World S Positive R ops x initial
  cases h : ops.plus x.num initial with
  | error e after =>
    simp [plusRational, observeRationalPlusCalls, observeRationalUnaryStep,
      RationalUnaryObservationInvariant, bind, EStateM.bind, h]
  | ok numerator after =>
    cases h2 : ops.unsafeRational numerator x.den after <;>
      simp [plusRational, observeRationalPlusCalls, observeRationalUnaryStep,
        RationalUnaryObservationInvariant, bind, EStateM.bind, h, h2]

theorem rationalNegateEffects_proven : RationalNegateEffects := by
  intro Error World S Negated R ops x initial
  cases h : ops.negate x.num initial with
  | error e after =>
    simp [negateRational, observeRationalNegateCalls, observeRationalUnaryStep,
      RationalUnaryObservationInvariant, bind, EStateM.bind, h]
  | ok numerator after =>
    cases h2 : ops.unsafeRational numerator x.den after <;>
      simp [negateRational, observeRationalNegateCalls, observeRationalUnaryStep,
        RationalUnaryObservationInvariant, bind, EStateM.bind, h, h2]

theorem rationalWrappingNegationEffects_proven : RationalWrappingNegationEffects := by
  intro Error World S Negated R ops x initial
  cases h : ops.wrappingNegate x.num initial with
  | error e after =>
    simp [wrappingNegateRational, observeRationalWrappingNegation, observeRationalUnaryStep,
      RationalUnaryObservationInvariant, bind, EStateM.bind, h]
  | ok numerator after =>
    cases h2 : ops.unsafeRational numerator x.den after <;>
      simp [wrappingNegateRational, observeRationalWrappingNegation, observeRationalUnaryStep,
        RationalUnaryObservationInvariant, bind, EStateM.bind, h, h2]

theorem rationalBoolNative_proven : RationalBoolNative := by
  intro t x
  have zeroVal : (JInt.lit .i64 0).val = 0 := by decide
  have oneVal : (JInt.lit .i64 1).val = 1 := by decide
  by_cases hd : x.den.val = 1 <;>
    by_cases h0 : x.num.val = 0 <;>
      by_cases h1 : x.num.val = 1 <;>
        simp [boolFromRational, nativeRationalBoolOps, eqRatIntSource, bwand,
          JuliaLean.Proofs.base.int.eq_eq, zeroVal, oneVal,
          JuliaLean.base.abstractarray.Models1Group1.assertType,
          bind, Except.bind, pure, Except.pure, hd, h0, h1, inexactErrorCore, eqRatIntMethod, Bind.bind, Pure.pure] <;> omega

end JuliaLean.Proofs.base.rational.Models2Group10


namespace JuliaLean.Proofs.base.rational.Models2Group10
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

theorem rationalSameEffects_proven : RationalSameEffects := by
  constructor
  · intro World T R ops num den initial after error h
    exact h
  · intro World T R ops num den initial
    cases h : ops.constructTyped num den initial <;>
      simp [rationalSameInteger, observeRationalCall, h]

theorem rationalIntegerEffects_proven : RationalIntegerEffects := by
  constructor
  · intro World A B R ops num initial after error h
    simp [rationalFromInteger, bind, EStateM.bind, h]
  · intro World A B R ops num initial
    cases h : ops.one num initial with
    | error error after =>
      simp [rationalFromInteger, observeRationalCall, bind, EStateM.bind, h]
    | ok denominator after =>
      cases h2 : ops.constructUnsafe num denominator after <;>
        simp [rationalFromInteger, observeRationalCall, bind, EStateM.bind, h, h2]

theorem rationalWriteEffects_proven : RationalWriteEffects := by
  intro Error World Stream T R ops stream value initial
  cases h : ops.writeComponents stream value.num value.den initial <;>
    simp [writeRationalValue, observeRationalWriteCall,
      numeratorRationalSource, denominatorRationalSource, h]

theorem rationalReadEffects_proven : RationalReadEffects := by
  intro Error World Stream Target Value R ops stream target initial
  have hcc : (RationalReadCall.component == .component) = true := rfl
  have hcd : (RationalReadCall.component == .divide) = false := rfl
  have hdc : (RationalReadCall.divide == .component) = false := rfl
  have hdd : (RationalReadCall.divide == .divide) = true := rfl
  cases h : ops.readComponent stream target initial with
  | error error after =>
    simp [readRationalValue, observeRationalReadCalls, recordRationalReadCall,
      RationalReadInvariant, bind, EStateM.bind, h, List.count_cons, hcc, hcd, hdc, hdd]
    intro before after htrace
    cases before with
    | nil => simp at htrace
    | cons a tail =>
      cases tail with
      | nil => simp at htrace
      | cons b tail => cases tail <;> simp_all [List.count_cons, hcc]
  | ok numerator after =>
    cases h2 : ops.readComponent stream target after with
    | error error after2 =>
      simp [readRationalValue, observeRationalReadCalls, recordRationalReadCall,
        RationalReadInvariant, bind, EStateM.bind, h, h2, List.count_cons, hcc, hcd, hdc, hdd]
      intro before after htrace
      cases before with
      | nil => simp at htrace
      | cons a tail =>
        cases tail with
        | nil => simp at htrace
        | cons b tail => cases tail <;> simp_all [List.count_cons, hcc]
    | ok denominator after2 =>
      cases h3 : ops.exactDivide numerator denominator after2 <;>
        simp [readRationalValue, observeRationalReadCalls, recordRationalReadCall,
          RationalReadInvariant, bind, EStateM.bind, h, h2, h3,
          List.count_cons, hcc, hcd, hdc, hdd]
      all_goals
        intro before after htrace
        cases before with
        | nil => simp at htrace
        | cons a tail =>
          cases tail with
          | nil => simp at htrace
          | cons b tail => cases tail <;> simp_all [List.count_cons, hcc] <;> grind

theorem rationalIntegerMinimumEffects_proven : RationalIntegerMinimumEffects := by
  intro Error World Target Zero One R ops target initial
  cases h : ops.zero target initial with
  | error error after =>
    simp [rationalIntegerMinimum, observeRationalIntegerMinimum,
      observeRationalExtremumPairStep, RationalExtremumPairProvenance, bind, EStateM.bind, h]
  | ok zero after =>
    cases h2 : ops.one target after with
    | error error after2 =>
      simp [rationalIntegerMinimum, observeRationalIntegerMinimum,
        observeRationalExtremumPairStep, RationalExtremumPairProvenance, bind, EStateM.bind, h, h2]
    | ok one after2 =>
      cases h3 : ops.unsafeRational target zero one after2 <;>
        simp [rationalIntegerMinimum, observeRationalIntegerMinimum,
          observeRationalExtremumPairStep, RationalExtremumPairProvenance,
          bind, EStateM.bind, h, h2, h3]

theorem rationalIntegerMaximumEffects_proven : RationalIntegerMaximumEffects := by
  intro Error World Target One Zero R ops target initial
  cases h : ops.one target initial with
  | error error after =>
    simp [rationalIntegerMaximum, observeRationalIntegerMaximum,
      observeRationalExtremumPairStep, RationalExtremumPairProvenance, bind, EStateM.bind, h]
  | ok one after =>
    cases h2 : ops.zero target after with
    | error error after2 =>
      simp [rationalIntegerMaximum, observeRationalIntegerMaximum,
        observeRationalExtremumPairStep, RationalExtremumPairProvenance, bind, EStateM.bind, h, h2]
    | ok zero after2 =>
      cases h3 : ops.unsafeRational target one zero after2 <;>
        simp [rationalIntegerMaximum, observeRationalIntegerMaximum,
          observeRationalExtremumPairStep, RationalExtremumPairProvenance,
          bind, EStateM.bind, h, h2, h3]

theorem rationalBigEffects_proven : RationalBigEffects := by
  constructor
  · intro Error World T B R ops q initial after error h
    simp [bigRational, numeratorRationalSource, denominatorRationalSource,
      bind, EStateM.bind, h]
  · intro Error World T B R ops q initial
    cases h : ops.big q.num initial with
    | error error after =>
      simp [bigRational, numeratorRationalSource, denominatorRationalSource,
        observeRationalBigCalls, RationalBigObservationInvariant, bind, EStateM.bind, h]
    | ok numerator after =>
      cases h2 : ops.big q.den after with
      | error error after2 =>
        simp [bigRational, numeratorRationalSource, denominatorRationalSource,
          observeRationalBigCalls, RationalBigObservationInvariant, bind, EStateM.bind, h, h2]
      | ok denominator after2 =>
        cases h3 : ops.unsafeRational numerator denominator after2 <;>
          simp [bigRational, numeratorRationalSource, denominatorRationalSource,
            observeRationalBigCalls, RationalBigObservationInvariant,
            bind, EStateM.bind, h, h2, h3]

theorem rationalAbstractFloatEffects_proven : RationalAbstractFloatEffects := by
  constructor
  · intro World T Converted AF NotFloat ops x initial after error h
    simp [abstractFloatRational, bind, EStateM.bind, h]
  · intro World T Converted AF NotFloat ops x initial
    cases h : ops.floatValue x.num initial with
    | error error after =>
      simp [abstractFloatRational, observeRationalAbstractFloatCalls,
        RationalAbstractFloatInvariant, bind, EStateM.bind, h]
    | ok numerator after =>
      cases h2 : ops.floatValue x.den after with
      | error error after2 =>
        simp [abstractFloatRational, observeRationalAbstractFloatCalls,
          RationalAbstractFloatInvariant, bind, EStateM.bind, h, h2]
      | ok denominator after2 =>
        cases h3 : ops.divide numerator denominator after2 with
        | error error after3 =>
          simp [abstractFloatRational, observeRationalAbstractFloatCalls,
            RationalAbstractFloatInvariant, bind, EStateM.bind, h, h2, h3]
        | ok result after3 =>
          cases result <;>
            simp [abstractFloatRational, observeRationalAbstractFloatCalls,
              RationalAbstractFloatInvariant,
              JuliaLean.base.abstractarray.Models1Group1.assertType,
              bind, EStateM.bind, pure, EStateM.pure,
              throw, throwThe, MonadExceptOf.throw, EStateM.throw, h, h2, h3]

theorem rationalPow2Effects_proven : RationalPow2Effects := by
  refine ⟨?_, ?_, ?_⟩
  · intro Error World S Predicate R ops x initial after error h
    simp [ispow2Rational, bind, EStateM.bind, h]
  · intro Error World S Predicate R ops x initial afterFirst afterSecond firstResult error h h2
    simp [ispow2Rational, bind, EStateM.bind, h, h2]
  · intro Error World S Predicate R ops x initial
    cases h : ops.ispow2 x.num initial with
    | error error after =>
      simp [ispow2Rational, observeRationalPow2Calls,
        RationalPow2ObservationInvariant, bind, EStateM.bind, h]
    | ok numerator after =>
      cases h2 : ops.ispow2 x.den after with
      | error error after2 =>
        simp [ispow2Rational, observeRationalPow2Calls,
          RationalPow2ObservationInvariant, bind, EStateM.bind, h, h2]
      | ok denominator after2 =>
        cases h3 : ops.bitAnd numerator denominator after2 <;>
          simp [ispow2Rational, observeRationalPow2Calls,
            RationalPow2ObservationInvariant, bind, EStateM.bind, h, h2, h3]

theorem rationalEqualityEffects_proven : RationalEqualityEffects := by
  intro Error World X Y Compared R ops x y initial
  cases h : ops.equal x.den y.den initial with
  | error error after =>
    simp [equalRationals, observeRationalEquality, observeRationalEqualityStep,
      RationalEqualityInvariant, bind, EStateM.bind, h]
  | ok denominators after =>
    cases h2 : ops.equal x.num y.num after with
    | error error after2 =>
      simp [equalRationals, observeRationalEquality, observeRationalEqualityStep,
        RationalEqualityInvariant, bind, EStateM.bind, h, h2]
    | ok numerators after2 =>
      cases h3 : ops.bitAnd denominators numerators after2 <;>
        simp [equalRationals, observeRationalEquality, observeRationalEqualityStep,
          RationalEqualityInvariant, bind, EStateM.bind, h, h2, h3]

end JuliaLean.Proofs.base.rational.Models2Group10


namespace JuliaLean.Proofs.base.rational
open JuliaLean.Registry

end JuliaLean.Proofs.base.rational


namespace JuliaLean.Proofs.base.rational.Models2Group10
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray.Models1Group1

theorem rationalBoolEffects_proven : RationalBoolEffects := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro World T NotBool ops x initial after error h
    simp [boolFromRational, bind, EStateM.bind, h]
  · intro World T NotBool ops x initial after h
    simp [boolFromRational, assertType, bind, EStateM.bind, pure, EStateM.pure, h]
  · intro World T NotBool ops x initial after bad h
    simp [boolFromRational, assertType, bind, EStateM.bind, h,
      throw, throwThe, MonadExceptOf.throw, EStateM.throw]
  · intro World T NotBool ops x initial
    cases h : ops.equal x (JInt.lit .i64 0) initial with
    | error error after =>
      simp [boolFromRational, observeRationalBoolCalls, RationalBoolObservationInvariant,
        bind, EStateM.bind, h]
      intro before argument after htrace
      cases before <;> simp_all
    | ok condition after =>
      cases condition with
      | rejected bad =>
        simp [boolFromRational, observeRationalBoolCalls, RationalBoolObservationInvariant,
          assertType, bind, EStateM.bind, h,
          throw, throwThe, MonadExceptOf.throw, EStateM.throw]
        intro before argument after htrace
        cases before <;> simp_all
      | accepted b =>
        cases b with
        | true =>
          simp [boolFromRational, observeRationalBoolCalls, RationalBoolObservationInvariant,
            assertType, bind, EStateM.bind, pure, EStateM.pure, h]
          intro before argument after htrace
          cases before <;> simp_all
        | false =>
          cases h2 : ops.equal x (JInt.lit .i64 1) after with
          | error error after2 =>
            simp [boolFromRational, observeRationalBoolCalls, RationalBoolObservationInvariant,
              assertType, bind, EStateM.bind, pure, EStateM.pure, h, h2]
            intro before argument after htrace
            cases before with
            | nil => simp_all
            | cons a tail => cases tail <;> simp_all
          | ok condition after2 =>
            cases condition with
            | rejected bad =>
              simp [boolFromRational, observeRationalBoolCalls, RationalBoolObservationInvariant,
                assertType, bind, EStateM.bind, pure, EStateM.pure, h, h2,
                throw, throwThe, MonadExceptOf.throw, EStateM.throw]
              intro before argument after htrace
              cases before with
              | nil => simp_all
              | cons a tail => cases tail <;> simp_all
            | accepted b =>
              cases b <;>
                simp [boolFromRational, observeRationalBoolCalls, RationalBoolObservationInvariant,
                  assertType, inexactErrorCore, bind, EStateM.bind, pure, EStateM.pure, h, h2,
                  throw, throwThe, MonadExceptOf.throw, EStateM.throw]
              all_goals
                intro before argument after htrace
                cases before with
                | nil => simp_all
                | cons a tail => cases tail <;> simp_all

theorem rationalUnsignedNegationEffects_proven : RationalUnsignedNegationEffects := by
  intro World Target S Zero NotBool ops target x initial
  cases h : ops.zero target initial with
  | error error after =>
    simp [negateUnsignedRational, observeRationalUnsignedNegation,
      observeRationalUnsignedNegationStep, RationalUnsignedNegationProvenance,
      bind, EStateM.bind, h]
  | ok zero after =>
    cases h2 : ops.notEqual x.num zero after with
    | error error after2 =>
      simp [negateUnsignedRational, observeRationalUnsignedNegation,
        observeRationalUnsignedNegationStep, RationalUnsignedNegationProvenance,
        bind, EStateM.bind, h, h2]
    | ok condition after2 =>
      cases condition with
      | rejected bad =>
        simp [negateUnsignedRational, observeRationalUnsignedNegation,
          observeRationalUnsignedNegationStep, RationalUnsignedNegationProvenance,
          assertType, bind, EStateM.bind, h, h2,
          throw, throwThe, MonadExceptOf.throw, EStateM.throw]
      | accepted b =>
        cases b <;>
          simp [negateUnsignedRational, observeRationalUnsignedNegation,
            observeRationalUnsignedNegationStep, RationalUnsignedNegationProvenance,
            throwNegateUnsignedSource, assertType, bind, EStateM.bind,
            pure, EStateM.pure, h, h2,
            throw, throwThe, MonadExceptOf.throw, EStateM.throw]

theorem rationalSignedMinimumEffects_proven : RationalSignedMinimumEffects := by
  intro Error World Target One Neg Zero R ops target initial
  cases h : ops.one target initial with
  | error error after =>
    simp [rationalSignedMinimum, observeRationalSignedMinimum,
      observeRationalSignedMinimumStep, RationalSignedMinimumProvenance, bind, EStateM.bind, h]
  | ok one after =>
    cases h2 : ops.negate one after with
    | error error after2 =>
      simp [rationalSignedMinimum, observeRationalSignedMinimum,
        observeRationalSignedMinimumStep, RationalSignedMinimumProvenance,
        bind, EStateM.bind, h, h2]
    | ok numerator after2 =>
      cases h3 : ops.zero target after2 with
      | error error after3 =>
        simp [rationalSignedMinimum, observeRationalSignedMinimum,
          observeRationalSignedMinimumStep, RationalSignedMinimumProvenance,
          bind, EStateM.bind, h, h2, h3]
      | ok denominator after3 =>
        cases h4 : ops.unsafeRational target numerator denominator after3 <;>
          simp [rationalSignedMinimum, observeRationalSignedMinimum,
            observeRationalSignedMinimumStep, RationalSignedMinimumProvenance,
            bind, EStateM.bind, h, h2, h3, h4]

theorem rationalPow2Native_proven : RationalPow2Native := by
  intro t x
  have hand (a b : Bool) : JuliaLean.base.bool.andBool a b = (a && b) := by
    cases a <;> cases b <;> rfl
  change JuliaLean.base.bool.andBool (JuliaLean.base.intfuncs.ispow2Bits x.num)
    (JuliaLean.base.intfuncs.ispow2Bits x.den) = true ↔ _
  rw [hand, Bool.and_eq_true, JuliaLean.Proofs.base.intfuncs.isPowerTwoExact_proven.1 t x.num,
    JuliaLean.Proofs.base.intfuncs.isPowerTwoExact_proven.1 t x.den]
  constructor
  · rintro ⟨⟨n, hn⟩, ⟨d, hd⟩⟩
    exact ⟨n, d, hn, hd⟩
  · rintro ⟨n, d, hn, hd⟩
    exact ⟨⟨n, hn⟩, ⟨d, hd⟩⟩

theorem rationalizeComplexEffects_proven : RationalizeComplexEffects := by
  constructor
  · intro Error World Target Component Keywords Converted R ops target z keywords initial after error h
    simp [rationalizeComplexAs, bind, EStateM.bind, h]
  · intro Error World Target Component Keywords Converted R ops target z keywords initial
    cases h : ops.rationalize target z.re keywords initial with
    | error error after =>
      simp [rationalizeComplexAs, observeRationalizeComplexCalls,
        RationalizeComplexObservationInvariant, bind, EStateM.bind, h]
    | ok re after =>
      cases h2 : ops.rationalize target z.im keywords after with
      | error error after2 =>
        simp [rationalizeComplexAs, observeRationalizeComplexCalls,
          RationalizeComplexObservationInvariant, bind, EStateM.bind, h, h2]
      | ok im after2 =>
        cases h3 : ops.construct re im after2 <;>
          simp [rationalizeComplexAs, observeRationalizeComplexCalls,
            RationalizeComplexObservationInvariant, bind, EStateM.bind, h, h2, h3]

theorem rationalizeComplexDefaultEffects_proven : RationalizeComplexDefaultEffects := by
  constructor
  · intro Error World Component Keywords Converted R ops z keywords initial after error h
    exact rationalizeComplexEffects_proven.1 Error World IntTy Component Keywords Converted R
      ops .i64 z keywords initial after error h
  · intro Error World Component Keywords Converted R ops z keywords initial
    cases h : ops.rationalize .i64 z.re keywords initial with
    | error error after =>
      simp [rationalizeComplexDefault, observeRationalizeComplexCalls,
        RationalizeComplexObservationInvariant, bind, EStateM.bind, h]
    | ok re after =>
      cases h2 : ops.rationalize .i64 z.im keywords after with
      | error error after2 =>
        simp [rationalizeComplexDefault, observeRationalizeComplexCalls,
          RationalizeComplexObservationInvariant, bind, EStateM.bind, h, h2]
      | ok im after2 =>
        cases h3 : ops.construct re im after2 <;>
          simp [rationalizeComplexDefault, observeRationalizeComplexCalls,
            RationalizeComplexObservationInvariant, bind, EStateM.bind, h, h2, h3]

end JuliaLean.Proofs.base.rational.Models2Group10


namespace JuliaLean.Proofs.base.rational.Models2Group10
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

theorem rationalIntegerScalarEffects_proven : RationalIntegerScalarEffects := by
  intro Error World S Y Product Numerator R ops operation x y initial
  cases h : ops.checkedMul x.den y initial with
  | error error after =>
    simp [rationalIntegerScalar, observeRationalIntegerScalar,
      observeRationalIntegerScalarStep, RationalIntegerScalarInvariant, bind, EStateM.bind, h]
  | ok product after =>
    cases h2 : ops.combine operation x.num product after with
    | error error after2 =>
      simp [rationalIntegerScalar, observeRationalIntegerScalar,
        observeRationalIntegerScalarStep, RationalIntegerScalarInvariant, bind, EStateM.bind, h, h2]
    | ok numerator after2 =>
      cases h3 : ops.unsafeRational numerator x.den after2 <;>
        simp [rationalIntegerScalar, observeRationalIntegerScalar,
          observeRationalIntegerScalarStep, RationalIntegerScalarInvariant,
          bind, EStateM.bind, h, h2, h3]

theorem integerRationalCheckedEffects_proven : IntegerRationalCheckedEffects := by
  intro Error World X Y Product Num R ops operator y x initial
  cases h : ops.checkedMultiply x.den y initial with
  | error error after =>
    cases operator <;>
      simp [addIntegerRationalChecked, subtractIntegerRationalChecked,
        observeIntegerRationalChecked, observeIntegerRationalOperationStep,
        IntegerRationalOperationProvenance, bind, EStateM.bind, h]
  | ok product after =>
    cases h2 : ops.checkedCombine operator product x.num after with
    | error error after2 =>
      cases operator <;>
        simp [addIntegerRationalChecked, subtractIntegerRationalChecked,
          observeIntegerRationalChecked, observeIntegerRationalOperationStep,
          IntegerRationalOperationProvenance, bind, EStateM.bind, h, h2]
    | ok numerator after2 =>
      cases h3 : ops.unsafeRational numerator x.den after2 <;> cases operator <;>
        simp [addIntegerRationalChecked, subtractIntegerRationalChecked,
          observeIntegerRationalChecked, observeIntegerRationalOperationStep,
          IntegerRationalOperationProvenance, bind, EStateM.bind, h, h2, h3]

theorem integerRationalRemainderEffects_proven : IntegerRationalRemainderEffects := by
  intro Error World X Y Product Num R ops operator y x initial
  cases h : ops.checkedMultiply x.den y initial with
  | error error after =>
    cases operator <;>
      simp [remIntegerRational, modIntegerRational,
        observeIntegerRationalRemainder, observeIntegerRationalOperationStep,
        IntegerRationalOperationProvenance, bind, EStateM.bind, h]
  | ok product after =>
    cases h2 : ops.remainder operator product x.num after with
    | error error after2 =>
      cases operator <;>
        simp [remIntegerRational, modIntegerRational,
          observeIntegerRationalRemainder, observeIntegerRationalOperationStep,
          IntegerRationalOperationProvenance, bind, EStateM.bind, h, h2]
    | ok numerator after2 =>
      cases h3 : ops.rational numerator x.den after2 <;> cases operator <;>
        simp [remIntegerRational, modIntegerRational,
          observeIntegerRationalRemainder, observeIntegerRationalOperationStep,
          IntegerRationalOperationProvenance, bind, EStateM.bind, h, h2, h3]

end JuliaLean.Proofs.base.rational.Models2Group10
