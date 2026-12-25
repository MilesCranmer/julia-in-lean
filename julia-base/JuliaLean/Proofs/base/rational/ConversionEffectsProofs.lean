import JuliaLean.Proofs.base.rational.MethodContracts

namespace JuliaLean.Proofs.base.rational.Models2Group10
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray.Models1Group1

theorem exactIntegersEffects_proven : ExactIntegersEffects := by
  constructor
  · intro World A B R ops num den initial after error h
    exact h
  · intro World A B R ops num den initial
    dsimp [exactDivideIntegers, observeRationalCall]
    cases ops.rational num den initial <;> exact ⟨rfl, rfl⟩

theorem integerFromRationalNative_proven : IntegerFromRationalNative := by
  intro t s x
  have oneVal : (JInt.lit .i64 1).val = 1 := by decide
  by_cases hd : x.den.val = 1 <;>
    by_cases hf : t.min ≤ x.num.val ∧ x.num.val ≤ t.max <;>
      simp [integerFromRational, nativeIntegerFromRationalOps,
        isIntegerRatSource, JuliaLean.Proofs.base.int.eq_eq, oneVal,
        JuliaLean.base.int.convert, JInt.convert,
        JuliaLean.base.abstractarray.liftJulia, assertType, inexactErrorCore,
        bind, Except.bind, pure, Except.pure, Except.mapError, hd, hf]

theorem rationalTypedFloatEffects_proven : RationalTypedFloatEffects := by
  constructor
  · intro World Target Source S Promoted Converted Quotient F NotF ops target source x initial after error h
    simp [typedFloatRational, bind, EStateM.bind, h]
  · intro World Target Source S Promoted Converted Quotient F NotF ops target source x initial
    cases h1 : ops.promoteType target source initial with
    | error error after1 =>
      simp +decide [typedFloatRational, observeRationalTypedFloatCalls, recordRationalTypedFloatCall,
        RationalTypedFloatOrder, RationalTypedFloatArguments, RationalTypedFloatCompleted,
        assertType, bind, EStateM.bind, pure, EStateM.pure,
        throw, throwThe, MonadExceptOf.throw, EStateM.throw, List.count_cons, h1]
      refine ⟨?_, ?_, ?_⟩ <;> (intro before after htrace; replace htrace := htrace.symm; rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp_all +decide)
    | ok promoted after1 =>
      cases h2 : ops.convertPromoted promoted x.num after1 with
      | error error after2 =>
        simp +decide [typedFloatRational, observeRationalTypedFloatCalls, recordRationalTypedFloatCall,
          RationalTypedFloatOrder, RationalTypedFloatArguments, RationalTypedFloatCompleted,
          assertType, bind, EStateM.bind, pure, EStateM.pure,
          throw, throwThe, MonadExceptOf.throw, EStateM.throw, List.count_cons, h1, h2]
        refine ⟨?_, ?_, ?_⟩ <;> (intro before after htrace; replace htrace := htrace.symm; rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp_all +decide)
      | ok numerator after2 =>
        cases h3 : ops.convertPromoted promoted x.den after2 with
        | error error after3 =>
          simp +decide [typedFloatRational, observeRationalTypedFloatCalls, recordRationalTypedFloatCall,
            RationalTypedFloatOrder, RationalTypedFloatArguments, RationalTypedFloatCompleted,
            assertType, bind, EStateM.bind, pure, EStateM.pure,
            throw, throwThe, MonadExceptOf.throw, EStateM.throw, List.count_cons, h1, h2, h3]
          refine ⟨?_, ?_, ?_⟩ <;> (intro before after htrace; replace htrace := htrace.symm; rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp_all +decide)
        | ok denominator after3 =>
          cases h4 : ops.divide numerator denominator after3 with
          | error error after4 =>
            simp +decide [typedFloatRational, observeRationalTypedFloatCalls, recordRationalTypedFloatCall,
              RationalTypedFloatOrder, RationalTypedFloatArguments, RationalTypedFloatCompleted,
              assertType, bind, EStateM.bind, pure, EStateM.pure,
              throw, throwThe, MonadExceptOf.throw, EStateM.throw, List.count_cons, h1, h2, h3, h4]
            refine ⟨?_, ?_, ?_⟩ <;> (intro before after htrace; replace htrace := htrace.symm; rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp_all +decide)
          | ok quotient after4 =>
            cases h5 : ops.convertTarget target quotient after4 with
            | error error after5 =>
              simp +decide [typedFloatRational, observeRationalTypedFloatCalls, recordRationalTypedFloatCall,
                RationalTypedFloatOrder, RationalTypedFloatArguments, RationalTypedFloatCompleted,
                assertType, bind, EStateM.bind, pure, EStateM.pure,
                throw, throwThe, MonadExceptOf.throw, EStateM.throw, List.count_cons, h1, h2, h3, h4, h5]
              refine ⟨?_, ?_, ?_⟩ <;> (intro before after htrace; replace htrace := htrace.symm; rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp_all +decide)
            | ok result after5 =>
              cases result <;> simp +decide [typedFloatRational, observeRationalTypedFloatCalls, recordRationalTypedFloatCall,
                RationalTypedFloatOrder, RationalTypedFloatArguments, RationalTypedFloatCompleted,
                assertType, bind, EStateM.bind, pure, EStateM.pure,
                throw, throwThe, MonadExceptOf.throw, EStateM.throw, List.count_cons, h1, h2, h3, h4, h5] <;>
              (refine ⟨?_, ?_, ?_⟩ <;> (intro before after htrace; replace htrace := htrace.symm; rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp_all +decide))

theorem checkedDenEffects_proven : CheckedDenEffects := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro World T Neg NotBool R ops num den initial after error h
    simp [checkedDenTyped, bind, EStateM.bind, h]
  · intro World T Neg NotBool R ops num den initial after invalid h
    simp [checkedDenTyped, assertType, bind, EStateM.bind, h,
      throw, throwThe, MonadExceptOf.throw, EStateM.throw]
  · intro World T Neg NotBool R ops num den initial afterSign afterNegation error h1 h2
    simp [checkedDenTyped, assertType, bind, EStateM.bind, pure, EStateM.pure, h1, h2]
  · intro World T Neg NotBool R ops num den negativeDen initial afterSign afterDen afterNum error h1 h2 h3
    simp [checkedDenTyped, assertType, bind, EStateM.bind, pure, EStateM.pure, h1, h2, h3]
  · intro World T Neg NotBool R ops num den initial afterSign afterConstruct error h1 h2
    simp [checkedDenTyped, assertType, bind, EStateM.bind, pure, EStateM.pure, h1, h2]
  · intro World T Neg NotBool R ops num den negativeNum negativeDen initial afterSign afterDen afterNum afterConstruct error h1 h2 h3 h4
    simp [checkedDenTyped, assertType, bind, EStateM.bind, pure, EStateM.pure, h1, h2, h3, h4]
  · intro World T Neg NotBool R ops num den initial
    cases h1 : ops.signbit den initial with
    | error error after1 =>
      simp +decide [checkedDenTyped, observeCheckedDenCalls, CheckedDenTraceInvariant,
        bind, EStateM.bind, h1]
      intro before after htrace; replace htrace := htrace.symm
      rcases before with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all +decide
    | ok sign after1 =>
      cases sign with
      | rejected bad =>
        simp +decide [checkedDenTyped, observeCheckedDenCalls, CheckedDenTraceInvariant,
          assertType, bind, EStateM.bind, h1,
          throw, throwThe, MonadExceptOf.throw, EStateM.throw]
        intro before after htrace; replace htrace := htrace.symm
        rcases before with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all +decide
      | accepted b =>
        cases b with
        | false =>
          cases h2 : ops.unsafeOriginal num den after1 <;>
            simp +decide [checkedDenTyped, observeCheckedDenCalls, CheckedDenTraceInvariant,
              assertType, bind, EStateM.bind, pure, EStateM.pure, h1, h2] <;>
            (intro before after htrace; replace htrace := htrace.symm;
             rcases before with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all +decide)
        | true =>
          cases h2 : ops.checkedNeg den after1 with
          | error error after2 =>
            simp +decide [checkedDenTyped, observeCheckedDenCalls, CheckedDenTraceInvariant,
              assertType, bind, EStateM.bind, pure, EStateM.pure, h1, h2]
            intro before after htrace; replace htrace := htrace.symm
            rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp_all +decide
          | ok negDen after2 =>
            cases h3 : ops.checkedNeg num after2 with
            | error error after3 =>
              simp +decide [checkedDenTyped, observeCheckedDenCalls, CheckedDenTraceInvariant,
                assertType, bind, EStateM.bind, pure, EStateM.pure, h1, h2, h3]
              intro before after htrace; replace htrace := htrace.symm
              rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all +decide
            | ok negNum after3 =>
              cases h4 : ops.unsafeNegated negNum negDen after3 <;>
                simp +decide [checkedDenTyped, observeCheckedDenCalls, CheckedDenTraceInvariant,
                  assertType, bind, EStateM.bind, pure, EStateM.pure, h1, h2, h3, h4] <;>
                (intro before after htrace; replace htrace := htrace.symm;
                 rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all +decide)
  · intro World T R ops num den initial
    dsimp [checkedDenSame, observeCheckedDenSameCall]
    cases ops.checkedTyped num den initial <;> exact ⟨rfl, rfl, rfl⟩

theorem arrayExactDivisionEffects_proven : ArrayExactDivisionEffects := by
  refine ⟨?_, ?_, ?_⟩
  · intro World A Y B R ops array scalar initial after error h
    simp [exactDivideArray, bind, EStateM.bind, h]
  · intro World A Y B R ops array scalar broadcastValue initial afterPreparation afterMaterialization error h1 h2
    simp [exactDivideArray, bind, EStateM.bind, h1, h2]
  · intro World A Y B R ops array scalar initial
    cases h1 : ops.broadcasted .exactDivision array scalar initial with
    | error error after1 =>
      simp [exactDivideArray, observeArrayExactDivisionCalls, ArrayExactDivisionObservationInvariant,
        bind, EStateM.bind, h1]
    | ok prepared after1 =>
      cases h2 : ops.materialize prepared after1 <;>
        simp [exactDivideArray, observeArrayExactDivisionCalls, ArrayExactDivisionObservationInvariant,
          bind, EStateM.bind, h1, h2]

theorem rationalConversionEffects_proven : RationalConversionEffects := by
  constructor
  · intro Error World Target Source Converted R ops target x initial after error h
    simp [convertRationalValue, bind, EStateM.bind, h]
  · intro Error World Target Source Converted R ops target x initial
    cases h1 : ops.convert target x.num initial with
    | error error after1 =>
      simp +decide [convertRationalValue, observeRationalConvertOps, recordTypedConstructorCall,
        RationalConversionTrace, bind, EStateM.bind, h1]
      intro before after htrace; replace htrace := htrace.symm
      rcases before with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all +decide
    | ok num after1 =>
      cases h2 : ops.convert target x.den after1 with
      | error error after2 =>
        simp +decide [convertRationalValue, observeRationalConvertOps, recordTypedConstructorCall,
          RationalConversionTrace, bind, EStateM.bind, h1, h2]
        intro before after htrace; replace htrace := htrace.symm
        rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp_all +decide
      | ok den after2 =>
        cases h3 : ops.store target num den after2 <;>
          simp +decide [convertRationalValue, observeRationalConvertOps, recordTypedConstructorCall,
            RationalConversionTrace, bind, EStateM.bind, h1, h2, h3] <;>
          (intro before after htrace; replace htrace := htrace.symm;
           rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all +decide)

theorem typedIntegerRationalEffects_proven : TypedIntegerRationalEffects := by
  constructor
  · intro Error World Target Input Num One Den R ops target x initial after error h
    simp [rationalFromIntegerAs, bind, EStateM.bind, h]
  · intro Error World Target Input Num One Den R ops target x initial
    cases h1 : ops.constructInput target x initial with
    | error error after1 =>
      simp +decide [rationalFromIntegerAs, observeTypedIntegerRationalOps, recordTypedConstructorCall,
        TypedIntegerRationalTrace, bind, EStateM.bind, h1]
      refine ⟨?_, ?_, ?_⟩ <;> (intro before after htrace; replace htrace := htrace.symm; rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all +decide)
    | ok num after1 =>
      cases h2 : ops.one x after1 with
      | error error after2 =>
        simp +decide [rationalFromIntegerAs, observeTypedIntegerRationalOps, recordTypedConstructorCall,
          TypedIntegerRationalTrace, bind, EStateM.bind, h1, h2]
        refine ⟨?_, ?_, ?_⟩ <;> (intro before after htrace; replace htrace := htrace.symm; rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all +decide)
      | ok oneVal after2 =>
        cases h3 : ops.constructOne target oneVal after2 with
        | error error after3 =>
          simp +decide [rationalFromIntegerAs, observeTypedIntegerRationalOps, recordTypedConstructorCall,
            TypedIntegerRationalTrace, bind, EStateM.bind, h1, h2, h3]
          refine ⟨?_, ?_, ?_⟩ <;> (intro before after htrace; replace htrace := htrace.symm; rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all +decide)
        | ok den after3 =>
          cases h4 : ops.store target num den after3 <;>
            simp +decide [rationalFromIntegerAs, observeTypedIntegerRationalOps, recordTypedConstructorCall,
              TypedIntegerRationalTrace, bind, EStateM.bind, h1, h2, h3, h4] <;>
            (refine ⟨?_, ?_, ?_⟩ <;> (intro before after htrace; replace htrace := htrace.symm; rcases before with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp_all +decide))

theorem integerFromRationalEffects_proven : IntegerFromRationalEffects := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro World Target S T NotBool NotT ops target x initial after error h
    simp [integerFromRational, bind, EStateM.bind, h]
  · intro World Target S T NotBool NotT ops target x initial after bad h
    simp [integerFromRational, assertType, bind, EStateM.bind, h,
      throw, throwThe, MonadExceptOf.throw, EStateM.throw]
  · intro World Target S T NotBool NotT ops target x initial afterPred afterConv bad h1 h2
    simp [integerFromRational, assertType, bind, EStateM.bind, pure, EStateM.pure, h1, h2,
      throw, throwThe, MonadExceptOf.throw, EStateM.throw]
  · intro World Target S T NotBool NotT ops target x initial
    cases h1 : ops.isInteger x initial with
    | error error after1 =>
      simp +decide [integerFromRational, observeIntegerFromRationalCalls, recordIntegerFromRationalCall,
        IntegerFromRationalObservationInvariant, bind, EStateM.bind, h1]
      intro before event after htrace hne; replace htrace := htrace.symm
      rcases before with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all +decide
    | ok pred after1 =>
      cases pred with
      | rejected bad =>
        simp +decide [integerFromRational, observeIntegerFromRationalCalls, recordIntegerFromRationalCall,
          IntegerFromRationalObservationInvariant, assertType, bind, EStateM.bind, h1,
          throw, throwThe, MonadExceptOf.throw, EStateM.throw]
        intro before event after htrace hne; replace htrace := htrace.symm
        rcases before with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all +decide
      | accepted b =>
        cases b with
        | false =>
          cases h2 : ops.nameof target after1 <;>
            simp +decide [integerFromRational, observeIntegerFromRationalCalls, recordIntegerFromRationalCall,
              IntegerFromRationalObservationInvariant, assertType, bind, EStateM.bind, pure, EStateM.pure,
              throw, throwThe, MonadExceptOf.throw, EStateM.throw, h1, h2] <;>
            (intro before event after htrace hne; replace htrace := htrace.symm;
             rcases before with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all +decide)
        | true =>
          cases h2 : ops.convert target x.num after1 with
          | error error after2 =>
            simp +decide [integerFromRational, observeIntegerFromRationalCalls, recordIntegerFromRationalCall,
              IntegerFromRationalObservationInvariant, assertType, bind, EStateM.bind, pure, EStateM.pure, h1, h2]
            intro before event after htrace hne; replace htrace := htrace.symm
            rcases before with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all +decide
          | ok conv after2 =>
            cases conv <;>
              simp +decide [integerFromRational, observeIntegerFromRationalCalls, recordIntegerFromRationalCall,
                IntegerFromRationalObservationInvariant, assertType, bind, EStateM.bind, pure, EStateM.pure,
                throw, throwThe, MonadExceptOf.throw, EStateM.throw, h1, h2] <;>
              (intro before event after htrace hne; replace htrace := htrace.symm;
               rcases before with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all +decide)

end JuliaLean.Proofs.base.rational.Models2Group10
