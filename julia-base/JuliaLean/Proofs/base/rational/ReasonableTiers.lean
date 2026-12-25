import JuliaLean.Proofs.base.rational.ConversionEffectsProofs
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.rational

open JuliaLean.base.rational JuliaLean.Reasonable

abbrev ReasonableRat {t : IntTy} (x : Rat t) : Prop :=
  ReasonableJInt x.num ∧ ReasonableJInt x.den

namespace Models1Group20

open JuliaLean.base.rational.Models1Group20
open JuliaLean.base.complex (Complex)

abbrev ReasonableComplex {T : Type} (reasonable : T → Prop) (x : Complex T) : Prop :=
  reasonable x.re ∧ reasonable x.im

def ComplexIntegerDivisionCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (x : Complex (JInt t)) (y : Complex (JInt s)),
    ReasonableComplex ReasonableJInt x → ReasonableComplex ReasonableJInt y →
    let p := ((t.promote t).promote s).promote s
    let converted := Fits p x.re.val ∧ Fits p x.im.val ∧ Fits p y.re.val ∧ Fits p y.im.val
    let zeroDivisor := y.re.val = 0 ∧ y.im.val = 0
    let safe := ComplexQuotientFits p x.re.val x.im.val y.re.val y.im.val
    let run := complexIntegerQuotient x y
    (¬converted → ∃ msg, run = .error (.inexactError msg)) ∧
    (converted → zeroDivisor → run = .error .divideError) ∧
    (converted → ¬zeroDivisor → safe →
      ∃ q, run = .ok q ∧
        RepresentsFinite q.re (x.re.val * y.re.val + x.im.val * y.im.val)
          (y.re.val ^ 2 + y.im.val ^ 2) ∧
        RepresentsFinite q.im (x.im.val * y.re.val - x.re.val * y.im.val)
          (y.re.val ^ 2 + y.im.val ^ 2)) ∧
    (converted → ¬zeroDivisor → ¬safe → ∃ msg, run = .error (.overflowError msg))

theorem ComplexIntegerDivisionCorrectReasonable_weaken :
    ComplexIntegerDivisionCorrect → ComplexIntegerDivisionCorrectReasonable :=
  fun h t s x y _ _ => h t s x y

def IntegerComplexDivisionCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (x : JInt t) (y : Complex (JInt s)),
    ReasonableJInt x → ReasonableComplex ReasonableJInt y →
    let p := ((t.promote t).promote s).promote s
    let converted := Fits p x.val ∧ Fits p y.re.val ∧ Fits p y.im.val
    let zeroDivisor := y.re.val = 0 ∧ y.im.val = 0
    let safe := ComplexQuotientFits p x.val 0 y.re.val y.im.val
    let run := integerComplexQuotient x y
    (¬converted → ∃ msg, run = .error (.inexactError msg)) ∧
    (converted → zeroDivisor → run = .error .divideError) ∧
    (converted → ¬zeroDivisor → safe →
      ∃ q, run = .ok q ∧
        RepresentsFinite q.re (x.val * y.re.val) (y.re.val ^ 2 + y.im.val ^ 2) ∧
        RepresentsFinite q.im (-(x.val * y.im.val)) (y.re.val ^ 2 + y.im.val ^ 2)) ∧
    (converted → ¬zeroDivisor → ¬safe → ∃ msg, run = .error (.overflowError msg))

theorem IntegerComplexDivisionCorrectReasonable_weaken :
    IntegerComplexDivisionCorrect → IntegerComplexDivisionCorrectReasonable :=
  fun h t s x y _ _ => h t s x y

def ComplexIntegerScalarDivisionCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (x : Complex (JInt t)) (y : JInt s),
    ReasonableComplex ReasonableJInt x → ReasonableJInt y →
    let p := t.promote s
    let run := complexIntegerScalarQuotient x y
    ComplexScalarComponentErrors p x.re.val y.val run ∧
    (ComplexScalarComponentReady p x.re.val y.val →
      ComplexScalarComponentErrors p x.im.val y.val run) ∧
    (ComplexScalarComponentReady p x.re.val y.val →
      ComplexScalarComponentReady p x.im.val y.val →
      ∃ q, run = .ok q ∧
        ComplexScalarFractionValue q.re x.re.val y.val ∧
        ComplexScalarFractionValue q.im x.im.val y.val)

theorem ComplexIntegerScalarDivisionCorrectReasonable_weaken :
    ComplexIntegerScalarDivisionCorrect → ComplexIntegerScalarDivisionCorrectReasonable :=
  fun h t s x y _ _ => h t s x y

def RationalComplexDivisionCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : Complex (Rat s)),
    Normalized x → Normalized y.re → Normalized y.im →
    ReasonableRat x → ReasonableComplex ReasonableRat y →
    let run := rationalComplexQuotient x y
    let fits := ComplexRationalDivisionStagesFit x y
    (fits → ∃ q, run = .ok q ∧ ComplexRationalQuotientValue x y q) ∧
    (¬ fits → ComplexRationalDivisionError run) ∧
    (∀ q, run = .ok q → ComplexRationalQuotientValue x y q) ∧
    (((y.re.den.val ≠ 0 ∧ y.im.den.val ≠ 0 ∧
        ¬ ComplexRationalFits s (-y.im.num.val)) ∨
      ¬ ComplexRationalMagnitudeFits s
        (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)) →
      ∃ message, run = .error (.overflowError message))

theorem RationalComplexDivisionCorrectReasonable_weaken :
    RationalComplexDivisionCorrect → RationalComplexDivisionCorrectReasonable :=
  fun h t s x y hx hre him _ _ => h t s x y hx hre him

def RationalRemIntegerNativeCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : JInt s), Normalized x → ReasonableRat x →
    ReasonableJInt y → RationalIntegerRemainderOutcome false x y (rationalRemIntegerNative x y)

theorem RationalRemIntegerNativeCorrectReasonable_weaken :
    RationalRemIntegerNativeCorrect → RationalRemIntegerNativeCorrectReasonable :=
  fun h t s x y hx _ _ => h t s x y hx

def RationalModIntegerNativeCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : JInt s), Normalized x → ReasonableRat x →
    ReasonableJInt y → RationalIntegerRemainderOutcome true x y (rationalModIntegerNative x y)

theorem RationalModIntegerNativeCorrectReasonable_weaken :
    RationalModIntegerNativeCorrect → RationalModIntegerNativeCorrectReasonable :=
  fun h t s x y hx _ _ => h t s x y hx

def IntegerRemRationalNativeCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (y : JInt s) (x : Rat t), Normalized x → ReasonableJInt y →
    ReasonableRat x → IntegerRationalRemainderOutcome false y x (integerRemRationalNative y x)

theorem IntegerRemRationalNativeCorrectReasonable_weaken :
    IntegerRemRationalNativeCorrect → IntegerRemRationalNativeCorrectReasonable :=
  fun h t s y x hx _ _ => h t s y x hx

def IntegerModRationalNativeCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (y : JInt s) (x : Rat t), Normalized x → ReasonableJInt y →
    ReasonableRat x → IntegerRationalRemainderOutcome true y x (integerModRationalNative y x)

theorem IntegerModRationalNativeCorrectReasonable_weaken :
    IntegerModRationalNativeCorrect → IntegerModRationalNativeCorrectReasonable :=
  fun h t s y x hx _ _ => h t s y x hx

def NativeRationalGcdxCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : Rat s), Normalized x → Normalized y →
    ReasonableRat x → ReasonableRat y → NativeRationalGcdxOutcome x y (gcdxRationalNative x y)

theorem NativeRationalGcdxCorrectReasonable_weaken :
    NativeRationalGcdxCorrect → NativeRationalGcdxCorrectReasonable :=
  fun h t s x y hx hy _ _ => h t s x y hx hy

def NativeGcdxIdivCorrectReasonable : Prop :=
  ∀ (t p : IntTy) (x : Rat t) (c : Rat p), Normalized x → Normalized c →
    ReasonableRat x → ReasonableRat c → NativeGcdxIdivOutcome x c (gcdxIdivNative x c)

theorem NativeGcdxIdivCorrectReasonable_weaken :
    NativeGcdxIdivCorrect → NativeGcdxIdivCorrectReasonable :=
  fun h t p x c hx hc _ _ => h t p x c hx hc

end Models1Group20

namespace Models2Group10

open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.rational.Models2Group10

def RationalSameNativeReasonable : Prop :=
  ∀ (target : IntTy) (num den : JInt target), ReasonableJInt num → ReasonableJInt den →
    let ops : RationalSameOps (Except ArrayError) (JInt target) (Rat target) :=
      { constructTyped := fun n d => liftJulia (rationalSameBitsSource n d) }
    NativeRationalCanonicalOutcome target num.val den.val (rationalSameInteger ops num den)

theorem RationalSameNativeReasonable_weaken : RationalSameNative → RationalSameNativeReasonable :=
  fun h target num den _ _ => h target num den

def DivgcdNativeReductionReasonable : Prop :=
  ∀ (tx ty : IntTy) (x : JInt tx) (y : JInt ty), ReasonableJInt x → ReasonableJInt y →
    match divgcd (nativeDivgcdOps tx ty) x y with
    | .ok result =>
        (x.val ≠ 0 ∨ y.val ≠ 0) ∧
        Nat.gcd result.1.val.natAbs result.2.val.natAbs = 1 ∧
        Int.sign result.1.val = Int.sign x.val ∧
        Int.sign result.2.val = Int.sign y.val ∧
        result.1.val * y.val = x.val * result.2.val ∧
        result.1.val.natAbs ≤ x.val.natAbs ∧
        result.2.val.natAbs ≤ y.val.natAbs
    | .error error =>
        x.val = 0 ∧ y.val = 0 ∧ error = .julia .divideError

theorem DivgcdNativeReductionReasonable_weaken :
    DivgcdNativeReduction → DivgcdNativeReductionReasonable :=
  fun h tx ty x y _ _ => h tx ty x y

end Models2Group10
end JuliaLean.Proofs.base.rational
