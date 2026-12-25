import JuliaLean.base.irrationals
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.math
namespace JuliaLean.Proofs.base.irrationals
open JuliaLean JuliaLean.base.mpfr JuliaLean.base.float
open JuliaLean.base.irrationals hiding Context Clong BigFloat M

 def BinaryConversionFailure : Prop :=
  ∀ {A B : Type} (floatA : A → Jl (FV .f64)) (floatB : B → Jl (FV .f64))
    (op : FV .f64 → FV .f64 → Jl (FV .f64)) x y error,
    floatA x = .error error → binary floatA floatB op x y = .error error

theorem binaryConversionFailure_proven : BinaryConversionFailure := by
  unfold BinaryConversionFailure
  intros
  simp_all [binary, binaryM, bind, Except.bind]

def GeneratedConstantPrecisionTypeFailure : Prop :=
  ∀ {sym : String} (primitive : Context → Clong → Mode → PrimitiveResult)
    (x : Irrational sym) (mode : Option Mode) (actual : String) (state : Context),
    bigFloatConstantGenerated primitive x mode (some (.nonInteger actual)) state =
      .error (.typeError "precision" "Integer" actual) state

theorem generatedConstantPrecisionTypeFailure_proven : GeneratedConstantPrecisionTypeFailure := by
  unfold GeneratedConstantPrecisionTypeFailure
  intros
  rfl

def GeneratedExpressionPrecisionTypeFailure : Prop :=
  ∀ {A : Type} (action : M A) (actual : String) (state : Context),
    bigFloatExpressionGenerated action (some (.nonInteger actual)) state =
      .error (.julia (.methodError "setprecision")) state

theorem generatedExpressionPrecisionTypeFailure_proven : GeneratedExpressionPrecisionTypeFailure := by
  unfold GeneratedExpressionPrecisionTypeFailure
  intros
  rfl

def CachedFloatValues : Prop :=
  ∀ {sym : String} (action : M BigFloat) (before after : Context) (value : BigFloat),
    action.run before = (.ok value, after) →
    ∀ cached final,
    (cacheIrrationalFloatValues action).run before = (.ok cached, final) →
    ∀ x : Irrational sym,
      float64Generated cached x = toFloat64 value (roundingRaw after) ∧
      float32Generated cached x = toFloat32 value (roundingRaw after)

theorem cachedFloatValues_proven : CachedFloatValues := by
  intro sym action before after value h cached final hc x
  simp [cacheIrrationalFloatValues, bind, pure, readContext, h] at hc
  obtain ⟨rfl, rfl⟩ := hc
  exact ⟨rfl, rfl⟩

def SourceBinaryConversionOrder : Prop :=
  ∀ {A B : Type} (operation : BinaryOperation)
    (floatA : A → BinaryM (FV .f64)) (floatB : B → BinaryM (FV .f64)) x y error,
    (floatA x = some (.error error) →
      binarySource operation floatA floatB x y = some (.error error)) ∧
    (floatA x = none → binarySource operation floatA floatB x y = none) ∧
    (∀ value, floatA x = some (.ok value) →
      (floatB y = some (.error error) →
        binarySource operation floatA floatB x y = some (.error error)) ∧
      (floatB y = none → binarySource operation floatA floatB x y = none))

theorem sourceBinaryConversionOrder_proven : SourceBinaryConversionOrder := by
  intro A B operation floatA floatB x y error
  constructor
  · intro h
    simp [binarySource, binaryM, h, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk]
  constructor
  · intro h
    simp [binarySource, binaryM, h, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk]
  intro value ha
  constructor <;> intro hb <;>
    simp [binarySource, binaryM, ha, hb, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk]

def SourceBinaryPowerOne : Prop :=
  ∀ {A B : Type} (floatA : A → BinaryM (FV .f64))
    (floatB : B → BinaryM (FV .f64)) x y exponent,
    floatA x = some (.ok (one_float .f64)) →
    floatB y = some (.ok exponent) →
    binarySource .pow floatA floatB x y = some (.ok (one_float .f64))

theorem sourceBinaryPowerOne_proven : SourceBinaryPowerOne := by
  intro A B floatA floatB x y exponent ha hb
  have hbits : JuliaLean.MathFuncs.bitsOf
      (JuliaLean.MathCov.FP.to64 (one_float .f64)) = 0x3ff0000000000000 := by decide
  have hpow : JuliaLean.base.special.pow.powFF64 (one_float .f64) exponent =
      some (.ok (one_float .f64)) := by
    unfold JuliaLean.base.special.pow.powFF64
    dsimp only [Id.run]
    rw [hbits]
    rfl
  simp [binarySource, binaryM, ha, hb, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
    fixedBinaryOperation, hpow]
  rfl

def SourceBinaryFiniteAddZero : Prop :=
  ∀ (machine : JuliaLean.Bindings.base.math.Machine)
    {A B : Type} (floatA : A → BinaryM (FV .f64))
    (floatB : B → BinaryM (FV .f64)) x y value,
    floatA x = some (.ok value) →
    floatB y = some (.ok (zero_float .f64)) →
    value.isfinite = true →
    ∃ result, binarySource .add floatA floatB x y = some (.ok result) ∧
      result.key = value.key

theorem sourceBinaryFiniteAddZero_proven : SourceBinaryFiniteAddZero := by
  intro machine A B floatA floatB x y value ha hb hf
  refine ⟨add_float value (zero_float .f64), ?_, ?_⟩
  · simp [binarySource, binaryM, ha, hb, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.mk, fixedBinaryOperation]
  · apply JuliaLean.Proofs.base.math.fastAdditionFiniteZero_proven machine .f64 value
    change isfinite_IEEEFloat value = true
    rw [JuliaLean.Proofs.base.float.isfinite_IEEEFloat_eq]
    exact hf

open JuliaLean.Registry

def entries : List Entry := [
  { id := "irrationals-source-binary-conversion-order", juliaFile := "base/irrationals.jl"
    juliaFns := ["+", "-", "*", "/", "^"]
    statement := "Binary irrational arithmetic preserves the first conversion failure or divergence; after a successful first conversion it preserves the second conversion failure or divergence before any fixed Float64 arithmetic."
    source := "base/irrationals.jl:217", status := .proven
    prop := ``SourceBinaryConversionOrder, thm := some ``sourceBinaryConversionOrder_proven },
  { id := "irrationals-source-binary-power-one", juliaFile := "base/irrationals.jl"
    juliaFns := ["^"]
    statement := "After conversion, a base equal to positive one raised to any Float64 exponent returns positive one, including NaN and infinite exponents."
    source := "base/irrationals.jl:217; base/special/pow.jl:7-30", status := .proven
    prop := ``SourceBinaryPowerOne, thm := some ``sourceBinaryPowerOne_proven },
  { id := "irrationals-source-binary-add-zero", juliaFile := "base/irrationals.jl"
    juliaFns := ["+"]
    statement := "After successful conversions, adding positive zero to any finite converted left operand preserves its numerical value in every runtime machine."
    source := "base/irrationals.jl:217; base/float.jl:487", status := .proven
    prop := ``SourceBinaryFiniteAddZero, thm := some ``sourceBinaryFiniteAddZero_proven },
  { id := "irrationals-binary-conversion-failure", juliaFile := "base/irrationals.jl"
    juliaFns := ["+", "-", "*", "/", "^"]
    statement := "Binary irrational arithmetic propagates the first Float64 conversion failure before evaluating the second operand."
    source := "base/irrationals.jl:217", status := .proven
    prop := ``BinaryConversionFailure, thm := some ``binaryConversionFailure_proven },
  { id := "irrationals-generated-constant-precision-type", juliaFile := "base/irrationals.jl"
    juliaFns := ["BigFloat(::Irrational)"]
    statement := "Generated MPFR constant constructors reject non-Integer precision keywords before allocating or calling the constant primitive."
    source := "base/irrationals.jl:274-279", status := .proven
    prop := ``GeneratedConstantPrecisionTypeFailure, thm := some ``generatedConstantPrecisionTypeFailure_proven },
  { id := "irrationals-generated-expression-precision-type", juliaFile := "base/irrationals.jl"
    juliaFns := ["BigFloat(::Irrational)"]
    statement := "Generated expression constructors report the setprecision MethodError for a non-Integer precision argument."
    source := "base/irrationals.jl:281-285", status := .proven
    prop := ``GeneratedExpressionPrecisionTypeFailure, thm := some ``generatedExpressionPrecisionTypeFailure_proven },
  { id := "irrationals-cached-float-values", juliaFile := "base/irrationals.jl"
    juliaFns := ["Float64(::Irrational)", "Float32(::Irrational)"]
    statement := "Generated Float64 and Float32 methods retain the conversions computed when the irrational constant cache is initialized."
    source := "base/irrationals.jl:290-292", status := .proven
    prop := ``CachedFloatValues, thm := some ``cachedFloatValues_proven }
]

end JuliaLean.Proofs.base.irrationals
