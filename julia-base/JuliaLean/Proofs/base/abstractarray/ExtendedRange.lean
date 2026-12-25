import JuliaLean.base.abstractarray
import JuliaLean.base.number
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.abstractarray.ExtendedRange

open JuliaLean JuliaLean.base.abstractarray JuliaLean.base.abstractarray.Models1Group1
open JuliaLean.Reasonable

private abbrev FloatRange := JuliaLean.base.range.StepRangeLen Float Float Float Nat
private abbrev AbstractFloatRange :=
  JuliaLean.base.range.StepRangeLen (Sum Float Unit) Float Float Nat

/-- Source specialization with plain Float64 reference/step and native positive
length. `convert(AbstractFloat, x::Float64)` is the Number identity (number.jl:6).
The generic constructor in range.jl:1387-1388 then calls the outer constructor at
548-549, which infers Float64 from `typeof(ref + zero(step))`. -/
private def constructFloatRange (r : FloatRange) : Result FloatRange :=
  if 1 ≤ r.offset ∧ r.offset ≤ max 1 r.len then
    .ok ⟨JuliaLean.base.number.convertSame r.ref,
      JuliaLean.base.number.convertSame r.step, r.len, r.offset⟩
  else .error (.julia (.argumentError "invalid StepRangeLen offset"))

/-- The range conversion in range.jl:288 tests `isa` first and asserts the
constructor's return type. Both tests compare the invariant first parameter of
StepRangeLen, so a Float64 input and successful Float64 construction fail both
checks against `StepRangeLen{AbstractFloat}`. -/
private def convertAbstractFloatRange (r : FloatRange) : Result AbstractFloatRange := do
  let constructed ← constructFloatRange r
  assertType (.rejected constructed)

private def MapAbstractFloat (reasonable : Bool) : Prop :=
  ∀ (r : FloatRange), 1 ≤ r.offset → r.offset ≤ max 1 r.len →
    (reasonable = true → ReasonableArray [(1, r.len)] r.len) →
    ∃ result, mapStepRangeLen convertAbstractFloatRange r = .ok result ∧ result.len = r.len

def mapAbstractFloatProp : Prop := MapAbstractFloat false
def mapAbstractFloatRprop : Prop := MapAbstractFloat true

theorem mapAbstractFloatRweaken : mapAbstractFloatProp → mapAbstractFloatRprop := by
  intro h r first last _
  exact h r first last (fun impossible => Bool.noConfusion impossible)

private def witness : FloatRange := ⟨1.0, 0.25, 3, 1⟩

theorem mapAbstractFloatWitness :
    mapStepRangeLen convertAbstractFloatRange witness = .error (.showError .typeError) := by
  rfl

theorem mapAbstractFloatReasonableRefuted : ¬ mapAbstractFloatRprop := by
  intro h
  obtain ⟨result, accepted, _⟩ := h witness (by decide) (by decide) (fun _ => by decide)
  rw [mapAbstractFloatWitness] at accepted
  cases accepted

theorem mapAbstractFloatRefuted : ¬ mapAbstractFloatProp :=
  fun h => mapAbstractFloatReasonableRefuted (mapAbstractFloatRweaken h)


private inductive FloatTarget (Tag : Type) where
  | float64 | smallIEEE (tag : Tag) | other (tag : Tag)

private structure StepFields (Tag V L : Type) where
  element : Tag
  ref : V
  step : V
  len : L
  offset : L

private structure RangeOps (Tag V L : Type) where
  float64 : Tag
  sameType : Tag → Tag → Bool
  convert : Tag → V → Result V
  zero : V → Result V
  add : V → V → Result V
  typeOf : V → Tag
  lengthValue : L → Int
  promoteLengthType : L → Result Tag
  convertLength : Tag → L → Result L
  integerElement : Tag → Bool
  isInteger : V → Bool
  renderLength : L → String
  nativeLength : L → Result L
  ieeeField : Bool → V → Result V
  first : StepFields Tag V L → Result V
  stepValue : StepFields Tag V L → Result V
  rat : V → Result (I64 × I64)
  exactRatio : Tag → V → I64 → I64 → Result Bool
  lcmUnchecked : I64 → I64 → Result I64
  maxIntFloat : Tag → Result V
  absScaledLe : V → I64 → V → Result Bool
  floatrange : Tag → I64 → I64 → L → I64 → Result (StepFields Tag V L)

private def constructGeneric (ops : RangeOps Tag V L) (t : Tag) (r : StepFields Tag V L) :
    Result (StepFields Tag V L) := do
  let ref ← ops.convert t r.ref
  let step ← ops.convert t r.step
  let element := ops.typeOf (← ops.add ref (← ops.zero step))
  let lengthType ← ops.promoteLengthType r.len
  if ops.integerElement element then
    unless ops.isInteger (← ops.add ref step) do
      throw (.julia (.argumentError "StepRangeLen{<:Integer} cannot have non-integer step"))
  let len ← ops.convertLength lengthType r.len
  let n := ops.lengthValue len
  let offset ← if n < 0 then
      throw (.julia (.argumentError s!"length cannot be negative, got {ops.renderLength len}"))
    else ops.convertLength lengthType r.offset
  let i := ops.lengthValue offset
  unless 1 ≤ i ∧ i ≤ max 1 n do
    throw (.julia (.argumentError
      s!"StepRangeLen: offset must be in [1,{ops.renderLength len}], got {ops.renderLength offset}"))
  return ⟨element, ref, step, len, offset⟩

private def targetTag (ops : RangeOps Tag V L) : FloatTarget Tag → Tag
  | .float64 => ops.float64
  | .smallIEEE t | .other t => t

private def juliaCall : Jl A → Result A
  | .ok a => .ok a
  | .error e => .error (.julia e)

private def ieeeFallback (ops : RangeOps Tag V L) (t : Tag) (wide : Bool)
    (r : StepFields Tag V L) : Result (StepFields Tag V L) := do
  let ref ← ops.ieeeField wide r.ref
  let step ← ops.ieeeField wide r.step
  let len ← ops.nativeLength r.len
  let n := ops.lengthValue len
  let offset ← ops.nativeLength r.offset
  let i := ops.lengthValue offset
  if n < 0 then
    throw (.julia (.argumentError s!"length cannot be negative, got {ops.renderLength len}"))
  unless 1 ≤ i ∧ i ≤ max 1 n do
    throw (.julia (.argumentError
      s!"StepRangeLen: offset must be in [1,{ops.renderLength len}], got {ops.renderLength offset}"))
  return ⟨t, ref, step, len, offset⟩

private def andThen (first : Result Bool) (second : Unit → Result Bool) : Result Bool := do
  if ← first then second () else pure false

private def constructIEEE (ops : RangeOps Tag V L) (t : Tag) (wide : Bool)
    (r : StepFields Tag V L) : Result (StepFields Tag V L) := do
  if ops.integerElement r.element then return ← ieeeFallback ops t wide r
  let f ← ops.first r
  let s ← ops.stepValue r
  let (fn, fd) ← ops.rat f
  let (sn, sd) ← ops.rat s
  if fd != int 0 && sd != int 0 then
    if ← andThen (ops.exactRatio r.element f fn fd) (fun _ => ops.exactRatio r.element s sn sd) then
      let den ← ops.lcmUnchecked fd sd
      let maxInt ← ops.maxIntFloat t
      if den != int 0 then
        if ← andThen (ops.absScaledLe f den maxInt) (fun _ => ops.absScaledLe s den maxInt) then
          if ← andThen (do return (← juliaCall (JInt.remInt den fd)) == int 0)
              (fun _ => do return (← juliaCall (JInt.remInt den sd)) == int 0) then
            let fn := fn * (← juliaCall (JInt.div den fd))
            let sn := sn * (← juliaCall (JInt.div den sd))
            return ← ops.floatrange t fn sn (← ops.nativeLength r.len) den
  ieeeFallback ops t wide r

private def constructSelected (ops : RangeOps Tag V L) :
    FloatTarget Tag → StepFields Tag V L → Result (StepFields Tag V L)
  | .float64, r => constructIEEE ops ops.float64 true r
  | .smallIEEE t, r => constructIEEE ops t false r
  | .other t, r => constructGeneric ops t r

private def mapSelected (ops : RangeOps Tag V L) (t : FloatTarget Tag)
    (r : StepFields Tag V L) : Result (StepFields Tag V L) :=
  mapStepRangeLen (fun r => do
    if ops.sameType r.element (targetTag ops t) then return r
    let out ← constructSelected ops t r
    if ops.sameType out.element (targetTag ops t) then pure out
    else assertType (.rejected out)) r

private def Conversion (reasonable : Bool) : Prop :=
  ∀ (Tag V L : Type) (ops : RangeOps Tag V L) (t : FloatTarget Tag) (r : StepFields Tag V L),
    (reasonable = true → ReasonableArray [(1, ops.lengthValue r.len)] (ops.lengthValue r.len).toNat) →
    let actual := mapSelected ops t r
    let tag := targetTag ops t
    if ops.sameType r.element tag then actual = .ok r
    else match constructSelected ops t r with
    | .error e => actual = .error e
    | .ok out =>
      if ops.sameType out.element tag then actual = .ok out
      else actual = .error (.showError .typeError)

def conversionProp : Prop := Conversion false
def conversionRprop : Prop := Conversion true

theorem conversionProven : conversionProp := by
  intro Tag V L ops t r _
  by_cases h : ops.sameType r.element (targetTag ops t) = true
  · simp only [mapSelected, mapStepRangeLen, if_pos h]
    rfl
  · simp only [mapSelected, mapStepRangeLen, if_neg h]
    cases hc : constructSelected ops t r with
    | error _ => rfl
    | ok out =>
      by_cases ht : ops.sameType out.element (targetTag ops t) = true
      · simp only [Bind.bind, Except.bind, if_pos ht] <;> rfl
      · simp only [Bind.bind, Except.bind, if_neg ht] <;> rfl

theorem conversionRweaken : conversionProp → conversionRprop :=
  fun h Tag V L ops t r _ => h Tag V L ops t r (fun impossible => Bool.noConfusion impossible)

theorem conversionRproven : conversionRprop := conversionRweaken conversionProven
def entries : List Registry.Entry := [
  { id := "abstractarray-extended-1269-dispatch", juliaFile := "base/abstractarray.jl"
    juliaFns := ["map(::Type{T}, r::StepRangeLen) where {T<:AbstractFloat}"]
    statement := "Preserves input identity for a matching range type. Otherwise selects the Float64, smaller IEEE, or generic constructor and checks the invariant element type of the result. The generic constructor converts both fields before computing and validating the output range."
    source := "base/abstractarray.jl:1269; base/range.jl:288,527-549,1387-1388; base/twiceprecision.jl:546-585"
    status := .proven, prop := ``conversionProp, thm := some ``conversionProven
    rstatus := .proven, rprop := some ``conversionRprop, rweaken := some ``conversionRweaken
    rthm := some ``conversionRproven },
  { id := "abstractarray-extended-1269", juliaFile := "base/abstractarray.jl"
    juliaFns := ["map(::Type{T}, r::StepRangeLen) where {T<:AbstractFloat}"]
    statement := "Mapping AbstractFloat over a plain Float64 StepRangeLen accepts the range and retains its length, as scalar AbstractFloat construction accepts every Float64 element."
    source := "base/abstractarray.jl:1269; base/boot.jl:1195; base/range.jl:288,548-549,1387-1388"
    status := .refuted, prop := ``mapAbstractFloatProp, thm := some ``mapAbstractFloatRefuted
    rstatus := .refuted, rprop := some ``mapAbstractFloatRprop, rweaken := some ``mapAbstractFloatRweaken
    rthm := some ``mapAbstractFloatReasonableRefuted, refutationEvidence := .runtime
    issue := "#54364 (related); issues: JuliaLang/julia map AbstractFloat StepRangeLen TypeError"
    notes := "map(AbstractFloat, Base.StepRangeLen(1.0, 0.25, 3)) throws TypeError. See bugs/abstractarray-map-abstractfloat-steprangelen-typeerror.yaml and repro/abstractarray-map-abstractfloat-steprangelen-typeerror.jl." }]

end JuliaLean.Proofs.base.abstractarray.ExtendedRange
