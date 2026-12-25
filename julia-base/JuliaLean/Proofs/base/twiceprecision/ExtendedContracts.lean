import JuliaLean.base.twiceprecision
import JuliaLean.Proofs.base.int
import JuliaLean.base.special.exp
import JuliaLean.base.special.log
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.twiceprecision.ExtendedContracts

open JuliaLean JuliaLean.Registry JuliaLean.Reasonable JuliaLean.base.twiceprecision

private def MaskAt (x : Int) (mask : Nat) : Prop :=
  ∀ k, x.natAbs.testBit k = (truncmaskGeneric x mask).natAbs.testBit k

def Mask : Prop := ∀ x mask, MaskAt x mask

def MaskReasonable : Prop := ∀ (x : Int) (mask : Nat),
  ReasonableInt x → ReasonableInt (Int.ofNat mask) → MaskAt x mask

theorem mask_proven : Mask := fun _ _ _ => rfl
theorem mask_weaken : Mask → MaskReasonable := fun p x mask _ _ => p x mask

def Bits : Prop := ∀ (x : Int) (count : Nat), (truncbitsGeneric x count).natAbs = x.natAbs ∧
  ((truncbitsGeneric x count) < 0 ↔ x < 0)

def BitsReasonable : Prop := ∀ (x : Int) (count : Nat), ReasonableInt x → ReasonableInt (Int.ofNat count) →
  (truncbitsGeneric x count).natAbs = x.natAbs ∧ ((truncbitsGeneric x count) < 0 ↔ x < 0)

theorem bits_proven : Bits := fun _ _ => ⟨rfl, Iff.rfl⟩
theorem bits_weaken : Bits → BitsReasonable := fun p x n _ _ => p x n

private def MixedAt {X Y T : Type} {m : Bool} (promote : X → Y → T × T) (ops : Arithmetic T)
    (x : X) (y : Y) : Prop :=
  let combine := if m then mul12Generic ops else div12Generic ops
  let result := if m then mul12Mixed promote combine x y else div12Mixed promote combine x y
  let args := promote x y
  (∀ observe : T → Int, observe ops.zero = 0 →
    observe result.1 + observe result.2 = observe ((if m then ops.mul else ops.div) args.1 args.2))

def Mixed (mul : Bool) : Prop := ∀ {X Y T : Type} (promote : X → Y → T × T) ops x y,
  MixedAt (m := mul) promote ops x y

def MixedReasonable (mul : Bool) : Prop := ∀ (promote : Int → Int → Int × Int) ops x y,
  ReasonableInt x → ReasonableInt y → MixedAt (m := mul) promote ops x y

theorem mixed_proven (mul : Bool) : Mixed mul := by
  intro X Y T promote ops x y observe zero
  cases mul <;> cases h : promote x y <;>
    simp [mul12Mixed, div12Mixed, mul12Generic, div12Generic, h, zero]

theorem mixed_weaken (mul : Bool) : Mixed mul → MixedReasonable mul :=
  fun p promote ops x y _ _ => p promote ops x y

def MixedMul : Prop := Mixed true
def MixedMulReasonable : Prop := MixedReasonable true
theorem mixedMul_proven : MixedMul := mixed_proven true
theorem mixedMul_weaken : MixedMul → MixedMulReasonable := mixed_weaken true

def MixedDiv : Prop := Mixed false
def MixedDivReasonable : Prop := MixedReasonable false
theorem mixedDiv_proven : MixedDiv := mixed_proven false
theorem mixedDiv_weaken : MixedDiv → MixedDivReasonable := mixed_weaken false

private def GenericDivAt {T : Type} (ops : Arithmetic T) (x y : T) : Prop :=
  ∀ observe : T → Int, observe ops.zero = 0 →
    observe (div12Generic ops x y).1 + observe (div12Generic ops x y).2 = observe (ops.div x y)

def GenericDiv : Prop := ∀ {T : Type} (ops : Arithmetic T) x y, GenericDivAt ops x y

def GenericDivReasonable : Prop := ∀ (ops : Arithmetic Int) x y,
  ReasonableInt x → ReasonableInt y → GenericDivAt ops x y

theorem genericDiv_proven : GenericDiv := by
  intro T ops x y obs zero
  simp [div12Generic, zero]

theorem genericDiv_weaken : GenericDiv → GenericDivReasonable := fun p ops x y _ _ => p ops x y

private def liftScalar {T : Type} (ops : BasicArithmetic T) (x : T) : TwicePrecision T :=
  tpOuter (fun _ => T) (tpFromSame ops) x

private def LiftAt {T : Type} (ops : BasicArithmetic T) (x : T) : Prop :=
  ∀ observe : eltypeTwicePrecision T → Int, observe ops.zero = 0 →
    observe (liftScalar ops x).hi + observe (liftScalar ops x).lo = observe x

def Lift : Prop := ∀ {T : Type} (ops : BasicArithmetic T) x, LiftAt ops x

def LiftReasonable : Prop := ∀ (ops : BasicArithmetic Int) x, ReasonableInt x → LiftAt ops x

theorem lift_proven : Lift := by
  intro T ops x observe zero
  simp [liftScalar, tpOuter, tpFromSame, zero]

theorem lift_weaken : Lift → LiftReasonable := fun p ops x _ => p ops x

private def PromoteAt (R S : Type) (promote : Type → Type → Type) : Prop :=
  ∀ (r : R) (s : S) (left : R → promote R S) (right : S → promote R S),
    ∃ (a : promoteRuleTwicePrecision (R := R) (S := S) promote)
      (b : promoteRuleTwicePrecisionNumber (R := R) (S := S) promote),
      a.hi = left r ∧ a.lo = right s ∧ b.hi = right s ∧ b.lo = left r

def Promote : Prop := ∀ R S promote, PromoteAt R S promote

def PromoteReasonable : Prop := ∀ (promote : Type → Type → Type)
    (r s : Int) (left right : Int → promote Int Int),
    ReasonableInt r → ReasonableInt s →
    ∃ (a : promoteRuleTwicePrecision (R := Int) (S := Int) promote)
      (b : promoteRuleTwicePrecisionNumber (R := Int) (S := Int) promote),
      a.hi = left r ∧ a.lo = right s ∧ b.hi = right s ∧ b.lo = left r

theorem promote_proven : Promote := by
  intro R S promote r s left right
  exact ⟨⟨left r, right s⟩, ⟨right s, left r⟩, rfl, rfl, rfl, rfl⟩

theorem promote_weaken : Promote → PromoteReasonable :=
  fun p promote r s left right _ _ => p Int Int promote r s left right

private abbrev FP := JuliaLean.base.float.FV
private def widen64 {t : IEEEType} (x : FP t) : F64 := JuliaLean.base.float.convertFloat .f64 x

private def Scalar64At {t : IEEEType} (a : FP t) : Prop :=
  t = .f64 → (asF64Scalar widen64 a).toBits = a.toBits

def Scalar64 : Prop := ∀ {t} (a : FP t), Scalar64At a

def Scalar64Reasonable : Prop := ∀ {t} (a : FP t), ReasonableFl a → Scalar64At a

theorem scalar64_proven : Scalar64 := by
  intro t a same
  subst t
  rfl

theorem scalar64_weaken : Scalar64 → Scalar64Reasonable := fun p {_} a _ => p a

private def Pair64At {t : IEEEType} (a b : FP t) : Prop :=
  asF64Pair widen64 (a, b) = (asF64Pair id (asF64Scalar widen64 a, asF64Scalar widen64 b))

def Pair64 : Prop := ∀ {t} (a b : FP t), Pair64At a b

def Pair64Reasonable : Prop := ∀ {t} (a b : FP t), ReasonableFl a → ReasonableFl b → Pair64At a b

theorem pair64_proven : Pair64 := fun _ _ => rfl
theorem pair64_weaken : Pair64 → Pair64Reasonable := fun p {_} a b _ _ => p a b

private def RangeAt (ref step : TwicePrecision F64) (len offset : JInt .i64) : Prop :=
  (0 ≤ len.val ∧ 1 ≤ offset.val ∧ offset.val ≤ max 1 len.val ↔
    srlMakeTpF64 ref step len offset = .ok ⟨ref, step, len, offset⟩) ∧
  (∀ r, srlMakeTpF64 ref step len offset = .ok r →
    r.len = len ∧ r.offset = offset ∧ 0 ≤ r.len.val ∧ 1 ≤ r.offset.val ∧ r.offset.val ≤ max 1 r.len.val)

def Range : Prop := ∀ ref step len offset, RangeAt ref step len offset

def RangeReasonable : Prop := ∀ (ref step : TwicePrecision F64) (len offset : JInt .i64),
  ReasonableFl ref.hi → ReasonableFl ref.lo → ReasonableFl step.hi → ReasonableFl step.lo →
  ReasonableJInt len → ReasonableJInt offset → RangeAt ref step len offset

theorem range_proven : Range := by
  intro ref step len offset
  have z : (JuliaLean.base.int.lit .i64 0).val = 0 := by decide
  have o : (JuliaLean.base.int.lit .i64 1).val = 1 := by decide
  have upper : JuliaLean.base.int.leSame offset
      (JuliaLean.base.int.jmax (JuliaLean.base.int.lit .i64 1) len) =
      decide (offset.val ≤ max 1 len.val) := by
    have compare := JuliaLean.Proofs.base.int.leSame_eq (t := .i64) offset
      (JuliaLean.base.int.jmax (JuliaLean.base.int.lit .i64 1) len)
    have value := JuliaLean.Proofs.base.int.jmax_val (JuliaLean.base.int.lit .i64 1) len
    rw [o] at value
    exact compare.trans (congrArg (fun n => decide (offset.val ≤ n)) value)
  have eqn : srlMakeTpF64 ref step len offset =
    (if len.val < 0 then Except.error (.jl (.argumentError "length cannot be negative"))
    else if 1 ≤ offset.val ∧ offset.val ≤ max 1 len.val then
      Except.ok (⟨ref, step, len, offset⟩ : SRLF64)
    else Except.error (.jl (.argumentError "StepRangeLen: offset must be in [1,len]"))) := by
    simp [srlMakeTpF64, stepRangeLenFromTwicePrecision, srlNewF64, upper, z, o,
      JuliaLean.Proofs.base.int.leSame_eq, JuliaLean.Proofs.base.int.ltSame_eq]
  unfold RangeAt
  rw [eqn]
  by_cases h : len.val < 0 <;> by_cases b : 1 ≤ offset.val ∧ offset.val ≤ max 1 len.val <;>
    simp [h, b, Int.not_lt.mpr, and_assoc] <;> omega

theorem range_weaken : Range → RangeReasonable := fun p ref step len offset _ _ _ _ _ _ => p ref step len offset

private def precision : IEEEType → Nat
  | .f16 => 11
  | .f32 => 24
  | .f64 => 53

def Narrow : Prop :=
  (∀ t : Type, precision (narrowAbstract t) ≥ 24) ∧
  precision narrowF64 < precision .f64 ∧ precision narrowF32 < precision .f32 ∧
  precision narrowF16 = precision .f16

def NarrowReasonable : Prop := (∀ t : Type, ReasonableInt (Int.ofNat (precision (narrowAbstract t))) →
  precision (narrowAbstract t) ≥ 24) ∧
  precision narrowF64 < precision .f64 ∧ precision narrowF32 < precision .f32 ∧
  precision narrowF16 = precision .f16

theorem narrow_proven : Narrow := ⟨fun _ => by change 24 ≤ (53 : Nat); decide, by decide, by decide, rfl⟩
theorem narrow_weaken : Narrow → NarrowReasonable := fun p => ⟨fun t _ => p.1 t, p.2⟩

private def product (mul : TwicePrecision T → X → TwicePrecision T) (a : TwicePrecision T) :
    List X → TwicePrecision T
  | [] => tpProdBase a
  | x :: xs => tpProdRecursive mul (fun a _ => product mul a xs) a x xs

private def ProdAt {T X : Type} (mul : TwicePrecision T → X → TwicePrecision T)
    (a : TwicePrecision T) (xs : List X) : Prop :=
  product mul a xs = xs.foldl mul a

def Prod : Prop := ∀ {T X : Type} (mul : TwicePrecision T → X → TwicePrecision T) a xs, ProdAt mul a xs

def ProdReasonable : Prop := ∀ {T X : Type} (mul : TwicePrecision T → X → TwicePrecision T) a (xs : List X),
  ReasonableAxis 1 xs.length → ProdAt mul a xs

theorem prod_proven : Prod := by
  intro T X mul a xs
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (mul a x)

theorem prod_weaken : Prod → ProdReasonable := fun p {_ _} mul a xs _ => p mul a xs

open JuliaLean.base.special.exp (expImpl64 expImpl64Lo)

private def expScalar (x : F64) : F64 := expAllowingTwiceNumber (fun x => expImpl64 x .e) x
private def expParts (x : TwicePrecision F64) : F64 :=
  expAllowingTwice64 (fun hi lo _ => expImpl64Lo hi lo .e) () x

private def PositiveInfinity : F64 := JuliaLean.Promotion.Fl.ofBits 0x7ff0000000000000
private def NegativeInfinity : F64 := JuliaLean.Promotion.Fl.ofBits 0xfff0000000000000

def ExpScalar : Prop := expScalar PositiveInfinity = PositiveInfinity ∧
  (expScalar NegativeInfinity).toBits = 0

def ExpScalarReasonable : Prop := ReasonableFl PositiveInfinity → ReasonableFl NegativeInfinity → ExpScalar

theorem expScalar_proven : ExpScalar := by
  constructor <;> decide +kernel
theorem expScalar_weaken : ExpScalar → ExpScalarReasonable := fun p _ _ => p

def ExpParts : Prop := ∀ low : F64,
  expParts ⟨PositiveInfinity, low⟩ = PositiveInfinity ∧ (expParts ⟨NegativeInfinity, low⟩).toBits = 0

def ExpPartsReasonable : Prop := ∀ low : F64, ReasonableFl low →
  expParts ⟨PositiveInfinity, low⟩ = PositiveInfinity ∧ (expParts ⟨NegativeInfinity, low⟩).toBits = 0

theorem expParts_proven : ExpParts := by
  intro low
  have posOuter : (!JuliaLean.MathCov.FP.le (T := .f64) (JuliaLean.MathCov.FP.abs (T := .f64) PositiveInfinity)
      (JuliaLean.base.special.exp.subnormExp64 .e)) = true := by decide +kernel
  have negOuter : (!JuliaLean.MathCov.FP.le (T := .f64) (JuliaLean.MathCov.FP.abs (T := .f64) NegativeInfinity)
      (JuliaLean.base.special.exp.subnormExp64 .e)) = true := by decide +kernel
  have posNan : JuliaLean.MathCov.FP.isnan (T := .f64) PositiveInfinity = false := by decide +kernel
  have negNan : JuliaLean.MathCov.FP.isnan (T := .f64) NegativeInfinity = false := by decide +kernel
  have posHigh : JuliaLean.MathCov.FP.le (T := .f64) (JuliaLean.base.special.exp.maxExp64 .e) PositiveInfinity = true := by decide +kernel
  have negHigh : JuliaLean.MathCov.FP.le (T := .f64) (JuliaLean.base.special.exp.maxExp64 .e) NegativeInfinity = false := by decide +kernel
  have negLow : JuliaLean.MathCov.FP.le (T := .f64) NegativeInfinity (JuliaLean.base.special.exp.minExp64 .e) = true := by decide +kernel
  constructor <;> simp only [expParts, expAllowingTwice64, expImpl64Lo,
    posOuter, negOuter, posNan, negNan, posHigh, negHigh, negLow, Bool.false_eq_true,
    if_true, if_false] <;> rfl

theorem expParts_weaken : ExpParts → ExpPartsReasonable := fun p low _ => p low

private def exactArgument (x : TwicePrecision F64) : Int × Nat :=
  let (h, dh) := x.hi.toRat
  let (l, dl) := x.lo.toRat
  (h * dl + l * dh, dh * dl)

private def sameArgument (x y : TwicePrecision F64) : Prop :=
  let (a, da) := exactArgument x
  let (b, db) := exactArgument y
  0 < da ∧ 0 < db ∧ a * db = b * da

private def smallResidual (x : TwicePrecision F64) : Prop :=
  let (l, d) := x.lo.toRat
  let e := (x.hi.expField : Int) - 1023 - 53
  0 < x.hi.expField ∧ d > 0 ∧
    l.natAbs * 2 ^ (-e).toNat ≤ d * 2 ^ e.toNat

def ExpRepresentationInvariant : Prop :=
  ∀ x y, smallResidual x → smallResidual y → sameArgument x y →
    (expParts x).toBits = (expParts y).toBits

def ExpRepresentationInvariantReasonable : Prop :=
  ∀ (x y : TwicePrecision F64),
    ReasonableFl x.hi → ReasonableFl x.lo → ReasonableFl y.hi → ReasonableFl y.lo →
    smallResidual x → smallResidual y → sameArgument x y →
      (expParts x).toBits = (expParts y).toBits

theorem expRepresentation_weaken :
    ExpRepresentationInvariant → ExpRepresentationInvariantReasonable :=
  fun p x y _ _ _ _ => p x y

private def underflowBelow : TwicePrecision F64 :=
  ⟨JuliaLean.Promotion.Fl.ofBits 0xc0874910d52d3052, JuliaLean.Promotion.Fl.ofBits 0x3d30000000000000⟩

private def underflowAbove : TwicePrecision F64 :=
  ⟨JuliaLean.Promotion.Fl.ofBits 0xc0874910d52d3051, JuliaLean.Promotion.Fl.ofBits 0xbd30000000000000⟩

set_option maxHeartbeats 1000000 in
theorem expRepresentation_witness :
    (expParts underflowBelow).toBits = 0 ∧ (expParts underflowAbove).toBits = 1 := by
  constructor <;> decide +kernel

theorem expRepresentation_reasonable_refuted : ¬ ExpRepresentationInvariantReasonable := by
  intro contract
  have h := contract underflowBelow underflowAbove (by decide) (by decide) (by decide) (by decide)
    (by unfold smallResidual; decide) (by unfold smallResidual; decide)
    (by unfold sameArgument; decide)
  rw [expRepresentation_witness.1, expRepresentation_witness.2] at h
  contradiction

theorem expRepresentation_refuted : ¬ ExpRepresentationInvariant :=
  fun contract => expRepresentation_reasonable_refuted (expRepresentation_weaken contract)

private def LogAt (x : F64) : Prop :=
  let raw := JuliaLean.base.float.reinterpret_Unsigned_Float64 x
  2 ^ 52 ≤ raw.val →
    let out := logTwice64Unchecked JuliaLean.base.special.log.logExt x
    out.hi = (JuliaLean.base.special.log.logExt raw).1 ∧
    out.lo = (JuliaLean.base.special.log.logExt raw).2

def Log : Prop := ∀ x, LogAt x

def LogReasonable : Prop := ∀ (x : F64), ReasonableFl x → LogAt x

private theorem log_raw (kernel : JInt .u64 → F64 × F64) (x : F64)
    (normal : 2 ^ 52 ≤ (JuliaLean.base.float.reinterpret_Unsigned_Float64 x).val) :
    let result := logTwice64Unchecked kernel x
    let expected := kernel (JuliaLean.base.float.reinterpret_Unsigned_Float64 x)
    result.hi = expected.1 ∧ result.lo = expected.2 := by
  have threshold : (JuliaLean.base.int.shl_Int (JuliaLean.base.int.lit .u64 1)
      (JuliaLean.base.int.lit .i64 52)).val = 2 ^ 52 := by decide
  simp only [logTwice64Unchecked, JuliaLean.Proofs.base.int.ltUnsignedExact_proven .u64 rfl,
    threshold, Int.not_lt.mpr normal, decide_false, Bool.false_eq_true, if_false]
  cases kernel (JuliaLean.base.float.reinterpret_Unsigned_Float64 x) <;> simp

theorem log_proven : Log := fun x normal => log_raw JuliaLean.base.special.log.logExt x normal

theorem log_weaken : Log → LogReasonable := fun p x _ => p x

theorem mask_reasonable : MaskReasonable := mask_weaken mask_proven
theorem bits_reasonable : BitsReasonable := bits_weaken bits_proven
theorem mixedMul_reasonable : MixedMulReasonable := mixedMul_weaken mixedMul_proven
theorem genericDiv_reasonable : GenericDivReasonable := genericDiv_weaken genericDiv_proven
theorem mixedDiv_reasonable : MixedDivReasonable := mixedDiv_weaken mixedDiv_proven
theorem lift_reasonable : LiftReasonable := lift_weaken lift_proven
theorem promote_reasonable : PromoteReasonable := promote_weaken promote_proven
theorem scalar64_reasonable : Scalar64Reasonable := scalar64_weaken scalar64_proven
theorem pair64_reasonable : Pair64Reasonable := pair64_weaken pair64_proven
theorem range_reasonable : RangeReasonable := range_weaken range_proven
theorem narrow_reasonable : NarrowReasonable := narrow_weaken narrow_proven
theorem prod_reasonable : ProdReasonable := prod_weaken prod_proven
theorem expScalar_reasonable : ExpScalarReasonable := expScalar_weaken expScalar_proven
theorem expParts_reasonable : ExpPartsReasonable := expParts_weaken expParts_proven
theorem log_reasonable : LogReasonable := log_weaken log_proven

private def entry (id : String) (fns : List String) (source summary : String) (p t rp w rt : Lean.Name) : Entry :=
  { id := id, juliaFile := "base/twiceprecision.jl", juliaFns := fns, source := "base/twiceprecision.jl:" ++ source,
    statement := summary, status := .proven, prop := p, thm := some t, rprop := some rp,
    rweaken := some w, rstatus := .proven, rthm := some rt }

def entries : List Entry := [
  entry "twiceprecision-generic-mask-bits" ["truncmask"] "31" "The non-IEEE mask fallback preserves each bit of an integer."
    ``Mask ``mask_proven ``MaskReasonable ``mask_weaken ``mask_reasonable,
  entry "twiceprecision-generic-trunc-sign" ["truncbits"] "36" "The non-IEEE bit truncation fallback preserves sign and magnitude."
    ``Bits ``bits_proven ``BitsReasonable ``bits_weaken ``bits_reasonable,
  entry "twiceprecision-mixed-product-reconstruction" ["mul12"] "118-119" "For mixed inputs promoted to a non-floating product, the pair reconstructs the selected product under any observation preserving zero."
    ``MixedMul ``mixedMul_proven ``MixedMulReasonable ``mixedMul_weaken ``mixedMul_reasonable,
  entry "twiceprecision-generic-quotient-reconstruction" ["div12"] "155" "The generic quotient pair reconstructs the selected quotient under any observation preserving zero."
    ``GenericDiv ``genericDiv_proven ``GenericDivReasonable ``genericDiv_weaken ``genericDiv_reasonable,
  entry "twiceprecision-mixed-quotient-reconstruction" ["div12"] "155-156" "For mixed inputs promoted to a non-floating quotient, the pair reconstructs the selected quotient under any observation preserving zero."
    ``MixedDiv ``mixedDiv_proven ``MixedDivReasonable ``mixedDiv_weaken ``mixedDiv_reasonable,
  entry "twiceprecision-outer-scalar-reconstruction" ["TwicePrecision"] "201,214,258" "Scalar lifting leaves the original payload in the element type and reconstructs its observed value from both parts."
    ``Lift ``lift_proven ``LiftReasonable ``lift_weaken ``lift_reasonable,
  entry "twiceprecision-promotion-component-space" ["promote_rule"] "260-263" "Pair and scalar promotion allow both operands' converted components in the same promoted component space."
    ``Promote ``promote_proven ``PromoteReasonable ``promote_weaken ``promote_reasonable,
  entry "twiceprecision-asf64-scalar-bits" ["asF64"] "357" "Converting a Float64 scalar preserves its encoding, including signed zero and NaN payloads."
    ``Scalar64 ``scalar64_proven ``Scalar64Reasonable ``scalar64_weaken ``scalar64_reasonable,
  entry "twiceprecision-asf64-pair-widen-first" ["asF64"] "357-358" "A pair is widened componentwise before binary64 addition."
    ``Pair64 ``pair64_proven ``Pair64Reasonable ``pair64_weaken ``pair64_reasonable,
  entry "twiceprecision-steprangelen-offset-bounds" ["StepRangeLen"] "375-377" "The range constructor keeps the supplied reference, step, length and offset exactly when length and offset meet the constructor's bounds."
    ``Range ``range_proven ``RangeReasonable ``range_weaken ``range_reasonable,
  entry "twiceprecision-narrow-format-precision" ["narrow"] "777-780" "Narrow reduces precision for binary64 and binary32 and stops at binary16; other floating formats choose binary64."
    ``Narrow ``narrow_proven ``NarrowReasonable ``narrow_weaken ``narrow_reasonable,
  entry "twiceprecision-product-fold-order" ["_tp_prod"] "782-786" "Variadic product is a left fold whose empty argument tail preserves the accumulator."
    ``Prod ``prod_proven ``ProdReasonable ``prod_weaken ``prod_reasonable,
  entry "twiceprecision-exp-scalar-infinity" ["_exp_allowing_twice64(::Number)"] "794" "The scalar binary64 path preserves positive infinity and maps negative infinity to positive zero."
    ``ExpScalar ``expScalar_proven ``ExpScalarReasonable ``expScalar_weaken ``expScalar_reasonable,
  entry "twiceprecision-exp-parts-infinity" ["_exp_allowing_twice64(::TwicePrecision{Float64})"] "795" "An infinite high part fixes the exponential endpoint irrespective of the low part."
    ``ExpParts ``expParts_proven ``ExpPartsReasonable ``expParts_weaken ``expParts_reasonable,
  { id := "twiceprecision-exp-equivalent-pairs-underflow", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["_exp_allowing_twice64(::TwicePrecision{Float64})"],
    statement := "Two finite twice-precision encodings of the same exact value, each with residual at most half a high-part ULP, produce the same exponential.",
    source := "base/twiceprecision.jl:165-180,795; base/special/exp.jl:233-259",
    status := .refuted, prop := ``ExpRepresentationInvariant, thm := some ``expRepresentation_refuted,
    rprop := some ``ExpRepresentationInvariantReasonable, rweaken := some ``expRepresentation_weaken,
    rstatus := .refuted, rthm := some ``expRepresentation_reasonable_refuted,
    issue := "No matching JuliaLang/julia issue found; reproduced in the internal helper on Julia 1.13.2 and f755f49a.",
    notes := "Equal exact arguments at a half-ULP tie yield output bits zero and one. The first high part triggers the early underflow return." },
  entry "twiceprecision-log-normal-encoding" ["_log_twice64_unchecked"] "798-806" "Binary64 inputs whose unsigned encoding is outside the subnormal branch go unchanged to the extended logarithm and preserve both returned parts."
    ``Log ``log_proven ``LogReasonable ``log_weaken ``log_reasonable
]

end JuliaLean.Proofs.base.twiceprecision.ExtendedContracts
