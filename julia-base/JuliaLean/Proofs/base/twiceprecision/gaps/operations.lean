import JuliaLean.Proofs.base.twiceprecision.gaps.dispatch.public
import JuliaLean.base.twiceprecision
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.twiceprecision.gaps.ieee
import JuliaLean.Proofs.base.twiceprecision.gaps.operations.reverse
import JuliaLean.Reasonable

/-!
Structural contracts for floating-point counted ranges at
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.

The range carrier, checked indexing, reversal and multiplication use the
supplied concrete Float64 models. Public construction uses the corrected source
dispatch in Dispatch.Public. Properties use mathematical integer values for
bounds and IEEE numerical equality for element comparisons.
No claim about a Julia value follows from equality of two NaN bit patterns.
-/

set_option exponentiation.threshold 2048

namespace JuliaLean.Proofs.base.twiceprecision.gaps.Operations

open JuliaLean
open JuliaLean.base.range
open JuliaLean.base.twiceprecision

abbrev I64 := JInt .i64
abbrev Range64 := SRLF64
abbrev Float64 := JuliaLean.base.float.FV .f64

def int64 (n : Int) : I64 := JuliaLean.base.int.lit .i64 n

/-- Mathematical public indexing domain; this is not a floating-point test. -/
def InBounds (r : Range64) (i : I64) : Prop := 1 ≤ i.val ∧ i.val ≤ r.len.val

/-- The constructor's independent representation invariant. -/
def WellFormed (r : Range64) : Prop :=
  0 ≤ r.len.val ∧ 1 ≤ r.offset.val ∧ r.offset.val ≤ max 1 r.len.val

private theorem fromInt64 (x : I64) : (JuliaLean.C.fromJInt x).toInt = x.val := by
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · exact x.property.1
  · have h := x.property.2
    change x.val ≤ 9223372036854775807 at h
    change x.val < 9223372036854775808
    omega

private theorem leInt64 (x y : I64) :
    JuliaLean.base.int.leSame x y = decide (x.val ≤ y.val) := by
  change decide ((JuliaLean.C.fromJInt x).toInt ≤ (JuliaLean.C.fromJInt y).toInt) = _
  rw [fromInt64, fromInt64]

private theorem ltInt64 (x y : I64) :
    JuliaLean.base.int.ltSame x y = decide (x.val < y.val) := by
  change decide ((JuliaLean.C.fromJInt x).toInt < (JuliaLean.C.fromJInt y).toInt) = _
  rw [fromInt64, fromInt64]

private theorem totalValue (r : Range64) (i : I64) :
    ∃ x, JuliaLean.base.twiceprecision.unsafeGetindexF64 r i = .ok x := by
  exact ⟨_, rfl⟩

/-- Every successful construction preserves both user-supplied integer fields. -/
def ConstructorPreservesShape : Prop :=
  ∀ ref step len offset r,
    srlNewF64 ref step len offset = .ok r →
      length_StepRangeLen r = len ∧ r.offset = offset

theorem constructorPreservesShape : ConstructorPreservesShape := by
  intro ref step len offset r h
  unfold srlNewF64 at h
  split at h
  · cases h
  · split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h

private theorem bindOk {A B : Type} (x : JlX A) (f : A → JlX B) (b : B)
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The high-precision ratio path also preserves the requested length. -/
theorem ratioConstructorLength {t : IntTy} (ref step : JInt t × JInt t)
    (nb len offset : I64) (r : Range64)
    (h : hpRatioF64 ref step nb len offset = .ok r) : length_StepRangeLen r = len := by
  unfold hpRatioF64 steprangelenHpF64 at h
  rcases bindOk _ _ _ h with ⟨a, _, h⟩
  rcases bindOk _ _ _ h with ⟨b, _, h⟩
  exact (constructorPreservesShape a b len offset r h).1

/-- The floating-pair fallback has the same length observation. -/
theorem floatConstructorLength (ref step : Float64 ⊕ (Float64 × Float64))
    (nb len offset : I64) (r : Range64)
    (h : hpFloat64 ref step nb len offset = .ok r) : length_StepRangeLen r = len := by
  exact (constructorPreservesShape _ _ len offset r h).1

/-- Rational construction cannot change the requested element count. -/
theorem floatrangeLength (a d len den : I64) (r : Range64)
    (h : Dispatch.gridF64 a d len den = .ok r) : length_StepRangeLen r = len := by
  unfold Dispatch.gridF64 Dispatch.floatrange at h
  try dsimp only at h
  split at h
  · exact ratioConstructorLength _ _ _ _ _ _ h
  · rcases bindOk _ _ _ h with ⟨off, _, h⟩
    exact ratioConstructorLength _ _ _ _ _ _ h

/-- Both decimal-rational recognition and the fallback honor the requested length. -/
def StartStepPreservesLength : Prop :=
  ∀ a d len r, Dispatch.Public.rangeStartStepLengthF64 a d len = .ok r → length_StepRangeLen r = len

theorem startStepPreservesLength : StartStepPreservesLength := by
  intro a d len r h
  unfold Dispatch.Public.rangeStartStepLengthF64 at h
  rcases bindOk _ _ _ h with ⟨⟨an, ad⟩, _, h⟩
  rcases bindOk _ _ _ h with ⟨⟨dn, dd⟩, _, h⟩
  try dsimp only at h
  split at h
  · rcases bindOk _ _ _ h with ⟨den, _, h⟩
    try dsimp only at h
    split at h
    · rcases bindOk _ _ _ h with ⟨remA, _, h⟩
      try dsimp only at h
      split at h
      · exact floatConstructorLength _ _ _ _ _ _ h
      · rcases bindOk _ _ _ h with ⟨remD, _, h⟩
        try dsimp only at h
        simp only [pure_bind] at h
        split at h
        · rcases bindOk _ _ _ h with ⟨startQ, _, h⟩
          try dsimp only at h
          rcases bindOk _ _ _ h with ⟨stepQ, _, h⟩
          exact floatrangeLength _ _ _ _ _ h
        · exact floatConstructorLength _ _ _ _ _ _ h
    · exact floatConstructorLength _ _ _ _ _ _ h
  · exact floatConstructorLength _ _ _ _ _ _ h

/-- A successful reverse has exactly as many elements, including at length zero. -/
def ReversePreservesLength : Prop :=
  ∀ r s, srlReverseF64 r = .ok s →
    length_StepRangeLen s = length_StepRangeLen r

theorem reversePreservesLength : ReversePreservesLength := by
  intro r s h
  unfold srlReverseF64 srlMakeTpF64 stepRangeLenFromTwicePrecision at h
  exact (constructorPreservesShape _ _ _ _ _ h).1

/-- Scalar multiplication preserves the array shape whenever construction succeeds. -/
def MultiplyPreservesLength : Prop :=
  ∀ x r s, scalarMulRangeF64 x r = .ok s →
    length_StepRangeLen s = length_StepRangeLen r ∧ s.offset = r.offset

theorem multiplyPreservesLength : MultiplyPreservesLength := by
  intro x r s h
  unfold scalarMulRangeF64 scalarMulRange srlMakeTpF64 stepRangeLenFromTwicePrecision at h
  exact constructorPreservesShape _ _ _ _ _ h

/-- Scalar division has the same shape contract; no finite-value premise is needed. -/
def DividePreservesLength : Prop :=
  ∀ r x s, scalarDivRangeF64 r x = .ok s →
    length_StepRangeLen s = length_StepRangeLen r ∧ s.offset = r.offset

theorem dividePreservesLength : DividePreservesLength := by
  intro r x s h
  unfold scalarDivRangeF64 scalarDivRange srlMakeTpF64 stepRangeLenFromTwicePrecision at h
  exact constructorPreservesShape _ _ _ _ _ h

/-- Checked scalar indexing succeeds exactly on the mathematical integer domain. -/
def IndexingDomain : Prop :=
  ∀ r i, (∃ x, srlGetF64 r i = .ok x) ↔ InBounds r i

theorem indexingDomain : IndexingDomain := by
  intro r i
  unfold srlGetF64 InBounds
  rw [leInt64, leInt64]
  change (∃ x, (if decide (1 ≤ i.val) && decide (i.val ≤ r.len.val) then
    JuliaLean.base.twiceprecision.unsafeGetindexF64 r i
    else .error (.jl .boundsError)) = .ok x) ↔ _
  by_cases h1 : 1 ≤ i.val
  · by_cases h2 : i.val ≤ r.len.val
    · simpa [h1, h2] using totalValue r i
    · simp [h1, h2]
  · simp [h1]

/-- Public first/last observations agree with checked indexing on nonempty ranges. -/
def FirstLastIndexing : Prop :=
  ∀ r, 1 ≤ r.len.val →
    srlGetF64 r (int64 1) = srlFirstF64 r ∧ srlGetF64 r r.len = srlLastF64 r

theorem firstLastIndexing : FirstLastIndexing := by
  intro r h
  unfold srlGetF64 srlFirstF64 srlLastF64
  rw [leInt64, leInt64, leInt64, leInt64]
  change (if decide (1 ≤ (1 : Int)) && decide ((1 : Int) ≤ r.len.val) then _ else _) = _ ∧
    (if decide ((1 : Int) ≤ r.len.val) && decide (r.len.val ≤ r.len.val) then _ else _) = _
  simp [h, int64]

/-- Length-zero ranges have no valid public scalar index. -/
def EmptyIndexing : Prop :=
  ∀ r, r.len.val = 0 → ∀ i, srlGetF64 r i = .error (.jl .boundsError)

theorem emptyIndexing : EmptyIndexing := by
  intro r h i
  unfold srlGetF64
  rw [leInt64, leInt64]
  change (if decide ((1 : Int) ≤ i.val) && decide (i.val ≤ r.len.val) then _ else _) = _
  by_cases h1 : 1 ≤ i.val
  · have h2 : ¬ i.val ≤ r.len.val := by omega
    simp [h1, h2]
  · simp [h1]

/-- Julia source: base/range.jl:1323-1324, specialization of the supplied model.
```julia
-(r::StepRangeLen{T,R,S,L}) where {T,R,S,L} =
    StepRangeLen{T,R,S,L}(-r.ref, -r.step, r.len, r.offset)
```
-/
def negateRange64 (r : Range64) : JlX Range64 :=
  letI : JNeg (TwicePrecision Float64) (TwicePrecision Float64) :=
    ⟨negTp f64Arithmetic⟩
  letI : JStepRangeLenTRSL Float64 (TwicePrecision Float64) (TwicePrecision Float64)
      I64 (TwicePrecision Float64) (TwicePrecision Float64) I64 I64 :=
    ⟨srlNewF64⟩
  neg_StepRangeLen r

/-- Unary minus preserves length and the reference index. -/
def NegationPreservesLength : Prop :=
  ∀ r s, negateRange64 r = .ok s →
    length_StepRangeLen s = length_StepRangeLen r ∧ s.offset = r.offset

theorem negationPreservesLength : NegationPreservesLength := by
  intro r s h
  exact constructorPreservesShape _ _ _ _ _ h

/-- IEEE numerical equality rather than equality of encodings. -/
def SameNumber (x y : Float64) : Prop := JuliaLean.base.float.eq_IEEEFloat x y = true

/-- Per-element array-scalar multiplication should be consistent with collecting first.
This is an observational consistency conjecture; compensated range evaluation may
intentionally retain more information than the rounded element array. -/
def MultiplyIndexConsistency : Prop :=
  ∀ (a d c : Float64) (n : I64) (r s : Range64),
    JuliaLean.Promotion.Fl.isfinite a = true →
    JuliaLean.Promotion.Fl.isfinite d = true →
    JuliaLean.Promotion.Fl.isfinite c = true →
    Dispatch.Public.rangeStartStepLengthF64 a d n = .ok r →
    scalarMulRangeF64 c r = .ok s →
    ∀ (i : I64) (u v : Float64), InBounds r i →
      srlGetF64 r i = .ok u → srlGetF64 s i = .ok v →
      JuliaLean.Promotion.Fl.isfinite u = true →
      JuliaLean.Promotion.Fl.isfinite v = true →
      SameNumber v (JuliaLean.base.float.mul_IEEEFloat c u)

/-- Public decimal inputs for the scalar multiplication witness. -/
def decimalTenth : Float64 := JuliaLean.Promotion.Fl.ofBits 0x3fb999999999999a

def scalarThree : Float64 := JuliaLean.Promotion.Fl.ofBits 0x4008000000000000

/-- The exact representation constructed by range(0.1; step=0.1, length=3). -/
def decimalRange : Range64 :=
  ⟨⟨JuliaLean.Promotion.Fl.ofBits 0x3fb999999999999a,
     JuliaLean.Promotion.Fl.ofBits 0xbc5999999999999a⟩,
   ⟨JuliaLean.Promotion.Fl.ofBits 0x3fb9999999999998,
     JuliaLean.Promotion.Fl.ofBits 0x3c7999999999999a⟩,
   int64 3, int64 1⟩

def scaledDecimalRange : Range64 :=
  ⟨⟨JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333,
     JuliaLean.Promotion.Fl.ofBits 0x3c69999999999998⟩,
   ⟨JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333330,
     JuliaLean.Promotion.Fl.ofBits 0x3ca999999999999a⟩,
   int64 3, int64 1⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem decimalRangeConstructed :
    Dispatch.Public.rangeStartStepLengthF64 decimalTenth decimalTenth (int64 3) = .ok decimalRange := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem scaledDecimalRangeConstructed :
    scalarMulRangeF64 scalarThree decimalRange = .ok scaledDecimalRange := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem multiplyIndexConsistencyRefuted : ¬ MultiplyIndexConsistency := by
  intro h
  have hc := h decimalTenth decimalTenth scalarThree (int64 3)
    decimalRange scaledDecimalRange (by decide) (by decide) (by decide)
    decimalRangeConstructed scaledDecimalRangeConstructed
    (int64 1) decimalTenth (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
    (by unfold InBounds; decide) (by decide) (by decide) (by decide) (by decide)
  have hn : ¬ SameNumber (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
      (JuliaLean.base.float.mul_IEEEFloat scalarThree decimalTenth) := by
    unfold SameNumber
    decide
  exact hn hc

/-- Julia source: base/range.jl:1475-1484, concrete Float64 dispatch of
`JuliaLean.base.range._in_range`. Arithmetic uses the supplied IEEE and Int64
models, including conversion failure and the rounded quotient.
```julia
function _in_range(x, r::AbstractRange)
    isempty(r) && return false
    f, l = first(r), last(r)
    # check for NaN, Inf, and large x that may overflow in the next calculation
    f <= x <= l || l <= x <= f || return false
    iszero(step(r)) && return true
    n = round(Integer, (x - f) / step(r)) + 1
    n >= 1 && n <= length(r) && r[n] == x
end
in(x::Real, r::AbstractRange{<:Real}) = _in_range(x, r)
```
-/
def member64 (x : Float64) (r : Range64) : JlX Bool :=
  letI : JIsempty Range64 :=
    ⟨fun a => .ok (JuliaLean.base.int.eqSame a.len (int64 0))⟩
  letI : JFirst Range64 Float64 := ⟨srlFirstF64⟩
  letI : JLast Range64 Float64 := ⟨srlLastF64⟩
  letI : JLe Float64 Float64 := ⟨JuliaLean.base.float.le_IEEEFloat⟩
  letI : JStep Range64 Float64 :=
    ⟨fun a => stepTpFloat
      (tpToNumber (fun v => .ok v)
        (fun u v => .ok (JuliaLean.base.float.add_IEEEFloat u v))) a⟩
  letI : JIszero Float64 := ⟨JuliaLean.base.float.iszero_float⟩
  letI : HSub Float64 Float64 Float64 := ⟨JuliaLean.base.float.sub_IEEEFloat⟩
  letI : HDiv Float64 Float64 Float64 := ⟨JuliaLean.base.float.div_IEEEFloat⟩
  letI : JRoundInteger Float64 I64 := ⟨roundIntF64⟩
  letI : HAdd I64 I64 I64 := ⟨JuliaLean.base.int.add⟩
  letI : JLe I64 I64 := ⟨JuliaLean.base.int.leSame⟩
  letI : JLength Range64 I64 := ⟨fun a => .ok (length_StepRangeLen a)⟩
  letI : JGetindex Range64 I64 Float64 := ⟨srlGetF64⟩
  letI : JEq Float64 Float64 := ⟨JuliaLean.base.float.eq_IEEEFloat⟩
  JuliaLean.base.range._in_range x r

/-- Membership should recognize every finite element produced by valid indexing.
This follows the ordinary collection-membership invariant even when adjacent
floating-point elements are unequal but closer than one rounded step estimate. -/
def MembershipContainsIndexedValues : Prop :=
  ∀ (a d : Float64) (n : I64) (r : Range64),
    JuliaLean.Promotion.Fl.isfinite a = true →
    JuliaLean.Promotion.Fl.isfinite d = true →
    Dispatch.Public.rangeStartStepLengthF64 a d n = .ok r →
    ∀ (i : I64) (x : Float64), InBounds r i →
      srlGetF64 r i = .ok x → JuliaLean.Promotion.Fl.isfinite x = true →
      member64 x r = .ok true

/-- A decimal scientific-notation step between half and two thirds of eps(1.0). -/
def narrowStep : Float64 := JuliaLean.Promotion.Fl.ofBits 0x3ca14b37f4b51f71

def one64 : Float64 := JuliaLean.Promotion.Fl.ofBits 0x3ff0000000000000

def nextOne64 : Float64 := JuliaLean.Promotion.Fl.ofBits 0x3ff0000000000001

def narrowRange : Range64 :=
  ⟨⟨one64, JuliaLean.Promotion.Fl.ofBits 0⟩,
   ⟨narrowStep, JuliaLean.Promotion.Fl.ofBits 0⟩, int64 2, int64 1⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem narrowRangeConstructed :
    Dispatch.Public.rangeStartStepLengthF64 one64 narrowStep (int64 2) = .ok narrowRange := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem narrowRangeLast : srlGetF64 narrowRange (int64 2) = .ok nextOne64 := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem narrowRangeMembership : member64 nextOne64 narrowRange = .ok false := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem membershipContainsIndexedValuesRefuted : ¬ MembershipContainsIndexedValues := by
  intro h
  have hc := h one64 narrowStep (int64 2) narrowRange (by decide) (by decide)
    narrowRangeConstructed (int64 2) nextOne64 (by unfold InBounds; decide)
    narrowRangeLast (by decide)
  rw [narrowRangeMembership] at hc
  cases hc

/-- These six tags name concrete scalar-range broadcast methods. -/
inductive BroadcastOp where
  | rightAdd | leftAdd | rightSub | leftSub | rightMul | leftMul
  deriving DecidableEq

/-- The scalar operation specified independently by elementwise array arithmetic. -/
def scalarOp (T : JuliaLean.base.float.FTy) (op : BroadcastOp)
    (a c : JuliaLean.base.float.FV T) : JuliaLean.base.float.FV T :=
  match op with
  | .rightAdd => JuliaLean.base.float.add_IEEEFloat a c
  | .leftAdd => JuliaLean.base.float.add_IEEEFloat c a
  | .rightSub => JuliaLean.base.float.sub_IEEEFloat a c
  | .leftSub => JuliaLean.base.float.sub_IEEEFloat c a
  | .rightMul => JuliaLean.base.float.mul_IEEEFloat a c
  | .leftMul => JuliaLean.base.float.mul_IEEEFloat c a

/-- Concrete Float64 dispatch of six source methods. `typeof` remains Float64;
all numerical dependencies are imported from the supplied models.
Julia source: base/broadcast.jl:1192-1195,1206-1209,1216-1217,1223-1224
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027.
```julia
broadcasted(::DefaultArrayStyle{1}, ::typeof(+), r::StepRangeLen{T}, x::Number) where T =
    StepRangeLen{typeof(T(r.ref)+x)}(r.ref + x, r.step, length(r), r.offset)
broadcasted(::DefaultArrayStyle{1}, ::typeof(+), x::Number, r::StepRangeLen{T}) where T =
    StepRangeLen{typeof(x+T(r.ref))}(x + r.ref, r.step, length(r), r.offset)
broadcasted(::DefaultArrayStyle{1}, ::typeof(-), r::StepRangeLen{T}, x::Number) where T =
    StepRangeLen{typeof(T(r.ref)-x)}(r.ref - x, r.step, length(r), r.offset)
broadcasted(::DefaultArrayStyle{1}, ::typeof(-), x::Number, r::StepRangeLen{T}) where T =
    StepRangeLen{typeof(x-T(r.ref))}(x - r.ref, negate(r.step), length(r), r.offset)
broadcasted(::DefaultArrayStyle{1}, ::typeof(*), x::Number, r::StepRangeLen{T}) where {T} =
    StepRangeLen{typeof(x*T(r.ref))}(x*r.ref, x*r.step, length(r), r.offset)
broadcasted(::DefaultArrayStyle{1}, ::typeof(*), r::StepRangeLen{T}, x::Number) where {T} =
    StepRangeLen{typeof(T(r.ref)*x)}(r.ref*x, r.step*x, length(r), r.offset)
```
-/
def broadcast64 (op : BroadcastOp) (r : Range64) (c : Float64) : JlX Range64 :=
  match op with
  | .rightAdd => srlMakeTpF64
      (addTpNumber f64Arithmetic JuliaLean.base.int.ifelse r.ref c) r.step r.len r.offset
  | .leftAdd => srlMakeTpF64
      (addNumberTp f64Arithmetic JuliaLean.base.int.ifelse c r.ref) r.step r.len r.offset
  | .rightSub => srlMakeTpF64
      (subTpNumber f64Arithmetic JuliaLean.base.int.ifelse r.ref c) r.step r.len r.offset
  | .leftSub => srlMakeTpF64
      (subNumberTp f64Arithmetic JuliaLean.base.int.ifelse c r.ref)
      (negTp f64Arithmetic r.step) r.len r.offset
  | .rightMul => srlMakeTpF64 (mulF64Tp c r.ref) (mulF64Tp c r.step) r.len r.offset
  | .leftMul => srlMakeTpF64 (mulF64Tp c r.ref) (mulF64Tp c r.step) r.len r.offset

/-- All six scalar broadcast methods preserve array length and offset. -/
def BroadcastPreservesShape : Prop :=
  ∀ op r c s, broadcast64 op r c = .ok s → s.len = r.len ∧ s.offset = r.offset

theorem broadcastPreservesShape : BroadcastPreservesShape := by
  intro op r c s h
  cases op <;> exact constructorPreservesShape _ _ _ _ _ h

/-- Finite elementwise consistency for the full domain of one broadcast method. -/
def BroadcastIndexConsistency (op : BroadcastOp) : Prop :=
  ∀ (a d c : Float64) (n : I64) (r s : Range64),
    JuliaLean.Promotion.Fl.isfinite a = true →
    JuliaLean.Promotion.Fl.isfinite d = true →
    JuliaLean.Promotion.Fl.isfinite c = true →
    Dispatch.Public.rangeStartStepLengthF64 a d n = .ok r →
    broadcast64 op r c = .ok s →
    ∀ (i : I64) (u v : Float64), InBounds r i →
      srlGetF64 r i = .ok u → srlGetF64 s i = .ok v →
      JuliaLean.Promotion.Fl.isfinite u = true →
      JuliaLean.Promotion.Fl.isfinite v = true → SameNumber v (scalarOp .f64 op u c)

def BroadcastAddConsistency : Prop :=
  BroadcastIndexConsistency .rightAdd ∧ BroadcastIndexConsistency .leftAdd

def BroadcastSubConsistency : Prop :=
  BroadcastIndexConsistency .rightSub ∧ BroadcastIndexConsistency .leftSub

def BroadcastMulConsistency : Prop :=
  BroadcastIndexConsistency .rightMul ∧ BroadcastIndexConsistency .leftMul

def addedDecimalRange : Range64 :=
  ⟨⟨JuliaLean.Promotion.Fl.ofBits 0x3fc999999999999a,
     JuliaLean.Promotion.Fl.ofBits 0xbc5999999999999a⟩,
   decimalRange.step, int64 3, int64 1⟩

def subtractedDecimalRange : Range64 :=
  ⟨⟨JuliaLean.Promotion.Fl.ofBits 0xbc5999999999999a,
     JuliaLean.Promotion.Fl.ofBits 0⟩,
   decimalRange.step, int64 3, int64 1⟩

def broadcastMultipliedDecimalRange : Range64 :=
  ⟨scaledDecimalRange.ref,
   ⟨JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333,
     JuliaLean.Promotion.Fl.ofBits 0x3c699999999999a0⟩,
   int64 3, int64 1⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem broadcastAddConsistencyRefuted : ¬ BroadcastAddConsistency := by
  intro h
  have hc := h.1 decimalTenth decimalTenth decimalTenth (int64 3)
    decimalRange addedDecimalRange (by decide) (by decide) (by decide)
    decimalRangeConstructed (by decide) (int64 2)
    (JuliaLean.Promotion.Fl.ofBits 0x3fc999999999999a)
    (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
    (by unfold InBounds; decide) (by decide) (by decide) (by decide) (by decide)
  have hn : ¬ SameNumber (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
    (scalarOp .f64 .rightAdd (JuliaLean.Promotion.Fl.ofBits 0x3fc999999999999a) decimalTenth) := by
    unfold SameNumber
    decide
  exact hn hc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem broadcastSubConsistencyRefuted : ¬ BroadcastSubConsistency := by
  intro h
  have hc := h.1 decimalTenth decimalTenth decimalTenth (int64 3)
    decimalRange subtractedDecimalRange (by decide) (by decide) (by decide)
    decimalRangeConstructed (by decide) (int64 1) decimalTenth
    (JuliaLean.Promotion.Fl.ofBits 0xbc5999999999999a)
    (by unfold InBounds; decide) (by decide) (by decide) (by decide) (by decide)
  have hn : ¬ SameNumber (JuliaLean.Promotion.Fl.ofBits 0xbc5999999999999a)
    (scalarOp .f64 .rightSub decimalTenth decimalTenth) := by
    unfold SameNumber
    decide
  exact hn hc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem broadcastMulConsistencyRefuted : ¬ BroadcastMulConsistency := by
  intro h
  have hc := h.1 decimalTenth decimalTenth scalarThree (int64 3)
    decimalRange broadcastMultipliedDecimalRange (by decide) (by decide) (by decide)
    decimalRangeConstructed (by decide) (int64 1) decimalTenth
    (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
    (by unfold InBounds; decide) (by decide) (by decide) (by decide) (by decide)
  have hn : ¬ SameNumber (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
    (scalarOp .f64 .rightMul decimalTenth scalarThree) := by
    unfold SameNumber
    decide
  exact hn hc

/-- Float16/Float32 dispatch of the same six source methods with a scalar of the
range element type. The Float64 stored reference and stride promote the scalar
to Float64; the result element type remains T.
Julia source: base/broadcast.jl:1192-1195,1206-1209,1216-1217,1223-1224
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027.
```julia
broadcasted(::DefaultArrayStyle{1}, ::typeof(+), r::StepRangeLen{T}, x::Number) where T =
    StepRangeLen{typeof(T(r.ref)+x)}(r.ref + x, r.step, length(r), r.offset)
broadcasted(::DefaultArrayStyle{1}, ::typeof(+), x::Number, r::StepRangeLen{T}) where T =
    StepRangeLen{typeof(x+T(r.ref))}(x + r.ref, r.step, length(r), r.offset)
broadcasted(::DefaultArrayStyle{1}, ::typeof(-), r::StepRangeLen{T}, x::Number) where T =
    StepRangeLen{typeof(T(r.ref)-x)}(r.ref - x, r.step, length(r), r.offset)
broadcasted(::DefaultArrayStyle{1}, ::typeof(-), x::Number, r::StepRangeLen{T}) where T =
    StepRangeLen{typeof(x-T(r.ref))}(x - r.ref, negate(r.step), length(r), r.offset)
broadcasted(::DefaultArrayStyle{1}, ::typeof(*), x::Number, r::StepRangeLen{T}) where {T} =
    StepRangeLen{typeof(x*T(r.ref))}(x*r.ref, x*r.step, length(r), r.offset)
broadcasted(::DefaultArrayStyle{1}, ::typeof(*), r::StepRangeLen{T}, x::Number) where {T} =
    StepRangeLen{typeof(T(r.ref)*x)}(r.ref*x, r.step*x, length(r), r.offset)
```
-/
def broadcastSmall (T : JuliaLean.base.float.FTy) (op : BroadcastOp)
    (r : IEEE.SmallRange T) (c : JuliaLean.base.float.FV T) : JlX (IEEE.SmallRange T) :=
  let cf : Float64 := JuliaLean.Promotion.Fl.convert c
  match op with
  | .rightAdd => IEEE.make T (JuliaLean.base.float.add_IEEEFloat r.ref cf) r.step r.len r.offset
  | .leftAdd => IEEE.make T (JuliaLean.base.float.add_IEEEFloat cf r.ref) r.step r.len r.offset
  | .rightSub => IEEE.make T (JuliaLean.base.float.sub_IEEEFloat r.ref cf) r.step r.len r.offset
  | .leftSub => IEEE.make T (JuliaLean.base.float.sub_IEEEFloat cf r.ref)
      (JuliaLean.base.float.neg_IEEEFloat r.step) r.len r.offset
  | .rightMul => IEEE.make T (JuliaLean.base.float.mul_IEEEFloat r.ref cf)
      (JuliaLean.base.float.mul_IEEEFloat r.step cf) r.len r.offset
  | .leftMul => IEEE.make T (JuliaLean.base.float.mul_IEEEFloat cf r.ref)
      (JuliaLean.base.float.mul_IEEEFloat cf r.step) r.len r.offset

private theorem smallShape (T : JuliaLean.base.float.FTy) (ref step : Float64)
    (n off : I64) (r : IEEE.SmallRange T) (h : IEEE.make T ref step n off = .ok r) :
    r.len = n ∧ r.offset = off := by
  unfold IEEE.make at h
  split at h
  · cases h
  · split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h

def SmallBroadcastPreservesShape : Prop :=
  ∀ T, T = JuliaLean.base.float.FTy.f16 ∨ T = .f32 →
    ∀ op (r : IEEE.SmallRange T) c s, broadcastSmall T op r c = .ok s →
      s.len = r.len ∧ s.offset = r.offset

theorem smallBroadcastPreservesShape : SmallBroadcastPreservesShape := by
  intro T _ op r c s h
  cases op <;> exact smallShape _ _ _ _ _ _ h

/-- Numerical elementwise consistency for a same-element-type scalar. -/
def SmallBroadcastIndexConsistency (T : JuliaLean.base.float.FTy) (op : BroadcastOp) : Prop :=
  ∀ (a d c : JuliaLean.base.float.FV T) (n : I64) (r s : IEEE.SmallRange T),
    JuliaLean.Promotion.Fl.isfinite a = true →
    JuliaLean.Promotion.Fl.isfinite d = true →
    JuliaLean.Promotion.Fl.isfinite c = true →
    IEEE.startStep T a d n = .ok r → broadcastSmall T op r c = .ok s →
    ∀ (i : I64) (u v : JuliaLean.base.float.FV T),
      1 ≤ i.val → i.val ≤ r.len.val → IEEE.get T r i = .ok u → IEEE.get T s i = .ok v →
      JuliaLean.Promotion.Fl.isfinite u = true → JuliaLean.Promotion.Fl.isfinite v = true →
      JuliaLean.base.float.eq_IEEEFloat v (scalarOp T op u c) = true

def SmallAddF16 : Prop := SmallBroadcastIndexConsistency .f16 .rightAdd
def SmallSubF16 : Prop := SmallBroadcastIndexConsistency .f16 .rightSub
def SmallMulF16 : Prop := SmallBroadcastIndexConsistency .f16 .rightMul
def SmallAddF32 : Prop := SmallBroadcastIndexConsistency .f32 .rightAdd
def SmallSubF32 : Prop := SmallBroadcastIndexConsistency .f32 .rightSub
def SmallMulF32 : Prop := SmallBroadcastIndexConsistency .f32 .rightMul

private theorem smallRefutation (T : JuliaLean.base.float.FTy) (op : BroadcastOp)
    (a d c : JuliaLean.base.float.FV T) (n : I64) (r s : IEEE.SmallRange T)
    (i : I64) (u v : JuliaLean.base.float.FV T)
    (ha : a.isfinite = true) (hd : d.isfinite = true) (hc : c.isfinite = true)
    (hr : IEEE.startStep T a d n = .ok r) (hs : broadcastSmall T op r c = .ok s)
    (hi : 1 ≤ i.val) (hj : i.val ≤ r.len.val)
    (hu : IEEE.get T r i = .ok u) (hv : IEEE.get T s i = .ok v)
    (huf : u.isfinite = true) (hvf : v.isfinite = true)
    (hne : JuliaLean.base.float.eq_IEEEFloat v (scalarOp T op u c) = false) :
    ¬ SmallBroadcastIndexConsistency T op := by
  intro h
  have hbad := h a d c n r s ha hd hc hr hs i u v hi hj hu hv huf hvf
  rw [hne] at hbad
  cases hbad

def smallDecimalRange (T : JuliaLean.base.float.FTy) : IEEE.SmallRange T :=
  ⟨decimalTenth, decimalTenth, int64 3, int64 1⟩

/-- Concrete witness arrays only; all construction and observations are checked below. -/
def smallShiftWitness (T : JuliaLean.base.float.FTy) (op : BroadcastOp)
    (c : JuliaLean.base.float.FV T) : IEEE.SmallRange T :=
  ⟨scalarOp .f64 op decimalTenth (JuliaLean.Promotion.Fl.convert c),
    decimalTenth, int64 3, int64 1⟩

def smallMulWitness (T : JuliaLean.base.float.FTy) : IEEE.SmallRange T :=
  ⟨JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333334,
    JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333334, int64 3, int64 1⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem smallAddF16Refuted : ¬ SmallAddF16 := by
  exact smallRefutation .f16 .rightAdd
    (JuliaLean.Promotion.Fl.ofBits 0x2e66) (JuliaLean.Promotion.Fl.ofBits 0x2e66)
    (JuliaLean.Promotion.Fl.ofBits 0x2e66) (int64 3) (smallDecimalRange .f16)
    (smallShiftWitness .f16 .rightAdd (JuliaLean.Promotion.Fl.ofBits 0x2e66))
    (int64 2) (JuliaLean.Promotion.Fl.ofBits 0x3266) (JuliaLean.Promotion.Fl.ofBits 0x34cd)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem smallSubF16Refuted : ¬ SmallSubF16 := by
  exact smallRefutation .f16 .rightSub
    (JuliaLean.Promotion.Fl.ofBits 0x2e66) (JuliaLean.Promotion.Fl.ofBits 0x2e66)
    (JuliaLean.Promotion.Fl.ofBits 0x2e66) (int64 3) (smallDecimalRange .f16)
    (smallShiftWitness .f16 .rightSub (JuliaLean.Promotion.Fl.ofBits 0x2e66))
    (int64 1) (JuliaLean.Promotion.Fl.ofBits 0x2e66) (JuliaLean.Promotion.Fl.ofBits 0x019a)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem smallMulF16Refuted : ¬ SmallMulF16 := by
  exact smallRefutation .f16 .rightMul
    (JuliaLean.Promotion.Fl.ofBits 0x2e66) (JuliaLean.Promotion.Fl.ofBits 0x2e66)
    (JuliaLean.Promotion.Fl.ofBits 0x4200) (int64 3) (smallDecimalRange .f16)
    (smallMulWitness .f16)
    (int64 3) (JuliaLean.Promotion.Fl.ofBits 0x34cd) (JuliaLean.Promotion.Fl.ofBits 0x3b33)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem smallSubF32Refuted : ¬ SmallSubF32 := by
  exact smallRefutation .f32 .rightSub
    (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd) (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd)
    (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd) (int64 3) (smallDecimalRange .f32)
    (smallShiftWitness .f32 .rightSub (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd))
    (int64 1) (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd) (JuliaLean.Promotion.Fl.ofBits 0xb0cccccd)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem smallMulF32Refuted : ¬ SmallMulF32 := by
  exact smallRefutation .f32 .rightMul
    (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd) (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd)
    (JuliaLean.Promotion.Fl.ofBits 0x40400000) (int64 3) (smallDecimalRange .f32)
    (smallMulWitness .f32)
    (int64 3) (JuliaLean.Promotion.Fl.ofBits 0x3e99999a) (JuliaLean.Promotion.Fl.ofBits 0x3f666666)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def zeroTenthRange32 : IEEE.SmallRange .f32 :=
  ⟨JuliaLean.Promotion.Fl.ofBits 0, decimalTenth, int64 7, int64 1⟩

def shiftedZeroTenthRange32 : IEEE.SmallRange .f32 :=
  ⟨JuliaLean.Promotion.Fl.ofBits 0x3fb99999a0000000, decimalTenth, int64 7, int64 1⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem smallAddF32Refuted : ¬ SmallAddF32 := by
  exact smallRefutation .f32 .rightAdd
    (JuliaLean.Promotion.Fl.ofBits 0) (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd)
    (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd) (int64 7) zeroTenthRange32 shiftedZeroTenthRange32
    (int64 7) (JuliaLean.Promotion.Fl.ofBits 0x3f19999a) (JuliaLean.Promotion.Fl.ofBits 0x3f333333)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The reverse array should have the original values in reverse index order. -/
def ReverseIndexConsistency : Prop :=
  ∀ (r s : Range64), WellFormed r → srlReverseF64 r = .ok s →
    ∀ (i j : I64) (u v : Float64), InBounds r i →
      j.val = r.len.val - i.val + 1 →
      srlGetF64 r i = .ok u → srlGetF64 s j = .ok v →
      JuliaLean.Promotion.Fl.isfinite u = true →
      JuliaLean.Promotion.Fl.isfinite v = true → SameNumber u v

open JuliaLean.Reasonable

def ReverseIndexConsistencyReasonable : Prop :=
  ∀ (r s : Range64),
    (match r.ref with | ⟨high, low⟩ => ReasonableFl high ∧ ReasonableFl low) →
    (match r.step with | ⟨high, low⟩ => ReasonableFl high ∧ ReasonableFl low) →
    ReasonableJInt r.len → ReasonableJInt r.offset →
    WellFormed r → srlReverseF64 r = .ok s →
    ∀ (i j : I64) (u v : Float64),
      ReasonableJInt i → ReasonableJInt j → InBounds r i →
      j.val = r.len.val - i.val + 1 →
      srlGetF64 r i = .ok u → srlGetF64 s j = .ok v →
      JuliaLean.Promotion.Fl.isfinite u = true →
      JuliaLean.Promotion.Fl.isfinite v = true → SameNumber u v

theorem ReverseIndexConsistencyReasonable_weaken :
    ReverseIndexConsistency → ReverseIndexConsistencyReasonable := by
  intro h r s _ _ _ _ hr hs i j u v _ _ hi hj hu hv huf hvf
  apply h r s hr hs i j u v hi hj hu hv huf hvf

section ReverseIndexProof

open JuliaLean.base.float
open JuliaLean.Promotion (Fl)
open JuliaLean.Proofs.base.twiceprecision.gaps.Operations.Reversal
open JuliaLean.Derived.Topic4.Group18 (approxFiniteNotNan approxFiniteNotInf
  approxNegParts approxNegRat approxDenominator fmaZeroParts fmaRoundExactZero
  fmaZeroNumerator fmaZeroRepr)
open JuliaLean.Proofs.RemainingGaps

private theorem srlNewF64_ok (ref step : TwicePrecision Float64) (len offset : I64) (s : Range64)
    (h : srlNewF64 ref step len offset = .ok s) : s = ⟨ref, step, len, offset⟩ := by
  unfold srlNewF64 at h
  split at h
  · cases h
  · split at h
    · exact (Except.ok.inj h).symm
    · cases h

private theorem srlGetF64_inBounds (r : Range64) (i : I64) (x : Float64)
    (h1 : 1 ≤ i.val) (h2 : i.val ≤ r.len.val) (h : srlGetF64 r i = .ok x) :
    add_IEEEFloat
      (add12Same f64Arithmetic JuliaLean.base.int.ifelse r.ref.hi
        (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub i r.offset)) r.step.hi)).1
      (add_IEEEFloat
        (add12Same f64Arithmetic JuliaLean.base.int.ifelse r.ref.hi
          (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub i r.offset)) r.step.hi)).2
        (add_IEEEFloat
          (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub i r.offset)) r.step.lo)
          r.ref.lo)) = x := by
  have h1' : JuliaLean.base.int.leSame (JuliaLean.base.int.lit .i64 1) i = true := by
    rw [leInt64]
    exact decide_eq_true h1
  have h2' : JuliaLean.base.int.leSame i r.len = true := by
    rw [leInt64]
    exact decide_eq_true h2
  unfold srlGetF64 at h
  simp only [h1', h2', Bool.and_true, ite_true] at h
  exact Except.ok.inj h

private theorem add12_finite_inputs (a b : Float64)
    (h : (add12Same f64Arithmetic JuliaLean.base.int.ifelse a b).1.isfinite = true) :
    a.isfinite = true ∧ b.isfinite = true := by
  unfold add12Same canonicalize2 JuliaLean.base.int.ifelse at h
  dsimp only [f64Arithmetic, fvArithmetic] at h
  split at h
  · exact (addFiniteParts b a h).symm
  · exact addFiniteParts a b h

private theorem sub_eq_add_neg (x y : Float64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    sub_IEEEFloat x y = add_IEEEFloat x (Fl.neg y) := by
  simp only [sub_IEEEFloat, sub_float, JuliaLean.C.jlSubFloat, JuliaLean.C.floatSub,
    add_IEEEFloat, add_float, JuliaLean.C.jlAddFloat,
    approxFiniteNotNan hx, approxFiniteNotNan hy, Bool.false_eq_true, ite_false]

private theorem add_zero_nonzero_right (x : Float64) (hx : x.isfinite = true)
    (hnz : x.iszero = false) (s : Bool) :
    add_IEEEFloat x (Fl.zero s : Float64) = x := by
  rw [addEq, floatAddZeroForm x hx s]
  have hxn : x.toRat.1 ≠ 0 := finite_nonzero_numerator x hx hnz
  have hzd : 0 < (Fl.zero s : Float64).toRat.2 := by cases s <;> decide +kernel
  have hxd : 0 < x.toRat.2 := finite_denominator_positive x hx
  rw [RoundTrip.roundRat_common_factor _ _ _ _ hxd hzd]
  calc
    (Fl.roundRat x.toRat.1 x.toRat.2 (x.signbit && s) : Float64)
        = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
          simp only [Fl.roundRat, beq_iff_eq, hxn, ite_false]
    _ = x := RoundTrip.roundRat_toRat .f64 x hx

private theorem add_zero_nonzero_left (x : Float64) (hx : x.isfinite = true)
    (hnz : x.iszero = false) (s : Bool) :
    add_IEEEFloat (Fl.zero s : Float64) x = x := by
  have hzd : 0 < (Fl.zero s : Float64).toRat.2 := by cases s <;> decide +kernel
  have hxd : 0 < x.toRat.2 := finite_denominator_positive x hx
  have hxn : x.toRat.1 ≠ 0 := finite_nonzero_numerator x hx hnz
  have hadd : add_IEEEFloat (Fl.zero s : Float64) x =
      Fl.roundRat x.toRat.1 x.toRat.2 (s && x.signbit) := by
    simp only [add_IEEEFloat, add_float, JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee,
      JuliaLean.C.floatAdd, DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_inf x hx,
      DivisionZero.zero_not_nan .f64 s, DivisionZero.zero_not_inf .f64 s,
      DivisionZero.zero_sign .f64 s, DivisionZero.zero_rat_numerator .f64 s,
      Bool.false_eq_true, ite_false, Int.zero_mul, Int.zero_add]
    rw [Nat.mul_comm]
    exact RoundTrip.roundRat_common_factor _ _ _ _ hxd hzd
  rw [hadd]
  calc
    (Fl.roundRat x.toRat.1 x.toRat.2 (s && x.signbit) : Float64)
        = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
          simp only [Fl.roundRat, beq_iff_eq, hxn, ite_false]
    _ = x := RoundTrip.roundRat_toRat .f64 x hx

private theorem add_zeros_eq (s t : Bool) :
    add_IEEEFloat (Fl.zero s : Float64) (Fl.zero t : Float64) = Fl.zero (s && t) := by
  cases s <;> cases t <;> decide +kernel

private theorem sub_self_finite (x : Float64) (hx : x.isfinite = true) :
    sub_IEEEFloat x x = Fl.zero false := by
  rw [sub_eq_add_neg x x hx hx, addEq]
  have hnx : (Fl.neg x).isfinite = true := (approxNegRat (T := .f64) x).1.trans hx
  have hns : (Fl.neg x).signbit = !x.signbit := (approxNegParts (T := .f64) x).2
  have hnr := (approxNegRat (T := .f64) x).2
  have hnr1 : (Fl.neg x).toRat.1 = -x.toRat.1 := by rw [hnr]
  have hnr2 : (Fl.neg x).toRat.2 = x.toRat.2 := by rw [hnr]
  have hd : 0 < x.toRat.2 * x.toRat.2 :=
    Nat.mul_pos (approxDenominator x hx) (approxDenominator x hx)
  have hsign : (x.signbit && !x.signbit) = false := by cases x.signbit <;> rfl
  simp only [JuliaLean.C.floatAdd, approxFiniteNotNan hx, approxFiniteNotInf hx,
    approxFiniteNotNan hnx, approxFiniteNotInf hnx, Bool.false_eq_true, ite_false,
    hns, hnr1, hnr2, Int.neg_mul, Int.add_right_neg, hsign]
  exact fmaRoundExactZero (f := FTy.fmt .f64) _ false hd

private theorem gt_abs_zero_false (x : Float64) (hx : x.isfinite = true) (s : Bool) :
    lt_IEEEFloat (abs_IEEEFloat x) (abs_IEEEFloat (Fl.zero s : Float64)) = false := by
  have haz : abs_IEEEFloat (Fl.zero s : Float64) = Fl.zero false := by cases s <;> decide +kernel
  rw [haz]
  have haf : (abs_IEEEFloat x).isfinite = true := RemainderSigned.abs_finite .f64 x hx
  have haflds := RemainderSigned.abs_fields .f64 x hx
  have hkeyNonneg : 0 ≤ (abs_IEEEFloat x).key := by
    rw [JuliaLean.Proofs.base.float.EpsilonProofs.key_fields]
    change 0 ≤ if (abs_float x).signbit then _ else _
    simp only [haflds.2.2, Bool.false_eq_true, ite_false]
    exact Int.natCast_nonneg _
  have hzNan : (Fl.zero false : Float64).isnan = false := by decide +kernel
  have hzKey : (Fl.zero false : Float64).key = 0 := by decide +kernel
  rw [JuliaLean.Proofs.base.float.lt_IEEEFloat_eq, Fl.lt_key (approxFiniteNotNan haf) hzNan, hzKey]
  exact decide_eq_false (by omega)

private def zeroShiftEval (refHi refLo : Float64) (a b : Bool) : Float64 :=
  add_IEEEFloat (add12Same f64Arithmetic JuliaLean.base.int.ifelse refHi (Fl.zero a)).1
    (add_IEEEFloat (add12Same f64Arithmetic JuliaLean.base.int.ifelse refHi (Fl.zero a)).2
      (add_IEEEFloat (Fl.zero b) refLo))

private theorem zero_shift_eval_agree (refHi refLo : Float64)
    (hrefHi : refHi.isfinite = true) (hrefLo : refLo.isfinite = true)
    (a₁ b₁ a₂ b₂ : Bool) :
    zeroShiftEval refHi refLo a₁ b₁ = zeroShiftEval refHi refLo a₂ b₂ ∨
      ((zeroShiftEval refHi refLo a₁ b₁).iszero = true ∧
        (zeroShiftEval refHi refLo a₂ b₂).iszero = true) := by
  have evalStep (a b : Bool) :
      zeroShiftEval refHi refLo a b =
      add_IEEEFloat (add_IEEEFloat refHi (Fl.zero a))
        (add_IEEEFloat (add_IEEEFloat (sub_IEEEFloat refHi (add_IEEEFloat refHi (Fl.zero a))) (Fl.zero a))
          (add_IEEEFloat (Fl.zero b) refLo)) := by
    unfold zeroShiftEval add12Same canonicalize2 JuliaLean.base.int.ifelse
    dsimp only [f64Arithmetic, fvArithmetic]
    rw [gt_abs_zero_false refHi hrefHi a]
    rfl
  rw [evalStep a₁ b₁, evalStep a₂ b₂]
  by_cases hhi : refHi.iszero = false
  · left
    have hhi1 (a : Bool) : add_IEEEFloat refHi (Fl.zero a) = refHi :=
      add_zero_nonzero_right refHi hrefHi hhi a
    have hsub : sub_IEEEFloat refHi refHi = Fl.zero false := sub_self_finite refHi hrefHi
    have hlo1 (a : Bool) :
        add_IEEEFloat (Fl.zero false : Float64) (Fl.zero a : Float64) = (Fl.zero false : Float64) := by
      rw [add_zeros_eq]; rfl
    simp only [hhi1, hsub, hlo1]
    by_cases hlo : refLo.iszero = false
    · rw [add_zero_nonzero_left refLo hrefLo hlo b₁, add_zero_nonzero_left refLo hrefLo hlo b₂]
    · have hloz : refLo.iszero = true := by cases h : refLo.iszero <;> simp_all
      rw [fmaZeroRepr .f64 refLo hloz, add_zeros_eq, add_zeros_eq, add_zeros_eq, add_zeros_eq]
      simp only [Bool.false_and]
  · have hhiz : refHi.iszero = true := by cases h : refHi.iszero <;> simp_all
    rw [fmaZeroRepr .f64 refHi hhiz]
    have hsubz (s t : Bool) : ∃ u, sub_IEEEFloat (Fl.zero s : Float64) (Fl.zero t : Float64) = Fl.zero u :=
      ⟨s && !t, DivisionZero.subtract_zeros .f64 s t⟩
    rw [add_zeros_eq, add_zeros_eq]
    obtain ⟨u₁, hu₁⟩ := hsubz refHi.signbit (refHi.signbit && a₁)
    obtain ⟨u₂, hu₂⟩ := hsubz refHi.signbit (refHi.signbit && a₂)
    rw [hu₁, hu₂, add_zeros_eq, add_zeros_eq]
    by_cases hlo : refLo.iszero = false
    · left
      rw [add_zero_nonzero_left refLo hrefLo hlo b₁, add_zero_nonzero_left refLo hrefLo hlo b₂,
        add_zero_nonzero_left refLo hrefLo hlo _, add_zero_nonzero_left refLo hrefLo hlo _,
        add_zero_nonzero_left refLo hrefLo hlo _, add_zero_nonzero_left refLo hrefLo hlo _]
    · right
      have hloz : refLo.iszero = true := by cases h : refLo.iszero <;> simp_all
      rw [fmaZeroRepr .f64 refLo hloz, add_zeros_eq, add_zeros_eq, add_zeros_eq, add_zeros_eq,
        add_zeros_eq, add_zeros_eq]
      exact ⟨(fmaZeroParts .f64 _).2.2.2.1, (fmaZeroParts .f64 _).2.2.2.1⟩

theorem reverseIndexConsistency : ReverseIndexConsistency := by
  intro r s hwf hs i j u v hi hj hu hv huf hvf
  have hi1 : 1 ≤ i.val := hi.1
  have hi2 : i.val ≤ r.len.val := hi.2
  have hj1 : 1 ≤ j.val := by omega
  have hj2 : j.val ≤ r.len.val := by omega
  have hlen0 : JuliaLean.base.int.eqSame r.len (JuliaLean.base.int.lit .i64 0) = false := by
    change JuliaLean.base.int.eqSame r.len (Spec.i64 0) = false
    rw [JuliaLean.Proofs.base.int.eqSame_eq, Spec.i64_zero]
    exact decide_eq_false (by omega)
  have hmake : srlNewF64 r.ref (negTp f64Arithmetic r.step) r.len
      (JuliaLean.base.int.add (JuliaLean.base.int.sub r.len r.offset) (JuliaLean.base.int.lit .i64 1)) =
      .ok s := by
    unfold srlReverseF64 srlMakeTpF64 stepRangeLenFromTwicePrecision at hs
    simp only [hlen0, Bool.false_eq_true, ite_false] at hs
    exact hs
  have hsEq := srlNewF64_ok _ _ _ _ s hmake
  have hu' := srlGetF64_inBounds r i u hi1 hi2 hu
  have hv' := srlGetF64_inBounds s j v hj1 (by rw [hsEq]; exact hj2) hv
  rw [hsEq] at hv'
  have hnegHi : (negTp f64Arithmetic r.step).hi = neg_IEEEFloat r.step.hi := rfl
  have hnegLo : (negTp f64Arithmetic r.step).lo = neg_IEEEFloat r.step.lo := rfl
  rw [hnegHi, hnegLo] at hv'
  let k := JuliaLean.base.int.sub i r.offset
  let k' := JuliaLean.base.int.sub j
    (JuliaLean.base.int.add (JuliaLean.base.int.sub r.len r.offset) (JuliaLean.base.int.lit .i64 1))
  have hk : k'.val = -k.val :=
    Spec.reverseOffsetDifference r.len r.offset i j hwf.2 hi hj
  change add_IEEEFloat
      (add12Same f64Arithmetic JuliaLean.base.int.ifelse r.ref.hi
        (mul_IEEEFloat (floatOfInt .f64 k) r.step.hi)).1
      (add_IEEEFloat
        (add12Same f64Arithmetic JuliaLean.base.int.ifelse r.ref.hi
          (mul_IEEEFloat (floatOfInt .f64 k) r.step.hi)).2
        (add_IEEEFloat (mul_IEEEFloat (floatOfInt .f64 k) r.step.lo) r.ref.lo)) = u at hu'
  change add_IEEEFloat
      (add12Same f64Arithmetic JuliaLean.base.int.ifelse r.ref.hi
        (mul_IEEEFloat (floatOfInt .f64 k') (neg_IEEEFloat r.step.hi))).1
      (add_IEEEFloat
        (add12Same f64Arithmetic JuliaLean.base.int.ifelse r.ref.hi
          (mul_IEEEFloat (floatOfInt .f64 k') (neg_IEEEFloat r.step.hi))).2
        (add_IEEEFloat (mul_IEEEFloat (floatOfInt .f64 k') (neg_IEEEFloat r.step.lo)) r.ref.lo)) = v at hv'
  have hsumF : (add_IEEEFloat
      (add12Same f64Arithmetic JuliaLean.base.int.ifelse r.ref.hi
        (mul_IEEEFloat (floatOfInt .f64 k) r.step.hi)).1
      (add_IEEEFloat
        (add12Same f64Arithmetic JuliaLean.base.int.ifelse r.ref.hi
          (mul_IEEEFloat (floatOfInt .f64 k) r.step.hi)).2
        (add_IEEEFloat (mul_IEEEFloat (floatOfInt .f64 k) r.step.lo) r.ref.lo))).isfinite = true := by
    rw [hu']; exact huf
  have hp1 := addFiniteParts _ _ hsumF
  have hp2 := addFiniteParts _ _ hp1.2
  have hp3 := addFiniteParts _ _ hp2.2
  have hp4 := add12_finite_inputs _ _ hp1.1
  have hmHi := mulFiniteParts _ _ hp4.2
  have hmLo := mulFiniteParts _ _ hp3.1
  have hun : u.isnan = false := approxFiniteNotNan huf
  have hvn : v.isnan = false := approxFiniteNotNan hvf
  by_cases hk0 : k.val = 0
  · have hk0' : k'.val = 0 := by omega
    have hfk : floatOfInt .f64 k = Fl.zero false := floatOfIntZero k hk0
    have hfk' : floatOfInt .f64 k' = Fl.zero false := floatOfIntZero k' hk0'
    have hshHi : mul_IEEEFloat (floatOfInt .f64 k) r.step.hi = Fl.zero (false != r.step.hi.signbit) := by
      rw [hfk, mulEq]; exact floatMulZeroLeft r.step.hi hmHi.2
    have hshLo : mul_IEEEFloat (floatOfInt .f64 k) r.step.lo = Fl.zero (false != r.step.lo.signbit) := by
      rw [hfk, mulEq]; exact floatMulZeroLeft r.step.lo hmLo.2
    have hnsHi : (Fl.neg r.step.hi).isfinite = true :=
      (approxNegRat (T := .f64) r.step.hi).1.trans hmHi.2
    have hnsLo : (Fl.neg r.step.lo).isfinite = true :=
      (approxNegRat (T := .f64) r.step.lo).1.trans hmLo.2
    have hshHi' : mul_IEEEFloat (floatOfInt .f64 k') (neg_IEEEFloat r.step.hi) =
        Fl.zero (false != (Fl.neg r.step.hi).signbit) := by
      rw [hfk', negEq r.step.hi hmHi.2, mulEq]; exact floatMulZeroLeft (Fl.neg r.step.hi) hnsHi
    have hshLo' : mul_IEEEFloat (floatOfInt .f64 k') (neg_IEEEFloat r.step.lo) =
        Fl.zero (false != (Fl.neg r.step.lo).signbit) := by
      rw [hfk', negEq r.step.lo hmLo.2, mulEq]; exact floatMulZeroLeft (Fl.neg r.step.lo) hnsLo
    rw [hshHi, hshLo] at hu'
    rw [hshHi', hshLo'] at hv'
    have hagree := zero_shift_eval_agree r.ref.hi r.ref.lo hp4.1 hp3.2
      (false != r.step.hi.signbit) (false != r.step.lo.signbit)
      (false != (Fl.neg r.step.hi).signbit) (false != (Fl.neg r.step.lo).signbit)
    unfold zeroShiftEval at hagree
    rw [hu', hv'] at hagree
    exact numEqOfParts u v hun hvn hagree
  · have hfk' : floatOfInt .f64 k' = Fl.neg (floatOfInt .f64 k) := floatOfIntNeg k k' hk hk0
    have hshHi : mul_IEEEFloat (floatOfInt .f64 k') (neg_IEEEFloat r.step.hi) =
        mul_IEEEFloat (floatOfInt .f64 k) r.step.hi := by
      rw [hfk', negEq r.step.hi hmHi.2, mulEq, mulEq]
      exact floatMulNegNeg _ _ (approxFiniteNotNan hmHi.1) (approxFiniteNotNan hmHi.2)
    have hshLo : mul_IEEEFloat (floatOfInt .f64 k') (neg_IEEEFloat r.step.lo) =
        mul_IEEEFloat (floatOfInt .f64 k) r.step.lo := by
      rw [hfk', negEq r.step.lo hmLo.2, mulEq, mulEq]
      exact floatMulNegNeg _ _ (approxFiniteNotNan hmLo.1) (approxFiniteNotNan hmLo.2)
    rw [hshHi, hshLo] at hv'
    exact numEqOfParts u v hun hvn (Or.inl (hu'.symm.trans hv'))

theorem reverseIndexConsistencyReasonable : ReverseIndexConsistencyReasonable :=
  ReverseIndexConsistencyReasonable_weaken reverseIndexConsistency

end ReverseIndexProof



open JuliaLean
open JuliaLean.base.range
open JuliaLean.base.twiceprecision
open JuliaLean.Reasonable

private def BroadcastIndexConsistencyReasonable (op : BroadcastOp) : Prop :=
  ∀ (a d c : Float64) (n : I64) (r s : Range64),
    ReasonableFl a → ReasonableFl d → ReasonableFl c → ReasonableJInt n →
    JuliaLean.Promotion.Fl.isfinite a = true →
    JuliaLean.Promotion.Fl.isfinite d = true →
    JuliaLean.Promotion.Fl.isfinite c = true →
    Dispatch.Public.rangeStartStepLengthF64 a d n = .ok r →
    broadcast64 op r c = .ok s →
    ∀ (i : I64) (u v : Float64), ReasonableJInt i → InBounds r i →
      srlGetF64 r i = .ok u → srlGetF64 s i = .ok v →
      JuliaLean.Promotion.Fl.isfinite u = true →
      JuliaLean.Promotion.Fl.isfinite v = true → SameNumber v (scalarOp .f64 op u c)

private def SmallBroadcastIndexConsistencyReasonable
    (T : JuliaLean.base.float.FTy) (op : BroadcastOp) : Prop :=
  ∀ (a d c : JuliaLean.base.float.FV T) (n : I64) (r s : IEEE.SmallRange T),
    ReasonableFl a → ReasonableFl d → ReasonableFl c → ReasonableJInt n →
    JuliaLean.Promotion.Fl.isfinite a = true →
    JuliaLean.Promotion.Fl.isfinite d = true →
    JuliaLean.Promotion.Fl.isfinite c = true →
    IEEE.startStep T a d n = .ok r → broadcastSmall T op r c = .ok s →
    ∀ (i : I64) (u v : JuliaLean.base.float.FV T), ReasonableJInt i →
      1 ≤ i.val → i.val ≤ r.len.val → IEEE.get T r i = .ok u → IEEE.get T s i = .ok v →
      JuliaLean.Promotion.Fl.isfinite u = true → JuliaLean.Promotion.Fl.isfinite v = true →
      JuliaLean.base.float.eq_IEEEFloat v (scalarOp T op u c) = true

private theorem smallReasonableRefutation (T : JuliaLean.base.float.FTy) (op : BroadcastOp)
    (a d c : JuliaLean.base.float.FV T) (n : I64) (r s : IEEE.SmallRange T)
    (i : I64) (u v : JuliaLean.base.float.FV T)
    (hra : ReasonableFl a) (hrd : ReasonableFl d) (hrc : ReasonableFl c)
    (hrn : ReasonableJInt n) (hri : ReasonableJInt i)
    (ha : a.isfinite = true) (hd : d.isfinite = true) (hc : c.isfinite = true)
    (hr : IEEE.startStep T a d n = .ok r) (hs : broadcastSmall T op r c = .ok s)
    (hi : 1 ≤ i.val) (hj : i.val ≤ r.len.val)
    (hu : IEEE.get T r i = .ok u) (hv : IEEE.get T s i = .ok v)
    (huf : u.isfinite = true) (hvf : v.isfinite = true)
    (hne : JuliaLean.base.float.eq_IEEEFloat v (scalarOp T op u c) = false) :
    ¬ SmallBroadcastIndexConsistencyReasonable T op := by
  intro h
  have hbad := h a d c n r s hra hrd hrc hrn ha hd hc hr hs i u v hri hi hj hu hv huf hvf
  rw [hne] at hbad
  cases hbad



open JuliaLean
open JuliaLean.base.range
open JuliaLean.base.twiceprecision
open JuliaLean.Reasonable

def MultiplyIndexConsistencyReasonable : Prop :=
  ∀ (a d c : Float64) (n : I64) (r s : Range64),
    ReasonableFl a → ReasonableFl d → ReasonableFl c → ReasonableJInt n →
    JuliaLean.Promotion.Fl.isfinite a = true →
    JuliaLean.Promotion.Fl.isfinite d = true →
    JuliaLean.Promotion.Fl.isfinite c = true →
    Dispatch.Public.rangeStartStepLengthF64 a d n = .ok r →
    scalarMulRangeF64 c r = .ok s →
    ∀ (i : I64) (u v : Float64), ReasonableJInt i → InBounds r i →
      srlGetF64 r i = .ok u → srlGetF64 s i = .ok v →
      JuliaLean.Promotion.Fl.isfinite u = true →
      JuliaLean.Promotion.Fl.isfinite v = true →
      SameNumber v (JuliaLean.base.float.mul_IEEEFloat c u)

def MembershipContainsIndexedValuesReasonable : Prop :=
  ∀ (a d : Float64) (n : I64) (r : Range64),
    ReasonableFl a → ReasonableFl d → ReasonableJInt n →
    JuliaLean.Promotion.Fl.isfinite a = true →
    JuliaLean.Promotion.Fl.isfinite d = true →
    Dispatch.Public.rangeStartStepLengthF64 a d n = .ok r →
    ∀ (i : I64) (x : Float64), ReasonableJInt i → InBounds r i →
      srlGetF64 r i = .ok x → JuliaLean.Promotion.Fl.isfinite x = true →
      member64 x r = .ok true

def BroadcastAddConsistencyReasonable : Prop :=
  BroadcastIndexConsistencyReasonable .rightAdd ∧
    BroadcastIndexConsistencyReasonable .leftAdd

def BroadcastSubConsistencyReasonable : Prop :=
  BroadcastIndexConsistencyReasonable .rightSub ∧
    BroadcastIndexConsistencyReasonable .leftSub

def BroadcastMulConsistencyReasonable : Prop :=
  BroadcastIndexConsistencyReasonable .rightMul ∧
    BroadcastIndexConsistencyReasonable .leftMul

def SmallAddF16Reasonable : Prop := SmallBroadcastIndexConsistencyReasonable .f16 .rightAdd
def SmallSubF16Reasonable : Prop := SmallBroadcastIndexConsistencyReasonable .f16 .rightSub
def SmallMulF16Reasonable : Prop := SmallBroadcastIndexConsistencyReasonable .f16 .rightMul
def SmallAddF32Reasonable : Prop := SmallBroadcastIndexConsistencyReasonable .f32 .rightAdd
def SmallSubF32Reasonable : Prop := SmallBroadcastIndexConsistencyReasonable .f32 .rightSub
def SmallMulF32Reasonable : Prop := SmallBroadcastIndexConsistencyReasonable .f32 .rightMul

theorem MultiplyIndexConsistencyReasonable_weaken :
    MultiplyIndexConsistency → MultiplyIndexConsistencyReasonable := by
  intro h a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hu hv huf hvf
  apply h a d c n r s ha hd hc hr hs i u v hi hu hv huf hvf

theorem MembershipContainsIndexedValuesReasonable_weaken :
    MembershipContainsIndexedValues → MembershipContainsIndexedValuesReasonable := by
  intro h a d n r _ _ _ ha hd hr i x _ hi hx hxf
  apply h a d n r ha hd hr i x hi hx hxf

theorem BroadcastAddConsistencyReasonable_weaken :
    BroadcastAddConsistency → BroadcastAddConsistencyReasonable := by
  intro h
  apply And.intro
  · intro a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hu hv huf hvf
    apply h.1 a d c n r s ha hd hc hr hs i u v hi hu hv huf hvf
  · intro a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hu hv huf hvf
    apply h.2 a d c n r s ha hd hc hr hs i u v hi hu hv huf hvf

theorem BroadcastSubConsistencyReasonable_weaken :
    BroadcastSubConsistency → BroadcastSubConsistencyReasonable := by
  intro h
  apply And.intro
  · intro a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hu hv huf hvf
    apply h.1 a d c n r s ha hd hc hr hs i u v hi hu hv huf hvf
  · intro a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hu hv huf hvf
    apply h.2 a d c n r s ha hd hc hr hs i u v hi hu hv huf hvf

theorem BroadcastMulConsistencyReasonable_weaken :
    BroadcastMulConsistency → BroadcastMulConsistencyReasonable := by
  intro h
  apply And.intro
  · intro a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hu hv huf hvf
    apply h.1 a d c n r s ha hd hc hr hs i u v hi hu hv huf hvf
  · intro a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hu hv huf hvf
    apply h.2 a d c n r s ha hd hc hr hs i u v hi hu hv huf hvf

theorem SmallAddF16Reasonable_weaken : SmallAddF16 → SmallAddF16Reasonable := by
  intro h a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hj hu hv huf hvf
  apply h a d c n r s ha hd hc hr hs i u v hi hj hu hv huf hvf

theorem SmallSubF16Reasonable_weaken : SmallSubF16 → SmallSubF16Reasonable := by
  intro h a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hj hu hv huf hvf
  apply h a d c n r s ha hd hc hr hs i u v hi hj hu hv huf hvf

theorem SmallMulF16Reasonable_weaken : SmallMulF16 → SmallMulF16Reasonable := by
  intro h a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hj hu hv huf hvf
  apply h a d c n r s ha hd hc hr hs i u v hi hj hu hv huf hvf

theorem SmallAddF32Reasonable_weaken : SmallAddF32 → SmallAddF32Reasonable := by
  intro h a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hj hu hv huf hvf
  apply h a d c n r s ha hd hc hr hs i u v hi hj hu hv huf hvf

theorem SmallSubF32Reasonable_weaken : SmallSubF32 → SmallSubF32Reasonable := by
  intro h a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hj hu hv huf hvf
  apply h a d c n r s ha hd hc hr hs i u v hi hj hu hv huf hvf

theorem SmallMulF32Reasonable_weaken : SmallMulF32 → SmallMulF32Reasonable := by
  intro h a d c n r s _ _ _ _ ha hd hc hr hs i u v _ hi hj hu hv huf hvf
  apply h a d c n r s ha hd hc hr hs i u v hi hj hu hv huf hvf

theorem MultiplyIndexConsistencyReasonable_refuted : ¬ MultiplyIndexConsistencyReasonable := by
  intro h
  have hc := h decimalTenth decimalTenth scalarThree (int64 3)
    decimalRange scaledDecimalRange
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    decimalRangeConstructed scaledDecimalRangeConstructed
    (int64 1) decimalTenth (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
    (by decide) (by unfold InBounds; decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hn : ¬ SameNumber (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
      (JuliaLean.base.float.mul_IEEEFloat scalarThree decimalTenth) := by
    unfold SameNumber
    decide
  exact hn hc

theorem MembershipContainsIndexedValuesReasonable_refuted :
    ¬ MembershipContainsIndexedValuesReasonable := by
  intro h
  have hc := h one64 narrowStep (int64 2) narrowRange
    (by decide) (by decide) (by decide) (by decide) (by decide)
    narrowRangeConstructed (int64 2) nextOne64
    (by decide) (by unfold InBounds; decide) narrowRangeLast (by decide)
  rw [narrowRangeMembership] at hc
  cases hc

theorem BroadcastAddConsistencyReasonable_refuted : ¬ BroadcastAddConsistencyReasonable := by
  intro h
  have hc := h.1 decimalTenth decimalTenth decimalTenth (int64 3)
    decimalRange addedDecimalRange
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    decimalRangeConstructed (by decide +kernel) (int64 2)
    (JuliaLean.Promotion.Fl.ofBits 0x3fc999999999999a)
    (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
    (by decide) (by unfold InBounds; decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hn : ¬ SameNumber (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
    (scalarOp .f64 .rightAdd (JuliaLean.Promotion.Fl.ofBits 0x3fc999999999999a) decimalTenth) := by
    unfold SameNumber
    decide
  exact hn hc

theorem BroadcastSubConsistencyReasonable_refuted : ¬ BroadcastSubConsistencyReasonable := by
  intro h
  have hc := h.1 decimalTenth decimalTenth decimalTenth (int64 3)
    decimalRange subtractedDecimalRange
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    decimalRangeConstructed (by decide +kernel) (int64 1) decimalTenth
    (JuliaLean.Promotion.Fl.ofBits 0xbc5999999999999a)
    (by decide) (by unfold InBounds; decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hn : ¬ SameNumber (JuliaLean.Promotion.Fl.ofBits 0xbc5999999999999a)
    (scalarOp .f64 .rightSub decimalTenth decimalTenth) := by
    unfold SameNumber
    decide
  exact hn hc

theorem BroadcastMulConsistencyReasonable_refuted : ¬ BroadcastMulConsistencyReasonable := by
  intro h
  have hc := h.1 decimalTenth decimalTenth scalarThree (int64 3)
    decimalRange broadcastMultipliedDecimalRange
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    decimalRangeConstructed (by decide +kernel) (int64 1) decimalTenth
    (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
    (by decide) (by unfold InBounds; decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hn : ¬ SameNumber (JuliaLean.Promotion.Fl.ofBits 0x3fd3333333333333)
    (scalarOp .f64 .rightMul decimalTenth scalarThree) := by
    unfold SameNumber
    decide
  exact hn hc

theorem SmallAddF16Reasonable_refuted : ¬ SmallAddF16Reasonable := by
  exact smallReasonableRefutation .f16 .rightAdd
    (JuliaLean.Promotion.Fl.ofBits 0x2e66) (JuliaLean.Promotion.Fl.ofBits 0x2e66)
    (JuliaLean.Promotion.Fl.ofBits 0x2e66) (int64 3) (smallDecimalRange .f16)
    (smallShiftWitness .f16 .rightAdd (JuliaLean.Promotion.Fl.ofBits 0x2e66))
    (int64 2) (JuliaLean.Promotion.Fl.ofBits 0x3266) (JuliaLean.Promotion.Fl.ofBits 0x34cd)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem SmallSubF16Reasonable_refuted : ¬ SmallSubF16Reasonable := by
  exact smallReasonableRefutation .f16 .rightSub
    (JuliaLean.Promotion.Fl.ofBits 0x2e66) (JuliaLean.Promotion.Fl.ofBits 0x2e66)
    (JuliaLean.Promotion.Fl.ofBits 0x2e66) (int64 3) (smallDecimalRange .f16)
    (smallShiftWitness .f16 .rightSub (JuliaLean.Promotion.Fl.ofBits 0x2e66))
    (int64 1) (JuliaLean.Promotion.Fl.ofBits 0x2e66) (JuliaLean.Promotion.Fl.ofBits 0x019a)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem SmallMulF16Reasonable_refuted : ¬ SmallMulF16Reasonable := by
  exact smallReasonableRefutation .f16 .rightMul
    (JuliaLean.Promotion.Fl.ofBits 0x2e66) (JuliaLean.Promotion.Fl.ofBits 0x2e66)
    (JuliaLean.Promotion.Fl.ofBits 0x4200) (int64 3) (smallDecimalRange .f16)
    (smallMulWitness .f16)
    (int64 3) (JuliaLean.Promotion.Fl.ofBits 0x34cd) (JuliaLean.Promotion.Fl.ofBits 0x3b33)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem SmallAddF32Reasonable_refuted : ¬ SmallAddF32Reasonable := by
  exact smallReasonableRefutation .f32 .rightAdd
    (JuliaLean.Promotion.Fl.ofBits 0) (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd)
    (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd) (int64 7) zeroTenthRange32 shiftedZeroTenthRange32
    (int64 7) (JuliaLean.Promotion.Fl.ofBits 0x3f19999a) (JuliaLean.Promotion.Fl.ofBits 0x3f333333)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem SmallSubF32Reasonable_refuted : ¬ SmallSubF32Reasonable := by
  exact smallReasonableRefutation .f32 .rightSub
    (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd) (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd)
    (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd) (int64 3) (smallDecimalRange .f32)
    (smallShiftWitness .f32 .rightSub (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd))
    (int64 1) (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd) (JuliaLean.Promotion.Fl.ofBits 0xb0cccccd)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem SmallMulF32Reasonable_refuted : ¬ SmallMulF32Reasonable := by
  exact smallReasonableRefutation .f32 .rightMul
    (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd) (JuliaLean.Promotion.Fl.ofBits 0x3dcccccd)
    (JuliaLean.Promotion.Fl.ofBits 0x40400000) (int64 3) (smallDecimalRange .f32)
    (smallMulWitness .f32)
    (int64 3) (JuliaLean.Promotion.Fl.ofBits 0x3e99999a) (JuliaLean.Promotion.Fl.ofBits 0x3f666666)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- ReverseIndexConsistencyReasonable and its weakening theorem are already supplied
-- by gaps/operations.lean. They are reused without changing their statements.



def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-ops-constructor-shape", juliaFile := "base/range.jl",
    juliaFns := ["StepRangeLen{Float64,TwicePrecision{Float64},TwicePrecision{Float64},Int64}"],
    statement := "Successful construction preserves the requested length and reference index.",
    source := "base/range.jl:533-542; counted array representation invariant",
    status := .proven, prop := ``ConstructorPreservesShape, thm := some ``constructorPreservesShape },
  { id := "gaps-ops-start-step-length", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range_start_step_length(::IEEEFloat,::IEEEFloat,::Integer)"],
    statement := "Every successful Float64 start-step-length range has exactly the requested length.",
    source := "base/twiceprecision.jl:449-466; the documented length keyword",
    status := .proven, prop := ``StartStepPreservesLength, thm := some ``startStepPreservesLength },
  { id := "gaps-ops-reverse-length", juliaFile := "base/range.jl",
    juliaFns := ["reverse(::StepRangeLen)"],
    statement := "Successful reversal preserves the number of elements, including length zero.",
    source := "base/range.jl:1446-1452; reverse array invariant",
    status := .proven, prop := ``ReversePreservesLength, thm := some ``reversePreservesLength },
  { id := "gaps-ops-multiply-length", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["*(::Real, ::StepRangeLen{<:Real,<:TwicePrecision})"],
    statement := "Successful scalar multiplication preserves length and reference index.",
    source := "base/twiceprecision.jl:535-537; array-scalar shape invariant",
    status := .proven, prop := ``MultiplyPreservesLength, thm := some ``multiplyPreservesLength },
  { id := "gaps-ops-divide-length", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["/(::StepRangeLen{<:Real,<:TwicePrecision}, ::Real)"],
    statement := "Successful scalar division preserves length and reference index.",
    source := "base/twiceprecision.jl:538-539; array-scalar shape invariant",
    status := .proven, prop := ``DividePreservesLength, thm := some ``dividePreservesLength },
  { id := "gaps-ops-indexing-domain", juliaFile := "base/range.jl",
    juliaFns := ["getindex(::StepRangeLen, ::Int64)"],
    statement := "Checked Float64 scalar indexing succeeds exactly at mathematical indices 1 through length.",
    source := "base/range.jl:952-956; AbstractArray scalar indexing invariant",
    status := .proven, prop := ``IndexingDomain, thm := some ``indexingDomain },
  { id := "gaps-ops-first-last-indexing", juliaFile := "base/range.jl",
    juliaFns := ["first(::StepRangeLen)", "last(::StepRangeLen)", "getindex(::StepRangeLen, ::Int64)"],
    statement := "For every nonempty Float64 counted range, first and last agree with checked endpoint indexing.",
    source := "base/range.jl:869,878,951-955; AbstractRange endpoint invariant",
    status := .proven, prop := ``FirstLastIndexing, thm := some ``firstLastIndexing },
  { id := "gaps-ops-empty-indexing", juliaFile := "base/range.jl",
    juliaFns := ["getindex(::StepRangeLen, ::Int64)"],
    statement := "Every scalar Int64 index into a length-zero range produces BoundsError.",
    source := "base/range.jl:952-956; empty AbstractArray invariant",
    status := .proven, prop := ``EmptyIndexing, thm := some ``emptyIndexing },
  { id := "gaps-ops-negation-length", juliaFile := "base/range.jl",
    juliaFns := ["-(::StepRangeLen)"],
    statement := "Successful unary negation preserves length and reference index.",
    source := "base/range.jl:1323-1324; unary array operation shape invariant",
    status := .proven, prop := ``NegationPreservesLength, thm := some ``negationPreservesLength },
  { id := "gaps-ops-multiply-index", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.MultiplyIndexConsistencyReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.MultiplyIndexConsistencyReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.MultiplyIndexConsistencyReasonable_refuted,
    issue := "none found (JuliaLang/julia issues and PRs: TwicePrecision StepRangeLen broadcast; StepRangeLen broadcast rounding; TwicePrecision range multiplication precision)",
    juliaFns := ["*(::Real, ::StepRangeLen{<:Real,<:TwicePrecision})", "getindex"],
    statement := "For finite inputs and finite observed values, multiplying then indexing agrees numerically with indexing then multiplying.",
    source := "Array-scalar observational consistency conjecture, base/twiceprecision.jl:535-537",
    status := .refuted, prop := ``MultiplyIndexConsistency, thm := some ``multiplyIndexConsistencyRefuted,
    notes := "Witness range(0.1; step=0.1, length=3), scalar 3.0, index 1: the range product is 0.3, whereas 3.0*r[1] is 0.30000000000000004. This stronger observational contract is false because the range retains compensated information. See repro/gaps-ops-multiply-index.jl." },
  { id := "gaps-ops-membership-index", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.MembershipContainsIndexedValuesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.MembershipContainsIndexedValuesReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.MembershipContainsIndexedValuesReasonable_refuted,
    issue := "none found (queries: range membership Float16 Float32 LinRange; StepRangeLen indexed value in range false; see bugs/gaps-ops-membership-index.yaml)",
    juliaFns := ["in(::Real,::AbstractRange{<:Real})", "getindex(::StepRangeLen,::Int64)"],
    statement := "Every finite value obtained at a valid index of a finite-input start-step-length range is recognized by membership.",
    source := "base/range.jl:1475-1484; collection membership invariant",
    status := .refuted, prop := ``MembershipContainsIndexedValues,
    thm := some ``membershipContainsIndexedValuesRefuted,
    notes := "range(1.0; step=1.2e-16, length=2) has r[2]=nextfloat(1.0), but r[2] in r is false: the rounded quotient selects index 3. Both stored elements are distinct. See repro/gaps-ops-membership-index.jl." },
  { id := "gaps-ops-broadcast-shape", juliaFile := "base/broadcast.jl",
    juliaFns := ["broadcasted(+,r,c)", "broadcasted(+,c,r)", "broadcasted(-,r,c)", "broadcasted(-,c,r)", "broadcasted(*,r,c)", "broadcasted(*,c,r)"],
    statement := "Successful Float64 scalar addition, subtraction, and multiplication broadcasts preserve length and reference index.",
    source := "base/broadcast.jl:1192-1195,1206-1209,1216-1217,1223-1224; broadcast shape invariant",
    status := .proven, prop := ``BroadcastPreservesShape, thm := some ``broadcastPreservesShape },
  { id := "gaps-ops-broadcast-add", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.BroadcastAddConsistencyReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.BroadcastAddConsistencyReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.BroadcastAddConsistencyReasonable_refuted,
    issue := "none found (JuliaLang/julia issues and PRs: TwicePrecision StepRangeLen broadcast; StepRangeLen broadcast rounding; TwicePrecision range multiplication precision)",
    juliaFns := ["broadcasted(+,r,c)", "broadcasted(+,c,r)"],
    statement := "Broadcasting scalar addition in either order agrees with applying rounded scalar addition after indexing.",
    source := "base/broadcast.jl:1192-1195; elementwise broadcast consistency candidate",
    status := .refuted, prop := ``BroadcastAddConsistency, thm := some ``broadcastAddConsistencyRefuted,
    notes := "r=range(0.1;step=0.1,length=3), c=0.1, i=2: (r .+ c)[i]=0.3 whereas r[i]+c=0.30000000000000004. The compensated representation changes numerical staging." },
  { id := "gaps-ops-broadcast-sub", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.BroadcastSubConsistencyReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.BroadcastSubConsistencyReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.BroadcastSubConsistencyReasonable_refuted,
    issue := "none found (JuliaLang/julia issues and PRs: TwicePrecision StepRangeLen broadcast; StepRangeLen broadcast rounding; TwicePrecision range multiplication precision)",
    juliaFns := ["broadcasted(-,r,c)", "broadcasted(-,c,r)"],
    statement := "Broadcasting scalar subtraction in either order agrees with applying rounded scalar subtraction after indexing.",
    source := "base/broadcast.jl:1206-1209; elementwise broadcast consistency candidate",
    status := .refuted, prop := ``BroadcastSubConsistency, thm := some ``broadcastSubConsistencyRefuted,
    notes := "r=range(0.1;step=0.1,length=3), c=0.1, i=1: (r .- c)[i]=-5.551115123125783e-18 whereas r[i]-c=0.0. Decimal high/low storage retains the residual." },
  { id := "gaps-ops-broadcast-mul", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.BroadcastMulConsistencyReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.BroadcastMulConsistencyReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.BroadcastMulConsistencyReasonable_refuted,
    issue := "none found (JuliaLang/julia issues and PRs: TwicePrecision StepRangeLen broadcast; StepRangeLen broadcast rounding; TwicePrecision range multiplication precision)",
    juliaFns := ["broadcasted(*,r,c)", "broadcasted(*,c,r)"],
    statement := "Broadcasting scalar multiplication in either order agrees with applying rounded scalar multiplication after indexing.",
    source := "base/broadcast.jl:1216-1217,1223-1224; elementwise broadcast consistency candidate",
    status := .refuted, prop := ``BroadcastMulConsistency, thm := some ``broadcastMulConsistencyRefuted,
    notes := "r=range(0.1;step=0.1,length=3), c=3.0, i=1: (r .* c)[i]=0.3 whereas r[i]*c=0.30000000000000004. This broadcast path is distinct from the direct scalar multiplication path." },
  { id := "gaps-ops-small-broadcast-shape", juliaFile := "base/broadcast.jl",
    juliaFns := ["broadcasted(+,r,x)", "broadcasted(-,r,x)", "broadcasted(*,r,x)"],
    statement := "For Float16 and Float32 ranges with a scalar of the element type, all six scalar broadcast orders preserve length and offset.",
    source := "base/broadcast.jl:1192-1195,1206-1209,1216-1217,1223-1224; shape invariant",
    status := .proven, prop := ``SmallBroadcastPreservesShape, thm := some ``smallBroadcastPreservesShape },
  { id := "gaps-ops-float16-add", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallAddF16Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallAddF16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallAddF16Reasonable_refuted,
    issue := "none found (JuliaLang/julia issues and PRs: TwicePrecision StepRangeLen broadcast; StepRangeLen broadcast rounding; TwicePrecision range multiplication precision)",
    juliaFns := ["broadcasted(+,::StepRangeLen{Float16},::Float16)"],
    statement := "Float16 range-scalar broadcast + agrees numerically with scalar + after indexing.",
    source := "base/broadcast.jl:1192-1195,1206-1209,1216-1217,1223-1224; elementwise broadcast consistency candidate",
    status := .refuted, prop := ``SmallAddF16, thm := some ``smallAddF16Refuted,
    notes := "T=Float16, r=range(T(0.1);step=T(0.1),length=3), c=T(0.1), i=2: 0x34cd versus elementwise 0x34cc. Stored Float64 values and output element rounding use different stages." },
  { id := "gaps-ops-float16-sub", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallSubF16Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallSubF16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallSubF16Reasonable_refuted,
    issue := "none found (JuliaLang/julia issues and PRs: TwicePrecision StepRangeLen broadcast; StepRangeLen broadcast rounding; TwicePrecision range multiplication precision)",
    juliaFns := ["broadcasted(-,::StepRangeLen{Float16},::Float16)"],
    statement := "Float16 range-scalar broadcast - agrees numerically with scalar - after indexing.",
    source := "base/broadcast.jl:1192-1195,1206-1209,1216-1217,1223-1224; elementwise broadcast consistency candidate",
    status := .refuted, prop := ``SmallSubF16, thm := some ``smallSubF16Refuted,
    notes := "T=Float16, same decimal range, c=T(0.1), i=1: nonzero 0x019a versus zero. Stored Float64 values and output element rounding use different stages." },
  { id := "gaps-ops-float16-mul", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallMulF16Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallMulF16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallMulF16Reasonable_refuted,
    issue := "none found (JuliaLang/julia issues and PRs: TwicePrecision StepRangeLen broadcast; StepRangeLen broadcast rounding; TwicePrecision range multiplication precision)",
    juliaFns := ["broadcasted(*,::StepRangeLen{Float16},::Float16)"],
    statement := "Float16 range-scalar broadcast * agrees numerically with scalar * after indexing.",
    source := "base/broadcast.jl:1192-1195,1206-1209,1216-1217,1223-1224; elementwise broadcast consistency candidate",
    status := .refuted, prop := ``SmallMulF16, thm := some ``smallMulF16Refuted,
    notes := "T=Float16, same decimal range, c=T(3), i=3: 0x3b33 versus 0x3b34. Stored Float64 values and output element rounding use different stages." },
  { id := "gaps-ops-float32-add", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallAddF32Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallAddF32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallAddF32Reasonable_refuted,
    issue := "none found (JuliaLang/julia issues and PRs: TwicePrecision StepRangeLen broadcast; StepRangeLen broadcast rounding; TwicePrecision range multiplication precision)",
    juliaFns := ["broadcasted(+,::StepRangeLen{Float32},::Float32)"],
    statement := "Float32 range-scalar broadcast + agrees numerically with scalar + after indexing.",
    source := "base/broadcast.jl:1192-1195,1206-1209,1216-1217,1223-1224; elementwise broadcast consistency candidate",
    status := .refuted, prop := ``SmallAddF32, thm := some ``smallAddF32Refuted,
    notes := "r=range(0.0f0;step=0.1f0,length=7), c=0.1f0, i=7: 0x3f333333 versus 0x3f333334. Stored Float64 values and output element rounding use different stages." },
  { id := "gaps-ops-float32-sub", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallSubF32Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallSubF32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallSubF32Reasonable_refuted,
    issue := "none found (JuliaLang/julia issues and PRs: TwicePrecision StepRangeLen broadcast; StepRangeLen broadcast rounding; TwicePrecision range multiplication precision)",
    juliaFns := ["broadcasted(-,::StepRangeLen{Float32},::Float32)"],
    statement := "Float32 range-scalar broadcast - agrees numerically with scalar - after indexing.",
    source := "base/broadcast.jl:1192-1195,1206-1209,1216-1217,1223-1224; elementwise broadcast consistency candidate",
    status := .refuted, prop := ``SmallSubF32, thm := some ``smallSubF32Refuted,
    notes := "T=Float32, r=range(T(0.1);step=T(0.1),length=3), c=T(0.1), i=1: nonzero 0xb0cccccd versus zero. Stored Float64 values and output element rounding use different stages." },
  { id := "gaps-ops-float32-mul", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallMulF32Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallMulF32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.Operations.SmallMulF32Reasonable_refuted,
    issue := "none found (JuliaLang/julia issues and PRs: TwicePrecision StepRangeLen broadcast; StepRangeLen broadcast rounding; TwicePrecision range multiplication precision)",
    juliaFns := ["broadcasted(*,::StepRangeLen{Float32},::Float32)"],
    statement := "Float32 range-scalar broadcast * agrees numerically with scalar * after indexing.",
    source := "base/broadcast.jl:1192-1195,1206-1209,1216-1217,1223-1224; elementwise broadcast consistency candidate",
    status := .refuted, prop := ``SmallMulF32, thm := some ``smallMulF32Refuted,
    notes := "T=Float32, same decimal range, c=T(3), i=3: 0x3f666666 versus 0x3f666667. Stored Float64 values and output element rounding use different stages." },
  { id := "gaps-ops-reverse-index", juliaFile := "base/range.jl",
    juliaFns := ["reverse(::StepRangeLen)", "getindex"],
    statement := "Finite indexed values of successful reversal equal the values at corresponding reversed mathematical indices.",
    source := "base/range.jl:1446-1452; reverse array invariant",
    status := .proven, prop := ``ReverseIndexConsistency, thm := some ``reverseIndexConsistency,
    rprop := some ``ReverseIndexConsistencyReasonable, rweaken := some ``ReverseIndexConsistencyReasonable_weaken,
    rstatus := .proven, rthm := some ``reverseIndexConsistencyReasonable,
    notes := "Complementary Int64 offsets are exact negatives (Spec.reverseOffsetDifference). For nonzero relative offsets, both factors of shift_hi and shift_lo negate simultaneously so add12Same and the compensated sum are bit-identical; for zero relative offset, abs(±0) > abs(ref.hi) is false so canonicalize2 produces either identical nonzero sums or two signed zeros." }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.Operations
