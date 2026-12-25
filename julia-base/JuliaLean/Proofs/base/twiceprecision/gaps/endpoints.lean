import JuliaLean.Proofs.base.twiceprecision.gaps.dispatch.public
import JuliaLean.Proofs.base.twiceprecision.gaps.common
import JuliaLean.Proofs.base.twiceprecision.gaps.search
import JuliaLean.Reasonable

/-! Endpoint contracts and the explicit high-product indexing invariant.
The separate Search module refutes the strict correctly-rounded candidates.
No numerical error tolerance is invented: the supplied documentation does not
give a universal ulp allowance for these ranges. -/

namespace JuliaLean.Proofs.base.twiceprecision.gaps.Endpoints

open JuliaLean JuliaLean.base.float JuliaLean.base.range JuliaLean.base.twiceprecision
open JuliaLean.Promotion (Fl)
set_option exponentiation.threshold 2048

abbrev I64 := JInt .i64

abbrev FiniteFields (r : SRLF64) : Prop :=
  Spec.finite r.ref.hi ∧ Spec.finite r.ref.lo ∧
  Spec.finite r.step.hi ∧ Spec.finite r.step.lo

/-- Numerical endpoint equality identifies the two signs of zero. -/
def StartEndpointExact : Prop :=
  ∀ (a st : F64) (n : I64) (r : SRLF64),
    Spec.finite a → Spec.finite st → 1 ≤ n.val →
    Dispatch.Public.rangeStartStepLengthF64 a st n = .ok r →
    Spec.sameResult (srlFirstF64 r) a

def StopEndpointExact : Prop :=
  ∀ (st stop : F64) (n : I64) (r : SRLF64),
    Spec.finite st → Spec.finite stop → 1 ≤ n.val →
    Dispatch.Public.rangeStepStopLengthF64 st stop n = .ok r →
    Spec.sameResult (srlLastF64 r) stop

/-- Includes the source's first/last convention for length zero. Constructor
success handles the rule that singleton endpoints must agree. -/
def BothEndpointsExact : Prop :=
  ∀ (a b : F64) (n : I64) (r : SRLF64),
    Spec.finite a → Spec.finite b → 0 ≤ n.val →
    Dispatch.Public.rangeStartStopLengthF64 a b n = .ok r →
    Spec.sameResult (srlFirstF64 r) a ∧ Spec.sameResult (srlLastF64 r) b

/-- The premise explicitly stated above indexing at twiceprecision.jl:479.
The mathematical difference is used only in this independent specification. -/
def HighProductExact : Prop :=
  ∀ (a st : F64) (n i : I64) (r : SRLF64),
    Spec.finite a → Spec.finite st →
    Dispatch.Public.rangeStartStepLengthF64 a st n = .ok r →
    FiniteFields r → Spec.validIndex n i →
    Spec.eqQ
      (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub i r.offset)) r.step.hi).toRat
      (Spec.mulInt r.step.hi.toRat (i.val - r.offset.val))

def decimalTenth : F64 := Spec.literal .f64 1 10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem publicBillionRange :
    Dispatch.Public.rangeStartStepLengthF64 decimalTenth decimalTenth (Spec.i64 1000000000) =
      .ok Search.billionRange := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem highProductExact_refuted : ¬ HighProductExact := by
  intro h
  have claimed := h decimalTenth decimalTenth (Spec.i64 1000000000)
    (Spec.i64 999999999) Search.billionRange (by decide) (by decide)
    publicBillionRange (by decide) (by decide)
  have mismatch : ¬ Spec.eqQ
      (mul_IEEEFloat
        (floatOfInt .f64 (JuliaLean.base.int.sub (Spec.i64 999999999)
          Search.billionRange.offset)) Search.billionRange.step.hi).toRat
      (Spec.mulInt Search.billionRange.step.hi.toRat
        ((Spec.i64 999999999).val - Search.billionRange.offset.val)) := by decide
  exact mismatch claimed

def subnormalEndpointRange : SRLF64 :=
  ⟨⟨Fl.zero false, Fl.zero false⟩, ⟨Fl.zero false, Fl.zero false⟩,
    Spec.i64 3, Spec.i64 1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem subnormalEndpoint_constructed :
    Dispatch.Public.rangeStartStopLengthF64 (Fl.zero false) (Fl.ofBits 1) (Spec.i64 3) =
      .ok subnormalEndpointRange := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem subnormalEndpoint_last :
    srlLastF64 subnormalEndpointRange = .ok (Fl.zero false) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem bothEndpointsExact_refuted : ¬ BothEndpointsExact := by
  intro h
  have claimed := h (Fl.zero false) (Fl.ofBits 1) (Spec.i64 3)
    subnormalEndpointRange (by decide) (by decide) (by decide) subnormalEndpoint_constructed
  have hlast := claimed.2
  rw [subnormalEndpoint_last, Spec.sameResult_ok] at hlast
  have mismatch : ¬ Spec.numEq (Fl.zero false : F64) (Fl.ofBits 1) := by decide
  exact mismatch hlast

open JuliaLean.Reasonable (ReasonableFl ReasonableJInt)

def StartEndpointExactReasonable : Prop :=
  ∀ (a st : F64) (n : I64) (r : SRLF64),
    ReasonableFl a → ReasonableFl st → ReasonableJInt n →
    Spec.finite a → Spec.finite st → 1 ≤ n.val →
    Dispatch.Public.rangeStartStepLengthF64 a st n = .ok r →
    Spec.sameResult (srlFirstF64 r) a

theorem startEndpointExactReasonable_weaken : StartEndpointExact → StartEndpointExactReasonable :=
  fun h a st n r _ _ _ => h a st n r

def StopEndpointExactReasonable : Prop :=
  ∀ (st stop : F64) (n : I64) (r : SRLF64),
    ReasonableFl st → ReasonableFl stop → ReasonableJInt n →
    Spec.finite st → Spec.finite stop → 1 ≤ n.val →
    Dispatch.Public.rangeStepStopLengthF64 st stop n = .ok r →
    Spec.sameResult (srlLastF64 r) stop

theorem stopEndpointExactReasonable_weaken : StopEndpointExact → StopEndpointExactReasonable :=
  fun h st stop n r _ _ _ => h st stop n r

private def endpointWitness : F64 := Spec.literal .f64 1234567 1701
private def endpointStepWitness : F64 := Spec.literal .f64 (-37) 10000001
private def endpointLengthWitness : I64 := Spec.i64 268435457
private def roundedEndpointWitness : F64 := Fl.ofBits 0x4086ae4fc3ccd482

private theorem endpointMismatch {c : JlX SRLF64} {get : SRLF64 → JlX F64} {a b : F64}
    (hr : c.bind get = .ok b) (hne : ¬ Spec.numEq b a)
    (h : ∀ r, c = .ok r → Spec.sameResult (get r) a) : False := by
  cases hc : c with
  | error e => rw [hc] at hr; cases hr
  | ok r =>
    have he : get r = .ok b := by simpa [hc, Except.bind] using hr
    exact hne ((Spec.sameResult_ok b a).mp (he ▸ h r hc))

theorem startEndpointExactReasonable_refuted : ¬ StartEndpointExactReasonable := by
  intro h
  apply endpointMismatch
    (c := Dispatch.Public.rangeStartStepLengthF64 endpointWitness endpointStepWitness endpointLengthWitness)
    (get := srlFirstF64) (a := endpointWitness) (b := roundedEndpointWitness)
  · decide +kernel
  · decide +kernel
  · intro r hr
    exact h _ _ _ r (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hr

theorem stopEndpointExactReasonable_refuted : ¬ StopEndpointExactReasonable := by
  intro h
  apply endpointMismatch
    (c := Dispatch.Public.rangeStepStopLengthF64 (neg_IEEEFloat endpointStepWitness)
      endpointWitness endpointLengthWitness)
    (get := srlLastF64) (a := endpointWitness) (b := roundedEndpointWitness)
  · decide +kernel
  · decide +kernel
  · intro r hr
    exact h _ _ _ r (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hr

theorem startEndpointExact_refuted : ¬ StartEndpointExact :=
  fun h => startEndpointExactReasonable_refuted (startEndpointExactReasonable_weaken h)

theorem stopEndpointExact_refuted : ¬ StopEndpointExact :=
  fun h => stopEndpointExactReasonable_refuted (stopEndpointExactReasonable_weaken h)

def BothEndpointsExactReasonable : Prop :=
  ∀ (a b : F64) (n : I64) (r : SRLF64),
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    Spec.finite a → Spec.finite b → 0 ≤ n.val →
    Dispatch.Public.rangeStartStopLengthF64 a b n = .ok r →
    Spec.sameResult (srlFirstF64 r) a ∧ Spec.sameResult (srlLastF64 r) b

theorem bothEndpointsExactReasonable_weaken : BothEndpointsExact → BothEndpointsExactReasonable :=
  fun h a b n r _ _ _ => h a b n r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bothEndpointsExactReasonable_refuted : ¬ BothEndpointsExactReasonable := by
  intro h
  let start : F64 := Fl.ofBits 0x3fe48913ae512d6c
  let stop : F64 := Fl.ofBits 0x3aeb7a94754d8ef0
  let n := Spec.i64 4
  apply endpointMismatch
    (c := Dispatch.Public.rangeStartStopLengthF64 start stop n)
    (get := srlLastF64) (a := stop) (b := Fl.ofBits 0x3aeb7a94654d8ef0)
  · decide +kernel
  · decide
  · intro r hr
    exact (h _ _ _ r (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hr).2

def HighProductExactReasonable : Prop :=
  ∀ (a st : F64) (n i : I64) (r : SRLF64),
    ReasonableFl a → ReasonableFl st → ReasonableJInt n → ReasonableJInt i →
    Spec.finite a → Spec.finite st →
    Dispatch.Public.rangeStartStepLengthF64 a st n = .ok r →
    FiniteFields r → Spec.validIndex n i →
    Spec.eqQ
      (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub i r.offset)) r.step.hi).toRat
      (Spec.mulInt r.step.hi.toRat (i.val - r.offset.val))

theorem highProductExactReasonable_weaken : HighProductExact → HighProductExactReasonable :=
  fun h a st n i r _ _ _ _ => h a st n i r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem highProductExactReasonable_refuted : ¬ HighProductExactReasonable := by
  intro h
  have claimed := h decimalTenth decimalTenth (Spec.i64 1000000000)
    (Spec.i64 999999999) Search.billionRange
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    publicBillionRange (by decide) (by decide)
  revert claimed
  decide

def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-f64-start-endpoint", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range_start_step_length(::Float64,::Float64,::Int64)"],
    statement := "Successful finite nonempty start/step ranges recover the supplied starting endpoint.",
    source := "base/range.jl:515-522; base/twiceprecision.jl:450-466", status := .refuted,
    prop := ``StartEndpointExact, thm := some ``startEndpointExact_refuted, refutationEvidence := .runtime,
    rprop := some ``StartEndpointExactReasonable, rweaken := some ``startEndpointExactReasonable_weaken,
    rstatus := .refuted, rthm := some ``startEndpointExactReasonable_refuted,
    notes := "For a = 1234567/1701, step = -37/10000001 and length 268435457, first(r) is one ulp above a. The step split is capped at 27 bits." },
  { id := "gaps-f64-stop-endpoint", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range_step_stop_length(::Float64,::Float64,::Int64)"],
    statement := "Successful finite nonempty stop/step ranges recover the supplied stopping endpoint.",
    source := "base/twiceprecision.jl:474-477", status := .refuted,
    prop := ``StopEndpointExact, thm := some ``stopEndpointExact_refuted, refutationEvidence := .runtime,
    rprop := some ``StopEndpointExactReasonable, rweaken := some ``stopEndpointExactReasonable_weaken,
    rstatus := .refuted, rthm := some ``stopEndpointExactReasonable_refuted,
    notes := "For stop = 1234567/1701, step = 37/10000001 and length 268435457, last(r) is one ulp above stop." },
  { id := "gaps-f64-both-endpoints", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range_start_stop_length(::Float64,::Float64,::Int64)"],
    statement := "Successful finite endpoint/length construction preserves first and last, also for length zero.",
    source := "base/twiceprecision.jl:648-668,702-712,737-750", status := .refuted,
    prop := ``BothEndpointsExact,
    thm := some ``bothEndpointsExact_refuted, refutationEvidence := .runtime,
    rprop := some ``BothEndpointsExactReasonable,
    rweaken := some ``bothEndpointsExactReasonable_weaken,
    rstatus := .refuted, rthm := some ``bothEndpointsExactReasonable_refuted,
    notes := "range(0.0,stop=nextfloat(0.0),length=3) constructs a zero-step range: last(r)==0, losing the finite nonzero subnormal endpoint." },
  { id := "gaps-f64-high-product-exact", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["nbitslen", "unsafe_getindex(::StepRangeLen{Float64,<:TwicePrecision,<:TwicePrecision},::Int64)"],
    statement := "High-part multiplication in valid indexing is exact for finite ranges produced by the public start/step constructor.",
    source := "base/twiceprecision.jl:479 explicitly assumes the step high part was split for exact multiplication", status := .refuted,
    refutationEvidence := .runtime, prop := ``HighProductExact,
    thm := some ``highProductExact_refuted,
    rprop := some ``HighProductExactReasonable,
    rweaken := some ``highProductExactReasonable_weaken,
    rstatus := .refuted, rthm := some ``highProductExactReasonable_refuted,
    notes := "range(0.1,step=0.1,length=10^9), index 999999999: high-product error -1/268435456; nbitslen is capped at 27." }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.Endpoints
