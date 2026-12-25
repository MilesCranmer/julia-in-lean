import JuliaLean.Proofs.base.twiceprecision.gaps.dispatch
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.twiceprecision.gaps.Search

open JuliaLean JuliaLean.base.range
open JuliaLean.base.twiceprecision

set_option exponentiation.threshold 2048

abbrev I64 := JInt .i64

def zi (n : Int) : I64 := JuliaLean.base.int.lit .i64 n

/-- Nearest-even IEEE value of the mathematical rational progression specified
by the integer numerator and denominator arguments of `floatrange`.
Unlike evaluating the floating range, this specification performs no rounded
intermediate multiplication or addition. -/
def rationalValue (startN stepN den i : I64) : F64 :=
  JuliaLean.Promotion.Fl.roundRat
    (startN.val + (i.val - 1) * stepN.val) den.val.toNat false

/-- A candidate accuracy contract for all successfully constructed, nonempty
rational Float64 ranges: every valid index rounds the exact rational term once.
The domain includes negative steps and every representable nonnegative length.
The source's splitting invariant motivates this stronger candidate; no claim
that Julia documents universal correctly-rounded arithmetic is required. -/
def RationalIndexCorrectlyRounded : Prop :=
  ∀ startN stepN den len i : I64, ∀ r : SRLF64,
    0 < den.val → 0 ≤ len.val → 1 ≤ i.val → i.val ≤ len.val →
    Dispatch.gridF64 startN stepN len den = .ok r →
    srlGetF64 r i = .ok (rationalValue startN stepN den i)

/-- This range uses the same rational constructor selected by ordinary
`range(0.1; step=0.1, length=1_000_000_000)` on the pinned source. -/
def billionRange : SRLF64 :=
  ⟨⟨JuliaLean.Promotion.Fl.ofBits 0x3fb999999999999a,
      JuliaLean.Promotion.Fl.ofBits 0xbc5999999999999a⟩,
    ⟨JuliaLean.Promotion.Fl.ofBits 0x3fb9999998000000,
      JuliaLean.Promotion.Fl.ofBits 0x3df999999999999a⟩,
    zi 1000000000, zi 1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem billionRange_constructed : Dispatch.gridF64 (zi 1) (zi 1) (zi 1000000000) (zi 10) = .ok billionRange := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem billionRange_index : srlGetF64 billionRange (zi 999999999) =
    .ok (JuliaLean.Promotion.Fl.ofBits 0x4197d783ff999999) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem billionRange_rational : rationalValue (zi 1) (zi 1) (zi 10) (zi 999999999) =
    JuliaLean.Promotion.Fl.ofBits 0x4197d783ff99999a := by
  decide

/-- Finite binary parts are interpreted as exact rational numbers. -/
def sumRat (x y : Int × Nat) : Int × Nat :=
  (x.1 * (y.2 : Int) + y.1 * (x.2 : Int), x.2 * y.2)

/-- The exact affine value of the stored high and low parts. -/
def storedRational (r : SRLF64) (i : I64) : Int × Nat :=
  let a := sumRat r.ref.hi.toRat r.ref.lo.toRat
  let s := sumRat r.step.hi.toRat r.step.lo.toRat
  (a.1 * (s.2 : Int) + (i.val - r.offset.val) * s.1 * (a.2 : Int), a.2 * s.2)

/-- Correct rounding of the exact stored representation, independently of any
choice of short rational approximation for the user's inputs. -/
def StoredIndexCorrectlyRounded : Prop :=
  ∀ startN stepN den len i : I64, ∀ r : SRLF64,
    0 < den.val → 0 ≤ len.val → 1 ≤ i.val → i.val ≤ len.val →
    Dispatch.gridF64 startN stepN len den = .ok r →
    (storedRational r i).1 ≠ 0 →
    srlGetF64 r i = .ok
      (JuliaLean.Promotion.Fl.roundRat (storedRational r i).1
        (storedRational r i).2 false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rationalIndex_refuted : ¬ RationalIndexCorrectlyRounded := by
  intro h
  have hbad := h (zi 1) (zi 1) (zi 10) (zi 1000000000) (zi 999999999)
    billionRange (by decide) (by decide) (by decide) (by decide) billionRange_constructed
  rw [billionRange_index, billionRange_rational] at hbad
  have hne : (Except.ok (JuliaLean.Promotion.Fl.ofBits 0x4197d783ff999999) :
      JlX F64) ≠ .ok (JuliaLean.Promotion.Fl.ofBits 0x4197d783ff99999a) := by decide
  exact hne hbad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem storedIndex_refuted : ¬ StoredIndexCorrectlyRounded := by
  intro h
  have hbad := h (zi 1) (zi 1) (zi 10) (zi 1000000000) (zi 999999999)
    billionRange (by decide) (by decide) (by decide) (by decide) billionRange_constructed
    (by decide)
  have hne : srlGetF64 billionRange (zi 999999999) ≠ .ok
      (JuliaLean.Promotion.Fl.roundRat
        (storedRational billionRange (zi 999999999)).1
        (storedRational billionRange (zi 999999999)).2 false) := by decide
  exact hne hbad

open JuliaLean.Reasonable

def RationalIndexCorrectlyRoundedReasonable : Prop :=
  ∀ startN stepN den len i : I64, ∀ r : SRLF64,
    ReasonableJInt startN → ReasonableJInt stepN → ReasonableJInt den →
    ReasonableJInt len → ReasonableJInt i →
    0 < den.val → 0 ≤ len.val → 1 ≤ i.val → i.val ≤ len.val →
    Dispatch.gridF64 startN stepN len den = .ok r →
    srlGetF64 r i = .ok (rationalValue startN stepN den i)

theorem RationalIndexCorrectlyRoundedReasonable_weaken (h : RationalIndexCorrectlyRounded) :
    RationalIndexCorrectlyRoundedReasonable := fun a b d n i r _ _ _ _ _ => h a b d n i r

set_option maxRecDepth 100000 in
theorem RationalIndexCorrectlyRoundedReasonable_refuted : ¬ RationalIndexCorrectlyRoundedReasonable := by
  intro h
  have bad := h (zi 1) (zi 1) (zi 10) (zi 1000000000) (zi 999999999) billionRange
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) billionRange_constructed
  rw [billionRange_index, billionRange_rational] at bad
  exact (by decide : (Except.ok (JuliaLean.Promotion.Fl.ofBits 0x4197d783ff999999) : JlX F64) ≠
    .ok (JuliaLean.Promotion.Fl.ofBits 0x4197d783ff99999a)) bad

def StoredIndexCorrectlyRoundedReasonable : Prop :=
  ∀ startN stepN den len i : I64, ∀ r : SRLF64,
    ReasonableJInt startN → ReasonableJInt stepN → ReasonableJInt den →
    ReasonableJInt len → ReasonableJInt i →
    0 < den.val → 0 ≤ len.val → 1 ≤ i.val → i.val ≤ len.val →
    Dispatch.gridF64 startN stepN len den = .ok r →
    (storedRational r i).1 ≠ 0 →
    srlGetF64 r i = .ok
      (JuliaLean.Promotion.Fl.roundRat (storedRational r i).1
        (storedRational r i).2 false)

theorem StoredIndexCorrectlyRoundedReasonable_weaken (h : StoredIndexCorrectlyRounded) :
    StoredIndexCorrectlyRoundedReasonable := fun a b d n i r _ _ _ _ _ => h a b d n i r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem StoredIndexCorrectlyRoundedReasonable_refuted : ¬ StoredIndexCorrectlyRoundedReasonable := by
  intro h
  have bad := h (zi 1) (zi 1) (zi 10) (zi 1000000000) (zi 999999999) billionRange
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) billionRange_constructed (by decide)
  have hne : srlGetF64 billionRange (zi 999999999) ≠ .ok
      (JuliaLean.Promotion.Fl.roundRat
        (storedRational billionRange (zi 999999999)).1
        (storedRational billionRange (zi 999999999)).2 false) := by decide
  exact hne bad

def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-search-rational-index-rounding"
    juliaFile := "base/twiceprecision.jl"
    juliaFns := ["floatrange", "getindex(::StepRangeLen)"]
    statement := "Every successful rational Float64 range indexes to the nearest-even rounding of its exact rational progression."
    source := "Candidate strengthened accuracy invariant; base/twiceprecision.jl:183-196, 251-256, 380-394, 480-488."
    status := .refuted
    prop := ``RationalIndexCorrectlyRounded
    thm := some ``rationalIndex_refuted
    rprop := some ``RationalIndexCorrectlyRoundedReasonable, rweaken := some ``RationalIndexCorrectlyRoundedReasonable_weaken
    rstatus := .refuted, rthm := some ``RationalIndexCorrectlyRoundedReasonable_refuted
    notes := "startN=stepN=1, den=10, length=1000000000, index=999999999: 0x4197d783ff999999 instead of 0x4197d783ff99999a. Universal correct rounding is stronger than the documented qualitative accuracy language. The high-part exact-product precondition fails after the split is capped at 27 bits. Runtime check included."
  },
  { id := "gaps-search-stored-index-rounding"
    juliaFile := "base/twiceprecision.jl"
    juliaFns := ["floatrange", "getindex(::StepRangeLen)"]
    statement := "Every valid nonzero term of a successful rational Float64 range correctly rounds the exact value of its stored reference plus displacement times its stored step."
    source := "Candidate strengthened indexing invariant; base/twiceprecision.jl:183-196, 251-256, 480-488."
    status := .refuted
    prop := ``StoredIndexCorrectlyRounded
    thm := some ``storedIndex_refuted
    rprop := some ``StoredIndexCorrectlyRoundedReasonable, rweaken := some ``StoredIndexCorrectlyRoundedReasonable_weaken
    rstatus := .refuted, rthm := some ``StoredIndexCorrectlyRoundedReasonable_refuted
    notes := "Same billion-element range and index; exact rational arithmetic on all four stored binary64 parts rounds upward, while the source's index result is its lower neighbour. This is independent of interpreting input decimals as exact short rationals."
  }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.Search
