import JuliaLean.Proofs.Search.ranges.Search
import JuliaLean.Reasonable

/-!
Additional contracts for the integer StepRange model.  The supplied file already
proves StepRangeColon, StepRangeLength, StepRangeExtrema and membership, and
already refutes ReverseLength, StepSliceLength and intersection contracts.  This
file does not duplicate those properties.  It extends the supplied UnitRangeSum
contract to arbitrary nonzero integer steps.
-/

namespace JuliaLean.Proofs.Search.ranges

open JuliaLean JuliaLean.base.range JuliaLean.Proofs.base.range JuliaLean.Registry JuliaLean.Reasonable
open scoped JuliaLean.Proofs.base.range

namespace StepContracts

set_option maxRecDepth 100000
set_option maxHeartbeats 0

section SumArithmetic

/-- Integer parity adapter used by the supplied UnitRangeSum proof.
Julia source: base/int.jl:181, selected BitInteger method:
```julia
iseven(n::Real) = isinteger(n) && iszero(rem(Integer(n), 2))
```
For the integer model, conversion to Integer is the identity and this remainder
is zero exactly when the mathematical value is divisible by two. -/
local instance {t : IntTy} : JIseven (JInt t) :=
  JuliaLean.Proofs.base.range.instJIsevenJInt (t := t)

/-- Use the supplied source-mirrored integer shift for the `l >> 1` operation.
Julia source: base/int.jl:611-612 (the method is mirrored by `shr_Int`):
```julia
>>(x::BitInteger, y::Int) =
    ifelse(0 <= y, x >> unsigned(y), x << unsigned(-y))
```
-/
local instance {t : IntTy} : JShr (JInt t) JInt64 (JInt t) :=
  JuliaLean.Proofs.base.range.instJShrJIntJInt64 (t := t)

-- Reuse the supplied promoted-subtraction adapter instead of adding a model.
local instance (priority := high) {t : IntTy} :
    HSub (JInt (lenTy t)) JInt64 (JInt (lenTy t)) :=
  JuliaLean.Proofs.base.range.instHSubJIntLenTyJInt64 (t := t)

/-- `sum` returns the sum of all elements (base/reduce.jl, sum docstring).
For `a:s:b`, mathematical enumeration is the independently specified `stepInts`.
Integer wrapping is applied only to the final mathematical sum, in the same
promoted result type documented by the supplied UnitRangeSum contract.  The
number of elements must fit the range length type, since this implementation
uses `length` (base/range.jl:1468-1473).  Constructor success covers precisely
the nonzero-step domain, including empty, descending, and extreme-step ranges.
-/
def StepRangeSum : Prop :=
  ∀ (t : IntTy) (a s b : JInt t) (r : StepRange (JInt t) (JInt t)),
    JColon3.colon a s b = .ok r →
    stepCount a.val s.val b.val ≤ (lenTy t).max →
    (sum_AbstractRange (D := Unit) r).map Subtype.val =
      .ok (wrapInt (lenTy t) (stepInts a.val s.val b.val).sum)

/-- A division-free formula for the independent mathematical progression. -/
theorem sum_progression_two (a s : Int) (m : Nat) :
    2 * ((List.range m).map fun k : Nat => a + (k : Int) * s).sum =
      (m : Int) * (2 * a + (m - 1) * s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    push_cast
    grind

/-- The closed form is proved from independent enumeration and also supports
huge-count counterexamples without materializing lists. -/
theorem sum_stepInts_two (a s b : Int) :
    2 * (stepInts a s b).sum =
      stepCount a s b * (2 * a + (stepCount a s b - 1) * s) := by
  unfold stepInts
  rw [sum_progression_two]
  rw [Int.toNat_of_nonneg (stepCount_nonneg a s b)]

/-- The supplied length theorem supplies a representable length for summation. -/
theorem lengthStep_fits {t : IntTy} (a s b : JInt t)
    (r : StepRange (JInt t) (JInt t)) (hr : JColon3.colon a s b = .ok r)
    (hfit : stepCount a.val s.val b.val ≤ (lenTy t).max) :
    ∃ n : JInt (lenTy t), lengthStep r = .ok n ∧
      n.val = stepCount a.val s.val b.val := by
  have hl := (stepRangeLength_proven t a s b r hr).1
  rw [stepInts_length] at hl
  have hl' := hl hfit
  change (lengthStep r).map Subtype.val = _ at hl'
  cases he : lengthStep r with
  | error e => rw [he] at hl'; cases hl'
  | ok n => rw [he] at hl'; exact ⟨n, rfl, Except.ok.inj hl'⟩

/-- Full-domain modular sum proof: unlike the evaluation search, this covers
arbitrarily large representable ranges without materializing their elements. -/
theorem stepRangeSum_proven : StepRangeSum := by
  intro t a s b r hr hfit
  by_cases hs0 : s.val = 0
  · rw [colon_step_zero a s b hs0] at hr; cases hr
  obtain ⟨l, hc, _, hlv⟩ := colon_step a s b hs0
  rw [hc] at hr; cases hr
  obtain ⟨n, hn, hnv⟩ := lengthStep_fits a s b ⟨a, s, l⟩ hc hfit
  obtain ⟨e1, e2, e3⟩ := pTy_lenTy_cases t
  have hS := sum_stepInts_two a.val s.val b.val
  have hc0 := stepCount_nonneg a.val s.val b.val
  unfold sum_AbstractRange
  simp only [JLength.length, hn, first_step, step_step, bind, Except.bind, pure, Except.pure]
  by_cases he : n.val % 2 = 0
  · simp only [JIseven.iseven, he, decide_true, ite_true, Except.map, Except.ok.injEq]
    simp only [addMixed_iv, mulMixed_iv, lenSub_iv, shr1_val, hnv, jint1_val, e1, e2, e3]
    simp only [IntVal.wrapInt_add_left, IntVal.wrapInt_add_right, IntVal.wrapInt_mul_left,
      IntVal.wrapInt_mul_right]
    apply congrArg
    rw [hnv] at he
    obtain ⟨h, hh⟩ : ∃ h, stepCount a.val s.val b.val = 2 * h :=
      ⟨stepCount a.val s.val b.val / 2, by omega⟩
    rw [hh] at hS ⊢
    rw [show 2 * h / 2 = h by omega]
    grind
  · simp only [JIseven.iseven, he, decide_false, Bool.false_eq_true, ite_false, Except.map, Except.ok.injEq]
    simp only [addMixed_iv, mulMixed_iv, lenSub_iv, shr1_val, hnv, jint1_val, e1, e2, e3]
    simp only [IntVal.wrapInt_add_left, IntVal.wrapInt_add_right, IntVal.wrapInt_mul_left]
    apply congrArg
    rw [hnv] at he
    obtain ⟨h, hh⟩ : ∃ h, stepCount a.val s.val b.val = 2 * h + 1 :=
      ⟨stepCount a.val s.val b.val / 2, by omega⟩
    have hn1 : wrapInt (lenTy t) (2 * h + 1 - 1) = 2 * h := by
      rw [show 2 * h + 1 - 1 = 2 * h by omega]
      exact wrapInt_of_inRange _ _ ⟨by have := min_le_zero (lenTy t); omega, by omega⟩
    rw [hh] at hS ⊢
    rw [hn1, show 2 * h / 2 = h by omega]
    grind

/-- In particular, there is no rounding or avoidable intermediate overflow:
if the mathematical sum is representable, the result is that exact integer. -/
theorem stepRangeSum_exact {t : IntTy} (a s b : JInt t)
    (r : StepRange (JInt t) (JInt t)) (hr : JColon3.colon a s b = .ok r)
    (hcount : stepCount a.val s.val b.val ≤ (lenTy t).max)
    (hsum : (lenTy t).min ≤ (stepInts a.val s.val b.val).sum ∧
      (stepInts a.val s.val b.val).sum ≤ (lenTy t).max) :
    (sum_AbstractRange (D := Unit) r).map Subtype.val =
      .ok (stepInts a.val s.val b.val).sum := by
  rw [stepRangeSum_proven t a s b r hr hcount, wrapInt_of_inRange _ _ hsum]

/-- Mathematical sum oracle, evaluated without materializing huge ranges. -/
def sumOracle (a s b : Int) : Int :=
  let n := stepCount a s b
  n * a + s * (n * (n - 1) / 2)

theorem sumOracle_eq_sum (a s b : Int) :
    sumOracle a s b = (stepInts a s b).sum := by
  have hS := sum_stepInts_two a s b
  have he : stepCount a s b * (stepCount a s b - 1) % 2 = 0 := by
    have hmod : stepCount a s b % 2 = 0 ∨ stepCount a s b % 2 = 1 := by omega
    rcases hmod with hmod | hmod <;> simp [Int.mul_emod, Int.sub_emod, hmod]
  have hd := Int.emod_add_ediv_mul (stepCount a s b * (stepCount a s b - 1)) 2
  unfold sumOracle
  grind

/-- Constructor inputs for all three integer range kinds; invalid constructors
remain ordinary error results in the observation adapter below. -/
inductive IntegerRangeInput (t : IntTy) where
  | unit (start stop : JInt t)
  | step (start stride stop : JInt t)
  | oneTo (stop : JInt t)

/-- Keep the actual result type carried by a supplied model result. -/
def tagIntegerResult {t : IntTy} (r : JlX (JInt t)) : JlX (IntTy × Int) :=
  r.map fun x => (t, x.val)

/-- Compose supplied constructors with the supplied sum model.  The tag is
inferred from the modeled result type, not selected from the documentation. -/
def sumResultTag (t : IntTy) (input : IntegerRangeInput t) : JlX (IntTy × Int) :=
  match input with
  | .unit a b => do
    let r ← (JColon2.colon a b : JlX (UnitRange (JInt t)))
    tagIntegerResult (sum_AbstractRange (D := Unit) r)
  | .step a s b => do
    let r ← (JColon3.colon a s b : JlX (StepRange (JInt t) (JInt t)))
    tagIntegerResult (sum_AbstractRange (D := Unit) r)
  | .oneTo b => do
    let r ← (JOneTo1.oneTo b : JlX (OneTo (JInt t)))
    tagIntegerResult (sum_AbstractRange (D := Unit) r)

/-- Type promised by the sum docstring.  Citation checked in the tested Julia
1.13.2 release, base/reduce.jl:538-547; the supplied pinned reduce model also
mirrors the small-unsigned UInt branches of add_sum and reduce_empty. -/
def documentedSumType (t : IntTy) : IntTy :=
  if t.bits < 64 then if t.signed then .i64 else .u64 else t

/-- The documented sum return type for every successful UnitRange, OneTo,
or same-type StepRange sum over the complete BitInteger constructor-input domain. -/
def IntegerRangeSumReturnType : Prop :=
  ∀ (t : IntTy) (input : IntegerRangeInput t) (tag : IntTy) (value : Int),
    sumResultTag t input = .ok (tag, value) → tag = documentedSumType t

theorem integerRangeSumReturnType_refuted : ¬ IntegerRangeSumReturnType := by
  intro h
  have hv := h .u8 (.step (JInt.lit .u8 1) (JInt.lit .u8 1) (JInt.lit .u8 3))
    .i64 6 (by decide)
  revert hv
  decide

/-- Reasonable-input restriction for `IntegerRangeInput` endpoints and stride. -/
def ReasonableIntegerRangeInput {t : IntTy} : IntegerRangeInput t → Prop
  | .unit a b => ReasonableJInt a ∧ ReasonableJInt b
  | .step a s b => ReasonableJInt a ∧ ReasonableJInt s ∧ ReasonableJInt b
  | .oneTo b => ReasonableJInt b

/-- Reasonable-input tier of `IntegerRangeSumReturnType`. -/
def IntegerRangeSumReturnTypeReasonable : Prop :=
  ∀ (t : IntTy) (input : IntegerRangeInput t) (tag : IntTy) (value : Int),
    ReasonableIntegerRangeInput input →
    sumResultTag t input = .ok (tag, value) → tag = documentedSumType t

theorem integerRangeSumReturnTypeReasonable_weaken :
    IntegerRangeSumReturnType → IntegerRangeSumReturnTypeReasonable := by
  intro h t input tag value _ hres
  exact h t input tag value hres

theorem integerRangeSumReturnTypeReasonable_refuted :
    ¬ IntegerRangeSumReturnTypeReasonable := by
  intro h
  have hv := h .u8 (.step (JInt.lit .u8 1) (JInt.lit .u8 1) (JInt.lit .u8 3))
    .i64 6 ⟨by decide, by decide, by decide⟩ (by decide)
  revert hv
  decide

def sumTypeNames : Array String := #["sum.type.unit", "sum.type.step", "sum.type.oneto"]

def sumTypeObservation (t : IntTy) (input : IntegerRangeInput t) : Option Bool :=
  match sumResultTag t input with
  | .ok (tag, _) => some (tag == documentedSumType t)
  | .error _ => none

/-- All endpoint pairs for unit and step-one ranges, and every stop value for
OneTo (repeated over the first endpoint to keep the paired-grid accounting). -/
def sumTypeChecks (t : IntTy) (av bv : Int) : Array (Option Bool) :=
  let a := JInt.lit t av
  let b := JInt.lit t bv
  #[sumTypeObservation t (.unit a b),
    sumTypeObservation t (.step a (JInt.lit t 1) b),
    sumTypeObservation t (.oneTo b)]

/-- The unrestricted documented sum promise, including ranges whose number
of elements does not fit the length type.  Ordinary modular integer arithmetic
is already allowed by the right side; this contract asks whether the final
answer is the correct residue of the mathematical progression sum. -/
def StepRangeSumFull : Prop :=
  ∀ (t : IntTy) (a s b : JInt t) (r : StepRange (JInt t) (JInt t)),
    JColon3.colon a s b = .ok r →
    (sum_AbstractRange (D := Unit) r).map Subtype.val =
      .ok (wrapInt (lenTy t) (sumOracle a.val s.val b.val))

/-- The full Int64 span has mathematical sum typemin(Int64), which is itself
representable.  Its wrapped zero length makes the modeled sum return zero.
No enormous list is evaluated by this kernel proof. -/
theorem stepRangeSumFull_refuted : ¬ StepRangeSumFull := by
  intro h
  have hcase := h .i64 (jint (-9223372036854775808)) (jint 1)
    (jint 9223372036854775807)
    (⟨jint (-9223372036854775808), jint 1, jint 9223372036854775807⟩ :
      StepRange JInt64 JInt64) (by decide +kernel)
  revert hcase
  decide +kernel

/-- Reasonable-input tier of `StepRangeSumFull`: endpoints and step satisfy `ReasonableJInt`. -/
def StepRangeSumFullReasonable : Prop :=
  ∀ (t : IntTy) (a s b : JInt t) (r : StepRange (JInt t) (JInt t)),
    ReasonableJInt a → ReasonableJInt s → ReasonableJInt b →
    JColon3.colon a s b = .ok r →
    (sum_AbstractRange (D := Unit) r).map Subtype.val =
      .ok (wrapInt (lenTy t) (sumOracle a.val s.val b.val))

theorem stepRangeSumFullReasonable_weaken :
    StepRangeSumFull → StepRangeSumFullReasonable := by
  intro h t a s b r _ _ _ hr
  exact h t a s b r hr

theorem stepRangeSumFullReasonable_proven : StepRangeSumFullReasonable := by
  intro t a s b r ha _ hb hr
  change a.val.natAbs ≤ 2147483648 at ha
  change b.val.natAbs ≤ 2147483648 at hb
  have hmax : (4294967297 : Int) ≤ (lenTy t).max := by cases t <;> decide
  have hfit : stepCount a.val s.val b.val ≤ (lenTy t).max := by
    unfold stepCount
    split
    · rename_i h1
      have := Int.tdiv_le_self (a := b.val - a.val) s.val (by omega)
      omega
    · split
      · rename_i h2
        have := Int.tdiv_le_self (a := a.val - b.val) (-s.val) (by omega)
        omega
      · omega
  rw [sumOracle_eq_sum]
  exact stepRangeSum_proven t a s b r hr hfit

def sumNames : Array String := #["step.sum.modular.fits", "step.sum.modular.all"]

def sumChecks (t : IntTy) (av sv bv : Int) : Array (Option Bool) :=
  if sv = 0 then #[none, none]
  else
    let fits := stepCount av sv bv ≤ (lenTy t).max
    match (JColon3.colon (JInt.lit t av) (JInt.lit t sv) (JInt.lit t bv) :
        JlX (StepRange (JInt t) (JInt t))) with
    | .error _ => #[if fits then some false else none, some false]
    | .ok r =>
      let ok := intResultEq (sum_AbstractRange (D := Unit) r)
        (wrapInt (lenTy t) (sumOracle av sv bv))
      #[if fits then some ok else none, some ok]

end SumArithmetic

/-- Ordinary small-range witness for the existing UnitSlice refutation. -/
theorem singletonSliceInt8_model :
    getindex_AbstractUnitRange_AbstractUnitRange
      (⟨JInt.lit .i8 1, JInt.lit .i8 127⟩ : UnitRange (JInt .i8))
      (⟨JInt.lit .i8 127, JInt.lit .i8 127⟩ : UnitRange (JInt .i8)) =
        .error (.jl (.inexactError "trunc")) := by decide

theorem singletonSliceUInt8_model :
    getindex_AbstractUnitRange_AbstractUnitRange
      (⟨JInt.lit .u8 1, JInt.lit .u8 255⟩ : UnitRange (JInt .u8))
      (⟨JInt.lit .u8 255, JInt.lit .u8 255⟩ : UnitRange (JInt .u8)) =
        .error (.jl (.inexactError "trunc")) := by decide

/-- This whole-domain intersection omits the shared last element 122.
Runtime check: repro/search-ranges-step-intersect.jl. -/
theorem fullDomainIntersection_model :
    intersect_AbstractUnitRange_StepRange
      (⟨JInt.lit .i8 (-128), JInt.lit .i8 127⟩ : UnitRange (JInt .i8))
      (⟨JInt.lit .i8 (-128), JInt.lit .i8 10, JInt.lit .i8 122⟩ :
        StepRange (JInt .i8) (JInt .i8)) =
      .ok (⟨JInt.lit .i8 (-128), JInt.lit .i8 10, JInt.lit .i8 112⟩ :
        StepRange (JInt .i8) (JInt .i8)) := by decide

def sliceNames : Array String := #["unit.slice.singleton"]

/-- Search the supplied UnitSlice, without duplicating its proposition.
Every representable (start,index) pair is checked when the singleton index
range is in bounds of start:typemax(T). -/
def sliceChecks (t : IntTy) (av iv : Int) : Array (Option Bool) :=
  if 1 ≤ iv && iv ≤ t.max - av + 1 then
    match (JColon2.colon (JInt.lit t av) (JInt.lit t t.max) : JlX (UnitRange (JInt t))),
        (JColon2.colon (JInt.lit t iv) (JInt.lit t iv) : JlX (UnitRange (JInt t))) with
    | .ok r, .ok q =>
      match getindex_AbstractUnitRange_AbstractUnitRange r q with
      | .ok (.inr out) => #[some (decide (iterVals out 1 = .ok [av + iv - 1]))]
      | _ => #[some false]
    | _, _ => #[some false]
  else #[none]

def reverseSliceNames : Array String := #["step.slice.reverse_length"]

/-- Recheck the supplied StepSliceLength using a descending Int index range.
The element range has step one, and every grid endpoint pair is tested when
its nonzero cardinality can be represented by the Int index type. -/
def reverseSliceChecks (t : IntTy) (av bv : Int) : Array (Option Bool) :=
  let n := max 0 (bv - av + 1)
  if n = 0 || IntTy.i64.max < n then #[none]
  else
    match (JColon3.colon (JInt.lit t av) (JInt.lit t 1) (JInt.lit t bv) :
        JlX (StepRange (JInt t) (JInt t))),
        (JColon3.colon (jint n) (jint (-1)) (jint 1) : JlX (StepRange JInt64 JInt64)) with
    | .ok r, .ok indices =>
      match getindex_StepRange_AbstractRange r indices with
      | .ok (.inr out) => #[some (intResultEq (lengthStepMixed out) n)]
      | .ok (.inl _) => #[some false]
      | .error _ => #[none]
    | _, _ => #[none]

/-- Independent extensional comparison of two finite integer progressions.
Endpoints and stride determine the set once the exact cardinality is known;
the order is deliberately ignored, as intersection is a set operation. -/
def progressionSetsEq (a s b c u d : Int) : Bool :=
  let n := stepCount a s b
  let m := stepCount c u d
  let last := a + (n - 1) * s
  let last' := c + (m - 1) * u
  n == m && (n == 0 ||
    (min a last == min c last' && max a last == max c last' &&
      (n ≤ 1 || s.natAbs == u.natAbs)))

def intersectNames : Array String := #["unit.step.intersect.full_domain"]

/-- Recheck supplied UnitStepIntersectComplete and UnitStepIntersectSound.
The unit range spans the whole type, so intersection must preserve the step
range's mathematical set. Only successful intersections are in these supplied
properties' domains. No enumeration or machine length is used as the oracle. -/
def intersectChecks (t : IntTy) (av sv bv : Int) : Array (Option Bool) :=
  if sv = 0 then #[none]
  else
    match (JColon2.colon (JInt.lit t t.min) (JInt.lit t t.max) : JlX (UnitRange (JInt t))),
        (JColon3.colon (JInt.lit t av) (JInt.lit t sv) (JInt.lit t bv) :
          JlX (StepRange (JInt t) (JInt t))) with
    | .ok u, .ok r =>
      match (intersect_AbstractUnitRange_StepRange u r : JlX (StepRange (JInt t) (JInt t))) with
      | .ok out => #[some (progressionSetsEq av sv bv out.start.val out.step.val out.stop.val)]
      | .error _ => #[none]
    | _, _ => #[none]

def runStepContractTypeSearch (t : IntTy) : IO Unit := do
  let grid := integerGrid t
  let seeds := stepSeeds t
  IO.println s!"STEP_CONTRACT_GRID {t.name} size={grid.length} pairs={grid.length * grid.length} seeds={seeds}"
  let mut sums := freshCells sumNames
  let mut intersections := freshCells intersectNames
  let mut slices := freshCells sliceNames
  let mut reverseSlices := freshCells reverseSliceNames
  let mut typedSums := freshCells sumTypeNames
  for a in grid do
    for b in grid do
      slices := updateCells slices (sliceChecks t a b) [a, b]
      reverseSlices := updateCells reverseSlices (reverseSliceChecks t a b) [a, b]
      typedSums := updateCells typedSums (sumTypeChecks t a b) [a, b]
      for s in seeds do
        sums := updateCells sums (sumChecks t a s b) [a, s, b]
        intersections := updateCells intersections (intersectChecks t a s b) [a, s, b]
  printCells s!"{t.name}.step_contracts" sums
  printCells s!"{t.name}.step_contracts" slices
  printCells s!"{t.name}.step_contracts" reverseSlices
  printCells s!"{t.name}.step_contracts" intersections
  printCells s!"{t.name}.step_contracts" typedSums
  let mut extra := freshCells sumNames
  for a in grid do
    for s in grid do
      for b in ([t.min, 0, t.max] : List Int).eraseDups do
        if t.min ≤ b && b ≤ t.max then
          extra := updateCells extra (sumChecks t a s b) [a, s, b]
  printCells s!"{t.name}.all_start_step_pairs" extra

#eval show IO Unit from do
  if (← IO.getEnv "RANGES_STEP_SEARCH") == some "1" then
    let chosen ← IO.getEnv "RANGES_SEARCH_TYPES"
    for t in integerTypes do
      if chosen.isNone || chosen == some t.name then runStepContractTypeSearch t
  else
    IO.println "Step contract search compiled. Set RANGES_STEP_SEARCH=1 to execute the grid."

def entries : List Entry := [{
  id := "search-ranges-step-sum"
  juliaFile := "base/range.jl"
  juliaFns := ["sum(::StepRange)"]
  statement := "For each of the ten BitInteger types, sum(a:s:b) with same-type endpoints and step is the mathematical sum of its elements modulo the promoted result type, whenever the count fits the length type."
  source := "base/reduce.jl sum docstring; base/range.jl:1468-1473; source integer-overflow invariant"
  status := .proven
  prop := ``StepRangeSum
  thm := some ``stepRangeSum_proven
  notes := "New general extension of the existing UnitRangeSum. Full proof, exact-if-representable corollary, and closed-oracle equivalence compiled with Lean 4.34.1."
}, {
  id := "search-ranges-step-sum-overflow"
  juliaFile := "base/range.jl"
  juliaFns := ["sum(::StepRange)", "length(::StepRange)"]
  statement := "For every constructible same-type BitInteger StepRange, sum returns the mathematical progression sum modulo the promoted result type, including count-overflow inputs."
  source := "sum docstring; base/range.jl:1468-1473; modular sum invariant"
  status := .refuted
  prop := ``StepRangeSumFull
  thm := some ``stepRangeSumFull_refuted
  rprop := some ``StepRangeSumFullReasonable
  rweaken := some ``stepRangeSumFullReasonable_weaken
  rstatus := .proven
  rthm := some ``stepRangeSumFullReasonable_proven
  notes := "Compiled kernel refutation uses typemin(Int64):Int64(1):typemax(Int64): sum is 0 but the mathematical sum is typemin(Int64). Runtime script: repro/search-ranges-step-sum-overflow.jl. Fixed-width overflow is incorporated into the specification; no explicit documentation permission for a wrong final residue has been assumed."
}, {
  id := "search-ranges-step-sum-type"
  juliaFile := "base/range.jl"
  juliaFns := ["sum(::UnitRange)", "sum(::StepRange)", "sum(::OneTo)"]
  statement := "Every successful UnitRange, OneTo or same-type StepRange sum has the documented result type: Int for small signed element types, UInt for small unsigned element types, and the common element type otherwise."
  source := "Tested Julia 1.13.2 base/reduce.jl:538-547 sum docstring; supplied small-unsigned add_sum and reduce_empty dispatch; base/range.jl:1468-1473"
  status := .refuted
  prop := ``IntegerRangeSumReturnType
  thm := some ``integerRangeSumReturnType_refuted
  rprop := some ``IntegerRangeSumReturnTypeReasonable
  rweaken := some ``integerRangeSumReturnTypeReasonable_weaken
  rstatus := .refuted
  rthm := some ``integerRangeSumReturnTypeReasonable_refuted
  notes := "UInt8/UInt16/UInt32 UnitRange, StepRange and OneTo sums return Int64, while collected-vector sums return UInt64. The general tagged-result refutation compiled with Lean 4.34.1; runtime script repro/search-ranges-step-sum-type.jl compares all three types and range kinds, including zero-valued and empty cases."
}]

end StepContracts
end JuliaLean.Proofs.Search.ranges
