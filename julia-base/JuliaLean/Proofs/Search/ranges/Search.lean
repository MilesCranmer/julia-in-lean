import JuliaLean.Proofs.base.range

/-!
# Reproducible finite-grid search over the supplied range models

The contracts searched here already occur in `JuliaLean.Proofs.base.range`.
They are referenced, not re-registered as new claims. Mathematical counts and
progression endpoints are computed with unbounded integers solely as test
oracles; every observed operation calls the supplied model and its dispatch.

Run with `RANGES_SEARCH=1 lake env lean JuliaLean/Proofs/Search/ranges/Search.lean`.
The optional `RANGES_SEARCH_TYPES` selects one of the ten Julia type names.
An absent selector runs all ten. Search results are finite observations only.
-/

namespace JuliaLean.Proofs.Search.ranges

open JuliaLean JuliaLean.base.range JuliaLean.Proofs.base.range
open scoped JuliaLean.Proofs.base.range

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def integerTypes : List IntTy :=
  [.i8, .u8, .i16, .u16, .i32, .u32, .i64, .u64, .i128, .u128]

/-- Exact mathematical grid, filtered before values are converted to Julia types.
For 8-bit types this is the complete domain. Wider types include both extrema
and their two neighbours, 0, 1, -1, and every representable signed power of 2
or 10. Values are sorted and duplicates removed. -/
def integerGrid (t : IntTy) : List Int :=
  if t.bits = 8 then
    (List.range 256).map fun (k : Nat) => t.min + (k : Int)
  else
    let boundaries := [t.min, t.min + 1, t.min + 2, t.max - 2, t.max - 1, t.max, -1, 0, 1]
    let twos := (List.range (t.bits + 1)).flatMap fun k =>
      let p : Int := 2 ^ k
      [p, -p]
    let tens := (List.range 40).flatMap fun k =>
      let p : Int := 10 ^ k
      [p, -p]
    ((boundaries ++ twos ++ tens).filter fun x => t.min ≤ x && x ≤ t.max).mergeSort (· ≤ ·)
      |>.eraseDups

/-- For each endpoint pair, test these steps. In addition, the separate
start/step pair sweep uses *every* grid step with both extreme stop values. -/
def stepSeeds (t : IntTy) : List Int :=
  ([t.min, t.min + 1, -10, -2, -1, 0, 1, 2, 10, t.max - 1, t.max].filter
    fun x => t.min ≤ x && x ≤ t.max).eraseDups

def intResultEq {t : IntTy} (r : JlX (JInt t)) (n : Int) : Bool :=
  match r with
  | .ok x => x.val == n
  | .error _ => false

def boolResultEq (r : JlX Bool) (b : Bool) : Bool :=
  match r with
  | .ok x => x == b
  | .error _ => false

def isArgumentResult {α : Type} (r : JlX α) : Bool :=
  match r with
  | .error (.jl (.argumentError _)) => true
  | _ => false

def countOrOverflow {t : IntTy} (r : JlX (JInt t)) (n : Int) : Bool :=
  if n ≤ t.max then intResultEq r n else
    match r with
    | .error (.jl (.overflowError _)) => true
    | _ => false

structure SearchCell where
  name : String
  tested : Nat := 0
  failed : Nat := 0
  first : Option (List Int) := none
  deriving Repr

def updateCells (cells : Array SearchCell) (checks : Array (Option Bool))
    (args : List Int) : Array SearchCell := Id.run do
  let mut result := cells
  for i in [:checks.size] do
    if let some ok := checks[i]! then
      if let some c := result[i]? then
        result := result.set! i { c with
          tested := c.tested + 1
          failed := c.failed + (if ok then 0 else 1)
          first := if ok || c.first.isSome then c.first else some args }
  return result

def unitNames : Array String := #[
  "unit.construct", "unit.length.fits", "unit.checked_length", "unit.isempty",
  "unit.first", "unit.last", "unit.step", "unit.minimum", "unit.maximum",
  "unit.in.start", "unit.in.stop", "unit.index.first", "unit.index.last",
  "unit.eq.swapped", "unit.subset.swapped", "unit.intersect.swapped",
  "oneto.length", "oneto.isempty", "oneto.subset", "range.start_length", "unit.length.exact"]

/-- Calls use the original supplied instances. Existing contracts: UnitRangeColon,
UnitRangeQueries, OneToElements, OneToOps, KeywordLength and UnitIndexQueries. -/
def unitChecks (t : IntTy) (av bv : Int) : Array (Option Bool) := Id.run do
  let a := JInt.lit t av
  let b := JInt.lit t bv
  let n := max 0 (bv - av + 1)
  let mut out := Array.replicate unitNames.size (none : Option Bool)
  match (JColon2.colon a b : JlX (UnitRange (JInt t))) with
  | .error _ => return out.set! 0 (some false)
  | .ok r =>
    out := out.set! 0 (some true)
    if n ≤ (lenTy t).max then
      out := out.set! 1 (some (intResultEq (lengthUnit r) n))
    out := out.set! 20 (some (intResultEq (lengthUnit r) n))
    out := out.set! 2 (some (countOrOverflow (checkedLengthUnit r) n))
    out := out.set! 3 (some (boolResultEq (JIsempty.isempty r) (n == 0)))
    out := out.set! 4 (some (intResultEq (JFirst.first r) av))
    out := out.set! 5 (some (intResultEq (JLast.last r) (if av ≤ bv then bv else av - 1)))
    out := out.set! 6 (some (intResultEq (JStep.step r : JlX (JInt t)) 1))
    out := out.set! 7 (some (if n = 0 then isArgumentResult (minimum_AbstractUnitRange r)
      else intResultEq (minimum_AbstractUnitRange r) av))
    out := out.set! 8 (some (if n = 0 then isArgumentResult (maximum_AbstractUnitRange r)
      else intResultEq (maximum_AbstractUnitRange r) bv))
    out := out.set! 9 (some (boolResultEq (in_Integer_AbstractUnitRange a r) (0 < n)))
    out := out.set! 10 (some (boolResultEq (in_Integer_AbstractUnitRange b r) (0 < n)))
    if 0 < n then
      out := out.set! 11 (some (intResultEq (_getindex_UnitRange_OverflowSafe r (jint 1)) av))
      if n ≤ IntTy.i64.max then
        out := out.set! 12 (some (intResultEq (_getindex_UnitRange_OverflowSafe r (jint n)) bv))
    if let .ok q := (JColon2.colon b a : JlX (UnitRange (JInt t))) then
      out := out.set! 13 (some (boolResultEq (eq_AbstractUnitRange_AbstractUnitRange r q) (av == bv)))
      out := out.set! 14 (some (boolResultEq (issubset_AbstractUnitRange_AbstractUnitRange r q) (bv ≤ av)))
      if let .ok z := (intersect_AbstractUnitRange_AbstractUnitRange r q : JlX (UnitRange (JInt t))) then
        out := out.set! 15 (some (if av = bv then
          boolResultEq (in_Integer_AbstractUnitRange a z) true
          else boolResultEq (JIsempty.isempty z) true))
      else out := out.set! 15 (some false)
  if let .ok r := (JOneTo1.oneTo a : JlX (OneTo (JInt t))) then
    out := out.set! 16 (some (intResultEq (lengthOneTo r) (max 0 av)))
    out := out.set! 17 (some (boolResultEq (JIsempty.isempty r) (av ≤ 0)))
    if let .ok q := (JOneTo1.oneTo b : JlX (OneTo (JInt t))) then
      out := out.set! 18 (some (issubset_OneTo_OneTo r q == decide (max 0 av ≤ max 0 bv)))
  if 0 ≤ bv && bv ≤ IntTy.i64.max then
    match range_start_length a (jint bv) with
    | .error _ => pure ()
    | .ok (.inl r) => out := out.set! 19 (some (intResultEq (lengthUnit r) bv))
    | .ok (.inr r) => out := out.set! 19 (some (r.len.val == bv))
  return out

def stepNames : Array String := #[
  "step.construct", "step.length.fits", "step.checked_length.fits", "step.isempty",
  "step.first", "step.last", "step.step", "step.minimum", "step.maximum",
  "step.in.first", "step.in.last", "step.reverse.length", "step.checked_length.all"]

/-- Existing contracts: StepRangeColon, StepRangeLength, CheckedLengthCount,
StepRangeExtrema, StepRangeMembership and ReverseLength. -/
def stepChecks (t : IntTy) (av sv bv : Int) : Array (Option Bool) := Id.run do
  let a := JInt.lit t av
  let s := JInt.lit t sv
  let b := JInt.lit t bv
  let n := stepCount av sv bv
  let mut out := Array.replicate stepNames.size (none : Option Bool)
  match (JColon3.colon a s b : JlX (StepRange (JInt t) (JInt t))) with
  | .error e =>
    out := out.set! 0 (some (sv == 0 && isArgumentResult (.error e : JlX Unit)))
  | .ok r =>
    out := out.set! 0 (some (sv != 0))
    if n ≤ (lenTy t).max then
      out := out.set! 1 (some (intResultEq (lengthStep r) n))
      out := out.set! 2 (some (intResultEq (checkedLengthStep r) n))
    out := out.set! 12 (some (countOrOverflow (checkedLengthStep r) n))
    out := out.set! 3 (some (boolResultEq (JIsempty.isempty r) (n == 0)))
    out := out.set! 4 (some (intResultEq (JFirst.first r) av))
    if 0 < n then
      let last := av + (n - 1) * sv
      out := out.set! 5 (some (intResultEq (JLast.last r) last))
      out := out.set! 7 (some (intResultEq (JMinimum.minimum r : JlX (JInt t)) (min av last)))
      out := out.set! 8 (some (intResultEq (JMaximum.maximum r : JlX (JInt t)) (max av last)))
    else
      out := out.set! 7 (some (isArgumentResult (JMinimum.minimum r : JlX (JInt t))))
      out := out.set! 8 (some (isArgumentResult (JMaximum.maximum r : JlX (JInt t))))
    out := out.set! 6 (some (intResultEq (JStep.step r : JlX (JInt t)) sv))
    out := out.set! 9 (some (boolResultEq (in_Real_AbstractRange_Integer a r) (0 < n)))
    out := out.set! 10 (some (boolResultEq (in_Real_AbstractRange_Integer r.stop r) (0 < n)))
    match reverseStep r with
    | .ok rr =>
      out := out.set! 11 (some (decide ((lengthStepMixed rr).map Subtype.val = (lengthStep r).map Subtype.val)))
    | .error _ => pure ()
  return out

def scalarIndexNames : Array String := #["unit.mixed_index.inbounds"]

/-- Every start/index pair, with the stop at the element type's maximum;
this checks the supplied UnsignedIndexAgreement property without restating it. -/
def scalarIndexChecks (t u : IntTy) (av iv : Int) : Array (Option Bool) :=
  let a := JInt.lit t av
  let b := JInt.lit t t.max
  let i := JInt.lit u iv
  if 1 ≤ iv && iv ≤ t.max - av + 1 then
    match (JColon2.colon a b : JlX (UnitRange (JInt t))) with
    | .ok r => #[some (intResultEq (_getindex_UnitRange_OverflowSafe r i) (av + iv - 1))]
    | .error _ => #[some false]
  else #[none]

def freshCells (names : Array String) : Array SearchCell := names.map fun name => { name }

def printCells (label : String) (cells : Array SearchCell) : IO Unit := do
  for c in cells do
    IO.println s!"RESULT {label} {c.name} tested={c.tested} failed={c.failed} first={repr c.first}"

def runTypeSearch (t : IntTy) : IO Unit := do
  let grid := integerGrid t
  IO.println s!"GRID {t.name} size={grid.length} pairs={grid.length * grid.length} values={grid}"
  let mut units := freshCells unitNames
  let mut steps := freshCells stepNames
  let seeds := stepSeeds t
  IO.println s!"STEP_SEEDS {t.name} {seeds}"
  for a in grid do
    for b in grid do
      units := updateCells units (unitChecks t a b) [a, b]
      for s in seeds do
        steps := updateCells steps (stepChecks t a s b) [a, s, b]
  printCells t.name units
  printCells s!"{t.name}.endpoint_pairs" steps
  let mut extra := freshCells stepNames
  for a in grid do
    for s in grid do
      for b in ([t.min, 0, t.max] : List Int).eraseDups do
        if t.min ≤ b && b ≤ t.max then
          extra := updateCells extra (stepChecks t a s b) [a, s, b]
  printCells s!"{t.name}.start_step_pairs" extra

def runMixedIndexSearch (t u : IntTy) : IO Unit := do
  let mut cells := freshCells scalarIndexNames
  for a in integerGrid t do
    for i in integerGrid u do
      cells := updateCells cells (scalarIndexChecks t u a i) [a, i]
  printCells s!"{t.name}/{u.name}" cells

def runSearch : IO Unit := do
  let chosen ← IO.getEnv "RANGES_SEARCH_TYPES"
  for t in integerTypes do
    if chosen.isNone || chosen == some t.name then
      runTypeSearch t
  for t in [.i8, .u8] do
    for u in [.i8, .u8] do
      if chosen.isNone || chosen == some t.name then runMixedIndexSearch t u

#eval show IO Unit from do
  if (← IO.getEnv "RANGES_SEARCH") == some "1" then
    runSearch
  else
    IO.println "Range search compiled. Set RANGES_SEARCH=1 to execute the grid."

end JuliaLean.Proofs.Search.ranges
