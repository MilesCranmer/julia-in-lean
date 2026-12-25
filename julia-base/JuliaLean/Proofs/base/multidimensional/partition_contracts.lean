import JuliaLean.Proofs.base.multidimensional.native_bounds

namespace JuliaLean.Proofs.base.multidimensional

open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry

namespace Models1Group6

abbrev PartitionView := JuliaLean.base.multidimensional.Models1Group6.PartitionView
abbrev PartitionRangeFields :=
  JuliaLean.base.multidimensional.Models1Group6.PartitionRangeFields

/-- Independent normal form for column-major increment over stored signed-Int
range fields. The pivot is the first coordinate not at its final value; when
all are final, the last coordinate still advances, because `inc` intentionally
discards `__inc`'s validity flag. Earlier coordinates reset to their stored first
values and later coordinates are unchanged. This uses a zipped prefix and one
list splice, not the recursive increment model.

For unequal ranks, a differing coordinate can return only while both remaining
tuples have at least two entries. Otherwise source dispatch reaches an absent
`__inc` overload. This describes the complete native-field input domain,
including unusual caller-supplied states, empty ranges, overflow and rank
mismatch; no constructibility or successful-execution premise is imposed. -/
def PartitionCarryReference (state : CI) (ranges : List PartitionRangeFields) :
    Result CI :=
  if state.isEmpty && ranges.isEmpty then .ok []
  else
    let pairs := state.zip ranges
    let equalPrefix := (pairs.takeWhile (fun pair => pair.1 == pair.2.stop)).length
    let sameRank := state.length == ranges.length
    let pivot := if sameRank then min equalPrefix (state.length - 1) else equalPrefix
    if sameRank = false ∧ min state.length ranges.length ≤ pivot + 1 then
      .error (.methodError "__inc")
    else
      match pairs[pivot]? with
      | none => .error (.methodError "__inc")
      | some (coordinate, range) =>
          .ok ((ranges.take pivot).map (·.first) ++
            [JInt.wrap .i64 (coordinate.val + range.step.val)] ++
            state.drop (pivot + 1))

/-- At the explicitly declared array-length/native-range field boundary, the
assigned iterator preserves every length error, terminates before inspecting
coordinates when its counter reaches the observed length, and otherwise
performs the independent column-major carry transformation. Returned value and
state coordinates agree and the counter increments modulo 2^64.

This is a full-domain protocol invariant of the partial closure, not a claim
that generic `length` or arbitrary custom-range methods have been implemented.
It quantifies over all field observations, negative and wrapped lengths,
Int64 counters and coordinate tuples. Source: base/multidimensional.jl:664-668,
459-483; Cartesian iteration order documented at 216-225. -/
def PartitionIterationCorrect : Prop :=
  ∀ (p : PartitionView) (state : CI) (n : I64),
    JuliaLean.base.multidimensional.Models1Group6.iteratePartition p state n =
      match p.lengthObservation with
      | .error error => .error error
      | .ok length =>
          if length.val ≤ n.val then .ok none
          else
            (PartitionCarryReference state p.parentIndices).map (fun next =>
              some (next, (next, JInt.wrap .i64 (n.val + 1))))


abbrev NativePartitionView :=
  JuliaLean.base.multidimensional.Models1Group6.NativePartitionView
abbrev NativePartitionUnitRange :=
  JuliaLean.base.multidimensional.Models1Group6.NativePartitionUnitRange

/-- Exact stored-field invariant of a native UnitRange{Int} constructor,
`base/range.jl:425-441`. A nonempty range retains its endpoints; an empty one
has stop = start-1. The empty case cannot start at typemin(Int), since no Int
input stop lies below that start. This asserts only range normalization, not
that arbitrary projected parent fields construct a Julia view or reshape. -/
def NativeUnitRangeNormalized (r : NativePartitionUnitRange) : Prop :=
  r.start.val ≤ r.stop.val ∨
    (IntTy.min .i64 < r.start.val ∧ r.stop.val = r.start.val - 1)

/-- Mathematical endpoint count reduced once modulo the native Int width.
This is an independent cardinality/address expression; it does not call the
model's length, size, axes, OneTo, product or native range helpers. Empty
normalized ranges have count zero; huge nonempty ranges may wrap negative or
to zero exactly as Julia's signed length method permits. -/
def NativePartitionLengthValue (view : NativePartitionView) : Int :=
  wrapInt .i64 (view.viewIndex.stop.val - view.viewIndex.start.val + 1)

/-- The closed native view-length chain returns the mathematical endpoint
count modulo Int64, without clamping a negative OneTo stop. The only range
precondition is its actual constructor normalization; no nonnegative-length,
no-overflow or parent-size assumption is made.
Source: base/multidimensional.jl:664-668; subarray.jl:70,525-532;
range.jl:706,794-804,817; abstractarray.jl:100-103; essentials.jl:13. -/
def NativePartitionLengthCorrect : Prop :=
  ∀ view : NativePartitionView,
    NativeUnitRangeNormalized view.viewIndex →
    JuliaLean.base.multidimensional.Models1Group6.nativePartitionLength view =
      .ok (JInt.wrap .i64 (view.viewIndex.stop.val - view.viewIndex.start.val + 1))

theorem nativePartitionUnitLength_eq (range : Models1Group6.NativePartitionUnitRange) :
    JuliaLean.base.multidimensional.Models1Group6.nativePartitionUnitLength range =
      .ok (JuliaLean.base.int.add (int 1) (JuliaLean.base.int.sub range.stop range.start)) := by
  have hconv (x : I64) : JuliaLean.base.int.convert .i64 x = .ok x := by
    simp only [JuliaLean.base.int.convert, JInt.convert, x.property, and_self, ↓reduceDIte]
  unfold JuliaLean.base.multidimensional.Models1Group6.nativePartitionUnitLength
    JuliaLean.base.range.length_AbstractUnitRange
  change (do
    let start ← JuliaLean.base.range.liftJl (JuliaLean.base.int.convert .i64 range.start)
    let stop ← JuliaLean.base.range.liftJl (JuliaLean.base.int.convert .i64 range.stop)
    if true || JuliaLean.base.int.le start stop then
      pure (JuliaLean.base.int.add (int 1) (JuliaLean.base.int.sub stop start))
    else pure (JuliaLean.base.int.zero (int 0))) = _
  rw [hconv, hconv]
  rfl

theorem nativePartitionLengthCorrect_proven :
    Models1Group6.NativePartitionLengthCorrect := by
  intro view _
  unfold JuliaLean.base.multidimensional.Models1Group6.nativePartitionLength
    JuliaLean.base.multidimensional.Models1Group6.nativePartitionSize
    JuliaLean.base.multidimensional.Models1Group6.nativePartitionAxes
    JuliaLean.base.multidimensional.Models1Group6.nativePartitionIndexAxes
    JuliaLean.base.multidimensional.Models1Group6.nativePartitionIndexSize
    JuliaLean.base.range.size_AbstractRange
    JuliaLean.base.range.JLength.length
  dsimp only
  rw [nativePartitionUnitLength_eq]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    JuliaLean.base.range.unchecked_oneto, JuliaLean.base.range.length_OneTo_bigints,
    JuliaLean.base.essentials.lengthAbstract,
    JuliaLean.base.multidimensional.Models1Group6.nativePartitionSingletonProduct,
    JuliaLean.base.tuple.prodIntTuple, JuliaLean.base.operators.unaryMulNumber]
  congr 1
  apply Subtype.ext
  unfold JuliaLean.base.int.add JuliaLean.base.int.sub
  rw [JuliaLean.Proofs.base.int.add_int_val, JuliaLean.Proofs.base.int.sub_int_val]
  have h1 : (int 1).val = 1 := by decide
  rw [h1, JuliaLean.Proofs.base.int.wrapInt_add_right]
  change wrapInt .i64 _ = wrapInt .i64 _
  congr 1
  omega

/-- Complete signed-counter and native-field protocol of this usable partial
closure. Stopping compares the caller's Int64 counter with the independently
specified wrapped native view length. Otherwise the independent Cartesian
carry reference determines coordinates/errors and the counter advances modulo
Int64. Caller-supplied states need not be reachable, valid or rank-matching.

Tuple arities fit Julia Int, and the native view index has its real constructor
invariant. There is no successful-execution, index-in-bounds, positive-length,
parent-product or no-overflow premise. This does not claim that raw parent
field records construct a complete Julia parent/view; custom/unrepresented
parts of the full source signature remain explicitly blocked.
Source: base/multidimensional.jl:664-668,459-483. -/
def NativePartitionIterationCorrect : Prop :=
  ∀ (view : NativePartitionView) (state : CI) (n : I64),
    NativeUnitRangeNormalized view.viewIndex →
    (view.parentIndices.length : Int) ≤ IntTy.max .i64 →
    (state.length : Int) ≤ IntTy.max .i64 →
    JuliaLean.base.multidimensional.Models1Group6.iterateNativePartition view state n =
      if NativePartitionLengthValue view ≤ n.val then .ok none
      else
        ((PartitionCarryReference state view.parentIndices).map (fun next =>
          some (next, (next, JInt.wrap .i64 (n.val + 1))))).mapError Sum.inr


/-!
Independent invariants for native SIMD partial closures.
-/

namespace NativeSimd

abbrev Axis := JuliaLean.base.multidimensional.Models1Group6.NativeSimd.Axis

/-- Independent endpoint-conservation invariant for source688. The first
block's skip is its initial displacement from native axis origin one; other
blocks skip zero. Adding the returned skip and count modulo Int64 recovers
the selected final endpoint. Thus this specifies the result by displacement
and endpoint conservation, not by copying the model's left/right/count body.
The Cartesian value is unchanged, and a native length/getter error cannot
satisfy the required successful result.

Only the actual view-index normalization and stored tuple-arity invariants
are assumed. Negative unchecked OneTo stops, negative wrapped view lengths,
arbitrary Int counters and all captured Int endpoints are retained. No
positive-count, in-bounds, no-overflow or parent-size premise is introduced.
Source: base/multidimensional.jl:688-692; range.jl:794-804,868,877. -/
def SkipLengthConservation : Prop :=
  ∀ (axis : Axis) (fl fr : I64) (outer : NativePartitionView)
    (i : I64) (index : CI),
    NativeUnitRangeNormalized outer.viewIndex →
    NativeBounds.TupleArity outer.parentIndices → NativeBounds.TupleArity index →
    ∃ skipped count : I64,
      JuliaLean.base.multidimensional.Models1Group6.NativeSimd.skipLength
        axis fl fr outer i index = .ok (skipped, count, index) ∧
      skipped = (if i.val = 1 then JInt.wrap .i64 (fl.val - 1) else int 0) ∧
      JInt.wrap .i64 (skipped.val + count.val) =
        (if i.val = NativePartitionLengthValue outer then fr else axis.stop)

/-- Independent displacement/endpoint conservation for source706's native
one-dimensional outer-range projection. The two outer endpoints are read
independently as stored fields; the expected result does not call any model
getter, equality, skip or count helper. Singleton and empty outer ranges,
negative unchecked OneTo stops, arbitrary captured Int endpoints and wrapped
arithmetic are all included. The outer and input Cartesian tuples have fixed
arity one; no artificial size or successful-execution premise is needed.

This is a raw native-field invariant, not a claim that arbitrary StepRange
records pass a Julia constructor or that custom getters are implemented.
Source: base/multidimensional.jl:706-710; range.jl:867-868,877. -/
def SkipLength2Conservation : Prop :=
  ∀ (axis : Axis) (fl fr : I64) (outer : NativeBounds.Component) (coordinate : I64),
    let first := (NativeBounds.ComponentEndpoints outer).1
    let last := (NativeBounds.ComponentEndpoints outer).2
    ∃ skipped count : I64,
      JuliaLean.base.multidimensional.Models1Group6.NativeSimd.skipLength2
        axis fl fr outer coordinate = .ok (skipped, count, [coordinate]) ∧
      skipped = (if coordinate.val = first.val then JInt.wrap .i64 (fl.val - 1) else int 0) ∧
      JInt.wrap .i64 (skipped.val + count.val) =
        (if coordinate.val = last.val then fr else axis.stop)

/-- Independent native coordinate/address and BoundsError contract for the
source714 prefix. Mathematical n+skip and start+n+skip are each reduced once
modulo Int64; the implementation reaches the same values through several
wrapped operations and native firstindex/axes/length callees. Checked mode
rejects exactly a nonpositive computed position or a wrapped candidate outside
the stored endpoint interval. Elided mode returns the candidate regardless.

The original Cartesian tail is preserved as a pending constructor argument;
the property does not claim that the final growing CartesianIndex tuple has
been constructed. The zero-rank parent specialization returns the empty tuple.
Only actual UnitRange normalization and input tuple arity are assumed; no
in-bounds, success, positive-length, no-overflow, or output-arity premise is
introduced. Source: base/multidimensional.jl:518-520,714-715;
range.jl:957-973; array.jl:3219-3225. -/
def IndexPrefixProtocol : Prop :=
  ∀ (boundsChecking : Bool) (range : NativePartitionUnitRange)
    (state : I64 × I64 × CI) (n : I64),
    NativeUnitRangeNormalized range → NativeBounds.TupleArity state.2.2 →
    let position := JInt.wrap .i64 (n.val + state.1.val + 1)
    let coordinate := JInt.wrap .i64 (range.start.val + n.val + state.1.val)
    let accepted := 0 < position.val ∧
      range.start.val ≤ coordinate.val ∧ coordinate.val ≤ range.stop.val
    (JuliaLean.base.multidimensional.Models1Group6.NativeSimd.indexUnitHeadPrefix
      boundsChecking range state n =
      if boundsChecking = true ∧ ¬ accepted then
        .error (.inl (.jl .boundsError))
      else .ok (coordinate, state.2.2)) ∧
    JuliaLean.base.multidimensional.Models1Group6.NativeSimd.indexZero state n = []

theorem nativeSimdIndexPrefix_proven : IndexPrefixProtocol := by
  intro boundsChecking range state n _ _
  have hsize : JuliaLean.base.multidimensional.Models1Group6.nativePartitionIndexSize range =
      .ok ({ _1 := (JuliaLean.base.int.add (int 1)
        (JuliaLean.base.int.sub range.stop range.start)) } :
          JuliaLean.base.range.Tuple1 I64) := by
    unfold JuliaLean.base.multidimensional.Models1Group6.nativePartitionIndexSize
      JuliaLean.base.range.size_AbstractRange
    change (do
      let length ←
        JuliaLean.base.multidimensional.Models1Group6.nativePartitionUnitLength range
      pure ({ _1 := length } : JuliaLean.base.range.Tuple1 I64)) = _
    rw [nativePartitionUnitLength_eq]
    rfl
  have hadd (x y : I64) :
      (JuliaLean.base.int.add x y).val = wrapInt .i64 (x.val + y.val) := by
    simp only [JuliaLean.base.int.add, JuliaLean.base.int.add_int,
      JuliaLean.C.jlAddInt, JuliaLean.C.fromJInt]
    rw [← BitVec.ofInt_add]
    exact (JuliaLean.Proofs.base.int.toJInt_ofInt_val .i64) _
  have hone : (int 1).val = 1 := by decide
  have hposition :
      JuliaLean.base.int.add (JuliaLean.base.int.add n state.1) (int 1) =
        JInt.wrap .i64 (n.val + state.1.val + 1) := by
    apply Subtype.ext
    rw [hadd, hadd, hone,
      JuliaLean.Proofs.base.int.wrapInt_add_left]
    rfl
  have hcoordinate :
      JuliaLean.base.int.add range.start
          (JuliaLean.base.int.sub
            (JInt.wrap .i64 (n.val + state.1.val + 1))
            (JuliaLean.base.int.lit .i64 1)) =
        JInt.wrap .i64 (range.start.val + n.val + state.1.val) := by
    apply Subtype.ext
    rw [hadd]
    simp only [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val]
    have hone' : (JuliaLean.base.int.lit .i64 1).val = 1 := by decide
    rw [hone']
    change wrapInt .i64
      (range.start.val + wrapInt .i64 (wrapInt .i64 (n.val + state.1.val + 1) - 1)) =
        wrapInt .i64 (range.start.val + n.val + state.1.val)
    calc
      wrapInt .i64
          (range.start.val +
            wrapInt .i64 (wrapInt .i64 (n.val + state.1.val + 1) - 1)) =
        wrapInt .i64
          (range.start.val + wrapInt .i64 (n.val + state.1.val + 1 - 1)) := by
        rw [JuliaLean.Proofs.base.int.wrapInt_sub_left]
      _ = wrapInt .i64
          (range.start.val + (n.val + state.1.val + 1 - 1)) := by
        rw [JuliaLean.Proofs.base.int.wrapInt_add_right]
      _ = wrapInt .i64 (range.start.val + n.val + state.1.val) := by
        congr 1
        omega
  constructor
  · unfold JuliaLean.base.multidimensional.Models1Group6.NativeSimd.indexUnitHeadPrefix
      JuliaLean.base.multidimensional.Models1Group6.NativeSimd.unitFirstIndex
      JuliaLean.base.multidimensional.Models1Group6.nativePartitionIndexAxes
      JuliaLean.base.multidimensional.Models1Group6.NativeSimd.axisFirst
    rw [hsize]
    simp only [bind, Except.bind, pure, Except.pure, Except.mapError,
      JuliaLean.base.range.unchecked_oneto, JuliaLean.base.range.first_OneTo]
    rw [hposition]
    unfold JuliaLean.base.multidimensional.Models1Group6.NativeSimd.unitGetWrapped
      JuliaLean.base.array.getindexAbstractRange
      JuliaLean.base.multidimensional.Models1Group6.NativeSimd.unitGet
      JuliaLean.base.range.getindexUnitRangeOverflowSafe
    simp only [bind, Except.bind, pure, Except.pure, Except.mapError,
      JuliaLean.base.range.JOneunit.oneunit]
    rw [hcoordinate]
    simp only [JuliaLean.base.range._in_unit_range, JuliaLean.base.range.JLt.lt,
      JuliaLean.base.range.JLe.le, JuliaLean.base.int.lt, JuliaLean.base.int.le,
      JuliaLean.Proofs.base.int.ltPromote_eq, JuliaLean.Proofs.base.int.lePromote_eq,
      JuliaLean.base.int.remT, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hc : boundsChecking = true <;> simp only [hc, false_and, true_and]
    · by_cases ha : 0 < (JInt.wrap .i64 (n.val + state.1.val + 1)).val ∧
          range.start.val ≤ (JInt.wrap .i64 (range.start.val + n.val + state.1.val)).val ∧
          (JInt.wrap .i64 (range.start.val + n.val + state.1.val)).val ≤ range.stop.val
      · have hp : ¬(JInt.wrap .i64 (n.val + state.1.val + 1)).val ≤
            (JuliaLean.base.range.jint 0).val := by
          have hz : (JuliaLean.base.range.jint 0).val = 0 := by decide
          rw [hz]
          omega
        simp [ha, hp, JuliaLean.base.int.rem_same]
      · have hfail :
            ((JInt.wrap .i64 (n.val + state.1.val + 1)).val ≤
                (JuliaLean.base.range.jint 0).val ∨
              range.stop.val <
                (JInt.wrap .i64 (range.start.val + n.val + state.1.val)).val) ∨
              (JInt.wrap .i64 (range.start.val + n.val + state.1.val)).val <
                range.start.val := by
          have hz : (JuliaLean.base.range.jint 0).val = 0 := by decide
          rw [hz]
          omega
        simp [ha, hfail]
        change Except.error (Sum.inl
          (JuliaLean.base.range.Exc.jl JlError.boundsError)) =
            Except.error (Sum.inl
              (JuliaLean.base.range.Exc.jl JlError.boundsError))
        rfl
    · rfl
  · rfl


end NativeSimd


/-!
Independent invariant for the actual-OneTo-axis677 closure.
-/

/-- Removing the native one-based offsets from the two returned coordinates
and reconstructing with the stored divisor recovers the original zero-based
linear position modulo Int64. This is an algebraic conservation invariant,
not an assertion that arbitrary magic reciprocal fields calculate ordinary
mathematical division. It remains meaningful for every raw field observation,
including all native integer extrema and unchecked negative OneTo stops.

The expected equation is one mathematical expression reduced once; it does
not call the model's reciprocal division, division algorithm, remainder,
getter or addition helpers. No valid-inverse, successful-result, in-bounds,
nonzero-divisor or no-overflow premise is assumed. The actual result must be
successful, so an unexpected error also falsifies this native-projection law.
Source: base/multidimensional.jl:677-680; multinverses.jl:151-154.
-/
def NativeSplitReconstruction : Prop :=
  ∀ (axis : JuliaLean.base.multidimensional.Models1Group6.NativeSimd.Axis)
    (i : I64) (inverse : JuliaLean.base.multidimensional.Models1Group6.SignedInverse64),
    ∃ outer inner : I64,
      JuliaLean.base.multidimensional.Models1Group6.partitionSplitdim1NativeAxis
        axis i inverse = .ok (outer, inner) ∧
      JInt.wrap .i64 ((outer.val - 1) * inverse.divisor.val + inner.val - 1) =
        JInt.wrap .i64 (i.val - 1)


/-- Full-domain invariant of the native-field prechecked iterator closure.
It uses the independent carry/pivot normal form, retains dispatch errors,
and duplicates only the successful coordinate result into value and state.
The missing arbitrary custom-range getter semantics are not assumed.
Source: base/multidimensional.jl:978-981 and 459-483. -/
def PrecheckedCartesianCarryCorrect : Prop :=
  ∀ (ranges : List PartitionRangeFields) (state : CI),
    JuliaLean.base.multidimensional.Models1Group6.precheckedCartesianNextFields ranges state =
      (PartitionCarryReference state ranges).map (fun next => (next, next))

end Models1Group6
end JuliaLean.Proofs.base.multidimensional
