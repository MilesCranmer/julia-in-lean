import JuliaLean.Reasonable.Array
import JuliaLean.Proofs.base.int
import JuliaLean.Proofs.base.multidimensional.logical_selection
import JuliaLean.Proofs.base.multidimensional.exception_counterexamples
import JuliaLean.Proofs.base.multidimensional.native_bounds
import JuliaLean.Proofs.base.multidimensional.native_bit_protocol
import JuliaLean.Proofs.base.multidimensional.cartesian_contracts_native
import JuliaLean.Proofs.base.multidimensional.region_geometry
import JuliaLean.Proofs.base.multidimensional.collection_contracts
import JuliaLean.Proofs.base.multidimensional.collection_allocation
import JuliaLean.Proofs.base.multidimensional.stored_region_membership
import JuliaLean.Proofs.base.multidimensional.stored_iterator_steps
import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic
import JuliaLean.Proofs.base.multidimensional.RegistryProofs_Topic2
import JuliaLean.Proofs.base.multidimensional.RegistryProofs_Topic3

namespace JuliaLean.Proofs.base.multidimensional.RegistryRTierHelpers

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.Reasonable

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-! ## Shared Reasonable Predicates and Basic `Int64` Arithmetic Helpers -/

def ReasonableOrdinalRange (r : Models1Group5.RangeDependencies.OrdinalRange64) : Prop :=
  match r with
  | .oneTo u => 0 ≤ u.stop.val ∧ ReasonableJInt u.stop
  | .unit u => ReasonableJInt u.start ∧ ReasonableJInt u.stop
  | .stepped s => ReasonableJInt s.start ∧ ReasonableJInt s.step ∧ ReasonableJInt s.stop

def ReasonableRegion (ranges : Models1Group5.Region64) : Prop :=
  ranges.length ≤ 32 ∧ ∀ r ∈ ranges, ReasonableOrdinalRange r

def ReasonableSliceIndex (s : Models1Group5.SliceIndex64) : Prop :=
  match s with
  | .colon => True
  | .ordinal r => ReasonableOrdinalRange r

def ReasonableSliceSelectors (selectors : List Models1Group5.SliceIndex64) : Prop :=
  selectors.length ≤ 32 ∧ ∀ s ∈ selectors, ReasonableSliceIndex s

def ReasonableNativeAxis (axis : JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Axis) : Prop :=
  match axis with
  | .oneTo u => 0 ≤ u.stop.val ∧ ReasonableJInt u.stop
  | .unitRange u => ReasonableJInt u.start ∧ ReasonableJInt u.stop

private theorem rt_int_val (x : Int) (hlo : -9223372036854775808 ≤ x)
    (hhi : x ≤ 9223372036854775807) : (int x).val = x :=
  wrapInt_of_inRange .i64 x (by
    change -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807
    omega)

private theorem rt_add_val (a b : I64) (hlo : -9223372036854775808 ≤ a.val + b.val)
    (hhi : a.val + b.val ≤ 9223372036854775807) :
    (JuliaLean.base.int.add a b).val = a.val + b.val := by
  rw [Models1Group5.Topic9.scalar7_add_val]
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val + b.val ∧ a.val + b.val ≤ 9223372036854775807
    omega)

private theorem rt_sub_int_val (a b : I64) :
    (JuliaLean.base.int.sub a b).val = wrapInt .i64 (a.val - b.val) :=
  JuliaLean.Proofs.base.int.sub_int_val a b

private theorem rt_mul_int_val (a b : I64) :
    (JuliaLean.base.int.mul a b).val = wrapInt .i64 (a.val * b.val) :=
  JuliaLean.Proofs.base.int.mul_int_val a b

private theorem rt_sub_val (a b : I64) (hlo : -9223372036854775808 ≤ a.val - b.val)
    (hhi : a.val - b.val ≤ 9223372036854775807) :
    (JuliaLean.base.int.sub a b).val = a.val - b.val := by
  rw [rt_sub_int_val]
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val - b.val ∧ a.val - b.val ≤ 9223372036854775807
    omega)

private theorem rt_mul_val (a b : I64) (hlo : -9223372036854775808 ≤ a.val * b.val)
    (hhi : a.val * b.val ≤ 9223372036854775807) :
    (JuliaLean.base.int.mul a b).val = a.val * b.val := by
  rw [rt_mul_int_val]
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val * b.val ∧ a.val * b.val ≤ 9223372036854775807
    omega)

private theorem rt_hadd_val (a b : I64) (hlo : -9223372036854775808 ≤ a.val + b.val)
    (hhi : a.val + b.val ≤ 9223372036854775807) :
    (a + b).val = a.val + b.val :=
  wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val + b.val ∧ a.val + b.val ≤ 9223372036854775807
    omega)

private theorem rt_hsub_val (a b : I64) (hlo : -9223372036854775808 ≤ a.val - b.val)
    (hhi : a.val - b.val ≤ 9223372036854775807) :
    (a - b).val = a.val - b.val :=
  wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val - b.val ∧ a.val - b.val ≤ 9223372036854775807
    omega)

private theorem rt_hmul_val (a b : I64) (hlo : -9223372036854775808 ≤ a.val * b.val)
    (hhi : a.val * b.val ≤ 9223372036854775807) :
    (a * b).val = a.val * b.val :=
  wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val * b.val ∧ a.val * b.val ≤ 9223372036854775807
    omega)

private theorem rt_neg_val (a : I64) (hne : a.val ≠ -9223372036854775808) :
    (JuliaLean.base.int.neg a).val = -a.val := by
  have hb := Models1Group5.Topic9.scalar7_i64_bounds a
  unfold JuliaLean.base.int.neg
  rw [Models1Group5.Topic9.scalar7_neg_val]
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ -a.val ∧ -a.val ≤ 9223372036854775807
    omega)

private theorem rt_lineSignedResidue_eq (z : Int) (hlo : -9223372036854775808 ≤ z)
    (hhi : z ≤ 9223372036854775807) :
    Models1Group5.lineSignedResidue z = z := by
  unfold Models1Group5.lineSignedResidue
  omega

private theorem rt_linearShapeResidue_eq (z : Int) (hlo : -9223372036854775808 ≤ z)
    (hhi : z ≤ 9223372036854775807) :
    Models1Group5.linearShapeResidue z = z := by
  unfold Models1Group5.linearShapeResidue
  omega

private theorem rt_reasonable_mul_bound {a b : Int}
    (ha : a.natAbs ≤ 2 ^ 31) (hb : b.natAbs ≤ 2 ^ 31) :
    -4611686018427387904 ≤ a * b ∧ a * b ≤ 4611686018427387904 := by
  have hna : (a * b).natAbs ≤ 2 ^ 31 * 2 ^ 31 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ha hb
  omega

private theorem rt_range_bounds (r : Models1Group5.RangeDependencies.OrdinalRange64)
    (hrc : Models1Group5.RangeDependencies.RangeConstructible r)
    (hr : ReasonableOrdinalRange r) :
    (Models1Group5.RangeDependencies.rangeFirst r).val.natAbs ≤ 2 ^ 31 ∧
    (Models1Group5.RangeDependencies.rangeStep r).val.natAbs ≤ 2 ^ 31 ∧
    (Models1Group5.RangeDependencies.rangeLast r).val.natAbs ≤ 2 ^ 31 ∧
    (Models1Group5.RangeDependencies.rangeStep r).val ≠ 0 ∧
    Models1Group5.RangeDependencies.rangeCardinality r ≤ 2 ^ 32 + 1 ∧
    (match r with | .oneTo u => 0 ≤ u.stop.val | _ => True) := by
  have h1v : (int 1).val = 1 := by decide
  cases r with
  | oneTo u =>
    have hnn : 0 ≤ u.stop.val := hr.1
    have hst : u.stop.val.natAbs ≤ 2 ^ 31 := hr.2
    have hcard : Models1Group5.RangeDependencies.rangeCardinality (.oneTo u) = u.stop.val.toNat :=
      Models1Group5.Topic9.mix7_oneTo_cardinality u.stop hnn
    refine ⟨by change (int 1).val.natAbs ≤ 2 ^ 31; rw [h1v]; decide,
            by change (int 1).val.natAbs ≤ 2 ^ 31; rw [h1v]; decide,
            hst,
            by change (int 1).val ≠ 0; rw [h1v]; omega,
            by rw [hcard]; omega,
            hnn⟩
  | unit u =>
    have hf : u.start.val.natAbs ≤ 2 ^ 31 := hr.1
    have hl : u.stop.val.natAbs ≤ 2 ^ 31 := hr.2
    have hcard : Models1Group5.RangeDependencies.rangeCardinality (.unit u) ≤ 2 ^ 32 + 1 := by
      unfold Models1Group5.RangeDependencies.rangeCardinality
      cases Models1Group5.RangeDependencies.rangeIsEmpty (.unit u) with
      | true => simp only [↓reduceIte]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [Models1Group5.RangeDependencies.rangeFirst,
          Models1Group5.RangeDependencies.rangeLast,
          Models1Group5.RangeDependencies.rangeStep]
        have hstep1 : (JuliaLean.base.int.sub (int 1) (int 0)).val = 1 := by decide
        rw [hstep1, Int.ediv_one]
        omega
    refine ⟨hf, by change (int 1).val.natAbs ≤ 2 ^ 31; rw [h1v]; decide, hl,
            by change (int 1).val ≠ 0; rw [h1v]; omega, hcard, trivial⟩
  | stepped s =>
    have hf : s.start.val.natAbs ≤ 2 ^ 31 := hr.1
    have hs : s.step.val.natAbs ≤ 2 ^ 31 := hr.2.1
    have hl : s.stop.val.natAbs ≤ 2 ^ 31 := hr.2.2
    have hsne : s.step.val ≠ 0 := hrc.1
    have hcard : Models1Group5.RangeDependencies.rangeCardinality (.stepped s) ≤ 2 ^ 32 + 1 := by
      unfold Models1Group5.RangeDependencies.rangeCardinality
      cases he : Models1Group5.RangeDependencies.rangeIsEmpty (.stepped s) with
      | true => simp only [↓reduceIte]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [Models1Group5.RangeDependencies.rangeFirst,
          Models1Group5.RangeDependencies.rangeLast,
          Models1Group5.RangeDependencies.rangeStep]
        have hpos : 0 < s.step.val.natAbs := Int.natAbs_pos.mpr hsne
        have hle : (s.stop.val - s.start.val).natAbs ≤ 2 ^ 32 := by omega
        have hmod0 : (s.stop.val - s.start.val) % s.step.val = 0 := by
          have h2 := hrc.2
          rw [he] at h2
          exact h2
        have hmulEq : s.step.val * ((s.stop.val - s.start.val) / s.step.val) =
            s.stop.val - s.start.val := by
          have := Int.mul_ediv_add_emod (s.stop.val - s.start.val) s.step.val
          rw [hmod0, Int.add_zero] at this
          exact this
        have hqNat : ((s.stop.val - s.start.val) / s.step.val).natAbs ≤ 2 ^ 32 := by
          have h1 : ((s.stop.val - s.start.val) / s.step.val).natAbs ≤
              s.step.val.natAbs * ((s.stop.val - s.start.val) / s.step.val).natAbs :=
            Nat.le_mul_of_pos_left _ hpos
          rw [← Int.natAbs_mul, hmulEq] at h1
          exact Nat.le_trans h1 hle
        change ((s.stop.val - s.start.val) / s.step.val).toNat + 1 ≤ 2 ^ 32 + 1
        omega
    refine ⟨hf, hs, hl, hsne, hcard, trivial⟩

private theorem rt_machineAxisCount_exact (r : Models1Group5.RangeDependencies.OrdinalRange64)
    (count : I64) (hrc : Models1Group5.RangeDependencies.RangeConstructible r)
    (hr : ReasonableOrdinalRange r) (hm : Models1Group5.MachineAxisCount r count) :
    count.val = (Models1Group5.RangeDependencies.rangeCardinality r : Int) ∧
    0 ≤ count.val ∧ count.val ≤ 2 ^ 32 + 1 := by
  have ⟨_, _, _, _, hcard, hnn⟩ := rt_range_bounds r hrc hr
  have hcb := Models1Group5.Topic9.scalar7_i64_bounds count
  cases r with
  | oneTo u =>
    have heq : count = u.stop := hm
    subst heq
    have hcn := Models1Group5.Topic9.mix7_oneTo_cardinality u.stop hnn
    have hst : u.stop.val.natAbs ≤ 2 ^ 31 := hr.2
    rw [hcn]
    omega
  | unit u =>
    change (count.val - (Models1Group5.RangeDependencies.rangeCardinality (.unit u) : Int)) %
      18446744073709551616 = 0 at hm
    omega
  | stepped s =>
    change (count.val - (Models1Group5.RangeDependencies.rangeCardinality (.stepped s) : Int)) %
      18446744073709551616 = 0 at hm
    omega

private theorem rt_machineAxisAddress_iff_declared
    (r : Models1Group5.RangeDependencies.OrdinalRange64) (i : I64)
    (hrc : Models1Group5.RangeDependencies.RangeConstructible r)
    (hr : ReasonableOrdinalRange r) :
    Models1Group5.MachineAxisAddress r i ↔ Models1Group5.DeclaredAxisMember r i := by
  constructor
  · rintro ⟨count, hm, hlt⟩
    have ⟨_, hnn, hle⟩ := rt_machineAxisCount_exact r count hrc hr hm
    have hib := Models1Group5.Topic9.scalar7_i64_bounds i
    change (i.val - 1) % 18446744073709551616 < count.val % 18446744073709551616 at hlt
    exact ⟨count, hm, by omega, by omega⟩
  · rintro ⟨count, hm, h1, h2⟩
    have ⟨_, hnn, hle⟩ := rt_machineAxisCount_exact r count hrc hr hm
    refine ⟨count, hm, ?_⟩
    change (i.val - 1) % 18446744073709551616 < count.val % 18446744073709551616
    omega

/-! ## 1. `multidimcov-logicalindex-mutable-mask` (`.refuted`) -/

def LogicalIndexTracksMaskReasonable : Prop :=
  ∀ (M K S : Type) (readMask : M → K → Result Bool) (mask : M)
    (before after : List Bool) (trace : List (K × S)) (position : Nat),
    ReasonableInt (after.length : Int) → ReasonableInt (position : Int) →
    before.length = after.length → trace.length = after.length →
    (after.length : Int) ≤ IntTy.max .i64 → position ≤ after.length →
    (∀ pair ∈ trace.zip after, readMask mask pair.1.1 = .ok pair.2) →
    let L : LogicalIndex M := ⟨mask, int (before.count true)⟩
    let n := int ((after.take position).count true + 1)
    (logicalIterate readMask L n (trace.drop position)).map
      (fun output => output.map (fun pair => pair.1)) =
      .ok ((((trace.drop position).zip (after.drop position)).find? (fun pair => pair.2)).map
        (fun pair => pair.1.1))

theorem logicalIndexTracksMaskReasonable_weaken :
    LogicalIndexTracksMask → LogicalIndexTracksMaskReasonable :=
  fun h M K S readMask mask before after trace position _ _ h1 h2 h3 h4 h5 =>
    h M K S readMask mask before after trace position h1 h2 h3 h4 h5

theorem logicalIndexTracksMaskReasonable_refuted : ¬ LogicalIndexTracksMaskReasonable := by
  intro h
  have bad := h (List Bool) I64 I64 vectorRead [true, true] [true, false] [true, true]
    [(int 1, int 2), (int 2, int 3)] 1 (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by
      intro pair member
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> decide)
  have counter :
      ((logicalIterate vectorRead (⟨[true, true], int 1⟩ : LogicalIndex (List Bool))
        (int 2) [(int 2, int 3)]).map (fun output => output.map (fun pair => pair.1))) = .ok none := by
    decide +kernel
  change ((logicalIterate vectorRead (⟨[true, true], int 1⟩ : LogicalIndex (List Bool))
    (int 2) [(int 2, int 3)]).map (fun output => output.map (fun pair => pair.1))) =
      (Except.ok (some (int 2)) : LR (Option I64)) at bad
  rw [counter] at bad
  contradiction

/-! ## 2. `broadcastviews-cartesian-alias` (`.refuted`) -/

def AliasAssignFreshReasonable : Prop :=
  ∀ (V : Type) (parent : CellArray V) (I J : List AliasData.Idx) (position : List Int),
    ReasonableArray (parent.axes.map (fun r => (r.start.val, r.last.val))) parent.cells.length →
    (∀ x ∈ position, ReasonableInt x) →
    position ∈ AliasData.positions I → position ∈ AliasData.positions J →
    Alias.mightalias (parent, I) (parent, J) = .ok true

theorem aliasAssignFreshReasonable_weaken :
    AliasAssignFresh → AliasAssignFreshReasonable :=
  fun h V parent I J position _ _ hI hJ => h V parent I J position hI hJ

theorem aliasAssignFreshReasonable_refuted : ¬ AliasAssignFreshReasonable := by
  intro h
  let parent : CellArray I64 := ⟨0, [⟨int 1, int 1, 3⟩, ⟨int 1, int 1, 3⟩],
    ([1, 4, 7, 2, 5, 8, 3, 6, 9] : List Int).map (fun x => some (int x))⟩
  have hpar : ReasonableArray (parent.axes.map (fun r => (r.start.val, r.last.val)))
      parent.cells.length := by decide
  have hpos : ∀ x ∈ ([1, 1] : List Int), ReasonableInt x := by decide
  have bad := h I64 parent [.scalar 1, .urange 1 3]
    [.carts 2 [[3, 3], [2, 2], [1, 1]]] [1, 1] hpar hpos (by decide) (by decide)
  have counter :
      Alias.mightalias (parent, [.scalar 1, .urange 1 3])
        (parent, [.carts 2 [[3, 3], [2, 2], [1, 1]]]) = .ok false := by decide +kernel
  rw [counter] at bad
  contradiction

/-! ## 3. `multidimensional-bitassigned-bounds` (`.refuted`) -/

def BitAssignedBoundsCorrectReasonable : Prop :=
  ∀ (rank : Nat) (B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields rank)
    (I0 : I64) (I : CI),
    ReasonableShape (Models1Group6.BitShapeValues B) →
    ReasonableJInt I0 → I.length ≤ 32 → (∀ x ∈ I, ReasonableJInt x) →
    Models1Group6.BitConstructorMetadata B → (I.length : Int) ≤ IntTy.max .i64 →
    JuliaLean.base.multidimensional.Models1Group6.bitArrayIsassigned B I0 I =
      .ok (Models1Group6.BitDocumentedBounds B I0 I)

theorem bitAssignedBoundsCorrectReasonable_weaken :
    Models1Group6.BitAssignedBoundsCorrect → BitAssignedBoundsCorrectReasonable :=
  fun h rank B I0 I _ _ _ _ hmeta hlen => h rank B I0 I hmeta hlen

theorem bitAssignedBoundsCorrectReasonable_refuted : ¬ BitAssignedBoundsCorrectReasonable := by
  intro h
  let B : JuliaLean.base.multidimensional.Models1Group6.BitArrayFields 3 :=
    ⟨int 8, ⟨[int 2, int 2, int 2], rfl⟩⟩
  have hshape : ReasonableShape (Models1Group6.BitShapeValues B) := by decide
  have hI0 : ReasonableJInt (int 1) := by decide
  have hIlen : ([int 1] : CI).length ≤ 32 := by decide
  have hI : ∀ x ∈ ([int 1] : CI), ReasonableJInt x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx; decide
  have hmeta : Models1Group6.BitConstructorMetadata B := by
    refine ⟨by decide, by decide, ?_⟩
    decide
  have hmod := Models1Group6.Topic9Group19.Models1G6BitassignedModularProtocol_proven
    3 B (int 1) [int 1] (by decide) (by decide)
  have hcomp : JuliaLean.base.multidimensional.Models1Group6.bitArrayIsassigned B (int 1) [int 1] = .ok true := by
    rw [hmod]; decide
  have hexp : Models1Group6.BitDocumentedBounds B (int 1) [int 1] = false := by decide
  have hres := h 3 B (int 1) [int 1] hshape hI0 hIlen hI hmeta (by decide)
  rw [hcomp, hexp] at hres
  cases hres

/-! ## 4. `multidimensional-region-intersection-geometry` (`.refuted`) -/

def RegionIntersectionGeometryReasonable : Prop :=
  ∀ (a b : Models1Group5.Region64),
    ReasonableRegion a → ReasonableRegion b →
    ReasonableShape (a.map (fun r => (Models1Group5.RangeDependencies.rangeCardinality r : Int))) →
    ReasonableShape (b.map (fun r => (Models1Group5.RangeDependencies.rangeCardinality r : Int))) →
    Models1Group5.RegionDomain a → Models1Group5.RegionDomain b → a.length = b.length →
    match (Models1Group5.regionIntersect a b).run with
    | some (.ok output) =>
        Models1Group5.RegionDomain output ∧ output.length = a.length ∧
        ∀ point : CI, Models1Group5.TupleFits point →
          (Models1Group5.SetContracts.ContainsPoint output point ↔
            Models1Group5.SetContracts.ContainsPoint a point ∧
            Models1Group5.SetContracts.ContainsPoint b point)
    | some (.error (.jl (.overflowError _))) =>
        Models1Group5.SetContracts.StrideIntersectionOverflow a b
    | some (.error _) | none => False

theorem regionIntersectionGeometryReasonable_weaken :
    Models1Group5.SetContracts.RegionIntersectionGeometry →
      RegionIntersectionGeometryReasonable :=
  fun h a b _ _ _ _ ha hb hlen => h a b ha hb hlen

section IntersectRefutation

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group5.RegionSetDependencies

private theorem whileLoop_cont {σ ρ ε : Type}
    (step : σ → Except ε (ρ ⊕ σ)) (s s' : σ) (h : step s = .ok (.inr s')) :
    JuliaLean.base.reduce.whileLoop step s = JuliaLean.base.reduce.whileLoop step s' := by
  rw [JuliaLean.base.reduce.whileLoop, h]

private theorem whileLoop_done {σ ρ ε : Type}
    (step : σ → Except ε (ρ ⊕ σ)) (s : σ) (r : ρ) (h : step s = .ok (.inl r)) :
    JuliaLean.base.reduce.whileLoop step s = some (.ok r) := by
  rw [JuliaLean.base.reduce.whileLoop, h]

private def ix_r : JuliaLean.base.range.StepRange I64 I64 :=
  ⟨int 2097153, int 3145729, int 5242882⟩

private def ix_s : JuliaLean.base.range.StepRange I64 I64 :=
  ⟨int 1, int 5242881, int 5242882⟩

private theorem ix_bgcd : (binaryGcd64 (int 5242881) (int 3145729)).run = some (.ok (int 1)) := by
  unfold binaryGcd64
  have hzb : JuliaLean.base.int.trailing_zeros (int 3145729) = int 0 :=
    Subtype.ext (by rw [JuliaLean.Proofs.base.int.trailing_zeros_val]; decide)
  have hza : JuliaLean.base.int.trailing_zeros (int 5242881) = int 0 :=
    Subtype.ext (by rw [JuliaLean.Proofs.base.int.trailing_zeros_val]; decide)
  have hshr0 : JuliaLean.base.int.shr_Int (int 3145729) (int 0) = int 3145729 :=
    Subtype.ext (by rw [(JuliaLean.Proofs.base.int.shiftIntCount_proven .i64 _ _).1]; decide)
  let step : I64 × I64 × I64 → RegionResult (I64 ⊕ I64 × I64 × I64) := fun state => do
    let (a, b, za) := state
    if JuliaLean.base.int.eqSame a (int 0) then return .inl b
    let a := JuliaLean.base.int.shr_Int a za
    let (absd, diff) := absdiff64 a b
    let za := JuliaLean.base.int.trailing_zeros diff
    let b := JuliaLean.base.int.jmin a b
    return .inr (absd, b, za)
  have hs1 : step (int 5242881, int 3145729, int 0) = .ok (.inr (int 2097152, int 3145729, int 21)) := by
    have ha : JuliaLean.base.int.shr_Int (int 5242881) (int 0) = int 5242881 :=
      Subtype.ext (by rw [(JuliaLean.Proofs.base.int.shiftIntCount_proven .i64 _ _).1]; decide)
    have htz : JuliaLean.base.int.trailing_zeros (int 2097152) = int 21 :=
      Subtype.ext (by rw [JuliaLean.Proofs.base.int.trailing_zeros_val]; decide)
    have hd : absdiff64 (int 5242881) (int 3145729) = (int 2097152, int 2097152) := by decide
    have hm : JuliaLean.base.int.jmin (int 5242881) (int 3145729) = int 3145729 :=
      Subtype.ext (by rw [JuliaLean.Proofs.base.int.jmin_val]; decide)
    have hneq : JuliaLean.base.int.eqSame (int 5242881) (int 0) = false := by decide
    dsimp only [step]
    rw [hneq, ite_eq_right (fun h => Bool.false_ne_true h), ha, hd, htz, hm]; rfl
  have hs2 : step (int 2097152, int 3145729, int 21) = .ok (.inr (int 3145728, int 1, int 20)) := by
    have ha : JuliaLean.base.int.shr_Int (int 2097152) (int 21) = int 1 :=
      Subtype.ext (by rw [(JuliaLean.Proofs.base.int.shiftIntCount_proven .i64 _ _).1]; decide)
    have hd : absdiff64 (int 1) (int 3145729) = (int 3145728, int (-3145728)) := by decide
    have htz : JuliaLean.base.int.trailing_zeros (int (-3145728)) = int 20 :=
      Subtype.ext (by rw [JuliaLean.Proofs.base.int.trailing_zeros_val]; decide)
    have hm : JuliaLean.base.int.jmin (int 1) (int 3145729) = int 1 :=
      Subtype.ext (by rw [JuliaLean.Proofs.base.int.jmin_val]; decide)
    have hneq : JuliaLean.base.int.eqSame (int 2097152) (int 0) = false := by decide
    dsimp only [step]
    rw [hneq, ite_eq_right (fun h => Bool.false_ne_true h), ha, hd, htz, hm]; rfl
  have hs3 : step (int 3145728, int 1, int 20) = .ok (.inr (int 2, int 1, int 1)) := by
    have ha : JuliaLean.base.int.shr_Int (int 3145728) (int 20) = int 3 :=
      Subtype.ext (by rw [(JuliaLean.Proofs.base.int.shiftIntCount_proven .i64 _ _).1]; decide)
    have hd : absdiff64 (int 3) (int 1) = (int 2, int 2) := by decide
    have htz : JuliaLean.base.int.trailing_zeros (int 2) = int 1 :=
      Subtype.ext (by rw [JuliaLean.Proofs.base.int.trailing_zeros_val]; decide)
    have hm : JuliaLean.base.int.jmin (int 3) (int 1) = int 1 :=
      Subtype.ext (by rw [JuliaLean.Proofs.base.int.jmin_val]; decide)
    have hneq : JuliaLean.base.int.eqSame (int 3145728) (int 0) = false := by decide
    dsimp only [step]
    rw [hneq, ite_eq_right (fun h => Bool.false_ne_true h), ha, hd, htz, hm]; rfl
  have hs4 : step (int 2, int 1, int 1) = .ok (.inr (int 0, int 1, int 64)) := by
    have ha : JuliaLean.base.int.shr_Int (int 2) (int 1) = int 1 :=
      Subtype.ext (by rw [(JuliaLean.Proofs.base.int.shiftIntCount_proven .i64 _ _).1]; decide)
    have hd : absdiff64 (int 1) (int 1) = (int 0, int 0) := by decide
    have htz : JuliaLean.base.int.trailing_zeros (int 0) = int 64 :=
      Subtype.ext (by rw [JuliaLean.Proofs.base.int.trailing_zeros_val]; decide)
    have hm : JuliaLean.base.int.jmin (int 1) (int 1) = int 1 :=
      Subtype.ext (by rw [JuliaLean.Proofs.base.int.jmin_val]; decide)
    have hneq : JuliaLean.base.int.eqSame (int 2) (int 0) = false := by decide
    dsimp only [step]
    rw [hneq, ite_eq_right (fun h => Bool.false_ne_true h), ha, hd, htz, hm]; rfl
  have hs5 : step (int 0, int 1, int 64) = .ok (.inl (int 1)) := by
    have heq : JuliaLean.base.int.eqSame (int 0) (int 0) = true := by decide
    dsimp only [step]
    rw [heq]; rfl
  have h1 : JuliaLean.base.reduce.whileLoop step (int 5242881, int 3145729, int 0) =
      some (.ok (int 1)) := by
    rw [whileLoop_cont step _ _ hs1]
    rw [whileLoop_cont step _ _ hs2]
    rw [whileLoop_cont step _ _ hs3]
    rw [whileLoop_cont step _ _ hs4]
    exact whileLoop_done step _ _ hs5
  have hshl : JuliaLean.base.int.shl_Int (int 1) (int 0) = int 1 :=
    Subtype.ext (by rw [(JuliaLean.Proofs.base.int.shiftIntCount_proven .i64 _ _).2.1]; decide)
  dsimp only
  rw [hzb, hza, hshr0]
  have habsA : JuliaLean.base.int.abs (int 5242881) = int 5242881 := by decide
  have habsB : JuliaLean.base.int.abs (int 3145729) = int 3145729 := by decide
  have hk0 : JuliaLean.base.int.jmin (int 0) (int 0) = int 0 :=
    Subtype.ext (by rw [JuliaLean.Proofs.base.int.jmin_val]; decide)
  rw [habsA, habsB, hk0]
  change Option.bind (JuliaLean.base.reduce.whileLoop step (int 5242881, int 3145729, int 0)) _ = _
  rw [h1]
  dsimp only [Option.bind, ExceptT.bindCont]
  rw [hshl]
  rfl

private theorem ix_lcm : (lcm64 (int 3145729) (int 5242881)).run = some (.ok (int 16492682805249)) := by
  unfold lcm64
  have hnz : (JuliaLean.base.int.eqSame (int 3145729) (int 0) ||
      JuliaLean.base.int.eqSame (int 5242881) (int 0)) = false := by decide
  rw [hnz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hgcd : (gcd64 (int 5242881) (int 3145729)).run = some (.ok (int 1)) := by
    unfold gcd64
    have h1 : JuliaLean.base.int.eqSame (int 5242881) (int 0) = false := by decide
    have h2 : JuliaLean.base.int.eqSame (int 3145729) (int 0) = false := by decide
    have h3 : JuliaLean.base.int.eqSame (int 5242881) (int (IntTy.min .i64)) = false := by decide
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    exact ix_bgcd
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont]
  dsimp only [ExceptT.run] at hgcd
  rw [hgcd]
  rfl

private theorem ix_gcdx :
    (gcdx64 (int 3145729) (int 5242881)).run = some (.ok (int 1, int (-2621438), int 1572863)) := by
  unfold gcdx64
  have hc1 : (JuliaLean.base.int.eqSame (int 3145729) (int 0) &&
      JuliaLean.base.int.eqSame (int 5242881) (int 0)) = false := by decide
  have hc2 : JuliaLean.base.int.eqSame (JuliaLean.base.int.abs (int 5242881)) (int 1) = false := by decide
  have hc3 : JuliaLean.base.int.eqSame (JuliaLean.base.int.abs (int 3145729)) (int 1) = false := by decide
  simp only [hc1, hc2, hc3, Bool.false_eq_true, ↓reduceIte]
  let step : I64 × I64 × I64 × I64 × I64 × I64 →
      RegionResult ((I64 × I64 × I64 × I64 × I64 × I64) ⊕ (I64 × I64 × I64 × I64 × I64 × I64)) :=
    fun state => do
      let (a, b, s0, s1, t0, t1) := state
      if JuliaLean.base.int.eqSame b (int 0) then return .inl state
      let (q, r) ← divrem64 a b
      return .inr (b, r, s1, gcdxUpdate64 s0 q s1, t1, gcdxUpdate64 t0 q t1)
  have hloop : JuliaLean.base.reduce.whileLoop step
      (int 3145729, int 5242881, int 1, int 0, int 0, int 1) =
      some (.ok (int 1, int 0, int (-2621438), int 5242881, int 1572863, int (-3145729))) := by
    rw [whileLoop_cont step _ (int 5242881, int 3145729, int 0, int 1, int 1, int 0) rfl]
    rw [whileLoop_cont step _ (int 3145729, int 2097152, int 1, int (-1), int 0, int 1) rfl]
    rw [whileLoop_cont step _ (int 2097152, int 1048577, int (-1), int 2, int 1, int (-1)) rfl]
    rw [whileLoop_cont step _ (int 1048577, int 1048575, int 2, int (-3), int (-1), int 2) rfl]
    rw [whileLoop_cont step _ (int 1048575, int 2, int (-3), int 5, int 2, int (-3)) rfl]
    rw [whileLoop_cont step _ (int 2, int 1, int 5, int (-2621438), int (-3), int 1572863) rfl]
    rw [whileLoop_cont step _ (int 1, int 0, int (-2621438), int 5242881, int 1572863, int (-3145729)) rfl]
    exact whileLoop_done step _ (int 1, int 0, int (-2621438), int 5242881, int 1572863, int (-3145729)) rfl
  change Option.bind (JuliaLean.base.reduce.whileLoop step
    (int 3145729, int 5242881, int 1, int 0, int 0, int 1)) _ = _
  rw [hloop]
  rfl

private theorem ix_run :
    (regionIntersect [.stepped ix_r] [.stepped ix_s]).run =
      some (.ok [.stepped ⟨int 8282993398035, int 16492682805249, int 8282993398034⟩]) := by
  have his : (intersectSteps ix_r ix_s).run =
      some (.ok ⟨int 8282993398035, int 16492682805249, int 8282993398034⟩) := by
    unfold intersectSteps
    have he : (rangeIsEmpty (.stepped ix_r) || rangeIsEmpty (.stepped ix_s)) = false := by decide
    rw [he]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ha1 : ascendingStep ix_r = .ok (int 2097153, int 3145729, int 5242882) := rfl
    have ha2 : ascendingStep ix_s = .ok (int 1, int 5242881, int 5242882) := rfl
    rw [ha1, ha2]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, liftRange, Option.bind]
    have h1 := ix_lcm
    have h2 := ix_gcdx
    dsimp only [ExceptT.run] at h1 h2
    rw [h1]
    dsimp only [Option.bind, ExceptT.bindCont]
    rw [h2]
    rfl
  unfold regionIntersect
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil]
  dsimp only [rangeIntersect64, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
    pure, ExceptT.pure]
  dsimp only [ExceptT.run] at his
  rw [his]
  rfl

theorem regionIntersectionGeometryReasonable_refuted :
    ¬ RegionIntersectionGeometryReasonable := by
  intro h
  have haR : ReasonableRegion [.stepped ix_r] := by
    refine ⟨by decide, ?_⟩
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨by decide, by decide, by decide⟩
  have hbR : ReasonableRegion [.stepped ix_s] := by
    refine ⟨by decide, ?_⟩
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨by decide, by decide, by decide⟩
  have haS : ReasonableShape (([.stepped ix_r] : Region64).map
      (fun r => (rangeCardinality r : Int))) := by decide
  have hbS : ReasonableShape (([.stepped ix_s] : Region64).map
      (fun r => (rangeCardinality r : Int))) := by decide
  have haD : Models1Group5.RegionDomain [.stepped ix_r] := by
    refine ⟨by unfold Models1Group5.TupleFits; decide, ?_⟩
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨by decide, by decide⟩
  have hbD : Models1Group5.RegionDomain [.stepped ix_s] := by
    refine ⟨by unfold Models1Group5.TupleFits; decide, ?_⟩
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨by decide, by decide⟩
  have hspec := h [.stepped ix_r] [.stepped ix_s] haR hbR haS hbS haD hbD rfl
  rw [ix_run] at hspec
  have hiff := hspec.2.2 [int 5242882] (by unfold Models1Group5.TupleFits; decide)
  have hmemA : Models1Group5.SetContracts.ContainsPoint [.stepped ix_r] [int 5242882] :=
    ⟨1, ⟨1, 0, by decide, by decide, rfl, by decide⟩⟩
  have hmemB : Models1Group5.SetContracts.ContainsPoint [.stepped ix_s] [int 5242882] :=
    ⟨1, ⟨1, 0, by decide, by decide, rfl, by decide⟩⟩
  obtain ⟨pos, d, q, hd, _, _, _⟩ := hiff.mpr ⟨hmemA, hmemB⟩
  have hzero : rangeCardinality (.stepped ⟨int 8282993398035, int 16492682805249, int 8282993398034⟩) = 0 := by
    decide
  omega

end IntersectRefutation

/-! ## 5. `multidimensional-native-cartesian-bounds-membership` (`.proven`) -/

def CartesianIntervalPromiseReasonable : Prop :=
  ∀ (axes : List JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Axis) (coordinates : CI),
    axes.length ≤ 32 → coordinates.length ≤ 32 →
    (∀ axis ∈ axes, ReasonableNativeAxis axis) →
    (∀ c ∈ coordinates, ReasonableJInt c) →
    Models1Group6.NativeBounds.TupleArity axes →
    Models1Group6.NativeBounds.TupleArity coordinates →
    (∀ axis ∈ axes, Models1Group6.NativeBounds.AxisConstructible axis) →
    ((JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkCartesian axes coordinates =
        .ok true) ↔ Models1Group6.NativeBounds.CoordinateIntervals axes coordinates) ∧
    ((JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkboundsCartesian axes coordinates =
        .ok true) ↔ Models1Group6.NativeBounds.CoordinateIntervals axes coordinates)

theorem cartesianIntervalPromiseReasonable_weaken :
    Models1Group6.NativeBounds.CartesianIntervalPromise → CartesianIntervalPromiseReasonable :=
  fun h axes coords _ _ _ _ ha hc hcon => h axes coords ha hc hcon

theorem cartesianIntervalPromiseReasonable_proven : CartesianIntervalPromiseReasonable := by
  intro axes coords _ _ haxes _ ha hc _
  have hproto := RegistryProofsTopic2.cartesianProtocol_proven axes coords ha hc
  have hiff : Models1Group6.NativeBounds.CoordinatesAccepted axes coords ↔
      Models1Group6.NativeBounds.CoordinateIntervals axes coords := by
    unfold Models1Group6.NativeBounds.CoordinatesAccepted Models1Group6.NativeBounds.CoordinateIntervals
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨?_, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, h2, h3⟩⟩
    · intro pair hmem
      have haMem : pair.1 ∈ axes := (List.of_mem_zip hmem).1
      have hra := haxes pair.1 haMem
      have hallow := h1 pair hmem
      cases hax : pair.1 with
      | oneTo u =>
        rw [hax] at hra hallow
        change (if 0 ≤ u.stop.val then 1 ≤ pair.2.val ∧ pair.2.val ≤ u.stop.val
          else pair.2.val ≤ u.stop.val ∨ 1 ≤ pair.2.val) at hallow
        rw [if_pos hra.1] at hallow
        exact hallow
      | unitRange u =>
        rw [hax] at hallow
        exact hallow
    · intro pair hmem
      have haMem : pair.1 ∈ axes := (List.of_mem_zip hmem).1
      have hra := haxes pair.1 haMem
      have hint := h1 pair hmem
      cases hax : pair.1 with
      | oneTo u =>
        rw [hax] at hra hint
        change (if 0 ≤ u.stop.val then 1 ≤ pair.2.val ∧ pair.2.val ≤ u.stop.val
          else pair.2.val ≤ u.stop.val ∨ 1 ≤ pair.2.val)
        rw [if_pos hra.1]
        exact hint
      | unitRange u =>
        rw [hax] at hint
        exact hint
  exact ⟨hproto.1.trans hiff, hproto.2.2.1.trans hiff⟩

/-! ## 6. `multidimensional-region-scalar-declared-axes` (`.proven`) -/

def RegionScalarAccessRespectsDeclaredAxesReasonable : Prop :=
  ∀ (region : Models1Group5.Region64) (indices : CI),
    ReasonableRegion region → (∀ i ∈ indices, ReasonableJInt i) →
    Models1Group5.RegionDomain region → region.length = indices.length →
    match Models1Group5.regionScalarGet region indices with
    | .ok _ => Models1Group5.DeclaredRegionMember region indices
    | .error (.jl .boundsError) => ¬ Models1Group5.DeclaredRegionMember region indices
    | .error _ => False

theorem regionScalarAccessRespectsDeclaredAxesReasonable_weaken :
    Models1Group5.RegionScalarAccessRespectsDeclaredAxes →
      RegionScalarAccessRespectsDeclaredAxesReasonable :=
  fun h region indices _ _ hdom hlen => h region indices hdom hlen

private theorem rt_machineRegionAddress_iff_declared
    (region : Models1Group5.Region64) (indices : CI)
    (hrc : ∀ r ∈ region, Models1Group5.RangeDependencies.RangeConstructible r)
    (hr : ∀ r ∈ region, ReasonableOrdinalRange r) :
    Models1Group5.MachineRegionAddress region indices ↔
      Models1Group5.DeclaredRegionMember region indices := by
  induction region generalizing indices with
  | nil =>
    cases indices <;> exact Iff.rfl
  | cons a as ih =>
    cases indices with
    | nil => exact Iff.rfl
    | cons i is =>
      unfold Models1Group5.MachineRegionAddress Models1Group5.DeclaredRegionMember
        Models1Group5.Coordinatewise
      exact and_congr
        (rt_machineAxisAddress_iff_declared a i (hrc a List.mem_cons_self) (hr a List.mem_cons_self))
        (ih is
          (fun r h => hrc r (List.mem_cons_of_mem _ h))
          (fun r h => hr r (List.mem_cons_of_mem _ h)))

theorem regionScalarAccessRespectsDeclaredAxesReasonable_proven :
    RegionScalarAccessRespectsDeclaredAxesReasonable := by
  intro region indices hrr _ hdom hlen
  have hmach := Models1Group5.Topic9.Models1G5RegionScalarMachineGeometry_proven region indices hdom hlen
  have hiff := rt_machineRegionAddress_iff_declared region indices hdom.2 hrr.2
  cases hget : Models1Group5.regionScalarGet region indices with
  | ok res =>
    rw [hget] at hmach
    exact hiff.mp hmach.1
  | error e =>
    rw [hget] at hmach
    cases e with
    | jl je =>
      cases je with
      | boundsError => exact fun hd => hmach (hiff.mpr hd)
      | _ => exact hmach
    | _ => exact hmach

/-! ## 7. `multidimensional-linearindices-general-constructor` (`.proven`) -/

def LinearGeneralConstructorCorrectReasonable : Prop :=
  ∀ ranges : Models1Group5.Region64,
    ReasonableRegion ranges →
    Models1Group5.LinearRegionDomain ranges →
    (∃ axis ∈ ranges, ¬ Models1Group5.LinearAxisHasUnitType axis) →
    match Models1Group5.linearIndicesGeneralStored ranges with
    | .error (.jl (.argumentError _)) =>
        ∃ axis ∈ ranges, Models1Group5.LinearAxisStrideValue axis ≠ 1
    | .error _ => False
    | .ok result =>
        (∀ axis ∈ ranges, Models1Group5.LinearAxisStrideValue axis = 1) ∧
        result.indices.length = ranges.length ∧
        Models1Group5.LinearShapeValue result.indices = Models1Group5.LinearShapeValue ranges ∧
        ∀ (position : Nat) (before : Models1Group5.RangeDependencies.OrdinalRange64),
          ranges[position]? = some before →
          ∃ after : JuliaLean.base.range.UnitRange I64,
            result.indices[position]? = some (.unit after) ∧
            Models1Group5.RangeDependencies.RangeConstructible (.unit after) ∧
            after.start.val = Models1Group5.LinearAxisFirstValue before ∧
            ∀ value : Int,
              (after.start.val ≤ value ∧ value ≤ after.stop.val) ↔
                (Models1Group5.LinearAxisFirstValue before ≤ value ∧
                  value ≤ Models1Group5.LinearAxisLastValue before)

theorem linearGeneralConstructorCorrectReasonable_weaken :
    Models1Group5.LinearGeneralConstructorCorrect → LinearGeneralConstructorCorrectReasonable :=
  fun h ranges _ hdom hstep => h ranges hdom hstep

private theorem rt_linear_axis_unit (before : Models1Group5.RangeDependencies.OrdinalRange64)
    (hrc : Models1Group5.RangeDependencies.RangeConstructible before)
    (hr : ReasonableOrdinalRange before)
    (hstep1 : Models1Group5.LinearAxisStrideValue before = 1) :
    ∃ after : JuliaLean.base.range.UnitRange I64,
      Models1Group5.RangeDependencies.rangeUnit
        (Models1Group5.RangeDependencies.rangeFirst before)
        (Models1Group5.RangeDependencies.rangeLast before) = .ok (.unit after) ∧
      Models1Group5.RangeDependencies.RangeConstructible (.unit after) ∧
      Models1Group5.LinearAxisSizeValue (.unit after) = Models1Group5.LinearAxisSizeValue before ∧
      after.start.val = Models1Group5.LinearAxisFirstValue before ∧
      ∀ value : Int,
        (after.start.val ≤ value ∧ value ≤ after.stop.val) ↔
          (Models1Group5.LinearAxisFirstValue before ≤ value ∧
            value ≤ Models1Group5.LinearAxisLastValue before) := by
  obtain ⟨raw, hmake, hstart, hrc', _⟩ :=
    RegistryProofsTopic3.makeUnit_spec
      (Models1Group5.RangeDependencies.rangeFirst before)
      (Models1Group5.RangeDependencies.rangeLast before)
  have hrun : Models1Group5.RangeDependencies.rangeUnit
      (Models1Group5.RangeDependencies.rangeFirst before)
      (Models1Group5.RangeDependencies.rangeLast before) = .ok (.unit raw) := by
    unfold Models1Group5.RangeDependencies.rangeUnit
    rw [hmake]; rfl
  have ⟨hfB, _, hlB, _, _, hnn⟩ := rt_range_bounds before hrc hr
  have hstop_eq : raw.stop.val =
      if (Models1Group5.RangeDependencies.rangeFirst before).val ≤
          (Models1Group5.RangeDependencies.rangeLast before).val
      then (Models1Group5.RangeDependencies.rangeLast before).val
      else (Models1Group5.RangeDependencies.rangeFirst before).val - 1 := by
    have hu := RegistryProofsTopic3.unitStop_eq
      (Models1Group5.RangeDependencies.rangeFirst before)
      (Models1Group5.RangeDependencies.rangeLast before)
    unfold Models1Group5.RangeDependencies.makeUnit
      JuliaLean.base.range.UnitRange_T_new at hmake
    dsimp only [JuliaLean.base.range.JUnitrangeLast.unitrangeLast,
      bind, Except.bind, pure, Except.pure] at hmake
    rw [hu] at hmake
    simp only [Except.ok.injEq] at hmake
    rw [← hmake]
    dsimp only
    by_cases hle : (Models1Group5.RangeDependencies.rangeFirst before).val ≤
        (Models1Group5.RangeDependencies.rangeLast before).val
    · rw [if_pos hle, if_pos hle]
    · rw [if_neg hle, if_neg hle]
      exact wrapInt_of_inRange .i64 _ (by
        change -9223372036854775808 ≤
            (Models1Group5.RangeDependencies.rangeFirst before).val - 1 ∧
          (Models1Group5.RangeDependencies.rangeFirst before).val - 1 ≤ 9223372036854775807
        omega)
  have hfirst_eq : Models1Group5.LinearAxisFirstValue before =
      (Models1Group5.RangeDependencies.rangeFirst before).val := by
    cases before with
    | oneTo _ => change 1 = (int 1).val; decide
    | unit _ => rfl
    | stepped _ => rfl
  have hlast_eq : Models1Group5.LinearAxisLastValue before =
      (Models1Group5.RangeDependencies.rangeLast before).val := by
    cases before <;> rfl
  refine ⟨raw, hrun, hrc', ?_, ?_, ?_⟩
  · have hsize_raw : Models1Group5.LinearAxisSizeValue (.unit raw) =
        raw.stop.val - raw.start.val + 1 := by
      unfold Models1Group5.LinearAxisSizeValue
      dsimp only
      rw [hstart, hstop_eq]
      apply rt_linearShapeResidue_eq
      · split <;> omega
      · split <;> omega
    rw [hsize_raw, hstart, hstop_eq]
    cases before with
    | oneTo u =>
      have h1v : (Models1Group5.RangeDependencies.rangeFirst (.oneTo u)).val = 1 := by
        change (int 1).val = 1; decide
      unfold Models1Group5.LinearAxisSizeValue
      dsimp only [Models1Group5.RangeDependencies.rangeLast]
      rw [h1v]
      by_cases hle : 1 ≤ u.stop.val
      · simp only [hle, ↓reduceIte]; omega
      · simp only [hle, ↓reduceIte]; omega
    | unit u =>
      unfold Models1Group5.LinearAxisSizeValue
      dsimp only [Models1Group5.RangeDependencies.rangeFirst,
        Models1Group5.RangeDependencies.rangeLast] at hfB hlB ⊢
      rw [rt_linearShapeResidue_eq _ (by omega) (by omega)]
      rcases hrc with hle | hemp
      · simp only [hle, ↓reduceIte]
      · by_cases hle' : u.start.val ≤ u.stop.val
        · simp only [hle', ↓reduceIte]
        · simp only [hle', ↓reduceIte]; omega
    | stepped s =>
      have hs1 : s.step.val = 1 := hstep1
      unfold Models1Group5.LinearAxisSizeValue
      dsimp only [Models1Group5.RangeDependencies.rangeFirst,
        Models1Group5.RangeDependencies.rangeLast] at hfB hlB ⊢
      rw [hs1]
      by_cases hle : s.start.val ≤ s.stop.val
      · have hcond : ¬ ((0 < (1 : Int) ∧ s.stop.val < s.start.val) ∨ ((1 : Int) < 0 ∧ s.start.val < s.stop.val)) := by omega
        simp only [hle, hcond, ↓reduceIte, Int.ediv_one]
        rw [rt_linearShapeResidue_eq _ (by omega) (by omega)]
      · have hcond : (0 < (1 : Int) ∧ s.stop.val < s.start.val) ∨ ((1 : Int) < 0 ∧ s.start.val < s.stop.val) :=
          Or.inl ⟨by decide, by omega⟩
        simp only [hle, hcond, ↓reduceIte]; omega
  · rw [hstart, hfirst_eq]
  · intro value
    rw [hstart, hstop_eq, hfirst_eq, hlast_eq]
    by_cases hle : (Models1Group5.RangeDependencies.rangeFirst before).val ≤
        (Models1Group5.RangeDependencies.rangeLast before).val
    · rw [if_pos hle]
    · rw [if_neg hle]
      constructor <;> intro hv <;> omega

private theorem rt_linear_map_units :
    ∀ (ranges : Models1Group5.Region64),
      (∀ r ∈ ranges, Models1Group5.RangeDependencies.RangeConstructible r) →
      (∀ r ∈ ranges, ReasonableOrdinalRange r) →
      (∀ r ∈ ranges, Models1Group5.LinearAxisStrideValue r = 1) →
      ∃ out : Models1Group5.Region64,
        ranges.mapM (fun rng => Models1Group5.RangeDependencies.rangeUnit
          (Models1Group5.RangeDependencies.rangeFirst rng)
          (Models1Group5.RangeDependencies.rangeLast rng)) = .ok out ∧
        out.length = ranges.length ∧
        Models1Group5.LinearShapeValue out = Models1Group5.LinearShapeValue ranges ∧
        ∀ (position : Nat) (before : Models1Group5.RangeDependencies.OrdinalRange64),
          ranges[position]? = some before →
          ∃ after : JuliaLean.base.range.UnitRange I64,
            out[position]? = some (.unit after) ∧
            Models1Group5.RangeDependencies.RangeConstructible (.unit after) ∧
            after.start.val = Models1Group5.LinearAxisFirstValue before ∧
            ∀ value : Int,
              (after.start.val ≤ value ∧ value ≤ after.stop.val) ↔
                (Models1Group5.LinearAxisFirstValue before ≤ value ∧
                  value ≤ Models1Group5.LinearAxisLastValue before)
  | [], _, _, _ => ⟨[], rfl, rfl, rfl, fun _ _ h => by cases h⟩
  | r :: rs, hrc, hrr, hs1 => by
    obtain ⟨a, haRun, haRc, haSz, haSt, haInt⟩ :=
      rt_linear_axis_unit r (hrc r List.mem_cons_self) (hrr r List.mem_cons_self)
        (hs1 r List.mem_cons_self)
    obtain ⟨out, houtRun, houtLen, houtSz, houtGet⟩ :=
      rt_linear_map_units rs
        (fun x hx => hrc x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrr x (List.mem_cons_of_mem _ hx))
        (fun x hx => hs1 x (List.mem_cons_of_mem _ hx))
    refine ⟨.unit a :: out, ?_, by simp [houtLen], ?_, ?_⟩
    · simp only [List.mapM_cons, haRun, houtRun, bind, Except.bind, pure, Except.pure]
    · unfold Models1Group5.LinearShapeValue at houtSz ⊢
      simp only [List.map_cons, haSz, houtSz]
    · intro pos before hget
      cases pos with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact ⟨a, rfl, haRc, haSt, haInt⟩
      | succ k =>
        exact houtGet k before hget

theorem linearGeneralConstructorCorrectReasonable_proven :
    LinearGeneralConstructorCorrectReasonable := by
  intro ranges hrr hdom _
  unfold Models1Group5.linearIndicesGeneralStored
  have hstepEq : ∀ r : Models1Group5.RangeDependencies.OrdinalRange64,
      JuliaLean.base.int.eqSame (Models1Group5.RangeDependencies.rangeStep r) (int 1) =
        decide (Models1Group5.LinearAxisStrideValue r = 1) := by
    intro r
    rw [Models1Group5.Topic9.scalar7_eqSame]
    have h1v : (int 1).val = 1 := by decide
    rw [h1v]
    cases r with
    | oneTo _ => change decide ((int 1).val = 1) = decide ((1 : Int) = 1); rw [h1v]
    | unit _ => change decide ((int 1).val = 1) = decide ((1 : Int) = 1); rw [h1v]
    | stepped _ => rfl
  by_cases hall : ranges.all (fun r =>
      JuliaLean.base.int.eqSame (Models1Group5.RangeDependencies.rangeStep r) (int 1)) = true
  · rw [if_pos hall]
    have hs1 : ∀ r ∈ ranges, Models1Group5.LinearAxisStrideValue r = 1 := by
      intro r hr
      have hb := List.all_eq_true.mp hall r hr
      rw [hstepEq r, decide_eq_true_eq] at hb
      exact hb
    obtain ⟨out, hmap, hlen, hsz, hget⟩ := rt_linear_map_units ranges hdom.2 hrr.2 hs1
    rw [hmap]
    simp only [bind, Except.bind, pure, Except.pure]
    exact ⟨hs1, hlen, hsz, hget⟩
  · rw [if_neg hall]
    change ∃ axis ∈ ranges, Models1Group5.LinearAxisStrideValue axis ≠ 1
    have hnot : ¬ (∀ r ∈ ranges, Models1Group5.LinearAxisStrideValue r = 1) := by
      intro h1
      apply hall
      apply List.all_eq_true.mpr
      intro r hr
      rw [hstepEq r, decide_eq_true (h1 r hr)]
    exact Classical.byContradiction fun hne =>
      hnot fun r hr => Classical.byContradiction fun hne1 => hne ⟨r, hr, hne1⟩

/-! ## 8. `multidimensional-partition-vector-first` (`.proven`) -/

def PartitionVectorFirstGeometryReasonable : Prop :=
  ∀ view : Models1Group5.CollectionPartition.CartesianPartitionVector64,
    ReasonableOrdinalRange view.parent.parentAxis →
    ReasonableOrdinalRange
      (Models1Group5.CollectionPartition.baseRangeOrdinal
        (Models1Group5.CollectionPartition.selectorBase view.selection)) →
    Models1Group5.CollectionPartition.PartitionVectorDomain view →
    match Models1Group5.CollectionPartition.partitionVectorIterateFirst view with
    | .ok none => Models1Group5.CollectionPartition.SelectorCardinality view.selection = 0
    | .ok (some (value, (state, counter))) =>
        0 < Models1Group5.CollectionPartition.SelectorCardinality view.selection ∧
        state = value ∧ counter.val = 1 ∧
        ∃ coordinate : I64, value = [coordinate] ∧
          (coordinate.val -
            ((Models1Group5.RangeDependencies.rangeFirst view.parent.parentAxis).val +
              ((Models1Group5.CollectionPartition.selectorFirst view.selection).val - 1) *
                (Models1Group5.RangeDependencies.rangeStep view.parent.parentAxis).val)) %
            ((2 : Int) ^ 64) = 0
    | .error _ => False

theorem partitionVectorFirstGeometryReasonable_weaken :
    Models1Group5.CollectionPartition.PartitionVectorFirstGeometry →
      PartitionVectorFirstGeometryReasonable :=
  fun h view _ _ hdom => h view hdom

private theorem rt_add_sub_one_cancel (x : I64) :
    JuliaLean.base.int.add (JuliaLean.base.int.sub x (int 1)) (int 1) = x := by
  apply Subtype.ext
  rw [Models1Group5.Topic9.scalar7_add_val, rt_sub_int_val]
  have h1v : (int 1).val = 1 := by decide
  rw [h1v, JuliaLean.Proofs.base.int.wrapInt_add_left]
  have heq : x.val - 1 + 1 = x.val := by omega
  rw [heq]
  exact wrapInt_of_inRange .i64 x.val x.property

private theorem rt_baseRange_length_exact (r : JuliaLean.base.indices.BaseRange)
    (hrc : Models1Group5.RangeDependencies.RangeConstructible
      (Models1Group5.CollectionPartition.baseRangeOrdinal r))
    (hr : ReasonableOrdinalRange
      (Models1Group5.CollectionPartition.baseRangeOrdinal r)) :
    ∃ count : I64,
      Models1Group5.RangeDependencies.rangeLength
        (Models1Group5.CollectionPartition.baseRangeOrdinal r) = .ok count ∧
      count.val = (Models1Group5.RangeDependencies.rangeCardinality
        (Models1Group5.CollectionPartition.baseRangeOrdinal r) : Int) ∧
      0 ≤ count.val ∧ count.val ≤ 2 ^ 32 + 1 := by
  obtain ⟨count, hlen, hmc⟩ :=
    Models1Group5.Topic9.scalar7_range_count
      (Models1Group5.CollectionPartition.baseRangeOrdinal r) hrc
  have ⟨hv, hnn, hle⟩ := rt_machineAxisCount_exact _ count hrc hr hmc
  exact ⟨count, hlen, hv, hnn, hle⟩

private theorem rt_checkindexOneTo_one (count : I64) (hpos : 0 < count.val) :
    JuliaLean.base.abstractarray.checkindexOneTo count (int 1) = true := by
  rw [Models1Group5.Topic9.scalar7_checkindex]
  have hcb := Models1Group5.Topic9.scalar7_i64_bounds count
  have h1v : (int 1).val = 1 := by decide
  rw [h1v]
  change decide ((1 - 1 : Int) % 18446744073709551616 < count.val % 18446744073709551616) = true
  rw [decide_eq_true_eq]
  omega

theorem partitionVectorFirstGeometryReasonable_proven :
    PartitionVectorFirstGeometryReasonable := by
  intro view _ hselR hdom
  have hselRc := hdom.2
  obtain ⟨count, hlenBase, hcountVal, hcountNn, hcountLe⟩ :=
    rt_baseRange_length_exact (Models1Group5.CollectionPartition.selectorBase view.selection)
      hselRc hselR
  have hlenV : Models1Group5.CollectionPartition.partitionVectorLength view = .ok count := by
    unfold Models1Group5.CollectionPartition.partitionVectorLength
      Models1Group5.CollectionPartition.selectorAxis
    cases hsel : view.selection with
    | base r =>
      rw [hsel] at hlenBase
      dsimp only [Models1Group5.CollectionPartition.selectorBase] at hlenBase ⊢
      rw [hlenBase]
      rfl
    | slice s =>
      cases hr : s.indices with
      | oneTo stop =>
        rw [hsel] at hlenBase
        dsimp only [Models1Group5.CollectionPartition.selectorBase] at hlenBase
        rw [hr] at hlenBase
        simpa [JuliaLean.base.indices.axes1_Slice_OneTo,
          Models1Group5.CollectionPartition.selectorBase, hr,
          bind, Except.bind, pure, Except.pure] using hlenBase
      | unitRange start stop =>
        rw [hsel] at hlenBase
        dsimp only [Models1Group5.CollectionPartition.selectorBase] at hlenBase
        rw [hr] at hlenBase
        simpa [JuliaLean.base.indices.axes1_Slice,
          Models1Group5.CollectionPartition.selectorBase, hr,
          bind, Except.bind, pure, Except.pure] using hlenBase
    | identity s =>
      cases hr : s.indices with
      | oneTo stop =>
        rw [hsel] at hlenBase
        dsimp only [Models1Group5.CollectionPartition.selectorBase] at hlenBase
        rw [hr] at hlenBase
        simpa [JuliaLean.base.indices.axes1_IdentityUnitRange_OneTo,
          Models1Group5.CollectionPartition.selectorBase, hr,
          bind, Except.bind, pure, Except.pure] using hlenBase
      | unitRange start stop =>
        rw [hsel] at hlenBase
        dsimp only [Models1Group5.CollectionPartition.selectorBase] at hlenBase
        rw [hr] at hlenBase
        simpa [JuliaLean.base.indices.axes1_IdentityUnitRange,
          Models1Group5.CollectionPartition.selectorBase, hr,
          bind, Except.bind, pure, Except.pure] using hlenBase
  unfold Models1Group5.CollectionPartition.partitionVectorIterateFirst
  rw [hlenV]
  simp only [bind, Except.bind]
  by_cases hcz : count.val = 0
  · rw [if_pos hcz]
    dsimp only [pure, Except.pure]
    unfold Models1Group5.CollectionPartition.SelectorCardinality
    omega
  · rw [if_neg hcz]
    have hcardPos : 0 < Models1Group5.CollectionPartition.SelectorCardinality view.selection := by
      unfold Models1Group5.CollectionPartition.SelectorCardinality
      omega
    have hcountPos : 0 < count.val := by omega
    -- Compute `partitionVectorFirst view`
    have hfirstRes : ∃ coordinate : I64,
        Models1Group5.CollectionPartition.partitionVectorFirst view = .ok [coordinate] ∧
        Models1Group5.AddressedCoordinate view.parent.parentAxis
          (Models1Group5.CollectionPartition.selectorFirst view.selection) coordinate := by
      obtain ⟨coord, hget, haddr⟩ :=
        Models1Group5.Topic9.scalar7_inbounds_coordinate view.parent.parentAxis
          (Models1Group5.CollectionPartition.selectorFirst view.selection)
      refine ⟨coord, ?_, haddr⟩
      unfold Models1Group5.CollectionPartition.partitionVectorFirst
      have hbody : ∀ (axis : JuliaLean.base.indices.AxisRange),
          Models1Group5.CollectionPartition.selectorAxis view.selection = .ok axis →
          Models1Group5.CollectionPartition.selectorCheckindex axis
            (Models1Group5.CollectionPartition.selectorFirst axis) = true →
          Models1Group5.CollectionPartition.selectorInboundsGet view.selection
            (Models1Group5.CollectionPartition.selectorFirst axis) =
            .ok (Models1Group5.CollectionPartition.selectorFirst view.selection) →
          (do
            let axis ← Models1Group5.CollectionPartition.selectorAxis view.selection
            let index := Models1Group5.CollectionPartition.selectorFirst axis
            if !(Models1Group5.CollectionPartition.selectorCheckindex axis index) then
              throw (JuliaLean.base.range.Exc.jl .boundsError)
            let selected ← Models1Group5.CollectionPartition.selectorInboundsGet view.selection index
            let indexParent := JuliaLean.base.int.add
              (JuliaLean.base.int.sub selected (int 1)) (int 1)
            let value ← Models1Group5.regionRangeInboundsGet view.parent.parentAxis indexParent
            return [value]) = .ok [coord] := by
        intro axis hax hchk hinb
        rw [hax]
        simp only [bind, Except.bind, hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hinb, rt_add_sub_one_cancel, hget, pure, Except.pure]
      cases hsel : view.selection with
      | base r =>
        rw [hsel] at hlenBase hselRc hselR hcardPos hbody
        dsimp only [Models1Group5.CollectionPartition.selectorBase] at hlenBase hselRc hselR
        apply hbody (.base (.oneTo count))
        · simp only [Models1Group5.CollectionPartition.selectorAxis, hlenBase, bind, Except.bind,
            pure, Except.pure]
        · unfold Models1Group5.CollectionPartition.selectorCheckindex
            Models1Group5.CollectionPartition.selectorFirst
          dsimp only [Models1Group5.CollectionPartition.selectorBase,
            Models1Group5.CollectionPartition.baseRangeOrdinal,
            Models1Group5.RangeDependencies.rangeFirst]
          exact rt_checkindexOneTo_one count hcountPos
        · unfold Models1Group5.CollectionPartition.selectorInboundsGet
            Models1Group5.CollectionPartition.selectorFirst
          dsimp only [Models1Group5.CollectionPartition.baseRangeOrdinal,
            Models1Group5.RangeDependencies.rangeFirst]
          cases r with
          | oneTo stop => rfl
          | unitRange start stop =>
            unfold Models1Group5.regionRangeInboundsGet
            dsimp only [Models1Group5.CollectionPartition.baseRangeOrdinal]
            have hsub : JuliaLean.base.int.sub (int 1) (int 1) = int 0 := by decide
            have hadd0 : JuliaLean.base.int.add start (int 0) = start := by
              apply Subtype.ext
              rw [Models1Group5.Topic9.scalar7_add_val]
              have h0v : (int 0).val = 0 := by decide
              rw [h0v, Int.add_zero]
              exact wrapInt_of_inRange .i64 start.val start.property
            change Except.ok (JuliaLean.base.int.add start (JuliaLean.base.int.sub (int 1) (int 1))) =
              Except.ok start
            rw [hsub, hadd0]
      | slice s =>
        rw [hsel] at hlenBase hselRc hselR hcardPos hbody
        dsimp only [Models1Group5.CollectionPartition.selectorBase] at hlenBase hselRc hselR
        cases hr : s.indices with
        | oneTo stop =>
          rw [hr] at hlenBase hselRc hselR
          have hstEq : count = stop := Except.ok.inj hlenBase |>.symm
          apply hbody (.base (.oneTo stop))
          · simp only [Models1Group5.CollectionPartition.selectorAxis, hr,
              JuliaLean.base.indices.axes1_Slice_OneTo, pure, Except.pure]
          · unfold Models1Group5.CollectionPartition.selectorCheckindex
              Models1Group5.CollectionPartition.selectorFirst
            dsimp only [Models1Group5.CollectionPartition.selectorBase,
              Models1Group5.CollectionPartition.baseRangeOrdinal,
              Models1Group5.RangeDependencies.rangeFirst]
            exact rt_checkindexOneTo_one stop (hstEq ▸ hcountPos)
          · simp only [Models1Group5.CollectionPartition.selectorInboundsGet,
              Models1Group5.CollectionPartition.selectorFirst,
              JuliaLean.base.indices.first_Slice, hr]
        | unitRange start stop =>
          rw [hr] at hlenBase hselRc hselR
          have hle : start.val ≤ stop.val := by
            unfold Models1Group5.CollectionPartition.SelectorCardinality at hcardPos
            dsimp only [Models1Group5.CollectionPartition.selectorBase] at hcardPos
            rw [hr] at hcardPos
            have hne := Models1Group5.Topic9.ctor7_empty_fields
              (.unit ⟨start, stop⟩) hselRc
            have hnf : ¬ (Models1Group5.RangeDependencies.rangeIsEmpty (.unit ⟨start, stop⟩) = true) :=
              fun h => Nat.ne_of_gt hcardPos ((Models1Group5.Topic9.ctor7_empty_iff _).mp h)
            have h1v : (Models1Group5.RangeDependencies.rangeStep (.unit ⟨start, stop⟩)).val = 1 := by
              change (int 1).val = 1; decide
            rw [h1v] at hne
            dsimp only [Models1Group5.RangeDependencies.rangeFirst,
              Models1Group5.RangeDependencies.rangeLast] at hne
            have hfl : Models1Group5.RangeDependencies.rangeIsEmpty (.unit ⟨start, stop⟩) = false := by
              cases h : Models1Group5.RangeDependencies.rangeIsEmpty (.unit ⟨start, stop⟩)
              · rfl
              · exact False.elim (hnf h)
            rw [hfl] at hne
            have hdec := decide_eq_false_iff_not.mp hne.symm
            omega
          apply hbody (.identity ⟨.unitRange start stop⟩)
          · simp only [Models1Group5.CollectionPartition.selectorAxis, hr,
              JuliaLean.base.indices.axes1_Slice, pure, Except.pure]
          · unfold Models1Group5.CollectionPartition.selectorCheckindex
              Models1Group5.CollectionPartition.selectorFirst
            dsimp only [Models1Group5.CollectionPartition.selectorBase,
              Models1Group5.CollectionPartition.baseRangeOrdinal,
              Models1Group5.RangeDependencies.rangeFirst,
              JuliaLean.base.indices.first_IdentityUnitRange]
            exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Int.le_refl start.val), decide_eq_true hle⟩
          · simp only [Models1Group5.CollectionPartition.selectorInboundsGet,
              Models1Group5.CollectionPartition.selectorFirst,
              JuliaLean.base.indices.first_IdentityUnitRange,
              JuliaLean.base.indices.first_Slice, hr]
      | identity s =>
        rw [hsel] at hlenBase hselRc hselR hcardPos hbody
        dsimp only [Models1Group5.CollectionPartition.selectorBase] at hlenBase hselRc hselR
        cases hr : s.indices with
        | oneTo stop =>
          rw [hr] at hlenBase hselRc hselR
          have hstEq : count = stop := Except.ok.inj hlenBase |>.symm
          apply hbody (.base (.oneTo stop))
          · simp only [Models1Group5.CollectionPartition.selectorAxis, hr,
              JuliaLean.base.indices.axes1_IdentityUnitRange_OneTo, pure, Except.pure]
          · unfold Models1Group5.CollectionPartition.selectorCheckindex
              Models1Group5.CollectionPartition.selectorFirst
            dsimp only [Models1Group5.CollectionPartition.selectorBase,
              Models1Group5.CollectionPartition.baseRangeOrdinal,
              Models1Group5.RangeDependencies.rangeFirst]
            exact rt_checkindexOneTo_one stop (hstEq ▸ hcountPos)
          · simp only [Models1Group5.CollectionPartition.selectorInboundsGet,
              Models1Group5.CollectionPartition.selectorFirst,
              JuliaLean.base.indices.first_IdentityUnitRange, hr]
        | unitRange start stop =>
          rw [hr] at hlenBase hselRc hselR
          have hle : start.val ≤ stop.val := by
            unfold Models1Group5.CollectionPartition.SelectorCardinality at hcardPos
            dsimp only [Models1Group5.CollectionPartition.selectorBase] at hcardPos
            rw [hr] at hcardPos
            have hne := Models1Group5.Topic9.ctor7_empty_fields
              (.unit ⟨start, stop⟩) hselRc
            have hnf : ¬ (Models1Group5.RangeDependencies.rangeIsEmpty (.unit ⟨start, stop⟩) = true) :=
              fun h => Nat.ne_of_gt hcardPos ((Models1Group5.Topic9.ctor7_empty_iff _).mp h)
            have h1v : (Models1Group5.RangeDependencies.rangeStep (.unit ⟨start, stop⟩)).val = 1 := by
              change (int 1).val = 1; decide
            rw [h1v] at hne
            dsimp only [Models1Group5.RangeDependencies.rangeFirst,
              Models1Group5.RangeDependencies.rangeLast] at hne
            have hfl : Models1Group5.RangeDependencies.rangeIsEmpty (.unit ⟨start, stop⟩) = false := by
              cases h : Models1Group5.RangeDependencies.rangeIsEmpty (.unit ⟨start, stop⟩)
              · rfl
              · exact False.elim (hnf h)
            rw [hfl] at hne
            have hdec := decide_eq_false_iff_not.mp hne.symm
            omega
          cases s with
          | mk inds =>
            dsimp only at hr; subst hr
            apply hbody (.identity ⟨.unitRange start stop⟩)
            · simp only [Models1Group5.CollectionPartition.selectorAxis,
                JuliaLean.base.indices.axes1_IdentityUnitRange, pure, Except.pure]
            · unfold Models1Group5.CollectionPartition.selectorCheckindex
                Models1Group5.CollectionPartition.selectorFirst
              dsimp only [Models1Group5.CollectionPartition.selectorBase,
                Models1Group5.CollectionPartition.baseRangeOrdinal,
                Models1Group5.RangeDependencies.rangeFirst,
                JuliaLean.base.indices.first_IdentityUnitRange]
              exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Int.le_refl start.val), decide_eq_true hle⟩
            · simp only [Models1Group5.CollectionPartition.selectorInboundsGet,
                Models1Group5.CollectionPartition.selectorFirst,
                JuliaLean.base.indices.first_IdentityUnitRange]
    obtain ⟨coord, hpf, haddr⟩ := hfirstRes
    rw [hpf]
    simp only [bind, Except.bind, pure, Except.pure]
    exact ⟨hcardPos, trivial, by decide, coord, rfl, haddr⟩

/-! ## 9. `multidimensional-collection-memory-safety` (`.proven`) -/

def CollectionMemorySafetyReasonable : Prop :=
  ∀ (method : Models1Group5.Collection.CollectionMethod)
    (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Models1Group5.Region64)
    (heap : Models1Group5.Collection.CollectionHeap),
    ReasonableShape (ranges.map (fun axis =>
      (Models1Group5.RangeDependencies.rangeCardinality axis : Int))) →
    Models1Group5.Collection.RegionDomain ranges →
    Models1Group5.Collection.HeapDomain heap →
    Models1Group5.Collection.LayoutForRegion layout ranges →
    Models1Group5.Collection.MethodDomain method ranges →
    Models1Group5.Collection.RunCollection method layout ranges heap ≠
      some (.error (.inr .inboundsViolation))

theorem collectionMemorySafetyReasonable_weaken :
    Models1Group5.Collection.CollectionMemorySafety → CollectionMemorySafetyReasonable :=
  fun h method layout ranges heap _ hdom hheap hlay hmeth =>
    h method layout ranges heap hdom hheap hlay hmeth

section CollectionMemorySafetyProof

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Collection
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9

private theorem cms_shapeTotalLength_fold (dims : List Int) (acc : Nat) :
    dims.foldl (fun a d => a * d.toNat) acc = acc * (dims.map Int.toNat).prod := by
  induction dims generalizing acc with
  | nil => simp
  | cons d ds ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, Nat.mul_assoc]

private theorem cms_shapeTotalLength_card (ranges : Region64) :
    shapeTotalLength (ranges.map (fun r => (rangeCardinality r : Int))) = Cardinality ranges := by
  unfold shapeTotalLength Cardinality
  rw [cms_shapeTotalLength_fold, Nat.one_mul, List.map_map]
  have hmap : ((fun d : Int => d.toNat) ∘ (fun r => (rangeCardinality r : Int))) = rangeCardinality := by
    funext r; simp
  rw [hmap]

private theorem cms_pos_iff : ∀ (ranges : Region64) (p : CI) (n : Nat),
    RegionPosition ranges p n ↔ Position ranges p n
  | [], [], _ => Iff.rfl
  | [], _ :: _, _ => Iff.rfl
  | _ :: _, [], _ => Iff.rfl
  | a :: rs, x :: xs, n => by
    unfold RegionPosition Position
    constructor
    · rintro ⟨d, t, hd, hx, ht, hn⟩
      exact ⟨d, t, hd, hx, (cms_pos_iff rs xs t).mp ht, hn⟩
    · rintro ⟨d, t, hd, hx, ht, hn⟩
      exact ⟨d, t, hd, hx, (cms_pos_iff rs xs t).mpr ht, hn⟩

private theorem cms_pos_lt_card : ∀ {ranges : Region64} {p : CI} {n : Nat},
    Position ranges p n → n < Cardinality ranges
  | [], [], _, h => by subst h; decide
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | a :: rs, x :: xs, n, ⟨d, t, hd, _, ht, hn⟩ => by
    have iht := cms_pos_lt_card ht
    unfold Cardinality at iht ⊢
    simp only [List.map_cons, List.prod_cons]
    have hmul : rangeCardinality a * (t + 1) ≤ rangeCardinality a * (rs.map rangeCardinality).prod :=
      Nat.mul_le_mul_left _ iht
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

private theorem cms_int_nat_val (n : Nat) (hn : n ≤ 2 ^ 31) : (int (n : Int)).val = (n : Int) :=
  rt_int_val (n : Int) (by omega) (by omega)

private theorem cms_int_nat_add_one (n : Nat) (hn : n + 1 ≤ 2 ^ 31) :
    JuliaLean.base.int.add (int (n : Int)) (int 1) = int ((n + 1 : Nat) : Int) := by
  apply Subtype.ext
  have h1v : (int 1).val = 1 := by decide
  rw [rt_add_val _ _ (by rw [cms_int_nat_val n (by omega), h1v]; omega)
      (by rw [cms_int_nat_val n (by omega), h1v]; omega),
    cms_int_nat_val n (by omega), h1v, cms_int_nat_val (n + 1) hn]
  omega

private theorem cms_setDestination_ok (dest : CollectionArray) (val : CI) (k : Nat)
    (heap : CollectionHeap) (slots : List (Option CI))
    (hkLe : k + 1 ≤ 2 ^ 31) (hslots : heap[dest.handle]? = some slots) (hlt : k < slots.length) :
    setDestination dest val (int ((k + 1 : Nat) : Int)) heap =
      .ok (dest, heap.set dest.handle (slots.set k (some val))) := by
  have hkval := cms_int_nat_val (k + 1) hkLe
  have hbounds : 1 ≤ (int ((k + 1 : Nat) : Int)).val ∧
      (int ((k + 1 : Nat) : Int)).val ≤ (slots.length : Int) := by rw [hkval]; omega
  have htoNat : ((int ((k + 1 : Nat) : Int)).val - 1).toNat = k := by rw [hkval]; omega
  have hget : JuliaLean.base.array.vectorGet slots (int ((k + 1 : Nat) : Int)) = .ok (slots[k]) := by
    unfold JuliaLean.base.array.vectorGet
    rw [if_pos hbounds, htoNat, List.getElem?_eq_getElem hlt]
  have hset : JuliaLean.base.array.heapSet dest.handle val (int ((k + 1 : Nat) : Int)) heap =
      .ok ((), heap.set dest.handle (slots.set k (some val))) := by
    simp only [JuliaLean.base.array.heapSet, collect7_loop_vector_bind_run, collect7_heapSlots_run,
      hslots, collect7_vector_lift_run, hget, Except.map, htoNat]; rfl
  have hstore : storeInbounds (dest.handle, int ((k + 1 : Nat) : Int)) val heap =
      .ok ((), heap.set dest.handle (slots.set k (some val))) := by
    simp only [storeInbounds, collect7_stored_bind_run, collect7_stored_get_run, hslots,
      if_pos hbounds, liftArray, hset, Except.mapError]
  unfold setDestination JuliaLean.base.array.setindexScalar JuliaLean.base.array.setindexTyped
  simp only [↓reduceIte, id_eq, collect7_stored_bind_run, StateT.pure, Pure.pure, Except.pure, hstore]

private theorem cms_fillLoop_pos (dest : CollectionArray) (ranges : Region64)
    (hdom : Collection.RegionDomain ranges) (hcardLe : Cardinality ranges ≤ 2 ^ 31) :
    ∀ (rem k : Nat) (c : CI) (heap : CollectionHeap) (slots : List (Option CI)),
      k + 1 + rem = Cardinality ranges → Position ranges c k →
      heap[dest.handle]? = some slots → slots.length = Cardinality ranges →
      ∃ after : CollectionHeap,
        JuliaLean.base.reduce.whileLoop
          (fun (state : FillState) => do
            let item ← (match state.iterator with
              | none => iterateFirst ranges
              | some previous => iterateNext ranges previous).mapError Sum.inr
            match item with
            | none => return .inl (dest, state.heap)
            | some (value, next) =>
              let i := JuliaLean.base.int.add state.counter (int 1)
              let (_, heap) ← setDestination dest value i state.heap
              return .inr ⟨some next, i, heap⟩)
          ⟨some (.positive c), int ((k + 1 : Nat) : Int), heap⟩ = some (.ok (dest, after))
  | 0, k, c, heap, slots, hsum, hpos, _, _ => by
    have hnext := storedIterationNextCorrect_proven ranges c k hdom ((cms_pos_iff ranges c k).mpr hpos)
    have hnone : iterateStoredNext ranges c = .ok none := by
      cases hrun : iterateStoredNext ranges c with
      | error e => rw [hrun] at hnext; exact False.elim hnext
      | ok item =>
        rw [hrun] at hnext
        cases item with
        | none => rfl
        | some pair =>
          have hlt := cms_pos_lt_card ((cms_pos_iff ranges pair.1 (k + 1)).mp hnext.2)
          omega
    have hit : iterateNext ranges (.positive c) = .ok none := by
      unfold iterateNext; dsimp only; rw [hnone]; rfl
    refine ⟨heap, ?_⟩
    rw [JuliaLean.base.reduce.whileLoop]
    simp only [hit, Except.mapError, bind, Except.bind, pure, Except.pure]
  | rem + 1, k, c, heap, slots, hsum, hpos, hslots, hslen => by
    have hnext := storedIterationNextCorrect_proven ranges c k hdom ((cms_pos_iff ranges c k).mpr hpos)
    have hsome : ∃ c', iterateStoredNext ranges c = .ok (some (c', c')) ∧ Position ranges c' (k + 1) := by
      cases hrun : iterateStoredNext ranges c with
      | error e => rw [hrun] at hnext; exact False.elim hnext
      | ok item =>
        rw [hrun] at hnext
        cases item with
        | none => change k + 1 = Cardinality ranges at hnext; omega
        | some pair =>
          obtain ⟨c', st'⟩ := pair
          obtain ⟨hst, hpos'⟩ := hnext
          subst st'
          exact ⟨c', rfl, (cms_pos_iff ranges c' (k + 1)).mp hpos'⟩
    obtain ⟨c', hnextRun, hpos'⟩ := hsome
    have hit : iterateNext ranges (.positive c) = .ok (some (c', .positive c')) := by
      unfold iterateNext; dsimp only; rw [hnextRun]; rfl
    have hadd := cms_int_nat_add_one (k + 1) (by omega)
    have hset := cms_setDestination_ok dest c' (k + 1) heap slots (by omega) hslots (by omega)
    have hltH : dest.handle < heap.length := by
      cases hle : decide (dest.handle < heap.length)
      · rw [List.getElem?_eq_none (by have := decide_eq_false_iff_not.mp hle; omega)] at hslots
        cases hslots
      · exact of_decide_eq_true hle
    have hslots1 : (heap.set dest.handle (slots.set (k + 1) (some c')))[dest.handle]? =
        some (slots.set (k + 1) (some c')) := by
      rw [List.getElem?_set_self hltH]
    obtain ⟨after, hloop⟩ := cms_fillLoop_pos dest ranges hdom hcardLe rem (k + 1) c'
      (heap.set dest.handle (slots.set (k + 1) (some c'))) (slots.set (k + 1) (some c'))
      (by omega) hpos' hslots1 (by simp [hslen])
    refine ⟨after, ?_⟩
    apply (whileLoop_cont _ _ ⟨some (.positive c'), int ((k + 1 + 1 : Nat) : Int),
        heap.set dest.handle (slots.set (k + 1) (some c'))⟩ ?_).trans hloop
    dsimp only
    rw [hit]
    simp only [Except.mapError, bind, Except.bind, hadd, hset, pure, Except.pure]

private theorem cms_fillDestination_ok (dest : CollectionArray) (ranges : Region64)
    (hdom : Collection.RegionDomain ranges) (hcardLe : Cardinality ranges ≤ 2 ^ 31)
    (heap0 : CollectionHeap) (hslots0 : heap0[dest.handle]? = some (List.replicate (Cardinality ranges) none)) :
    ∃ after : CollectionHeap, (fillDestination dest ranges (int 0) heap0).run = some (.ok (dest, after)) := by
  have hltH : dest.handle < heap0.length := by
    cases hle : decide (dest.handle < heap0.length)
    · rw [List.getElem?_eq_none (by have := decide_eq_false_iff_not.mp hle; omega)] at hslots0
      cases hslots0
    · exact of_decide_eq_true hle
  cases ranges with
  | nil =>
    have hhit0 : iterateFirst [] = .ok (some ([], .zero true)) := rfl
    have hhit1 : iterateNext [] (.zero true) = .ok none := rfl
    have hadd0 : JuliaLean.base.int.add (int 0) (int 1) = int 1 := by decide
    have hset0 := cms_setDestination_ok dest [] 0 heap0 (List.replicate 1 none) (by decide) hslots0 (by decide)
    have h1 : (int ((0 + 1 : Nat) : Int)) = int 1 := by decide
    rw [h1] at hset0
    refine ⟨heap0.set dest.handle ((List.replicate 1 none).set 0 (some [])), ?_⟩
    unfold fillDestination
    change JuliaLean.base.reduce.whileLoop _ (⟨none, int 0, heap0⟩ : FillState) = _
    rw [whileLoop_cont _ _ ⟨some (.zero true), int 1, heap0.set dest.handle ((List.replicate 1 none).set 0 (some []))⟩
      (by dsimp only; rw [hhit0]; simp only [Except.mapError, bind, Except.bind, hadd0, hset0, pure, Except.pure])]
    exact whileLoop_done _ _ _ (by dsimp only; rw [hhit1]; rfl)
  | cons a rest =>
    have hfirst := storedIterationFirstCorrect_proven (a :: rest) hdom
    by_cases hcz : Cardinality (a :: rest) = 0
    · have hnone : iterateStoredFirst (a :: rest) = .ok none := by
        cases hrun : iterateStoredFirst (a :: rest) with
        | error e => rw [hrun] at hfirst; exact False.elim hfirst
        | ok item =>
          rw [hrun] at hfirst
          cases item with
          | none => rfl
          | some pair =>
            have hlt := cms_pos_lt_card ((cms_pos_iff (a :: rest) pair.1 0).mp hfirst.2)
            omega
      have hit : iterateFirst (a :: rest) = .ok none := by
        unfold iterateFirst
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hnone, Except.map, Option.map_none]
      refine ⟨heap0, ?_⟩
      unfold fillDestination
      change JuliaLean.base.reduce.whileLoop _ (⟨none, int 0, heap0⟩ : FillState) = _
      exact whileLoop_done _ _ _ (by dsimp only; rw [hit]; rfl)
    · have hsome : ∃ c0, iterateStoredFirst (a :: rest) = .ok (some (c0, c0)) ∧ Position (a :: rest) c0 0 := by
        cases hrun : iterateStoredFirst (a :: rest) with
        | error e => rw [hrun] at hfirst; exact False.elim hfirst
        | ok item =>
          rw [hrun] at hfirst
          cases item with
          | none => change Cardinality (a :: rest) = 0 at hfirst; exact False.elim (hcz hfirst)
          | some pair =>
            obtain ⟨c0, st0⟩ := pair
            obtain ⟨hst0, hpos0⟩ := hfirst
            subst st0
            exact ⟨c0, rfl, (cms_pos_iff (a :: rest) c0 0).mp hpos0⟩
      obtain ⟨c0, hfirstRun, hpos0⟩ := hsome
      have hit : iterateFirst (a :: rest) = .ok (some (c0, .positive c0)) := by
        unfold iterateFirst
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hfirstRun, Except.map, Option.map]
      have hadd0 : JuliaLean.base.int.add (int 0) (int 1) = int ((0 + 1 : Nat) : Int) := by decide
      have hset0 := cms_setDestination_ok dest c0 0 heap0
        (List.replicate (Cardinality (a :: rest)) none) (by omega) hslots0 (by simp; omega)
      have hslots1 : (heap0.set dest.handle ((List.replicate (Cardinality (a :: rest)) none).set 0 (some c0)))[dest.handle]? =
          some ((List.replicate (Cardinality (a :: rest)) none).set 0 (some c0)) := by
        rw [List.getElem?_set_self hltH]
      obtain ⟨after, hloop⟩ := cms_fillLoop_pos dest (a :: rest) hdom hcardLe
        (Cardinality (a :: rest) - 1) 0 c0 _ _ (by omega) hpos0 hslots1 (by simp)
      refine ⟨after, ?_⟩
      unfold fillDestination
      change JuliaLean.base.reduce.whileLoop _ (⟨none, int 0, heap0⟩ : FillState) = _
      apply (whileLoop_cont _ _ ⟨some (.positive c0), int ((0 + 1 : Nat) : Int),
          heap0.set dest.handle ((List.replicate (Cardinality (a :: rest)) none).set 0 (some c0))⟩ ?_).trans hloop
      dsimp only
      rw [hit]
      simp only [Except.mapError, bind, Except.bind, hadd0, hset0, pure, Except.pure]

private theorem cms_dest_firstLinear (dest : CollectionArray) :
    firstLinear (destinationLinear dest) = .ok (int 1) := by
  unfold firstLinear destinationLinear arrayAxes
  cases dest.dimensions with
  | nil => rfl
  | cons d ds =>
    cases ds with
    | nil => rfl
    | cons _ _ => rfl

private theorem cms_src_firstLinear (ranges : Region64) (hdom : Collection.RegionDomain ranges) :
    ∃ x : I64, firstLinear (linearIndicesUnitStored ranges) = .ok x := by
  unfold firstLinear linearIndicesUnitStored
  dsimp only
  cases hr : ranges with
  | nil => exact ⟨int 1, rfl⟩
  | cons r rs =>
    cases rs with
    | nil =>
      have hrc : RangeConstructible r := hdom.2 r (by rw [hr]; exact List.mem_cons_self)
      obtain ⟨c, hc, _⟩ := scalar7_range_count r hrc
      refine ⟨int 1, ?_⟩
      unfold regionRangeAxis
      cases r with
      | oneTo _ => rfl
      | unit _ => dsimp only; rw [hc]; rfl
      | stepped _ => dsimp only; rw [hc]; rfl
    | cons _ _ => exact ⟨int 1, rfl⟩

private theorem cms_src_lastLinear (ranges : Region64) (hdom : Collection.RegionDomain ranges) :
    ∃ x : I64, lastLinear (linearIndicesUnitStored ranges) = .ok x := by
  obtain ⟨len, hlen, _, _, _, _⟩ := Models1G5RegionArrayMachineProduct_proven ranges hdom
  unfold lastLinear linearIndicesUnitStored
  dsimp only
  cases hr : ranges with
  | nil => rw [hr] at hlen; exact ⟨len, hlen⟩
  | cons r rs =>
    cases rs with
    | nil =>
      have hrc : RangeConstructible r := hdom.2 r (by rw [hr]; exact List.mem_cons_self)
      obtain ⟨c, hc, _⟩ := scalar7_range_count r hrc
      refine ⟨c, ?_⟩
      unfold regionRangeAxis
      cases r with
      | oneTo u => exact Except.ok.inj hc ▸ rfl
      | unit _ => dsimp only; rw [hc]; rfl
      | stepped _ => dsimp only; rw [hc]; rfl
    | cons _ _ => rw [hr] at hlen; exact ⟨len, hlen⟩

private theorem cms_dest_linearBounds_ok (dest : CollectionArray) (idx : I64)
    (hfit : TupleFits dest.dimensions) :
    ∃ b : Bool, linearBounds (destinationLinear dest) idx = .ok b := by
  have hdom : Models1Group5.RegionDomain (arrayAxes dest) := by
    refine ⟨?_, ?_⟩
    · unfold TupleFits at hfit ⊢; unfold arrayAxes; rw [List.length_map]; exact hfit
    · intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; trivial
  obtain ⟨len, hlen, _, _, _, _⟩ := Models1G5RegionArrayMachineProduct_proven (arrayAxes dest) hdom
  have hinds : (destinationLinear dest).indices = arrayAxes dest := by
    unfold destinationLinear
    cases arrayAxes dest <;> simp [JuliaLean.base.indices.LinearIndices_Tuple0]
  unfold linearBounds
  rw [hinds]
  have hmo : ∀ x : I64, ∃ u, makeOneTo x = .ok u := fun x => by
    unfold makeOneTo JuliaLean.base.range.OneTo_T_stop
    dsimp only [JuliaLean.base.range.JType.isBool, JuliaLean.base.range.JZero.zero,
      JuliaLean.base.range.JMax.max, bind, Except.bind, pure, Except.pure]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  cases hda : arrayAxes dest with
  | nil =>
    rw [hda] at hlen
    obtain ⟨u, hu⟩ := hmo len
    dsimp only; rw [hlen]
    refine ⟨JuliaLean.base.abstractarray.checkindexOneTo u.stop idx, ?_⟩
    simp only [bind, Except.bind, rangeOneTo, Functor.map, Except.map, hu, pure, Except.pure, rangeLast]
  | cons x xs =>
    cases xs with
    | nil =>
      have hrc : RangeConstructible x := hdom.2 x (by rw [hda]; exact List.mem_cons_self)
      obtain ⟨c, hc, _⟩ := scalar7_range_count x hrc
      have hax : ∃ y, regionRangeAxis x = .ok y := by
        unfold regionRangeAxis
        cases x with
        | oneTo u => exact ⟨.oneTo u, rfl⟩
        | unit _ => exact ⟨.oneTo ⟨c⟩, by rw [hc]; rfl⟩
        | stepped _ => exact ⟨.oneTo ⟨c⟩, by rw [hc]; rfl⟩
      obtain ⟨y, hy⟩ := hax
      dsimp only; rw [hy]
      exact ⟨_, rfl⟩
    | cons y ys =>
      rw [hda] at hlen
      obtain ⟨u, hu⟩ := hmo len
      dsimp only; rw [hlen]
      refine ⟨JuliaLean.base.abstractarray.checkindexOneTo u.stop idx, ?_⟩
      simp only [bind, Except.bind, rangeOneTo, Functor.map, Except.map, hu, pure, Except.pure, rangeLast]

private theorem cms_collect_liftRegion_ok {A : Type} (action : RegionResult A) (v : A)
    (h : action = .ok v) (heap : CollectionHeap) :
    (liftStored (liftRegion action) heap).run = some (.ok (v, heap)) := by
  unfold liftStored liftRegion; rw [h]; rfl

private theorem cms_collect_liftStored_run {A : Type} (action : StoredM A) (heap : CollectionHeap) :
    (liftStored action heap).run = some (action heap) := rfl

private theorem cms_collect_pure_run {A : Type} (v : A) (heap : CollectionHeap) :
    ((pure v : CollectM A) heap).run = some (.ok (v, heap)) := rfl

private theorem cms_collect_throw_run {A : Type} (e : CollectionFailure) (heap : CollectionHeap) :
    ((throw e : CollectM A) heap).run = some (.error e) := rfl

private theorem cms_copyToFresh_no_inbounds (dest : CollectionArray) (ranges : Region64)
    (hdom : Collection.RegionDomain ranges) (hcardLe : Cardinality ranges ≤ 2 ^ 31)
    (hfit : TupleFits dest.dimensions)
    (heap0 : CollectionHeap)
    (hslots0 : heap0[dest.handle]? = some (List.replicate (Cardinality ranges) none)) :
    (copyToFresh dest ranges heap0).run ≠ some (.error (.inr .inboundsViolation)) := by
  obtain ⟨_, _, _, emp, hemp, _⟩ := Models1G5RegionArrayMachineProduct_proven ranges hdom
  have hfd := cms_dest_firstLinear dest
  obtain ⟨isf, hisf⟩ := cms_src_firstLinear ranges hdom
  obtain ⟨leftB, hleft⟩ := cms_dest_linearBounds_ok dest
    (JuliaLean.base.int.add isf (JuliaLean.base.int.sub (int 1) isf)) hfit
  obtain ⟨lastV, hlast⟩ := cms_src_lastLinear ranges hdom
  obtain ⟨rightB, hright⟩ := cms_dest_linearBounds_ok dest
    (JuliaLean.base.int.add lastV (JuliaLean.base.int.sub (int 1) isf)) hfit
  obtain ⟨after, hfill⟩ := cms_fillDestination_ok dest ranges hdom hcardLe heap0 hslots0
  have hsub11 : JuliaLean.base.int.sub (int 1) (int 1) = int 0 := Subtype.ext (by decide)
  unfold copyToFresh
  rw [collect7_collect_bind_run, cms_collect_liftRegion_ok _ _ hemp]
  dsimp only [Option.bind]
  cases emp with
  | true =>
    simp only [↓reduceIte, cms_collect_pure_run]
    intro h; cases h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [collect7_collect_bind_run, cms_collect_liftRegion_ok _ _ hfd]; dsimp only [Option.bind]
    rw [collect7_collect_bind_run, cms_collect_liftRegion_ok _ _ hisf]; dsimp only [Option.bind]
    rw [collect7_collect_bind_run, cms_collect_liftRegion_ok _ _ hleft]; dsimp only [Option.bind]
    rw [collect7_collect_bind_run, cms_collect_liftRegion_ok _ _ hlast]; dsimp only [Option.bind]
    rw [collect7_collect_bind_run, cms_collect_liftRegion_ok _ _ hright]; dsimp only [Option.bind]
    by_cases hlr : (!(leftB && rightB)) = true
    · simp only [hlr, ↓reduceIte, collect7_collect_bind_run, cms_collect_throw_run]
      simp
    · simp only [hlr, Bool.false_eq_true, ↓reduceIte, hsub11]
      rw [hfill]
      simp

theorem collectionMemorySafetyReasonable_proven : CollectionMemorySafetyReasonable := by
  intro method layout ranges heap hshape hdom hheap hlay hmeth
  open Classical in
  by_cases hadm : AllocationAdmitted layout (DimensionValues ranges)
  · have hnonneg : ∀ r ∈ ranges, match r with | .oneTo u => 0 ≤ u.stop.val | _ => True := by
      intro r hr
      cases r with
      | oneTo u => exact hadm.1 u.stop.val (List.mem_map.mpr ⟨.oneTo u, hr, rfl⟩)
      | unit _ => trivial
      | stepped _ => trivial
    have hcardAxisLe : ∀ r ∈ ranges, rangeCardinality r ≤ 2 ^ 31 := by
      intro r hr
      have hb := hshape.2.1 (rangeCardinality r : Int) (List.mem_map.mpr ⟨r, hr, rfl⟩)
      have hpow : ((2 ^ 31 : Nat) : Int) = (2 : Int) ^ 31 := Int.natCast_pow 2 31
      exact Int.ofNat_le.mp (hpow.symm ▸ hb.2)
    have hcardLe : Cardinality ranges ≤ 2 ^ 31 := by
      rw [← cms_shapeTotalLength_card ranges]; exact hshape.2.2
    have hdimVals : DimensionValues ranges = ranges.map (fun r => (rangeCardinality r : Int)) := by
      unfold DimensionValues
      apply List.map_congr_left
      intro r hr
      have hrLe := hcardAxisLe r hr
      have hrNn := hnonneg r hr
      cases r with
      | oneTo u =>
        change u.stop.val = (rangeCardinality (.oneTo u) : Int)
        rw [mix7_oneTo_cardinality u.stop hrNn, Int.toNat_of_nonneg hrNn]
      | unit u =>
        change ((rangeCardinality (.unit u) : Int) + 9223372036854775808) % 18446744073709551616 -
          9223372036854775808 = (rangeCardinality (.unit u) : Int)
        omega
      | stepped s =>
        change ((rangeCardinality (.stepped s) : Int) + 9223372036854775808) % 18446744073709551616 -
          9223372036854775808 = (rangeCardinality (.stepped s) : Int)
        omega
    have hdimToNat : (DimensionValues ranges).map Int.toNat = ranges.map rangeCardinality := by
      rw [hdimVals, List.map_map]; apply List.map_congr_left; intro r _; simp
    obtain ⟨dimensions, hsize, hvals, haxes⟩ := collect7_dimensions_run ranges hdom
    have hnone : collect7_arrayAllocError layout (dimensions.map (·.val)) = none :=
      (collect7_allocError_none_iff layout dimensions).mpr (by rw [hvals]; exact hadm)
    let dest : CollectionArray :=
      ⟨heap.length, ranges.length, ranges.map rangeCardinality,
        (ranges.map rangeCardinality).map (fun n => ((1 : Int), n))⟩
    let heap0 : CollectionHeap := heap ++ [List.replicate (Cardinality ranges) none]
    have hallocOk : allocate layout ranges dimensions heap = .ok (dest, heap0) := by
      unfold allocate liftArray
      change ((JuliaLean.base.array.heapArrayUndef (fun _ : Nat => some layout)
        ranges.length dimensions).run heap).mapError Sum.inl = _
      rw [collect7_heapArrayUndef_run (fun _ : Nat => some layout) ranges.length layout rfl dimensions heap]
      unfold collect7_allocOutcome
      rw [hnone]
      simp only [Except.mapError, hvals, hdimToNat]
      rfl
    have hslots0 : heap0[dest.handle]? = some (List.replicate (Cardinality ranges) none) := by
      show (heap ++ [List.replicate (Cardinality ranges) none])[heap.length]? = _
      simp
    have hfitDest : TupleFits dest.dimensions := by
      unfold TupleFits dest; dsimp only; rw [List.length_map]; exact hdom.1
    have hgen : (collectGeneral layout ranges heap).run ≠ some (.error (.inr .inboundsViolation)) := by
      obtain ⟨after, hfill⟩ := cms_fillDestination_ok dest ranges hdom hcardLe heap0 hslots0
      unfold collectGeneral
      rw [collect7_collect_bind_run, cms_collect_liftRegion_ok _ _ hsize]; dsimp only [Option.bind]
      rw [collect7_collect_bind_run, cms_collect_liftStored_run, hallocOk]; dsimp only [Option.bind]
      rw [hfill]; simp
    have hunit : (collectUnit layout ranges heap).run ≠ some (.error (.inr .inboundsViolation)) := by
      obtain ⟨_, _, _, emp, hemp, _⟩ := Models1G5RegionArrayMachineProduct_proven ranges hdom
      have hcopy := cms_copyToFresh_no_inbounds dest ranges hdom hcardLe hfitDest heap0 hslots0
      have hstops := scalar7_counts_stops dimensions
      have hdimsLen : dimensions.length = ranges.length := by
        have := congrArg List.length hvals
        simp only [List.length_map, DimensionValues] at this
        exact this
      unfold collectUnit
      rw [collect7_collect_bind_run, cms_collect_liftRegion_ok _ _ haxes]; dsimp only [Option.bind]
      unfold collectIndices
      cases hd : dimensions with
      | nil =>
        have hrnil : ranges = [] := by
          rw [hd] at hdimsLen; cases ranges with | nil => rfl | cons _ _ => simp at hdimsLen
        subst hrnil
        have halloc0 : allocate layout [] [] heap = .ok (dest, heap0) := by simpa [hd] using hallocOk
        simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte, JuliaLean.base.array.collectIndicesZero]
        rw [collect7_collect_bind_run, cms_collect_liftStored_run, halloc0]; dsimp only [Option.bind]
        rw [collect7_collect_bind_run, cms_collect_liftRegion_ok _ _ hemp]; dsimp only [Option.bind]
        cases emp with
        | true => simp [cms_collect_pure_run]
        | false => exact hcopy
      | cons d ds =>
        simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          JuliaLean.base.array.collectIndicesOneTo]
        have hst : rangeLast (.oneTo ⟨d⟩) :: (ds.map (fun d => OrdinalRange64.oneTo ⟨d⟩)).map rangeLast =
            dimensions := by simpa [hd] using hstops
        rw [hst, collect7_collect_bind_run, cms_collect_liftStored_run, hallocOk]; dsimp only [Option.bind]
        rw [collect7_collect_bind_run, cms_collect_liftRegion_ok _ _ hemp]; dsimp only [Option.bind]
        cases emp with
        | true => simp [cms_collect_pure_run]
        | false => exact hcopy
    cases method with
    | unit => exact hunit
    | general => exact hgen
    | selected =>
      unfold RunCollection collectRegion
      by_cases hall : ranges.all LinearIndicesClosed.isUnitTag = true
      · rw [if_pos hall]; exact hunit
      · rw [if_neg hall]; exact hgen
  · obtain ⟨msg, hmsg⟩ :=
      (Models1G5CollectionAllocationErrors_proven method layout ranges heap hdom hheap hlay hmeth).mpr hadm
    rw [hmsg]
    simp

end CollectionMemorySafetyProof

/-! ## 10–13. `multidimensional-reverse-region-{all,dimension,dimensions,single-tuple}` (`.proven`) -/

def RegionReverseAllCorrectReasonable : Prop :=
  ∀ region : Models1Group5.Region64,
    ReasonableRegion region → Models1Group5.RegionDomain region →
    match Models1Group5.reverseRegionAll region with
    | .ok result =>
        Models1Group5.RegionSequenceReversal region result
          ((List.range region.length).map (fun k : Nat => (k : Int) + 1))
    | .error _ => False

theorem regionReverseAllCorrectReasonable_weaken :
    Models1Group5.RegionReverseAllCorrect → RegionReverseAllCorrectReasonable :=
  fun h region _ hdom => h region hdom

def RegionReverseDimensionCorrectReasonable : Prop :=
  ∀ (region : Models1Group5.Region64) (dimension : JuliaLean.base.tuple.Index),
    ReasonableRegion region → ReasonableInt dimension.value →
    Models1Group5.RegionDomain region →
    Models1Group5.RegionReverseOutcome region [dimension]
      (Models1Group5.reverseRegionDimension region dimension)

theorem regionReverseDimensionCorrectReasonable_weaken :
    Models1Group5.RegionReverseDimensionCorrect → RegionReverseDimensionCorrectReasonable :=
  fun h region dim _ _ hdom => h region dim hdom

def RegionReverseDimensionsCorrectReasonable : Prop :=
  ∀ (region : Models1Group5.Region64) (dimensions : List JuliaLean.base.tuple.Index),
    ReasonableRegion region →
    dimensions.length ≤ 32 → (∀ d ∈ dimensions, ReasonableInt d.value) →
    Models1Group5.RegionDomain region →
    Models1Group5.RegionReverseOutcome region dimensions
      (Models1Group5.reverseRegionDimensions region dimensions)

def RegionReverseSingleTupleCorrectReasonable : Prop :=
  ∀ (region : Models1Group5.Region64) (dimension : JuliaLean.base.tuple.Index),
    ReasonableRegion region → ReasonableInt dimension.value →
    Models1Group5.RegionDomain region → region.length = 1 →
    Models1Group5.RegionReverseOutcome region [dimension]
      (Models1Group5.reverseRegionSingleTuple region dimension)

theorem regionReverseSingleTupleCorrectReasonable_weaken :
    Models1Group5.RegionReverseSingleTupleCorrect → RegionReverseSingleTupleCorrectReasonable :=
  fun h region dim _ _ hdom hlen => h region dim hdom hlen

section ReverseProofs

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9

private theorem rev_axis_identity (r : OrdinalRange64) :
    AxisSequenceRelation r r false :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem rev_reverseAxis_spec (r : OrdinalRange64)
    (hrc : RangeConstructible r) (hr : ReasonableOrdinalRange r) :
    ∃ out : OrdinalRange64,
      JuliaLean.base.multidimensional.Models1Group5.reverseAxis r = .ok out ∧
      RangeConstructible out ∧ AxisSequenceRelation r out true := by
  have ⟨hfB, hsB, hlB, hsne, _, _⟩ := rt_range_bounds r hrc hr
  have hnegVal : (JuliaLean.base.int.neg (rangeStep r)).val = -(rangeStep r).val :=
    rt_neg_val (rangeStep r) (by omega)
  have hnegNe : (JuliaLean.base.int.neg (rangeStep r)).val ≠ 0 := by omega
  obtain ⟨raw, hmake, hst, hsp, hrcOut, hnorm⟩ :=
    RegistryProofsTopic3.makeStep_spec (rangeLast r) (JuliaLean.base.int.neg (rangeStep r))
      (rangeFirst r) hnegNe
  have hrun : JuliaLean.base.multidimensional.Models1Group5.reverseAxis r = .ok (.stepped raw) := by
    unfold JuliaLean.base.multidimensional.Models1Group5.reverseAxis
      JuliaLean.base.range._reverse_OrdinalRange
    dsimp only [JuliaLean.base.range.JLast.last, JuliaLean.base.range.JStep.step,
      JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JNegate.negate,
      JuliaLean.base.range.JColon3.colon, rangeStepped, Functor.map, Except.map,
      bind, Except.bind]
    change Except.map OrdinalRange64.stepped
      (makeStep (rangeLast r) (JuliaLean.base.int.neg (rangeStep r)) (rangeFirst r)) = _
    rw [hmake]; rfl
  refine ⟨.stepped raw, hrun, hrcOut, ?_, ?_⟩
  · rw [hnorm.2.2.1, hnegVal]
    unfold ProgressionCount
    by_cases hcz : rangeCardinality r = 0
    · have hemp : rangeIsEmpty r = true := (ctor7_empty_iff r).mpr hcz
      have hfld := ctor7_empty_fields r hrc
      rw [hemp] at hfld
      have hdir := of_decide_eq_true hfld.symm
      rw [if_neg (by omega), hcz]
    · have hpos : 0 < rangeCardinality r := by omega
      have hlast := ctor7_nonempty_last r hrc hpos
      have hdiff : (rangeFirst r).val - (rangeLast r).val =
          ((rangeCardinality r - 1 : Nat) : Int) * (-(rangeStep r).val) := by
        rw [hlast]
        have h1 : (rangeFirst r).val - ((rangeFirst r).val +
            ((rangeCardinality r - 1 : Nat) : Int) * (rangeStep r).val) =
            -((rangeCardinality r - 1 : Nat) : Int) * (rangeStep r).val := by
          rw [Int.neg_mul]; omega
        rw [h1, Int.mul_neg, Int.neg_mul]
      have hcond : (0 < -(rangeStep r).val ∧ (rangeLast r).val ≤ (rangeFirst r).val) ∨
          (-(rangeStep r).val < 0 ∧ (rangeFirst r).val ≤ (rangeLast r).val) := by
        have hnn : 0 ≤ ((rangeCardinality r - 1 : Nat) : Int) := Int.natCast_nonneg _
        by_cases hsp' : 0 < (rangeStep r).val
        · right
          have hm : 0 ≤ ((rangeCardinality r - 1 : Nat) : Int) * (rangeStep r).val :=
            Int.mul_nonneg hnn (Int.le_of_lt hsp')
          omega
        · left
          have hsn' : (rangeStep r).val < 0 := by omega
          have hm : ((rangeCardinality r - 1 : Nat) : Int) * (rangeStep r).val ≤ 0 := by
            have := Int.mul_nonneg hnn (by omega : 0 ≤ -(rangeStep r).val)
            rw [Int.mul_neg] at this; omega
          omega
      rw [if_pos hcond, hdiff, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      rw [Nat.mul_div_cancel _ (Int.natAbs_pos.mpr hsne)]
      omega
  · intro pos hpos
    have hposC : 0 < rangeCardinality r := by omega
    have hlast := ctor7_nonempty_last r hrc hposC
    rw [hnorm.1, hnorm.2.1, hnegVal, hlast]
    have hsub : ((rangeCardinality r - 1 : Nat) : Int) - (pos : Int) =
        ((rangeCardinality r - 1 - pos : Nat) : Int) := by omega
    rw [Int.mul_neg, ← Int.sub_eq_add_neg, Int.add_sub_assoc, ← Int.sub_mul, hsub]
    rfl

private theorem rev_mapM_all :
    ∀ (ranges : Region64),
      (∀ r ∈ ranges, RangeConstructible r) → (∀ r ∈ ranges, ReasonableOrdinalRange r) →
      ∃ out : Region64,
        ranges.mapM JuliaLean.base.multidimensional.Models1Group5.reverseAxis = .ok out ∧
        out.length = ranges.length ∧
        (∀ r ∈ out, RangeConstructible r) ∧
        ∀ (k : Nat) (axis : OrdinalRange64), ranges[k]? = some axis →
          ∃ res : OrdinalRange64, out[k]? = some res ∧ AxisSequenceRelation axis res true
  | [], _, _ => ⟨[], rfl, rfl, by simp, fun _ _ h => by cases h⟩
  | r :: rs, hrc, hrr => by
    obtain ⟨a, haRun, haRc, haRel⟩ :=
      rev_reverseAxis_spec r (hrc r List.mem_cons_self) (hrr r List.mem_cons_self)
    obtain ⟨out, houtRun, houtLen, houtRc, houtGet⟩ :=
      rev_mapM_all rs
        (fun x hx => hrc x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrr x (List.mem_cons_of_mem _ hx))
    refine ⟨a :: out, ?_, by simp [houtLen], ?_, ?_⟩
    · simp only [List.mapM_cons, haRun, houtRun, bind, Except.bind, pure, Except.pure]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact haRc
      · exact houtRc x hx'
    · intro k axis hget
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; exact ⟨a, rfl, haRel⟩
      | succ k => exact houtGet k axis hget

private theorem rev_all_spec (region : Region64) (hrr : ReasonableRegion region)
    (hdom : Models1Group5.RegionDomain region) :
    ∃ result : Region64,
      reverseRegionAll region = .ok result ∧
      Models1Group5.RegionDomain result ∧
      result.length = region.length ∧
      ∀ (k : Nat) (axis : OrdinalRange64), region[k]? = some axis →
        ∃ res : OrdinalRange64, result[k]? = some res ∧ AxisSequenceRelation axis res true := by
  obtain ⟨out, hmap, hlen, hrc, hget⟩ := rev_mapM_all region hdom.2 hrr.2
  refine ⟨out, ?_, ⟨by unfold TupleFits; rw [hlen]; exact hdom.1, hrc⟩, hlen, hget⟩
  unfold reverseRegionAll regionFromRanges
  rw [hmap]
  simp only [bind, Except.bind, List.map_id]

theorem regionReverseAllCorrectReasonable_proven : RegionReverseAllCorrectReasonable := by
  intro region hrr hdom
  obtain ⟨result, hrun, hdomR, hlen, hget⟩ := rev_all_spec region hrr hdom
  rw [hrun]
  refine ⟨hdomR, hlen, ?_⟩
  intro k axis hk
  have hkLt : k < region.length := by
    cases hle : decide (k < region.length)
    · rw [List.getElem?_eq_none (by have := decide_eq_false_iff_not.mp hle; omega)] at hk; cases hk
    · exact of_decide_eq_true hle
  have hmem : (k : Int) + 1 ∈ (List.range region.length).map (fun j : Nat => (j : Int) + 1) :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr hkLt, rfl⟩
  rw [decide_eq_true hmem]
  exact hget k axis hk

theorem regionReverseDimensionCorrectReasonable_proven :
    RegionReverseDimensionCorrectReasonable := by
  intro region dimension hrr _ hdom
  have hlenLe : region.length ≤ 32 := hrr.1
  have hrankVal : (int (region.length : Int)).val = (region.length : Int) :=
    rt_int_val (region.length : Int) (by omega) (by omega)
  unfold reverseRegionDimension
  dsimp only
  rw [hrankVal]
  by_cases hvalid : 1 ≤ dimension.value ∧ dimension.value ≤ (region.length : Int)
  · have hcond : (!(1 ≤ dimension.value ∧ dimension.value ≤ (region.length : Int))) = false := by
      simp [hvalid]
    rw [if_neg (by simp [hvalid])]
    by_cases h1 : (region.length : Int) = 1
    · rw [if_pos h1]
      obtain ⟨result, hrun, hdomR, hlenR, hget⟩ := rev_all_spec region hrr hdom
      rw [hrun]
      refine ⟨⟨by simp, fun d hd => by simp at hd; subst hd; exact hvalid⟩, hdomR, hlenR, ?_⟩
      intro k axis hk
      have hkLt : k < region.length := by
        cases hle : decide (k < region.length)
        · rw [List.getElem?_eq_none (by have := decide_eq_false_iff_not.mp hle; omega)] at hk; cases hk
        · exact of_decide_eq_true hle
      have hdim1 : dimension.value = 1 := by omega
      have hk0 : k = 0 := by omega
      subst hk0
      have hmem : ((0 : Nat) : Int) + 1 ∈ ([dimension].map JuliaLean.base.tuple.Index.value) := by
        simp [hdim1]
      rw [decide_eq_true hmem]
      exact hget 0 axis hk
    · rw [if_neg h1]
      have hconv : JInt.convert "Int64" .i64 dimension.value = .ok (int dimension.value) := by
        unfold JInt.convert
        rw [dif_pos (by change -9223372036854775808 ≤ dimension.value ∧
            dimension.value ≤ 9223372036854775807; omega)]
        exact congrArg Except.ok (Subtype.ext (rt_int_val dimension.value (by omega) (by omega)).symm)
      have hival : (int dimension.value).val = dimension.value :=
        rt_int_val dimension.value (by omega) (by omega)
      let idx := (dimension.value - 1).toNat
      have hidxLt : idx < region.length := by omega
      have hidxGet : region[idx]? = some region[idx] := List.getElem?_eq_getElem hidxLt
      have htupleAt : rangeTupleAt region (int dimension.value) = .ok region[idx] := by
        unfold rangeTupleAt
        rw [hival, if_pos hvalid.1]
        exact congrArg (fun x => match x with
          | some r => (Except.ok r : RegionResult OrdinalRange64)
          | none => Except.error (JuliaLean.base.range.Exc.jl .boundsError)) hidxGet
      have hmemIdx : region[idx] ∈ region := List.getElem_mem hidxLt
      obtain ⟨rev, hrevRun, hrevRc, hrevRel⟩ :=
        rev_reverseAxis_spec region[idx] (hdom.2 _ hmemIdx) (hrr.2 _ hmemIdx)
      have hlift : liftCore (JInt.convert "Int64" .i64 dimension.value) = .ok (int dimension.value) := by
        rw [hconv]; rfl
      rw [hlift]; simp only [bind, Except.bind]
      rw [htupleAt]; simp only [bind, Except.bind]
      rw [hrevRun]; simp only [bind, Except.bind]
      unfold regionFromRanges
      simp only [List.map_id, hival]
      change ValidReverseDimensions region.length [dimension] ∧
        RegionSequenceReversal region (region.set idx rev)
          ([dimension].map JuliaLean.base.tuple.Index.value)
      refine ⟨⟨by simp, fun d hd => by simp at hd; subst hd; exact hvalid⟩,
              ⟨by unfold TupleFits; rw [List.length_set]; exact hdom.1, ?_⟩,
              List.length_set, ?_⟩
      · intro r hr
        obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp hr
        rw [List.length_set] at hjLt
        by_cases hjeq : j = idx
        · subst hjeq; rw [List.getElem_set_self]; exact hrevRc
        · rw [List.getElem_set_ne (Ne.symm hjeq)]; exact hdom.2 _ (List.getElem_mem hjLt)
      · intro k axis hk
        by_cases hkeq : k = idx
        · subst hkeq
          have hax : axis = region[idx] := Option.some.inj (hk.symm.trans hidxGet)
          subst hax
          have hmem : (idx : Int) + 1 ∈ ([dimension].map JuliaLean.base.tuple.Index.value) := by
            simp [idx]; omega
          rw [decide_eq_true hmem, List.getElem?_set_self hidxLt]
          exact ⟨rev, rfl, hrevRel⟩
        · have hnotMem : ¬ ((k : Int) + 1 ∈ ([dimension].map JuliaLean.base.tuple.Index.value)) := by
            simp [idx] at hkeq ⊢; omega
          rw [decide_eq_false hnotMem, List.getElem?_set_ne (Ne.symm hkeq), hk]
          exact ⟨axis, rfl, rev_axis_identity axis⟩
  · rw [if_pos (by simp [hvalid])]
    change ¬ ValidReverseDimensions region.length [dimension]
    intro hv
    exact hvalid (hv.2 dimension List.mem_cons_self)

private theorem rev_count_fold (dims : List JuliaLean.base.tuple.Index) (v : Int) (acc : Nat)
    (hbound : acc + dims.length ≤ 64) :
    (dims.foldl (fun (count : I64) d =>
      JuliaLean.base.int.add count (int (if d.value = v then 1 else 0))) (int (acc : Int))).val =
      ((acc + dims.countP (fun d => decide (d.value = v)) : Nat) : Int) := by
  induction dims generalizing acc with
  | nil => simp [rt_int_val (acc : Int) (by omega) (by omega)]
  | cons d ds ih =>
    simp only [List.foldl_cons, List.countP_cons]
    have haccVal := rt_int_val (acc : Int) (by omega) (by omega)
    by_cases hdv : d.value = v
    · have hadd : JuliaLean.base.int.add (int (acc : Int)) (int (if d.value = v then 1 else 0)) =
          int ((acc + 1 : Nat) : Int) := by
        apply Subtype.ext
        rw [if_pos hdv]
        have h1v : (int 1).val = 1 := by decide
        rw [rt_add_val _ _ (by rw [haccVal, h1v]; omega) (by rw [haccVal, h1v]; omega),
          haccVal, h1v, rt_int_val ((acc + 1 : Nat) : Int) (by omega) (by omega)]
        omega
      rw [hadd, decide_eq_true hdv]
      simp only [List.length_cons] at hbound
      have ih' := ih (acc + 1) (by omega)
      rw [ih']
      simp only [↓reduceIte]
      omega
    · have hadd : JuliaLean.base.int.add (int (acc : Int)) (int (if d.value = v then 1 else 0)) =
          int (acc : Int) := by
        apply Subtype.ext
        rw [if_neg hdv]
        have h0v : (int 0).val = 0 := by decide
        rw [rt_add_val _ _ (by rw [haccVal, h0v]; omega) (by rw [haccVal, h0v]; omega),
          haccVal, h0v, Int.add_zero]
      rw [hadd, decide_eq_false hdv]
      simp only [List.length_cons] at hbound
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih acc (by omega)

private theorem rev_sum_bool_fold (flags : List Bool) (acc : Nat)
    (hbound : acc + flags.length ≤ 64) :
    (flags.foldl (fun (count : I64) flag =>
      JuliaLean.base.int.add count (int (if flag then 1 else 0))) (int (acc : Int))).val =
      ((acc + flags.countP id : Nat) : Int) := by
  induction flags generalizing acc with
  | nil => simp [rt_int_val (acc : Int) (by omega) (by omega)]
  | cons f fs ih =>
    simp only [List.foldl_cons, List.countP_cons, id]
    have haccVal := rt_int_val (acc : Int) (by omega) (by omega)
    cases f with
    | true =>
      have hadd : JuliaLean.base.int.add (int (acc : Int)) (int (if true then 1 else 0)) =
          int ((acc + 1 : Nat) : Int) := by
        apply Subtype.ext
        have h1v : (int 1).val = 1 := by decide
        rw [if_pos rfl, rt_add_val _ _ (by rw [haccVal, h1v]; omega) (by rw [haccVal, h1v]; omega),
          haccVal, h1v, rt_int_val ((acc + 1 : Nat) : Int) (by omega) (by omega)]
        omega
      rw [hadd]
      simp only [List.length_cons] at hbound
      have ih' := ih (acc + 1) (by omega)
      rw [ih']
      simp only [↓reduceIte]
      omega
    | false =>
      have hadd : JuliaLean.base.int.add (int (acc : Int)) (int (if false then 1 else 0)) =
          int (acc : Int) := by
        apply Subtype.ext
        have h0v : (int 0).val = 0 := by decide
        rw [if_neg Bool.false_ne_true,
          rt_add_val _ _ (by rw [haccVal, h0v]; omega) (by rw [haccVal, h0v]; omega),
          haccVal, h0v, Int.add_zero]
      rw [hadd]
      simp only [List.length_cons] at hbound
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih acc (by omega)

private theorem rev_countP_le_one_iff {α : Type} (xs : List α) (p : α → Bool) :
    (xs.countP p = 0 ↔ ∀ x ∈ xs, p x = false) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.mem_cons]
    cases hp : p x with
    | true =>
      simp only [↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_iff]
      intro hall; exact Bool.noConfusion (hp.symm.trans (hall x (Or.inl rfl)))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      constructor
      · intro h y hy; rcases hy with rfl | hy'; exact hp; exact h y hy'
      · intro h y hy; exact h y (Or.inr hy)

private theorem rev_countP_sum_range (n : Nat) (vs : List Int) :
    ((List.range n).map (fun k : Nat => vs.countP (fun v => decide (v = (k : Int) + 1)))).sum ≤ vs.length := by
  induction vs with
  | nil =>
    have h0 : (List.range n).map (fun _ : Nat => 0) = List.replicate n 0 := by
      apply List.ext_getElem <;> simp
    rw [List.length_nil]
    simp only [List.countP_nil, h0]
    clear h0
    induction n with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, ih]
  | cons v vs ih =>
    have hstep : ((List.range n).map (fun k : Nat =>
        (v :: vs).countP (fun x => decide (x = (k : Int) + 1)))).sum =
        ((List.range n).map (fun k : Nat => if v = (k : Int) + 1 then 1 else 0)).sum +
        ((List.range n).map (fun k : Nat => vs.countP (fun x => decide (x = (k : Int) + 1)))).sum := by
      clear ih
      induction (List.range n) with
      | nil => simp
      | cons k ks ihk =>
        simp only [List.map_cons, List.sum_cons]
        rw [ihk, List.countP_cons]
        by_cases h : v = (k : Int) + 1 <;> simp [h] <;> omega
    have hind : ((List.range n).map (fun k : Nat => if v = (k : Int) + 1 then 1 else 0)).sum ≤ 1 := by
      have huniq : ∀ (m : Nat),
          ((List.range m).map (fun k : Nat => if v = (k : Int) + 1 then 1 else 0)).sum =
            if 1 ≤ v ∧ v ≤ (m : Int) then 1 else 0 := by
        intro m
        induction m with
        | zero => simp; omega
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ihm]
          by_cases h1 : v = (m : Int) + 1
          · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
          · rw [if_neg h1]
            by_cases h2 : 1 ≤ v ∧ v ≤ (m : Int)
            · rw [if_pos h2, if_pos (by omega)]
            · rw [if_neg h2, if_neg (by omega)]
      rw [huniq n]; split <;> omega
    rw [hstep, List.length_cons]
    omega

private theorem rev_countP_eq_one_sum_le (n : Nat) (vs : List Int) :
    ((List.range n).map (fun k : Nat => decide (vs.countP (fun v => decide (v = (k : Int) + 1)) = 1))).countP id ≤
      ((List.range n).map (fun k : Nat => vs.countP (fun v => decide (v = (k : Int) + 1)))).sum := by
  induction (List.range n) with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.countP_cons, List.sum_cons, id]
    by_cases h : vs.countP (fun v => decide (v = (k : Int) + 1)) = 1
    · rw [decide_eq_true h, h]; simp only [↓reduceIte]; omega
    · rw [decide_eq_false h]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem rev_valid_iff_countP (n : Nat) (vs : List Int) :
    ((List.range n).map (fun k : Nat =>
        decide (vs.countP (fun v => decide (v = (k : Int) + 1)) = 1))).countP id = vs.length ↔
      vs.Nodup ∧ ∀ v ∈ vs, 1 ≤ v ∧ v ≤ (n : Int) := by
  constructor
  · intro heq
    have hsumLe := rev_countP_sum_range n vs
    have hcntLe := rev_countP_eq_one_sum_le n vs
    have hsumEq : ((List.range n).map (fun k : Nat => vs.countP (fun v => decide (v = (k : Int) + 1)))).sum =
        vs.length := by omega
    -- Every k < n has countP ∈ {0, 1}
    have hall01 : ∀ k ∈ List.range n,
        vs.countP (fun v => decide (v = (k : Int) + 1)) ≤ 1 := by
      have haux : ∀ (ks : List Nat),
          (ks.map (fun k : Nat => decide (vs.countP (fun v => decide (v = (k : Int) + 1)) = 1))).countP id =
          (ks.map (fun k : Nat => vs.countP (fun v => decide (v = (k : Int) + 1)))).sum →
          ∀ k ∈ ks, vs.countP (fun v => decide (v = (k : Int) + 1)) ≤ 1 := by
        intro ks
        induction ks with
        | nil => intro _ _ h; cases h
        | cons k ks ih =>
          intro hsum x hx
          simp only [List.map_cons, List.countP_cons, List.sum_cons, id] at hsum
          have htail : (ks.map (fun j : Nat => decide (vs.countP (fun v => decide (v = (j : Int) + 1)) = 1))).countP id ≤
              (ks.map (fun j : Nat => vs.countP (fun v => decide (v = (j : Int) + 1)))).sum := by
            clear ih hsum hx
            induction ks with
            | nil => simp
            | cons a as iha =>
              simp only [List.map_cons, List.countP_cons, List.sum_cons, id]
              by_cases h1 : vs.countP (fun v => decide (v = (a : Int) + 1)) = 1
              · rw [decide_eq_true h1, h1]; simp only [↓reduceIte]; omega
              · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          rcases List.mem_cons.mp hx with rfl | hx'
          · by_cases h1 : vs.countP (fun v => decide (v = (x : Int) + 1)) = 1
            · omega
            · rw [decide_eq_false h1] at hsum; simp only [Bool.false_eq_true, ↓reduceIte] at hsum; omega
          · by_cases h1 : vs.countP (fun v => decide (v = (k : Int) + 1)) = 1
            · rw [decide_eq_true h1, h1] at hsum; simp only [↓reduceIte] at hsum
              exact ih (by omega) x hx'
            · rw [decide_eq_false h1] at hsum; simp only [Bool.false_eq_true, ↓reduceIte] at hsum
              exact ih (by omega) x hx'
      exact haux (List.range n) (by omega)
    -- Every v ∈ vs must lie in 1..n (otherwise sum < vs.length)
    have hbounds : ∀ v ∈ vs, 1 ≤ v ∧ v ≤ (n : Int) := by
      have haux2 : ∀ (ws : List Int),
          ((List.range n).map (fun k : Nat => ws.countP (fun v => decide (v = (k : Int) + 1)))).sum = ws.length →
          ∀ v ∈ ws, 1 ≤ v ∧ v ≤ (n : Int) := by
        intro ws
        induction ws with
        | nil => intro _ _ h; cases h
        | cons w ws ih =>
          intro hs x hx
          have hstep : ((List.range n).map (fun k : Nat =>
              (w :: ws).countP (fun u => decide (u = (k : Int) + 1)))).sum =
              ((List.range n).map (fun k : Nat => if w = (k : Int) + 1 then 1 else 0)).sum +
              ((List.range n).map (fun k : Nat => ws.countP (fun u => decide (u = (k : Int) + 1)))).sum := by
            clear ih hs hx
            induction (List.range n) with
            | nil => simp
            | cons k ks ihk =>
              simp only [List.map_cons, List.sum_cons]
              rw [ihk, List.countP_cons]
              by_cases h : w = (k : Int) + 1 <;> simp [h] <;> omega
          have huniq : ∀ (m : Nat),
              ((List.range m).map (fun k : Nat => if w = (k : Int) + 1 then 1 else 0)).sum =
                if 1 ≤ w ∧ w ≤ (m : Int) then 1 else 0 := by
            intro m
            induction m with
            | zero => simp; omega
            | succ m ihm =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton, ihm]
              by_cases h1 : w = (m : Int) + 1
              · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
              · rw [if_neg h1]
                by_cases h2 : 1 ≤ w ∧ w ≤ (m : Int)
                · rw [if_pos h2, if_pos (by omega)]
                · rw [if_neg h2, if_neg (by omega)]
          have htailLe := rev_countP_sum_range n ws
          rw [hstep, huniq n, List.length_cons] at hs
          have hwIn : 1 ≤ w ∧ w ≤ (n : Int) := by
            by_cases h2 : 1 ≤ w ∧ w ≤ (n : Int)
            · exact h2
            · rw [if_neg h2] at hs; omega
          rw [if_pos hwIn] at hs
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hwIn
          · exact ih (by omega) x hx'
      exact haux2 vs hsumEq
    -- Nodup follows from countP ≤ 1 for every v ∈ vs
    have hnodup : vs.Nodup := by
      have hallC : ∀ v ∈ vs, vs.countP (fun u => decide (u = v)) ≤ 1 := by
        intro v hv
        have ⟨h1, h2⟩ := hbounds v hv
        have hk : (v - 1).toNat ∈ List.range n := List.mem_range.mpr (by omega)
        have hkeq : (((v - 1).toNat : Nat) : Int) + 1 = v := by omega
        simpa only [hkeq] using hall01 (v - 1).toNat hk
      clear hsumEq hsumLe hcntLe hall01 hbounds heq
      induction vs with
      | nil => simp
      | cons v ws ih =>
        rw [List.nodup_cons]
        have hv1 := hallC v List.mem_cons_self
        simp only [List.countP_cons, decide_true, ↓reduceIte] at hv1
        have hnotMem : v ∉ ws := by
          intro hmem
          have hpos : 0 < ws.countP (fun u => decide (u = v)) := by
            clear ih hallC hv1
            induction ws with
            | nil => cases hmem
            | cons a as iha =>
              simp only [List.countP_cons]
              rcases List.mem_cons.mp hmem with rfl | hm'
              · rw [decide_eq_true rfl]; simp only [↓reduceIte]; omega
              · have := iha hm'; omega
          omega
        refine ⟨hnotMem, ih ?_⟩
        intro w hw
        have hw1 := hallC w (List.mem_cons_of_mem _ hw)
        simp only [List.countP_cons] at hw1
        omega
    exact ⟨hnodup, hbounds⟩
  · rintro ⟨hnodup, hbounds⟩
    have hcnt : ∀ k < n, vs.countP (fun v => decide (v = (k : Int) + 1)) =
        if (k : Int) + 1 ∈ vs then 1 else 0 := by
      intro k _
      clear hbounds
      induction vs with
      | nil => simp
      | cons v ws ih =>
        rw [List.nodup_cons] at hnodup
        simp only [List.countP_cons, List.mem_cons]
        by_cases h : v = (k : Int) + 1
        · subst h
          rw [decide_eq_true rfl, ih hnodup.2]
          simp only [hnodup.1, ↓reduceIte, true_or, Nat.zero_add]
        · rw [decide_eq_false h, ih hnodup.2]
          by_cases hm : (k : Int) + 1 ∈ ws
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, or_true]
          · have hne : ¬ ((k : Int) + 1 = v) := fun heq => h heq.symm
            simp only [hm, hne, or_self, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hsum : ((List.range n).map (fun k : Nat =>
        decide (vs.countP (fun v => decide (v = (k : Int) + 1)) = 1))).countP id =
        ((List.range n).map (fun k : Nat => vs.countP (fun v => decide (v = (k : Int) + 1)))).sum := by
      have haux : ∀ (ks : List Nat), (∀ k ∈ ks, k < n) →
          (ks.map (fun k : Nat => decide (vs.countP (fun v => decide (v = (k : Int) + 1)) = 1))).countP id =
          (ks.map (fun k : Nat => vs.countP (fun v => decide (v = (k : Int) + 1)))).sum := by
        intro ks hlt
        induction ks with
        | nil => simp
        | cons k ks ih =>
          simp only [List.map_cons, List.countP_cons, List.sum_cons, id,
            ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj)),
            hcnt k (hlt k List.mem_cons_self)]
          split <;> simp [Nat.add_comm]
      exact haux (List.range n) (fun k hk => List.mem_range.mp hk)
    rw [hsum]
    clear hsum hcnt hnodup
    induction vs with
    | nil =>
      have h0 : (List.range n).map (fun _ : Nat => 0) = List.replicate n 0 := by
        apply List.ext_getElem <;> simp
      simp only [List.countP_nil, h0, List.length_nil]
      clear h0
      induction n with
      | zero => simp
      | succ m ih => simp [List.replicate_succ, ih]
    | cons v ws ih =>
      have hstep : ((List.range n).map (fun k : Nat =>
          (v :: ws).countP (fun u => decide (u = (k : Int) + 1)))).sum =
          ((List.range n).map (fun k : Nat => if v = (k : Int) + 1 then 1 else 0)).sum +
          ((List.range n).map (fun k : Nat => ws.countP (fun u => decide (u = (k : Int) + 1)))).sum := by
        clear ih hbounds
        induction (List.range n) with
        | nil => simp
        | cons k ks ihk =>
          simp only [List.map_cons, List.sum_cons]
          rw [ihk, List.countP_cons]
          by_cases h : v = (k : Int) + 1 <;> simp [h] <;> omega
      have huniq : ∀ (m : Nat),
          ((List.range m).map (fun k : Nat => if v = (k : Int) + 1 then 1 else 0)).sum =
            if 1 ≤ v ∧ v ≤ (m : Int) then 1 else 0 := by
        intro m
        induction m with
        | zero => simp; omega
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ihm]
          by_cases h1 : v = (m : Int) + 1
          · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
          · rw [if_neg h1]
            by_cases h2 : 1 ≤ v ∧ v ≤ (m : Int)
            · rw [if_pos h2, if_pos (by omega)]
            · rw [if_neg h2, if_neg (by omega)]
      rw [hstep, huniq n, if_pos (hbounds v List.mem_cons_self),
        ih (fun w hw => hbounds w (List.mem_cons_of_mem _ hw)), List.length_cons]
      omega

private theorem rev_mapM_flags :
    ∀ (ranges : Region64) (flags : List Bool),
      ranges.length = flags.length →
      (∀ r ∈ ranges, RangeConstructible r) → (∀ r ∈ ranges, ReasonableOrdinalRange r) →
      ∃ out : Region64,
        (ranges.zip flags).mapM (fun (axis, flag) =>
          if flag then JuliaLean.base.multidimensional.Models1Group5.reverseAxis axis else .ok axis) = .ok out ∧
        out.length = ranges.length ∧
        (∀ r ∈ out, RangeConstructible r) ∧
        ∀ (k : Nat) (axis : OrdinalRange64) (flag : Bool),
          ranges[k]? = some axis → flags[k]? = some flag →
          ∃ res : OrdinalRange64, out[k]? = some res ∧ AxisSequenceRelation axis res flag
  | [], [], _, _, _ => ⟨[], rfl, rfl, by simp, fun _ _ _ h _ => by cases h⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | r :: rs, f :: fs, hlen, hrc, hrr => by
    have hlen' : rs.length = fs.length := by simp at hlen; exact hlen
    obtain ⟨out, houtRun, houtLen, houtRc, houtGet⟩ :=
      rev_mapM_flags rs fs hlen'
        (fun x hx => hrc x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrr x (List.mem_cons_of_mem _ hx))
    cases f with
    | true =>
      obtain ⟨a, haRun, haRc, haRel⟩ :=
        rev_reverseAxis_spec r (hrc r List.mem_cons_self) (hrr r List.mem_cons_self)
      refine ⟨a :: out, ?_, by simp [houtLen], ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.mapM_cons, ↓reduceIte, haRun, houtRun,
          bind, Except.bind, pure, Except.pure]
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact haRc; exact houtRc x hx'
      · intro k axis flag hr hf
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hf
          subst hr hf; exact ⟨a, rfl, haRel⟩
        | succ k => exact houtGet k axis flag hr hf
    | false =>
      refine ⟨r :: out, ?_, by simp [houtLen], ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.mapM_cons, Bool.false_eq_true, ↓reduceIte, houtRun,
          bind, Except.bind, pure, Except.pure]
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hrc x List.mem_cons_self
        · exact houtRc x hx'
      · intro k axis flag hr hf
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hf
          subst hr hf; exact ⟨r, rfl, rev_axis_identity r⟩
        | succ k => exact houtGet k axis flag hr hf

theorem regionReverseDimensionsCorrectReasonable_proven :
    RegionReverseDimensionsCorrectReasonable := by
  intro region dimensions hrr hdimsLen _ hdom
  have hlenR : region.length ≤ 32 := hrr.1
  let vs := dimensions.map JuliaLean.base.tuple.Index.value
  have hvsLen : vs.length = dimensions.length := List.length_map _
  have hdimrevEq :
      ((List.range region.length).map fun (k : Nat) =>
        let coordinate := JuliaLean.base.int.add (int k) (int 1)
        let count := dimensions.foldl (fun (count : I64) d =>
          JuliaLean.base.int.add count (int (if d.value = coordinate.val then 1 else 0))) (int 0)
        count.val == 1) =
      (List.range region.length).map (fun k : Nat =>
        decide (vs.countP (fun v => decide (v = (k : Int) + 1)) = 1)) := by
    apply List.map_congr_left
    intro k hk
    have hkLt : k < region.length := List.mem_range.mp hk
    have h1v : (int 1).val = 1 := by decide
    have hkVal := rt_int_val (k : Int) (by omega) (by omega)
    have hcoord : (JuliaLean.base.int.add (int (k : Int)) (int 1)).val = (k : Int) + 1 := by
      rw [rt_add_val _ _ (by rw [hkVal, h1v]; omega) (by rw [hkVal, h1v]; omega), hkVal, h1v]
    have hcnt := rev_count_fold dimensions ((k : Int) + 1) 0 (by omega)
    have hcntMap : dimensions.countP (fun d => decide (d.value = (k : Int) + 1)) =
        vs.countP (fun v => decide (v = (k : Int) + 1)) := by
      simp [vs, List.countP_map, Function.comp_def]
    dsimp only
    rw [hcoord]
    have h0eq : (int 0) = int ((0 : Nat) : Int) := rfl
    rw [h0eq, hcnt, Nat.zero_add, hcntMap]
    by_cases h1 : vs.countP (fun v => decide (v = (k : Int) + 1)) = 1
    · rw [h1]; decide
    · rw [decide_eq_false h1]
      exact beq_false_of_ne (by omega)
  let dimrev := (List.range region.length).map (fun k : Nat =>
    decide (vs.countP (fun v => decide (v = (k : Int) + 1)) = 1))
  have hsumVal : (dimrev.foldl (fun (count : I64) flag =>
      JuliaLean.base.int.add count (int (if flag then 1 else 0))) (int 0)).val =
      (dimrev.countP id : Int) := by
    have hdl : dimrev.length ≤ 32 := by simp [dimrev]; omega
    have h0eq : (int 0) = int ((0 : Nat) : Int) := rfl
    rw [h0eq]
    simpa only [Nat.zero_add] using rev_sum_bool_fold dimrev 0 (by omega)
  have hdlenVal : (int (dimensions.length : Int)).val = (dimensions.length : Int) :=
    rt_int_val (dimensions.length : Int) (by omega) (by omega)
  have hvalidIff : dimrev.countP id = dimensions.length ↔
      ValidReverseDimensions region.length dimensions := by
    rw [← hvsLen, rev_valid_iff_countP region.length vs]
    unfold ValidReverseDimensions
    constructor
    · rintro ⟨hnd, hb⟩
      exact ⟨hnd, fun d hd => hb d.value (List.mem_map.mpr ⟨d, hd, rfl⟩)⟩
    · rintro ⟨hnd, hb⟩
      refine ⟨hnd, fun v hv => ?_⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
      exact hb d hd
  unfold reverseRegionDimensions
  dsimp only
  rw [hdimrevEq, hsumVal, hdlenVal]
  by_cases hok : dimrev.countP id = dimensions.length
  · have hvalid := hvalidIff.mp hok
    have hneqFalse : ((dimensions.length : Int) != (dimrev.countP id : Int)) = false := by
      rw [hok]; simp
    rw [hneqFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hflagMem : ∀ k < region.length,
        dimrev[k]? = some (decide ((k : Int) + 1 ∈ vs)) := by
      intro k hkLt
      have hget : dimrev[k]? = some (decide (vs.countP (fun v => decide (v = (k : Int) + 1)) = 1)) := by
        simp [dimrev, List.getElem?_map, List.getElem?_range hkLt]
      rw [hget]
      have hcnt1 : vs.countP (fun v => decide (v = (k : Int) + 1)) =
          if (k : Int) + 1 ∈ vs then 1 else 0 := by
        have hgen : ∀ (xs : List Int), xs.Nodup →
            xs.countP (fun v => decide (v = (k : Int) + 1)) =
            if (k : Int) + 1 ∈ xs then 1 else 0 := by
          intro xs hnd
          induction xs with
          | nil => simp
          | cons v ws ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.countP_cons, List.mem_cons]
            by_cases h : v = (k : Int) + 1
            · subst h
              rw [decide_eq_true rfl, ih hnd.2]
              simp only [hnd.1, ↓reduceIte, true_or, Nat.zero_add]
            · rw [decide_eq_false h, ih hnd.2]
              by_cases hm : (k : Int) + 1 ∈ ws
              · simp only [hm, Bool.false_eq_true, ↓reduceIte, or_true]
              · have hne : ¬ ((k : Int) + 1 = v) := fun heq => h heq.symm
                simp only [hm, hne, or_self, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hgen vs hvalid.1
      exact congrArg some (by rw [hcnt1]; by_cases hm : (k : Int) + 1 ∈ vs <;> simp [hm])
    by_cases hallEq : dimensions.length = region.length
    · rw [if_pos hallEq]
      obtain ⟨result, hrun, hdomR, hlenRes, hget⟩ := rev_all_spec region hrr hdom
      rw [hrun]
      refine ⟨hvalid, hdomR, hlenRes, ?_⟩
      intro k axis hk
      have hkLt : k < region.length := by
        cases hle : decide (k < region.length)
        · rw [List.getElem?_eq_none (by have := decide_eq_false_iff_not.mp hle; omega)] at hk; cases hk
        · exact of_decide_eq_true hle
      have hmem : (k : Int) + 1 ∈ vs := by
        have hflAll : ∀ j < region.length, dimrev[j]? = some true := by
          have hcntEqLen : dimrev.countP id = dimrev.length := by simp [dimrev, hok, hallEq]
          have hallT : ∀ (bs : List Bool), bs.countP id = bs.length → ∀ b ∈ bs, b = true := by
            intro bs
            induction bs with
            | nil => intro _ _ h; cases h
            | cons b bs ih =>
              intro hlenEq x hx
              simp only [List.countP_cons, List.length_cons, id] at hlenEq
              have hbsLe : bs.countP id ≤ bs.length := List.countP_le_length
              cases b with
              | false => simp at hlenEq; omega
              | true =>
                simp only [↓reduceIte] at hlenEq
                rcases List.mem_cons.mp hx with rfl | hx'
                · rfl
                · exact ih (by omega) x hx'
          intro j hj
          have hgetJ : dimrev[j]? = some (dimrev[j]'(by simp [dimrev]; exact hj)) :=
            List.getElem?_eq_getElem (by simp [dimrev]; exact hj)
          rw [hgetJ, hallT dimrev hcntEqLen _ (List.getElem_mem _)]
        have h1 := (hflagMem k hkLt).symm.trans (hflAll k hkLt)
        exact of_decide_eq_true (Option.some.inj h1)
      rw [decide_eq_true hmem]
      exact hget k axis hk
    · rw [if_neg hallEq]
      obtain ⟨out, hmap, hlenOut, hrcOut, hgetOut⟩ :=
        rev_mapM_flags region dimrev (by simp [dimrev]) hdom.2 hrr.2
      rw [hmap]
      unfold regionFromRanges
      simp only [bind, Except.bind, List.map_id]
      refine ⟨hvalid, ⟨by unfold TupleFits; rw [hlenOut]; exact hdom.1, hrcOut⟩, hlenOut, ?_⟩
      intro k axis hk
      have hkLt : k < region.length := by
        cases hle : decide (k < region.length)
        · rw [List.getElem?_eq_none (by have := decide_eq_false_iff_not.mp hle; omega)] at hk; cases hk
        · exact of_decide_eq_true hle
      exact hgetOut k axis (decide ((k : Int) + 1 ∈ vs)) hk (hflagMem k hkLt)
  · have hneqTrue : ((dimensions.length : Int) != (dimrev.countP id : Int)) = true := by
      simp [bne_iff_ne]; omega
    rw [hneqTrue, if_pos rfl]
    exact fun hv => hok (hvalidIff.mpr hv)

theorem regionReverseSingleTupleCorrectReasonable_proven :
    RegionReverseSingleTupleCorrectReasonable := by
  intro region dim hrr hdim hdom _
  exact regionReverseDimensionCorrectReasonable_proven region dim hrr hdim hdom

end ReverseProofs

theorem regionReverseDimensionsCorrectReasonable_weaken :
    Models1Group5.RegionReverseDimensionsCorrect → RegionReverseDimensionsCorrectReasonable := by
  intro h
  unfold Models1Group5.RegionReverseDimensionsCorrect at h
  unfold RegionReverseDimensionsCorrectReasonable
  intro region dims _ hlen _ hdom
  have hfit : Models1Group5.TupleFits dims := by
    unfold Models1Group5.TupleFits
    have hmax : IntTy.max .i64 = 9223372036854775807 := by decide
    rw [hmax]; omega
  with_reducible exact h region dims hdom hfit

/-! ## 14–16. `multidimensional-region-{slicing,view,selector-slicing}` (`.proven`) -/

def RegionSlicingCorrectReasonable : Prop :=
  ∀ (ranges : Models1Group5.Region64) (selectors : List Models1Group5.SliceIndex64),
    ReasonableRegion ranges → ReasonableSliceSelectors selectors →
    Models1Group5.RegionDomain ranges → Models1Group5.SliceSelectorDomain selectors →
    ranges.length = selectors.length →
    Models1Group5.SliceRegionOutcome ranges selectors
      (Models1Group5.regionSlice ranges selectors)

theorem regionSlicingCorrectReasonable_weaken :
    Models1Group5.RegionSlicingCorrect → RegionSlicingCorrectReasonable :=
  fun h ranges selectors _ _ hdom hsel hlen => h ranges selectors hdom hsel hlen

def RegionViewCorrectReasonable : Prop :=
  ∀ (ranges : Models1Group5.Region64) (selectors : List Models1Group5.SliceIndex64),
    ReasonableRegion ranges → ReasonableSliceSelectors selectors →
    Models1Group5.RegionDomain ranges → Models1Group5.SliceSelectorDomain selectors →
    ranges.length = selectors.length →
    Models1Group5.PublicSelectionOutcome ranges selectors
      (Models1Group5.regionSelect ranges selectors) ∧
    Models1Group5.PublicSelectionOutcome ranges selectors
      (Models1Group5.regionView ranges selectors)

theorem regionViewCorrectReasonable_weaken :
    Models1Group5.RegionViewCorrect → RegionViewCorrectReasonable :=
  fun h ranges selectors _ _ hdom hsel hlen => h ranges selectors hdom hsel hlen

def RegionSelectorSlicingCorrectReasonable : Prop :=
  ∀ (ranges selectors : Models1Group5.Region64),
    ReasonableRegion ranges → ReasonableRegion selectors →
    Models1Group5.RegionDomain ranges → Models1Group5.RegionDomain selectors →
    ranges.length = selectors.length →
    Models1Group5.SliceRegionOutcome ranges (selectors.map Models1Group5.SliceIndex64.ordinal)
      (Models1Group5.regionSliceRegion ranges selectors) ∧
    Models1Group5.SliceRegionOutcome ranges (selectors.map Models1Group5.SliceIndex64.ordinal)
      (Models1Group5.regionViewRegion ranges selectors)

theorem regionSelectorSlicingCorrectReasonable_weaken :
    Models1Group5.RegionSelectorSlicingCorrect → RegionSelectorSlicingCorrectReasonable :=
  fun h ranges selectors _ _ hdom hsel hlen => h ranges selectors hdom hsel hlen

section SlicingProofs

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9

private theorem sl_index_bounds_iff (axis : OrdinalRange64) (count : I64) (sel : SliceIndex64)
    (hm : MachineAxisCount axis count) :
    sliceIndexBounds count sel = true ↔ SliceAxisAddress axis sel := by
  cases sel with
  | colon =>
    change JuliaLean.base.abstractarray.checkindexColon count = true ↔ True
    simp [JuliaLean.base.abstractarray.checkindexColon]
  | ordinal r =>
    unfold sliceIndexBounds SliceAxisAddress
    simp only [Bool.or_eq_true, Bool.and_eq_true, ctor7_empty_iff,
      scalar7_checkindex, decide_eq_true_eq,
      scalar7_address_iff axis (rangeFirst r) count hm,
      scalar7_address_iff axis (rangeLast r) count hm]

private theorem rt_coordwise_props {α β : Type} {P : α → β → Prop} :
    ∀ (xs : List α) (ys : List β), Coordinatewise P xs ys →
      ys.length = xs.length ∧ ∀ (k : Nat) (a : α) (b : β),
        xs[k]? = some a → ys[k]? = some b → P a b
  | [], [], _ => ⟨rfl, fun _ _ _ h _ => by cases h⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | x :: xs, y :: ys, ⟨h0, ht⟩ => by
    obtain ⟨hl, hget⟩ := rt_coordwise_props xs ys ht
    refine ⟨by simp [hl], ?_⟩
    intro k a b ha hb
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst ha hb; exact h0
    | succ k => exact hget k a b ha hb

private theorem sl_bounds_all_iff :
    ∀ (ranges : Region64) (counts : CI) (selectors : List SliceIndex64),
      ranges.length = selectors.length →
      counts.length = ranges.length →
      (∀ (k : Nat) (a : OrdinalRange64) (c : I64),
        ranges[k]? = some a → counts[k]? = some c → MachineAxisCount a c) →
      ((((counts.map (fun c => OrdinalRange64.oneTo ⟨c⟩)).zip selectors).all
        (fun p => sliceIndexBounds (rangeLast p.1) p.2) = true) ↔
        SliceAddresses ranges selectors)
  | [], [], [], _, _, _ => by simp [SliceAddresses, Coordinatewise]
  | [], [], _ :: _, h, _, _ => by simp at h
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], h, _, _ => by simp at h
  | a :: rs, c :: cs, s :: ss, hlen1, hlen2, hm => by
    have hm0 : MachineAxisCount a c := hm 0 a c rfl rfl
    have hmTail : ∀ (k : Nat) (x : OrdinalRange64) (y : I64),
        rs[k]? = some x → cs[k]? = some y → MachineAxisCount x y :=
      fun k x y hx hy => hm (k + 1) x y hx hy
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    unfold SliceAddresses Coordinatewise
    exact and_congr (sl_index_bounds_iff a c s hm0)
      (sl_bounds_all_iff rs cs ss (by simp at hlen1; exact hlen1) (by simp at hlen2; exact hlen2) hmTail)

private theorem sl_regionSliceBounds_spec (ranges : Region64) (selectors : List SliceIndex64)
    (hdom : Models1Group5.RegionDomain ranges) (hlen : ranges.length = selectors.length) :
    ∃ ok : Bool,
      regionSliceBounds ranges selectors = (if ok then .ok () else .error (.jl .boundsError)) ∧
      (ok = true ↔ SliceAddresses ranges selectors) := by
  obtain ⟨counts, _, haxes, hm⟩ := scalar7_axes_counts ranges hdom.2
  obtain ⟨hclen, hmc⟩ := rt_coordwise_props ranges counts hm
  let flag := ((counts.map (fun c => OrdinalRange64.oneTo ⟨c⟩)).zip selectors).all
    (fun p => sliceIndexBounds (rangeLast p.1) p.2)
  refine ⟨flag, ?_, sl_bounds_all_iff ranges counts selectors hlen hclen hmc⟩
  unfold regionSliceBounds
  rw [haxes]
  cases hf : flag with
  | true =>
    simp only [flag] at hf
    simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  | false =>
    simp only [flag] at hf
    simp only [hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

private theorem sl_empty_stop_ok
    {instZ : JuliaLean.base.range.JZero I64}
    {instLt : JuliaLean.base.range.JLt I64 I64}
    {instOne : JuliaLean.base.range.JOneunit I64}
    {instPrint : JuliaLean.base.range.JPrint I64}
    (hZ : instZ.zero = int 0) (hOne : instOne.oneunit = int 1)
    (hLt : ∀ a b : I64, instLt.lt a b = decide (a.val < b.val))
    (start st : I64)
    (hlo : -9223372036854775807 ≤ start.val) (hhi : start.val ≤ 9223372036854775806) :
    ∃ stop : I64,
      @JuliaLean.base.range._empty_stop I64 I64 I64 instZ instLt instOne _ _ instLt instLt instPrint start st = .ok stop ∧
      stop.val = if 0 < st.val then start.val - 1 else start.val + 1 := by
  have h0v : (int 0).val = 0 := by decide
  have h1v : (int 1).val = 1 := by decide
  unfold JuliaLean.base.range._empty_stop
  rw [hZ, hOne, hLt, h0v]
  by_cases hsp : 0 < st.val
  · rw [decide_eq_true hsp, if_pos rfl, if_pos hsp]
    dsimp only
    have hsubV : (start - int 1).val = start.val - 1 := by
      rw [rt_hsub_val start (int 1) (by rw [h1v]; omega) (by rw [h1v]; omega), h1v]
    rw [hLt, hsubV, decide_eq_true (by omega), if_pos rfl]
    exact ⟨start - int 1, rfl, hsubV⟩
  · rw [decide_eq_false hsp, if_neg Bool.false_ne_true, if_neg hsp]
    dsimp only
    have haddV : (start + int 1).val = start.val + 1 := by
      rw [rt_hadd_val start (int 1) (by rw [h1v]; omega) (by rw [h1v]; omega), h1v]
    rw [hLt, haddV, decide_eq_true (by omega), if_pos rfl]
    exact ⟨start + int 1, rfl, haddV⟩

private theorem sl_point_in_bounds (axis : OrdinalRange64)
    (hrc : RangeConstructible axis) (hr : ReasonableOrdinalRange axis)
    (k : Int) (hk1 : 1 ≤ k) (hk2 : k ≤ (rangeCardinality axis : Int)) :
    -2147483648 ≤ (rangeFirst axis).val + (k - 1) * (rangeStep axis).val ∧
    (rangeFirst axis).val + (k - 1) * (rangeStep axis).val ≤ 2147483648 := by
  have ⟨hfB, hsB, hlB, hsne, _, _⟩ := rt_range_bounds axis hrc hr
  have hpos : 0 < rangeCardinality axis := by omega
  have hlast := ctor7_nonempty_last axis hrc hpos
  have hk0 : 0 ≤ k - 1 := by omega
  have hkm : k - 1 ≤ ((rangeCardinality axis - 1 : Nat) : Int) := by omega
  by_cases hsp : 0 < (rangeStep axis).val
  · have hlo : 0 ≤ (k - 1) * (rangeStep axis).val := Int.mul_nonneg hk0 (Int.le_of_lt hsp)
    have hhi : (k - 1) * (rangeStep axis).val ≤ ((rangeCardinality axis - 1 : Nat) : Int) * (rangeStep axis).val :=
      Int.mul_le_mul_of_nonneg_right hkm (Int.le_of_lt hsp)
    omega
  · have hsn : (rangeStep axis).val < 0 := by omega
    have hhi : (k - 1) * (rangeStep axis).val ≤ 0 := by
      have := Int.mul_nonneg hk0 (by omega : 0 ≤ -(rangeStep axis).val)
      rw [Int.mul_neg] at this; omega
    have hlo : ((rangeCardinality axis - 1 : Nat) : Int) * (rangeStep axis).val ≤ (k - 1) * (rangeStep axis).val := by
      have := Int.mul_le_mul_of_nonneg_right hkm (by omega : 0 ≤ -(rangeStep axis).val)
      rw [Int.mul_neg, Int.mul_neg] at this; omega
    omega

private theorem sl_index_between (s : OrdinalRange64) (hrc : RangeConstructible s)
    (n : Nat) (hn : n < rangeCardinality s) :
    min (rangeFirst s).val (rangeLast s).val ≤ (rangeFirst s).val + (n : Int) * (rangeStep s).val ∧
    (rangeFirst s).val + (n : Int) * (rangeStep s).val ≤ max (rangeFirst s).val (rangeLast s).val := by
  have hpos : 0 < rangeCardinality s := by omega
  have hlast := ctor7_nonempty_last s hrc hpos
  have hnn : 0 ≤ (n : Int) := Int.natCast_nonneg n
  have hle : (n : Int) ≤ ((rangeCardinality s - 1 : Nat) : Int) := by omega
  have hsne : (rangeStep s).val ≠ 0 := by
    cases s with
    | oneTo _ => change (int 1).val ≠ 0; decide
    | unit _ => change (int 1).val ≠ 0; decide
    | stepped _ => exact hrc.1
  by_cases hsp : 0 < (rangeStep s).val
  · have h1 : 0 ≤ (n : Int) * (rangeStep s).val := Int.mul_nonneg hnn (Int.le_of_lt hsp)
    have h2 : (n : Int) * (rangeStep s).val ≤ ((rangeCardinality s - 1 : Nat) : Int) * (rangeStep s).val :=
      Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hsp)
    omega
  · have hsn : (rangeStep s).val < 0 := by omega
    have h1 : (n : Int) * (rangeStep s).val ≤ 0 := by
      have := Int.mul_nonneg hnn (by omega : 0 ≤ -(rangeStep s).val)
      rw [Int.mul_neg] at this; omega
    have h2 : ((rangeCardinality s - 1 : Nat) : Int) * (rangeStep s).val ≤ (n : Int) * (rangeStep s).val := by
      have := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ -(rangeStep s).val)
      rw [Int.mul_neg, Int.mul_neg] at this; omega
    omega

private theorem sl_addr_bounds (axis s : OrdinalRange64)
    (hrcA : RangeConstructible axis) (hrA : ReasonableOrdinalRange axis)
    (hrcS : RangeConstructible s) (hposS : 0 < rangeCardinality s)
    (haddr : SliceAxisAddress axis (.ordinal s)) :
    1 ≤ (rangeFirst s).val ∧ (rangeFirst s).val ≤ (rangeCardinality axis : Int) ∧
    1 ≤ (rangeLast s).val ∧ (rangeLast s).val ≤ (rangeCardinality axis : Int) := by
  rcases haddr with hcz | ⟨hfM, hlM⟩
  · omega
  · have ⟨c1, hm1, hf1, hf2⟩ := (rt_machineAxisAddress_iff_declared axis (rangeFirst s) hrcA hrA).mp hfM
    have ⟨c2, hm2, hl1, hl2⟩ := (rt_machineAxisAddress_iff_declared axis (rangeLast s) hrcA hrA).mp hlM
    have ⟨hc1, _, _⟩ := rt_machineAxisCount_exact axis c1 hrcA hrA hm1
    have ⟨hc2, _, _⟩ := rt_machineAxisCount_exact axis c2 hrcA hrA hm2
    omega

private theorem sl_slice_common_step
    {instZ : JuliaLean.base.range.JZero I64}
    {instLt : JuliaLean.base.range.JLt I64 I64}
    {instOne : JuliaLean.base.range.JOneunit I64}
    {instPrint : JuliaLean.base.range.JPrint I64}
    (hZ : instZ.zero = int 0) (hOne : instOne.oneunit = int 1)
    (hLt : ∀ a b : I64, instLt.lt a b = decide (a.val < b.val))
    (axis s : OrdinalRange64)
    (hrcA : RangeConstructible axis) (hrA : ReasonableOrdinalRange axis)
    (hrcS : RangeConstructible s) (hrS : ReasonableOrdinalRange s)
    (haddr : SliceAxisAddress axis (.ordinal s))
    (startVal stVal : I64) (lenVal : I64)
    (hstartEq : startVal.val = (rangeFirst axis).val + ((rangeFirst s).val - 1) * (rangeStep axis).val)
    (hstEq : stVal.val = (rangeStep axis).val * (rangeStep s).val)
    (hlenEq : lenVal.val = (rangeCardinality s : Int))
    (hstartLo : -9223372036854775807 ≤ startVal.val)
    (hstartHi : startVal.val ≤ 9223372036854775806) :
    ∃ (stopVal : I64) (raw : JuliaLean.base.range.StepRange I64 I64),
      (rangeIsEmpty s = true →
        @JuliaLean.base.range._empty_stop I64 I64 I64 instZ instLt instOne _ _ instLt instLt instPrint startVal stVal = .ok stopVal) ∧
      (rangeIsEmpty s = false → startVal + (lenVal - int 1) * stVal = stopVal) ∧
      makeStep startVal stVal stopVal = .ok raw ∧
      RangeConstructible (.stepped raw) ∧
      rangeCardinality (.stepped raw) = rangeCardinality s ∧
      ∀ n : Nat, n < rangeCardinality s →
        (rangeFirst (.stepped raw)).val + (n : Int) * (rangeStep (.stepped raw)).val =
          lineSignedResidue ((rangeFirst axis).val +
            ((rangeFirst s).val + (n : Int) * (rangeStep s).val - 1) * (rangeStep axis).val) := by
  have ⟨hfA, hsA, hlA, hsneA, hcardA, _⟩ := rt_range_bounds axis hrcA hrA
  have ⟨hfS, hsS, hlS, hsneS, hcardS, _⟩ := rt_range_bounds s hrcS hrS
  have hstNe : stVal.val ≠ 0 := by rw [hstEq]; exact Int.mul_ne_zero hsneA hsneS
  have h1v : (int 1).val = 1 := by decide
  by_cases hemp : rangeIsEmpty s = true
  · have hcz : rangeCardinality s = 0 := (ctor7_empty_iff s).mp hemp
    obtain ⟨stopVal, hstopRun, hstopEq⟩ := sl_empty_stop_ok hZ hOne hLt startVal stVal hstartLo hstartHi
    obtain ⟨raw, hmake, _, _, hrcRaw, hnorm⟩ := RegistryProofsTopic3.makeStep_spec startVal stVal stopVal hstNe
    refine ⟨stopVal, raw, fun _ => hstopRun, fun h => Bool.noConfusion (hemp.symm.trans h),
      hmake, hrcRaw, ?_, fun n hn => by omega⟩
    rw [hnorm.2.2.1, hcz]
    unfold ProgressionCount
    rw [hstopEq]
    split <;> rw [if_neg (by omega)]
  · have hne : rangeIsEmpty s = false := by cases h : rangeIsEmpty s; rfl; exact False.elim (hemp h)
    have hposS : 0 < rangeCardinality s := by
      cases hc : rangeCardinality s with
      | zero => exact False.elim (hemp ((ctor7_empty_iff s).mpr hc))
      | succ _ => exact Nat.succ_pos _
    have ⟨hf1, hf2, hl1, hl2⟩ := sl_addr_bounds axis s hrcA hrA hrcS hposS haddr
    have hlastS := ctor7_nonempty_last s hrcS hposS
    have hstartB := sl_point_in_bounds axis hrcA hrA (rangeFirst s).val hf1 hf2
    have hlastB := sl_point_in_bounds axis hrcA hrA (rangeLast s).val hl1 hl2
    have hprodEq : ((rangeCardinality s - 1 : Nat) : Int) * stVal.val =
        ((rangeFirst axis).val + ((rangeLast s).val - 1) * (rangeStep axis).val) - startVal.val := by
      rw [hstartEq, hstEq, hlastS]
      have h1 : (((rangeFirst s).val + ((rangeCardinality s - 1 : Nat) : Int) * (rangeStep s).val) - 1) *
          (rangeStep axis).val - ((rangeFirst s).val - 1) * (rangeStep axis).val =
          (((rangeCardinality s - 1 : Nat) : Int) * (rangeStep s).val) * (rangeStep axis).val := by
        rw [← Int.sub_mul]
        congr 1; omega
      have h2 : ((rangeCardinality s - 1 : Nat) : Int) * ((rangeStep axis).val * (rangeStep s).val) =
          (((rangeCardinality s - 1 : Nat) : Int) * (rangeStep s).val) * (rangeStep axis).val := by
        rw [Int.mul_comm (rangeStep axis).val (rangeStep s).val, Int.mul_assoc]
      omega
    have hlm1 : (lenVal - int 1).val = ((rangeCardinality s - 1 : Nat) : Int) := by
      rw [rt_hsub_val lenVal (int 1) (by rw [hlenEq, h1v]; omega) (by rw [hlenEq, h1v]; omega), hlenEq, h1v]
      omega
    have hmulV : ((lenVal - int 1) * stVal).val =
        ((rangeCardinality s - 1 : Nat) : Int) * stVal.val := by
      rw [rt_hmul_val (lenVal - int 1) stVal (by rw [hlm1]; omega) (by rw [hlm1]; omega), hlm1]
    have hstopV : (startVal + (lenVal - int 1) * stVal).val =
        startVal.val + ((rangeCardinality s - 1 : Nat) : Int) * stVal.val := by
      rw [rt_hadd_val startVal _ (by rw [hmulV]; omega) (by rw [hmulV]; omega), hmulV]
    let stopVal := startVal + (lenVal - int 1) * stVal
    obtain ⟨raw, hmake, _, _, hrcRaw, hnorm⟩ := RegistryProofsTopic3.makeStep_spec startVal stVal stopVal hstNe
    refine ⟨stopVal, raw, fun h => False.elim (hemp h), fun _ => rfl, hmake, hrcRaw, ?_, ?_⟩
    · rw [hnorm.2.2.1]
      unfold ProgressionCount
      have hdiff : stopVal.val - startVal.val = ((rangeCardinality s - 1 : Nat) : Int) * stVal.val := by
        rw [hstopV]; omega
      have hnn : 0 ≤ ((rangeCardinality s - 1 : Nat) : Int) := Int.natCast_nonneg _
      have hcond : (0 < stVal.val ∧ startVal.val ≤ stopVal.val) ∨ (stVal.val < 0 ∧ stopVal.val ≤ startVal.val) := by
        by_cases hsp : 0 < stVal.val
        · left; have := Int.mul_nonneg hnn (Int.le_of_lt hsp); omega
        · right
          have := Int.mul_nonneg hnn (by omega : 0 ≤ -stVal.val)
          rw [Int.mul_neg] at this; omega
      rw [if_pos hcond, hdiff, Int.natAbs_mul, Int.natAbs_natCast,
        Nat.mul_div_cancel _ (Int.natAbs_pos.mpr hstNe)]
      omega
    · intro n hn
      have hidxB := sl_index_between s hrcS n hn
      have hptB := sl_point_in_bounds axis hrcA hrA
        ((rangeFirst s).val + (n : Int) * (rangeStep s).val) (by omega) (by omega)
      rw [rt_lineSignedResidue_eq _ (by omega) (by omega), hnorm.1, hnorm.2.1, hstartEq, hstEq]
      have halg : ((rangeFirst s).val + (n : Int) * (rangeStep s).val - 1) * (rangeStep axis).val =
          ((rangeFirst s).val - 1) * (rangeStep axis).val +
          (n : Int) * ((rangeStep axis).val * (rangeStep s).val) := by
        have h1 : (rangeFirst s).val + (n : Int) * (rangeStep s).val - 1 =
            ((rangeFirst s).val - 1) + (n : Int) * (rangeStep s).val := by omega
        rw [h1, Int.add_mul, Int.mul_assoc, Int.mul_comm (rangeStep s).val (rangeStep axis).val]
      rw [halg]
      omega

private theorem rt_liftCore_convert_i64 (x : I64) :
    liftCore (JuliaLean.base.int.convert .i64 x) = .ok x := by
  unfold liftCore JuliaLean.base.int.convert JInt.convert
  rw [dif_pos x.property]; rfl

private theorem rt_except_bind_ok {ε α : Type} (x : Except ε α) :
    Except.bind x Except.ok = x := by
  cases x <;> rfl

private theorem sl_slice_unit_by_unit (r : JuliaLean.base.range.UnitRange I64) (s : OrdinalRange64)
    (hunitS : match s with | .stepped _ => False | _ => True)
    (hrcA : RangeConstructible (.unit r)) (hrA : ReasonableOrdinalRange (.unit r))
    (hrcS : RangeConstructible s) (hrS : ReasonableOrdinalRange s)
    (haddr : SliceAxisAddress (.unit r) (.ordinal s)) :
    ∃ out : OrdinalRange64,
      sliceAxis (.unit r) (.ordinal s) = .ok (.ordinal out) ∧
      RangeConstructible out ∧ SliceAxisGeometry (.unit r) (.ordinal s) out := by
  have h1v : (int 1).val = 1 := by decide
  have hsub10 : JuliaLean.base.int.sub (int 1) (int 0) = int 1 := by decide
  have ⟨hfA, hsA, hlA, _, _, _⟩ := rt_range_bounds (.unit r) hrcA hrA
  have ⟨hfS, hsS, hlS, _, _, _⟩ := rt_range_bounds s hrcS hrS
  dsimp only [rangeFirst, rangeStep] at hfA hsA
  obtain ⟨countS, hlenS, hmcS⟩ := scalar7_range_count s hrcS
  have ⟨hcntValS, hcntNnS, hcntLeS⟩ := rt_machineAxisCount_exact s countS hrcS hrS hmcS
  obtain ⟨countA, hlenA, _⟩ := scalar7_range_count (.unit r) hrcA
  have hfiA : regionRangeFirstindex (.unit r) = .ok (int 1) := scalar7_firstindex_eq (.unit r) countA hlenA
  let startVal := r.start + rangeFirst s - int 1
  have hstartEq : startVal.val = r.start.val + (rangeFirst s).val - 1 := by
    have ha : (r.start + rangeFirst s).val = r.start.val + (rangeFirst s).val :=
      rt_hadd_val r.start (rangeFirst s) (by omega) (by omega)
    rw [rt_hsub_val _ (int 1) (by rw [ha, h1v]; omega) (by rw [ha, h1v]; omega), ha, h1v]
  have hrun : ∃ (stopVal : I64),
      (rangeIsEmpty s = true →
        @JuliaLean.base.range._empty_stop I64 I64 I64 ⟨int 0⟩ ⟨JuliaLean.base.int.ltSame⟩
          ⟨int 1⟩ _ _ ⟨JuliaLean.base.int.ltSame⟩ ⟨JuliaLean.base.int.ltSame⟩
          ⟨fun x => toString x.val⟩ startVal (int 1) = .ok stopVal) ∧
      (rangeIsEmpty s = false → JuliaLean.base.int.addWrap startVal (countS - int 1) = stopVal) ∧
      stopVal.val = if rangeIsEmpty s then startVal.val - 1
        else startVal.val + (countS.val - 1) := by
    by_cases hemp : rangeIsEmpty s = true
    · obtain ⟨sv, hsr, hse⟩ := sl_empty_stop_ok (instZ := ⟨int 0⟩) (instLt := ⟨JuliaLean.base.int.ltSame⟩)
        (instOne := ⟨int 1⟩) (instPrint := ⟨fun x => toString x.val⟩)
        rfl rfl scalar7_ltSame startVal (int 1) (by rw [hstartEq]; omega) (by rw [hstartEq]; omega)
      rw [h1v] at hse
      simp only [show (0 : Int) < 1 by decide, ↓reduceIte] at hse
      exact ⟨sv, fun _ => hsr, fun h => Bool.noConfusion (hemp.symm.trans h),
        by rw [hemp]; exact hse⟩
    · have hne : rangeIsEmpty s = false := by cases h : rangeIsEmpty s; rfl; exact False.elim (hemp h)
      have hsubV : (countS - int 1).val = countS.val - 1 := by
        rw [rt_hsub_val _ _ (by rw [h1v]; omega) (by rw [h1v]; omega), h1v]
      have haddV : (JuliaLean.base.int.addWrap startVal (countS - int 1)).val =
          startVal.val + (countS.val - 1) := by
        change (JuliaLean.base.int.add startVal (countS - int 1)).val = _
        rw [rt_add_val _ _ (by rw [hstartEq, hsubV]; omega) (by rw [hstartEq, hsubV]; omega), hsubV]
      exact ⟨JuliaLean.base.int.addWrap startVal (countS - int 1),
        fun h => False.elim (hemp h), fun _ => rfl, by rw [hne]; exact haddV⟩
  obtain ⟨stopVal, hstopEmp, hstopNe, hstopEq⟩ := hrun
  obtain ⟨raw, hmake, _, hrcRaw, hnorm⟩ := RegistryProofsTopic3.makeUnit_spec startVal stopVal
  have hstepS1 : (rangeStep s).val = 1 := by
    cases s with
    | oneTo _ => exact h1v
    | unit _ => exact h1v
    | stepped _ => exact False.elim hunitS
  have hslice_eq : sliceAxis (.unit r) (.ordinal s) = SliceDependencies.sliceUnitUnit (.unit r) s := by
    cases s with
    | oneTo _ => rfl
    | unit _ => rfl
    | stepped _ => exact False.elim hunitS
  refine ⟨.unit raw, ?_, hrcRaw, ?_, ?_, ?_⟩
  · rw [hslice_eq]
    unfold SliceDependencies.sliceUnitUnit
      JuliaLean.base.range.getindex_AbstractUnitRange_AbstractUnitRange
    dsimp only [JuliaLean.base.range.JCheckbounds.checkbounds,
      JuliaLean.base.range.JType.isBool, JuliaLean.base.range.JFirst.first,
      JuliaLean.base.range.JFirstindex.firstindex, JuliaLean.base.range.JStep.step,
      JuliaLean.base.range.JLength.length, JuliaLean.base.range.JIsempty.isempty,
      JuliaLean.base.range.JEmptyStop.emptyStop, JuliaLean.base.range.JConvert.convert,
      JuliaLean.base.range.JOneunit.oneunit, JuliaLean.base.range.JRangeWrappingAdd.rangeWrappingAdd,
      JuliaLean.base.range._range_wrapping_add_BitInteger,
      JuliaLean.base.range.JWrappingAdd.wrappingAdd,
      JuliaLean.base.range.JRangeStartStopKw.range,
      JuliaLean.base.range.range_start_stop, JuliaLean.base.range.JColon2.colon,
      JuliaLean.base.range.oftype, rangeUnit,
      Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Sum.elim]
    have hstepA : rangeStep (.unit r) = int 1 := hsub10
    have hfirstA : rangeFirst (.unit r) = r.start := rfl
    rw [hfirstA, hfiA, hlenS, hstepA]
    simp only [Bool.false_eq_true, ↓reduceDIte, rt_liftCore_convert_i64,
      bind, Except.bind, pure, Except.pure]
    dsimp only [startVal] at hstopEmp hstopNe hmake
    by_cases hemp : rangeIsEmpty s = true
    · simp only [hemp, ↓reduceIte, hstopEmp hemp, bind, Except.bind, rt_liftCore_convert_i64,
        hmake, pure, Except.pure, Except.map, Sum.elim, id]
    · have hne : rangeIsEmpty s = false := by cases h : rangeIsEmpty s; rfl; exact False.elim (hemp h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hstopNe hne, bind, Except.bind,
        rt_liftCore_convert_i64, hmake, pure, Except.pure, Except.map, Sum.elim, id]
  · cases s with
    | oneTo _ => trivial
    | unit _ => trivial
    | stepped _ => exact False.elim hunitS
  · rw [hnorm.2.2.1]
    unfold ProgressionCount
    by_cases hemp : rangeIsEmpty s = true
    · have hcz := (ctor7_empty_iff s).mp hemp
      rw [hstopEq, hemp]
      simp only [↓reduceIte]
      have hno : ¬ (0 < (1 : Int) ∧ startVal.val ≤ startVal.val - 1 ∨
          (1 : Int) < 0 ∧ startVal.val - 1 ≤ startVal.val) := by omega
      simp only [hno, ↓reduceIte, hcz]
    · have hne : rangeIsEmpty s = false := by cases h : rangeIsEmpty s; rfl; exact False.elim (hemp h)
      have hposS : 0 < rangeCardinality s := by
        cases hc : rangeCardinality s with
        | zero => exact False.elim (hemp ((ctor7_empty_iff s).mpr hc))
        | succ _ => exact Nat.succ_pos _
      rw [hstopEq, hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hyes : (0 < (1 : Int) ∧ startVal.val ≤ startVal.val + (countS.val - 1)) ∨
          ((1 : Int) < 0 ∧ startVal.val + (countS.val - 1) ≤ startVal.val) :=
        Or.inl ⟨by decide, by omega⟩
      simp only [hyes, ↓reduceIte, Int.natAbs_one, Nat.div_one]
      omega
  · intro n hn
    rw [hnorm.1, hnorm.2.1, hstartEq]
    change r.start.val + (rangeFirst s).val - 1 + (n : Int) * 1 =
      lineSignedResidue (r.start.val +
        ((rangeFirst s).val + (n : Int) * (rangeStep s).val - 1) * (int 1).val)
    rw [h1v, hstepS1, Int.mul_one, Int.mul_one,
      rt_lineSignedResidue_eq _ (by omega) (by omega)]
    omega

private theorem sl_sliceAxis_spec (axis : OrdinalRange64) (sel : SliceIndex64)
    (hrcA : RangeConstructible axis) (hrA : ReasonableOrdinalRange axis)
    (hrcS : match sel with | .colon => True | .ordinal r => RangeConstructible r)
    (hrS : ReasonableSliceIndex sel)
    (haddr : SliceAxisAddress axis sel) :
    ∃ out : OrdinalRange64,
      sliceAxis axis sel = .ok (.ordinal out) ∧
      RangeConstructible out ∧ SliceAxisGeometry axis sel out := by
  have h1v : (int 1).val = 1 := by decide
  have h0v : (int 0).val = 0 := by decide
  cases sel with
  | colon =>
    refine ⟨axis, rfl, hrcA, ?_, fun _ => rfl⟩
    cases axis <;> trivial
  | ordinal s =>
    have ⟨hfA, hsA, hlA, hsneA, hcardA, hnnA⟩ := rt_range_bounds axis hrcA hrA
    have ⟨hfS, hsS, hlS, hsneS, hcardS, hnnS⟩ := rt_range_bounds s hrcS hrS
    obtain ⟨countS, hlenS, hmcS⟩ := scalar7_range_count s hrcS
    have ⟨hcntValS, hcntNnS, hcntLeS⟩ := rt_machineAxisCount_exact s countS hrcS hrS hmcS
    obtain ⟨countA, hlenA, _⟩ := scalar7_range_count axis hrcA
    have hfiA : regionRangeFirstindex axis = .ok (int 1) := scalar7_firstindex_eq axis countA hlenA
    cases axis with
    | stepped r =>
      dsimp only [rangeFirst, rangeStep] at hfA hsA
      have hstartM : -5000000000000000000 ≤ ((rangeFirst s).val - 1) * r.step.val ∧
          ((rangeFirst s).val - 1) * r.step.val ≤ 5000000000000000000 := by
        have hna : (((rangeFirst s).val - 1) * r.step.val).natAbs ≤ (2 ^ 31 + 1) * 2 ^ 31 := by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) hsA
        omega
      have hfsSub : (rangeFirst s - int 1).val = (rangeFirst s).val - 1 := by
        rw [rt_hsub_val _ _ (by rw [h1v]; omega) (by rw [h1v]; omega), h1v]
      have hfsMul : ((rangeFirst s - int 1) * r.step).val = ((rangeFirst s).val - 1) * r.step.val := by
        rw [rt_hmul_val _ _ (by rw [hfsSub]; omega) (by rw [hfsSub]; omega), hfsSub]
      let startVal := r.start + (rangeFirst s - int 1) * r.step
      have hstartVal : startVal.val = r.start.val + ((rangeFirst s).val - 1) * r.step.val := by
        rw [rt_hadd_val _ _ (by rw [hfsMul]; omega) (by rw [hfsMul]; omega), hfsMul]
      let stVal := r.step * rangeStep s
      have hstMulB := rt_reasonable_mul_bound hsA hsS
      dsimp only [JuliaLean.base.range.step_StepRange] at hstMulB
      have hstVal : stVal.val = r.step.val * (rangeStep s).val :=
        rt_hmul_val _ _ (by omega) (by omega)
      have hres : ∀ {instZ instLt instOne instPrint}
          (hZ : instZ.zero = int 0) (hOne : instOne.oneunit = int 1)
          (hLt : ∀ a b : I64, instLt.lt a b = decide (a.val < b.val)),
          ∃ (stopVal : I64) (raw : JuliaLean.base.range.StepRange I64 I64),
            (rangeIsEmpty s = true →
              @JuliaLean.base.range._empty_stop I64 I64 I64 instZ instLt instOne _ _ instLt instLt instPrint startVal stVal = .ok stopVal) ∧
            (rangeIsEmpty s = false → startVal + (countS - int 1) * stVal = stopVal) ∧
            makeStep startVal stVal stopVal = .ok raw ∧
            RangeConstructible (.stepped raw) ∧
            rangeCardinality (.stepped raw) = rangeCardinality s ∧
            ∀ n : Nat, n < rangeCardinality s →
              (rangeFirst (.stepped raw)).val + (n : Int) * (rangeStep (.stepped raw)).val =
                lineSignedResidue ((rangeFirst (.stepped r)).val +
                  ((rangeFirst s).val + (n : Int) * (rangeStep s).val - 1) * (rangeStep (.stepped r)).val) :=
        fun hZ hOne hLt =>
          sl_slice_common_step hZ hOne hLt (.stepped r) s hrcA hrA hrcS hrS haddr
            startVal stVal countS hstartVal hstVal hcntValS (by omega) (by omega)
      -- Instantiate using SliceDependencies' exact instances by unfolding the goal first
      suffices ∃ raw : JuliaLean.base.range.StepRange I64 I64,
          sliceAxis (.stepped r) (.ordinal s) = .ok (.ordinal (.stepped raw)) ∧
          RangeConstructible (.stepped raw) ∧ SliceAxisGeometry (.stepped r) (.ordinal s) (.stepped raw) by
        obtain ⟨raw, h1, h2, h3⟩ := this; exact ⟨.stepped raw, h1, h2, h3⟩
      unfold sliceAxis SliceDependencies.sliceStepRange
        JuliaLean.base.range.getindex_StepRange_AbstractRange
      dsimp only [JuliaLean.base.range.JCheckbounds.checkbounds,
        JuliaLean.base.range.JType.isBool, JuliaLean.base.range.JFirst.first,
        JuliaLean.base.range.JFirstindex.firstindex, JuliaLean.base.range.JStep.step,
        JuliaLean.base.range.JLength.length, JuliaLean.base.range.JIsempty.isempty,
        JuliaLean.base.range.JEmptyStop.emptyStop, JuliaLean.base.range.JConvert.convert,
        JuliaLean.base.range.JOneunit.oneunit, JuliaLean.base.range.JRangeStartStopKw.range,
        JuliaLean.base.range.range_start_step_stop, JuliaLean.base.range.JColon3.colon,
        JuliaLean.base.range.oftype, rangeStepped,
        Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Sum.elim]
      rw [hfiA, hlenS]
      simp only [Bool.false_eq_true, ↓reduceDIte, rt_liftCore_convert_i64, rt_except_bind_ok,
        bind, Except.bind, pure, Except.pure]
      obtain ⟨stopVal, raw, hstopEmp, hstopNe, hmake, hrcRaw, hcardRaw, hptsRaw⟩ :=
        hres (instZ := ⟨int 0⟩) (instLt := ⟨JuliaLean.base.int.ltSame⟩)
          (instOne := ⟨int 1⟩) (instPrint := ⟨fun x => toString x.val⟩)
          rfl rfl scalar7_ltSame
      refine ⟨raw, ?_, hrcRaw, trivial, hcardRaw, hptsRaw⟩
      dsimp only [startVal, stVal] at hstopEmp hstopNe hmake
      by_cases hemp : rangeIsEmpty s = true
      · rw [if_pos hemp, hstopEmp hemp]
        simp only [bind, Except.bind, rt_liftCore_convert_i64, hmake, pure, Except.pure, Except.map, Sum.elim, id]
      · have hne : rangeIsEmpty s = false := by cases h : rangeIsEmpty s; rfl; exact False.elim (hemp h)
        rw [if_neg hemp, hstopNe hne]
        simp only [bind, Except.bind, rt_liftCore_convert_i64, hmake, pure, Except.pure, Except.map, Sum.elim, id]
    | oneTo r =>
      cases s with
      | oneTo u =>
        have hmo : makeOneTo u.stop = .ok u := by
          unfold makeOneTo JuliaLean.base.range.OneTo_T_stop
          dsimp only [JuliaLean.base.range.JType.isBool, JuliaLean.base.range.JZero.zero,
            JuliaLean.base.range.JMax.max, bind, Except.bind, pure, Except.pure]
          simp only [Bool.false_eq_true, ↓reduceIte, scalar7_ltSame, h0v]
          cases u with
          | mk stop =>
            dsimp only at hnnS ⊢
            by_cases h0 : 0 < stop.val
            · simp only [h0, decide_true, ↓reduceIte]
            · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hsz : stop = int 0 := Subtype.ext (by rw [h0v]; omega)
              rw [hsz]
        refine ⟨.oneTo u, ?_, trivial, trivial, rfl, ?_⟩
        · unfold sliceAxis SliceDependencies.sliceOneTo JuliaLean.base.range.getindex_OneTo_OneTo
          dsimp only [JuliaLean.base.range.JCheckbounds.checkbounds,
            JuliaLean.base.range.JCtor.ctor, JuliaLean.base.range.JOneTo1.oneTo,
            Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
          rw [rt_liftCore_convert_i64]
          dsimp only [bind, Except.bind]
          rw [hmo]
        · intro n hn
          have hcardU := mix7_oneTo_cardinality u.stop hnnS
          have h1f : (rangeFirst (.oneTo u)).val = 1 := h1v
          have h1s : (rangeStep (.oneTo u)).val = 1 := h1v
          have h1r : (rangeFirst (.oneTo r)).val = 1 := h1v
          have h1rs : (rangeStep (.oneTo r)).val = 1 := h1v
          rw [h1f, h1s, h1r, h1rs, Int.mul_one, Int.mul_one]
          rw [rt_lineSignedResidue_eq _ (by omega) (by omega)]
          omega
      | stepped u =>
        dsimp only [rangeFirst, rangeStep] at hfS hsS
        have hfsSub : (int 1 + u.start - int 1).val = u.start.val := by
          have ha : (int 1 + u.start).val = 1 + u.start.val := by
            rw [rt_hadd_val (int 1) u.start (by rw [h1v]; omega) (by rw [h1v]; omega), h1v]
          rw [rt_hsub_val _ (int 1) (by rw [ha, h1v]; omega) (by rw [ha, h1v]; omega), ha, h1v]; omega
        let startVal := int 1 + u.start - int 1
        have hstartEq : startVal.val = (rangeFirst (.oneTo r)).val +
            ((rangeFirst (.stepped u)).val - 1) * (rangeStep (.oneTo r)).val := by
          rw [hfsSub]; change u.start.val = (int 1).val + (u.start.val - 1) * (int 1).val
          rw [h1v]; omega
        have hstEq : u.step.val = (rangeStep (.oneTo r)).val * (rangeStep (.stepped u)).val := by
          change u.step.val = (int 1).val * u.step.val; rw [h1v]; omega
        obtain ⟨stopVal, raw, hstopEmp, hstopNe, hmake, hrcRaw, hcardRaw, hptsRaw⟩ :=
          sl_slice_common_step (instZ := ⟨int 0⟩) (instLt := ⟨JuliaLean.base.int.ltSame⟩)
            (instOne := ⟨int 1⟩) (instPrint := ⟨fun x => toString x.val⟩)
            rfl rfl scalar7_ltSame (.oneTo r) (.stepped u) hrcA hrA hrcS hrS haddr
            startVal u.step countS hstartEq hstEq hcntValS (by rw [hfsSub]; omega) (by rw [hfsSub]; omega)
        refine ⟨.stepped raw, ?_, hrcRaw, trivial, hcardRaw, hptsRaw⟩
        unfold sliceAxis SliceDependencies.sliceUnitStep
          JuliaLean.base.range.getindex_AbstractUnitRange_StepRange
        dsimp only [JuliaLean.base.range.JCheckbounds.checkbounds,
          JuliaLean.base.range.JType.isBool, JuliaLean.base.range.JFirst.first,
          JuliaLean.base.range.JFirstindex.firstindex, JuliaLean.base.range.JStep.step,
          JuliaLean.base.range.JLength.length, JuliaLean.base.range.JIsempty.isempty,
          JuliaLean.base.range.JEmptyStop.emptyStop, JuliaLean.base.range.JConvert.convert,
          JuliaLean.base.range.JOneunit.oneunit, JuliaLean.base.range.JRangeStartStopKw.range,
          JuliaLean.base.range.range_start_step_stop, JuliaLean.base.range.JColon3.colon,
          JuliaLean.base.range.oftype, rangeStepped, rangeFirst, JuliaLean.base.range.first_OneTo,
          Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Sum.elim]
        rw [hfiA, hlenS]
        simp only [Bool.false_eq_true, ↓reduceDIte, rt_liftCore_convert_i64,
          bind, Except.bind, pure, Except.pure]
        dsimp only [startVal] at hstopEmp hstopNe hmake
        by_cases hemp : rangeIsEmpty (.stepped u) = true
        · simp only [hemp, ↓reduceIte, hstopEmp hemp, bind, Except.bind, rt_liftCore_convert_i64,
            hmake, pure, Except.pure, Except.map, Sum.elim, id]
        · have hne : rangeIsEmpty (.stepped u) = false := by cases h : rangeIsEmpty (.stepped u); rfl; exact False.elim (hemp h)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hstopNe hne, bind, Except.bind,
            rt_liftCore_convert_i64, hmake, pure, Except.pure, Except.map, Sum.elim, id]
      | unit u =>
        dsimp only [rangeFirst, rangeStep] at hfS hsS
        have hsub10 : JuliaLean.base.int.sub (int 1) (int 0) = int 1 := by decide
        let startVal := int 1 + u.start - int 1
        have hstartEq : startVal.val = u.start.val := by
          have ha : (int 1 + u.start).val = 1 + u.start.val := by
            rw [rt_hadd_val (int 1) u.start (by rw [h1v]; omega) (by rw [h1v]; omega), h1v]
          rw [rt_hsub_val _ (int 1) (by rw [ha, h1v]; omega) (by rw [ha, h1v]; omega), ha, h1v]; omega
        have hrun : ∃ (stopVal : I64),
            (rangeIsEmpty (.unit u) = true →
              @JuliaLean.base.range._empty_stop I64 I64 I64 ⟨int 0⟩ ⟨JuliaLean.base.int.ltSame⟩
                ⟨int 1⟩ _ _ ⟨JuliaLean.base.int.ltSame⟩ ⟨JuliaLean.base.int.ltSame⟩
                ⟨fun x => toString x.val⟩ startVal (int 1) = .ok stopVal) ∧
            (rangeIsEmpty (.unit u) = false → JuliaLean.base.int.addWrap startVal (countS - int 1) = stopVal) ∧
            stopVal.val = if rangeIsEmpty (.unit u) then startVal.val - 1
              else startVal.val + (countS.val - 1) := by
          by_cases hemp : rangeIsEmpty (.unit u) = true
          · obtain ⟨sv, hsr, hse⟩ := sl_empty_stop_ok (instZ := ⟨int 0⟩) (instLt := ⟨JuliaLean.base.int.ltSame⟩)
              (instOne := ⟨int 1⟩) (instPrint := ⟨fun x => toString x.val⟩)
              rfl rfl scalar7_ltSame startVal (int 1) (by rw [hstartEq]; omega) (by rw [hstartEq]; omega)
            rw [h1v] at hse
            simp only [show (0 : Int) < 1 by decide, ↓reduceIte] at hse
            exact ⟨sv, fun _ => hsr, fun h => Bool.noConfusion (hemp.symm.trans h),
              by rw [hemp]; exact hse⟩
          · have hne : rangeIsEmpty (.unit u) = false := by cases h : rangeIsEmpty (.unit u); rfl; exact False.elim (hemp h)
            have hsubV : (countS - int 1).val = countS.val - 1 := by
              rw [rt_hsub_val _ _ (by rw [h1v]; omega) (by rw [h1v]; omega), h1v]
            have haddV : (JuliaLean.base.int.addWrap startVal (countS - int 1)).val =
                startVal.val + (countS.val - 1) := by
              change (JuliaLean.base.int.add startVal (countS - int 1)).val = _
              rw [rt_add_val _ _ (by rw [hstartEq, hsubV]; omega) (by rw [hstartEq, hsubV]; omega), hsubV]
            exact ⟨JuliaLean.base.int.addWrap startVal (countS - int 1),
              fun h => False.elim (hemp h), fun _ => rfl, by rw [hne]; exact haddV⟩
        obtain ⟨stopVal, hstopEmp, hstopNe, hstopEq⟩ := hrun
        obtain ⟨raw, hmake, _, hrcRaw, hnorm⟩ := RegistryProofsTopic3.makeUnit_spec startVal stopVal
        refine ⟨.unit raw, ?_, hrcRaw, trivial, ?_, ?_⟩
        · unfold sliceAxis SliceDependencies.sliceUnitUnit
            JuliaLean.base.range.getindex_AbstractUnitRange_AbstractUnitRange
          dsimp only [JuliaLean.base.range.JCheckbounds.checkbounds,
            JuliaLean.base.range.JType.isBool, JuliaLean.base.range.JFirst.first,
            JuliaLean.base.range.JFirstindex.firstindex, JuliaLean.base.range.JStep.step,
            JuliaLean.base.range.JLength.length, JuliaLean.base.range.JIsempty.isempty,
            JuliaLean.base.range.JEmptyStop.emptyStop, JuliaLean.base.range.JConvert.convert,
            JuliaLean.base.range.JOneunit.oneunit, JuliaLean.base.range.JRangeWrappingAdd.rangeWrappingAdd,
            JuliaLean.base.range._range_wrapping_add_BitInteger,
            JuliaLean.base.range.JWrappingAdd.wrappingAdd,
            JuliaLean.base.range.JRangeStartStopKw.range,
            JuliaLean.base.range.range_start_stop, JuliaLean.base.range.JColon2.colon,
            JuliaLean.base.range.oftype, rangeUnit, rangeFirst, JuliaLean.base.range.first_OneTo, rangeStep,
            Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Sum.elim]
          rw [hfiA, hlenS]
          simp only [Bool.false_eq_true, ↓reduceDIte, rt_liftCore_convert_i64, hsub10,
            bind, Except.bind, pure, Except.pure]
          dsimp only [startVal] at hstopEmp hstopNe hmake
          by_cases hemp : rangeIsEmpty (.unit u) = true
          · simp only [hemp, ↓reduceIte, hstopEmp hemp, bind, Except.bind, rt_liftCore_convert_i64,
              hmake, pure, Except.pure, Except.map, Sum.elim, id]
          · have hne : rangeIsEmpty (.unit u) = false := by cases h : rangeIsEmpty (.unit u); rfl; exact False.elim (hemp h)
            simp only [hne, Bool.false_eq_true, ↓reduceIte, hstopNe hne, bind, Except.bind,
              rt_liftCore_convert_i64, hmake, pure, Except.pure, Except.map, Sum.elim, id]
        · rw [hnorm.2.2.1]
          unfold ProgressionCount
          by_cases hemp : rangeIsEmpty (.unit u) = true
          · have hcz := (ctor7_empty_iff (.unit u)).mp hemp
            rw [hstopEq, hemp]
            simp only [↓reduceIte]
            have hno : ¬ (0 < (1 : Int) ∧ startVal.val ≤ startVal.val - 1 ∨
                (1 : Int) < 0 ∧ startVal.val - 1 ≤ startVal.val) := by omega
            simp only [hno, ↓reduceIte, hcz]
          · have hne : rangeIsEmpty (.unit u) = false := by cases h : rangeIsEmpty (.unit u); rfl; exact False.elim (hemp h)
            have hposS : 0 < rangeCardinality (.unit u) := by
              cases hc : rangeCardinality (.unit u) with
              | zero => exact False.elim (hemp ((ctor7_empty_iff (.unit u)).mpr hc))
              | succ _ => exact Nat.succ_pos _
            rw [hstopEq, hne]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hyes : (0 < (1 : Int) ∧ startVal.val ≤ startVal.val + (countS.val - 1)) ∨
                ((1 : Int) < 0 ∧ startVal.val + (countS.val - 1) ≤ startVal.val) :=
              Or.inl ⟨by decide, by omega⟩
            simp only [hyes, ↓reduceIte, Int.natAbs_one, Nat.div_one]
            omega
        · intro n hn
          rw [hnorm.1, hnorm.2.1, hstartEq]
          change u.start.val + (n : Int) * 1 =
            lineSignedResidue ((int 1).val + (u.start.val + (n : Int) * (int 1).val - 1) * (int 1).val)
          rw [h1v, rt_lineSignedResidue_eq _ (by omega) (by omega)]
          omega
    | unit r =>
      dsimp only [rangeFirst, rangeStep] at hfA hsA
      cases s with
      | stepped u =>
        dsimp only [rangeFirst, rangeStep] at hfS hsS
        let startVal := r.start + u.start - int 1
        have hstartVal : startVal.val = r.start.val + u.start.val - 1 := by
          have ha : (r.start + u.start).val = r.start.val + u.start.val :=
            rt_hadd_val r.start u.start (by omega) (by omega)
          rw [rt_hsub_val _ (int 1) (by rw [ha, h1v]; omega) (by rw [ha, h1v]; omega), ha, h1v]
        have hstartEq : startVal.val = (rangeFirst (.unit r)).val +
            ((rangeFirst (.stepped u)).val - 1) * (rangeStep (.unit r)).val := by
          change startVal.val = r.start.val + (u.start.val - 1) * (int 1).val
          rw [hstartVal, h1v]; omega
        have hstEq : u.step.val = (rangeStep (.unit r)).val * (rangeStep (.stepped u)).val := by
          change u.step.val = (int 1).val * u.step.val; rw [h1v]; omega
        obtain ⟨stopVal, raw, hstopEmp, hstopNe, hmake, hrcRaw, hcardRaw, hptsRaw⟩ :=
          sl_slice_common_step (instZ := ⟨int 0⟩) (instLt := ⟨JuliaLean.base.int.ltSame⟩)
            (instOne := ⟨int 1⟩) (instPrint := ⟨fun x => toString x.val⟩)
            rfl rfl scalar7_ltSame (.unit r) (.stepped u) hrcA hrA hrcS hrS haddr
            startVal u.step countS hstartEq hstEq hcntValS (by rw [hstartVal]; omega) (by rw [hstartVal]; omega)
        refine ⟨.stepped raw, ?_, hrcRaw, trivial, hcardRaw, hptsRaw⟩
        unfold sliceAxis SliceDependencies.sliceUnitStep
          JuliaLean.base.range.getindex_AbstractUnitRange_StepRange
        dsimp only [JuliaLean.base.range.JCheckbounds.checkbounds,
          JuliaLean.base.range.JType.isBool, JuliaLean.base.range.JFirst.first,
          JuliaLean.base.range.JFirstindex.firstindex, JuliaLean.base.range.JStep.step,
          JuliaLean.base.range.JLength.length, JuliaLean.base.range.JIsempty.isempty,
          JuliaLean.base.range.JEmptyStop.emptyStop, JuliaLean.base.range.JConvert.convert,
          JuliaLean.base.range.JOneunit.oneunit, JuliaLean.base.range.JRangeStartStopKw.range,
          JuliaLean.base.range.range_start_step_stop, JuliaLean.base.range.JColon3.colon,
          JuliaLean.base.range.oftype, rangeStepped, rangeFirst,
          Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Sum.elim]
        rw [hfiA, hlenS]
        simp only [Bool.false_eq_true, ↓reduceDIte, rt_liftCore_convert_i64,
          bind, Except.bind, pure, Except.pure]
        dsimp only [startVal] at hstopEmp hstopNe hmake
        by_cases hemp : rangeIsEmpty (.stepped u) = true
        · simp only [hemp, ↓reduceIte, hstopEmp hemp, bind, Except.bind, rt_liftCore_convert_i64,
            hmake, pure, Except.pure, Except.map, Sum.elim, id]
        · have hne : rangeIsEmpty (.stepped u) = false := by cases h : rangeIsEmpty (.stepped u); rfl; exact False.elim (hemp h)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hstopNe hne, bind, Except.bind,
            rt_liftCore_convert_i64, hmake, pure, Except.pure, Except.map, Sum.elim, id]
      | oneTo u =>
        exact sl_slice_unit_by_unit r (.oneTo u) trivial hrcA hrA hrcS hrS haddr
      | unit u =>
        exact sl_slice_unit_by_unit r (.unit u) trivial hrcA hrA hrcS hrS haddr

private theorem sl_mapM_slice :
    ∀ (ranges : Region64) (selectors : List SliceIndex64),
      ranges.length = selectors.length →
      (∀ r ∈ ranges, RangeConstructible r) → (∀ r ∈ ranges, ReasonableOrdinalRange r) →
      (∀ s ∈ selectors, match s with | .colon => True | .ordinal r => RangeConstructible r) →
      (∀ s ∈ selectors, ReasonableSliceIndex s) →
      SliceAddresses ranges selectors →
      ∃ out : Region64,
        (ranges.zip selectors).mapM (fun p => sliceAxis p.1 p.2) =
          .ok (out.map SliceDependencies.SliceValue64.ordinal) ∧
        out.length = ranges.length ∧
        (∀ r ∈ out, RangeConstructible r) ∧
        ∀ (k : Nat) (axis : OrdinalRange64) (sel : SliceIndex64),
          ranges[k]? = some axis → selectors[k]? = some sel →
          ∃ res : OrdinalRange64, out[k]? = some res ∧ SliceAxisGeometry axis sel res
  | [], [], _, _, _, _, _, _ => ⟨[], rfl, rfl, by simp, fun _ _ _ h _ => by cases h⟩
  | [], _ :: _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _ => by simp at h
  | a :: rs, s :: ss, hlen, hrcA, hrA, hrcS, hrS, haddr => by
    obtain ⟨res0, hrun0, hrc0, hgeom0⟩ :=
      sl_sliceAxis_spec a s (hrcA a List.mem_cons_self) (hrA a List.mem_cons_self)
        (hrcS s List.mem_cons_self) (hrS s List.mem_cons_self) haddr.1
    obtain ⟨out, hrunT, hlenT, hrcT, hgetT⟩ :=
      sl_mapM_slice rs ss (by simp at hlen; exact hlen)
        (fun x hx => hrcA x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrA x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrcS x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrS x (List.mem_cons_of_mem _ hx))
        haddr.2
    refine ⟨res0 :: out, ?_, by simp [hlenT], ?_, ?_⟩
    · simp only [List.zip_cons_cons, List.mapM_cons, hrun0, hrunT, List.map_cons,
        bind, Except.bind, pure, Except.pure]
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hrc0; exact hrcT x hx'
    · intro k axis sel ha hs
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hs
        subst ha hs; exact ⟨res0, rfl, hgeom0⟩
      | succ k => exact hgetT k axis sel ha hs

private theorem sl_constructSliced_ordinals (out : Region64) :
    constructSlicedRegion (out.map SliceDependencies.SliceValue64.ordinal) = .ok out := by
  have hmap : (out.map SliceDependencies.SliceValue64.ordinal).mapM (m := RegionResult) (fun value =>
      match value with
      | .ordinal range => .ok range
      | .stepLen _ => .error (.jl (.methodError "CartesianIndices(::Tuple{StepRangeLen,...})"))) = .ok out := by
    induction out with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.mapM_cons, ih, bind, Except.bind, pure, Except.pure]
  have hbind : ∀ (x : RegionResult Region64), x = .ok out →
      (do let ordinals ← x; regionFromRanges ordinals) = .ok out := by
    rintro _ rfl; simp [regionFromRanges, bind, Except.bind]
  unfold constructSlicedRegion
  exact hbind _ hmap

theorem regionSlicingCorrectReasonable_proven : RegionSlicingCorrectReasonable := by
  intro ranges selectors hrr hsr hdom hsel hlen
  obtain ⟨ok, hbounds, hiff⟩ := sl_regionSliceBounds_spec ranges selectors hdom hlen
  unfold regionSlice
  rw [hbounds]
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    exact fun ha => Bool.false_ne_true (hiff.mpr ha)
  | true =>
    simp only [↓reduceIte, bind, Except.bind]
    have haddr := hiff.mp rfl
    obtain ⟨out, hmap, hlenOut, hrcOut, hgetOut⟩ :=
      sl_mapM_slice ranges selectors hlen hdom.2 hrr.2 hsel.2 hsr.2 haddr
    rw [hmap]
    simp only [bind, Except.bind, sl_constructSliced_ordinals]
    exact ⟨haddr, ⟨by unfold TupleFits; rw [hlenOut]; exact hdom.1, hrcOut⟩, hlenOut, hgetOut⟩

theorem regionViewCorrectReasonable_proven : RegionViewCorrectReasonable := by
  intro ranges selectors hrr hsr hdom hsel hlen
  have hs := regionSlicingCorrectReasonable_proven ranges selectors hrr hsr hdom hsel hlen
  have hselOut : PublicSelectionOutcome ranges selectors (regionSelect ranges selectors) := by
    unfold regionSelect
    cases ranges with
    | nil =>
      cases selectors with
      | nil => simp [PublicSelectionOutcome, cartesianIndicesGetindexZero]
      | cons _ _ => simp at hlen
    | cons r rs =>
      simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases hrun : regionSlice (r :: rs) selectors with
      | error e =>
        rw [hrun] at hs
        simpa [Functor.map, Except.map, PublicSelectionOutcome] using hs
      | ok out =>
        rw [hrun] at hs
        refine ⟨by simp, ?_⟩
        simpa [PublicSelectionOutcome] using hs
  exact ⟨hselOut, hselOut⟩

theorem regionSelectorSlicingCorrectReasonable_proven :
    RegionSelectorSlicingCorrectReasonable := by
  intro ranges selectors hrr hsr hdom hsel hlen
  have hssR : ReasonableSliceSelectors (selectors.map SliceIndex64.ordinal) := by
    refine ⟨by rw [List.length_map]; exact hsr.1, ?_⟩
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact hsr.2 r hr
  have hssD : SliceSelectorDomain (selectors.map SliceIndex64.ordinal) := by
    refine ⟨by unfold TupleFits; rw [List.length_map]; exact hsel.1, ?_⟩
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact hsel.2 r hr
  have hmain := regionSlicingCorrectReasonable_proven ranges
    (selectors.map SliceIndex64.ordinal) hrr hssR hdom hssD (by rw [List.length_map]; exact hlen)
  have hres : SliceRegionOutcome ranges (selectors.map SliceIndex64.ordinal)
      (regionSliceRegion ranges selectors) := by
    unfold regionSliceRegion
    cases ranges with
    | nil =>
      cases selectors with
      | nil =>
        simp [SliceRegionOutcome, SliceAddresses, Coordinatewise, SliceRegionGeometry,
          Models1Group5.RegionDomain, TupleFits]
        decide
      | cons _ _ => simp at hlen
    | cons r rs =>
      simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hmain
  exact ⟨hres, hres⟩

end SlicingProofs

/-! ## 17. `multidimensional-cartesian-line-membership` (`.proven`) -/

def LineMembershipSpecReasonable : Prop :=
  ∀ (x : CI) (r : Models1Group5.CartesianStepRange64),
    r.ref.length ≤ 32 →
    ReasonableJInt r.len → ReasonableJInt r.offset →
    (∀ c ∈ r.ref, ReasonableJInt c) →
    (∀ c ∈ r.step, ReasonableJInt c) →
    (∀ c ∈ x, ReasonableJInt c) →
    Models1Group5.CartesianLineConstructible r →
    x.length = r.ref.length →
    match Models1Group5.lineContains x r with
    | .ok answer =>
        answer = true ↔ ∃ n : Int, 1 ≤ n ∧ n ≤ r.len.val ∧
          x.map (fun coordinate => coordinate.val) = Models1Group5.lineMathematicalValue r n
    | .error _ => False

theorem lineMembershipSpecReasonable_weaken :
    Models1Group5.lineMembershipSpec → LineMembershipSpecReasonable :=
  fun h x r _ _ _ _ _ _ hcon hlen => h x r hcon hlen

section LineMembershipProof

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9

private theorem lm_math_bound (r : CartesianStepRange64)
    (hcon : CartesianLineConstructible r)
    (hlenR : ReasonableJInt r.len) (hoffR : ReasonableJInt r.offset)
    (hrefR : ∀ c ∈ r.ref, ReasonableJInt c) (hstepR : ∀ c ∈ r.step, ReasonableJInt c)
    (n : Int) (hn1 : 1 ≤ n) (hn2 : n ≤ r.len.val)
    (k : Nat) (hk : k < r.ref.length) :
    -4611686018427387904 ≤ r.ref[k].val + (n - r.offset.val) * (r.step[k]'(by rw [← hcon.2.2.2.1]; exact hk)).val ∧
    r.ref[k].val + (n - r.offset.val) * (r.step[k]'(by rw [← hcon.2.2.2.1]; exact hk)).val ≤ 4611686018427387904 := by
  have hrk : r.ref[k].val.natAbs ≤ 2 ^ 31 := hrefR _ (List.getElem_mem hk)
  have hsk : (r.step[k]'(by rw [← hcon.2.2.2.1]; exact hk)).val.natAbs ≤ 2 ^ 31 :=
    hstepR _ (List.getElem_mem _)
  have hlenB : r.len.val.natAbs ≤ 2 ^ 31 := hlenR
  have hoffB : r.offset.val.natAbs ≤ 2 ^ 31 := hoffR
  have h1 : 0 ≤ r.len.val := hcon.1
  have h2 : 1 ≤ r.offset.val := hcon.2.1
  have h3 : r.offset.val ≤ max 1 r.len.val := hcon.2.2.1
  have hdiff : (n - r.offset.val).natAbs ≤ 2 ^ 31 - 1 := by omega
  have hprod : ((n - r.offset.val) * (r.step[k]'(by rw [← hcon.2.2.2.1]; exact hk)).val).natAbs ≤
      (2 ^ 31 - 1) * 2 ^ 31 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hdiff hsk
  omega

private theorem lm_scaleInt64_eq (a : I64) (xs : CI) :
    CartesianLine.scaleInt64 a xs = xs.map (fun x => JuliaLean.base.int.mulSame a x) := by
  unfold CartesianLine.scaleInt64 cartesianInner
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, ih, bind, pure]

private theorem lm_unsafeAt_exact (r : CartesianStepRange64)
    (hcon : CartesianLineConstructible r)
    (hlenR : ReasonableJInt r.len) (hoffR : ReasonableJInt r.offset)
    (hrefR : ∀ c ∈ r.ref, ReasonableJInt c) (hstepR : ∀ c ∈ r.step, ReasonableJInt c)
    (i : I64) (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ r.len.val) :
    ∃ out : CI,
      CartesianLine.unsafeAt r i = .ok out ∧
      ∃ (houtLen : out.length = r.ref.length),
        out.map (·.val) = lineMathematicalValue r i.val ∧
        ∀ (k : Nat) (hk : k < r.ref.length),
          (out[k]'(by rw [houtLen]; exact hk)).val =
            r.ref[k].val + (i.val - r.offset.val) * (r.step[k]'(by rw [← hcon.2.2.2.1]; exact hk)).val := by
  have hconv : liftCore (JuliaLean.base.int.convert .i64 i) = .ok i := by
    unfold liftCore JuliaLean.base.int.convert JInt.convert
    simp only [i.property, ↓reduceDIte]; rfl
  let u : I64 := i - r.offset
  have huVal : u.val = i.val - r.offset.val := by
    have h1 := hcon.1; have h2 := hcon.2.1; have h3 := hcon.2.2.1
    have hlB : r.len.val.natAbs ≤ 2 ^ 31 := hlenR
    have hoB : r.offset.val.natAbs ≤ 2 ^ 31 := hoffR
    exact rt_hsub_val i r.offset (by omega) (by omega)
  let out : CI := cartesianAdd r.ref (CartesianLine.scaleInt64 u r.step)
  have houtRun : CartesianLine.unsafeAt r i = .ok out := by
    unfold CartesianLine.unsafeAt JuliaLean.base.range.unsafe_getindex_StepRangeLen
    dsimp only [JuliaLean.base.range.oftype, JuliaLean.base.range.JConvert.convert,
      HMul.hMul, HAdd.hAdd, bind, Except.bind, pure, Except.pure]
    rw [hconv]
  have houtLen : out.length = r.ref.length := by
    simp [out, lm_scaleInt64_eq, cartesianAdd, hcon.2.2.2.1]
  have houtAt : ∀ (k : Nat) (hk : k < r.ref.length),
      (out[k]'(by rw [houtLen]; exact hk)).val =
        r.ref[k].val + (i.val - r.offset.val) * (r.step[k]'(by rw [← hcon.2.2.2.1]; exact hk)).val := by
    intro k hk
    have hkS : k < r.step.length := by rw [← hcon.2.2.2.1]; exact hk
    have hb := lm_math_bound r hcon hlenR hoffR hrefR hstepR i.val hi1 hi2 k hk
    have hsk : r.step[k].val.natAbs ≤ 2 ^ 31 := hstepR _ (List.getElem_mem hkS)
    have hrk : r.ref[k].val.natAbs ≤ 2 ^ 31 := hrefR _ (List.getElem_mem hk)
    have hprodB : -4611686020574871552 ≤ (i.val - r.offset.val) * r.step[k].val ∧
        (i.val - r.offset.val) * r.step[k].val ≤ 4611686020574871552 := by omega
    have hget : out[k]'(by rw [houtLen]; exact hk) = r.ref[k] + JuliaLean.base.int.mulSame u r.step[k] := by
      simp [out, lm_scaleInt64_eq, cartesianAdd, List.getElem_zipWith]
    rw [hget]
    have hmulV : (JuliaLean.base.int.mulSame u r.step[k]).val = (i.val - r.offset.val) * r.step[k].val := by
      change (JuliaLean.base.int.mul u r.step[k]).val = _
      rw [rt_mul_val u r.step[k] (by rw [huVal]; omega) (by rw [huVal]; omega), huVal]
    rw [rt_hadd_val r.ref[k] _ (by rw [hmulV]; omega) (by rw [hmulV]; omega), hmulV]
  have houtMap : out.map (·.val) = lineMathematicalValue r i.val := by
    apply List.ext_getElem
    · simp [houtLen, lineMathematicalValue, hcon.2.2.2.1]
    · intro k hk1 hk2
      have hk : k < r.ref.length := by simpa [houtLen] using hk1
      have hb := lm_math_bound r hcon hlenR hoffR hrefR hstepR i.val hi1 hi2 k hk
      simp only [List.getElem_map, lineMathematicalValue, List.getElem_zipWith]
      rw [houtAt k hk, rt_lineSignedResidue_eq _ (by omega) (by omega)]
  exact ⟨out, houtRun, houtLen, houtMap, houtAt⟩

private theorem lm_indexAt_exact (r : CartesianStepRange64)
    (hcon : CartesianLineConstructible r)
    (hlenR : ReasonableJInt r.len) (hoffR : ReasonableJInt r.offset)
    (hrefR : ∀ c ∈ r.ref, ReasonableJInt c) (hstepR : ∀ c ∈ r.step, ReasonableJInt c)
    (i : I64) (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ r.len.val) :
    ∃ out : CI,
      CartesianLine.indexAt r i = .ok out ∧
      out.map (·.val) = lineMathematicalValue r i.val := by
  obtain ⟨out, hu, _, hmap, _⟩ := lm_unsafeAt_exact r hcon hlenR hoffR hrefR hstepR i hi1 hi2
  have hchk : JuliaLean.base.abstractarray.checkindexOneTo r.len i = true := by
    rw [scalar7_checkindex]
    have hlB : r.len.val.natAbs ≤ 2 ^ 31 := hlenR
    change decide ((i.val - 1) % 18446744073709551616 < r.len.val % 18446744073709551616) = true
    rw [decide_eq_true_eq]; omega
  refine ⟨out, ?_, hmap⟩
  unfold CartesianLine.indexAt JuliaLean.base.range._getindex_AbstractRange
  dsimp only [JuliaLean.base.range.JCheckbounds.checkbounds,
    JuliaLean.base.range.JUnsafeGetindex.unsafeGetindex,
    CartesianLine.checkbounds, JuliaLean.base.range.unchecked_oneto,
    JuliaLean.base.range.length_StepRangeLen, bind, Except.bind, pure, Except.pure]
  simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hu]

private theorem lm_cartesianEq_iff (a b : CI) (hlen : a.length = b.length) :
    cartesianEq a b = true ↔ a.map (·.val) = b.map (·.val) := by
  simp only [cartesianEq, beq_iff_eq]
  constructor
  · intro h; subst h; rfl
  · intro h
    apply List.ext_getElem hlen
    intro k hk1 hk2
    apply Subtype.ext
    have hg := congrArg (fun xs => xs[k]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
      Option.map_some, Option.some.injEq] at hg
    exact hg

private theorem lm_coordinateAt_val (xs : CI) (i : I64) (k : Nat)
    (hk : k < xs.length) (hi : i.val = (k : Int) + 1) :
    CartesianLine.coordinateAt xs i = .ok xs[k] := by
  unfold CartesianLine.coordinateAt JuliaLean.base.tuple.safeGetindex
  rw [hi]
  have h1 : (1 : Int) ≤ (k : Int) + 1 := by omega
  have hidx : ((k : Int) + 1 - 1).toNat = k := by omega
  simp only [h1, ↓reduceIte, hidx, List.getElem?_eq_getElem hk]

private theorem lm_coordinateAt_ok (xs : CI) (k : Nat) (hk : k < xs.length) (hlen : xs.length ≤ 32) :
    CartesianLine.coordinateAt xs (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok xs[k] := by
  have h1v : (int 1).val = 1 := by decide
  have hkv := rt_int_val (k : Int) (by omega) (by omega)
  have hav : (JuliaLean.base.int.add (int (k : Int)) (int 1)).val = (k : Int) + 1 := by
    rw [rt_add_val _ _ (by rw [hkv, h1v]; omega) (by rw [hkv, h1v]; omega), hkv, h1v]
  exact lm_coordinateAt_val xs _ k hk hav

private theorem lm_findfirstStepRange_false {R V Step X Diff Rem Quot K : Type}
    (isempty : R → Bool) (minimum maximum first : R → V) (step : R → Step)
    (leLow : V → X → Bool) (leHigh : X → V → Bool)
    (sub : X → V → Diff) (rem : Diff → Step → RegionResult Rem) (iszero : Rem → Bool)
    (divide : Diff → Step → RegionResult Quot) (plusOne : Quot → Quot)
    (convertKey : Quot → RegionResult K) (x : X) (r : R)
    (hne : isempty r = false)
    (hboth : (leLow (minimum r) x && leHigh x (maximum r)) = false) :
    JuliaLean.base.array.findfirstStepRange isempty minimum maximum first step leLow leHigh
      sub rem iszero divide plusOne convertKey x r = .ok none := by
  unfold JuliaLean.base.array.findfirstStepRange
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hboth, Bool.not_false, pure, Except.pure]

private theorem lm_findfirstStepRange_true_rem_false {R V Step X Diff Rem Quot K : Type}
    (isempty : R → Bool) (minimum maximum first : R → V) (step : R → Step)
    (leLow : V → X → Bool) (leHigh : X → V → Bool)
    (sub : X → V → Diff) (rem : Diff → Step → RegionResult Rem) (iszero : Rem → Bool)
    (divide : Diff → Step → RegionResult Quot) (plusOne : Quot → Quot)
    (convertKey : Quot → RegionResult K) (x : X) (r : R) (rv : Rem)
    (hne : isempty r = false)
    (hboth : (leLow (minimum r) x && leHigh x (maximum r)) = true)
    (hrem : rem (sub x (first r)) (step r) = .ok rv)
    (hiz : iszero rv = false) :
    JuliaLean.base.array.findfirstStepRange isempty minimum maximum first step leLow leHigh
      sub rem iszero divide plusOne convertKey x r = .ok none := by
  unfold JuliaLean.base.array.findfirstStepRange
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hboth, Bool.not_true, hrem, bind, Except.bind,
    hiz, Bool.not_false, pure, Except.pure]

private theorem lm_findfirstStepRange_true_rem_true {R V Step X Diff Rem Quot K : Type}
    (isempty : R → Bool) (minimum maximum first : R → V) (step : R → Step)
    (leLow : V → X → Bool) (leHigh : X → V → Bool)
    (sub : X → V → Diff) (rem : Diff → Step → RegionResult Rem) (iszero : Rem → Bool)
    (divide : Diff → Step → RegionResult Quot) (plusOne : Quot → Quot)
    (convertKey : Quot → RegionResult K) (x : X) (r : R) (rv : Rem) (qv : Quot) (kv : K)
    (hne : isempty r = false)
    (hboth : (leLow (minimum r) x && leHigh x (maximum r)) = true)
    (hrem : rem (sub x (first r)) (step r) = .ok rv)
    (hiz : iszero rv = true)
    (hdiv : divide (sub x (first r)) (step r) = .ok qv)
    (hconv : convertKey (plusOne qv) = .ok kv) :
    JuliaLean.base.array.findfirstStepRange isempty minimum maximum first step leLow leHigh
      sub rem iszero divide plusOne convertKey x r = .ok (some kv) := by
  unfold JuliaLean.base.array.findfirstStepRange
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hboth, Bool.not_true, hrem, bind, Except.bind,
    hiz, hdiv, hconv, pure, Except.pure]

private theorem lm_scalarFindFirst_exact (fi si li xi : I64) (len : Nat)
    (hlenPos : 0 < len) (hlenLe : len ≤ 2 ^ 31)
    (hsiNe : si.val ≠ 0) (hsiB : si.val.natAbs ≤ 2 ^ 31)
    (hfiB : fi.val.natAbs ≤ 4611686018427387904)
    (hliEq : li.val = fi.val + ((len - 1 : Nat) : Int) * si.val)
    (hliB : li.val.natAbs ≤ 4611686018427387904) :
    ∃ (raw : JuliaLean.base.range.StepRange I64 I64) (ans : Option I64),
      makeStep fi si li = .ok raw ∧
      CartesianLine.scalarFindFirst xi raw = .ok ans ∧
      match ans with
      | none => ¬ (∃ n : Int, 1 ≤ n ∧ n ≤ (len : Int) ∧ xi.val = fi.val + (n - 1) * si.val)
      | some n => 1 ≤ n.val ∧ n.val ≤ (len : Int) ∧ xi.val = fi.val + (n.val - 1) * si.val := by
  obtain ⟨raw, hmake, hrawSt, hrawSp, hrawRc, hrawNorm⟩ := RegistryProofsTopic3.makeStep_spec fi si li hsiNe
  have hcard : rangeCardinality (.stepped raw) = len := by
    rw [hrawNorm.2.2.1]
    unfold ProgressionCount
    have hdiff : li.val - fi.val = ((len - 1 : Nat) : Int) * si.val := by omega
    have hnn : 0 ≤ ((len - 1 : Nat) : Int) := Int.natCast_nonneg _
    have hcond : (0 < si.val ∧ fi.val ≤ li.val) ∨ (si.val < 0 ∧ li.val ≤ fi.val) := by
      by_cases hsp : 0 < si.val
      · left; have := Int.mul_nonneg hnn (Int.le_of_lt hsp); omega
      · right
        have := Int.mul_nonneg hnn (by omega : 0 ≤ -si.val)
        rw [Int.mul_neg] at this; omega
    simp only [hcond, ↓reduceIte]
    rw [hdiff, Int.natAbs_mul, Int.natAbs_natCast,
      Nat.mul_div_cancel _ (Int.natAbs_pos.mpr hsiNe)]
    omega
  have hrawStop : raw.stop = li := by
    have hlast := ctor7_nonempty_last (.stepped raw) hrawRc (by omega)
    apply Subtype.ext
    change (rangeLast (.stepped raw)).val = li.val
    rw [hlast, hcard, hrawNorm.1, hrawNorm.2.1, hliEq]
  have hne : rangeIsEmpty (.stepped raw) = false := by
    have hcardPos : 0 < rangeCardinality (.stepped raw) := by rw [hcard]; exact hlenPos
    cases h : rangeIsEmpty (.stepped raw)
    · rfl
    · have := (ctor7_empty_iff (.stepped raw)).mp h; omega
  have hleMin : JuliaLean.base.int.leSame (t := .i64) (JuliaLean.base.int.jmin raw.start raw.stop) xi =
      decide (min fi.val li.val ≤ xi.val) := by
    have h : ∀ (v : I64), v.val = min fi.val li.val →
        JuliaLean.base.int.leSame (t := .i64) v xi = decide (min fi.val li.val ≤ xi.val) := by
      intro v hv; rw [scalar7_leSame, hv]
    exact h (JuliaLean.base.int.jmin raw.start raw.stop)
      (by rw [JuliaLean.Proofs.base.int.jmin_val, hrawSt, hrawStop])
  have hleMax : JuliaLean.base.int.leSame (t := .i64) xi (JuliaLean.base.int.jmax raw.start raw.stop) =
      decide (xi.val ≤ max fi.val li.val) := by
    have h : ∀ (v : I64), v.val = max fi.val li.val →
        JuliaLean.base.int.leSame (t := .i64) xi v = decide (xi.val ≤ max fi.val li.val) := by
      intro v hv; rw [scalar7_leSame, hv]
    exact h (JuliaLean.base.int.jmax raw.start raw.stop)
      (by rw [JuliaLean.Proofs.base.int.jmax_val, hrawSt, hrawStop])
  have h1v : (int 1).val = 1 := by decide
  have h0v : (int 0).val = 0 := by decide
  have hff : ∃ ans : Option I64,
      CartesianLine.scalarFindFirst xi raw = .ok ans ∧
      match ans with
      | none => ¬ (∃ n : Int, 1 ≤ n ∧ n ≤ (len : Int) ∧ xi.val = fi.val + (n - 1) * si.val)
      | some n => 1 ≤ n.val ∧ n.val ≤ (len : Int) ∧ xi.val = fi.val + (n.val - 1) * si.val := by
    by_cases hin : min fi.val li.val ≤ xi.val ∧ xi.val ≤ max fi.val li.val
    · have hboth : (decide (min fi.val li.val ≤ xi.val) && decide (xi.val ≤ max fi.val li.val)) = true := by
        rw [decide_eq_true hin.1, decide_eq_true hin.2]; rfl
      have hboth' : (JuliaLean.base.int.leSame (t := .i64) (JuliaLean.base.int.jmin raw.start raw.stop) xi &&
          JuliaLean.base.int.leSame (t := .i64) xi (JuliaLean.base.int.jmax raw.start raw.stop)) = true :=
        (congrArg (· && JuliaLean.base.int.leSame (t := .i64) xi (JuliaLean.base.int.jmax raw.start raw.stop)) hleMin).trans
          ((congrArg (decide (min fi.val li.val ≤ xi.val) && ·) hleMax).trans hboth)
      have hdB : -4611686018427387904 ≤ xi.val - fi.val ∧ xi.val - fi.val ≤ 4611686018427387904 := by
        have hdiffB : (li.val - fi.val).natAbs ≤ (2 ^ 31 - 1) * 2 ^ 31 := by
          have : li.val - fi.val = ((len - 1 : Nat) : Int) * si.val := by omega
          rw [this, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul (by omega) hsiB
        omega
      have hdVal : (JuliaLean.base.int.sub xi raw.start).val = xi.val - fi.val := by
        rw [hrawSt]; exact rt_sub_val xi fi (by omega) (by omega)
      have hremOk : liftCore (JuliaLean.base.int.remSame (JuliaLean.base.int.sub xi raw.start) raw.step) =
          .ok (JInt.wrap .i64 ((xi.val - fi.val).tmod si.val)) := by
        unfold liftCore
        rw [JuliaLean.Proofs.base.int.remSame_eq, hrawSp, hdVal]
        simp only [hsiNe, ↓reduceIte]; rfl
      have hdivOk : liftCore (JuliaLean.base.int.divSame (JuliaLean.base.int.sub xi raw.start) raw.step) =
          .ok (JInt.wrap .i64 ((xi.val - fi.val).tdiv si.val)) := by
        unfold liftCore
        rw [JuliaLean.Proofs.base.int.divSame_eq, hrawSp, hdVal]
        have hndiv : ¬ (si.val = 0 ∨ (IntTy.signed .i64 = true ∧ xi.val - fi.val = IntTy.min .i64 ∧ si.val = -1)) := by
          change ¬ (si.val = 0 ∨ (true = true ∧ xi.val - fi.val = -9223372036854775808 ∧ si.val = -1)); omega
        simp only [hndiv, ↓reduceIte]; rfl
      have hremWrap : (JInt.wrap .i64 ((xi.val - fi.val).tmod si.val)).val = (xi.val - fi.val).tmod si.val := by
        have hremB : -(si.val.natAbs : Int) < (xi.val - fi.val).tmod si.val ∧
            (xi.val - fi.val).tmod si.val < (si.val.natAbs : Int) := by
          by_cases hsp : 0 < si.val
          · have h1 := Int.lt_tmod_of_pos (xi.val - fi.val) hsp
            have h2 := Int.tmod_lt_of_pos (xi.val - fi.val) hsp
            omega
          · have hsn : 0 < -si.val := by omega
            have h1 := Int.lt_tmod_of_pos (xi.val - fi.val) hsn
            have h2 := Int.tmod_lt_of_pos (xi.val - fi.val) hsn
            rw [Int.tmod_neg] at h1 h2
            omega
        exact wrapInt_of_inRange .i64 _ (by
          change -9223372036854775808 ≤ (xi.val - fi.val).tmod si.val ∧
            (xi.val - fi.val).tmod si.val ≤ 9223372036854775807; omega)
      by_cases hmod0 : (xi.val - fi.val).tmod si.val = 0
      · have hdivEq : xi.val - fi.val = (xi.val - fi.val).tdiv si.val * si.val := by
          have hqr := Int.tmod_add_mul_tdiv (xi.val - fi.val) si.val
          rw [hmod0, Int.zero_add, Int.mul_comm] at hqr
          exact hqr.symm
        have hqRange : 0 ≤ (xi.val - fi.val).tdiv si.val ∧
            (xi.val - fi.val).tdiv si.val ≤ ((len - 1 : Nat) : Int) := by
          let q := (xi.val - fi.val).tdiv si.val
          have hqEq : xi.val - fi.val = q * si.val := hdivEq
          by_cases hsp : 0 < si.val
          · have hfl : fi.val ≤ li.val := by
              have := Int.mul_nonneg (Int.natCast_nonneg (len - 1)) (Int.le_of_lt hsp); omega
            have h1 : 0 ≤ q * si.val := by omega
            have h2 : q * si.val ≤ ((len - 1 : Nat) : Int) * si.val := by omega
            constructor
            · exact Classical.byContradiction fun hn => by
                have := Int.mul_lt_mul_of_pos_right (by omega : q < 0) hsp
                rw [Int.zero_mul] at this; omega
            · exact Classical.byContradiction fun hn => by
                have := Int.mul_lt_mul_of_pos_right (by omega : ((len - 1 : Nat) : Int) < q) hsp; omega
          · have hsn : si.val < 0 := by omega
            have hlf : li.val ≤ fi.val := by
              have := Int.mul_nonneg (Int.natCast_nonneg (len - 1)) (by omega : 0 ≤ -si.val)
              rw [Int.mul_neg] at this; omega
            have h1 : q * si.val ≤ 0 := by omega
            have h2 : ((len - 1 : Nat) : Int) * si.val ≤ q * si.val := by omega
            constructor
            · exact Classical.byContradiction fun hn => by
                have := Int.mul_lt_mul_of_pos_right (by omega : q < 0) (by omega : 0 < -si.val)
                rw [Int.mul_neg, Int.zero_mul] at this; omega
            · exact Classical.byContradiction fun hn => by
                have := Int.mul_lt_mul_of_pos_right (by omega : ((len - 1 : Nat) : Int) < q) (by omega : 0 < -si.val)
                rw [Int.mul_neg, Int.mul_neg] at this; omega
        have hqWrap : (JInt.wrap .i64 ((xi.val - fi.val).tdiv si.val)).val = (xi.val - fi.val).tdiv si.val :=
          wrapInt_of_inRange .i64 _ (by
            change -9223372036854775808 ≤ (xi.val - fi.val).tdiv si.val ∧
              (xi.val - fi.val).tdiv si.val ≤ 9223372036854775807; omega)
        let nRes := JuliaLean.base.int.add (JInt.wrap .i64 ((xi.val - fi.val).tdiv si.val)) (int 1)
        have hnVal : nRes.val = (xi.val - fi.val).tdiv si.val + 1 := by
          rw [rt_add_val _ _ (by rw [hqWrap, h1v]; omega) (by rw [hqWrap, h1v]; omega), hqWrap, h1v]
        have hconvN : liftCore (JuliaLean.base.int.convert .i64 nRes) = .ok nRes := by
          unfold liftCore JuliaLean.base.int.convert JInt.convert
          simp only [nRes.property, ↓reduceDIte]; rfl
        have hiz : JuliaLean.base.int.eqSame (JInt.wrap .i64 ((xi.val - fi.val).tmod si.val)) (int 0) = true := by
          rw [scalar7_eqSame, hremWrap, h0v]; exact decide_eq_true hmod0
        refine ⟨some nRes, ?_, by rw [hnVal]; omega, by rw [hnVal]; omega, by rw [hnVal, Int.add_sub_cancel]; omega⟩
        unfold CartesianLine.scalarFindFirst
        exact lm_findfirstStepRange_true_rem_true _ _ _ _ _ _ _ _ _ _ _ _ _ xi raw _ _ nRes
          hne hboth' hremOk hiz hdivOk hconvN
      · refine ⟨none, ?_, ?_⟩
        · have hiz : JuliaLean.base.int.eqSame (JInt.wrap .i64 ((xi.val - fi.val).tmod si.val)) (int 0) = false := by
            rw [scalar7_eqSame, hremWrap, h0v]; exact decide_eq_false hmod0
          unfold CartesianLine.scalarFindFirst
          exact lm_findfirstStepRange_true_rem_false _ _ _ _ _ _ _ _ _ _ _ _ _ xi raw _
            hne hboth' hremOk hiz
        · rintro ⟨n, _, _, hxEq⟩
          have hdvd : si.val ∣ xi.val - fi.val := ⟨n - 1, by rw [Int.mul_comm]; omega⟩
          exact hmod0 (Int.dvd_iff_tmod_eq_zero.mp hdvd)
    · have hboth : (decide (min fi.val li.val ≤ xi.val) && decide (xi.val ≤ max fi.val li.val)) = false := by
        by_cases h1 : min fi.val li.val ≤ xi.val
        · have h2 : ¬ (xi.val ≤ max fi.val li.val) := fun h2 => hin ⟨h1, h2⟩
          rw [decide_eq_true h1, decide_eq_false h2]; rfl
        · rw [decide_eq_false h1]; rfl
      have hboth' : (JuliaLean.base.int.leSame (t := .i64) (JuliaLean.base.int.jmin raw.start raw.stop) xi &&
          JuliaLean.base.int.leSame (t := .i64) xi (JuliaLean.base.int.jmax raw.start raw.stop)) = false :=
        (congrArg (· && JuliaLean.base.int.leSame (t := .i64) xi (JuliaLean.base.int.jmax raw.start raw.stop)) hleMin).trans
          ((congrArg (decide (min fi.val li.val ≤ xi.val) && ·) hleMax).trans hboth)
      refine ⟨none, ?_, ?_⟩
      · unfold CartesianLine.scalarFindFirst
        exact lm_findfirstStepRange_false _ _ _ _ _ _ _ _ _ _ _ _ _ xi raw hne hboth'
      · rintro ⟨n, hn1, hn2, hxEq⟩
        apply hin
        have hnn1 : 0 ≤ n - 1 := by omega
        have hle1 : n - 1 ≤ ((len - 1 : Nat) : Int) := by omega
        by_cases hsp : 0 < si.val
        · have h1 := Int.mul_nonneg hnn1 (Int.le_of_lt hsp)
          have h2 := Int.mul_le_mul_of_nonneg_right hle1 (Int.le_of_lt hsp)
          omega
        · have hsn : si.val < 0 := by omega
          have h1 : (n - 1) * si.val ≤ 0 := by
            have := Int.mul_nonneg hnn1 (by omega : 0 ≤ -si.val); rw [Int.mul_neg] at this; omega
          have h2 : ((len - 1 : Nat) : Int) * si.val ≤ (n - 1) * si.val := by
            have := Int.mul_le_mul_of_nonneg_right hle1 (by omega : 0 ≤ -si.val)
            rw [Int.mul_neg, Int.mul_neg] at this; omega
          omega
  obtain ⟨ans, hffRun, hffSpec⟩ := hff
  exact ⟨raw, ans, hmake, hffRun, hffSpec⟩

private def lm_scan (x f st l : CI) (r : CartesianStepRange64) (positions : List Nat) :
    RegionResult Bool := do
  for k in positions do
    let i := JuliaLean.base.int.add (int k) (int 1)
    let si ← CartesianLine.coordinateAt st i
    if !JuliaLean.base.int.eqSame si (int 0) then
      let xi ← CartesianLine.coordinateAt x i
      let fi ← CartesianLine.coordinateAt f i
      let si ← CartesianLine.coordinateAt st i
      let li ← CartesianLine.coordinateAt l i
      let scalarRange ← makeStep fi si li
      let n ← CartesianLine.scalarFindFirst xi scalarRange
      match n with
      | none => return false
      | some n => return cartesianEq (← CartesianLine.indexAt r n) x
  return cartesianEq x f

private theorem lm_bind_ok {α β : Type} {m : RegionResult α} {f : α → RegionResult β}
    {a : α} {y : RegionResult β}
    (hm : m = .ok a) (hf : f a = y) :
    (m >>= f) = y := by
  rw [hm]; exact hf

private theorem lm_bind_congr_left {α β : Type} {m₁ m₂ : RegionResult α} {f : α → RegionResult β}
    (hm : m₁ = m₂) :
    (m₁ >>= f) = (m₂ >>= f) :=
  congrArg (· >>= f) hm

private theorem lm_ite_true {α : Type} {b : Bool} {t e y : α}
    (hb : b = true) (ht : t = y) :
    (if b = true then t else e) = y := by
  rw [hb]; exact ht

private theorem lm_ite_false {α : Type} {b : Bool} {t e y : α}
    (hb : b = false) (he : e = y) :
    (if b = true then t else e) = y := by
  rw [hb]; exact he

private theorem lm_forIn_step_yield {α β : Type}
    {f : α → β → RegionResult (ForInStep β)} {a : α} {as : List α} {b : β}
    (hf : f a b = .ok (.yield b)) :
    forIn (m := RegionResult) (a :: as) b f = forIn (m := RegionResult) as b f := by
  rw [List.forIn_cons, hf]; rfl

private theorem lm_forIn_step_done {α β : Type}
    {f : α → β → RegionResult (ForInStep β)} {a : α} {as : List α} {b b' : β}
    (hf : f a b = .ok (.done b')) :
    forIn (m := RegionResult) (a :: as) b f = .ok b' := by
  rw [List.forIn_cons, hf]; rfl

private theorem lm_scan_cons_zero (x f st l : CI) (r : CartesianStepRange64)
    (k : Nat) (ks : List Nat) (si : I64)
    (hcatS : CartesianLine.coordinateAt st (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok si)
    (heq0 : (!JuliaLean.base.int.eqSame si (int 0)) = false) :
    lm_scan x f st l r (k :: ks) = lm_scan x f st l r ks := by
  dsimp only [lm_scan]
  exact lm_bind_congr_left (lm_forIn_step_yield (lm_bind_ok hcatS (lm_ite_false heq0 rfl)))

private theorem lm_scan_cons_none (x f st l : CI) (r : CartesianStepRange64)
    (k : Nat) (ks : List Nat) (si xi fi li : I64) (raw : JuliaLean.base.range.StepRange I64 I64)
    (hcatS : CartesianLine.coordinateAt st (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok si)
    (heq0 : (!JuliaLean.base.int.eqSame si (int 0)) = true)
    (hcatX : CartesianLine.coordinateAt x (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok xi)
    (hcatF : CartesianLine.coordinateAt f (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok fi)
    (hcatL : CartesianLine.coordinateAt l (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok li)
    (hmake : makeStep fi si li = .ok raw)
    (hff : CartesianLine.scalarFindFirst xi raw = .ok none) :
    lm_scan x f st l r (k :: ks) = .ok false := by
  dsimp only [lm_scan]
  exact lm_bind_ok (lm_forIn_step_done
    (lm_bind_ok hcatS (lm_ite_true heq0
      (lm_bind_ok hcatX (lm_bind_ok hcatF (lm_bind_ok hcatS
        (lm_bind_ok hcatL (lm_bind_ok hmake (lm_bind_ok hff rfl))))))))) rfl

private theorem lm_scan_cons_some (x f st l : CI) (r : CartesianStepRange64)
    (k : Nat) (ks : List Nat) (si xi fi li n : I64) (raw : JuliaLean.base.range.StepRange I64 I64)
    (idxVal : CI)
    (hcatS : CartesianLine.coordinateAt st (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok si)
    (heq0 : (!JuliaLean.base.int.eqSame si (int 0)) = true)
    (hcatX : CartesianLine.coordinateAt x (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok xi)
    (hcatF : CartesianLine.coordinateAt f (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok fi)
    (hcatL : CartesianLine.coordinateAt l (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok li)
    (hmake : makeStep fi si li = .ok raw)
    (hff : CartesianLine.scalarFindFirst xi raw = .ok (some n))
    (hidxRun : CartesianLine.indexAt r n = .ok idxVal) :
    lm_scan x f st l r (k :: ks) = .ok (cartesianEq idxVal x) := by
  dsimp only [lm_scan]
  exact lm_bind_ok (lm_forIn_step_done
    (lm_bind_ok hcatS (lm_ite_true heq0
      (lm_bind_ok hcatX (lm_bind_ok hcatF (lm_bind_ok hcatS
        (lm_bind_ok hcatL (lm_bind_ok hmake (lm_bind_ok hff
          (lm_bind_ok hidxRun rfl)))))))))) rfl

private theorem lm_scan_spec (x f l : CI) (r : CartesianStepRange64)
    (hrank : r.ref.length ≤ 32)
    (hlenR : ReasonableJInt r.len) (hoffR : ReasonableJInt r.offset)
    (hrefR : ∀ c ∈ r.ref, ReasonableJInt c) (hstepR : ∀ c ∈ r.step, ReasonableJInt c)
    (hcon : CartesianLineConstructible r) (hlenX : x.length = r.ref.length)
    (hlenPos : 1 ≤ r.len.val)
    (hfLen : f.length = r.ref.length) (hfMap : f.map (·.val) = lineMathematicalValue r 1)
    (hfAt : ∀ (k : Nat) (hk : k < r.ref.length),
      (f[k]'(by rw [hfLen]; exact hk)).val =
        r.ref[k].val + (1 - r.offset.val) * (r.step[k]'(by rw [← hcon.2.2.2.1]; exact hk)).val)
    (hlLen : l.length = r.ref.length)
    (hlAt : ∀ (k : Nat) (hk : k < r.ref.length),
      (l[k]'(by rw [hlLen]; exact hk)).val =
        r.ref[k].val + (r.len.val - r.offset.val) * (r.step[k]'(by rw [← hcon.2.2.2.1]; exact hk)).val)
    (ks : List Nat)
    (hks : ∀ k ∈ ks, k < r.ref.length)
    (hzeroOut : ∀ (j : Nat) (hj : j < r.ref.length), j ∉ ks →
      (r.step[j]'(by rw [← hcon.2.2.2.1]; exact hj)).val = 0) :
    ∃ ans : Bool,
      lm_scan x f (JuliaLean.base.range.step_StepRangeLen r) l r ks = .ok ans ∧
      (ans = true ↔ ∃ n : Int, 1 ≤ n ∧ n ≤ r.len.val ∧
        x.map (·.val) = lineMathematicalValue r n) := by
  have h0v : (int 0).val = 0 := by decide
  have hlenNatPos : 0 < r.len.val.toNat := by omega
  have hlenNatLe : r.len.val.toNat ≤ 2 ^ 31 := by have : r.len.val.natAbs ≤ 2 ^ 31 := hlenR; omega
  induction ks with
  | nil =>
    refine ⟨cartesianEq x f, rfl, ?_⟩
    rw [lm_cartesianEq_iff x f (by omega), hfMap]
    constructor
    · intro heq; exact ⟨1, Int.le_refl 1, hlenPos, heq⟩
    · rintro ⟨n, hn1, hn2, hmapEq⟩
      rw [hmapEq]
      apply List.ext_getElem
      · simp [lineMathematicalValue]
      · intro k hk1 _
        have hk : k < r.ref.length := by
          simp [lineMathematicalValue, hcon.2.2.2.1] at hk1
          rw [hcon.2.2.2.1]; exact hk1
        have hs0 : (r.step[k]'(by rw [← hcon.2.2.2.1]; exact hk)).val = 0 :=
          hzeroOut k hk (by simp)
        simp only [lineMathematicalValue, List.getElem_zipWith, hs0, Int.mul_zero]
  | cons k ks ih =>
    have hkLt : k < r.ref.length := hks k List.mem_cons_self
    have hkS : k < r.step.length := by rw [← hcon.2.2.2.1]; exact hkLt
    have hkX : k < x.length := by omega
    have hkF : k < f.length := by omega
    have hkL : k < l.length := by omega
    have hstepLen : r.step.length ≤ 32 := by rw [← hcon.2.2.2.1]; exact hrank
    have hcatS : CartesianLine.coordinateAt (JuliaLean.base.range.step_StepRangeLen r)
        (JuliaLean.base.int.add (int (k : Int)) (int 1)) = .ok r.step[k] :=
      lm_coordinateAt_ok r.step k hkS hstepLen
    by_cases hs0 : r.step[k].val = 0
    · have heq0 : (!JuliaLean.base.int.eqSame r.step[k] (int 0)) = false := by
        rw [scalar7_eqSame, hs0, h0v]; decide
      rw [lm_scan_cons_zero x f _ l r k ks r.step[k] hcatS heq0]
      apply ih (fun j hj => hks j (List.mem_cons_of_mem _ hj))
      intro j hj hnotIn
      by_cases hjk : j = k
      · subst hjk; exact hs0
      · exact hzeroOut j hj (by simp [hjk, hnotIn])
    · have heq0 : (!JuliaLean.base.int.eqSame r.step[k] (int 0)) = true := by
        rw [scalar7_eqSame, h0v, decide_eq_false hs0]; rfl
      have hcatX := lm_coordinateAt_ok x k hkX (by omega)
      have hcatF := lm_coordinateAt_ok f k hkF (by omega)
      have hcatL := lm_coordinateAt_ok l k hkL (by omega)
      have hfkEq : f[k].val = r.ref[k].val + (1 - r.offset.val) * r.step[k].val := hfAt k hkLt
      have hlkEq : l[k].val = r.ref[k].val + (r.len.val - r.offset.val) * r.step[k].val := hlAt k hkLt
      have hfkB : f[k].val.natAbs ≤ 4611686018427387904 := by
        have hb := lm_math_bound r hcon hlenR hoffR hrefR hstepR 1 (Int.le_refl 1) hlenPos k hkLt
        rw [hfkEq]; omega
      have hlkB : l[k].val.natAbs ≤ 4611686018427387904 := by
        have hb := lm_math_bound r hcon hlenR hoffR hrefR hstepR r.len.val hlenPos (Int.le_refl _) k hkLt
        rw [hlkEq]; omega
      have hliForm : l[k].val = f[k].val + ((r.len.val.toNat - 1 : Nat) : Int) * r.step[k].val := by
        rw [hlkEq, hfkEq]
        have hdiff : r.len.val - r.offset.val = (1 - r.offset.val) + ((r.len.val.toNat - 1 : Nat) : Int) := by
          omega
        rw [hdiff, Int.add_mul]; omega
      have hskB : r.step[k].val.natAbs ≤ 2 ^ 31 := hstepR _ (List.getElem_mem hkS)
      obtain ⟨raw, ans, hmake, hff, hffSpec⟩ :=
        lm_scalarFindFirst_exact f[k] r.step[k] l[k] x[k] r.len.val.toNat
          hlenNatPos hlenNatLe hs0 hskB hfkB hliForm hlkB
      cases ans with
      | none =>
        refine ⟨false, lm_scan_cons_none x f _ l r k ks r.step[k] x[k] f[k] l[k] raw
          hcatS heq0 hcatX hcatF hcatL hmake hff, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨n, hn1, hn2, hmapEq⟩
        apply hffSpec
        refine ⟨n, hn1, by omega, ?_⟩
        have hgetK := congrArg (fun ys => ys[k]?) hmapEq
        have hb := lm_math_bound r hcon hlenR hoffR hrefR hstepR n hn1 hn2 k hkLt
        have hxk : (x.map (·.val))[k]? = some x[k].val := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hkX]; rfl
        have hmk : (lineMathematicalValue r n)[k]? =
            some (lineSignedResidue (r.ref[k].val + (n - r.offset.val) * r.step[k].val)) := by
          unfold lineMathematicalValue
          rw [List.getElem?_zipWith, List.getElem?_eq_getElem hkLt, List.getElem?_eq_getElem hkS]
        rw [hxk, hmk, rt_lineSignedResidue_eq _ (by omega) (by omega), Option.some.injEq] at hgetK
        rw [hgetK, hfkEq]
        have hdiff : n - r.offset.val = (1 - r.offset.val) + (n - 1) := by omega
        rw [hdiff, Int.add_mul]; omega
      | some n =>
        obtain ⟨hn1, hn2, hxnEq⟩ := hffSpec
        have hn2' : n.val ≤ r.len.val := by omega
        obtain ⟨idxVal, hidxRun, hidxMap⟩ :=
          lm_indexAt_exact r hcon hlenR hoffR hrefR hstepR n hn1 hn2'
        have hidxLen : idxVal.length = x.length := by
          have h1 := congrArg List.length hidxMap
          have hsr := hcon.2.2.2.1
          simp only [List.length_map, lineMathematicalValue, List.length_zipWith, hsr, Nat.min_self] at h1
          omega
        refine ⟨cartesianEq idxVal x, lm_scan_cons_some x f _ l r k ks r.step[k] x[k] f[k] l[k] n raw idxVal
          hcatS heq0 hcatX hcatF hcatL hmake hff hidxRun, ?_⟩
        rw [lm_cartesianEq_iff idxVal x hidxLen, hidxMap]
        constructor
        · intro heq; exact ⟨n.val, hn1, hn2', heq.symm⟩
        · rintro ⟨m, hm1, hm2, hmapEq⟩
          have hgetK := congrArg (fun ys => ys[k]?) hmapEq
          have hb := lm_math_bound r hcon hlenR hoffR hrefR hstepR m hm1 hm2 k hkLt
          have hxk : (x.map (·.val))[k]? = some x[k].val := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hkX]; rfl
          have hmk : (lineMathematicalValue r m)[k]? =
              some (lineSignedResidue (r.ref[k].val + (m - r.offset.val) * r.step[k].val)) := by
            unfold lineMathematicalValue
            rw [List.getElem?_zipWith, List.getElem?_eq_getElem hkLt, List.getElem?_eq_getElem hkS]
          rw [hxk, hmk, rt_lineSignedResidue_eq _ (by omega) (by omega), Option.some.injEq] at hgetK
          have hmn : m = n.val := by
            have heq : (m - 1) * r.step[k].val = (n.val - 1) * r.step[k].val := by
              have hd : m - r.offset.val = (1 - r.offset.val) + (m - 1) := by omega
              rw [hfkEq] at hxnEq
              rw [hd, Int.add_mul] at hgetK
              omega
            have hdiff0 : (m - n.val) * r.step[k].val = 0 := by
              have : (m - n.val) * r.step[k].val = (m - 1) * r.step[k].val - (n.val - 1) * r.step[k].val := by
                rw [← Int.sub_mul]
                exact congrArg (· * r.step[k].val) (by omega)
              omega
            rcases Int.mul_eq_zero.mp hdiff0 with h0 | h0
            · omega
            · exact False.elim (hs0 h0)
          rw [← hmn, hmapEq]

private theorem lm_lineContains_scan (x : CI) (r : CartesianStepRange64) :
    lineContains x r = (do
      if ← CartesianLine.isEmpty r then return false
      let f ← CartesianLine.first r
      let st := JuliaLean.base.range.step_StepRangeLen r
      let l ← CartesianLine.last r
      lm_scan x f st l r (List.range x.length)) := rfl

theorem lineMembershipSpecReasonable_proven : LineMembershipSpecReasonable := by
  intro x r hrank hlenR hoffR hrefR hstepR _ hcon hlenX
  have h1v : (int 1).val = 1 := by decide
  have hisEmp : CartesianLine.isEmpty r = .ok (decide (r.len.val = 0)) := by
    have h0lit : (JInt.lit .i64 0).val = 0 := by decide
    unfold CartesianLine.isEmpty JuliaLean.base.range.isempty_StepRangeLen
    dsimp only [JuliaLean.base.range.JLength.length, JuliaLean.base.range.length_StepRangeLen,
      JuliaLean.base.range.JEq.eq, JuliaLean.base.range.jint, bind, Except.bind, pure, Except.pure]
    rw [scalar7_eqSame, h0lit]
  rw [lm_lineContains_scan, hisEmp]
  simp only [bind, Except.bind]
  by_cases hlen0 : r.len.val = 0
  · simp only [decide_eq_true hlen0, ↓reduceIte, pure, Except.pure, Bool.false_eq_true, false_iff]
    rintro ⟨n, hn1, hn2, _⟩; omega
  · simp only [decide_eq_false hlen0, Bool.false_eq_true, ↓reduceIte]
    have hlenPos : 1 ≤ r.len.val := by have := hcon.1; omega
    obtain ⟨f, hfRun, hfLen, hfMap, hfAt⟩ :=
      lm_unsafeAt_exact r hcon hlenR hoffR hrefR hstepR (int 1) (by rw [h1v]; omega) (by rw [h1v]; omega)
    obtain ⟨l, hlRun, hlLen, _, hlAt⟩ :=
      lm_unsafeAt_exact r hcon hlenR hoffR hrefR hstepR r.len hlenPos (Int.le_refl _)
    have hfirstRun : CartesianLine.first r = .ok f := by
      unfold CartesianLine.first JuliaLean.base.range.first_StepRangeLen
      exact hfRun
    have hlastRun : CartesianLine.last r = .ok l := by
      unfold CartesianLine.last JuliaLean.base.range.last_StepRangeLen
      dsimp only [JuliaLean.base.range.JLength.length, JuliaLean.base.range.length_StepRangeLen,
        JuliaLean.base.range.JUnsafeGetindex.unsafeGetindex, bind, Except.bind]
      exact hlRun
    rw [hfirstRun]; dsimp only [bind, Except.bind]
    rw [hlastRun]; dsimp only [bind, Except.bind]
    rw [h1v] at hfMap
    have hfAt1 : ∀ (k : Nat) (hk : k < r.ref.length),
        (f[k]'(by rw [hfLen]; exact hk)).val =
          r.ref[k].val + (1 - r.offset.val) * (r.step[k]'(by rw [← hcon.2.2.2.1]; exact hk)).val := by
      intro k hk; have := hfAt k hk; rw [h1v] at this; exact this
    obtain ⟨ans, hansRun, hansIff⟩ :=
      lm_scan_spec x f l r hrank hlenR hoffR hrefR hstepR hcon hlenX hlenPos hfLen hfMap hfAt1 hlLen hlAt
        (List.range x.length)
        (fun k hk => by have := List.mem_range.mp hk; omega)
        (fun j hj hnot => False.elim (hnot (List.mem_range.mpr (by omega))))
    rw [hansRun]
    exact hansIff

end LineMembershipProof

/-! ## 18. `multidimensional-region-subset-geometry` (`.proven`) -/

def RegionSubsetGeometryReasonable : Prop :=
  ∀ (a b : Models1Group5.Region64),
    ReasonableRegion a → ReasonableRegion b →
    ReasonableShape (a.map (fun r => (Models1Group5.RangeDependencies.rangeCardinality r : Int))) →
    ReasonableShape (b.map (fun r => (Models1Group5.RangeDependencies.rangeCardinality r : Int))) →
    Models1Group5.RegionDomain a → Models1Group5.RegionDomain b → a.length = b.length →
    ∃ answer : Bool,
      (Models1Group5.regionSubset a b).run = some (.ok answer) ∧
      (answer = true ↔
        ∀ point : CI, Models1Group5.TupleFits point →
          Models1Group5.SetContracts.ContainsPoint a point →
          Models1Group5.SetContracts.ContainsPoint b point)

theorem regionSubsetGeometryReasonable_weaken :
    Models1Group5.SetContracts.RegionSubsetGeometry → RegionSubsetGeometryReasonable :=
  fun h a b _ _ _ _ ha hb hlen => h a b ha hb hlen

section RegionSubsetProof

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group5.RegionSetDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.multidimensional.Models1Group5.SetContracts
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9

private def AxisHas (r : OrdinalRange64) (v : Int) : Prop :=
  ∃ d : Nat, d < rangeCardinality r ∧ v = (rangeFirst r).val + (d : Int) * (rangeStep r).val

private def AxisSub (r s : OrdinalRange64) : Prop :=
  ∀ v : Int, AxisHas r v → AxisHas s v

private theorem rs_shapeTotalLength_fold (dims : List Int) (acc : Nat) :
    dims.foldl (fun a d => a * d.toNat) acc = acc * (dims.map Int.toNat).prod := by
  induction dims generalizing acc with
  | nil => simp
  | cons d ds ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, Nat.mul_assoc]

private theorem rs_shapeTotalLength_card (ranges : Region64) :
    shapeTotalLength (ranges.map (fun r => (rangeCardinality r : Int))) = RegionCardinality ranges := by
  unfold shapeTotalLength RegionCardinality
  rw [rs_shapeTotalLength_fold, Nat.one_mul, List.map_map]
  have hmap : ((fun d : Int => d.toNat) ∘ (fun r => (rangeCardinality r : Int))) = rangeCardinality := by
    funext r; simp
  rw [hmap]

private theorem rs_arrayProductInput_eq (ranges : Region64)
    (hrr : ∀ r ∈ ranges, ReasonableOrdinalRange r) :
    ArrayProductInput ranges = (RegionCardinality ranges : Int) := by
  unfold ArrayProductInput RegionCardinality
  induction ranges with
  | nil => simp
  | cons r rs ih =>
    have hr := hrr r List.mem_cons_self
    have hrs := ih (fun x hx => hrr x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.prod_cons, Int.natCast_mul, hrs]
    congr 1
    cases r with
    | oneTo u =>
      dsimp only
      rw [mix7_oneTo_cardinality u.stop hr.1, Int.toNat_of_nonneg hr.1]
    | unit _ => rfl
    | stepped _ => rfl

private theorem rs_rangeMembership_exact (s : OrdinalRange64) (x : I64)
    (hrc : RangeConstructible s) :
    ∃ b : Bool, rangeMembership x s = .ok b ∧ (b = true ↔ AxisHas s x.val) := by
  have hfitS : TupleFits [s] := by
    unfold TupleFits; change ((1 : Nat) : Int) ≤ 9223372036854775807; decide
  have hfitX : TupleFits [x] := by
    unfold TupleFits; change ((1 : Nat) : Int) ≤ 9223372036854775807; decide
  have hdom : Models1Group5.RegionDomain [s] := ⟨hfitS, fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hrc⟩
  obtain ⟨ans, hrun, hiff⟩ := regionMembershipCorrect_proven [s] [x] hdom hfitX
  unfold regionContains at hrun
  simp only [List.length_singleton, List.zip_cons_cons, List.zip_nil_left,
    List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at hrun
  cases hm : rangeMembership x s with
  | error e => rw [hm] at hrun; cases hrun
  | ok b =>
    rw [hm] at hrun
    have hbeq : b = ans := by
      have := Except.ok.inj hrun
      simpa using this
    subst hbeq
    refine ⟨b, rfl, hiff.trans ?_⟩
    constructor
    · rintro ⟨pos, d, q, hd, hx, hq, _⟩
      exact ⟨d, hd, hx⟩
    · rintro ⟨d, hd, hx⟩
      exact ⟨d, d, 0, hd, hx, rfl, by omega⟩

private theorem rs_rangeIterateFirst_exact (r : OrdinalRange64) :
    rangeIterateFirst r =
      if rangeIsEmpty r then .ok none else .ok (some (rangeFirst r, rangeFirst r)) := by
  unfold rangeIterateFirst JuliaLean.base.range.iterate_OrdinalRange
  dsimp only [JuliaLean.base.range.JIsempty.isempty, JuliaLean.base.range.JFirst.first,
    bind, Except.bind, pure, Except.pure]

private theorem rs_rangeIterateNext_exact (r : OrdinalRange64) (state : I64) :
    rangeIterateNext r state =
      if state.val = (rangeLast r).val then .ok none
      else .ok (some (JuliaLean.base.int.add state (rangeStep r), JuliaLean.base.int.add state (rangeStep r))) := by
  unfold rangeIterateNext JuliaLean.base.range.iterate_OrdinalRange_state
  dsimp only [JuliaLean.base.range.JLast.last, JuliaLean.base.range.JEq.eq,
    JuliaLean.base.range.JStep.step, JuliaLean.base.range.JConvert.convert,
    HAdd.hAdd, bind, Except.bind, pure, Except.pure]
  by_cases h : state.val = (rangeLast r).val
  · simp only [scalar7_eqSame, h, decide_true, ↓reduceIte]
  · simp only [scalar7_eqSame, h, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem rs_subsetLoop_spec (r s : OrdinalRange64)
    (hrcR : RangeConstructible r) (hrR : ReasonableOrdinalRange r)
    (hrcS : RangeConstructible s) :
    ∀ (rem k : Nat) (state : I64),
      k + 1 + rem = rangeCardinality r →
      state.val = (rangeFirst r).val + (k : Int) * (rangeStep r).val →
      ∃ b : Bool,
        JuliaLean.base.reduce.whileLoop
          (fun (st : Option I64) => do
            let item ← match st with
              | none => rangeIterateFirst r
              | some previous => rangeIterateNext r previous
            match item with
            | none => return .inl true
            | some (element, next) =>
              if ← rangeMembership element s then return .inr (some next)
              else return .inl false) (some state) = some (.ok b) ∧
        (b = true ↔ ∀ j : Nat, k < j → j < rangeCardinality r →
          AxisHas s ((rangeFirst r).val + (j : Int) * (rangeStep r).val))
  | 0, k, state, hsum, hstVal => by
    have hpos : 0 < rangeCardinality r := by omega
    have hlast := ctor7_nonempty_last r hrcR hpos
    have hstLast : state.val = (rangeLast r).val := by
      rw [hstVal, hlast]; congr 2; omega
    have hnext : rangeIterateNext r state = .ok none := by
      rw [rs_rangeIterateNext_exact, if_pos hstLast]
    refine ⟨true, ?_, ?_⟩
    · exact whileLoop_done _ _ true (by dsimp only; rw [hnext]; rfl)
    · simp only [true_iff]; intro j hj1 hj2; omega
  | rem + 1, k, state, hsum, hstVal => by
    have ⟨hfR, hsR, hlR, hsneR, _, _⟩ := rt_range_bounds r hrcR hrR
    have hpos : 0 < rangeCardinality r := by omega
    have hlast := ctor7_nonempty_last r hrcR hpos
    have hstNe : state.val ≠ (rangeLast r).val := by
      intro heq
      rw [hstVal, hlast] at heq
      have h0 : (((rangeCardinality r - 1 : Nat) : Int) - (k : Int)) * (rangeStep r).val = 0 := by
        rw [Int.sub_mul]; omega
      rcases Int.mul_eq_zero.mp h0 with hm | hm
      · omega
      · exact hsneR hm
    have hnextV : (JuliaLean.base.int.add state (rangeStep r)).val =
        (rangeFirst r).val + ((k + 1 : Nat) : Int) * (rangeStep r).val := by
      have hidxB := sl_index_between r hrcR (k + 1) (by omega)
      have hstB := sl_index_between r hrcR k (by omega)
      have hvalEq : state.val + (rangeStep r).val =
          (rangeFirst r).val + ((k + 1 : Nat) : Int) * (rangeStep r).val := by
        rw [hstVal, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
      rw [rt_add_val state (rangeStep r) (by omega) (by omega), hvalEq]
    have hnext : rangeIterateNext r state =
        .ok (some (JuliaLean.base.int.add state (rangeStep r), JuliaLean.base.int.add state (rangeStep r))) := by
      rw [rs_rangeIterateNext_exact, if_neg hstNe]
    obtain ⟨bm, hbmRun, hbmIff⟩ := rs_rangeMembership_exact s (JuliaLean.base.int.add state (rangeStep r)) hrcS
    cases bm with
    | false =>
      refine ⟨false, ?_, ?_⟩
      · exact whileLoop_done _ _ false (by
          dsimp only; rw [hnext]
          simp only [bind, Except.bind, hbmRun, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])
      · simp only [Bool.false_eq_true, false_iff]
        intro hall
        have h1 := hall (k + 1) (by omega) (by omega)
        rw [← hnextV] at h1
        exact Bool.false_ne_true (hbmIff.mpr h1)
    | true =>
      have hhasK1 : AxisHas s ((rangeFirst r).val + ((k + 1 : Nat) : Int) * (rangeStep r).val) := by
        rw [← hnextV]; exact hbmIff.mp rfl
      obtain ⟨bt, hbtRun, hbtIff⟩ :=
        rs_subsetLoop_spec r s hrcR hrR hrcS rem (k + 1) (JuliaLean.base.int.add state (rangeStep r)) (by omega) hnextV
      refine ⟨bt, ?_, ?_⟩
      · apply (whileLoop_cont _ _ (some (JuliaLean.base.int.add state (rangeStep r))) ?_).trans hbtRun
        dsimp only
        rw [hnext]
        simp only [bind, Except.bind, hbmRun, ↓reduceIte, pure, Except.pure]
      · rw [hbtIff]
        constructor
        · intro hall j hj1 hj2
          by_cases hjeq : j = k + 1
          · subst hjeq; exact hhasK1
          · exact hall j (by omega) hj2
        · intro hall j hj1 hj2
          exact hall j (by omega) hj2

private theorem rs_subsetByIteration_exact (r s : OrdinalRange64)
    (hrcR : RangeConstructible r) (hrR : ReasonableOrdinalRange r)
    (hrcS : RangeConstructible s) :
    ∃ b : Bool, (subsetByIteration64 r s).run = some (.ok b) ∧ (b = true ↔ AxisSub r s) := by
  unfold subsetByIteration64
  change ∃ b : Bool, JuliaLean.base.reduce.whileLoop _ none = some (.ok b) ∧ _
  by_cases hemp : rangeIsEmpty r = true
  · have hcz := (ctor7_empty_iff r).mp hemp
    have hfirst : rangeIterateFirst r = .ok none := by rw [rs_rangeIterateFirst_exact, hemp]; rfl
    refine ⟨true, ?_, ?_⟩
    · exact whileLoop_done _ _ true (by dsimp only; rw [hfirst]; rfl)
    · simp only [true_iff]
      intro v ⟨d, hd, _⟩; omega
  · have hne : rangeIsEmpty r = false := by cases h : rangeIsEmpty r; rfl; exact False.elim (hemp h)
    have hpos : 0 < rangeCardinality r := by
      cases hc : rangeCardinality r with
      | zero => exact False.elim (hemp ((ctor7_empty_iff r).mpr hc))
      | succ _ => exact Nat.succ_pos _
    have hfirst : rangeIterateFirst r = .ok (some (rangeFirst r, rangeFirst r)) := by
      rw [rs_rangeIterateFirst_exact, hne]; rfl
    obtain ⟨bm, hbmRun, hbmIff⟩ := rs_rangeMembership_exact s (rangeFirst r) hrcS
    cases bm with
    | false =>
      refine ⟨false, ?_, ?_⟩
      · exact whileLoop_done _ _ false (by
          dsimp only; rw [hfirst]
          simp only [bind, Except.bind, hbmRun, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])
      · simp only [Bool.false_eq_true, false_iff]
        intro hsub
        have h0 : AxisHas r (rangeFirst r).val := ⟨0, hpos, by simp⟩
        exact Bool.false_ne_true (hbmIff.mpr (hsub _ h0))
    | true =>
      have hhas0 : AxisHas s (rangeFirst r).val := hbmIff.mp rfl
      obtain ⟨bt, hbtRun, hbtIff⟩ :=
        rs_subsetLoop_spec r s hrcR hrR hrcS (rangeCardinality r - 1) 0 (rangeFirst r)
          (by omega) (by simp)
      refine ⟨bt, ?_, ?_⟩
      · apply (whileLoop_cont _ _ (some (rangeFirst r)) ?_).trans hbtRun
        dsimp only; rw [hfirst]
        simp only [bind, Except.bind, hbmRun, ↓reduceIte, pure, Except.pure]
      · rw [hbtIff]
        constructor
        · intro hall v ⟨d, hd, hv⟩
          subst hv
          cases d with
          | zero => simpa using hhas0
          | succ m => exact hall (m + 1) (by omega) hd
        · intro hsub j _ hj
          exact hsub _ ⟨j, hj, rfl⟩

private theorem rs_unit_axisHas_iff (r : OrdinalRange64)
    (hunit : match r with | .stepped _ => False | _ => True)
    (hrc : RangeConstructible r) (hr : ReasonableOrdinalRange r) (v : Int) :
    AxisHas r v ↔ (rangeFirst r).val ≤ v ∧ v ≤ (rangeLast r).val := by
  have h1v : (int 1).val = 1 := by decide
  have hstep1 : (rangeStep r).val = 1 := by
    cases r with
    | oneTo _ => exact h1v
    | unit _ => exact h1v
    | stepped _ => exact False.elim hunit
  by_cases hcz : rangeCardinality r = 0
  · have hemp := (ctor7_empty_iff r).mpr hcz
    have hfld := ctor7_empty_fields r hrc
    rw [hemp, hstep1] at hfld
    have hlt := of_decide_eq_true hfld.symm
    constructor
    · rintro ⟨d, hd, _⟩; omega
    · intro hv; omega
  · have hpos : 0 < rangeCardinality r := by omega
    have hlast := ctor7_nonempty_last r hrc hpos
    rw [hstep1, Int.mul_one] at hlast
    constructor
    · rintro ⟨d, hd, hv⟩; rw [hstep1, Int.mul_one] at hv; omega
    · rintro ⟨h1, h2⟩
      refine ⟨(v - (rangeFirst r).val).toNat, by omega, ?_⟩
      rw [hstep1, Int.mul_one]; omega

private theorem rs_subsetUnits_exact (r s : OrdinalRange64)
    (hunitR : match r with | .stepped _ => False | _ => True)
    (hunitS : match s with | .stepped _ => False | _ => True)
    (hrcR : RangeConstructible r) (hrR : ReasonableOrdinalRange r)
    (hrcS : RangeConstructible s) (hrS : ReasonableOrdinalRange s)
    (hrunEq : (rangeSubset64 r s).run = (liftRange (subsetUnits r s)).run) :
    ∃ b : Bool, (rangeSubset64 r s).run = some (.ok b) ∧ (b = true ↔ AxisSub r s) := by
  refine ⟨rangeIsEmpty r ||
      (JuliaLean.base.int.le (rangeFirst s) (rangeFirst r) &&
       JuliaLean.base.int.le (rangeLast r) (rangeLast s)), ?_, ?_⟩
  · rw [hrunEq]
    unfold liftRange subsetUnits
      JuliaLean.base.range.issubset_AbstractUnitRange_AbstractUnitRange
    dsimp only [JuliaLean.base.range.JIsempty.isempty, JuliaLean.base.range.JFirst.first,
      JuliaLean.base.range.JLast.last, JuliaLean.base.range.JLe.le,
      ExceptT.run, ExceptT.mk, bind, Except.bind, pure, Except.pure]
    by_cases h1 : rangeIsEmpty r = true
    · simp only [h1, ↓reduceIte, Bool.true_or]
    · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      by_cases h2 : JuliaLean.base.int.le (rangeFirst s) (rangeFirst r) = true
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      · simp only [Bool.eq_false_iff.mpr h2, Bool.not_false, ↓reduceIte, Bool.false_and]
  · simp only [Bool.or_eq_true, Bool.and_eq_true, ctor7_empty_iff, JuliaLean.Proofs.base.int.le_eq, decide_eq_true_eq]
    constructor
    · intro h v hv
      rcases h with h0 | ⟨hf, hl⟩
      · obtain ⟨d, hd, _⟩ := hv; omega
      · have ⟨h1, h2⟩ := (rs_unit_axisHas_iff r hunitR hrcR hrR v).mp hv
        exact (rs_unit_axisHas_iff s hunitS hrcS hrS v).mpr ⟨by omega, by omega⟩
    · intro hsub
      by_cases h0 : rangeCardinality r = 0
      · exact Or.inl h0
      · right
        have hpos : 0 < rangeCardinality r := by omega
        have hfIn : AxisHas r (rangeFirst r).val := ⟨0, hpos, by simp⟩
        have hlIn : AxisHas r (rangeLast r).val :=
          ⟨rangeCardinality r - 1, by omega, ctor7_nonempty_last r hrcR hpos⟩
        have hfS := (rs_unit_axisHas_iff s hunitS hrcS hrS _).mp (hsub _ hfIn)
        have hlS := (rs_unit_axisHas_iff s hunitS hrcS hrS _).mp (hsub _ hlIn)
        exact ⟨hfS.1, hlS.2⟩

private theorem rs_rangeSubset64_exact (r s : OrdinalRange64)
    (hrcR : RangeConstructible r) (hrR : ReasonableOrdinalRange r)
    (hrcS : RangeConstructible s) (hrS : ReasonableOrdinalRange s) :
    ∃ b : Bool, (rangeSubset64 r s).run = some (.ok b) ∧ (b = true ↔ AxisSub r s) := by
  cases r with
  | stepped _ => exact rs_subsetByIteration_exact _ s hrcR hrR hrcS
  | oneTo u =>
    cases s with
    | stepped _ => exact rs_subsetByIteration_exact (.oneTo u) _ hrcR hrR hrcS
    | oneTo w =>
      refine ⟨subsetOneTo u w, rfl, ?_⟩
      unfold subsetOneTo JuliaLean.base.range.issubset_OneTo_OneTo
      dsimp only [JuliaLean.base.range.JLe.le]
      rw [JuliaLean.Proofs.base.int.le_eq, decide_eq_true_eq]
      have h1v : (int 1).val = 1 := by decide
      have hcu : rangeCardinality (.oneTo u) = u.stop.val.toNat := mix7_oneTo_cardinality u.stop hrR.1
      have hcw : rangeCardinality (.oneTo w) = w.stop.val.toNat := mix7_oneTo_cardinality w.stop hrS.1
      constructor
      · intro hle v hv
        have ⟨h1, h2⟩ := (rs_unit_axisHas_iff (.oneTo u) trivial hrcR hrR v).mp hv
        exact (rs_unit_axisHas_iff (.oneTo w) trivial hrcS hrS v).mpr ⟨h1, by
          change v ≤ w.stop.val
          change v ≤ u.stop.val at h2
          omega⟩
      · intro hsub
        by_cases hu0 : u.stop.val = 0
        · have := hrS.1; omega
        · have huPos : 1 ≤ u.stop.val := by have := hrR.1; omega
          have hin : AxisHas (.oneTo u) u.stop.val :=
            (rs_unit_axisHas_iff (.oneTo u) trivial hrcR hrR u.stop.val).mpr
              ⟨by change (int 1).val ≤ u.stop.val; rw [h1v]; exact huPos, Int.le_refl _⟩
          have hw := (rs_unit_axisHas_iff (.oneTo w) trivial hrcS hrS u.stop.val).mp (hsub _ hin)
          exact hw.2
    | unit w =>
      exact rs_subsetUnits_exact (.oneTo u) (.unit w) trivial trivial hrcR hrR hrcS hrS rfl
  | unit u =>
    cases s with
    | stepped _ => exact rs_subsetByIteration_exact (.unit u) _ hrcR hrR hrcS
    | oneTo w =>
      exact rs_subsetUnits_exact (.unit u) (.oneTo w) trivial trivial hrcR hrR hrcS hrS rfl
    | unit w =>
      exact rs_subsetUnits_exact (.unit u) (.unit w) trivial trivial hrcR hrR hrcS hrS rfl

private theorem rs_mapM_subset :
    ∀ (a b : Region64),
      a.length = b.length →
      (∀ r ∈ a, RangeConstructible r) → (∀ r ∈ a, ReasonableOrdinalRange r) →
      (∀ r ∈ b, RangeConstructible r) → (∀ r ∈ b, ReasonableOrdinalRange r) →
      ∃ bs : List Bool,
        ((a.zip b).mapM (fun pair => rangeSubset64 pair.1 pair.2)).run = some (.ok bs) ∧
        (bs.all id = true ↔ ∀ (k : Nat) (r s : OrdinalRange64),
          a[k]? = some r → b[k]? = some s → AxisSub r s)
  | [], [], _, _, _, _, _ => ⟨[], rfl, by simp⟩
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | r :: rs, s :: ss, hlen, hrcA, hrA, hrcB, hrB => by
    obtain ⟨b0, hb0Run, hb0Iff⟩ :=
      rs_rangeSubset64_exact r s (hrcA r List.mem_cons_self) (hrA r List.mem_cons_self)
        (hrcB s List.mem_cons_self) (hrB s List.mem_cons_self)
    obtain ⟨bs, hbsRun, hbsIff⟩ :=
      rs_mapM_subset rs ss (by simp at hlen; exact hlen)
        (fun x hx => hrcA x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrA x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrcB x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrB x (List.mem_cons_of_mem _ hx))
    refine ⟨b0 :: bs, ?_, ?_⟩
    · simp only [List.zip_cons_cons, List.mapM_cons]
      dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, pure, ExceptT.pure]
      dsimp only [ExceptT.run] at hb0Run hbsRun
      rw [hb0Run]
      dsimp only [Option.bind, ExceptT.bindCont]
      rw [hbsRun]
      rfl
    · simp only [List.all_cons, id, Bool.and_eq_true, hb0Iff, hbsIff]
      constructor
      · rintro ⟨h0, ht⟩ k x y hx hy
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
          subst hx hy; exact h0
        | succ k => exact ht k x y hx hy
      · intro hall
        exact ⟨hall 0 r s rfl rfl, fun k x y hx hy => hall (k + 1) x y hx hy⟩

private theorem rs_contains_of_pos_all :
    ∀ (a : Region64) (p : CI),
      a.length = p.length →
      (∀ (k : Nat) (r : OrdinalRange64) (c : I64),
        a[k]? = some r → p[k]? = some c → AxisHas r c.val) →
      ContainsPoint a p
  | [], [], _, _ => ⟨0, rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: rs, c :: cs, hlen, hall => by
    obtain ⟨d, hd, hc⟩ := hall 0 r c rfl rfl
    obtain ⟨q, hq⟩ := rs_contains_of_pos_all rs cs (by simp at hlen; exact hlen)
      (fun k x y hx hy => hall (k + 1) x y hx hy)
    exact ⟨d + rangeCardinality r * q, ⟨d, q, hd, hc, hq, rfl⟩⟩

private theorem rs_contains_to_coord :
    ∀ {a : Region64} {p : CI} {pos : Nat},
      RegionPosition a p pos →
      a.length = p.length ∧
      ∀ (k : Nat) (r : OrdinalRange64) (c : I64),
        a[k]? = some r → p[k]? = some c → AxisHas r c.val
  | [], [], _, _ => ⟨rfl, fun _ _ _ h _ => by cases h⟩
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | r :: rs, c :: cs, _, ⟨d, q, hd, hc, hq, _⟩ => by
    obtain ⟨hl, ht⟩ := rs_contains_to_coord hq
    refine ⟨by simp [hl], ?_⟩
    intro k x y hx hy
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx hy; exact ⟨d, hd, hc⟩
    | succ k => exact ht k x y hx hy

private theorem rs_contains_nonempty {a : Region64} {p : CI} (h : ContainsPoint a p) :
    0 < RegionCardinality a := by
  obtain ⟨pos, hpos⟩ := h
  induction a generalizing p pos with
  | nil => decide
  | cons r rs ih =>
    cases p with
    | nil => exact False.elim hpos
    | cons c cs =>
      obtain ⟨d, q, hd, _, hq, _⟩ := hpos
      unfold RegionCardinality
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (by omega) (ih q hq)

private theorem rs_card_pos_each {a : Region64} (h : 0 < RegionCardinality a) :
    ∀ r ∈ a, 0 < rangeCardinality r := by
  induction a with
  | nil => intro _ hm; cases hm
  | cons r rs ih =>
    unfold RegionCardinality at h
    simp only [List.map_cons, List.prod_cons] at h
    have hrPos : 0 < rangeCardinality r := by
      cases hc : rangeCardinality r
      · rw [hc, Nat.zero_mul] at h; omega
      · omega
    have hrsPos : 0 < RegionCardinality rs := by
      unfold RegionCardinality
      cases hc : (rs.map rangeCardinality).prod
      · rw [hc, Nat.mul_zero] at h; omega
      · exact Nat.zero_lt_succ _
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hrPos
    · exact ih hrsPos x hx'

theorem regionSubsetGeometryReasonable_proven : RegionSubsetGeometryReasonable := by
  intro a b haR hbR haS hbS haD hbD hlen
  obtain ⟨_, _, _, emp, hemp, hempIff⟩ := Models1G5RegionArrayMachineProduct_proven a haD
  have hprodA : ArrayProductInput a = (RegionCardinality a : Int) := rs_arrayProductInput_eq a haR.2
  have hcardLeA : RegionCardinality a ≤ 2 ^ 31 := by
    rw [← rs_shapeTotalLength_card a]; exact haS.2.2
  have hempEq : emp = decide (RegionCardinality a = 0) := by
    rw [hprodA] at hempIff
    by_cases hz : RegionCardinality a = 0
    · rw [decide_eq_true hz]; exact hempIff.mpr (by rw [hz]; decide)
    · rw [decide_eq_false hz]
      cases emp with
      | false => rfl
      | true =>
        have hm := hempIff.mp rfl
        change (RegionCardinality a : Int) % 18446744073709551616 = 0 at hm
        omega
  unfold regionSubset
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, liftRange,
    pure, ExceptT.pure]
  rw [hemp]
  dsimp only [Option.bind, ExceptT.bindCont]
  rw [hempEq]
  by_cases hz : RegionCardinality a = 0
  · rw [decide_eq_true hz]
    refine ⟨true, by simp only [↓reduceIte], ?_⟩
    simp only [true_iff]
    intro pt _ hpt
    have := rs_contains_nonempty hpt; omega
  · rw [decide_eq_false hz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bs, hbsRun, hbsIff⟩ := rs_mapM_subset a b hlen haD.2 haR.2 hbD.2 hbR.2
    refine ⟨bs.all id, ?_, ?_⟩
    · dsimp only [ExceptT.run] at hbsRun
      rw [hbsRun]; rfl
    · rw [hbsIff]
      constructor
      · intro hall pt _ ⟨pos, hpos⟩
        obtain ⟨hptLen, hcoords⟩ := rs_contains_to_coord hpos
        apply rs_contains_of_pos_all b pt (by omega)
        intro k s c hs hc
        have hkLt : k < a.length := by
          cases hle : decide (k < a.length)
          · rw [List.getElem?_eq_none (by have := decide_eq_false_iff_not.mp hle; omega)] at hs; cases hs
          · exact of_decide_eq_true hle
        have haK : a[k]? = some a[k] := List.getElem?_eq_getElem hkLt
        exact hall k a[k] s haK hs c.val (hcoords k a[k] c haK hc)
      · intro hpts k r s haK hbK v ⟨d, hd, hv⟩
        have hkLt : k < a.length := by
          cases hle : decide (k < a.length)
          · rw [List.getElem?_eq_none (by have := decide_eq_false_iff_not.mp hle; omega)] at haK; cases haK
          · exact of_decide_eq_true hle
        have hrMem : r ∈ a := List.mem_of_getElem? haK
        have haxB := sl_index_between r (haD.2 r hrMem) d hd
        have ⟨hfR, _, hlR, _, _, _⟩ := rt_range_bounds r (haD.2 r hrMem) (haR.2 r hrMem)
        let vI64 : I64 := int v
        have hvI64 : vI64.val = v := rt_int_val v (by omega) (by omega)
        let pt : CI := (a.map rangeFirst).set k vI64
        have hptLen : pt.length = a.length := by simp [pt]
        have hptFit : TupleFits pt := by unfold TupleFits; rw [hptLen]; exact haD.1
        have hptInA : ContainsPoint a pt := by
          apply rs_contains_of_pos_all a pt hptLen.symm
          intro j x c hx hc
          by_cases hjk : j = k
          · subst hjk
            have hxr : x = r := Option.some.inj (hx.symm.trans haK)
            have hcv : c = vI64 := by
              have h1 : pt[j]? = some vI64 := by
                dsimp only [pt]
                exact List.getElem?_set_self (by simp [hkLt])
              exact Option.some.inj (hc.symm.trans h1)
            subst hxr hcv
            exact ⟨d, hd, hvI64.trans hv⟩
          · have h1 : pt[j]? = some (rangeFirst x) := by
              simp only [pt, List.getElem?_set_ne (Ne.symm hjk), List.getElem?_map, hx]; rfl
            have hcx : c = rangeFirst x := Option.some.inj (hc.symm.trans h1)
            subst hcx
            exact ⟨0, rs_card_pos_each (by omega) x (List.mem_of_getElem? hx), by simp⟩
        obtain ⟨posB, hposB⟩ := hpts pt hptFit hptInA
        obtain ⟨_, hcoordsB⟩ := rs_contains_to_coord hposB
        have hptK : pt[k]? = some vI64 := by
          dsimp only [pt]
          exact List.getElem?_set_self (by simp [hkLt])
        have hhas := hcoordsB k s vI64 hbK hptK
        rwa [hvI64] at hhas

end RegionSubsetProof

end JuliaLean.Proofs.base.multidimensional.RegistryRTierHelpers
