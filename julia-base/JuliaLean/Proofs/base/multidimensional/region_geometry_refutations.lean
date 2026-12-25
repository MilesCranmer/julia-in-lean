import JuliaLean.Proofs.base.multidimensional.region_geometry

namespace JuliaLean.Proofs.base.multidimensional
section

namespace Models1Group5.Topic9Candidates

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def ctor7_linearCounterInput : Region64 :=
  [.oneTo ⟨int (-9223372036854775808)⟩, .stepped ⟨int 1, int 1, int 1⟩]

def ctor7_linearCounterOutput : LinearIndices64 :=
  ⟨[.unit ⟨int 1, int 0⟩, .unit ⟨int 1, int 1⟩]⟩

theorem ctor7_linearCounterDomain : LinearRegionDomain ctor7_linearCounterInput := by
  constructor
  · decide
  · intro axis ha
    simp only [ctor7_linearCounterInput, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · unfold RangeConstructible
      decide

theorem ctor7_linearCounterRun :
    linearIndicesGeneralStored ctor7_linearCounterInput = .ok ctor7_linearCounterOutput := by
  decide

theorem Models1G5LinearindicesGeneralConstructor_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.LinearGeneralConstructorCorrect := by
  intro h
  have hv := h ctor7_linearCounterInput ctor7_linearCounterDomain
    ⟨.stepped ⟨int 1, int 1, int 1⟩, by exact List.mem_cons_of_mem _ (List.mem_cons_self), by intro hf; exact hf⟩
  rw [ctor7_linearCounterRun] at hv
  have hs := hv.2.2.1
  have hn : LinearShapeValue ctor7_linearCounterOutput.indices ≠
      LinearShapeValue ctor7_linearCounterInput := by decide
  exact hn hs

def scalar7_declaredRegion : Region64 := [.oneTo ⟨int (-9223372036854775808)⟩]

theorem scalar7_declaredDomain : RegionDomain scalar7_declaredRegion := by
  constructor
  · unfold TupleFits
    decide
  · intro axis h
    simp only [scalar7_declaredRegion, List.mem_singleton] at h
    subst axis
    trivial

theorem scalar7_declaredGet :
    regionScalarGet scalar7_declaredRegion [int 1] = .ok [int 1] := by
  decide

theorem Models1G5RegionScalarDeclaredAxes_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionScalarAccessRespectsDeclaredAxes := by
  intro claim
  have h := claim scalar7_declaredRegion [int 1] scalar7_declaredDomain rfl
  rw [scalar7_declaredGet] at h
  change DeclaredAxisMember (.oneTo ⟨int (-9223372036854775808)⟩) (int 1) ∧ True at h
  rcases h.1 with ⟨count, hcount, _, hupper⟩
  change count = int (-9223372036854775808) at hcount
  subst count
  exact (by decide : ¬ (int 1).val ≤ (int (-9223372036854775808)).val) hupper

def scalar7_fullRegion : Region64 :=
  [.unit ⟨int (-9223372036854775808), int 9223372036854775807⟩]

def scalar7_zeroRegion : Region64 := [.unit ⟨int 0, int 0⟩]

theorem scalar7_fullDomain : RegionDomain scalar7_fullRegion := by
  constructor
  · unfold TupleFits
    decide
  · intro axis h
    simp only [scalar7_fullRegion, List.mem_singleton] at h
    subst axis
    unfold RangeConstructible
    decide

theorem scalar7_zeroDomain : RegionDomain scalar7_zeroRegion := by
  constructor
  · unfold TupleFits
    decide
  · intro axis h
    simp only [scalar7_zeroRegion, List.mem_singleton] at h
    subst axis
    unfold RangeConstructible
    decide

theorem scalar7_fullSubset :
    (regionSubset scalar7_fullRegion scalar7_zeroRegion).run = some (.ok true) := by
  decide

theorem scalar7_fullPoint :
    SetContracts.ContainsPoint scalar7_fullRegion [int (-9223372036854775808)] := by
  refine ⟨0, 0, 0, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rfl
  · rfl

theorem scalar7_notZeroPoint :
    ¬ SetContracts.ContainsPoint scalar7_zeroRegion [int (-9223372036854775808)] := by
  rintro ⟨position, digit, tailPosition, hdigit, hcoordinate, htail, hposition⟩
  have hd : digit < 1 := hdigit
  have hz : digit = 0 := by omega
  subst digit
  exact (by decide : ¬ (int (-9223372036854775808)).val =
    (rangeFirst (.unit ⟨int 0, int 0⟩)).val + (0 : Int) *
      (rangeStep (.unit ⟨int 0, int 0⟩)).val) hcoordinate

theorem Models1G5RegionSubsetGeometry_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.SetContracts.RegionSubsetGeometry := by
  intro claim
  rcases claim scalar7_fullRegion scalar7_zeroRegion scalar7_fullDomain scalar7_zeroDomain rfl with
    ⟨answer, hrun, hspec⟩
  rw [scalar7_fullSubset] at hrun
  cases hrun
  exact scalar7_notZeroPoint (hspec.mp rfl [int (-9223372036854775808)] (by unfold TupleFits; decide) scalar7_fullPoint)

def slice7_source : OrdinalRange64 :=
  .stepped ⟨int (-9223372036854775808), int 4611686018427387904, int 0⟩

def slice7_selector : OrdinalRange64 :=
  .stepped ⟨int 1, int 2, int 3⟩

def slice7_empty : OrdinalRange64 :=
  .stepped ⟨int (-9223372036854775808), int (-9223372036854775808),
    int (-9223372036854775807)⟩

theorem slice7_source_domain : RegionDomain [slice7_source] := by
  constructor
  · unfold TupleFits
    decide
  · intro axis h
    simp only [List.mem_singleton] at h
    subst axis
    unfold slice7_source RangeConstructible
    decide

theorem slice7_selector_domain : RegionDomain [slice7_selector] := by
  constructor
  · unfold TupleFits
    decide
  · intro axis h
    simp only [List.mem_singleton] at h
    subst axis
    unfold slice7_selector RangeConstructible
    decide

theorem slice7_selectors_domain : SliceSelectorDomain [.ordinal slice7_selector] := by
  constructor
  · unfold TupleFits
    decide
  · intro selector h
    simp only [List.mem_singleton] at h
    subst selector
    exact slice7_selector_domain.2 slice7_selector (by simp only [List.mem_singleton])

theorem slice7_select_result :
    regionSelect [slice7_source] [.ordinal slice7_selector] =
      .ok (.region [slice7_empty]) := by
  decide

theorem slice7_region_result :
    regionSliceRegion [slice7_source] [slice7_selector] = .ok [slice7_empty] := by
  decide

theorem slice7_geometry_impossible :
    ¬ SliceRegionGeometry [slice7_source] [.ordinal slice7_selector] [slice7_empty] := by
  intro geometry
  obtain ⟨axis, haxis, hgeometry⟩ := geometry.2.2 0 slice7_source
    (.ordinal slice7_selector) rfl rfl
  have heq : slice7_empty = axis := Option.some.inj haxis
  rw [← heq] at hgeometry
  have hcount : rangeCardinality slice7_empty = rangeCardinality slice7_selector :=
    hgeometry.2.1
  exact (by decide : rangeCardinality slice7_empty ≠ rangeCardinality slice7_selector) hcount

theorem Models1G5RegionView_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionViewCorrect := by
  intro claim
  have h := (claim [slice7_source] [.ordinal slice7_selector]
    slice7_source_domain slice7_selectors_domain rfl).1
  rw [slice7_select_result] at h
  exact slice7_geometry_impossible h.2.2

theorem Models1G5RegionSelectorSlicing_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionSelectorSlicingCorrect := by
  intro claim
  have h := (claim [slice7_source] [slice7_selector]
    slice7_source_domain slice7_selector_domain rfl).1
  rw [slice7_region_result] at h
  exact slice7_geometry_impossible h.2

def rev7_badAxis : OrdinalRange64 :=
  .stepped ⟨int 0, int (-9223372036854775808), int (-9223372036854775808)⟩

def rev7_emptyAxis : OrdinalRange64 :=
  .stepped ⟨int (-9223372036854775808), int (-9223372036854775808),
    int (-9223372036854775807)⟩

def rev7_unitAxis : OrdinalRange64 := .unit ⟨int 1, int 1⟩
def rev7_reversedUnitAxis : OrdinalRange64 := .stepped ⟨int 1, int (-1), int 1⟩
def rev7_dimOne : JuliaLean.base.tuple.Index := .integer .i64 (int 1)
def rev7_dimTwo : JuliaLean.base.tuple.Index := .integer .i64 (int 2)

 theorem rev7_bad_domain : RegionDomain [rev7_badAxis] := by
  constructor
  · change (1 : Int) ≤ IntTy.max .i64
    decide
  · intro axis h
    have heq := List.mem_singleton.mp h
    subst axis
    unfold RangeConstructible rev7_badAxis
    decide
 theorem rev7_bad_domain_two : RegionDomain [rev7_badAxis, rev7_unitAxis] := by
  constructor
  · change (2 : Int) ≤ IntTy.max .i64
    decide
  · intro axis h
    rcases List.mem_cons.mp h with h | h
    · subst axis
      unfold RangeConstructible rev7_badAxis
      decide
    · have heq := List.mem_singleton.mp h
      subst axis
      unfold RangeConstructible rev7_unitAxis
      decide

 theorem rev7_reversed_all :
    reverseRegionAll [rev7_badAxis] = .ok [rev7_emptyAxis] := by decide

 theorem rev7_reversed_dimension :
    reverseRegionDimension [rev7_badAxis] rev7_dimOne = .ok [rev7_emptyAxis] := by decide

 theorem rev7_reversed_dimensions :
    reverseRegionDimensions [rev7_badAxis, rev7_unitAxis] [rev7_dimOne, rev7_dimTwo] =
      .ok [rev7_emptyAxis, rev7_reversedUnitAxis] := by decide

 theorem rev7_reversed_single_tuple :
    reverseRegionSingleTuple [rev7_badAxis] rev7_dimOne = .ok [rev7_emptyAxis] := by decide

 theorem rev7_first_axis_contradiction (tail1 tail2 : Region64) (dims : List Int) :
    ¬ RegionSequenceReversal (rev7_badAxis :: tail1) (rev7_emptyAxis :: tail2) dims := by
  intro h
  obtain ⟨axis, haxis, hrel⟩ := h.2.2 0 rev7_badAxis rfl
  have heq : rev7_emptyAxis = axis := Option.some.inj haxis
  rw [← heq] at hrel
  exact (by decide : rangeCardinality rev7_emptyAxis ≠ rangeCardinality rev7_badAxis) hrel.1

 theorem Models1G5ReverseRegionAll_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionReverseAllCorrect := by
  intro h
  have hx := h [rev7_badAxis] rev7_bad_domain
  rw [rev7_reversed_all] at hx
  exact rev7_first_axis_contradiction [] [] _ hx

 theorem Models1G5ReverseRegionDimension_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionReverseDimensionCorrect := by
  intro h
  have hx := h [rev7_badAxis] rev7_dimOne rev7_bad_domain
  rw [rev7_reversed_dimension] at hx
  exact rev7_first_axis_contradiction [] [] _ hx.2

 theorem Models1G5ReverseRegionDimensions_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionReverseDimensionsCorrect := by
  intro h
  have hx := h [rev7_badAxis, rev7_unitAxis] [rev7_dimOne, rev7_dimTwo]
    rev7_bad_domain_two (by change (2 : Int) ≤ IntTy.max .i64; decide)
  rw [rev7_reversed_dimensions] at hx
  exact rev7_first_axis_contradiction [rev7_unitAxis] [rev7_reversedUnitAxis] _ hx.2

 theorem Models1G5ReverseRegionSingleTuple_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionReverseSingleTupleCorrect := by
  intro h
  have hx := h [rev7_badAxis] rev7_dimOne rev7_bad_domain rfl
  rw [rev7_reversed_single_tuple] at hx
  exact rev7_first_axis_contradiction [] [] _ hx.2


end Models1Group5.Topic9Candidates

end

end JuliaLean.Proofs.base.multidimensional

namespace JuliaLean.Derived.Topic11.Group13
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9Candidates

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def region13_wrapping_line : CartesianStepRange64 :=
  { ref := [int 9223372036854775807]
    step := [int 1]
    len := int 2
    offset := int 1 }

theorem region13_wrapping_line_domain :
    CartesianLineConstructible region13_wrapping_line := by
  unfold CartesianLineConstructible region13_wrapping_line
  decide

set_option maxHeartbeats 1000000 in
theorem region13_wrapping_line_run :
    lineContains [int 9223372036854775807] region13_wrapping_line = .ok false := by
  decide

theorem MultidimensionalCartesianLineMembership_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.lineMembershipSpec := by
  intro h
  have hx := h [int 9223372036854775807] region13_wrapping_line
    region13_wrapping_line_domain rfl
  rw [region13_wrapping_line_run] at hx
  have hm : ∃ n : Int, 1 ≤ n ∧ n ≤ region13_wrapping_line.len.val ∧
      [int 9223372036854775807].map (fun coordinate => coordinate.val) =
        lineMathematicalValue region13_wrapping_line n :=
    ⟨1, by decide, by decide, by decide⟩
  have hf : false = true := hx.mpr hm
  cases hf

theorem MultidimensionalRegionSlicing_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionSlicingCorrect := by
  intro claim
  have h := claim [slice7_source] [.ordinal slice7_selector]
    slice7_source_domain slice7_selectors_domain rfl
  have hr := slice7_region_result
  change regionSlice [slice7_source] [.ordinal slice7_selector] =
    .ok [slice7_empty] at hr
  rw [hr] at h
  exact slice7_geometry_impossible h.2

def intersection13_left : Region64 :=
  [.stepped ⟨int (-9223372036854775807), int 2, int (-9223372036854775808)⟩]
def intersection13_right : Region64 :=
  [.stepped ⟨int 0, int 2, int 0⟩]
def intersection13_output : Region64 :=
  [.stepped ⟨int (-9223372036854775807), int 2, int 9223372036854775807⟩]

theorem intersection13_left_domain : RegionDomain intersection13_left := by
  constructor
  · unfold TupleFits intersection13_left
    decide
  · intro axis h
    simp only [intersection13_left, List.mem_singleton] at h
    subst axis
    unfold RangeConstructible
    decide

theorem intersection13_right_domain : RegionDomain intersection13_right := by
  constructor
  · unfold TupleFits intersection13_right
    decide
  · intro axis h
    simp only [intersection13_right, List.mem_singleton] at h
    subst axis
    unfold RangeConstructible
    decide

theorem intersection13_run :
    (regionIntersect intersection13_left intersection13_right).run =
      some (.ok intersection13_output) := by
  decide

theorem intersection13_output_point :
    SetContracts.ContainsPoint intersection13_output [int (-9223372036854775807)] := by
  refine ⟨0, 0, 0, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rfl
  · rfl

theorem intersection13_left_no_point :
    ¬ SetContracts.ContainsPoint intersection13_left [int (-9223372036854775807)] := by
  rintro ⟨position, digit, tailPosition, hdigit, hcoordinate, htail, hposition⟩
  have hzero : digit < 0 := hdigit
  exact Nat.not_lt_zero _ hzero

theorem MultidimensionalRegionIntersectionGeometry_refuted :
    ¬ JuliaLean.Proofs.base.multidimensional.Models1Group5.SetContracts.RegionIntersectionGeometry := by
  intro claim
  have h := claim intersection13_left intersection13_right
    intersection13_left_domain intersection13_right_domain rfl
  rw [intersection13_run] at h
  exact intersection13_left_no_point
    ((h.2.2 [int (-9223372036854775807)] (by unfold TupleFits; decide)).mp
      intersection13_output_point).1

end JuliaLean.Derived.Topic11.Group13
