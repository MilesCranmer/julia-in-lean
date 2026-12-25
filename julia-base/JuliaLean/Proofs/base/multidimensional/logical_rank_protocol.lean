import JuliaLean.Proofs.base.multidimensional.logical_iteration

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry
namespace Models1Group6
/-!
Independent value-level invariant of the rank/traversal partial. Missing
bounded Core tuple/splat construction can fail before a later rank check, so
this does not guarantee Julia success or first exception for oversized output.
-/

namespace RankProtocol

open JuliaLean.base.multidimensional.Models1Group6

/-- Independent dimensional contribution: a fixed number of tuple slots, or a
raw rank that the source must validate. This is metadata, not executable tuple
construction or a copied recursive rank algorithm.
-/
inductive Contribution where
  | fixed (count : Nat)
  | checked (rank : TypeRank)

/-- Input dimensions consumed by a source index's type. Cartesian element rank
and array rank are deliberately different. Ordinary and Bool arrays contribute
one regardless of their own raw rank metadata.
Source: base/multidimensional.jl:792-799; manual/arrays.md:739-741,803-824.
-/
def InputContribution : IndexMetadata → Contribution
  | .cartesian coordinates => .fixed coordinates.length
  | .cartesianArray _ rank => .checked rank
  | _ => .fixed 1

/-- Result dimensions retained by a source index's type. Bool mask rank remains
ignored; Cartesian scalar indices contribute no result dimension.
Source: base/multidimensional.jl:803-809; manual/arrays.md:534-547,880-883.
-/
def OutputContribution : IndexMetadata → Contribution
  | .colon | .boolArray _ => .fixed 1
  | .array rank | .cartesianArray rank _ => .checked rank
  | _ => .fixed 0

/-- The two independently observable source rank-validation failure classes. -/
inductive Failure where
  | nonInt
  | negative

/-- Whether a metadata requirement is the source's first failure candidate.
The test uses mathematical sign on an already typed machine value; it performs
neither tuple construction nor recursive source execution.
Source: base/ntuple.jl:66.
-/
def Fails : Contribution → Option Failure
  | .fixed _ => none
  | .checked .other => some .nonInt
  | .checked (.machineInt value) =>
      if value.val < 0 then some .negative else none

/-- Mathematical number of promised output markers for a valid requirement.
Invalid requirements have no promised count; this helper's zero extension is
never used by the successful-case contract when a failure candidate exists.
-/
def Count : Contribution → Nat
  | .fixed count => count
  | .checked (.machineInt value) => value.val.toNat
  | .checked .other => 0

/-- Match the actual error's class, without assuming its cause or message text. -/
def HasFailureClass : Error → Failure → Prop
  | .typeError, .nonInt => True
  | .argumentError _, .negative => True
  | _, _ => False

/-- Independent aggregate contract. The first failing metadata requirement in
source order determines the exception class. With none, every output marker
is true and the marker count is the sum of the static per-type contributions.
No recursive source body, marker list, or assumed callee law is used as the
expected result. Invalid rank tags ignored by dispatch contribute no failure.
-/
def OutcomeCorrect (requirements : List Contribution) (actual : Result (List Bool)) : Prop :=
  match (requirements.filterMap Fails).head? with
  | some failure =>
      ∃ error, actual = .error error ∧ HasFailureClass error failure
  | none =>
      ∃ markers, actual = .ok markers ∧
        markers.length = (requirements.map Count).sum ∧
        ∀ marker ∈ markers, marker = true

end RankProtocol

/-- Value-level partial rank-metadata contract, including every raw type-parameter tag,
negative native rank, non-Int rank, zero rank, zero-dimensional CartesianIndex,
and distinction between array rank and Cartesian element rank. Only the actual
argument/coordinate tuple representation is required to be constructible;
there is no successful-rank premise. Both optional-generated source paths are
quantified. Within this partial model the first relevant rank error wins before
tail recursion. Bounded Core tuple/splat construction is missing, so this does
not claim Julia must construct an oversized marker tuple or reach a later error.
Source: base/multidimensional.jl:792-809; base/ntuple.jl:65-72.
-/
def IndexRankAccountingCorrect : Prop :=
  ∀ (indices : JuliaLean.base.multidimensional.Models1Group6.IndexMetadataTuple)
    (generated : Bool),
    RankProtocol.OutcomeCorrect (indices.items.map RankProtocol.InputContribution)
      (JuliaLean.base.multidimensional.Models1Group6.indexNdims indices generated) ∧
    RankProtocol.OutcomeCorrect (indices.items.map RankProtocol.OutputContribution)
      (JuliaLean.base.multidimensional.Models1Group6.indexDimsum indices generated)


end Models1Group6
section

namespace Models1Group6.Topic9

section LogicalRankWork

open JuliaLean JuliaLean.C JuliaLean.base.int JuliaLean.base.reduce JuliaLean.base.multidimensional

open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogical

theorem lr_trueCount_eq (xs : List Bool) : TrueCount xs = xs.countP id := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simpa [TrueCount, List.countP_cons, Nat.add_comm] using ih

theorem lr_countMask_eq (storage : ArrayBool) :
    NativeLogical.countMask storage =
      .ok (JInt.wrap .i64 (TrueCount storage.elements : Int)) := by
  cases storage with
  | mk xs =>
    rw [lr_trueCount_eq]
    change _simple_count_bool_array
      (add_sum_small id (JuliaLean.base.int.ofBool .i64) JuliaLean.base.int.add)
      JuliaLean.base.int.add
      (add_sum_small id (JuliaLean.base.int.ofBool .i64) JuliaLean.base.int.add)
      (fun n => .ok (JuliaLean.base.int.remT .i64 n)) ⟨xs⟩ (int 0) = _
    simpa only [show (int 0).val = 0 from rfl, Int.zero_add] using
      JuliaLean.Proofs.base.reduce.boolArrayCount_int64 xs (int 0)

theorem lr_fields_eq {Handle : Type} {rank : Nat} (mask : NativeLogical.Mask Handle rank) :
    NativeLogical.fields mask =
      .ok ⟨mask.handle, JInt.wrap .i64 (TrueCount mask.storage.elements : Int)⟩ := by
  unfold NativeLogical.fields logicalInner
  rw [lr_countMask_eq]
  rfl

theorem lr_count_fits {Handle : Type} {rank : Nat} (mask : NativeLogical.Mask Handle rank)
    (hm : MaskRepresentation mask) :
    wrapInt .i64 (TrueCount mask.storage.elements : Int) =
      (TrueCount mask.storage.elements : Int) := by
  apply wrapInt_of_inRange
  have hc : TrueCount mask.storage.elements ≤ mask.storage.elements.length :=
    List.length_filter_le _ _
  have h0 : (0 : Int) ≤ (TrueCount mask.storage.elements : Int) := Int.natCast_nonneg _
  have hlen := hm.2.1
  constructor
  · exact Int.le_trans (by decide) h0
  · omega

theorem lr_inner_result {Handle Other : Type} {rank : Nat}
    (mask : NativeLogical.Mask Handle rank) (elementType : NativeLogical.ElementType Other)
    (hm : MaskRepresentation mask) :
    ConstructorResult mask elementType (NativeLogical.inner elementType mask) := by
  unfold NativeLogical.inner NativeLogical.pack
  rw [lr_fields_eq]
  refine ⟨⟨elementType, rank, ⟨mask.handle,
    JInt.wrap .i64 (TrueCount mask.storage.elements : Int)⟩⟩,
    rfl, rfl, rfl, rfl, ?_, rfl⟩
  exact lr_count_fits mask hm

theorem Models1G6NativeLogicalInner_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogical.InnerCorrect := by
  intro Handle Other rank mask elementType hm _
  exact lr_inner_result mask elementType hm

theorem Models1G6NativeLogicalVector_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogical.VectorCorrect := by
  intro Handle Other mask hm
  exact lr_inner_result mask .machineInt hm

theorem Models1G6NativeLogicalArray_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogical.ArrayCorrect := by
  intro Handle Other rank mask hm
  exact lr_inner_result mask (.cartesian rank) hm

theorem Models1G6NativeLogicalExplicitInt_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogical.ExplicitIntCorrect := by
  intro Handle Other rank mask hm
  exact lr_inner_result mask .machineInt hm

theorem Models1G6NativeLogicalLinear_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIndices.LinearStyleCorrect := by
  intro A Handle Other rank array mask hm
  exact lr_inner_result mask .machineInt hm

theorem Models1G6NativeLogicalDefault_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIndices.DefaultStyleCorrect := by
  intro Target Handle Other rank array mask hm
  unfold NativeLogicalIndices.defaultStyle maybeLinearLogicalDefault
    NativeLogicalIndices.toIndexArray JuliaLean.base.indices.to_index_AbstractArray_Bool
    NativeLogicalIndices.defaultConstructor
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIndices.DefaultElement
  by_cases hr : rank = 1
  · subst rank
    simp only [dite_true, if_true]
    exact lr_inner_result mask .machineInt hm
  · simp only [hr, dite_false, if_false]
    exact lr_inner_result mask (.cartesian rank) hm

theorem Models1G6NativeLogicalSingleton_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIndices.SingletonLinearCorrect := by
  intro Target Handle Other rank array mask hm
  have hc := lr_inner_result (Other := Other) mask .machineInt hm
  obtain ⟨value, heq, hrest⟩ := hc
  refine ⟨value, ?_, value, rfl, hrest⟩
  change (do return [← NativeLogical.inner .machineInt mask]) = .ok [value]
  rw [heq]
  rfl

open JuliaLean.Proofs.base.multidimensional.Models1Group6.RankProtocol

theorem lr_le_i64 (left right : I64) :
    JuliaLean.base.int.le left right = decide (left.val ≤ right.val) := by
  change decide ((fromJInt (widenTo .i64 left)).toInt ≤
    (fromJInt (widenTo .i64 right)).toInt) = _
  rw [JuliaLean.Proofs.base.int.fromJInt_toInt _ rfl, JuliaLean.Proofs.base.int.fromJInt_toInt _ rfl]
  change decide (wrapInt .i64 left.val ≤ wrapInt .i64 right.val) = _
  rw [JuliaLean.Proofs.base.int.wrapInt_val, JuliaLean.Proofs.base.int.wrapInt_val]

theorem lr_ntuple_machine (value : I64) (generated : Bool) :
    ntupleTrueTypeRank (.machineInt value) generated =
      if value.val < 0 then
        .error (.argumentError ("tuple length should be ≥ 0, got " ++ toString value.val))
      else .ok (List.replicate value.val.toNat true) := by
  have hz : (int 0).val = 0 := rfl
  by_cases hn : value.val < 0
  · have hnon : ¬ 0 ≤ value.val := by omega
    simp only [ntupleTrueTypeRank, assertTypeRank, bind, Except.bind,
      lr_le_i64, hz, hnon, decide_false, Bool.not_false, ite_true, hn]
    rfl
  · have hnon : 0 ≤ value.val := by omega
    cases generated <;>
      simp [ntupleTrueTypeRank, assertTypeRank, lr_le_i64, hz, hn, hnon,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
        List.map_map, List.map_const', List.length_range]

def lr_requirementValue (generated : Bool) : Contribution → Result (List Bool)
  | .fixed count => .ok (List.replicate count true)
  | .checked rank => ntupleTrueTypeRank rank generated

theorem lr_requirement_spec (generated : Bool) (contribution : Contribution) :
    match Fails contribution with
    | some failure => ∃ error, lr_requirementValue generated contribution = .error error ∧
        HasFailureClass error failure
    | none => lr_requirementValue generated contribution =
        .ok (List.replicate (Count contribution) true) := by
  cases contribution with
  | fixed count => rfl
  | checked rank =>
    cases rank with
    | other => exact ⟨.typeError, rfl, trivial⟩
    | machineInt value =>
      rw [Fails]
      by_cases hn : value.val < 0
      · rw [if_pos hn]
        exact ⟨.argumentError ("tuple length should be ≥ 0, got " ++ toString value.val),
          by simpa only [lr_requirementValue, lr_ntuple_machine, if_pos hn], trivial⟩
      · rw [if_neg hn]
        simpa only [lr_requirementValue, Count, lr_ntuple_machine, if_neg hn]

def lr_rankRun (generated : Bool) : List Contribution → Result (List Bool)
  | [] => .ok []
  | contribution :: rest => do
      let first ← lr_requirementValue generated contribution
      let tail ← lr_rankRun generated rest
      return first ++ tail

theorem lr_rankRun_spec (generated : Bool) (requirements : List Contribution) :
    OutcomeCorrect requirements (lr_rankRun generated requirements) := by
  induction requirements with
  | nil => exact ⟨[], rfl, rfl, by intro marker hmem; cases hmem⟩
  | cons contribution rest ih =>
    have hc := lr_requirement_spec generated contribution
    cases hf : Fails contribution with
    | some failure =>
      simp only [hf] at hc
      obtain ⟨error, herror, hclass⟩ := hc
      simp only [OutcomeCorrect, List.filterMap_cons, hf, List.head?_cons]
      refine ⟨error, ?_, hclass⟩
      rw [lr_rankRun, herror]
      rfl
    | none =>
      simp only [hf] at hc
      simp only [OutcomeCorrect, List.filterMap_cons, hf] at ih ⊢
      cases ht : (List.filterMap Fails rest).head? with
      | some failure =>
        simp only [ht] at ih ⊢
        obtain ⟨error, herror, hclass⟩ := ih
        refine ⟨error, ?_, hclass⟩
        rw [lr_rankRun, hc, herror]
        rfl
      | none =>
        simp only [ht] at ih ⊢
        obtain ⟨markers, hmarkers, hlength, htrue⟩ := ih
        refine ⟨List.replicate (Count contribution) true ++ markers, ?_, ?_, ?_⟩
        · rw [lr_rankRun, hc, hmarkers]
          rfl
        · simp only [List.length_append, List.length_replicate, hlength,
            List.map_cons, List.sum_cons]
        · intro marker hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact (List.mem_replicate.mp hmem).2
          · exact htrue marker hmem

theorem lr_ndims_run (indices : List IndexMetadata) (generated : Bool) :
    indexNdimsAux generated indices =
      lr_rankRun generated (indices.map InputContribution) := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    cases head <;>
      simp only [indexNdimsAux, List.map_cons, InputContribution,
        lr_rankRun, lr_requirementValue, indexNdimsCartesian, indexNdimsEmpty,
        indexNdimsScalar, List.map_const', List.append_nil, ih] <;>
      rfl

theorem lr_dimsum_run (indices : List IndexMetadata) (generated : Bool) :
    indexDimsumAux generated indices =
      lr_rankRun generated (indices.map OutputContribution) := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    cases head <;>
      simp only [indexDimsumAux, List.map_cons, OutputContribution,
        lr_rankRun, lr_requirementValue, indexDimsumScalar, indexDimsumColon,
        indexDimsumMask, ih] <;>
      rfl

theorem Models1G6IndexRankAccounting_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.IndexRankAccountingCorrect := by
  intro indices generated
  constructor
  · unfold indexNdims
    rw [lr_ndims_run]
    exact lr_rankRun_spec generated _
  · unfold indexDimsum
    rw [lr_dimsum_run]
    exact lr_rankRun_spec generated _

end LogicalRankWork

end Models1Group6.Topic9

end
end JuliaLean.Proofs.base.multidimensional
