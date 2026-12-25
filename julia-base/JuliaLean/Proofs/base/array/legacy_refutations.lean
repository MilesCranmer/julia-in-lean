import JuliaLean.Proofs.base.array.getindex
import JuliaLean.Proofs.base.array.deleteat_splice
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.array.LegacyRefutations
open JuliaLean JuliaLean.base.array JuliaLean.Proofs.base.array

/-- The get(A, I, default) index-tuple signature accepts integer index vectors as
well as ranges, so each accepted tuple should produce retained index positions. -/
def TupleVectorsReturnValues : Prop :=
  ∀ (dims : List I) (indices : List (layer4.IndcopyTupleIndex (JuliaLean.base.range.UnitRange I))),
    0 < indices.length → indices.length ≤ dims.length →
    (∀ n ∈ dims, 0 ≤ n.val) → (dims.map Subtype.val).prod < 2 ^ 63 →
    ∃ result, layer4.tupleIndcopy layer4.unitRangeValues layer4.unitRangeFindin layer4.unitRangeSlice dims indices = .ok result

theorem tupleVectorsReturnValues_refuted : ¬ TupleVectorsReturnValues := by
  intro promised
  obtain ⟨result, run⟩ := promised [one] [.vector [one]] (by decide) (by decide)
    (by simp [one, JInt.wrap, wrapInt, IntTy.bits, IntTy.signed]) (by decide)
  change Except.error (JlError.methodError "indcopy") = Except.ok result at run
  cases run

/-- Keeping a valid unassigned reference slot should retain its assignment state. -/
theorem keepatAssignedState_refuted : ¬ KeepatAssignedStateSpec := by
  intro promised
  let layout := MemoryLayoutMetadata.ofRuntime JuliaLean.src.genericmemory_c.boxedDictLayout
  let initial := MutableMemory.initial ([none] : List (Option Unit))
  obtain ⟨next, run, rest⟩ :=
    (promised Unit layout initial [none] (by decide) rfl (by decide)).1
      [one] (by simp) (by simp [one, JInt.wrap, wrapInt, IntTy.bits, IntTy.signed])
  have failure : (((nativeKeepatIndices (layout := layout) 0 [one]).run).run initial).1 =
      Except.error Error.undefinedReference := rfl
  have success := congrArg Prod.fst run
  rw [failure] at success
  cases success

end JuliaLean.Proofs.base.array.LegacyRefutations

namespace JuliaLean.Proofs.base.array.Part2

open JuliaLean JuliaLean.base.array JuliaLean.Reasonable
open JuliaLean.Proofs.base.array
open JuliaLean.src.genericmemory_c (DictLayout unsetCell boxedDictLayout)

private abbrev reasonableNat (n : Nat) : Prop := ReasonableInt (n : Int)

private def reasonableTupleIndex :
    layer4.IndcopyTupleIndex (JuliaLean.base.range.UnitRange I) → Prop
  | .vector xs => reasonableNat xs.length ∧ ∀ x ∈ xs, ReasonableJInt x
  | .range r => ReasonableJInt r.start ∧ ReasonableJInt r.stop

open JuliaLean.Proofs.base.array.LegacyRefutations


def TupleVectorsReturnValuesReasonable : Prop :=
  ∀ (dims : List I) (indices : List (layer4.IndcopyTupleIndex (JuliaLean.base.range.UnitRange I))),
    reasonableNat dims.length → (∀ n ∈ dims, ReasonableJInt n) →
    reasonableNat indices.length → (∀ index ∈ indices, reasonableTupleIndex index) →
    0 < indices.length → indices.length ≤ dims.length →
    (∀ n ∈ dims, 0 ≤ n.val) → (dims.map Subtype.val).prod < 2 ^ 63 →
    ∃ result, layer4.tupleIndcopy layer4.unitRangeValues layer4.unitRangeFindin layer4.unitRangeSlice dims indices = .ok result

theorem TupleVectorsReturnValuesReasonable_weaken :
    TupleVectorsReturnValues → TupleVectorsReturnValuesReasonable := by
  intro h dims indices _ _ _ _ hn hd hp hb
  apply h dims indices hn hd hp hb

theorem TupleVectorsReturnValuesReasonable_refuted : ¬ TupleVectorsReturnValuesReasonable := by
  intro promised
  obtain ⟨result, run⟩ := promised [one] [.vector [one]] (by decide)
    (by intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        subst n; decide) (by decide)
    (by intro index hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        subst index
        refine ⟨by decide, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst x; decide) (by decide) (by decide)
    (by simp [one, JInt.wrap, wrapInt, IntTy.bits, IntTy.signed]) (by decide)
  change Except.error (JlError.methodError "indcopy") = Except.ok result at run
  cases run

private def keepatReasonableMemory {α : Type} (s : MutableMemory α) : Prop :=
  reasonableNat s.memories.length ∧ reasonableNat s.arrays.length ∧
    (∀ slots ∈ s.memories, reasonableNat slots.length) ∧
    ∀ a ∈ s.arrays,
      reasonableNat a.reference.1 ∧ ReasonableJInt a.reference.2 ∧ ReasonableJInt a.size

private def keepatReasonableMetadata (layout : MemoryLayoutMetadata) : Prop :=
  (∀ summary, layout.allocation = some summary → reasonableNat summary.size) ∧
    ReasonableInt layout.runtime.metadata.memoryLayout.size.val ∧
    ReasonableInt layout.runtime.metadata.memoryLayout.firstptr.val

def KeepatAssignedStateSpecReasonable : Prop :=
  ∀ (α : Type) (layout : MemoryLayoutMetadata) (initial : MutableMemory α) (xs : List (Option α)),
    keepatReasonableMetadata layout → keepatReasonableMemory initial → reasonableNat xs.length →
    initial.validVector 0 → initial.contents = xs → xs.length < 2 ^ 62 →
    (∀ indices : List I, reasonableNat indices.length → (∀ i ∈ indices, ReasonableJInt i) →
      indices.Pairwise (fun a b => a.val < b.val) →
      (∀ i ∈ indices, 1 ≤ i.val ∧ i.val ≤ (xs.length : Int)) →
      ∃ next, ((nativeKeepatIndices (layout := layout) 0 indices).run).run initial =
        (.ok (.ok 0), next) ∧ next.validVector 0 ∧
        (next.arrays[0]?.map (fun a => a.size.val)) = some (indices.length : Int) ∧
        next.contents = indices.map (fun i => (xs[(i.val - 1).toNat]?).join)) ∧
    (∀ mask : List Bool, reasonableNat mask.length → mask.length = xs.length →
      ∃ next, ((nativeKeepatMask (layout := layout) 0 mask).run).run initial =
        (.ok (.ok 0), next) ∧ next.validVector 0 ∧
        (next.arrays[0]?.map (fun a => a.size.val)) =
          some (((xs.zip mask).filter (fun p => p.2)).length : Int) ∧
        next.contents = ((xs.zip mask).filter (fun p => p.2)).map Prod.fst) ∧
    (∀ mask : List Bool, reasonableNat mask.length → mask.length < 2 ^ 63 → mask.length ≠ xs.length →
      ((nativeKeepatMask (layout := layout) 0 mask).run).run initial =
        (.ok (.error (.julia .boundsError)), initial))

theorem KeepatAssignedStateSpecReasonable_weaken :
    KeepatAssignedStateSpec → KeepatAssignedStateSpecReasonable := by
  intro h α layout initial xs _ _ _ hv hc hn
  constructor
  · intro indices _ _ hs hi
    apply (h α layout initial xs hv hc hn).1 indices hs hi
  · constructor
    · intro mask _ hm
      apply (h α layout initial xs hv hc hn).2.1 mask hm
    · intro mask _ hm hne
      apply (h α layout initial xs hv hc hn).2.2 mask hm hne

/-- An indexed keep of the only slot reads it even when it does not move. -/
theorem keepatUndefinedSlot_reasonable_witness :
    let layout := MemoryLayoutMetadata.ofRuntime boxedDictLayout
    let initial := MutableMemory.initial ([none] : List (Option Unit))
    let indices : List I := [one]
    keepatReasonableMetadata layout ∧
    keepatReasonableMemory initial ∧
    reasonableNat (initial.contents 0).length ∧ reasonableNat indices.length ∧
    (∀ i ∈ indices, ReasonableJInt i) ∧
    indices.Pairwise (fun i j => i.val < j.val) ∧
    (∀ i ∈ indices, 1 ≤ i.val ∧ i.val ≤ (initial.contents 0).length) ∧
    initial.validVector 0 ∧ initial.contents 0 = [none] ∧
    (((nativeKeepatIndices (layout := layout) 0 indices).run).run initial).1 =
      Except.error Error.undefinedReference := by
  let layout := MemoryLayoutMetadata.ofRuntime boxedDictLayout
  let initial := MutableMemory.initial ([none] : List (Option Unit))
  have hmetadata : keepatReasonableMetadata layout := by
    constructor
    · intro summary hs
      change some (allocationSummary boxedDictLayout) = some summary at hs
      cases hs
      decide
    · constructor <;> decide
  have hmemory : keepatReasonableMemory initial := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro slots hs
      change slots ∈ [([none] : List (Option Unit)) ++ List.replicate 32 none] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst slots
      decide
    · intro a ha
      change a ∈ [⟨(0, one), JInt.wrap .i64 1⟩] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact ⟨by decide, by decide, by decide⟩
  refine ⟨hmetadata, hmemory, by decide, by decide, ?_, by simp, ?_, by decide, rfl, rfl⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    decide
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor <;> decide

theorem KeepatAssignedStateSpecReasonable_refuted : ¬ KeepatAssignedStateSpecReasonable := by
  intro h
  obtain ⟨hm, hs, hx, hn, hi, hp, hb, hv, hc, hf⟩ := keepatUndefinedSlot_reasonable_witness
  obtain ⟨next, run, _⟩ :=
    (h Unit (MemoryLayoutMetadata.ofRuntime boxedDictLayout) (MutableMemory.initial [none])
      [none] hm hs hx hv hc (by decide)).1 [one] hn hi hp hb
  have result := congrArg Prod.fst run
  rw [hf] at result
  cases result

end JuliaLean.Proofs.base.array.Part2

namespace JuliaLean.Proofs.base.array.LegacyRefutations

open JuliaLean.Registry

def entries : List Entry := [
  { id := "multidimcov-get-tuple-vectors", juliaFile := "base/array.jl"
    juliaFns := ["indcopy(sz::Dims, I::Tuple{Vararg{RangeIndex}})",
      "get!(X::AbstractArray, A::AbstractArray, I::RangeVecIntList, default)"]
    statement := "Every nonempty tuple of integer index vectors and ranges accepted by get(A, I, default), with no more indices than dimensions, produces its source and destination index positions."
    source := "base/array.jl:2976; base/abstractarray.jl get! index-tuple signature"
    rprop := some ``JuliaLean.Proofs.base.array.Part2.TupleVectorsReturnValuesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.array.Part2.TupleVectorsReturnValuesReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.array.Part2.TupleVectorsReturnValuesReasonable_refuted,
    status := .refuted, prop := ``TupleVectorsReturnValues, thm := some ``tupleVectorsReturnValues_refuted
    issue := "none found (queries: indcopy; get default tuple of vectors MethodError; RangeVecIntList)"
    notes := "The native indcopy dispatcher rejects the valid tuple ([1],) with MethodError; the range-valued branch is bound to the installed range.jl methods." },
  { id := "multidimcov-keepat-undef", juliaFile := "base/array.jl"
    juliaFns := ["keepat!(a::Vector, inds)", "keepat!(a::Vector, m::AbstractVector{Bool})"]
    statement := "keepat!(a, inds) and keepat!(a, mask) retain the selected slots in order, including unassigned reference slots, and return the modified vector."
    source := "base/array.jl:3104-3154; base/abstractarray.jl _keepat!"
    status := .refuted, prop := ``JuliaLean.Proofs.base.array.KeepatAssignedStateSpec
    thm := some ``keepatAssignedState_refuted
    rprop := some ``JuliaLean.Proofs.base.array.Part2.KeepatAssignedStateSpecReasonable
    rweaken := some ``JuliaLean.Proofs.base.array.Part2.KeepatAssignedStateSpecReasonable_weaken
    rstatus := .refuted
    rthm := some ``JuliaLean.Proofs.base.array.Part2.KeepatAssignedStateSpecReasonable_refuted
    issue := "#54401 and #42065 related (queries: keepat! undef; keepat! UndefRefError; deleteat! keepat! undef)"
    notes := "The native source composition raises UndefRefError for a valid one-slot boxed vector whose kept slot is unassigned." }
]

end JuliaLean.Proofs.base.array.LegacyRefutations
