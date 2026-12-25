import JuliaLean.base.threadingconstructs
import JuliaLean.base.range
import JuliaLean.Registry.Types
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.threadingconstructs

open JuliaLean JuliaLean.base.threadingconstructs

private def readIndex (axis : JuliaLean.base.range.UnitRange JInt64) (index : JInt64) :
    JuliaLean.base.locks_mt.M JlError (List JInt64) Unit := fun reads =>
  if axis.start.val ≤ index.val ∧ index.val ≤ axis.stop.val then
    some (.ok ((), reads ++ [index]))
  else some (.error (.boundsError, reads ++ [index]))

private def unitComprehension : Comprehension JlError (List JInt64)
    (JuliaLean.base.range.UnitRange JInt64) Unit Bool where
  isEmpty := fun axis => pure (decide (axis.stop.val < axis.start.val))
  promoteTypejoinUnion := fun _ => pure true
  elementType := fun _ => pure false
  sameType := fun a b => a == b
  similar := fun axis _ => pure axis
  concreteType := id
  first := fun axis => readIndex axis axis.start
  firstIndex := fun axis => pure axis.start
  lastIndex := fun axis => pure axis.stop
  getInbounds := readIndex
  typeOf := fun _ => true
  isa := fun _ tag => tag
  promoteTypejoin := fun a b => pure (a || b)
  copyTo := fun out _ => pure out

def ComprehensionWidenAccessesInBounds : Prop :=
  ∀ (axis : JuliaLean.base.range.UnitRange JInt64) (tag : Bool),
    match comprehensionResult unitComprehension axis tag [] with
    | none => True
    | some (.ok (_, reads)) | some (.error (_, reads)) =>
      ∀ index ∈ reads, axis.start.val ≤ index.val ∧ index.val ≤ axis.stop.val

private def extremeAxis : JuliaLean.base.range.UnitRange JInt64 :=
  ⟨JInt.typemax .i64, JInt.typemax .i64⟩

private theorem widening_reaches_bad_index :
    comprehensionWidenedEltype unitComprehension extremeAxis true (JInt.typemin .i64)
      [JInt.typemax .i64] =
        some (.error (.boundsError, [JInt.typemax .i64, JInt.typemin .i64])) := by
  unfold comprehensionWidenedEltype
  rw [JuliaLean.base.locks_mt.loop.eq_def]
  dsimp only [unitComprehension, bind, pure]
  rw [JuliaLean.base.locks_mt.loop.eq_def]
  rfl

private theorem result_reaches_bad_index :
    comprehensionResult unitComprehension extremeAxis false [] =
      some (.error (.boundsError, [JInt.typemax .i64, JInt.typemin .i64])) := by
  have he : unitComprehension.isEmpty extremeAxis =
      (pure false : JuliaLean.base.locks_mt.M JlError (List JInt64) Bool) := rfl
  have hf : unitComprehension.first extremeAxis =
      (fun reads => some (.ok ((), reads ++ [JInt.typemax .i64]))) := rfl
  have hi : unitComprehension.firstIndex extremeAxis =
      (pure (JInt.typemax .i64) : JuliaLean.base.locks_mt.M JlError (List JInt64) JInt64) := rfl
  have hc : unitComprehension.concreteType false = false := rfl
  have ht : unitComprehension.typeOf () = true := rfl
  simp only [comprehensionResult, he, hf, hi, hc, ht, bind, pure,
    Bool.false_eq_true, ↓reduceIte]
  have hw : JInt.typemax .i64 + int 1 = JInt.typemin .i64 := by decide
  rw [hw, List.nil_append, widening_reaches_bad_index]

theorem comprehensionWidenAccessesInBounds_refuted : ¬ ComprehensionWidenAccessesInBounds := by
  intro h
  have bad := h extremeAxis false
  rw [result_reaches_bad_index] at bad
  have hr := bad (JInt.typemin .i64) (by simp)
  have hn : ¬ (JInt.typemax .i64).val ≤ (JInt.typemin .i64).val := by decide
  exact hn hr.1

open JuliaLean.Reasonable in
/-- Reasonable-input tier of `ComprehensionWidenAccessesInBounds`: 1-based `OneTo` axis of length `≤ 2^31`. -/
def ComprehensionWidenAccessesInBoundsReasonable : Prop :=
  ∀ (axis : JuliaLean.base.range.UnitRange JInt64) (tag : Bool),
    ReasonableAxis axis.start.val axis.stop.val →
    match comprehensionResult unitComprehension axis tag [] with
    | none => True
    | some (.ok (_, reads)) | some (.error (_, reads)) =>
      ∀ index ∈ reads, axis.start.val ≤ index.val ∧ index.val ≤ axis.stop.val

theorem comprehensionWidenAccessesInBoundsReasonable_weaken :
    ComprehensionWidenAccessesInBounds → ComprehensionWidenAccessesInBoundsReasonable :=
  fun h axis tag _ => h axis tag

private theorem i64_add_one_val (x : JInt64) (hlo : 1 ≤ x.val) (hhi : x.val ≤ 2 ^ 31) :
    (x + int 1).val = x.val + 1 := by
  have h1 : (int 1).val = 1 := by decide
  change wrapInt .i64 (x.val + (int 1).val) = x.val + 1
  rw [h1]
  exact wrapInt_of_inRange .i64 (x.val + 1) (by
    change -9223372036854775808 ≤ x.val + 1 ∧ x.val + 1 ≤ 9223372036854775807
    omega)

private def widenInnerStep (axis : JuliaLean.base.range.UnitRange JInt64) (index : JInt64) :
    JuliaLean.base.locks_mt.M JlError (List JInt64) (Sum (Sum Bool (Bool × JInt64)) JInt64) := do
  if index.val > axis.stop.val then return .inl (Sum.inl true)
  let value ← unitComprehension.getInbounds axis index
  if !(unitComprehension.isa value true) then
    let widened ← unitComprehension.promoteTypejoin true (unitComprehension.typeOf value)
    return .inl (Sum.inr (widened, index + int 1))
  if index.val == axis.stop.val then return .inl (Sum.inl true)
  pure (.inr (index + int 1))

private theorem widenInnerLoop_ok (axis : JuliaLean.base.range.UnitRange JInt64)
    (hstart : axis.start.val = 1) (hstop_lo : 0 ≤ axis.stop.val) (hstop_hi : axis.stop.val ≤ 2 ^ 31) :
    ∀ (k : Nat) (index : JInt64) (reads : List JInt64),
      1 ≤ index.val →
      (axis.stop.val + 1 - index.val).toNat ≤ k →
      (∀ x ∈ reads, axis.start.val ≤ x.val ∧ x.val ≤ axis.stop.val) →
      ∃ reads', JuliaLean.base.locks_mt.loop (widenInnerStep axis) index reads =
        some (.ok (Sum.inl true, reads')) ∧
        (∀ x ∈ reads', axis.start.val ≤ x.val ∧ x.val ≤ axis.stop.val)
  | 0, index, reads, _, hdist, hreads => by
    have hgt : index.val > axis.stop.val := by omega
    refine ⟨reads, ?_, hreads⟩
    rw [JuliaLean.base.locks_mt.loop.eq_def]
    simp [widenInnerStep, hgt, pure]
  | k + 1, index, reads, hlo, hdist, hreads => by
    by_cases hgt : index.val > axis.stop.val
    · refine ⟨reads, ?_, hreads⟩
      rw [JuliaLean.base.locks_mt.loop.eq_def]
      simp [widenInnerStep, hgt, pure]
    · have hin : axis.start.val ≤ index.val ∧ index.val ≤ axis.stop.val := by omega
      have hread : readIndex axis index reads = some (.ok ((), reads ++ [index])) := by
        simp [readIndex, hin]
      have hreads' : ∀ x ∈ reads ++ [index], axis.start.val ≤ x.val ∧ x.val ≤ axis.stop.val := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hreads x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hin
      by_cases heq : index.val = axis.stop.val
      · refine ⟨reads ++ [index], ?_, hreads'⟩
        rw [JuliaLean.base.locks_mt.loop.eq_def]
        have hstep : widenInnerStep axis index reads =
            some (.ok (.inl (Sum.inl true), reads ++ [index])) := by
          unfold widenInnerStep
          have hbeq : (index.val == axis.stop.val) = true := beq_iff_eq.mpr heq
          simp only [hgt, ↓reduceIte, unitComprehension, hread, hbeq,
            Bool.not_true, Bool.false_eq_true, bind, pure]
        rw [hstep]
      · have hnextVal : (index + int 1).val = index.val + 1 :=
          i64_add_one_val index hlo (by omega)
        have hstep : widenInnerStep axis index reads =
            some (.ok (.inr (index + int 1), reads ++ [index])) := by
          unfold widenInnerStep
          have hbeq : (index.val == axis.stop.val) = false := beq_false_of_ne heq
          simp only [hgt, ↓reduceIte, unitComprehension, hread, hbeq,
            Bool.not_true, Bool.false_eq_true, bind, pure]
        obtain ⟨reads', hloop, hinv⟩ := widenInnerLoop_ok axis hstart hstop_lo hstop_hi k
          (index + int 1) (reads ++ [index]) (by omega) (by omega) hreads'
        refine ⟨reads', ?_, hinv⟩
        rw [JuliaLean.base.locks_mt.loop.eq_def, hstep]
        exact hloop

theorem comprehensionWidenAccessesInBoundsReasonable_proven :
    ComprehensionWidenAccessesInBoundsReasonable := by
  intro axis tag hax
  obtain ⟨hstart, hstop_lo, hstop_hi⟩ := hax
  by_cases hempty : axis.stop.val < axis.start.val
  · have hres : comprehensionResult unitComprehension axis tag [] = some (.ok (axis, [])) := by
      simp [comprehensionResult, unitComprehension, hempty, bind, pure]
    rw [hres]
    intro index hx
    cases hx
  · cases tag with
    | true =>
      have hres : comprehensionResult unitComprehension axis true [] = some (.ok (axis, [])) := by
        simp [comprehensionResult, unitComprehension, hempty, bind, pure]
      rw [hres]
      intro index hx
      cases hx
    | false =>
      have hinStart : axis.start.val ≤ axis.start.val ∧ axis.start.val ≤ axis.stop.val := by omega
      have hfirstRead : readIndex axis axis.start [] = some (.ok ((), [axis.start])) := by
        simp [readIndex, hinStart]
      have hnextVal : (axis.start + int 1).val = 2 := by
        have hv := i64_add_one_val axis.start (by omega) (by omega)
        omega
      obtain ⟨reads', hinner, hinv⟩ := widenInnerLoop_ok axis hstart hstop_lo hstop_hi
        (axis.stop.val + 1 - (axis.start + int 1).val).toNat (axis.start + int 1) [axis.start]
        (by omega) (Nat.le_refl _) (by
          intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          exact hinStart)
      have hwiden : comprehensionWidenedEltype unitComprehension axis true
          (axis.start + int 1) [axis.start] = some (.ok (true, reads')) := by
        unfold comprehensionWidenedEltype
        rw [JuliaLean.base.locks_mt.loop.eq_def]
        dsimp only
        have hstep : (do
          let last ← unitComprehension.lastIndex axis
          let result ← JuliaLean.base.locks_mt.loop (fun (index : JInt64) => do
            if index.val > last.val then return .inl (Sum.inl true)
            let value ← unitComprehension.getInbounds axis index
            if !(unitComprehension.isa value true) then
              let widened ← unitComprehension.promoteTypejoin true (unitComprehension.typeOf value)
              return .inl (Sum.inr (widened, index + int 1))
            if index.val == last.val then return .inl (Sum.inl true)
            pure (.inr (index + int 1))) (axis.start + int 1)
          pure result) [axis.start] = some (Except.ok (Sum.inl true, reads')) := by
          exact hinner
        rw [hstep]
      have hres : comprehensionResult unitComprehension axis false [] = some (.ok (axis, reads')) := by
        have he : unitComprehension.isEmpty axis =
            (pure false : JuliaLean.base.locks_mt.M JlError (List JInt64) Bool) := by
          simp [unitComprehension, hempty]
        have hf : unitComprehension.first axis =
            fun reads => readIndex axis axis.start reads := rfl
        have hi : unitComprehension.firstIndex axis =
            (pure axis.start : JuliaLean.base.locks_mt.M JlError (List JInt64) JInt64) := rfl
        have hc : unitComprehension.concreteType false = false := rfl
        have ht : unitComprehension.typeOf () = true := rfl
        unfold comprehensionResult
        simp only [he, hc, hf, hi, ht, Bool.false_eq_true, ↓reduceIte, bind, pure, hfirstRead]
        rw [hwiden]
        rfl
      rw [hres]
      exact hinv

open JuliaLean.Registry

def entries : List Entry := [
  { id := "memsafety-threads-comprehension-firstindex-overflow"
    juliaFile := "base/threadingconstructs.jl"
    juliaFns := ["Threads.@threads comprehension", "_comprehension_result", "_comprehension_widened_eltype"]
    statement := "The threaded-comprehension widening scan reads only an index of its result array."
    source := "AbstractArray index invariant; base/threadingconstructs.jl:356-370,391-421"
    status := .refuted, prop := ``ComprehensionWidenAccessesInBounds
    thm := some ``comprehensionWidenAccessesInBounds_refuted
    rprop := some ``ComprehensionWidenAccessesInBoundsReasonable
    rweaken := some ``comprehensionWidenAccessesInBoundsReasonable_weaken
    rstatus := .proven, rthm := some ``comprehensionWidenAccessesInBoundsReasonable_proven
    issue := "none found (queries: threaded comprehension firstindex overflow; _comprehension_widened_eltype; typemax firstindex @threads; PRs same)"
    notes := "The installed comprehensionResult and comprehensionWidenedEltype methods record an unchecked read at typemin(Int) for a singleton typemax(Int) result axis. The callback records both the initial valid read and the widening scan's invalid read. Julia master reproduces; Julia 1.13.2 has no threaded comprehensions." }
]

end JuliaLean.Proofs.base.threadingconstructs
