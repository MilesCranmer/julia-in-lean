import JuliaLean.Proofs.base.multidimensional.index_overlap_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private def middleReasonableInteger : Models1Group6.NativePrechecked.IntegerValue → Prop
  | .bits _ value => ReasonableJInt value
  | .boolean _ => True

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] overlapObservationError overlapObservationRangeError

private theorem middle_overlap_native_equal
    (left right : Models1Group6.NativePrechecked.IntegerValue) :
    Models1Group6.NativeOverlap.equal left right =
      decide (overlapIntegerMathematical left = overlapIntegerMathematical right) := by
  cases left with
  | bits leftType left =>
      cases right with
      | bits rightType right =>
          exact JuliaLean.Proofs.base.int.eq_eq left right
      | boolean right =>
          simp only [Models1Group6.NativeOverlap.equal, JuliaLean.Proofs.base.int.eq_eq,
            JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.rt_ofBool_val,
            overlapIntegerMathematical]
          rfl
  | boolean left =>
      cases right with
      | bits rightType right =>
          simp only [Models1Group6.NativeOverlap.equal, JuliaLean.Proofs.base.int.eq_eq,
            JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.rt_ofBool_val,
            overlapIntegerMathematical]
          rfl
      | boolean right => cases left <;> cases right <;> decide

private theorem middle_overlap_native_closed {V A U R C : Type}
    (values : List Models1Group6.NativePrechecked.IntegerValue) :
    overlapHasCustom (values.map
      (fun value => (OverlapIndex.scalar (.native value) : OverlapIndex V A U R C))) = false := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      simpa only [List.map_cons, overlapHasCustom, List.any_cons, Bool.false_or] using ih

private theorem middle_overlap_dispatch_formula {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadExceptOf Error m] [MonadExceptOf JuliaLean.base.range.Exc m]
    {V A U R C I O : Type} (ops : OverlapOps m V A U R C I O)
    (left right : List Models1Group6.NativePrechecked.IntegerValue) :
    overlapDispatch ops
      (left.map fun value => OverlapIndex.scalar (.native value))
      (right.map fun value => OverlapIndex.scalar (.native value)) =
    if (left.zip right).any (fun pair =>
        decide (overlapIntegerMathematical pair.1 ≠ overlapIntegerMathematical pair.2)) then
      pure (.bool false)
    else if left.length = right.length then pure (.bool true)
    else throwThe Error (.errorException "malformed subarray") := by
  induction left generalizing right with
  | nil =>
      cases right <;>
        simp [overlapDispatch, indicesOverlapEmpty, Models1Group6.indicesOverlapLeftEmptyClosed,
          indicesOverlapLeftEmpty]
  | cons left leftTail ih =>
      cases right with
      | nil =>
          simp [overlapDispatch, Models1Group6.indicesOverlapRightEmptyClosed, indicesOverlapRightEmpty]
      | cons right rightTail =>
          have hleft := middle_overlap_native_closed (V := V) (A := A) (U := U)
            (R := R) (C := C) (left :: leftTail)
          have hright := middle_overlap_native_closed (V := V) (A := A) (U := U)
            (R := R) (C := C) (right :: rightTail)
          rw [List.map_cons, List.map_cons, overlapDispatch]
          simp only [List.map_cons] at hleft hright
          by_cases same : overlapIntegerMathematical left = overlapIntegerMathematical right
          · have different : ¬ (overlapIntegerMathematical left ≠ overlapIntegerMathematical right) :=
              fun h => h same
            simp [hleft, hright, overlapEntryDecision, overlapEqual,
              middle_overlap_native_equal, overlapDecision, Models1Group6.maskRequireBool,
              same, different, ih]
            simp only [decide_eq_false different, Bool.false_or]
          · simp [hleft, hright, overlapEntryDecision, overlapEqual,
              middle_overlap_native_equal, overlapDecision, Models1Group6.maskRequireBool,
              same]

private theorem middle_overlap_method_formula {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadExceptOf Error m] [MonadExceptOf JuliaLean.base.range.Exc m]
    {V A U R C I O : Type} (ops : OverlapOps m V A U R C I O)
    (leftHead rightHead : Models1Group6.NativePrechecked.IntegerValue)
    (leftTail rightTail : List Models1Group6.NativePrechecked.IntegerValue) :
    overlapMethod ops (.scalars (.native leftHead) (.native rightHead))
      (leftTail.map fun value => OverlapIndex.scalar (.native value))
      (rightTail.map fun value => OverlapIndex.scalar (.native value)) =
    if ((leftHead :: leftTail).zip (rightHead :: rightTail)).any (fun pair =>
        decide (overlapIntegerMathematical pair.1 ≠ overlapIntegerMathematical pair.2)) then
      pure (.bool false)
    else if (leftHead :: leftTail).length = (rightHead :: rightTail).length then pure (.bool true)
    else throwThe Error (.errorException "malformed subarray") := by
  have full := middle_overlap_dispatch_formula ops (leftHead :: leftTail) (rightHead :: rightTail)
  have hleft := middle_overlap_native_closed (V := V) (A := A) (U := U)
    (R := R) (C := C) (leftHead :: leftTail)
  have hright := middle_overlap_native_closed (V := V) (A := A) (U := U)
    (R := R) (C := C) (rightHead :: rightTail)
  rw [List.map_cons, List.map_cons, overlapDispatch] at full
  simp only [List.map_cons] at hleft hright
  simpa only [hleft, hright, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    overlapMethod] using full

private theorem middle_overlap_native : OverlapNativeScalarsCorrect := by
  intro E S V A U R C I O ops leftHead rightHead leftTail rightTail initial _ _
  dsimp only
  rw [middle_overlap_method_formula]
  by_cases mismatch :
      ((leftHead :: leftTail).zip (rightHead :: rightTail)).any (fun pair =>
        decide (overlapIntegerMathematical pair.1 ≠ overlapIntegerMathematical pair.2)) = true
  · simp only [mismatch, ↓reduceIte]
    rfl
  · simp only [mismatch, ↓reduceIte]
    by_cases lengths : (leftHead :: leftTail).length = (rightHead :: rightTail).length
    · simp only [lengths, ↓reduceIte]
      rfl
    · simp only [lengths, ↓reduceIte]
      rfl

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem OverlapNativeScalarsCorrectReasonable_proven : OverlapNativeScalarsCorrectReasonable :=
  OverlapNativeScalarsCorrectReasonable_weaken middle_overlap_native

theorem OverlapNativeScalarsCorrect_proven : OverlapNativeScalarsCorrect :=
  middle_overlap_native

end JuliaLean.Proofs.base.multidimensional.Models2Group3
