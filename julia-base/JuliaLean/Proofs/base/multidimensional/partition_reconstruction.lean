import JuliaLean.Proofs.base.multidimensional.partition_contracts
import JuliaLean.Proofs.base.int

namespace JuliaLean.Proofs.base.multidimensional.Models1Group6
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.int

theorem nativeSplitReconstruction_proven : NativeSplitReconstruction := by
  intro axis i inverse
  let input := JuliaLean.base.int.sub i (int 1)
  let q := signedInverseDiv64 input inverse
  let r := JuliaLean.base.int.sub input (JuliaLean.base.int.mul q inverse.divisor)
  let outer := JuliaLean.base.int.add q (int 1)
  let inner := JuliaLean.base.int.add r (int 1)
  have first : JuliaLean.base.multidimensional.Models1Group6.NativeSimd.axisFirst axis = int 1 := rfl
  refine ⟨outer, inner, ?_, ?_⟩
  · unfold partitionSplitdim1NativeAxis signedInverseDivrem64
    rw [first]
  · have ho : outer.val = wrapInt .i64 (q.val + 1) := add_int_val _ _
    have hi : inner.val = wrapInt .i64 (r.val + 1) := add_int_val _ _
    have hp : input.val = wrapInt .i64 (i.val - 1) := sub_int_val _ _
    have hr : r.val = wrapInt .i64 (input.val - wrapInt .i64 (q.val * inverse.divisor.val)) := by
      exact (sub_int_val _ _).trans (congrArg (fun z => wrapInt .i64 (input.val - z)) (mul_int_val _ _))
    apply Subtype.ext
    change wrapInt .i64 ((outer.val - 1) * inverse.divisor.val + inner.val - 1) =
      wrapInt .i64 (i.val - 1)
    calc
      _ = wrapInt .i64 ((outer.val - 1) * inverse.divisor.val + (inner.val - 1)) := by
        rw [show (outer.val - 1) * inverse.divisor.val + inner.val - 1 =
          (outer.val - 1) * inverse.divisor.val + (inner.val - 1) by omega]
      _ = wrapInt .i64 (wrapInt .i64 (outer.val - 1) * inverse.divisor.val +
          wrapInt .i64 (inner.val - 1)) := by
        rw [wrapInt_add_right, ← wrapInt_add_left .i64
          (wrapInt .i64 (outer.val - 1) * inverse.divisor.val), wrapInt_mul_left, wrapInt_add_left]
      _ = wrapInt .i64 (q.val * inverse.divisor.val + r.val) := by
        rw [ho, hi, wrapInt_sub_left, wrapInt_sub_left, Int.add_sub_cancel, Int.add_sub_cancel,
          wrapInt_val, wrapInt_val]
      _ = wrapInt .i64 (i.val - 1) := by
        rw [hr, wrapInt_sub_right, wrapInt_add_right,
          show q.val * inverse.divisor.val + (input.val - q.val * inverse.divisor.val) = input.val by omega,
          wrapInt_val, hp]

namespace NativeSimd

private theorem axis_last (axis : Axis) :
    JuliaLean.base.multidimensional.Models1Group6.NativeSimd.axisLast axis = .ok axis.stop := by
  change JuliaLean.base.range.liftJl (JuliaLean.base.int.convert .i64 axis.stop) = _
  have h : JuliaLean.base.int.convert .i64 axis.stop = .ok axis.stop := by
    simp only [JuliaLean.base.int.convert, JInt.convert, axis.stop.property, and_self, ↓reduceDIte]
  rw [h]
  rfl

private theorem count_conservation (left right : I64) :
    JInt.wrap .i64 ((JuliaLean.base.int.sub left (int 1)).val +
      (JuliaLean.base.int.add (JuliaLean.base.int.sub right left) (int 1)).val) = right := by
  apply Subtype.ext
  change wrapInt .i64 ((JuliaLean.base.int.sub left (int 1)).val +
      (JuliaLean.base.int.add (JuliaLean.base.int.sub right left) (int 1)).val) = _
  simp only [JuliaLean.base.int.sub, JuliaLean.base.int.add, sub_int_val, add_int_val,
    show (int 1).val = 1 from rfl, wrapInt_add_left, wrapInt_add_right]
  rw [show left.val - 1 + (right.val - left.val + 1) = right.val by omega, wrapInt_val]

private theorem choose_skip (guard : Prop) [Decidable guard] (fl : I64) :
    JuliaLean.base.int.sub (if guard then fl else int 1) (int 1) =
      (if guard then JInt.wrap .i64 (fl.val - 1) else int 0) := by
  by_cases h : guard
  · simp only [h, if_true]
    exact Subtype.ext (sub_int_val _ _)
  · simp only [h, if_false]
    exact Subtype.ext (sub_int_val (int 1) (int 1) |>.trans rfl)

theorem nativeSimdSkipLength_proven : SkipLengthConservation := by
  intro axis fl fr outer i index norm _ _
  let l := if i.val = 1 then fl else int 1
  let r := if i.val = NativePartitionLengthValue outer then fr else axis.stop
  refine ⟨JuliaLean.base.int.sub l (int 1),
    JuliaLean.base.int.add (JuliaLean.base.int.sub r l) (int 1),
    ?_, choose_skip (i.val = 1) fl, count_conservation l r⟩
  have hi : JuliaLean.base.int.eq i (int 1) = decide (i.val = 1) := eq_eq _ _
  have hr : JuliaLean.base.int.eq i
      (JInt.wrap .i64 (outer.viewIndex.stop.val - outer.viewIndex.start.val + 1)) =
        decide (i.val = NativePartitionLengthValue outer) := eq_eq _ _
  unfold JuliaLean.base.multidimensional.Models1Group6.NativeSimd.skipLength
  rw [nativePartitionLengthCorrect_proven outer norm]
  simp only [Bind.bind, Except.bind, hi, hr, decide_eq_true_eq, axis_last,
    show JuliaLean.base.multidimensional.Models1Group6.NativeSimd.axisFirst axis = int 1 from rfl]
  by_cases h : i.val = NativePartitionLengthValue outer <;> simp [h, r, l, Pure.pure, Except.pure]

private theorem single_eq (x y : I64) :
    cartesianEq [x] [y] = decide (x.val = y.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [cartesianEq, beq_iff_eq, decide_eq_true_eq, List.cons.injEq, and_true]
  exact ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩

theorem nativeSimdSkipLength2_proven : SkipLength2Conservation := by
  intro axis fl fr outer coordinate
  let first := (NativeBounds.ComponentEndpoints outer).1
  let last := (NativeBounds.ComponentEndpoints outer).2
  let l := if coordinate.val = first.val then fl else int 1
  let r := if coordinate.val = last.val then fr else axis.stop
  refine ⟨JuliaLean.base.int.sub l (int 1),
    JuliaLean.base.int.add (JuliaLean.base.int.sub r l) (int 1),
    ?_, choose_skip (coordinate.val = first.val) fl, count_conservation l r⟩
  have hf : JuliaLean.base.multidimensional.Models1Group6.NativeBounds.componentFirst outer = first := by
    cases outer <;> rfl
  have hl : JuliaLean.base.multidimensional.Models1Group6.NativeBounds.componentLast outer = last := by
    cases outer <;> rfl
  unfold JuliaLean.base.multidimensional.Models1Group6.NativeSimd.skipLength2
  simp only [hf, hl, single_eq, decide_eq_true_eq, axis_last,
    show JuliaLean.base.multidimensional.Models1Group6.NativeSimd.axisFirst axis = int 1 from rfl]
  by_cases h : coordinate.val = last.val <;>
    simp [h, r, l, Bind.bind, Except.bind, Pure.pure, Except.pure]


end NativeSimd

end JuliaLean.Proofs.base.multidimensional.Models1Group6
