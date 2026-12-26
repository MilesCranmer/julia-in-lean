import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Exhaustive kernel evaluation of `HeapSmall` and `CatchLoopSmall`. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem heap_upto5 : ((List.range 6).all fun k => (heapInputs k).all heapOK) = true := by
  fast_decide

theorem heapSmall_proven : HeapSmall := by
  intro k hk ls hls
  have h := List.all_eq_true.mp heap_upto5 k (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp h ls hls

theorem catchLoop_0 : catchLoopOK 0 = true := by fast_decide
theorem catchLoop_1 : catchLoopOK 1 = true := by fast_decide
theorem catchLoop_2 : catchLoopOK 2 = true := by fast_decide
theorem catchLoop_3 : catchLoopOK 3 = true := by fast_decide

theorem catchLoopSmall_proven : CatchLoopSmall := by
  intro p1 h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact catchLoop_0
  · exact catchLoop_1
  · exact catchLoop_2
  · exact catchLoop_3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
