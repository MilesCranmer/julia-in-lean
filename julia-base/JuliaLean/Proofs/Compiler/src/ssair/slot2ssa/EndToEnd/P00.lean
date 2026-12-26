import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 0 to 11 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_0_f0 : bothOKPart (cfg3 0) false 0 = true := by fast_decide
theorem both_3_0_f1 : bothOKPart (cfg3 0) false 1 = true := by fast_decide
theorem both_3_0_f2 : bothOKPart (cfg3 0) false 2 = true := by fast_decide
theorem both_3_0_f3 : bothOKPart (cfg3 0) false 3 = true := by fast_decide
theorem both_3_0_t0 : bothOKPart (cfg3 0) true 0 = true := by fast_decide
theorem both_3_0_t1 : bothOKPart (cfg3 0) true 1 = true := by fast_decide
theorem both_3_0_t2 : bothOKPart (cfg3 0) true 2 = true := by fast_decide
theorem both_3_0_t3 : bothOKPart (cfg3 0) true 3 = true := by fast_decide
theorem both_3_0 : bothOK (cfg3 0) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_0_f0 both_3_0_f1 both_3_0_f2 both_3_0_f3
    both_3_0_t0 both_3_0_t1 both_3_0_t2 both_3_0_t3
theorem both_3_1_f0 : bothOKPart (cfg3 1) false 0 = true := by fast_decide
theorem both_3_1_f1 : bothOKPart (cfg3 1) false 1 = true := by fast_decide
theorem both_3_1_f2 : bothOKPart (cfg3 1) false 2 = true := by fast_decide
theorem both_3_1_f3 : bothOKPart (cfg3 1) false 3 = true := by fast_decide
theorem both_3_1_t0 : bothOKPart (cfg3 1) true 0 = true := by fast_decide
theorem both_3_1_t1 : bothOKPart (cfg3 1) true 1 = true := by fast_decide
theorem both_3_1_t2 : bothOKPart (cfg3 1) true 2 = true := by fast_decide
theorem both_3_1_t3 : bothOKPart (cfg3 1) true 3 = true := by fast_decide
theorem both_3_1 : bothOK (cfg3 1) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_1_f0 both_3_1_f1 both_3_1_f2 both_3_1_f3
    both_3_1_t0 both_3_1_t1 both_3_1_t2 both_3_1_t3
theorem both_3_2_f0 : bothOKPart (cfg3 2) false 0 = true := by fast_decide
theorem both_3_2_f1 : bothOKPart (cfg3 2) false 1 = true := by fast_decide
theorem both_3_2_f2 : bothOKPart (cfg3 2) false 2 = true := by fast_decide
theorem both_3_2_f3 : bothOKPart (cfg3 2) false 3 = true := by fast_decide
theorem both_3_2_t0 : bothOKPart (cfg3 2) true 0 = true := by fast_decide
theorem both_3_2_t1 : bothOKPart (cfg3 2) true 1 = true := by fast_decide
theorem both_3_2_t2 : bothOKPart (cfg3 2) true 2 = true := by fast_decide
theorem both_3_2_t3 : bothOKPart (cfg3 2) true 3 = true := by fast_decide
theorem both_3_2 : bothOK (cfg3 2) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_2_f0 both_3_2_f1 both_3_2_f2 both_3_2_f3
    both_3_2_t0 both_3_2_t1 both_3_2_t2 both_3_2_t3
theorem both_3_3_f0 : bothOKPart (cfg3 3) false 0 = true := by fast_decide
theorem both_3_3_f1 : bothOKPart (cfg3 3) false 1 = true := by fast_decide
theorem both_3_3_f2 : bothOKPart (cfg3 3) false 2 = true := by fast_decide
theorem both_3_3_f3 : bothOKPart (cfg3 3) false 3 = true := by fast_decide
theorem both_3_3_t0 : bothOKPart (cfg3 3) true 0 = true := by fast_decide
theorem both_3_3_t1 : bothOKPart (cfg3 3) true 1 = true := by fast_decide
theorem both_3_3_t2 : bothOKPart (cfg3 3) true 2 = true := by fast_decide
theorem both_3_3_t3 : bothOKPart (cfg3 3) true 3 = true := by fast_decide
theorem both_3_3 : bothOK (cfg3 3) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_3_f0 both_3_3_f1 both_3_3_f2 both_3_3_f3
    both_3_3_t0 both_3_3_t1 both_3_3_t2 both_3_3_t3
theorem both_3_4_f0 : bothOKPart (cfg3 4) false 0 = true := by fast_decide
theorem both_3_4_f1 : bothOKPart (cfg3 4) false 1 = true := by fast_decide
theorem both_3_4_f2 : bothOKPart (cfg3 4) false 2 = true := by fast_decide
theorem both_3_4_f3 : bothOKPart (cfg3 4) false 3 = true := by fast_decide
theorem both_3_4_t0 : bothOKPart (cfg3 4) true 0 = true := by fast_decide
theorem both_3_4_t1 : bothOKPart (cfg3 4) true 1 = true := by fast_decide
theorem both_3_4_t2 : bothOKPart (cfg3 4) true 2 = true := by fast_decide
theorem both_3_4_t3 : bothOKPart (cfg3 4) true 3 = true := by fast_decide
theorem both_3_4 : bothOK (cfg3 4) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_4_f0 both_3_4_f1 both_3_4_f2 both_3_4_f3
    both_3_4_t0 both_3_4_t1 both_3_4_t2 both_3_4_t3
theorem both_3_5_f0 : bothOKPart (cfg3 5) false 0 = true := by fast_decide
theorem both_3_5_f1 : bothOKPart (cfg3 5) false 1 = true := by fast_decide
theorem both_3_5_f2 : bothOKPart (cfg3 5) false 2 = true := by fast_decide
theorem both_3_5_f3 : bothOKPart (cfg3 5) false 3 = true := by fast_decide
theorem both_3_5_t0 : bothOKPart (cfg3 5) true 0 = true := by fast_decide
theorem both_3_5_t1 : bothOKPart (cfg3 5) true 1 = true := by fast_decide
theorem both_3_5_t2 : bothOKPart (cfg3 5) true 2 = true := by fast_decide
theorem both_3_5_t3 : bothOKPart (cfg3 5) true 3 = true := by fast_decide
theorem both_3_5 : bothOK (cfg3 5) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_5_f0 both_3_5_f1 both_3_5_f2 both_3_5_f3
    both_3_5_t0 both_3_5_t1 both_3_5_t2 both_3_5_t3
theorem both_3_6_f0 : bothOKPart (cfg3 6) false 0 = true := by fast_decide
theorem both_3_6_f1 : bothOKPart (cfg3 6) false 1 = true := by fast_decide
theorem both_3_6_f2 : bothOKPart (cfg3 6) false 2 = true := by fast_decide
theorem both_3_6_f3 : bothOKPart (cfg3 6) false 3 = true := by fast_decide
theorem both_3_6_t0 : bothOKPart (cfg3 6) true 0 = true := by fast_decide
theorem both_3_6_t1 : bothOKPart (cfg3 6) true 1 = true := by fast_decide
theorem both_3_6_t2 : bothOKPart (cfg3 6) true 2 = true := by fast_decide
theorem both_3_6_t3 : bothOKPart (cfg3 6) true 3 = true := by fast_decide
theorem both_3_6 : bothOK (cfg3 6) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_6_f0 both_3_6_f1 both_3_6_f2 both_3_6_f3
    both_3_6_t0 both_3_6_t1 both_3_6_t2 both_3_6_t3
theorem both_3_7_f0 : bothOKPart (cfg3 7) false 0 = true := by fast_decide
theorem both_3_7_f1 : bothOKPart (cfg3 7) false 1 = true := by fast_decide
theorem both_3_7_f2 : bothOKPart (cfg3 7) false 2 = true := by fast_decide
theorem both_3_7_f3 : bothOKPart (cfg3 7) false 3 = true := by fast_decide
theorem both_3_7_t0 : bothOKPart (cfg3 7) true 0 = true := by fast_decide
theorem both_3_7_t1 : bothOKPart (cfg3 7) true 1 = true := by fast_decide
theorem both_3_7_t2 : bothOKPart (cfg3 7) true 2 = true := by fast_decide
theorem both_3_7_t3 : bothOKPart (cfg3 7) true 3 = true := by fast_decide
theorem both_3_7 : bothOK (cfg3 7) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_7_f0 both_3_7_f1 both_3_7_f2 both_3_7_f3
    both_3_7_t0 both_3_7_t1 both_3_7_t2 both_3_7_t3
theorem both_3_8_f0 : bothOKPart (cfg3 8) false 0 = true := by fast_decide
theorem both_3_8_f1 : bothOKPart (cfg3 8) false 1 = true := by fast_decide
theorem both_3_8_f2 : bothOKPart (cfg3 8) false 2 = true := by fast_decide
theorem both_3_8_f3 : bothOKPart (cfg3 8) false 3 = true := by fast_decide
theorem both_3_8_t0 : bothOKPart (cfg3 8) true 0 = true := by fast_decide
theorem both_3_8_t1 : bothOKPart (cfg3 8) true 1 = true := by fast_decide
theorem both_3_8_t2 : bothOKPart (cfg3 8) true 2 = true := by fast_decide
theorem both_3_8_t3 : bothOKPart (cfg3 8) true 3 = true := by fast_decide
theorem both_3_8 : bothOK (cfg3 8) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_8_f0 both_3_8_f1 both_3_8_f2 both_3_8_f3
    both_3_8_t0 both_3_8_t1 both_3_8_t2 both_3_8_t3
theorem both_3_9_f0 : bothOKPart (cfg3 9) false 0 = true := by fast_decide
theorem both_3_9_f1 : bothOKPart (cfg3 9) false 1 = true := by fast_decide
theorem both_3_9_f2 : bothOKPart (cfg3 9) false 2 = true := by fast_decide
theorem both_3_9_f3 : bothOKPart (cfg3 9) false 3 = true := by fast_decide
theorem both_3_9_t0 : bothOKPart (cfg3 9) true 0 = true := by fast_decide
theorem both_3_9_t1 : bothOKPart (cfg3 9) true 1 = true := by fast_decide
theorem both_3_9_t2 : bothOKPart (cfg3 9) true 2 = true := by fast_decide
theorem both_3_9_t3 : bothOKPart (cfg3 9) true 3 = true := by fast_decide
theorem both_3_9 : bothOK (cfg3 9) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_9_f0 both_3_9_f1 both_3_9_f2 both_3_9_f3
    both_3_9_t0 both_3_9_t1 both_3_9_t2 both_3_9_t3
theorem both_3_10_f0 : bothOKPart (cfg3 10) false 0 = true := by fast_decide
theorem both_3_10_f1 : bothOKPart (cfg3 10) false 1 = true := by fast_decide
theorem both_3_10_f2 : bothOKPart (cfg3 10) false 2 = true := by fast_decide
theorem both_3_10_f3 : bothOKPart (cfg3 10) false 3 = true := by fast_decide
theorem both_3_10_t0 : bothOKPart (cfg3 10) true 0 = true := by fast_decide
theorem both_3_10_t1 : bothOKPart (cfg3 10) true 1 = true := by fast_decide
theorem both_3_10_t2 : bothOKPart (cfg3 10) true 2 = true := by fast_decide
theorem both_3_10_t3 : bothOKPart (cfg3 10) true 3 = true := by fast_decide
theorem both_3_10 : bothOK (cfg3 10) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_10_f0 both_3_10_f1 both_3_10_f2 both_3_10_f3
    both_3_10_t0 both_3_10_t1 both_3_10_t2 both_3_10_t3
theorem both_3_11_f0 : bothOKPart (cfg3 11) false 0 = true := by fast_decide
theorem both_3_11_f1 : bothOKPart (cfg3 11) false 1 = true := by fast_decide
theorem both_3_11_f2 : bothOKPart (cfg3 11) false 2 = true := by fast_decide
theorem both_3_11_f3 : bothOKPart (cfg3 11) false 3 = true := by fast_decide
theorem both_3_11_t0 : bothOKPart (cfg3 11) true 0 = true := by fast_decide
theorem both_3_11_t1 : bothOKPart (cfg3 11) true 1 = true := by fast_decide
theorem both_3_11_t2 : bothOKPart (cfg3 11) true 2 = true := by fast_decide
theorem both_3_11_t3 : bothOKPart (cfg3 11) true 3 = true := by fast_decide
theorem both_3_11 : bothOK (cfg3 11) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_11_f0 both_3_11_f1 both_3_11_f2 both_3_11_f3
    both_3_11_t0 both_3_11_t1 both_3_11_t2 both_3_11_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
