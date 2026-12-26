import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 12 to 23 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_12_f0 : bothOKPart (cfg3 12) false 0 = true := by fast_decide
theorem both_3_12_f1 : bothOKPart (cfg3 12) false 1 = true := by fast_decide
theorem both_3_12_f2 : bothOKPart (cfg3 12) false 2 = true := by fast_decide
theorem both_3_12_f3 : bothOKPart (cfg3 12) false 3 = true := by fast_decide
theorem both_3_12_t0 : bothOKPart (cfg3 12) true 0 = true := by fast_decide
theorem both_3_12_t1 : bothOKPart (cfg3 12) true 1 = true := by fast_decide
theorem both_3_12_t2 : bothOKPart (cfg3 12) true 2 = true := by fast_decide
theorem both_3_12_t3 : bothOKPart (cfg3 12) true 3 = true := by fast_decide
theorem both_3_12 : bothOK (cfg3 12) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_12_f0 both_3_12_f1 both_3_12_f2 both_3_12_f3
    both_3_12_t0 both_3_12_t1 both_3_12_t2 both_3_12_t3
theorem both_3_13_f0 : bothOKPart (cfg3 13) false 0 = true := by fast_decide
theorem both_3_13_f1 : bothOKPart (cfg3 13) false 1 = true := by fast_decide
theorem both_3_13_f2 : bothOKPart (cfg3 13) false 2 = true := by fast_decide
theorem both_3_13_f3 : bothOKPart (cfg3 13) false 3 = true := by fast_decide
theorem both_3_13_t0 : bothOKPart (cfg3 13) true 0 = true := by fast_decide
theorem both_3_13_t1 : bothOKPart (cfg3 13) true 1 = true := by fast_decide
theorem both_3_13_t2 : bothOKPart (cfg3 13) true 2 = true := by fast_decide
theorem both_3_13_t3 : bothOKPart (cfg3 13) true 3 = true := by fast_decide
theorem both_3_13 : bothOK (cfg3 13) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_13_f0 both_3_13_f1 both_3_13_f2 both_3_13_f3
    both_3_13_t0 both_3_13_t1 both_3_13_t2 both_3_13_t3
theorem both_3_14_f0 : bothOKPart (cfg3 14) false 0 = true := by fast_decide
theorem both_3_14_f1 : bothOKPart (cfg3 14) false 1 = true := by fast_decide
theorem both_3_14_f2 : bothOKPart (cfg3 14) false 2 = true := by fast_decide
theorem both_3_14_f3 : bothOKPart (cfg3 14) false 3 = true := by fast_decide
theorem both_3_14_t0 : bothOKPart (cfg3 14) true 0 = true := by fast_decide
theorem both_3_14_t1 : bothOKPart (cfg3 14) true 1 = true := by fast_decide
theorem both_3_14_t2 : bothOKPart (cfg3 14) true 2 = true := by fast_decide
theorem both_3_14_t3 : bothOKPart (cfg3 14) true 3 = true := by fast_decide
theorem both_3_14 : bothOK (cfg3 14) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_14_f0 both_3_14_f1 both_3_14_f2 both_3_14_f3
    both_3_14_t0 both_3_14_t1 both_3_14_t2 both_3_14_t3
theorem both_3_15_f0 : bothOKPart (cfg3 15) false 0 = true := by fast_decide
theorem both_3_15_f1 : bothOKPart (cfg3 15) false 1 = true := by fast_decide
theorem both_3_15_f2 : bothOKPart (cfg3 15) false 2 = true := by fast_decide
theorem both_3_15_f3 : bothOKPart (cfg3 15) false 3 = true := by fast_decide
theorem both_3_15_t0 : bothOKPart (cfg3 15) true 0 = true := by fast_decide
theorem both_3_15_t1 : bothOKPart (cfg3 15) true 1 = true := by fast_decide
theorem both_3_15_t2 : bothOKPart (cfg3 15) true 2 = true := by fast_decide
theorem both_3_15_t3 : bothOKPart (cfg3 15) true 3 = true := by fast_decide
theorem both_3_15 : bothOK (cfg3 15) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_15_f0 both_3_15_f1 both_3_15_f2 both_3_15_f3
    both_3_15_t0 both_3_15_t1 both_3_15_t2 both_3_15_t3
theorem both_3_16_f0 : bothOKPart (cfg3 16) false 0 = true := by fast_decide
theorem both_3_16_f1 : bothOKPart (cfg3 16) false 1 = true := by fast_decide
theorem both_3_16_f2 : bothOKPart (cfg3 16) false 2 = true := by fast_decide
theorem both_3_16_f3 : bothOKPart (cfg3 16) false 3 = true := by fast_decide
theorem both_3_16_t0 : bothOKPart (cfg3 16) true 0 = true := by fast_decide
theorem both_3_16_t1 : bothOKPart (cfg3 16) true 1 = true := by fast_decide
theorem both_3_16_t2 : bothOKPart (cfg3 16) true 2 = true := by fast_decide
theorem both_3_16_t3 : bothOKPart (cfg3 16) true 3 = true := by fast_decide
theorem both_3_16 : bothOK (cfg3 16) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_16_f0 both_3_16_f1 both_3_16_f2 both_3_16_f3
    both_3_16_t0 both_3_16_t1 both_3_16_t2 both_3_16_t3
theorem both_3_17_f0 : bothOKPart (cfg3 17) false 0 = true := by fast_decide
theorem both_3_17_f1 : bothOKPart (cfg3 17) false 1 = true := by fast_decide
theorem both_3_17_f2 : bothOKPart (cfg3 17) false 2 = true := by fast_decide
theorem both_3_17_f3 : bothOKPart (cfg3 17) false 3 = true := by fast_decide
theorem both_3_17_t0 : bothOKPart (cfg3 17) true 0 = true := by fast_decide
theorem both_3_17_t1 : bothOKPart (cfg3 17) true 1 = true := by fast_decide
theorem both_3_17_t2 : bothOKPart (cfg3 17) true 2 = true := by fast_decide
theorem both_3_17_t3 : bothOKPart (cfg3 17) true 3 = true := by fast_decide
theorem both_3_17 : bothOK (cfg3 17) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_17_f0 both_3_17_f1 both_3_17_f2 both_3_17_f3
    both_3_17_t0 both_3_17_t1 both_3_17_t2 both_3_17_t3
theorem both_3_18_f0 : bothOKPart (cfg3 18) false 0 = true := by fast_decide
theorem both_3_18_f1 : bothOKPart (cfg3 18) false 1 = true := by fast_decide
theorem both_3_18_f2 : bothOKPart (cfg3 18) false 2 = true := by fast_decide
theorem both_3_18_f3 : bothOKPart (cfg3 18) false 3 = true := by fast_decide
theorem both_3_18_t0 : bothOKPart (cfg3 18) true 0 = true := by fast_decide
theorem both_3_18_t1 : bothOKPart (cfg3 18) true 1 = true := by fast_decide
theorem both_3_18_t2 : bothOKPart (cfg3 18) true 2 = true := by fast_decide
theorem both_3_18_t3 : bothOKPart (cfg3 18) true 3 = true := by fast_decide
theorem both_3_18 : bothOK (cfg3 18) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_18_f0 both_3_18_f1 both_3_18_f2 both_3_18_f3
    both_3_18_t0 both_3_18_t1 both_3_18_t2 both_3_18_t3
theorem both_3_19_f0 : bothOKPart (cfg3 19) false 0 = true := by fast_decide
theorem both_3_19_f1 : bothOKPart (cfg3 19) false 1 = true := by fast_decide
theorem both_3_19_f2 : bothOKPart (cfg3 19) false 2 = true := by fast_decide
theorem both_3_19_f3 : bothOKPart (cfg3 19) false 3 = true := by fast_decide
theorem both_3_19_t0 : bothOKPart (cfg3 19) true 0 = true := by fast_decide
theorem both_3_19_t1 : bothOKPart (cfg3 19) true 1 = true := by fast_decide
theorem both_3_19_t2 : bothOKPart (cfg3 19) true 2 = true := by fast_decide
theorem both_3_19_t3 : bothOKPart (cfg3 19) true 3 = true := by fast_decide
theorem both_3_19 : bothOK (cfg3 19) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_19_f0 both_3_19_f1 both_3_19_f2 both_3_19_f3
    both_3_19_t0 both_3_19_t1 both_3_19_t2 both_3_19_t3
theorem both_3_20_f0 : bothOKPart (cfg3 20) false 0 = true := by fast_decide
theorem both_3_20_f1 : bothOKPart (cfg3 20) false 1 = true := by fast_decide
theorem both_3_20_f2 : bothOKPart (cfg3 20) false 2 = true := by fast_decide
theorem both_3_20_f3 : bothOKPart (cfg3 20) false 3 = true := by fast_decide
theorem both_3_20_t0 : bothOKPart (cfg3 20) true 0 = true := by fast_decide
theorem both_3_20_t1 : bothOKPart (cfg3 20) true 1 = true := by fast_decide
theorem both_3_20_t2 : bothOKPart (cfg3 20) true 2 = true := by fast_decide
theorem both_3_20_t3 : bothOKPart (cfg3 20) true 3 = true := by fast_decide
theorem both_3_20 : bothOK (cfg3 20) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_20_f0 both_3_20_f1 both_3_20_f2 both_3_20_f3
    both_3_20_t0 both_3_20_t1 both_3_20_t2 both_3_20_t3
theorem both_3_21_f0 : bothOKPart (cfg3 21) false 0 = true := by fast_decide
theorem both_3_21_f1 : bothOKPart (cfg3 21) false 1 = true := by fast_decide
theorem both_3_21_f2 : bothOKPart (cfg3 21) false 2 = true := by fast_decide
theorem both_3_21_f3 : bothOKPart (cfg3 21) false 3 = true := by fast_decide
theorem both_3_21_t0 : bothOKPart (cfg3 21) true 0 = true := by fast_decide
theorem both_3_21_t1 : bothOKPart (cfg3 21) true 1 = true := by fast_decide
theorem both_3_21_t2 : bothOKPart (cfg3 21) true 2 = true := by fast_decide
theorem both_3_21_t3 : bothOKPart (cfg3 21) true 3 = true := by fast_decide
theorem both_3_21 : bothOK (cfg3 21) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_21_f0 both_3_21_f1 both_3_21_f2 both_3_21_f3
    both_3_21_t0 both_3_21_t1 both_3_21_t2 both_3_21_t3
theorem both_3_22_f0 : bothOKPart (cfg3 22) false 0 = true := by fast_decide
theorem both_3_22_f1 : bothOKPart (cfg3 22) false 1 = true := by fast_decide
theorem both_3_22_f2 : bothOKPart (cfg3 22) false 2 = true := by fast_decide
theorem both_3_22_f3 : bothOKPart (cfg3 22) false 3 = true := by fast_decide
theorem both_3_22_t0 : bothOKPart (cfg3 22) true 0 = true := by fast_decide
theorem both_3_22_t1 : bothOKPart (cfg3 22) true 1 = true := by fast_decide
theorem both_3_22_t2 : bothOKPart (cfg3 22) true 2 = true := by fast_decide
theorem both_3_22_t3 : bothOKPart (cfg3 22) true 3 = true := by fast_decide
theorem both_3_22 : bothOK (cfg3 22) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_22_f0 both_3_22_f1 both_3_22_f2 both_3_22_f3
    both_3_22_t0 both_3_22_t1 both_3_22_t2 both_3_22_t3
theorem both_3_23_f0 : bothOKPart (cfg3 23) false 0 = true := by fast_decide
theorem both_3_23_f1 : bothOKPart (cfg3 23) false 1 = true := by fast_decide
theorem both_3_23_f2 : bothOKPart (cfg3 23) false 2 = true := by fast_decide
theorem both_3_23_f3 : bothOKPart (cfg3 23) false 3 = true := by fast_decide
theorem both_3_23_t0 : bothOKPart (cfg3 23) true 0 = true := by fast_decide
theorem both_3_23_t1 : bothOKPart (cfg3 23) true 1 = true := by fast_decide
theorem both_3_23_t2 : bothOKPart (cfg3 23) true 2 = true := by fast_decide
theorem both_3_23_t3 : bothOKPart (cfg3 23) true 3 = true := by fast_decide
theorem both_3_23 : bothOK (cfg3 23) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_23_f0 both_3_23_f1 both_3_23_f2 both_3_23_f3
    both_3_23_t0 both_3_23_t1 both_3_23_t2 both_3_23_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
