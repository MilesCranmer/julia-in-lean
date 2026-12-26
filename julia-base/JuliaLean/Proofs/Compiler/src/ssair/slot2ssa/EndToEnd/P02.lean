import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 24 to 35 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_24_f0 : bothOKPart (cfg3 24) false 0 = true := by fast_decide
theorem both_3_24_f1 : bothOKPart (cfg3 24) false 1 = true := by fast_decide
theorem both_3_24_f2 : bothOKPart (cfg3 24) false 2 = true := by fast_decide
theorem both_3_24_f3 : bothOKPart (cfg3 24) false 3 = true := by fast_decide
theorem both_3_24_t0 : bothOKPart (cfg3 24) true 0 = true := by fast_decide
theorem both_3_24_t1 : bothOKPart (cfg3 24) true 1 = true := by fast_decide
theorem both_3_24_t2 : bothOKPart (cfg3 24) true 2 = true := by fast_decide
theorem both_3_24_t3 : bothOKPart (cfg3 24) true 3 = true := by fast_decide
theorem both_3_24 : bothOK (cfg3 24) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_24_f0 both_3_24_f1 both_3_24_f2 both_3_24_f3
    both_3_24_t0 both_3_24_t1 both_3_24_t2 both_3_24_t3
theorem both_3_25_f0 : bothOKPart (cfg3 25) false 0 = true := by fast_decide
theorem both_3_25_f1 : bothOKPart (cfg3 25) false 1 = true := by fast_decide
theorem both_3_25_f2 : bothOKPart (cfg3 25) false 2 = true := by fast_decide
theorem both_3_25_f3 : bothOKPart (cfg3 25) false 3 = true := by fast_decide
theorem both_3_25_t0 : bothOKPart (cfg3 25) true 0 = true := by fast_decide
theorem both_3_25_t1 : bothOKPart (cfg3 25) true 1 = true := by fast_decide
theorem both_3_25_t2 : bothOKPart (cfg3 25) true 2 = true := by fast_decide
theorem both_3_25_t3 : bothOKPart (cfg3 25) true 3 = true := by fast_decide
theorem both_3_25 : bothOK (cfg3 25) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_25_f0 both_3_25_f1 both_3_25_f2 both_3_25_f3
    both_3_25_t0 both_3_25_t1 both_3_25_t2 both_3_25_t3
theorem both_3_26_f0 : bothOKPart (cfg3 26) false 0 = true := by fast_decide
theorem both_3_26_f1 : bothOKPart (cfg3 26) false 1 = true := by fast_decide
theorem both_3_26_f2 : bothOKPart (cfg3 26) false 2 = true := by fast_decide
theorem both_3_26_f3 : bothOKPart (cfg3 26) false 3 = true := by fast_decide
theorem both_3_26_t0 : bothOKPart (cfg3 26) true 0 = true := by fast_decide
theorem both_3_26_t1 : bothOKPart (cfg3 26) true 1 = true := by fast_decide
theorem both_3_26_t2 : bothOKPart (cfg3 26) true 2 = true := by fast_decide
theorem both_3_26_t3 : bothOKPart (cfg3 26) true 3 = true := by fast_decide
theorem both_3_26 : bothOK (cfg3 26) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_26_f0 both_3_26_f1 both_3_26_f2 both_3_26_f3
    both_3_26_t0 both_3_26_t1 both_3_26_t2 both_3_26_t3
theorem both_3_27_f0 : bothOKPart (cfg3 27) false 0 = true := by fast_decide
theorem both_3_27_f1 : bothOKPart (cfg3 27) false 1 = true := by fast_decide
theorem both_3_27_f2 : bothOKPart (cfg3 27) false 2 = true := by fast_decide
theorem both_3_27_f3 : bothOKPart (cfg3 27) false 3 = true := by fast_decide
theorem both_3_27_t0 : bothOKPart (cfg3 27) true 0 = true := by fast_decide
theorem both_3_27_t1 : bothOKPart (cfg3 27) true 1 = true := by fast_decide
theorem both_3_27_t2 : bothOKPart (cfg3 27) true 2 = true := by fast_decide
theorem both_3_27_t3 : bothOKPart (cfg3 27) true 3 = true := by fast_decide
theorem both_3_27 : bothOK (cfg3 27) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_27_f0 both_3_27_f1 both_3_27_f2 both_3_27_f3
    both_3_27_t0 both_3_27_t1 both_3_27_t2 both_3_27_t3
theorem both_3_28_f0 : bothOKPart (cfg3 28) false 0 = true := by fast_decide
theorem both_3_28_f1 : bothOKPart (cfg3 28) false 1 = true := by fast_decide
theorem both_3_28_f2 : bothOKPart (cfg3 28) false 2 = true := by fast_decide
theorem both_3_28_f3 : bothOKPart (cfg3 28) false 3 = true := by fast_decide
theorem both_3_28_t0 : bothOKPart (cfg3 28) true 0 = true := by fast_decide
theorem both_3_28_t1 : bothOKPart (cfg3 28) true 1 = true := by fast_decide
theorem both_3_28_t2 : bothOKPart (cfg3 28) true 2 = true := by fast_decide
theorem both_3_28_t3 : bothOKPart (cfg3 28) true 3 = true := by fast_decide
theorem both_3_28 : bothOK (cfg3 28) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_28_f0 both_3_28_f1 both_3_28_f2 both_3_28_f3
    both_3_28_t0 both_3_28_t1 both_3_28_t2 both_3_28_t3
theorem both_3_29_f0 : bothOKPart (cfg3 29) false 0 = true := by fast_decide
theorem both_3_29_f1 : bothOKPart (cfg3 29) false 1 = true := by fast_decide
theorem both_3_29_f2 : bothOKPart (cfg3 29) false 2 = true := by fast_decide
theorem both_3_29_f3 : bothOKPart (cfg3 29) false 3 = true := by fast_decide
theorem both_3_29_t0 : bothOKPart (cfg3 29) true 0 = true := by fast_decide
theorem both_3_29_t1 : bothOKPart (cfg3 29) true 1 = true := by fast_decide
theorem both_3_29_t2 : bothOKPart (cfg3 29) true 2 = true := by fast_decide
theorem both_3_29_t3 : bothOKPart (cfg3 29) true 3 = true := by fast_decide
theorem both_3_29 : bothOK (cfg3 29) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_29_f0 both_3_29_f1 both_3_29_f2 both_3_29_f3
    both_3_29_t0 both_3_29_t1 both_3_29_t2 both_3_29_t3
theorem both_3_30_f0 : bothOKPart (cfg3 30) false 0 = true := by fast_decide
theorem both_3_30_f1 : bothOKPart (cfg3 30) false 1 = true := by fast_decide
theorem both_3_30_f2 : bothOKPart (cfg3 30) false 2 = true := by fast_decide
theorem both_3_30_f3 : bothOKPart (cfg3 30) false 3 = true := by fast_decide
theorem both_3_30_t0 : bothOKPart (cfg3 30) true 0 = true := by fast_decide
theorem both_3_30_t1 : bothOKPart (cfg3 30) true 1 = true := by fast_decide
theorem both_3_30_t2 : bothOKPart (cfg3 30) true 2 = true := by fast_decide
theorem both_3_30_t3 : bothOKPart (cfg3 30) true 3 = true := by fast_decide
theorem both_3_30 : bothOK (cfg3 30) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_30_f0 both_3_30_f1 both_3_30_f2 both_3_30_f3
    both_3_30_t0 both_3_30_t1 both_3_30_t2 both_3_30_t3
theorem both_3_31_f0 : bothOKPart (cfg3 31) false 0 = true := by fast_decide
theorem both_3_31_f1 : bothOKPart (cfg3 31) false 1 = true := by fast_decide
theorem both_3_31_f2 : bothOKPart (cfg3 31) false 2 = true := by fast_decide
theorem both_3_31_f3 : bothOKPart (cfg3 31) false 3 = true := by fast_decide
theorem both_3_31_t0 : bothOKPart (cfg3 31) true 0 = true := by fast_decide
theorem both_3_31_t1 : bothOKPart (cfg3 31) true 1 = true := by fast_decide
theorem both_3_31_t2 : bothOKPart (cfg3 31) true 2 = true := by fast_decide
theorem both_3_31_t3 : bothOKPart (cfg3 31) true 3 = true := by fast_decide
theorem both_3_31 : bothOK (cfg3 31) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_31_f0 both_3_31_f1 both_3_31_f2 both_3_31_f3
    both_3_31_t0 both_3_31_t1 both_3_31_t2 both_3_31_t3
theorem both_3_32_f0 : bothOKPart (cfg3 32) false 0 = true := by fast_decide
theorem both_3_32_f1 : bothOKPart (cfg3 32) false 1 = true := by fast_decide
theorem both_3_32_f2 : bothOKPart (cfg3 32) false 2 = true := by fast_decide
theorem both_3_32_f3 : bothOKPart (cfg3 32) false 3 = true := by fast_decide
theorem both_3_32_t0 : bothOKPart (cfg3 32) true 0 = true := by fast_decide
theorem both_3_32_t1 : bothOKPart (cfg3 32) true 1 = true := by fast_decide
theorem both_3_32_t2 : bothOKPart (cfg3 32) true 2 = true := by fast_decide
theorem both_3_32_t3 : bothOKPart (cfg3 32) true 3 = true := by fast_decide
theorem both_3_32 : bothOK (cfg3 32) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_32_f0 both_3_32_f1 both_3_32_f2 both_3_32_f3
    both_3_32_t0 both_3_32_t1 both_3_32_t2 both_3_32_t3
theorem both_3_33_f0 : bothOKPart (cfg3 33) false 0 = true := by fast_decide
theorem both_3_33_f1 : bothOKPart (cfg3 33) false 1 = true := by fast_decide
theorem both_3_33_f2 : bothOKPart (cfg3 33) false 2 = true := by fast_decide
theorem both_3_33_f3 : bothOKPart (cfg3 33) false 3 = true := by fast_decide
theorem both_3_33_t0 : bothOKPart (cfg3 33) true 0 = true := by fast_decide
theorem both_3_33_t1 : bothOKPart (cfg3 33) true 1 = true := by fast_decide
theorem both_3_33_t2 : bothOKPart (cfg3 33) true 2 = true := by fast_decide
theorem both_3_33_t3 : bothOKPart (cfg3 33) true 3 = true := by fast_decide
theorem both_3_33 : bothOK (cfg3 33) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_33_f0 both_3_33_f1 both_3_33_f2 both_3_33_f3
    both_3_33_t0 both_3_33_t1 both_3_33_t2 both_3_33_t3
theorem both_3_34_f0 : bothOKPart (cfg3 34) false 0 = true := by fast_decide
theorem both_3_34_f1 : bothOKPart (cfg3 34) false 1 = true := by fast_decide
theorem both_3_34_f2 : bothOKPart (cfg3 34) false 2 = true := by fast_decide
theorem both_3_34_f3 : bothOKPart (cfg3 34) false 3 = true := by fast_decide
theorem both_3_34_t0 : bothOKPart (cfg3 34) true 0 = true := by fast_decide
theorem both_3_34_t1 : bothOKPart (cfg3 34) true 1 = true := by fast_decide
theorem both_3_34_t2 : bothOKPart (cfg3 34) true 2 = true := by fast_decide
theorem both_3_34_t3 : bothOKPart (cfg3 34) true 3 = true := by fast_decide
theorem both_3_34 : bothOK (cfg3 34) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_34_f0 both_3_34_f1 both_3_34_f2 both_3_34_f3
    both_3_34_t0 both_3_34_t1 both_3_34_t2 both_3_34_t3
theorem both_3_35_f0 : bothOKPart (cfg3 35) false 0 = true := by fast_decide
theorem both_3_35_f1 : bothOKPart (cfg3 35) false 1 = true := by fast_decide
theorem both_3_35_f2 : bothOKPart (cfg3 35) false 2 = true := by fast_decide
theorem both_3_35_f3 : bothOKPart (cfg3 35) false 3 = true := by fast_decide
theorem both_3_35_t0 : bothOKPart (cfg3 35) true 0 = true := by fast_decide
theorem both_3_35_t1 : bothOKPart (cfg3 35) true 1 = true := by fast_decide
theorem both_3_35_t2 : bothOKPart (cfg3 35) true 2 = true := by fast_decide
theorem both_3_35_t3 : bothOKPart (cfg3 35) true 3 = true := by fast_decide
theorem both_3_35 : bothOK (cfg3 35) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_35_f0 both_3_35_f1 both_3_35_f2 both_3_35_f3
    both_3_35_t0 both_3_35_t1 both_3_35_t2 both_3_35_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
