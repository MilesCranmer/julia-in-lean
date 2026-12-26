import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 48 to 59 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_48_f0 : bothOKPart (cfg3 48) false 0 = true := by fast_decide
theorem both_3_48_f1 : bothOKPart (cfg3 48) false 1 = true := by fast_decide
theorem both_3_48_f2 : bothOKPart (cfg3 48) false 2 = true := by fast_decide
theorem both_3_48_f3 : bothOKPart (cfg3 48) false 3 = true := by fast_decide
theorem both_3_48_t0 : bothOKPart (cfg3 48) true 0 = true := by fast_decide
theorem both_3_48_t1 : bothOKPart (cfg3 48) true 1 = true := by fast_decide
theorem both_3_48_t2 : bothOKPart (cfg3 48) true 2 = true := by fast_decide
theorem both_3_48_t3 : bothOKPart (cfg3 48) true 3 = true := by fast_decide
theorem both_3_48 : bothOK (cfg3 48) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_48_f0 both_3_48_f1 both_3_48_f2 both_3_48_f3
    both_3_48_t0 both_3_48_t1 both_3_48_t2 both_3_48_t3
theorem both_3_49_f0 : bothOKPart (cfg3 49) false 0 = true := by fast_decide
theorem both_3_49_f1 : bothOKPart (cfg3 49) false 1 = true := by fast_decide
theorem both_3_49_f2 : bothOKPart (cfg3 49) false 2 = true := by fast_decide
theorem both_3_49_f3 : bothOKPart (cfg3 49) false 3 = true := by fast_decide
theorem both_3_49_t0 : bothOKPart (cfg3 49) true 0 = true := by fast_decide
theorem both_3_49_t1 : bothOKPart (cfg3 49) true 1 = true := by fast_decide
theorem both_3_49_t2 : bothOKPart (cfg3 49) true 2 = true := by fast_decide
theorem both_3_49_t3 : bothOKPart (cfg3 49) true 3 = true := by fast_decide
theorem both_3_49 : bothOK (cfg3 49) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_49_f0 both_3_49_f1 both_3_49_f2 both_3_49_f3
    both_3_49_t0 both_3_49_t1 both_3_49_t2 both_3_49_t3
theorem both_3_50_f0 : bothOKPart (cfg3 50) false 0 = true := by fast_decide
theorem both_3_50_f1 : bothOKPart (cfg3 50) false 1 = true := by fast_decide
theorem both_3_50_f2 : bothOKPart (cfg3 50) false 2 = true := by fast_decide
theorem both_3_50_f3 : bothOKPart (cfg3 50) false 3 = true := by fast_decide
theorem both_3_50_t0 : bothOKPart (cfg3 50) true 0 = true := by fast_decide
theorem both_3_50_t1 : bothOKPart (cfg3 50) true 1 = true := by fast_decide
theorem both_3_50_t2 : bothOKPart (cfg3 50) true 2 = true := by fast_decide
theorem both_3_50_t3 : bothOKPart (cfg3 50) true 3 = true := by fast_decide
theorem both_3_50 : bothOK (cfg3 50) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_50_f0 both_3_50_f1 both_3_50_f2 both_3_50_f3
    both_3_50_t0 both_3_50_t1 both_3_50_t2 both_3_50_t3
theorem both_3_51_f0 : bothOKPart (cfg3 51) false 0 = true := by fast_decide
theorem both_3_51_f1 : bothOKPart (cfg3 51) false 1 = true := by fast_decide
theorem both_3_51_f2 : bothOKPart (cfg3 51) false 2 = true := by fast_decide
theorem both_3_51_f3 : bothOKPart (cfg3 51) false 3 = true := by fast_decide
theorem both_3_51_t0 : bothOKPart (cfg3 51) true 0 = true := by fast_decide
theorem both_3_51_t1 : bothOKPart (cfg3 51) true 1 = true := by fast_decide
theorem both_3_51_t2 : bothOKPart (cfg3 51) true 2 = true := by fast_decide
theorem both_3_51_t3 : bothOKPart (cfg3 51) true 3 = true := by fast_decide
theorem both_3_51 : bothOK (cfg3 51) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_51_f0 both_3_51_f1 both_3_51_f2 both_3_51_f3
    both_3_51_t0 both_3_51_t1 both_3_51_t2 both_3_51_t3
theorem both_3_52_f0 : bothOKPart (cfg3 52) false 0 = true := by fast_decide
theorem both_3_52_f1 : bothOKPart (cfg3 52) false 1 = true := by fast_decide
theorem both_3_52_f2 : bothOKPart (cfg3 52) false 2 = true := by fast_decide
theorem both_3_52_f3 : bothOKPart (cfg3 52) false 3 = true := by fast_decide
theorem both_3_52_t0 : bothOKPart (cfg3 52) true 0 = true := by fast_decide
theorem both_3_52_t1 : bothOKPart (cfg3 52) true 1 = true := by fast_decide
theorem both_3_52_t2 : bothOKPart (cfg3 52) true 2 = true := by fast_decide
theorem both_3_52_t3 : bothOKPart (cfg3 52) true 3 = true := by fast_decide
theorem both_3_52 : bothOK (cfg3 52) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_52_f0 both_3_52_f1 both_3_52_f2 both_3_52_f3
    both_3_52_t0 both_3_52_t1 both_3_52_t2 both_3_52_t3
theorem both_3_53_f0 : bothOKPart (cfg3 53) false 0 = true := by fast_decide
theorem both_3_53_f1 : bothOKPart (cfg3 53) false 1 = true := by fast_decide
theorem both_3_53_f2 : bothOKPart (cfg3 53) false 2 = true := by fast_decide
theorem both_3_53_f3 : bothOKPart (cfg3 53) false 3 = true := by fast_decide
theorem both_3_53_t0 : bothOKPart (cfg3 53) true 0 = true := by fast_decide
theorem both_3_53_t1 : bothOKPart (cfg3 53) true 1 = true := by fast_decide
theorem both_3_53_t2 : bothOKPart (cfg3 53) true 2 = true := by fast_decide
theorem both_3_53_t3 : bothOKPart (cfg3 53) true 3 = true := by fast_decide
theorem both_3_53 : bothOK (cfg3 53) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_53_f0 both_3_53_f1 both_3_53_f2 both_3_53_f3
    both_3_53_t0 both_3_53_t1 both_3_53_t2 both_3_53_t3
theorem both_3_54_f0 : bothOKPart (cfg3 54) false 0 = true := by fast_decide
theorem both_3_54_f1 : bothOKPart (cfg3 54) false 1 = true := by fast_decide
theorem both_3_54_f2 : bothOKPart (cfg3 54) false 2 = true := by fast_decide
theorem both_3_54_f3 : bothOKPart (cfg3 54) false 3 = true := by fast_decide
theorem both_3_54_t0 : bothOKPart (cfg3 54) true 0 = true := by fast_decide
theorem both_3_54_t1 : bothOKPart (cfg3 54) true 1 = true := by fast_decide
theorem both_3_54_t2 : bothOKPart (cfg3 54) true 2 = true := by fast_decide
theorem both_3_54_t3 : bothOKPart (cfg3 54) true 3 = true := by fast_decide
theorem both_3_54 : bothOK (cfg3 54) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_54_f0 both_3_54_f1 both_3_54_f2 both_3_54_f3
    both_3_54_t0 both_3_54_t1 both_3_54_t2 both_3_54_t3
theorem both_3_55_f0 : bothOKPart (cfg3 55) false 0 = true := by fast_decide
theorem both_3_55_f1 : bothOKPart (cfg3 55) false 1 = true := by fast_decide
theorem both_3_55_f2 : bothOKPart (cfg3 55) false 2 = true := by fast_decide
theorem both_3_55_f3 : bothOKPart (cfg3 55) false 3 = true := by fast_decide
theorem both_3_55_t0 : bothOKPart (cfg3 55) true 0 = true := by fast_decide
theorem both_3_55_t1 : bothOKPart (cfg3 55) true 1 = true := by fast_decide
theorem both_3_55_t2 : bothOKPart (cfg3 55) true 2 = true := by fast_decide
theorem both_3_55_t3 : bothOKPart (cfg3 55) true 3 = true := by fast_decide
theorem both_3_55 : bothOK (cfg3 55) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_55_f0 both_3_55_f1 both_3_55_f2 both_3_55_f3
    both_3_55_t0 both_3_55_t1 both_3_55_t2 both_3_55_t3
theorem both_3_56_f0 : bothOKPart (cfg3 56) false 0 = true := by fast_decide
theorem both_3_56_f1 : bothOKPart (cfg3 56) false 1 = true := by fast_decide
theorem both_3_56_f2 : bothOKPart (cfg3 56) false 2 = true := by fast_decide
theorem both_3_56_f3 : bothOKPart (cfg3 56) false 3 = true := by fast_decide
theorem both_3_56_t0 : bothOKPart (cfg3 56) true 0 = true := by fast_decide
theorem both_3_56_t1 : bothOKPart (cfg3 56) true 1 = true := by fast_decide
theorem both_3_56_t2 : bothOKPart (cfg3 56) true 2 = true := by fast_decide
theorem both_3_56_t3 : bothOKPart (cfg3 56) true 3 = true := by fast_decide
theorem both_3_56 : bothOK (cfg3 56) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_56_f0 both_3_56_f1 both_3_56_f2 both_3_56_f3
    both_3_56_t0 both_3_56_t1 both_3_56_t2 both_3_56_t3
theorem both_3_57_f0 : bothOKPart (cfg3 57) false 0 = true := by fast_decide
theorem both_3_57_f1 : bothOKPart (cfg3 57) false 1 = true := by fast_decide
theorem both_3_57_f2 : bothOKPart (cfg3 57) false 2 = true := by fast_decide
theorem both_3_57_f3 : bothOKPart (cfg3 57) false 3 = true := by fast_decide
theorem both_3_57_t0 : bothOKPart (cfg3 57) true 0 = true := by fast_decide
theorem both_3_57_t1 : bothOKPart (cfg3 57) true 1 = true := by fast_decide
theorem both_3_57_t2 : bothOKPart (cfg3 57) true 2 = true := by fast_decide
theorem both_3_57_t3 : bothOKPart (cfg3 57) true 3 = true := by fast_decide
theorem both_3_57 : bothOK (cfg3 57) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_57_f0 both_3_57_f1 both_3_57_f2 both_3_57_f3
    both_3_57_t0 both_3_57_t1 both_3_57_t2 both_3_57_t3
theorem both_3_58_f0 : bothOKPart (cfg3 58) false 0 = true := by fast_decide
theorem both_3_58_f1 : bothOKPart (cfg3 58) false 1 = true := by fast_decide
theorem both_3_58_f2 : bothOKPart (cfg3 58) false 2 = true := by fast_decide
theorem both_3_58_f3 : bothOKPart (cfg3 58) false 3 = true := by fast_decide
theorem both_3_58_t0 : bothOKPart (cfg3 58) true 0 = true := by fast_decide
theorem both_3_58_t1 : bothOKPart (cfg3 58) true 1 = true := by fast_decide
theorem both_3_58_t2 : bothOKPart (cfg3 58) true 2 = true := by fast_decide
theorem both_3_58_t3 : bothOKPart (cfg3 58) true 3 = true := by fast_decide
theorem both_3_58 : bothOK (cfg3 58) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_58_f0 both_3_58_f1 both_3_58_f2 both_3_58_f3
    both_3_58_t0 both_3_58_t1 both_3_58_t2 both_3_58_t3
theorem both_3_59_f0 : bothOKPart (cfg3 59) false 0 = true := by fast_decide
theorem both_3_59_f1 : bothOKPart (cfg3 59) false 1 = true := by fast_decide
theorem both_3_59_f2 : bothOKPart (cfg3 59) false 2 = true := by fast_decide
theorem both_3_59_f3 : bothOKPart (cfg3 59) false 3 = true := by fast_decide
theorem both_3_59_t0 : bothOKPart (cfg3 59) true 0 = true := by fast_decide
theorem both_3_59_t1 : bothOKPart (cfg3 59) true 1 = true := by fast_decide
theorem both_3_59_t2 : bothOKPart (cfg3 59) true 2 = true := by fast_decide
theorem both_3_59_t3 : bothOKPart (cfg3 59) true 3 = true := by fast_decide
theorem both_3_59 : bothOK (cfg3 59) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_59_f0 both_3_59_f1 both_3_59_f2 both_3_59_f3
    both_3_59_t0 both_3_59_t1 both_3_59_t2 both_3_59_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
