import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 60 to 71 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_60_f0 : bothOKPart (cfg3 60) false 0 = true := by fast_decide
theorem both_3_60_f1 : bothOKPart (cfg3 60) false 1 = true := by fast_decide
theorem both_3_60_f2 : bothOKPart (cfg3 60) false 2 = true := by fast_decide
theorem both_3_60_f3 : bothOKPart (cfg3 60) false 3 = true := by fast_decide
theorem both_3_60_t0 : bothOKPart (cfg3 60) true 0 = true := by fast_decide
theorem both_3_60_t1 : bothOKPart (cfg3 60) true 1 = true := by fast_decide
theorem both_3_60_t2 : bothOKPart (cfg3 60) true 2 = true := by fast_decide
theorem both_3_60_t3 : bothOKPart (cfg3 60) true 3 = true := by fast_decide
theorem both_3_60 : bothOK (cfg3 60) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_60_f0 both_3_60_f1 both_3_60_f2 both_3_60_f3
    both_3_60_t0 both_3_60_t1 both_3_60_t2 both_3_60_t3
theorem both_3_61_f0 : bothOKPart (cfg3 61) false 0 = true := by fast_decide
theorem both_3_61_f1 : bothOKPart (cfg3 61) false 1 = true := by fast_decide
theorem both_3_61_f2 : bothOKPart (cfg3 61) false 2 = true := by fast_decide
theorem both_3_61_f3 : bothOKPart (cfg3 61) false 3 = true := by fast_decide
theorem both_3_61_t0 : bothOKPart (cfg3 61) true 0 = true := by fast_decide
theorem both_3_61_t1 : bothOKPart (cfg3 61) true 1 = true := by fast_decide
theorem both_3_61_t2 : bothOKPart (cfg3 61) true 2 = true := by fast_decide
theorem both_3_61_t3 : bothOKPart (cfg3 61) true 3 = true := by fast_decide
theorem both_3_61 : bothOK (cfg3 61) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_61_f0 both_3_61_f1 both_3_61_f2 both_3_61_f3
    both_3_61_t0 both_3_61_t1 both_3_61_t2 both_3_61_t3
theorem both_3_62_f0 : bothOKPart (cfg3 62) false 0 = true := by fast_decide
theorem both_3_62_f1 : bothOKPart (cfg3 62) false 1 = true := by fast_decide
theorem both_3_62_f2 : bothOKPart (cfg3 62) false 2 = true := by fast_decide
theorem both_3_62_f3 : bothOKPart (cfg3 62) false 3 = true := by fast_decide
theorem both_3_62_t0 : bothOKPart (cfg3 62) true 0 = true := by fast_decide
theorem both_3_62_t1 : bothOKPart (cfg3 62) true 1 = true := by fast_decide
theorem both_3_62_t2 : bothOKPart (cfg3 62) true 2 = true := by fast_decide
theorem both_3_62_t3 : bothOKPart (cfg3 62) true 3 = true := by fast_decide
theorem both_3_62 : bothOK (cfg3 62) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_62_f0 both_3_62_f1 both_3_62_f2 both_3_62_f3
    both_3_62_t0 both_3_62_t1 both_3_62_t2 both_3_62_t3
theorem both_3_63_f0 : bothOKPart (cfg3 63) false 0 = true := by fast_decide
theorem both_3_63_f1 : bothOKPart (cfg3 63) false 1 = true := by fast_decide
theorem both_3_63_f2 : bothOKPart (cfg3 63) false 2 = true := by fast_decide
theorem both_3_63_f3 : bothOKPart (cfg3 63) false 3 = true := by fast_decide
theorem both_3_63_t0 : bothOKPart (cfg3 63) true 0 = true := by fast_decide
theorem both_3_63_t1 : bothOKPart (cfg3 63) true 1 = true := by fast_decide
theorem both_3_63_t2 : bothOKPart (cfg3 63) true 2 = true := by fast_decide
theorem both_3_63_t3 : bothOKPart (cfg3 63) true 3 = true := by fast_decide
theorem both_3_63 : bothOK (cfg3 63) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_63_f0 both_3_63_f1 both_3_63_f2 both_3_63_f3
    both_3_63_t0 both_3_63_t1 both_3_63_t2 both_3_63_t3
theorem both_3_64_f0 : bothOKPart (cfg3 64) false 0 = true := by fast_decide
theorem both_3_64_f1 : bothOKPart (cfg3 64) false 1 = true := by fast_decide
theorem both_3_64_f2 : bothOKPart (cfg3 64) false 2 = true := by fast_decide
theorem both_3_64_f3 : bothOKPart (cfg3 64) false 3 = true := by fast_decide
theorem both_3_64_t0 : bothOKPart (cfg3 64) true 0 = true := by fast_decide
theorem both_3_64_t1 : bothOKPart (cfg3 64) true 1 = true := by fast_decide
theorem both_3_64_t2 : bothOKPart (cfg3 64) true 2 = true := by fast_decide
theorem both_3_64_t3 : bothOKPart (cfg3 64) true 3 = true := by fast_decide
theorem both_3_64 : bothOK (cfg3 64) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_64_f0 both_3_64_f1 both_3_64_f2 both_3_64_f3
    both_3_64_t0 both_3_64_t1 both_3_64_t2 both_3_64_t3
theorem both_3_65_f0 : bothOKPart (cfg3 65) false 0 = true := by fast_decide
theorem both_3_65_f1 : bothOKPart (cfg3 65) false 1 = true := by fast_decide
theorem both_3_65_f2 : bothOKPart (cfg3 65) false 2 = true := by fast_decide
theorem both_3_65_f3 : bothOKPart (cfg3 65) false 3 = true := by fast_decide
theorem both_3_65_t0 : bothOKPart (cfg3 65) true 0 = true := by fast_decide
theorem both_3_65_t1 : bothOKPart (cfg3 65) true 1 = true := by fast_decide
theorem both_3_65_t2 : bothOKPart (cfg3 65) true 2 = true := by fast_decide
theorem both_3_65_t3 : bothOKPart (cfg3 65) true 3 = true := by fast_decide
theorem both_3_65 : bothOK (cfg3 65) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_65_f0 both_3_65_f1 both_3_65_f2 both_3_65_f3
    both_3_65_t0 both_3_65_t1 both_3_65_t2 both_3_65_t3
theorem both_3_66_f0 : bothOKPart (cfg3 66) false 0 = true := by fast_decide
theorem both_3_66_f1 : bothOKPart (cfg3 66) false 1 = true := by fast_decide
theorem both_3_66_f2 : bothOKPart (cfg3 66) false 2 = true := by fast_decide
theorem both_3_66_f3 : bothOKPart (cfg3 66) false 3 = true := by fast_decide
theorem both_3_66_t0 : bothOKPart (cfg3 66) true 0 = true := by fast_decide
theorem both_3_66_t1 : bothOKPart (cfg3 66) true 1 = true := by fast_decide
theorem both_3_66_t2 : bothOKPart (cfg3 66) true 2 = true := by fast_decide
theorem both_3_66_t3 : bothOKPart (cfg3 66) true 3 = true := by fast_decide
theorem both_3_66 : bothOK (cfg3 66) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_66_f0 both_3_66_f1 both_3_66_f2 both_3_66_f3
    both_3_66_t0 both_3_66_t1 both_3_66_t2 both_3_66_t3
theorem both_3_67_f0 : bothOKPart (cfg3 67) false 0 = true := by fast_decide
theorem both_3_67_f1 : bothOKPart (cfg3 67) false 1 = true := by fast_decide
theorem both_3_67_f2 : bothOKPart (cfg3 67) false 2 = true := by fast_decide
theorem both_3_67_f3 : bothOKPart (cfg3 67) false 3 = true := by fast_decide
theorem both_3_67_t0 : bothOKPart (cfg3 67) true 0 = true := by fast_decide
theorem both_3_67_t1 : bothOKPart (cfg3 67) true 1 = true := by fast_decide
theorem both_3_67_t2 : bothOKPart (cfg3 67) true 2 = true := by fast_decide
theorem both_3_67_t3 : bothOKPart (cfg3 67) true 3 = true := by fast_decide
theorem both_3_67 : bothOK (cfg3 67) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_67_f0 both_3_67_f1 both_3_67_f2 both_3_67_f3
    both_3_67_t0 both_3_67_t1 both_3_67_t2 both_3_67_t3
theorem both_3_68_f0 : bothOKPart (cfg3 68) false 0 = true := by fast_decide
theorem both_3_68_f1 : bothOKPart (cfg3 68) false 1 = true := by fast_decide
theorem both_3_68_f2 : bothOKPart (cfg3 68) false 2 = true := by fast_decide
theorem both_3_68_f3 : bothOKPart (cfg3 68) false 3 = true := by fast_decide
theorem both_3_68_t0 : bothOKPart (cfg3 68) true 0 = true := by fast_decide
theorem both_3_68_t1 : bothOKPart (cfg3 68) true 1 = true := by fast_decide
theorem both_3_68_t2 : bothOKPart (cfg3 68) true 2 = true := by fast_decide
theorem both_3_68_t3 : bothOKPart (cfg3 68) true 3 = true := by fast_decide
theorem both_3_68 : bothOK (cfg3 68) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_68_f0 both_3_68_f1 both_3_68_f2 both_3_68_f3
    both_3_68_t0 both_3_68_t1 both_3_68_t2 both_3_68_t3
theorem both_3_69_f0 : bothOKPart (cfg3 69) false 0 = true := by fast_decide
theorem both_3_69_f1 : bothOKPart (cfg3 69) false 1 = true := by fast_decide
theorem both_3_69_f2 : bothOKPart (cfg3 69) false 2 = true := by fast_decide
theorem both_3_69_f3 : bothOKPart (cfg3 69) false 3 = true := by fast_decide
theorem both_3_69_t0 : bothOKPart (cfg3 69) true 0 = true := by fast_decide
theorem both_3_69_t1 : bothOKPart (cfg3 69) true 1 = true := by fast_decide
theorem both_3_69_t2 : bothOKPart (cfg3 69) true 2 = true := by fast_decide
theorem both_3_69_t3 : bothOKPart (cfg3 69) true 3 = true := by fast_decide
theorem both_3_69 : bothOK (cfg3 69) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_69_f0 both_3_69_f1 both_3_69_f2 both_3_69_f3
    both_3_69_t0 both_3_69_t1 both_3_69_t2 both_3_69_t3
theorem both_3_70_f0 : bothOKPart (cfg3 70) false 0 = true := by fast_decide
theorem both_3_70_f1 : bothOKPart (cfg3 70) false 1 = true := by fast_decide
theorem both_3_70_f2 : bothOKPart (cfg3 70) false 2 = true := by fast_decide
theorem both_3_70_f3 : bothOKPart (cfg3 70) false 3 = true := by fast_decide
theorem both_3_70_t0 : bothOKPart (cfg3 70) true 0 = true := by fast_decide
theorem both_3_70_t1 : bothOKPart (cfg3 70) true 1 = true := by fast_decide
theorem both_3_70_t2 : bothOKPart (cfg3 70) true 2 = true := by fast_decide
theorem both_3_70_t3 : bothOKPart (cfg3 70) true 3 = true := by fast_decide
theorem both_3_70 : bothOK (cfg3 70) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_70_f0 both_3_70_f1 both_3_70_f2 both_3_70_f3
    both_3_70_t0 both_3_70_t1 both_3_70_t2 both_3_70_t3
theorem both_3_71_f0 : bothOKPart (cfg3 71) false 0 = true := by fast_decide
theorem both_3_71_f1 : bothOKPart (cfg3 71) false 1 = true := by fast_decide
theorem both_3_71_f2 : bothOKPart (cfg3 71) false 2 = true := by fast_decide
theorem both_3_71_f3 : bothOKPart (cfg3 71) false 3 = true := by fast_decide
theorem both_3_71_t0 : bothOKPart (cfg3 71) true 0 = true := by fast_decide
theorem both_3_71_t1 : bothOKPart (cfg3 71) true 1 = true := by fast_decide
theorem both_3_71_t2 : bothOKPart (cfg3 71) true 2 = true := by fast_decide
theorem both_3_71_t3 : bothOKPart (cfg3 71) true 3 = true := by fast_decide
theorem both_3_71 : bothOK (cfg3 71) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_71_f0 both_3_71_f1 both_3_71_f2 both_3_71_f3
    both_3_71_t0 both_3_71_t1 both_3_71_t2 both_3_71_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
