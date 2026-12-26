import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 72 to 83 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_72_f0 : bothOKPart (cfg3 72) false 0 = true := by fast_decide
theorem both_3_72_f1 : bothOKPart (cfg3 72) false 1 = true := by fast_decide
theorem both_3_72_f2 : bothOKPart (cfg3 72) false 2 = true := by fast_decide
theorem both_3_72_f3 : bothOKPart (cfg3 72) false 3 = true := by fast_decide
theorem both_3_72_t0 : bothOKPart (cfg3 72) true 0 = true := by fast_decide
theorem both_3_72_t1 : bothOKPart (cfg3 72) true 1 = true := by fast_decide
theorem both_3_72_t2 : bothOKPart (cfg3 72) true 2 = true := by fast_decide
theorem both_3_72_t3 : bothOKPart (cfg3 72) true 3 = true := by fast_decide
theorem both_3_72 : bothOK (cfg3 72) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_72_f0 both_3_72_f1 both_3_72_f2 both_3_72_f3
    both_3_72_t0 both_3_72_t1 both_3_72_t2 both_3_72_t3
theorem both_3_73_f0 : bothOKPart (cfg3 73) false 0 = true := by fast_decide
theorem both_3_73_f1 : bothOKPart (cfg3 73) false 1 = true := by fast_decide
theorem both_3_73_f2 : bothOKPart (cfg3 73) false 2 = true := by fast_decide
theorem both_3_73_f3 : bothOKPart (cfg3 73) false 3 = true := by fast_decide
theorem both_3_73_t0 : bothOKPart (cfg3 73) true 0 = true := by fast_decide
theorem both_3_73_t1 : bothOKPart (cfg3 73) true 1 = true := by fast_decide
theorem both_3_73_t2 : bothOKPart (cfg3 73) true 2 = true := by fast_decide
theorem both_3_73_t3 : bothOKPart (cfg3 73) true 3 = true := by fast_decide
theorem both_3_73 : bothOK (cfg3 73) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_73_f0 both_3_73_f1 both_3_73_f2 both_3_73_f3
    both_3_73_t0 both_3_73_t1 both_3_73_t2 both_3_73_t3
theorem both_3_74_f0 : bothOKPart (cfg3 74) false 0 = true := by fast_decide
theorem both_3_74_f1 : bothOKPart (cfg3 74) false 1 = true := by fast_decide
theorem both_3_74_f2 : bothOKPart (cfg3 74) false 2 = true := by fast_decide
theorem both_3_74_f3 : bothOKPart (cfg3 74) false 3 = true := by fast_decide
theorem both_3_74_t0 : bothOKPart (cfg3 74) true 0 = true := by fast_decide
theorem both_3_74_t1 : bothOKPart (cfg3 74) true 1 = true := by fast_decide
theorem both_3_74_t2 : bothOKPart (cfg3 74) true 2 = true := by fast_decide
theorem both_3_74_t3 : bothOKPart (cfg3 74) true 3 = true := by fast_decide
theorem both_3_74 : bothOK (cfg3 74) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_74_f0 both_3_74_f1 both_3_74_f2 both_3_74_f3
    both_3_74_t0 both_3_74_t1 both_3_74_t2 both_3_74_t3
theorem both_3_75_f0 : bothOKPart (cfg3 75) false 0 = true := by fast_decide
theorem both_3_75_f1 : bothOKPart (cfg3 75) false 1 = true := by fast_decide
theorem both_3_75_f2 : bothOKPart (cfg3 75) false 2 = true := by fast_decide
theorem both_3_75_f3 : bothOKPart (cfg3 75) false 3 = true := by fast_decide
theorem both_3_75_t0 : bothOKPart (cfg3 75) true 0 = true := by fast_decide
theorem both_3_75_t1 : bothOKPart (cfg3 75) true 1 = true := by fast_decide
theorem both_3_75_t2 : bothOKPart (cfg3 75) true 2 = true := by fast_decide
theorem both_3_75_t3 : bothOKPart (cfg3 75) true 3 = true := by fast_decide
theorem both_3_75 : bothOK (cfg3 75) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_75_f0 both_3_75_f1 both_3_75_f2 both_3_75_f3
    both_3_75_t0 both_3_75_t1 both_3_75_t2 both_3_75_t3
theorem both_3_76_f0 : bothOKPart (cfg3 76) false 0 = true := by fast_decide
theorem both_3_76_f1 : bothOKPart (cfg3 76) false 1 = true := by fast_decide
theorem both_3_76_f2 : bothOKPart (cfg3 76) false 2 = true := by fast_decide
theorem both_3_76_f3 : bothOKPart (cfg3 76) false 3 = true := by fast_decide
theorem both_3_76_t0 : bothOKPart (cfg3 76) true 0 = true := by fast_decide
theorem both_3_76_t1 : bothOKPart (cfg3 76) true 1 = true := by fast_decide
theorem both_3_76_t2 : bothOKPart (cfg3 76) true 2 = true := by fast_decide
theorem both_3_76_t3 : bothOKPart (cfg3 76) true 3 = true := by fast_decide
theorem both_3_76 : bothOK (cfg3 76) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_76_f0 both_3_76_f1 both_3_76_f2 both_3_76_f3
    both_3_76_t0 both_3_76_t1 both_3_76_t2 both_3_76_t3
theorem both_3_77_f0 : bothOKPart (cfg3 77) false 0 = true := by fast_decide
theorem both_3_77_f1 : bothOKPart (cfg3 77) false 1 = true := by fast_decide
theorem both_3_77_f2 : bothOKPart (cfg3 77) false 2 = true := by fast_decide
theorem both_3_77_f3 : bothOKPart (cfg3 77) false 3 = true := by fast_decide
theorem both_3_77_t0 : bothOKPart (cfg3 77) true 0 = true := by fast_decide
theorem both_3_77_t1 : bothOKPart (cfg3 77) true 1 = true := by fast_decide
theorem both_3_77_t2 : bothOKPart (cfg3 77) true 2 = true := by fast_decide
theorem both_3_77_t3 : bothOKPart (cfg3 77) true 3 = true := by fast_decide
theorem both_3_77 : bothOK (cfg3 77) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_77_f0 both_3_77_f1 both_3_77_f2 both_3_77_f3
    both_3_77_t0 both_3_77_t1 both_3_77_t2 both_3_77_t3
theorem both_3_78_f0 : bothOKPart (cfg3 78) false 0 = true := by fast_decide
theorem both_3_78_f1 : bothOKPart (cfg3 78) false 1 = true := by fast_decide
theorem both_3_78_f2 : bothOKPart (cfg3 78) false 2 = true := by fast_decide
theorem both_3_78_f3 : bothOKPart (cfg3 78) false 3 = true := by fast_decide
theorem both_3_78_t0 : bothOKPart (cfg3 78) true 0 = true := by fast_decide
theorem both_3_78_t1 : bothOKPart (cfg3 78) true 1 = true := by fast_decide
theorem both_3_78_t2 : bothOKPart (cfg3 78) true 2 = true := by fast_decide
theorem both_3_78_t3 : bothOKPart (cfg3 78) true 3 = true := by fast_decide
theorem both_3_78 : bothOK (cfg3 78) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_78_f0 both_3_78_f1 both_3_78_f2 both_3_78_f3
    both_3_78_t0 both_3_78_t1 both_3_78_t2 both_3_78_t3
theorem both_3_79_f0 : bothOKPart (cfg3 79) false 0 = true := by fast_decide
theorem both_3_79_f1 : bothOKPart (cfg3 79) false 1 = true := by fast_decide
theorem both_3_79_f2 : bothOKPart (cfg3 79) false 2 = true := by fast_decide
theorem both_3_79_f3 : bothOKPart (cfg3 79) false 3 = true := by fast_decide
theorem both_3_79_t0 : bothOKPart (cfg3 79) true 0 = true := by fast_decide
theorem both_3_79_t1 : bothOKPart (cfg3 79) true 1 = true := by fast_decide
theorem both_3_79_t2 : bothOKPart (cfg3 79) true 2 = true := by fast_decide
theorem both_3_79_t3 : bothOKPart (cfg3 79) true 3 = true := by fast_decide
theorem both_3_79 : bothOK (cfg3 79) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_79_f0 both_3_79_f1 both_3_79_f2 both_3_79_f3
    both_3_79_t0 both_3_79_t1 both_3_79_t2 both_3_79_t3
theorem both_3_80_f0 : bothOKPart (cfg3 80) false 0 = true := by fast_decide
theorem both_3_80_f1 : bothOKPart (cfg3 80) false 1 = true := by fast_decide
theorem both_3_80_f2 : bothOKPart (cfg3 80) false 2 = true := by fast_decide
theorem both_3_80_f3 : bothOKPart (cfg3 80) false 3 = true := by fast_decide
theorem both_3_80_t0 : bothOKPart (cfg3 80) true 0 = true := by fast_decide
theorem both_3_80_t1 : bothOKPart (cfg3 80) true 1 = true := by fast_decide
theorem both_3_80_t2 : bothOKPart (cfg3 80) true 2 = true := by fast_decide
theorem both_3_80_t3 : bothOKPart (cfg3 80) true 3 = true := by fast_decide
theorem both_3_80 : bothOK (cfg3 80) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_80_f0 both_3_80_f1 both_3_80_f2 both_3_80_f3
    both_3_80_t0 both_3_80_t1 both_3_80_t2 both_3_80_t3
theorem both_3_81_f0 : bothOKPart (cfg3 81) false 0 = true := by fast_decide
theorem both_3_81_f1 : bothOKPart (cfg3 81) false 1 = true := by fast_decide
theorem both_3_81_f2 : bothOKPart (cfg3 81) false 2 = true := by fast_decide
theorem both_3_81_f3 : bothOKPart (cfg3 81) false 3 = true := by fast_decide
theorem both_3_81_t0 : bothOKPart (cfg3 81) true 0 = true := by fast_decide
theorem both_3_81_t1 : bothOKPart (cfg3 81) true 1 = true := by fast_decide
theorem both_3_81_t2 : bothOKPart (cfg3 81) true 2 = true := by fast_decide
theorem both_3_81_t3 : bothOKPart (cfg3 81) true 3 = true := by fast_decide
theorem both_3_81 : bothOK (cfg3 81) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_81_f0 both_3_81_f1 both_3_81_f2 both_3_81_f3
    both_3_81_t0 both_3_81_t1 both_3_81_t2 both_3_81_t3
theorem both_3_82_f0 : bothOKPart (cfg3 82) false 0 = true := by fast_decide
theorem both_3_82_f1 : bothOKPart (cfg3 82) false 1 = true := by fast_decide
theorem both_3_82_f2 : bothOKPart (cfg3 82) false 2 = true := by fast_decide
theorem both_3_82_f3 : bothOKPart (cfg3 82) false 3 = true := by fast_decide
theorem both_3_82_t0 : bothOKPart (cfg3 82) true 0 = true := by fast_decide
theorem both_3_82_t1 : bothOKPart (cfg3 82) true 1 = true := by fast_decide
theorem both_3_82_t2 : bothOKPart (cfg3 82) true 2 = true := by fast_decide
theorem both_3_82_t3 : bothOKPart (cfg3 82) true 3 = true := by fast_decide
theorem both_3_82 : bothOK (cfg3 82) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_82_f0 both_3_82_f1 both_3_82_f2 both_3_82_f3
    both_3_82_t0 both_3_82_t1 both_3_82_t2 both_3_82_t3
theorem both_3_83_f0 : bothOKPart (cfg3 83) false 0 = true := by fast_decide
theorem both_3_83_f1 : bothOKPart (cfg3 83) false 1 = true := by fast_decide
theorem both_3_83_f2 : bothOKPart (cfg3 83) false 2 = true := by fast_decide
theorem both_3_83_f3 : bothOKPart (cfg3 83) false 3 = true := by fast_decide
theorem both_3_83_t0 : bothOKPart (cfg3 83) true 0 = true := by fast_decide
theorem both_3_83_t1 : bothOKPart (cfg3 83) true 1 = true := by fast_decide
theorem both_3_83_t2 : bothOKPart (cfg3 83) true 2 = true := by fast_decide
theorem both_3_83_t3 : bothOKPart (cfg3 83) true 3 = true := by fast_decide
theorem both_3_83 : bothOK (cfg3 83) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_83_f0 both_3_83_f1 both_3_83_f2 both_3_83_f3
    both_3_83_t0 both_3_83_t1 both_3_83_t2 both_3_83_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
