import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 96 to 107 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_96_f0 : bothOKPart (cfg3 96) false 0 = true := by fast_decide
theorem both_3_96_f1 : bothOKPart (cfg3 96) false 1 = true := by fast_decide
theorem both_3_96_f2 : bothOKPart (cfg3 96) false 2 = true := by fast_decide
theorem both_3_96_f3 : bothOKPart (cfg3 96) false 3 = true := by fast_decide
theorem both_3_96_t0 : bothOKPart (cfg3 96) true 0 = true := by fast_decide
theorem both_3_96_t1 : bothOKPart (cfg3 96) true 1 = true := by fast_decide
theorem both_3_96_t2 : bothOKPart (cfg3 96) true 2 = true := by fast_decide
theorem both_3_96_t3 : bothOKPart (cfg3 96) true 3 = true := by fast_decide
theorem both_3_96 : bothOK (cfg3 96) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_96_f0 both_3_96_f1 both_3_96_f2 both_3_96_f3
    both_3_96_t0 both_3_96_t1 both_3_96_t2 both_3_96_t3
theorem both_3_97_f0 : bothOKPart (cfg3 97) false 0 = true := by fast_decide
theorem both_3_97_f1 : bothOKPart (cfg3 97) false 1 = true := by fast_decide
theorem both_3_97_f2 : bothOKPart (cfg3 97) false 2 = true := by fast_decide
theorem both_3_97_f3 : bothOKPart (cfg3 97) false 3 = true := by fast_decide
theorem both_3_97_t0 : bothOKPart (cfg3 97) true 0 = true := by fast_decide
theorem both_3_97_t1 : bothOKPart (cfg3 97) true 1 = true := by fast_decide
theorem both_3_97_t2 : bothOKPart (cfg3 97) true 2 = true := by fast_decide
theorem both_3_97_t3 : bothOKPart (cfg3 97) true 3 = true := by fast_decide
theorem both_3_97 : bothOK (cfg3 97) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_97_f0 both_3_97_f1 both_3_97_f2 both_3_97_f3
    both_3_97_t0 both_3_97_t1 both_3_97_t2 both_3_97_t3
theorem both_3_98_f0 : bothOKPart (cfg3 98) false 0 = true := by fast_decide
theorem both_3_98_f1 : bothOKPart (cfg3 98) false 1 = true := by fast_decide
theorem both_3_98_f2 : bothOKPart (cfg3 98) false 2 = true := by fast_decide
theorem both_3_98_f3 : bothOKPart (cfg3 98) false 3 = true := by fast_decide
theorem both_3_98_t0 : bothOKPart (cfg3 98) true 0 = true := by fast_decide
theorem both_3_98_t1 : bothOKPart (cfg3 98) true 1 = true := by fast_decide
theorem both_3_98_t2 : bothOKPart (cfg3 98) true 2 = true := by fast_decide
theorem both_3_98_t3 : bothOKPart (cfg3 98) true 3 = true := by fast_decide
theorem both_3_98 : bothOK (cfg3 98) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_98_f0 both_3_98_f1 both_3_98_f2 both_3_98_f3
    both_3_98_t0 both_3_98_t1 both_3_98_t2 both_3_98_t3
theorem both_3_99_f0 : bothOKPart (cfg3 99) false 0 = true := by fast_decide
theorem both_3_99_f1 : bothOKPart (cfg3 99) false 1 = true := by fast_decide
theorem both_3_99_f2 : bothOKPart (cfg3 99) false 2 = true := by fast_decide
theorem both_3_99_f3 : bothOKPart (cfg3 99) false 3 = true := by fast_decide
theorem both_3_99_t0 : bothOKPart (cfg3 99) true 0 = true := by fast_decide
theorem both_3_99_t1 : bothOKPart (cfg3 99) true 1 = true := by fast_decide
theorem both_3_99_t2 : bothOKPart (cfg3 99) true 2 = true := by fast_decide
theorem both_3_99_t3 : bothOKPart (cfg3 99) true 3 = true := by fast_decide
theorem both_3_99 : bothOK (cfg3 99) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_99_f0 both_3_99_f1 both_3_99_f2 both_3_99_f3
    both_3_99_t0 both_3_99_t1 both_3_99_t2 both_3_99_t3
theorem both_3_100_f0 : bothOKPart (cfg3 100) false 0 = true := by fast_decide
theorem both_3_100_f1 : bothOKPart (cfg3 100) false 1 = true := by fast_decide
theorem both_3_100_f2 : bothOKPart (cfg3 100) false 2 = true := by fast_decide
theorem both_3_100_f3 : bothOKPart (cfg3 100) false 3 = true := by fast_decide
theorem both_3_100_t0 : bothOKPart (cfg3 100) true 0 = true := by fast_decide
theorem both_3_100_t1 : bothOKPart (cfg3 100) true 1 = true := by fast_decide
theorem both_3_100_t2 : bothOKPart (cfg3 100) true 2 = true := by fast_decide
theorem both_3_100_t3 : bothOKPart (cfg3 100) true 3 = true := by fast_decide
theorem both_3_100 : bothOK (cfg3 100) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_100_f0 both_3_100_f1 both_3_100_f2 both_3_100_f3
    both_3_100_t0 both_3_100_t1 both_3_100_t2 both_3_100_t3
theorem both_3_101_f0 : bothOKPart (cfg3 101) false 0 = true := by fast_decide
theorem both_3_101_f1 : bothOKPart (cfg3 101) false 1 = true := by fast_decide
theorem both_3_101_f2 : bothOKPart (cfg3 101) false 2 = true := by fast_decide
theorem both_3_101_f3 : bothOKPart (cfg3 101) false 3 = true := by fast_decide
theorem both_3_101_t0 : bothOKPart (cfg3 101) true 0 = true := by fast_decide
theorem both_3_101_t1 : bothOKPart (cfg3 101) true 1 = true := by fast_decide
theorem both_3_101_t2 : bothOKPart (cfg3 101) true 2 = true := by fast_decide
theorem both_3_101_t3 : bothOKPart (cfg3 101) true 3 = true := by fast_decide
theorem both_3_101 : bothOK (cfg3 101) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_101_f0 both_3_101_f1 both_3_101_f2 both_3_101_f3
    both_3_101_t0 both_3_101_t1 both_3_101_t2 both_3_101_t3
theorem both_3_102_f0 : bothOKPart (cfg3 102) false 0 = true := by fast_decide
theorem both_3_102_f1 : bothOKPart (cfg3 102) false 1 = true := by fast_decide
theorem both_3_102_f2 : bothOKPart (cfg3 102) false 2 = true := by fast_decide
theorem both_3_102_f3 : bothOKPart (cfg3 102) false 3 = true := by fast_decide
theorem both_3_102_t0 : bothOKPart (cfg3 102) true 0 = true := by fast_decide
theorem both_3_102_t1 : bothOKPart (cfg3 102) true 1 = true := by fast_decide
theorem both_3_102_t2 : bothOKPart (cfg3 102) true 2 = true := by fast_decide
theorem both_3_102_t3 : bothOKPart (cfg3 102) true 3 = true := by fast_decide
theorem both_3_102 : bothOK (cfg3 102) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_102_f0 both_3_102_f1 both_3_102_f2 both_3_102_f3
    both_3_102_t0 both_3_102_t1 both_3_102_t2 both_3_102_t3
theorem both_3_103_f0 : bothOKPart (cfg3 103) false 0 = true := by fast_decide
theorem both_3_103_f1 : bothOKPart (cfg3 103) false 1 = true := by fast_decide
theorem both_3_103_f2 : bothOKPart (cfg3 103) false 2 = true := by fast_decide
theorem both_3_103_f3 : bothOKPart (cfg3 103) false 3 = true := by fast_decide
theorem both_3_103_t0 : bothOKPart (cfg3 103) true 0 = true := by fast_decide
theorem both_3_103_t1 : bothOKPart (cfg3 103) true 1 = true := by fast_decide
theorem both_3_103_t2 : bothOKPart (cfg3 103) true 2 = true := by fast_decide
theorem both_3_103_t3 : bothOKPart (cfg3 103) true 3 = true := by fast_decide
theorem both_3_103 : bothOK (cfg3 103) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_103_f0 both_3_103_f1 both_3_103_f2 both_3_103_f3
    both_3_103_t0 both_3_103_t1 both_3_103_t2 both_3_103_t3
theorem both_3_104_f0 : bothOKPart (cfg3 104) false 0 = true := by fast_decide
theorem both_3_104_f1 : bothOKPart (cfg3 104) false 1 = true := by fast_decide
theorem both_3_104_f2 : bothOKPart (cfg3 104) false 2 = true := by fast_decide
theorem both_3_104_f3 : bothOKPart (cfg3 104) false 3 = true := by fast_decide
theorem both_3_104_t0 : bothOKPart (cfg3 104) true 0 = true := by fast_decide
theorem both_3_104_t1 : bothOKPart (cfg3 104) true 1 = true := by fast_decide
theorem both_3_104_t2 : bothOKPart (cfg3 104) true 2 = true := by fast_decide
theorem both_3_104_t3 : bothOKPart (cfg3 104) true 3 = true := by fast_decide
theorem both_3_104 : bothOK (cfg3 104) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_104_f0 both_3_104_f1 both_3_104_f2 both_3_104_f3
    both_3_104_t0 both_3_104_t1 both_3_104_t2 both_3_104_t3
theorem both_3_105_f0 : bothOKPart (cfg3 105) false 0 = true := by fast_decide
theorem both_3_105_f1 : bothOKPart (cfg3 105) false 1 = true := by fast_decide
theorem both_3_105_f2 : bothOKPart (cfg3 105) false 2 = true := by fast_decide
theorem both_3_105_f3 : bothOKPart (cfg3 105) false 3 = true := by fast_decide
theorem both_3_105_t0 : bothOKPart (cfg3 105) true 0 = true := by fast_decide
theorem both_3_105_t1 : bothOKPart (cfg3 105) true 1 = true := by fast_decide
theorem both_3_105_t2 : bothOKPart (cfg3 105) true 2 = true := by fast_decide
theorem both_3_105_t3 : bothOKPart (cfg3 105) true 3 = true := by fast_decide
theorem both_3_105 : bothOK (cfg3 105) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_105_f0 both_3_105_f1 both_3_105_f2 both_3_105_f3
    both_3_105_t0 both_3_105_t1 both_3_105_t2 both_3_105_t3
theorem both_3_106_f0 : bothOKPart (cfg3 106) false 0 = true := by fast_decide
theorem both_3_106_f1 : bothOKPart (cfg3 106) false 1 = true := by fast_decide
theorem both_3_106_f2 : bothOKPart (cfg3 106) false 2 = true := by fast_decide
theorem both_3_106_f3 : bothOKPart (cfg3 106) false 3 = true := by fast_decide
theorem both_3_106_t0 : bothOKPart (cfg3 106) true 0 = true := by fast_decide
theorem both_3_106_t1 : bothOKPart (cfg3 106) true 1 = true := by fast_decide
theorem both_3_106_t2 : bothOKPart (cfg3 106) true 2 = true := by fast_decide
theorem both_3_106_t3 : bothOKPart (cfg3 106) true 3 = true := by fast_decide
theorem both_3_106 : bothOK (cfg3 106) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_106_f0 both_3_106_f1 both_3_106_f2 both_3_106_f3
    both_3_106_t0 both_3_106_t1 both_3_106_t2 both_3_106_t3
theorem both_3_107_f0 : bothOKPart (cfg3 107) false 0 = true := by fast_decide
theorem both_3_107_f1 : bothOKPart (cfg3 107) false 1 = true := by fast_decide
theorem both_3_107_f2 : bothOKPart (cfg3 107) false 2 = true := by fast_decide
theorem both_3_107_f3 : bothOKPart (cfg3 107) false 3 = true := by fast_decide
theorem both_3_107_t0 : bothOKPart (cfg3 107) true 0 = true := by fast_decide
theorem both_3_107_t1 : bothOKPart (cfg3 107) true 1 = true := by fast_decide
theorem both_3_107_t2 : bothOKPart (cfg3 107) true 2 = true := by fast_decide
theorem both_3_107_t3 : bothOKPart (cfg3 107) true 3 = true := by fast_decide
theorem both_3_107 : bothOK (cfg3 107) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_107_f0 both_3_107_f1 both_3_107_f2 both_3_107_f3
    both_3_107_t0 both_3_107_t1 both_3_107_t2 both_3_107_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
