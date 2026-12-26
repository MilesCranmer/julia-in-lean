import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 120 to 131 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_120_f0 : bothOKPart (cfg3 120) false 0 = true := by fast_decide
theorem both_3_120_f1 : bothOKPart (cfg3 120) false 1 = true := by fast_decide
theorem both_3_120_f2 : bothOKPart (cfg3 120) false 2 = true := by fast_decide
theorem both_3_120_f3 : bothOKPart (cfg3 120) false 3 = true := by fast_decide
theorem both_3_120_t0 : bothOKPart (cfg3 120) true 0 = true := by fast_decide
theorem both_3_120_t1 : bothOKPart (cfg3 120) true 1 = true := by fast_decide
theorem both_3_120_t2 : bothOKPart (cfg3 120) true 2 = true := by fast_decide
theorem both_3_120_t3 : bothOKPart (cfg3 120) true 3 = true := by fast_decide
theorem both_3_120 : bothOK (cfg3 120) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_120_f0 both_3_120_f1 both_3_120_f2 both_3_120_f3
    both_3_120_t0 both_3_120_t1 both_3_120_t2 both_3_120_t3
theorem both_3_121_f0 : bothOKPart (cfg3 121) false 0 = true := by fast_decide
theorem both_3_121_f1 : bothOKPart (cfg3 121) false 1 = true := by fast_decide
theorem both_3_121_f2 : bothOKPart (cfg3 121) false 2 = true := by fast_decide
theorem both_3_121_f3 : bothOKPart (cfg3 121) false 3 = true := by fast_decide
theorem both_3_121_t0 : bothOKPart (cfg3 121) true 0 = true := by fast_decide
theorem both_3_121_t1 : bothOKPart (cfg3 121) true 1 = true := by fast_decide
theorem both_3_121_t2 : bothOKPart (cfg3 121) true 2 = true := by fast_decide
theorem both_3_121_t3 : bothOKPart (cfg3 121) true 3 = true := by fast_decide
theorem both_3_121 : bothOK (cfg3 121) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_121_f0 both_3_121_f1 both_3_121_f2 both_3_121_f3
    both_3_121_t0 both_3_121_t1 both_3_121_t2 both_3_121_t3
theorem both_3_122_f0 : bothOKPart (cfg3 122) false 0 = true := by fast_decide
theorem both_3_122_f1 : bothOKPart (cfg3 122) false 1 = true := by fast_decide
theorem both_3_122_f2 : bothOKPart (cfg3 122) false 2 = true := by fast_decide
theorem both_3_122_f3 : bothOKPart (cfg3 122) false 3 = true := by fast_decide
theorem both_3_122_t0 : bothOKPart (cfg3 122) true 0 = true := by fast_decide
theorem both_3_122_t1 : bothOKPart (cfg3 122) true 1 = true := by fast_decide
theorem both_3_122_t2 : bothOKPart (cfg3 122) true 2 = true := by fast_decide
theorem both_3_122_t3 : bothOKPart (cfg3 122) true 3 = true := by fast_decide
theorem both_3_122 : bothOK (cfg3 122) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_122_f0 both_3_122_f1 both_3_122_f2 both_3_122_f3
    both_3_122_t0 both_3_122_t1 both_3_122_t2 both_3_122_t3
theorem both_3_123_f0 : bothOKPart (cfg3 123) false 0 = true := by fast_decide
theorem both_3_123_f1 : bothOKPart (cfg3 123) false 1 = true := by fast_decide
theorem both_3_123_f2 : bothOKPart (cfg3 123) false 2 = true := by fast_decide
theorem both_3_123_f3 : bothOKPart (cfg3 123) false 3 = true := by fast_decide
theorem both_3_123_t0 : bothOKPart (cfg3 123) true 0 = true := by fast_decide
theorem both_3_123_t1 : bothOKPart (cfg3 123) true 1 = true := by fast_decide
theorem both_3_123_t2 : bothOKPart (cfg3 123) true 2 = true := by fast_decide
theorem both_3_123_t3 : bothOKPart (cfg3 123) true 3 = true := by fast_decide
theorem both_3_123 : bothOK (cfg3 123) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_123_f0 both_3_123_f1 both_3_123_f2 both_3_123_f3
    both_3_123_t0 both_3_123_t1 both_3_123_t2 both_3_123_t3
theorem both_3_124_f0 : bothOKPart (cfg3 124) false 0 = true := by fast_decide
theorem both_3_124_f1 : bothOKPart (cfg3 124) false 1 = true := by fast_decide
theorem both_3_124_f2 : bothOKPart (cfg3 124) false 2 = true := by fast_decide
theorem both_3_124_f3 : bothOKPart (cfg3 124) false 3 = true := by fast_decide
theorem both_3_124_t0 : bothOKPart (cfg3 124) true 0 = true := by fast_decide
theorem both_3_124_t1 : bothOKPart (cfg3 124) true 1 = true := by fast_decide
theorem both_3_124_t2 : bothOKPart (cfg3 124) true 2 = true := by fast_decide
theorem both_3_124_t3 : bothOKPart (cfg3 124) true 3 = true := by fast_decide
theorem both_3_124 : bothOK (cfg3 124) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_124_f0 both_3_124_f1 both_3_124_f2 both_3_124_f3
    both_3_124_t0 both_3_124_t1 both_3_124_t2 both_3_124_t3
theorem both_3_125_f0 : bothOKPart (cfg3 125) false 0 = true := by fast_decide
theorem both_3_125_f1 : bothOKPart (cfg3 125) false 1 = true := by fast_decide
theorem both_3_125_f2 : bothOKPart (cfg3 125) false 2 = true := by fast_decide
theorem both_3_125_f3 : bothOKPart (cfg3 125) false 3 = true := by fast_decide
theorem both_3_125_t0 : bothOKPart (cfg3 125) true 0 = true := by fast_decide
theorem both_3_125_t1 : bothOKPart (cfg3 125) true 1 = true := by fast_decide
theorem both_3_125_t2 : bothOKPart (cfg3 125) true 2 = true := by fast_decide
theorem both_3_125_t3 : bothOKPart (cfg3 125) true 3 = true := by fast_decide
theorem both_3_125 : bothOK (cfg3 125) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_125_f0 both_3_125_f1 both_3_125_f2 both_3_125_f3
    both_3_125_t0 both_3_125_t1 both_3_125_t2 both_3_125_t3
theorem both_3_126_f0 : bothOKPart (cfg3 126) false 0 = true := by fast_decide
theorem both_3_126_f1 : bothOKPart (cfg3 126) false 1 = true := by fast_decide
theorem both_3_126_f2 : bothOKPart (cfg3 126) false 2 = true := by fast_decide
theorem both_3_126_f3 : bothOKPart (cfg3 126) false 3 = true := by fast_decide
theorem both_3_126_t0 : bothOKPart (cfg3 126) true 0 = true := by fast_decide
theorem both_3_126_t1 : bothOKPart (cfg3 126) true 1 = true := by fast_decide
theorem both_3_126_t2 : bothOKPart (cfg3 126) true 2 = true := by fast_decide
theorem both_3_126_t3 : bothOKPart (cfg3 126) true 3 = true := by fast_decide
theorem both_3_126 : bothOK (cfg3 126) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_126_f0 both_3_126_f1 both_3_126_f2 both_3_126_f3
    both_3_126_t0 both_3_126_t1 both_3_126_t2 both_3_126_t3
theorem both_3_127_f0 : bothOKPart (cfg3 127) false 0 = true := by fast_decide
theorem both_3_127_f1 : bothOKPart (cfg3 127) false 1 = true := by fast_decide
theorem both_3_127_f2 : bothOKPart (cfg3 127) false 2 = true := by fast_decide
theorem both_3_127_f3 : bothOKPart (cfg3 127) false 3 = true := by fast_decide
theorem both_3_127_t0 : bothOKPart (cfg3 127) true 0 = true := by fast_decide
theorem both_3_127_t1 : bothOKPart (cfg3 127) true 1 = true := by fast_decide
theorem both_3_127_t2 : bothOKPart (cfg3 127) true 2 = true := by fast_decide
theorem both_3_127_t3 : bothOKPart (cfg3 127) true 3 = true := by fast_decide
theorem both_3_127 : bothOK (cfg3 127) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_127_f0 both_3_127_f1 both_3_127_f2 both_3_127_f3
    both_3_127_t0 both_3_127_t1 both_3_127_t2 both_3_127_t3
theorem both_3_128_f0 : bothOKPart (cfg3 128) false 0 = true := by fast_decide
theorem both_3_128_f1 : bothOKPart (cfg3 128) false 1 = true := by fast_decide
theorem both_3_128_f2 : bothOKPart (cfg3 128) false 2 = true := by fast_decide
theorem both_3_128_f3 : bothOKPart (cfg3 128) false 3 = true := by fast_decide
theorem both_3_128_t0 : bothOKPart (cfg3 128) true 0 = true := by fast_decide
theorem both_3_128_t1 : bothOKPart (cfg3 128) true 1 = true := by fast_decide
theorem both_3_128_t2 : bothOKPart (cfg3 128) true 2 = true := by fast_decide
theorem both_3_128_t3 : bothOKPart (cfg3 128) true 3 = true := by fast_decide
theorem both_3_128 : bothOK (cfg3 128) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_128_f0 both_3_128_f1 both_3_128_f2 both_3_128_f3
    both_3_128_t0 both_3_128_t1 both_3_128_t2 both_3_128_t3
theorem both_3_129_f0 : bothOKPart (cfg3 129) false 0 = true := by fast_decide
theorem both_3_129_f1 : bothOKPart (cfg3 129) false 1 = true := by fast_decide
theorem both_3_129_f2 : bothOKPart (cfg3 129) false 2 = true := by fast_decide
theorem both_3_129_f3 : bothOKPart (cfg3 129) false 3 = true := by fast_decide
theorem both_3_129_t0 : bothOKPart (cfg3 129) true 0 = true := by fast_decide
theorem both_3_129_t1 : bothOKPart (cfg3 129) true 1 = true := by fast_decide
theorem both_3_129_t2 : bothOKPart (cfg3 129) true 2 = true := by fast_decide
theorem both_3_129_t3 : bothOKPart (cfg3 129) true 3 = true := by fast_decide
theorem both_3_129 : bothOK (cfg3 129) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_129_f0 both_3_129_f1 both_3_129_f2 both_3_129_f3
    both_3_129_t0 both_3_129_t1 both_3_129_t2 both_3_129_t3
theorem both_3_130_f0 : bothOKPart (cfg3 130) false 0 = true := by fast_decide
theorem both_3_130_f1 : bothOKPart (cfg3 130) false 1 = true := by fast_decide
theorem both_3_130_f2 : bothOKPart (cfg3 130) false 2 = true := by fast_decide
theorem both_3_130_f3 : bothOKPart (cfg3 130) false 3 = true := by fast_decide
theorem both_3_130_t0 : bothOKPart (cfg3 130) true 0 = true := by fast_decide
theorem both_3_130_t1 : bothOKPart (cfg3 130) true 1 = true := by fast_decide
theorem both_3_130_t2 : bothOKPart (cfg3 130) true 2 = true := by fast_decide
theorem both_3_130_t3 : bothOKPart (cfg3 130) true 3 = true := by fast_decide
theorem both_3_130 : bothOK (cfg3 130) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_130_f0 both_3_130_f1 both_3_130_f2 both_3_130_f3
    both_3_130_t0 both_3_130_t1 both_3_130_t2 both_3_130_t3
theorem both_3_131_f0 : bothOKPart (cfg3 131) false 0 = true := by fast_decide
theorem both_3_131_f1 : bothOKPart (cfg3 131) false 1 = true := by fast_decide
theorem both_3_131_f2 : bothOKPart (cfg3 131) false 2 = true := by fast_decide
theorem both_3_131_f3 : bothOKPart (cfg3 131) false 3 = true := by fast_decide
theorem both_3_131_t0 : bothOKPart (cfg3 131) true 0 = true := by fast_decide
theorem both_3_131_t1 : bothOKPart (cfg3 131) true 1 = true := by fast_decide
theorem both_3_131_t2 : bothOKPart (cfg3 131) true 2 = true := by fast_decide
theorem both_3_131_t3 : bothOKPart (cfg3 131) true 3 = true := by fast_decide
theorem both_3_131 : bothOK (cfg3 131) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_131_f0 both_3_131_f1 both_3_131_f2 both_3_131_f3
    both_3_131_t0 both_3_131_t1 both_3_131_t2 both_3_131_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
