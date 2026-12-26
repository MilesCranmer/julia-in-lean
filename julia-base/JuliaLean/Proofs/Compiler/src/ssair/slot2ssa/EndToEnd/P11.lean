import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 132 to 143 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_132_f0 : bothOKPart (cfg3 132) false 0 = true := by fast_decide
theorem both_3_132_f1 : bothOKPart (cfg3 132) false 1 = true := by fast_decide
theorem both_3_132_f2 : bothOKPart (cfg3 132) false 2 = true := by fast_decide
theorem both_3_132_f3 : bothOKPart (cfg3 132) false 3 = true := by fast_decide
theorem both_3_132_t0 : bothOKPart (cfg3 132) true 0 = true := by fast_decide
theorem both_3_132_t1 : bothOKPart (cfg3 132) true 1 = true := by fast_decide
theorem both_3_132_t2 : bothOKPart (cfg3 132) true 2 = true := by fast_decide
theorem both_3_132_t3 : bothOKPart (cfg3 132) true 3 = true := by fast_decide
theorem both_3_132 : bothOK (cfg3 132) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_132_f0 both_3_132_f1 both_3_132_f2 both_3_132_f3
    both_3_132_t0 both_3_132_t1 both_3_132_t2 both_3_132_t3
theorem both_3_133_f0 : bothOKPart (cfg3 133) false 0 = true := by fast_decide
theorem both_3_133_f1 : bothOKPart (cfg3 133) false 1 = true := by fast_decide
theorem both_3_133_f2 : bothOKPart (cfg3 133) false 2 = true := by fast_decide
theorem both_3_133_f3 : bothOKPart (cfg3 133) false 3 = true := by fast_decide
theorem both_3_133_t0 : bothOKPart (cfg3 133) true 0 = true := by fast_decide
theorem both_3_133_t1 : bothOKPart (cfg3 133) true 1 = true := by fast_decide
theorem both_3_133_t2 : bothOKPart (cfg3 133) true 2 = true := by fast_decide
theorem both_3_133_t3 : bothOKPart (cfg3 133) true 3 = true := by fast_decide
theorem both_3_133 : bothOK (cfg3 133) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_133_f0 both_3_133_f1 both_3_133_f2 both_3_133_f3
    both_3_133_t0 both_3_133_t1 both_3_133_t2 both_3_133_t3
theorem both_3_134_f0 : bothOKPart (cfg3 134) false 0 = true := by fast_decide
theorem both_3_134_f1 : bothOKPart (cfg3 134) false 1 = true := by fast_decide
theorem both_3_134_f2 : bothOKPart (cfg3 134) false 2 = true := by fast_decide
theorem both_3_134_f3 : bothOKPart (cfg3 134) false 3 = true := by fast_decide
theorem both_3_134_t0 : bothOKPart (cfg3 134) true 0 = true := by fast_decide
theorem both_3_134_t1 : bothOKPart (cfg3 134) true 1 = true := by fast_decide
theorem both_3_134_t2 : bothOKPart (cfg3 134) true 2 = true := by fast_decide
theorem both_3_134_t3 : bothOKPart (cfg3 134) true 3 = true := by fast_decide
theorem both_3_134 : bothOK (cfg3 134) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_134_f0 both_3_134_f1 both_3_134_f2 both_3_134_f3
    both_3_134_t0 both_3_134_t1 both_3_134_t2 both_3_134_t3
theorem both_3_135_f0 : bothOKPart (cfg3 135) false 0 = true := by fast_decide
theorem both_3_135_f1 : bothOKPart (cfg3 135) false 1 = true := by fast_decide
theorem both_3_135_f2 : bothOKPart (cfg3 135) false 2 = true := by fast_decide
theorem both_3_135_f3 : bothOKPart (cfg3 135) false 3 = true := by fast_decide
theorem both_3_135_t0 : bothOKPart (cfg3 135) true 0 = true := by fast_decide
theorem both_3_135_t1 : bothOKPart (cfg3 135) true 1 = true := by fast_decide
theorem both_3_135_t2 : bothOKPart (cfg3 135) true 2 = true := by fast_decide
theorem both_3_135_t3 : bothOKPart (cfg3 135) true 3 = true := by fast_decide
theorem both_3_135 : bothOK (cfg3 135) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_135_f0 both_3_135_f1 both_3_135_f2 both_3_135_f3
    both_3_135_t0 both_3_135_t1 both_3_135_t2 both_3_135_t3
theorem both_3_136_f0 : bothOKPart (cfg3 136) false 0 = true := by fast_decide
theorem both_3_136_f1 : bothOKPart (cfg3 136) false 1 = true := by fast_decide
theorem both_3_136_f2 : bothOKPart (cfg3 136) false 2 = true := by fast_decide
theorem both_3_136_f3 : bothOKPart (cfg3 136) false 3 = true := by fast_decide
theorem both_3_136_t0 : bothOKPart (cfg3 136) true 0 = true := by fast_decide
theorem both_3_136_t1 : bothOKPart (cfg3 136) true 1 = true := by fast_decide
theorem both_3_136_t2 : bothOKPart (cfg3 136) true 2 = true := by fast_decide
theorem both_3_136_t3 : bothOKPart (cfg3 136) true 3 = true := by fast_decide
theorem both_3_136 : bothOK (cfg3 136) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_136_f0 both_3_136_f1 both_3_136_f2 both_3_136_f3
    both_3_136_t0 both_3_136_t1 both_3_136_t2 both_3_136_t3
theorem both_3_137_f0 : bothOKPart (cfg3 137) false 0 = true := by fast_decide
theorem both_3_137_f1 : bothOKPart (cfg3 137) false 1 = true := by fast_decide
theorem both_3_137_f2 : bothOKPart (cfg3 137) false 2 = true := by fast_decide
theorem both_3_137_f3 : bothOKPart (cfg3 137) false 3 = true := by fast_decide
theorem both_3_137_t0 : bothOKPart (cfg3 137) true 0 = true := by fast_decide
theorem both_3_137_t1 : bothOKPart (cfg3 137) true 1 = true := by fast_decide
theorem both_3_137_t2 : bothOKPart (cfg3 137) true 2 = true := by fast_decide
theorem both_3_137_t3 : bothOKPart (cfg3 137) true 3 = true := by fast_decide
theorem both_3_137 : bothOK (cfg3 137) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_137_f0 both_3_137_f1 both_3_137_f2 both_3_137_f3
    both_3_137_t0 both_3_137_t1 both_3_137_t2 both_3_137_t3
theorem both_3_138_f0 : bothOKPart (cfg3 138) false 0 = true := by fast_decide
theorem both_3_138_f1 : bothOKPart (cfg3 138) false 1 = true := by fast_decide
theorem both_3_138_f2 : bothOKPart (cfg3 138) false 2 = true := by fast_decide
theorem both_3_138_f3 : bothOKPart (cfg3 138) false 3 = true := by fast_decide
theorem both_3_138_t0 : bothOKPart (cfg3 138) true 0 = true := by fast_decide
theorem both_3_138_t1 : bothOKPart (cfg3 138) true 1 = true := by fast_decide
theorem both_3_138_t2 : bothOKPart (cfg3 138) true 2 = true := by fast_decide
theorem both_3_138_t3 : bothOKPart (cfg3 138) true 3 = true := by fast_decide
theorem both_3_138 : bothOK (cfg3 138) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_138_f0 both_3_138_f1 both_3_138_f2 both_3_138_f3
    both_3_138_t0 both_3_138_t1 both_3_138_t2 both_3_138_t3
theorem both_3_139_f0 : bothOKPart (cfg3 139) false 0 = true := by fast_decide
theorem both_3_139_f1 : bothOKPart (cfg3 139) false 1 = true := by fast_decide
theorem both_3_139_f2 : bothOKPart (cfg3 139) false 2 = true := by fast_decide
theorem both_3_139_f3 : bothOKPart (cfg3 139) false 3 = true := by fast_decide
theorem both_3_139_t0 : bothOKPart (cfg3 139) true 0 = true := by fast_decide
theorem both_3_139_t1 : bothOKPart (cfg3 139) true 1 = true := by fast_decide
theorem both_3_139_t2 : bothOKPart (cfg3 139) true 2 = true := by fast_decide
theorem both_3_139_t3 : bothOKPart (cfg3 139) true 3 = true := by fast_decide
theorem both_3_139 : bothOK (cfg3 139) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_139_f0 both_3_139_f1 both_3_139_f2 both_3_139_f3
    both_3_139_t0 both_3_139_t1 both_3_139_t2 both_3_139_t3
theorem both_3_140_f0 : bothOKPart (cfg3 140) false 0 = true := by fast_decide
theorem both_3_140_f1 : bothOKPart (cfg3 140) false 1 = true := by fast_decide
theorem both_3_140_f2 : bothOKPart (cfg3 140) false 2 = true := by fast_decide
theorem both_3_140_f3 : bothOKPart (cfg3 140) false 3 = true := by fast_decide
theorem both_3_140_t0 : bothOKPart (cfg3 140) true 0 = true := by fast_decide
theorem both_3_140_t1 : bothOKPart (cfg3 140) true 1 = true := by fast_decide
theorem both_3_140_t2 : bothOKPart (cfg3 140) true 2 = true := by fast_decide
theorem both_3_140_t3 : bothOKPart (cfg3 140) true 3 = true := by fast_decide
theorem both_3_140 : bothOK (cfg3 140) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_140_f0 both_3_140_f1 both_3_140_f2 both_3_140_f3
    both_3_140_t0 both_3_140_t1 both_3_140_t2 both_3_140_t3
theorem both_3_141_f0 : bothOKPart (cfg3 141) false 0 = true := by fast_decide
theorem both_3_141_f1 : bothOKPart (cfg3 141) false 1 = true := by fast_decide
theorem both_3_141_f2 : bothOKPart (cfg3 141) false 2 = true := by fast_decide
theorem both_3_141_f3 : bothOKPart (cfg3 141) false 3 = true := by fast_decide
theorem both_3_141_t0 : bothOKPart (cfg3 141) true 0 = true := by fast_decide
theorem both_3_141_t1 : bothOKPart (cfg3 141) true 1 = true := by fast_decide
theorem both_3_141_t2 : bothOKPart (cfg3 141) true 2 = true := by fast_decide
theorem both_3_141_t3 : bothOKPart (cfg3 141) true 3 = true := by fast_decide
theorem both_3_141 : bothOK (cfg3 141) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_141_f0 both_3_141_f1 both_3_141_f2 both_3_141_f3
    both_3_141_t0 both_3_141_t1 both_3_141_t2 both_3_141_t3
theorem both_3_142_f0 : bothOKPart (cfg3 142) false 0 = true := by fast_decide
theorem both_3_142_f1 : bothOKPart (cfg3 142) false 1 = true := by fast_decide
theorem both_3_142_f2 : bothOKPart (cfg3 142) false 2 = true := by fast_decide
theorem both_3_142_f3 : bothOKPart (cfg3 142) false 3 = true := by fast_decide
theorem both_3_142_t0 : bothOKPart (cfg3 142) true 0 = true := by fast_decide
theorem both_3_142_t1 : bothOKPart (cfg3 142) true 1 = true := by fast_decide
theorem both_3_142_t2 : bothOKPart (cfg3 142) true 2 = true := by fast_decide
theorem both_3_142_t3 : bothOKPart (cfg3 142) true 3 = true := by fast_decide
theorem both_3_142 : bothOK (cfg3 142) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_142_f0 both_3_142_f1 both_3_142_f2 both_3_142_f3
    both_3_142_t0 both_3_142_t1 both_3_142_t2 both_3_142_t3
theorem both_3_143_f0 : bothOKPart (cfg3 143) false 0 = true := by fast_decide
theorem both_3_143_f1 : bothOKPart (cfg3 143) false 1 = true := by fast_decide
theorem both_3_143_f2 : bothOKPart (cfg3 143) false 2 = true := by fast_decide
theorem both_3_143_f3 : bothOKPart (cfg3 143) false 3 = true := by fast_decide
theorem both_3_143_t0 : bothOKPart (cfg3 143) true 0 = true := by fast_decide
theorem both_3_143_t1 : bothOKPart (cfg3 143) true 1 = true := by fast_decide
theorem both_3_143_t2 : bothOKPart (cfg3 143) true 2 = true := by fast_decide
theorem both_3_143_t3 : bothOKPart (cfg3 143) true 3 = true := by fast_decide
theorem both_3_143 : bothOK (cfg3 143) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_143_f0 both_3_143_f1 both_3_143_f2 both_3_143_f3
    both_3_143_t0 both_3_143_t1 both_3_143_t2 both_3_143_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
