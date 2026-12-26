import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 108 to 119 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_108_f0 : bothOKPart (cfg3 108) false 0 = true := by fast_decide
theorem both_3_108_f1 : bothOKPart (cfg3 108) false 1 = true := by fast_decide
theorem both_3_108_f2 : bothOKPart (cfg3 108) false 2 = true := by fast_decide
theorem both_3_108_f3 : bothOKPart (cfg3 108) false 3 = true := by fast_decide
theorem both_3_108_t0 : bothOKPart (cfg3 108) true 0 = true := by fast_decide
theorem both_3_108_t1 : bothOKPart (cfg3 108) true 1 = true := by fast_decide
theorem both_3_108_t2 : bothOKPart (cfg3 108) true 2 = true := by fast_decide
theorem both_3_108_t3 : bothOKPart (cfg3 108) true 3 = true := by fast_decide
theorem both_3_108 : bothOK (cfg3 108) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_108_f0 both_3_108_f1 both_3_108_f2 both_3_108_f3
    both_3_108_t0 both_3_108_t1 both_3_108_t2 both_3_108_t3
theorem both_3_109_f0 : bothOKPart (cfg3 109) false 0 = true := by fast_decide
theorem both_3_109_f1 : bothOKPart (cfg3 109) false 1 = true := by fast_decide
theorem both_3_109_f2 : bothOKPart (cfg3 109) false 2 = true := by fast_decide
theorem both_3_109_f3 : bothOKPart (cfg3 109) false 3 = true := by fast_decide
theorem both_3_109_t0 : bothOKPart (cfg3 109) true 0 = true := by fast_decide
theorem both_3_109_t1 : bothOKPart (cfg3 109) true 1 = true := by fast_decide
theorem both_3_109_t2 : bothOKPart (cfg3 109) true 2 = true := by fast_decide
theorem both_3_109_t3 : bothOKPart (cfg3 109) true 3 = true := by fast_decide
theorem both_3_109 : bothOK (cfg3 109) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_109_f0 both_3_109_f1 both_3_109_f2 both_3_109_f3
    both_3_109_t0 both_3_109_t1 both_3_109_t2 both_3_109_t3
theorem both_3_110_f0 : bothOKPart (cfg3 110) false 0 = true := by fast_decide
theorem both_3_110_f1 : bothOKPart (cfg3 110) false 1 = true := by fast_decide
theorem both_3_110_f2 : bothOKPart (cfg3 110) false 2 = true := by fast_decide
theorem both_3_110_f3 : bothOKPart (cfg3 110) false 3 = true := by fast_decide
theorem both_3_110_t0 : bothOKPart (cfg3 110) true 0 = true := by fast_decide
theorem both_3_110_t1 : bothOKPart (cfg3 110) true 1 = true := by fast_decide
theorem both_3_110_t2 : bothOKPart (cfg3 110) true 2 = true := by fast_decide
theorem both_3_110_t3 : bothOKPart (cfg3 110) true 3 = true := by fast_decide
theorem both_3_110 : bothOK (cfg3 110) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_110_f0 both_3_110_f1 both_3_110_f2 both_3_110_f3
    both_3_110_t0 both_3_110_t1 both_3_110_t2 both_3_110_t3
theorem both_3_111_f0 : bothOKPart (cfg3 111) false 0 = true := by fast_decide
theorem both_3_111_f1 : bothOKPart (cfg3 111) false 1 = true := by fast_decide
theorem both_3_111_f2 : bothOKPart (cfg3 111) false 2 = true := by fast_decide
theorem both_3_111_f3 : bothOKPart (cfg3 111) false 3 = true := by fast_decide
theorem both_3_111_t0 : bothOKPart (cfg3 111) true 0 = true := by fast_decide
theorem both_3_111_t1 : bothOKPart (cfg3 111) true 1 = true := by fast_decide
theorem both_3_111_t2 : bothOKPart (cfg3 111) true 2 = true := by fast_decide
theorem both_3_111_t3 : bothOKPart (cfg3 111) true 3 = true := by fast_decide
theorem both_3_111 : bothOK (cfg3 111) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_111_f0 both_3_111_f1 both_3_111_f2 both_3_111_f3
    both_3_111_t0 both_3_111_t1 both_3_111_t2 both_3_111_t3
theorem both_3_112_f0 : bothOKPart (cfg3 112) false 0 = true := by fast_decide
theorem both_3_112_f1 : bothOKPart (cfg3 112) false 1 = true := by fast_decide
theorem both_3_112_f2 : bothOKPart (cfg3 112) false 2 = true := by fast_decide
theorem both_3_112_f3 : bothOKPart (cfg3 112) false 3 = true := by fast_decide
theorem both_3_112_t0 : bothOKPart (cfg3 112) true 0 = true := by fast_decide
theorem both_3_112_t1 : bothOKPart (cfg3 112) true 1 = true := by fast_decide
theorem both_3_112_t2 : bothOKPart (cfg3 112) true 2 = true := by fast_decide
theorem both_3_112_t3 : bothOKPart (cfg3 112) true 3 = true := by fast_decide
theorem both_3_112 : bothOK (cfg3 112) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_112_f0 both_3_112_f1 both_3_112_f2 both_3_112_f3
    both_3_112_t0 both_3_112_t1 both_3_112_t2 both_3_112_t3
theorem both_3_113_f0 : bothOKPart (cfg3 113) false 0 = true := by fast_decide
theorem both_3_113_f1 : bothOKPart (cfg3 113) false 1 = true := by fast_decide
theorem both_3_113_f2 : bothOKPart (cfg3 113) false 2 = true := by fast_decide
theorem both_3_113_f3 : bothOKPart (cfg3 113) false 3 = true := by fast_decide
theorem both_3_113_t0 : bothOKPart (cfg3 113) true 0 = true := by fast_decide
theorem both_3_113_t1 : bothOKPart (cfg3 113) true 1 = true := by fast_decide
theorem both_3_113_t2 : bothOKPart (cfg3 113) true 2 = true := by fast_decide
theorem both_3_113_t3 : bothOKPart (cfg3 113) true 3 = true := by fast_decide
theorem both_3_113 : bothOK (cfg3 113) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_113_f0 both_3_113_f1 both_3_113_f2 both_3_113_f3
    both_3_113_t0 both_3_113_t1 both_3_113_t2 both_3_113_t3
theorem both_3_114_f0 : bothOKPart (cfg3 114) false 0 = true := by fast_decide
theorem both_3_114_f1 : bothOKPart (cfg3 114) false 1 = true := by fast_decide
theorem both_3_114_f2 : bothOKPart (cfg3 114) false 2 = true := by fast_decide
theorem both_3_114_f3 : bothOKPart (cfg3 114) false 3 = true := by fast_decide
theorem both_3_114_t0 : bothOKPart (cfg3 114) true 0 = true := by fast_decide
theorem both_3_114_t1 : bothOKPart (cfg3 114) true 1 = true := by fast_decide
theorem both_3_114_t2 : bothOKPart (cfg3 114) true 2 = true := by fast_decide
theorem both_3_114_t3 : bothOKPart (cfg3 114) true 3 = true := by fast_decide
theorem both_3_114 : bothOK (cfg3 114) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_114_f0 both_3_114_f1 both_3_114_f2 both_3_114_f3
    both_3_114_t0 both_3_114_t1 both_3_114_t2 both_3_114_t3
theorem both_3_115_f0 : bothOKPart (cfg3 115) false 0 = true := by fast_decide
theorem both_3_115_f1 : bothOKPart (cfg3 115) false 1 = true := by fast_decide
theorem both_3_115_f2 : bothOKPart (cfg3 115) false 2 = true := by fast_decide
theorem both_3_115_f3 : bothOKPart (cfg3 115) false 3 = true := by fast_decide
theorem both_3_115_t0 : bothOKPart (cfg3 115) true 0 = true := by fast_decide
theorem both_3_115_t1 : bothOKPart (cfg3 115) true 1 = true := by fast_decide
theorem both_3_115_t2 : bothOKPart (cfg3 115) true 2 = true := by fast_decide
theorem both_3_115_t3 : bothOKPart (cfg3 115) true 3 = true := by fast_decide
theorem both_3_115 : bothOK (cfg3 115) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_115_f0 both_3_115_f1 both_3_115_f2 both_3_115_f3
    both_3_115_t0 both_3_115_t1 both_3_115_t2 both_3_115_t3
theorem both_3_116_f0 : bothOKPart (cfg3 116) false 0 = true := by fast_decide
theorem both_3_116_f1 : bothOKPart (cfg3 116) false 1 = true := by fast_decide
theorem both_3_116_f2 : bothOKPart (cfg3 116) false 2 = true := by fast_decide
theorem both_3_116_f3 : bothOKPart (cfg3 116) false 3 = true := by fast_decide
theorem both_3_116_t0 : bothOKPart (cfg3 116) true 0 = true := by fast_decide
theorem both_3_116_t1 : bothOKPart (cfg3 116) true 1 = true := by fast_decide
theorem both_3_116_t2 : bothOKPart (cfg3 116) true 2 = true := by fast_decide
theorem both_3_116_t3 : bothOKPart (cfg3 116) true 3 = true := by fast_decide
theorem both_3_116 : bothOK (cfg3 116) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_116_f0 both_3_116_f1 both_3_116_f2 both_3_116_f3
    both_3_116_t0 both_3_116_t1 both_3_116_t2 both_3_116_t3
theorem both_3_117_f0 : bothOKPart (cfg3 117) false 0 = true := by fast_decide
theorem both_3_117_f1 : bothOKPart (cfg3 117) false 1 = true := by fast_decide
theorem both_3_117_f2 : bothOKPart (cfg3 117) false 2 = true := by fast_decide
theorem both_3_117_f3 : bothOKPart (cfg3 117) false 3 = true := by fast_decide
theorem both_3_117_t0 : bothOKPart (cfg3 117) true 0 = true := by fast_decide
theorem both_3_117_t1 : bothOKPart (cfg3 117) true 1 = true := by fast_decide
theorem both_3_117_t2 : bothOKPart (cfg3 117) true 2 = true := by fast_decide
theorem both_3_117_t3 : bothOKPart (cfg3 117) true 3 = true := by fast_decide
theorem both_3_117 : bothOK (cfg3 117) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_117_f0 both_3_117_f1 both_3_117_f2 both_3_117_f3
    both_3_117_t0 both_3_117_t1 both_3_117_t2 both_3_117_t3
theorem both_3_118_f0 : bothOKPart (cfg3 118) false 0 = true := by fast_decide
theorem both_3_118_f1 : bothOKPart (cfg3 118) false 1 = true := by fast_decide
theorem both_3_118_f2 : bothOKPart (cfg3 118) false 2 = true := by fast_decide
theorem both_3_118_f3 : bothOKPart (cfg3 118) false 3 = true := by fast_decide
theorem both_3_118_t0 : bothOKPart (cfg3 118) true 0 = true := by fast_decide
theorem both_3_118_t1 : bothOKPart (cfg3 118) true 1 = true := by fast_decide
theorem both_3_118_t2 : bothOKPart (cfg3 118) true 2 = true := by fast_decide
theorem both_3_118_t3 : bothOKPart (cfg3 118) true 3 = true := by fast_decide
theorem both_3_118 : bothOK (cfg3 118) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_118_f0 both_3_118_f1 both_3_118_f2 both_3_118_f3
    both_3_118_t0 both_3_118_t1 both_3_118_t2 both_3_118_t3
theorem both_3_119_f0 : bothOKPart (cfg3 119) false 0 = true := by fast_decide
theorem both_3_119_f1 : bothOKPart (cfg3 119) false 1 = true := by fast_decide
theorem both_3_119_f2 : bothOKPart (cfg3 119) false 2 = true := by fast_decide
theorem both_3_119_f3 : bothOKPart (cfg3 119) false 3 = true := by fast_decide
theorem both_3_119_t0 : bothOKPart (cfg3 119) true 0 = true := by fast_decide
theorem both_3_119_t1 : bothOKPart (cfg3 119) true 1 = true := by fast_decide
theorem both_3_119_t2 : bothOKPart (cfg3 119) true 2 = true := by fast_decide
theorem both_3_119_t3 : bothOKPart (cfg3 119) true 3 = true := by fast_decide
theorem both_3_119 : bothOK (cfg3 119) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_119_f0 both_3_119_f1 both_3_119_f2 both_3_119_f3
    both_3_119_t0 both_3_119_t1 both_3_119_t2 both_3_119_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
