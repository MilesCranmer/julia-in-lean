import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 84 to 95 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_84_f0 : bothOKPart (cfg3 84) false 0 = true := by fast_decide
theorem both_3_84_f1 : bothOKPart (cfg3 84) false 1 = true := by fast_decide
theorem both_3_84_f2 : bothOKPart (cfg3 84) false 2 = true := by fast_decide
theorem both_3_84_f3 : bothOKPart (cfg3 84) false 3 = true := by fast_decide
theorem both_3_84_t0 : bothOKPart (cfg3 84) true 0 = true := by fast_decide
theorem both_3_84_t1 : bothOKPart (cfg3 84) true 1 = true := by fast_decide
theorem both_3_84_t2 : bothOKPart (cfg3 84) true 2 = true := by fast_decide
theorem both_3_84_t3 : bothOKPart (cfg3 84) true 3 = true := by fast_decide
theorem both_3_84 : bothOK (cfg3 84) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_84_f0 both_3_84_f1 both_3_84_f2 both_3_84_f3
    both_3_84_t0 both_3_84_t1 both_3_84_t2 both_3_84_t3
theorem both_3_85_f0 : bothOKPart (cfg3 85) false 0 = true := by fast_decide
theorem both_3_85_f1 : bothOKPart (cfg3 85) false 1 = true := by fast_decide
theorem both_3_85_f2 : bothOKPart (cfg3 85) false 2 = true := by fast_decide
theorem both_3_85_f3 : bothOKPart (cfg3 85) false 3 = true := by fast_decide
theorem both_3_85_t0 : bothOKPart (cfg3 85) true 0 = true := by fast_decide
theorem both_3_85_t1 : bothOKPart (cfg3 85) true 1 = true := by fast_decide
theorem both_3_85_t2 : bothOKPart (cfg3 85) true 2 = true := by fast_decide
theorem both_3_85_t3 : bothOKPart (cfg3 85) true 3 = true := by fast_decide
theorem both_3_85 : bothOK (cfg3 85) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_85_f0 both_3_85_f1 both_3_85_f2 both_3_85_f3
    both_3_85_t0 both_3_85_t1 both_3_85_t2 both_3_85_t3
theorem both_3_86_f0 : bothOKPart (cfg3 86) false 0 = true := by fast_decide
theorem both_3_86_f1 : bothOKPart (cfg3 86) false 1 = true := by fast_decide
theorem both_3_86_f2 : bothOKPart (cfg3 86) false 2 = true := by fast_decide
theorem both_3_86_f3 : bothOKPart (cfg3 86) false 3 = true := by fast_decide
theorem both_3_86_t0 : bothOKPart (cfg3 86) true 0 = true := by fast_decide
theorem both_3_86_t1 : bothOKPart (cfg3 86) true 1 = true := by fast_decide
theorem both_3_86_t2 : bothOKPart (cfg3 86) true 2 = true := by fast_decide
theorem both_3_86_t3 : bothOKPart (cfg3 86) true 3 = true := by fast_decide
theorem both_3_86 : bothOK (cfg3 86) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_86_f0 both_3_86_f1 both_3_86_f2 both_3_86_f3
    both_3_86_t0 both_3_86_t1 both_3_86_t2 both_3_86_t3
theorem both_3_87_f0 : bothOKPart (cfg3 87) false 0 = true := by fast_decide
theorem both_3_87_f1 : bothOKPart (cfg3 87) false 1 = true := by fast_decide
theorem both_3_87_f2 : bothOKPart (cfg3 87) false 2 = true := by fast_decide
theorem both_3_87_f3 : bothOKPart (cfg3 87) false 3 = true := by fast_decide
theorem both_3_87_t0 : bothOKPart (cfg3 87) true 0 = true := by fast_decide
theorem both_3_87_t1 : bothOKPart (cfg3 87) true 1 = true := by fast_decide
theorem both_3_87_t2 : bothOKPart (cfg3 87) true 2 = true := by fast_decide
theorem both_3_87_t3 : bothOKPart (cfg3 87) true 3 = true := by fast_decide
theorem both_3_87 : bothOK (cfg3 87) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_87_f0 both_3_87_f1 both_3_87_f2 both_3_87_f3
    both_3_87_t0 both_3_87_t1 both_3_87_t2 both_3_87_t3
theorem both_3_88_f0 : bothOKPart (cfg3 88) false 0 = true := by fast_decide
theorem both_3_88_f1 : bothOKPart (cfg3 88) false 1 = true := by fast_decide
theorem both_3_88_f2 : bothOKPart (cfg3 88) false 2 = true := by fast_decide
theorem both_3_88_f3 : bothOKPart (cfg3 88) false 3 = true := by fast_decide
theorem both_3_88_t0 : bothOKPart (cfg3 88) true 0 = true := by fast_decide
theorem both_3_88_t1 : bothOKPart (cfg3 88) true 1 = true := by fast_decide
theorem both_3_88_t2 : bothOKPart (cfg3 88) true 2 = true := by fast_decide
theorem both_3_88_t3 : bothOKPart (cfg3 88) true 3 = true := by fast_decide
theorem both_3_88 : bothOK (cfg3 88) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_88_f0 both_3_88_f1 both_3_88_f2 both_3_88_f3
    both_3_88_t0 both_3_88_t1 both_3_88_t2 both_3_88_t3
theorem both_3_89_f0 : bothOKPart (cfg3 89) false 0 = true := by fast_decide
theorem both_3_89_f1 : bothOKPart (cfg3 89) false 1 = true := by fast_decide
theorem both_3_89_f2 : bothOKPart (cfg3 89) false 2 = true := by fast_decide
theorem both_3_89_f3 : bothOKPart (cfg3 89) false 3 = true := by fast_decide
theorem both_3_89_t0 : bothOKPart (cfg3 89) true 0 = true := by fast_decide
theorem both_3_89_t1 : bothOKPart (cfg3 89) true 1 = true := by fast_decide
theorem both_3_89_t2 : bothOKPart (cfg3 89) true 2 = true := by fast_decide
theorem both_3_89_t3 : bothOKPart (cfg3 89) true 3 = true := by fast_decide
theorem both_3_89 : bothOK (cfg3 89) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_89_f0 both_3_89_f1 both_3_89_f2 both_3_89_f3
    both_3_89_t0 both_3_89_t1 both_3_89_t2 both_3_89_t3
theorem both_3_90_f0 : bothOKPart (cfg3 90) false 0 = true := by fast_decide
theorem both_3_90_f1 : bothOKPart (cfg3 90) false 1 = true := by fast_decide
theorem both_3_90_f2 : bothOKPart (cfg3 90) false 2 = true := by fast_decide
theorem both_3_90_f3 : bothOKPart (cfg3 90) false 3 = true := by fast_decide
theorem both_3_90_t0 : bothOKPart (cfg3 90) true 0 = true := by fast_decide
theorem both_3_90_t1 : bothOKPart (cfg3 90) true 1 = true := by fast_decide
theorem both_3_90_t2 : bothOKPart (cfg3 90) true 2 = true := by fast_decide
theorem both_3_90_t3 : bothOKPart (cfg3 90) true 3 = true := by fast_decide
theorem both_3_90 : bothOK (cfg3 90) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_90_f0 both_3_90_f1 both_3_90_f2 both_3_90_f3
    both_3_90_t0 both_3_90_t1 both_3_90_t2 both_3_90_t3
theorem both_3_91_f0 : bothOKPart (cfg3 91) false 0 = true := by fast_decide
theorem both_3_91_f1 : bothOKPart (cfg3 91) false 1 = true := by fast_decide
theorem both_3_91_f2 : bothOKPart (cfg3 91) false 2 = true := by fast_decide
theorem both_3_91_f3 : bothOKPart (cfg3 91) false 3 = true := by fast_decide
theorem both_3_91_t0 : bothOKPart (cfg3 91) true 0 = true := by fast_decide
theorem both_3_91_t1 : bothOKPart (cfg3 91) true 1 = true := by fast_decide
theorem both_3_91_t2 : bothOKPart (cfg3 91) true 2 = true := by fast_decide
theorem both_3_91_t3 : bothOKPart (cfg3 91) true 3 = true := by fast_decide
theorem both_3_91 : bothOK (cfg3 91) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_91_f0 both_3_91_f1 both_3_91_f2 both_3_91_f3
    both_3_91_t0 both_3_91_t1 both_3_91_t2 both_3_91_t3
theorem both_3_92_f0 : bothOKPart (cfg3 92) false 0 = true := by fast_decide
theorem both_3_92_f1 : bothOKPart (cfg3 92) false 1 = true := by fast_decide
theorem both_3_92_f2 : bothOKPart (cfg3 92) false 2 = true := by fast_decide
theorem both_3_92_f3 : bothOKPart (cfg3 92) false 3 = true := by fast_decide
theorem both_3_92_t0 : bothOKPart (cfg3 92) true 0 = true := by fast_decide
theorem both_3_92_t1 : bothOKPart (cfg3 92) true 1 = true := by fast_decide
theorem both_3_92_t2 : bothOKPart (cfg3 92) true 2 = true := by fast_decide
theorem both_3_92_t3 : bothOKPart (cfg3 92) true 3 = true := by fast_decide
theorem both_3_92 : bothOK (cfg3 92) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_92_f0 both_3_92_f1 both_3_92_f2 both_3_92_f3
    both_3_92_t0 both_3_92_t1 both_3_92_t2 both_3_92_t3
theorem both_3_93_f0 : bothOKPart (cfg3 93) false 0 = true := by fast_decide
theorem both_3_93_f1 : bothOKPart (cfg3 93) false 1 = true := by fast_decide
theorem both_3_93_f2 : bothOKPart (cfg3 93) false 2 = true := by fast_decide
theorem both_3_93_f3 : bothOKPart (cfg3 93) false 3 = true := by fast_decide
theorem both_3_93_t0 : bothOKPart (cfg3 93) true 0 = true := by fast_decide
theorem both_3_93_t1 : bothOKPart (cfg3 93) true 1 = true := by fast_decide
theorem both_3_93_t2 : bothOKPart (cfg3 93) true 2 = true := by fast_decide
theorem both_3_93_t3 : bothOKPart (cfg3 93) true 3 = true := by fast_decide
theorem both_3_93 : bothOK (cfg3 93) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_93_f0 both_3_93_f1 both_3_93_f2 both_3_93_f3
    both_3_93_t0 both_3_93_t1 both_3_93_t2 both_3_93_t3
theorem both_3_94_f0 : bothOKPart (cfg3 94) false 0 = true := by fast_decide
theorem both_3_94_f1 : bothOKPart (cfg3 94) false 1 = true := by fast_decide
theorem both_3_94_f2 : bothOKPart (cfg3 94) false 2 = true := by fast_decide
theorem both_3_94_f3 : bothOKPart (cfg3 94) false 3 = true := by fast_decide
theorem both_3_94_t0 : bothOKPart (cfg3 94) true 0 = true := by fast_decide
theorem both_3_94_t1 : bothOKPart (cfg3 94) true 1 = true := by fast_decide
theorem both_3_94_t2 : bothOKPart (cfg3 94) true 2 = true := by fast_decide
theorem both_3_94_t3 : bothOKPart (cfg3 94) true 3 = true := by fast_decide
theorem both_3_94 : bothOK (cfg3 94) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_94_f0 both_3_94_f1 both_3_94_f2 both_3_94_f3
    both_3_94_t0 both_3_94_t1 both_3_94_t2 both_3_94_t3
theorem both_3_95_f0 : bothOKPart (cfg3 95) false 0 = true := by fast_decide
theorem both_3_95_f1 : bothOKPart (cfg3 95) false 1 = true := by fast_decide
theorem both_3_95_f2 : bothOKPart (cfg3 95) false 2 = true := by fast_decide
theorem both_3_95_f3 : bothOKPart (cfg3 95) false 3 = true := by fast_decide
theorem both_3_95_t0 : bothOKPart (cfg3 95) true 0 = true := by fast_decide
theorem both_3_95_t1 : bothOKPart (cfg3 95) true 1 = true := by fast_decide
theorem both_3_95_t2 : bothOKPart (cfg3 95) true 2 = true := by fast_decide
theorem both_3_95_t3 : bothOKPart (cfg3 95) true 3 = true := by fast_decide
theorem both_3_95 : bothOK (cfg3 95) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_95_f0 both_3_95_f1 both_3_95_f2 both_3_95_f3
    both_3_95_t0 both_3_95_t1 both_3_95_t2 both_3_95_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
