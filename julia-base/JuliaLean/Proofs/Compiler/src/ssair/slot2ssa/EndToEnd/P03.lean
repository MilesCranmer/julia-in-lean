import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Fast

/-! Kernel checks of `bothOK` on the CFGs 36 to 47 (0-based) of `juliaCFGs 3`, each in eight parts. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_3_36_f0 : bothOKPart (cfg3 36) false 0 = true := by fast_decide
theorem both_3_36_f1 : bothOKPart (cfg3 36) false 1 = true := by fast_decide
theorem both_3_36_f2 : bothOKPart (cfg3 36) false 2 = true := by fast_decide
theorem both_3_36_f3 : bothOKPart (cfg3 36) false 3 = true := by fast_decide
theorem both_3_36_t0 : bothOKPart (cfg3 36) true 0 = true := by fast_decide
theorem both_3_36_t1 : bothOKPart (cfg3 36) true 1 = true := by fast_decide
theorem both_3_36_t2 : bothOKPart (cfg3 36) true 2 = true := by fast_decide
theorem both_3_36_t3 : bothOKPart (cfg3 36) true 3 = true := by fast_decide
theorem both_3_36 : bothOK (cfg3 36) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_36_f0 both_3_36_f1 both_3_36_f2 both_3_36_f3
    both_3_36_t0 both_3_36_t1 both_3_36_t2 both_3_36_t3
theorem both_3_37_f0 : bothOKPart (cfg3 37) false 0 = true := by fast_decide
theorem both_3_37_f1 : bothOKPart (cfg3 37) false 1 = true := by fast_decide
theorem both_3_37_f2 : bothOKPart (cfg3 37) false 2 = true := by fast_decide
theorem both_3_37_f3 : bothOKPart (cfg3 37) false 3 = true := by fast_decide
theorem both_3_37_t0 : bothOKPart (cfg3 37) true 0 = true := by fast_decide
theorem both_3_37_t1 : bothOKPart (cfg3 37) true 1 = true := by fast_decide
theorem both_3_37_t2 : bothOKPart (cfg3 37) true 2 = true := by fast_decide
theorem both_3_37_t3 : bothOKPart (cfg3 37) true 3 = true := by fast_decide
theorem both_3_37 : bothOK (cfg3 37) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_37_f0 both_3_37_f1 both_3_37_f2 both_3_37_f3
    both_3_37_t0 both_3_37_t1 both_3_37_t2 both_3_37_t3
theorem both_3_38_f0 : bothOKPart (cfg3 38) false 0 = true := by fast_decide
theorem both_3_38_f1 : bothOKPart (cfg3 38) false 1 = true := by fast_decide
theorem both_3_38_f2 : bothOKPart (cfg3 38) false 2 = true := by fast_decide
theorem both_3_38_f3 : bothOKPart (cfg3 38) false 3 = true := by fast_decide
theorem both_3_38_t0 : bothOKPart (cfg3 38) true 0 = true := by fast_decide
theorem both_3_38_t1 : bothOKPart (cfg3 38) true 1 = true := by fast_decide
theorem both_3_38_t2 : bothOKPart (cfg3 38) true 2 = true := by fast_decide
theorem both_3_38_t3 : bothOKPart (cfg3 38) true 3 = true := by fast_decide
theorem both_3_38 : bothOK (cfg3 38) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_38_f0 both_3_38_f1 both_3_38_f2 both_3_38_f3
    both_3_38_t0 both_3_38_t1 both_3_38_t2 both_3_38_t3
theorem both_3_39_f0 : bothOKPart (cfg3 39) false 0 = true := by fast_decide
theorem both_3_39_f1 : bothOKPart (cfg3 39) false 1 = true := by fast_decide
theorem both_3_39_f2 : bothOKPart (cfg3 39) false 2 = true := by fast_decide
theorem both_3_39_f3 : bothOKPart (cfg3 39) false 3 = true := by fast_decide
theorem both_3_39_t0 : bothOKPart (cfg3 39) true 0 = true := by fast_decide
theorem both_3_39_t1 : bothOKPart (cfg3 39) true 1 = true := by fast_decide
theorem both_3_39_t2 : bothOKPart (cfg3 39) true 2 = true := by fast_decide
theorem both_3_39_t3 : bothOKPart (cfg3 39) true 3 = true := by fast_decide
theorem both_3_39 : bothOK (cfg3 39) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_39_f0 both_3_39_f1 both_3_39_f2 both_3_39_f3
    both_3_39_t0 both_3_39_t1 both_3_39_t2 both_3_39_t3
theorem both_3_40_f0 : bothOKPart (cfg3 40) false 0 = true := by fast_decide
theorem both_3_40_f1 : bothOKPart (cfg3 40) false 1 = true := by fast_decide
theorem both_3_40_f2 : bothOKPart (cfg3 40) false 2 = true := by fast_decide
theorem both_3_40_f3 : bothOKPart (cfg3 40) false 3 = true := by fast_decide
theorem both_3_40_t0 : bothOKPart (cfg3 40) true 0 = true := by fast_decide
theorem both_3_40_t1 : bothOKPart (cfg3 40) true 1 = true := by fast_decide
theorem both_3_40_t2 : bothOKPart (cfg3 40) true 2 = true := by fast_decide
theorem both_3_40_t3 : bothOKPart (cfg3 40) true 3 = true := by fast_decide
theorem both_3_40 : bothOK (cfg3 40) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_40_f0 both_3_40_f1 both_3_40_f2 both_3_40_f3
    both_3_40_t0 both_3_40_t1 both_3_40_t2 both_3_40_t3
theorem both_3_41_f0 : bothOKPart (cfg3 41) false 0 = true := by fast_decide
theorem both_3_41_f1 : bothOKPart (cfg3 41) false 1 = true := by fast_decide
theorem both_3_41_f2 : bothOKPart (cfg3 41) false 2 = true := by fast_decide
theorem both_3_41_f3 : bothOKPart (cfg3 41) false 3 = true := by fast_decide
theorem both_3_41_t0 : bothOKPart (cfg3 41) true 0 = true := by fast_decide
theorem both_3_41_t1 : bothOKPart (cfg3 41) true 1 = true := by fast_decide
theorem both_3_41_t2 : bothOKPart (cfg3 41) true 2 = true := by fast_decide
theorem both_3_41_t3 : bothOKPart (cfg3 41) true 3 = true := by fast_decide
theorem both_3_41 : bothOK (cfg3 41) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_41_f0 both_3_41_f1 both_3_41_f2 both_3_41_f3
    both_3_41_t0 both_3_41_t1 both_3_41_t2 both_3_41_t3
theorem both_3_42_f0 : bothOKPart (cfg3 42) false 0 = true := by fast_decide
theorem both_3_42_f1 : bothOKPart (cfg3 42) false 1 = true := by fast_decide
theorem both_3_42_f2 : bothOKPart (cfg3 42) false 2 = true := by fast_decide
theorem both_3_42_f3 : bothOKPart (cfg3 42) false 3 = true := by fast_decide
theorem both_3_42_t0 : bothOKPart (cfg3 42) true 0 = true := by fast_decide
theorem both_3_42_t1 : bothOKPart (cfg3 42) true 1 = true := by fast_decide
theorem both_3_42_t2 : bothOKPart (cfg3 42) true 2 = true := by fast_decide
theorem both_3_42_t3 : bothOKPart (cfg3 42) true 3 = true := by fast_decide
theorem both_3_42 : bothOK (cfg3 42) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_42_f0 both_3_42_f1 both_3_42_f2 both_3_42_f3
    both_3_42_t0 both_3_42_t1 both_3_42_t2 both_3_42_t3
theorem both_3_43_f0 : bothOKPart (cfg3 43) false 0 = true := by fast_decide
theorem both_3_43_f1 : bothOKPart (cfg3 43) false 1 = true := by fast_decide
theorem both_3_43_f2 : bothOKPart (cfg3 43) false 2 = true := by fast_decide
theorem both_3_43_f3 : bothOKPart (cfg3 43) false 3 = true := by fast_decide
theorem both_3_43_t0 : bothOKPart (cfg3 43) true 0 = true := by fast_decide
theorem both_3_43_t1 : bothOKPart (cfg3 43) true 1 = true := by fast_decide
theorem both_3_43_t2 : bothOKPart (cfg3 43) true 2 = true := by fast_decide
theorem both_3_43_t3 : bothOKPart (cfg3 43) true 3 = true := by fast_decide
theorem both_3_43 : bothOK (cfg3 43) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_43_f0 both_3_43_f1 both_3_43_f2 both_3_43_f3
    both_3_43_t0 both_3_43_t1 both_3_43_t2 both_3_43_t3
theorem both_3_44_f0 : bothOKPart (cfg3 44) false 0 = true := by fast_decide
theorem both_3_44_f1 : bothOKPart (cfg3 44) false 1 = true := by fast_decide
theorem both_3_44_f2 : bothOKPart (cfg3 44) false 2 = true := by fast_decide
theorem both_3_44_f3 : bothOKPart (cfg3 44) false 3 = true := by fast_decide
theorem both_3_44_t0 : bothOKPart (cfg3 44) true 0 = true := by fast_decide
theorem both_3_44_t1 : bothOKPart (cfg3 44) true 1 = true := by fast_decide
theorem both_3_44_t2 : bothOKPart (cfg3 44) true 2 = true := by fast_decide
theorem both_3_44_t3 : bothOKPart (cfg3 44) true 3 = true := by fast_decide
theorem both_3_44 : bothOK (cfg3 44) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_44_f0 both_3_44_f1 both_3_44_f2 both_3_44_f3
    both_3_44_t0 both_3_44_t1 both_3_44_t2 both_3_44_t3
theorem both_3_45_f0 : bothOKPart (cfg3 45) false 0 = true := by fast_decide
theorem both_3_45_f1 : bothOKPart (cfg3 45) false 1 = true := by fast_decide
theorem both_3_45_f2 : bothOKPart (cfg3 45) false 2 = true := by fast_decide
theorem both_3_45_f3 : bothOKPart (cfg3 45) false 3 = true := by fast_decide
theorem both_3_45_t0 : bothOKPart (cfg3 45) true 0 = true := by fast_decide
theorem both_3_45_t1 : bothOKPart (cfg3 45) true 1 = true := by fast_decide
theorem both_3_45_t2 : bothOKPart (cfg3 45) true 2 = true := by fast_decide
theorem both_3_45_t3 : bothOKPart (cfg3 45) true 3 = true := by fast_decide
theorem both_3_45 : bothOK (cfg3 45) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_45_f0 both_3_45_f1 both_3_45_f2 both_3_45_f3
    both_3_45_t0 both_3_45_t1 both_3_45_t2 both_3_45_t3
theorem both_3_46_f0 : bothOKPart (cfg3 46) false 0 = true := by fast_decide
theorem both_3_46_f1 : bothOKPart (cfg3 46) false 1 = true := by fast_decide
theorem both_3_46_f2 : bothOKPart (cfg3 46) false 2 = true := by fast_decide
theorem both_3_46_f3 : bothOKPart (cfg3 46) false 3 = true := by fast_decide
theorem both_3_46_t0 : bothOKPart (cfg3 46) true 0 = true := by fast_decide
theorem both_3_46_t1 : bothOKPart (cfg3 46) true 1 = true := by fast_decide
theorem both_3_46_t2 : bothOKPart (cfg3 46) true 2 = true := by fast_decide
theorem both_3_46_t3 : bothOKPart (cfg3 46) true 3 = true := by fast_decide
theorem both_3_46 : bothOK (cfg3 46) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_46_f0 both_3_46_f1 both_3_46_f2 both_3_46_f3
    both_3_46_t0 both_3_46_t1 both_3_46_t2 both_3_46_t3
theorem both_3_47_f0 : bothOKPart (cfg3 47) false 0 = true := by fast_decide
theorem both_3_47_f1 : bothOKPart (cfg3 47) false 1 = true := by fast_decide
theorem both_3_47_f2 : bothOKPart (cfg3 47) false 2 = true := by fast_decide
theorem both_3_47_f3 : bothOKPart (cfg3 47) false 3 = true := by fast_decide
theorem both_3_47_t0 : bothOKPart (cfg3 47) true 0 = true := by fast_decide
theorem both_3_47_t1 : bothOKPart (cfg3 47) true 1 = true := by fast_decide
theorem both_3_47_t2 : bothOKPart (cfg3 47) true 2 = true := by fast_decide
theorem both_3_47_t3 : bothOKPart (cfg3 47) true 3 = true := by fast_decide
theorem both_3_47 : bothOK (cfg3 47) = true :=
  bothOK_of_parts _ (by decide +kernel) both_3_47_f0 both_3_47_f1 both_3_47_f2 both_3_47_f3
    both_3_47_t0 both_3_47_t1 both_3_47_t2 both_3_47_t3

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
