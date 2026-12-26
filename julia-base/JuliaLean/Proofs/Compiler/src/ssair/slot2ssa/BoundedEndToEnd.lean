import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P00
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P01
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P02
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P03
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P04
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P05
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P06
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P07
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P08
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P09
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P10
import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.EndToEnd.P11

/-! Exhaustive kernel evaluation of `SsaSmall` and `SemSmall` through `bothOK`: the CFGs with 1 and 2
blocks here, the 3-block CFGs in `EndToEnd/P00` to `EndToEnd/P11`, eight kernel checks per CFG. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem both_1 : (juliaCFGs 1).all bothOK = true := by fast_decide
theorem both_2 : (juliaCFGs 2).all bothOK = true := by fast_decide

theorem both_3 : (juliaCFGs 3).all bothOK = true := by
  have hl : juliaCFGs 3 = (List.range 144).map cfg3 := by decide +kernel
  have hr : List.range 144 = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70,
    71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93,
    94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
    113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
    131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] := by decide +kernel
  rw [hl, hr]
  simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_self,
    both_3_0, both_3_1, both_3_2, both_3_3, both_3_4, both_3_5, both_3_6, both_3_7, both_3_8,
    both_3_9, both_3_10, both_3_11, both_3_12, both_3_13, both_3_14, both_3_15, both_3_16,
    both_3_17, both_3_18, both_3_19, both_3_20, both_3_21, both_3_22, both_3_23, both_3_24,
    both_3_25, both_3_26, both_3_27, both_3_28, both_3_29, both_3_30, both_3_31, both_3_32,
    both_3_33, both_3_34, both_3_35, both_3_36, both_3_37, both_3_38, both_3_39, both_3_40,
    both_3_41, both_3_42, both_3_43, both_3_44, both_3_45, both_3_46, both_3_47, both_3_48,
    both_3_49, both_3_50, both_3_51, both_3_52, both_3_53, both_3_54, both_3_55, both_3_56,
    both_3_57, both_3_58, both_3_59, both_3_60, both_3_61, both_3_62, both_3_63, both_3_64,
    both_3_65, both_3_66, both_3_67, both_3_68, both_3_69, both_3_70, both_3_71, both_3_72,
    both_3_73, both_3_74, both_3_75, both_3_76, both_3_77, both_3_78, both_3_79, both_3_80,
    both_3_81, both_3_82, both_3_83, both_3_84, both_3_85, both_3_86, both_3_87, both_3_88,
    both_3_89, both_3_90, both_3_91, both_3_92, both_3_93, both_3_94, both_3_95, both_3_96,
    both_3_97, both_3_98, both_3_99, both_3_100, both_3_101, both_3_102, both_3_103,
    both_3_104, both_3_105, both_3_106, both_3_107, both_3_108, both_3_109, both_3_110,
    both_3_111, both_3_112, both_3_113, both_3_114, both_3_115, both_3_116, both_3_117,
    both_3_118, both_3_119, both_3_120, both_3_121, both_3_122, both_3_123, both_3_124,
    both_3_125, both_3_126, both_3_127, both_3_128, both_3_129, both_3_130, both_3_131,
    both_3_132, both_3_133, both_3_134, both_3_135, both_3_136, both_3_137, both_3_138,
    both_3_139, both_3_140, both_3_141, both_3_142, both_3_143]

theorem both_all (n : Nat) (h1 : 1 ≤ n) (h3 : n ≤ 3) (succs : List (List Int))
    (hs : succs ∈ juliaCFGs n) : bothOK succs = true := by
  have h : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl
  · exact List.all_eq_true.mp both_1 succs hs
  · exact List.all_eq_true.mp both_2 succs hs
  · exact List.all_eq_true.mp both_3 succs hs

theorem ssaSmall_proven : SsaSmall := fun n h1 h3 succs hs =>
  (of_bothOK (both_all n h1 h3 succs hs)).1

theorem semSmall_proven : SemSmall := fun n h1 h3 succs hs =>
  (of_bothOK (both_all n h1 h3 succs hs)).2

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
