import JuliaLean.Proofs.Compiler.src.ssair.tarjan.Checks

/-! Checks of `CFGReachability(cfg, domtree)` (`Compiler/src/ssair/tarjan.jl`). Split off to bound the memory of the
kernel. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.tarjan

open JuliaLean.Compiler.ssair JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem new_1 : (smallCFGs12 ++ slice3 [2]).all newOK = true := by decide +kernel
theorem new_2 : (slice3 [2, 3] ++ lower3).all newOK = true := by decide +kernel
theorem new_3 : (branchCFGs ++ onEntry irr3 ++ onEntry irrLarge).all newOK = true := by decide +kernel

end JuliaLean.Proofs.Compiler.src.ssair.tarjan
