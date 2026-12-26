import JuliaLean.Proofs.Compiler.src.ssair.tarjan.Checks

/-! Checks of `kill_edge!` on small CFGs (`Compiler/src/ssair/tarjan.jl`). Split off to bound the memory of the
kernel. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.tarjan

open JuliaLean.Compiler.ssair JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem kill_12 : smallCFGs12.all (killsOK 2) = true := by decide +kernel
theorem kill_12' : smallCFGs12.all (killsOK 1) = true := by decide +kernel
theorem kill_3 : (onEntry irr3).all (killsOK 1) = true := by decide +kernel

end JuliaLean.Proofs.Compiler.src.ssair.tarjan
