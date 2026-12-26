import JuliaLean.Proofs.Compiler.src.ssair.tarjan.Checks

/-! Checks of `kill_edge!` on CFGs with a catch block in an irreducible loop (`Compiler/src/ssair/tarjan.jl`). Split off to bound the memory of the
kernel. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.tarjan

open JuliaLean.Compiler.ssair JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem kill_6 : (catchCFGs.take 17).all (killsOK 1) = true := by decide +kernel
theorem kill_7 : (catchCFGs.drop 17).all (killsOK 1) = true := by decide +kernel

end JuliaLean.Proofs.Compiler.src.ssair.tarjan
