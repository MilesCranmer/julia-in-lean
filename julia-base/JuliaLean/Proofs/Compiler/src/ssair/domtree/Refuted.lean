import JuliaLean.Proofs.Compiler.src.ssair.domtree.Props

/-! The counterexample of `naive_idoms`, checked by kernel evaluation of the model. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.domtree

open JuliaLean.Compiler.ssair

/-- Two blocks; block 2 has only the virtual predecessor (a catch block whose `:enter` edge was
removed). -/
theorem naiveIdoms_typeError :
    (match naiveIdoms (mkBlocks [[], []] [1, 2]) false with
     | .error e => e == "julia:TypeError" | .ok _ => false) = true := by decide +kernel

theorem naiveIdomsReturns_refuted : ¬ NaiveIdomsReturns := by
  intro h
  have hv : ValidCFG [[], []] [1, 2] := by unfold ValidCFG; decide +kernel
  have := h [[], []] [1, 2] hv
  have hf : jmIs (naiveIdoms (mkBlocks [[], []] [1, 2]) false) (fun _ => true) = false := by
    decide +kernel
  rw [hf] at this
  exact Bool.false_ne_true this

end JuliaLean.Proofs.Compiler.src.ssair.domtree
