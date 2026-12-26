import JuliaLean.Proofs.Compiler.src.ssair.slot2ssa.Props

/-! Refutations of properties of `Compiler/src/ssair/slot2ssa.jl`, by kernel evaluation of the
model on the inputs of `Inputs.lean`. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.slot2ssa

open JuliaLean.Compiler.ssair
open JuliaLean.Proofs.Compiler.src.ssair.domtree

theorem deadUse_ok : phiInputsOK deadUseInputs deadUseIR = true := by decide +kernel

/-- On `deadUse` the call `f(y, x)` becomes a `throw_undef_if_not` for `y`, so the phi node for `x`
in its block has no use. -/
theorem deadUse_phi_unused :
    okThen (slot2regSsa deadUseInputs deadUseIR) phisUsed = false := by decide +kernel

theorem phisUsed_refuted : ¬ PhisUsed := fun h => by
  have := h deadUseInputs deadUseIR deadUse_ok
  rw [deadUse_phi_unused] at this
  exact Bool.false_ne_true this

theorem h3Inputs_ok : phiInputsOK h3Inputs h3IR = true := by decide +kernel

/-- On `h3`, whose catch block is a loop header, every phi node is used. Before
JuliaLang/julia#65323 the phi nodes for `c` and `x` in the catch block were not, which was the
counterexample of `PhisUsed`. -/
theorem h3_phis_used :
    jmIs (slot2regSsa h3Inputs h3IR) phisUsed = true := by decide +kernel

/-- On `g2` (a `@goto` into a `for` loop), `construct_ssa!` throws the `AssertionError` of
`renumber_ssa` (`val.id > 0`), as in Julia: `domsort_ssa!` does not schedule the
unreachable block 2 that defines `%5`, which block 6 still uses. Not a registry entry: the input
breaks lowering's invariant that SSA values dominate their uses (JuliaLang/julia#61132). -/
theorem g2_asserts :
    (match slot2regSsa g2Inputs g2IR with
     | .error e => e == "julia:AssertionError"
     | .ok _ => false) = true := by decide +kernel

end JuliaLean.Proofs.Compiler.src.ssair.slot2ssa
