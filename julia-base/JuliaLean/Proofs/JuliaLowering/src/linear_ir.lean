import JuliaLean.Registry.Types
import JuliaLean.Proofs.JuliaLowering.src.linear_ir.Compile
import JuliaLean.Proofs.JuliaLowering.src.linear_ir.Family
import JuliaLean.Proofs.JuliaLowering.src.linear_ir.Resolve

/-!
Properties of `JuliaLowering/src/linear_ir.jl`: the last lowering pass, which turns a tree into a
list of statements with jumps. The model is `JuliaLean/JuliaLowering/src/linear_ir.lean`, with
evaluators for trees and statement lists in `linear_ir/Semantics.lean` and static checks in
`linear_ir/Check.lean`.

Files under `linear_ir/`: `Spec` (the promises and the counterexamples), `Stacks` and `Compile`
(the pass keeps its handler stacks), `Resolve` (labels and SSA values become statement numbers) and
`Family` (the bounded check of the ways out of `try`).
-/

namespace JuliaLean.Proofs.JuliaLowering.src.linear_ir

open JuliaLean.JuliaLowering.linear_ir
open JuliaLean.Registry

/-- `compile` of any tree leaves the handler stack, the catch stack, the `break` targets and the
targets of the open `finally` blocks as they were, and gives neither of the two jump errors. The
context must be one where each target is in a block that is still open. -/
def StacksRestored : Prop :=
  ∀ (fuel : Nat) (e : Ex) (needsValue inTailPos : Bool) (s : St), Open (frame s) →
    match compile fuel e needsValue inTailPos s with
    | .ok (_, s') => frame s' = frame s
    | .error err => err ≠ .jumpIntoTry ∧ err ≠ .jumpIntoCatch

theorem stacksRestored : StacksRestored := by
  intro fuel e v t s h
  have := compile_moves fuel (frame s) h e v t s rfl
  revert this
  cases compile fuel e v t s with
  | ok r => exact id
  | error err => simp [jumpError]

private def src : String := "JuliaLowering/src/linear_ir.jl"
private def compileFn : String := "compile(ctx::LinearIRContext, ex, needs_value, in_tail_pos)"
private def tryFn : String := "compile_try(ctx::LinearIRContext, ex, needs_value, in_tail_pos)"
private def bodyFn : String := "compile_body(ctx::LinearIRContext, ex)"
private def returnFn : String := "emit_return(ctx, srcref, ex)"
private def breakFn : String := "emit_break(ctx, ex)"
private def finallyFn : String := "enter_finally_block(ctx, srcref, on_exit, value)"
private def popFn : String := "compile_pop_exception(ctx, srcref, src_tokens, dest_tokens)"
private def leaveFn : String := "compile_leave_handler(ctx, srcref, src_tokens, dest_tokens)"
private def renumFn : String := "renumber_body(ctx, input_code, slot_rewrites)"
private def difftest : String := "Difftest: 60000 random programs."

/-- Registry entries of `JuliaLowering/src/linear_ir.jl`. -/
def entries : List Entry := [
  { id := "linear-ir-stacks-restored", juliaFile := src,
    juliaFns := [compileFn, tryFn, returnFn, breakFn, finallyFn, popFn, leaveFn],
    statement := "For every tree of any size, in value, statement and tail position: compile leaves the handler token stack, the catch token stack, the break targets, the break label stack and the targets of the open finally blocks as they were, and no return, break or continue gives the errors 'attempt to jump into try block' or 'attempt to jump into catch block'. Assumed: at the start, each break target and finally target is in a block that is still open. That holds for the empty context that a function starts with.",
    source := "comment JuliaLowering/src/linear_ir.jl:475-503; asserts in compile_pop_exception and compile_leave_handler",
    status := .proven, prop := ``StacksRestored, thm := some ``stacksRestored,
    notes := "General, by induction over compile. This is about the stacks of the pass itself. @goto is checked later, in compile_body, where the two errors are right for a jump into a try or catch block." },
  { id := "linear-ir-numbers-resolve", juliaFile := src, juliaFns := [renumFn, bodyFn, "_renumber(ctx, ssa_rewrites, slot_rewrites, label_table, ex)"],
    statement := "For every lambda for which the pass returns n statements: every label in them is in 1:n+1, every SSA value is in 1:n, and no binding number is left.",
    source := "docstring and comments JuliaLowering/src/linear_ir.jl:1249-1290",
    status := .proven, prop := ``NumbersResolve, thm := some ``numbersResolve,
    notes := "General. The label n+1 does occur: linear-ir-label-past-end." },
  { id := "linear-ir-try-exits-small", juliaFile := src, juliaFns := [compileFn, tryFn, returnFn, breakFn, finallyFn, renumFn],
    statement := "Bounded to 147 programs: seven shapes of try, catch, else and finally with up to two levels, in a loop and as the last expression, where one part ends normally, returns, returns the value of a call that may throw, throws, breaks, continues, or does this under a condition. For four choices of which conditions hold and which calls throw, the statement list has the log, the result and the exception of the tree, in which a finally block runs once on each way out. On all paths of the statement list, handlers and caught exceptions match at each statement, SSA values are computed before their use, and jumps go to statements.",
    source := "manual doc/src/manual/control-flow.md:898-925; comment JuliaLowering/src/linear_ir.jl:475-503",
    status := .proven, prop := ``TryExitsSmall, thm := some ``tryExitsSmall,
    notes := "Bounded: exhaustive check by kernel evaluation. " ++ difftest },
  { id := "linear-ir-stale-break-value", juliaFile := src, juliaFns := [compileFn, breakFn],
    statement := "For every function without closures: the statement list has the log, the result and the exception of the tree, where a labeled block has the value of the break that left it, and nothing if that break has no value.",
    source := "docstring base/essentials.jl:1025-1050; comment JuliaLowering/src/linear_ir.jl:826",
    status := .refuted, prop := ``RunsAsWritten, thm := some ``runsAsWritten_refuted,
    issue := "none found",
    notes := "Counterexample: while cd(1); lg(@label b begin; cd(2) && break b; 5; end); end. In the second round `break b` gives 5, the value of the first round. The flisp lowering does the same." },
  { id := "linear-ir-label-past-end", juliaFile := src, juliaFns := [tryFn],
    statement := "For every function without closures: every label in the statement list is the number of a statement.",
    source := "invariant: compute_basic_blocks reads the statement at each label",
    status := .refuted, prop := ``JumpsStayInside, thm := some ``jumpsStayInside_refuted,
    issue := "none found (related: #65625)",
    notes := "Counterexample: try; @label h; mt(1); @goto h; finally; if cd(2); lg(3); end; end as the last expression. Inference throws an internal BoundsError." },
  { id := "linear-ir-goto-undefined-ssa", juliaFile := src, juliaFns := [bodyFn, "compile_args(ctx, args)"],
    statement := "For every function without closures: on every path to a use of an SSA value, the statement of that value runs first.",
    source := "invariant of the IR: SSA values dominate their uses",
    status := .refuted, prop := ``SsaDefinedBeforeUse, thm := some ``ssaDefinedBeforeUse_refuted,
    issue := "none found (related: #46408)",
    notes := "Counterexample: cd(1) && @goto l; lg(begin; @label l; 2; end). The jump skips the statement that reads lg." },
  { id := "linear-ir-label-in-finally", juliaFile := src, juliaFns := [tryFn, compileFn],
    statement := "The error 'label defined multiple times' is given only if the source has two labels or labeled blocks with one name.",
    source := "error message JuliaLowering/src/linear_ir.jl:805, 851",
    status := .refuted, prop := ``DuplicateLabelsAreReal, thm := some ``duplicateLabelsAreReal_refuted,
    issue := "none found (introduced by #55876)",
    notes := "Counterexample: a labeled block in a finally block, which the pass compiles twice. Julia 1.11 accepted it." },
  -- General, open.
  { id := "linear-ir-handlers-balanced", juliaFile := src, juliaFns := [tryFn, bodyFn, popFn, leaveFn],
    statement := "For every function without closures whose labels are all statement numbers: each statement has the same open handlers and caught exceptions on all paths to it, leave and pop_exception match them, return leaves none open, and no jump goes into a try or catch from outside.",
    source := "comment JuliaLowering/src/linear_ir.jl:475-503",
    status := .todo, prop := ``HandlersBalanced,
    notes := "Proven for the stacks of the pass (linear-ir-stacks-restored), and for the programs of linear-ir-try-exits-small. The general proof has to relate those stacks to the paths through the statements. " ++ difftest ++ " No counterexample." },
  { id := "linear-ir-runs-as-written", juliaFile := src, juliaFns := [compileFn, tryFn, bodyFn, returnFn, breakFn, finallyFn, renumFn],
    statement := "linear-ir-stale-break-value for functions in which every break out of a named block or a loop has a value.",
    source := "manual doc/src/manual/control-flow.md",
    status := .todo, prop := ``RunsAsWrittenValued,
    notes := "Needs a simulation proof between the two evaluators. " ++ difftest ++ " Every difference between them was a break without a value." }
]

end JuliaLean.Proofs.JuliaLowering.src.linear_ir
