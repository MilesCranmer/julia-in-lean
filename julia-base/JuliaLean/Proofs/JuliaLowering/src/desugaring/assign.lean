import JuliaLean.Registry.Types
import JuliaLean.Proofs.JuliaLowering.src.desugaring.assign.Small
import JuliaLean.Proofs.JuliaLowering.src.desugaring.assign.Static
import JuliaLean.Proofs.JuliaLowering.src.desugaring.assign.Tuple

/-!
Properties of the parts of `JuliaLowering/src/desugaring.jl` for assignments, indexing, comparison
chains, broadcasting, comprehensions, loops, arrays and calls. The model is
`JuliaLean/JuliaLowering/src/desugaring/assign.lean`, and `assign/Semantics.lean` runs programs
before and after the pass.

Files under `assign/`: `Spec` (the promises and the counterexamples), `Tuple` (the general theorem
about `(a, b) = (c, d)`), `Static` (facts about the output of single functions), `Family` and
`Small` (bounded checks of whole programs).
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.assign

open JuliaLean.Registry

private def src : String := "JuliaLowering/src/desugaring.jl"
private def expandFn : String := "expand_forms_2(ctx::DesugaringContext, ex::SyntaxTree, docs=nothing)"
private def tupleFn : String := "tuple_to_assignments(ctx, ex, is_const)"
private def destructureFn : String := "expand_tuple_destruct(ctx, ex, is_const)"
private def assignFn : String := "expand_assignment(ctx, ex, is_const=false)"
private def beginEndFn : String := "replace_beginend(ctx, ex, arr, n, splats, is_last)"
private def refFn : String := "expand_ref_components(sctx::StatementListCtx, ex)"
private def loopsFn : String := "expand_comprehension_to_loops(ctx, ex)"
private def difftest : String := "Difftest: 66000 random programs."
private def running : String := "For each program of the class that ends in the evaluator before and after the pass, the result, the exception and the log are the same. "

/-- Registry entries of `JuliaLowering/src/desugaring.jl` for assignments, indexing and loops. -/
def entries : List Entry := [
  { id := "desugar-tuple-in-order", juliaFile := src, juliaFns := [tupleFn],
    statement := "(l1, ..., ln) = (r1, ..., rn) for any n, any targets and any right sides without splats: the statements of tuple_to_assignments do the same as evaluating r1, ..., rn in order and then assigning to l1, ..., ln in order. The result, the exception, the log, the variables and the objects are the same. Assumed: the targets and right sides do not use the numbered temporaries of the pass, which no source expression can name.",
    source := "comment JuliaLowering/src/desugaring.jl:147-160",
    status := .proven, prop := ``TupleInOrder, thm := some ``tupleInOrder,
    notes := "General. This is one step of the pass: the targets and right sides are not expanded yet. plain_variables shows the assumption for variables, so swaps are covered." },
  { id := "desugar-destructure-small", juliaFile := src,
    juliaFns := [tupleFn, destructureFn, assignFn, expandFn],
    statement := "Bounded to 1021 programs. Two targets from a variable, _, a[x] and a[f()] with two right sides; two or three targets, with or without a slurp in any place, from a tuple in a variable; two targets with a slurp from three right sides. The whole pass keeps the variables, the array, the value of the assignment and the order of the calls.",
    source := "manual doc/src/manual/functions.md, Destructuring Assignment and Multiple Return Values",
    status := .proven, prop := ``DestructureSmall, thm := some ``destructureSmall,
    notes := "Bounded: exhaustive check by kernel evaluation. " ++ difftest },
  { id := "desugar-begin-end-replaced", juliaFile := src, juliaFns := [beginEndFn],
    statement := "For every tree: after replace_beginend no begin or end of this index is left, except in the indices of a nested a[...], which has its own.",
    source := "comment JuliaLowering/src/desugaring.jl:669-672",
    status := .proven, prop := ``BeginEndReplaced, thm := some ``beginEndReplaced,
    notes := "General, by induction over the tree." },
  { id := "desugar-hvcat-sizes", juliaFile := src, juliaFns := ["expand_vcat(ctx, ex)"],
    statement := "In every hvcat call that expand_vcat makes, the row sizes add up to the number of elements that follow.",
    source := "docstring of hvcat, base/abstractarray.jl",
    status := .proven, prop := ``HvcatSizes, thm := some ``hvcatSizes, notes := "General." },
  { id := "desugar-comparisons-small", juliaFile := src,
    juliaFns := ["expand_compare_chain(ctx, ex)", "expand_scalar_compare_chain(ctx, srcref, terms, i)"],
    statement := "Bounded to 147 chains of two or three comparisons with <, == and .<: the value is that of the pairwise comparisons, each operand is evaluated at most once, and operands run from left to right.",
    source := "manual doc/src/manual/mathematical-operations.md, Chaining comparisons",
    status := .proven, prop := ``ComparisonsSmall, thm := some ``comparisonsSmall,
    notes := "Bounded: exhaustive check by kernel evaluation. Chains with .< after < are left out, since there b runs before a in a < b .< c. The manual leaves this order open. " ++ difftest },
  { id := "desugar-broadcast-small", juliaFile := src,
    juliaFns := ["expand_dotcall(ctx, ex)", "expand_fuse_broadcast(ctx, ex)"],
    statement := "Bounded to 224 programs with one or two dotted calls, .= and .+=: fused broadcasting gives the arrays of one loop for each call, and each argument is evaluated once, in order.",
    source := "manual doc/src/manual/functions.md, Dot Syntax for Vectorizing Functions",
    status := .proven, prop := ``BroadcastSmall, thm := some ``broadcastSmall,
    notes := "Bounded: exhaustive check by kernel evaluation. " ++ difftest },
  { id := "desugar-updates-small", juliaFile := src,
    juliaFns := ["expand_update_operator(ctx, ex)", refFn, "remove_argument_side_effects(ctx, stmts, ex)"],
    statement := "Bounded to 77 programs with f()[i, j], f()[i, j] += g() and m[i, j] *= m[j, i], where i and j are calls, begin, end, f(end) or a nested a[end], and with fields: the array, the indices and the right side run once, in order.",
    source := "manual doc/src/manual/arrays.md and mathematical-operations.md, Updating operators",
    status := .proven, prop := ``UpdatesSmall, thm := some ``updatesSmall,
    notes := "Bounded: exhaustive check by kernel evaluation. " ++ difftest },
  { id := "desugar-loops-small", juliaFile := src, juliaFns := ["expand_for(ctx, ex)"],
    statement := "Bounded to 200 programs with for x in X, y in Y and nested loops, with break, continue or an assignment to x before and after the body, and with outer: the rounds, the last values of outer variables and the outer variables of the same name are right.",
    source := "manual doc/src/manual/control-flow.md and variables-and-scoping.md",
    status := .proven, prop := ``LoopsSmall, thm := some ``loopsSmall,
    notes := "Bounded: exhaustive check by kernel evaluation. " ++ difftest },
  { id := "desugar-destructure-splat-rhs", juliaFile := src, juliaFns := [tupleFn],
    statement := running ++ "Class: destructuring with splats on the right, such as (a, b) = (c, d...).",
    source := "comment JuliaLowering/src/desugaring.jl:147-160: tuple elimination acts as if the right side tuple was first constructed",
    status := .refuted, prop := ``SplatOnTheRight, thm := some ``splatOnTheRight_refuted,
    issue := "none found",
    notes := "Counterexample: the value of (a, b) = (0, x...) for an iterator x that can run once. The splat runs again for the value. With an array and x[1] on the left, b is wrong." },
  { id := "desugar-chain-rhs-variable", juliaFile := src, juliaFns := [assignFn],
    statement := running ++ "Class: chains of assignments, such as c = (a, b) = d.",
    source := "manual doc/src/manual/variables.md: the value of an assignment is its right side",
    status := .refuted, prop := ``Chain, thm := some ``chain_refuted,
    issue := "none found (related: #44013)",
    notes := "Counterexample: w = (x, y) = x. The targets are assigned one after the other from the variable x." },
  { id := "desugar-destructure-value", juliaFile := src, juliaFns := [destructureFn],
    statement := running ++ "Class: nested targets, such as ((a, b), c) = d.",
    source := "manual doc/src/manual/variables.md: the value of an assignment is its right side",
    status := .refuted, prop := ``NestedTargets, thm := some ``nestedTargets_refuted,
    issue := "none found",
    notes := "Counterexample: z = begin ((x, y), w) = x end." },
  { id := "desugar-kwcall-argument-order", juliaFile := src, juliaFns := ["expand_kw_call(ctx, st)"],
    statement := running ++ "Class: calls with keyword arguments.",
    source := "a positional call passes the value that a variable had when it was read",
    status := .refuted, prop := ``KeywordOrder, thm := some ``keywordOrder_refuted,
    issue := "none found",
    notes := "Counterexample: f(x; k = begin x = 2 end). Keywords run before the positional arguments are read." },
  { id := "desugar-typed-comprehension-repeated-variable", juliaFile := src, juliaFns := [loopsFn],
    statement := running ++ "Class: T[f for x in X, y in Y].",
    source := "agreement with [f for x in X, y in Y]",
    status := .refuted, prop := ``TypedComprehension, thm := some ``typedComprehension_refuted,
    issue := "none found",
    notes := "Counterexample: Int[i for i in 1:2, i in 3:4]. The loops are nested the other way around." },
  { id := "desugar-typed-comprehension-soft-scope", juliaFile := src, juliaFns := [loopsFn],
    statement := "A program with comprehensions and without for and while has no scope block that is neutral, which the REPL turns into a soft scope.",
    source := "manual doc/src/manual/variables-and-scoping.md:70, 174",
    status := .refuted, prop := ``ComprehensionScopeIsHard, thm := some ``comprehensionScopeIsHard_refuted,
    issue := "none found",
    notes := "Counterexample: every typed comprehension with one list of loops." },
  { id := "desugar-index-splat-before-array", juliaFile := src, juliaFns := [refFn, "process_indices(sctx::StatementListCtx, arr, idxs)"],
    statement := running ++ "Class: a[i...] with splats.",
    source := "agreement with a[i] and getindex(a, i...)",
    status := .refuted, prop := ``IndexSplat, thm := some ``indexSplat_refuted,
    issue := "none found",
    notes := "Counterexample: f()[(g(),)...] runs g before f." },
  { id := "desugar-end-empty-splat", juliaFile := src, juliaFns := ["process_indices(sctx::StatementListCtx, arr, idxs)", beginEndFn],
    statement := running ++ "Class: a[x..., end], where end is the last index for the number of indices that the splats give.",
    source := "manual doc/src/manual/arrays.md: end is the last linear index if it is the only index",
    status := .refuted, prop := ``EndAfterSplat, thm := some ``endAfterSplat_refuted,
    issue := "none found",
    notes := "Counterexample: a[x..., end] with a matrix a and x = ()." },
  { id := "desugar-slurp-not-declared", juliaFile := src, juliaFns := ["foreach_lhs_name(f::Function, ex)"],
    statement := running ++ "Class: for loops over tuples with slurps, such as for (a, b...) in v.",
    source := "manual doc/src/manual/variables-and-scoping.md: loop variables are new in each round",
    status := .refuted, prop := ``SlurpInLoop, thm := some ``slurpInLoop_refuted,
    issue := "none found",
    notes := "Counterexample: b = 0; for (a, b...) in ((1, 2, 3),); end; b." },
  { id := "desugar-destructure-index-order", juliaFile := src, juliaFns := [destructureFn],
    statement := running ++ "Class: a[i] as a target, such as (a[i], i) = v.",
    source := "agreement with (a[i], i) = (v1, v2)",
    status := .refuted, prop := ``IndexInTarget, thm := some ``indexInTarget_refuted,
    issue := "https://github.com/JuliaLang/julia/pull/63421",
    notes := "Counterexample: (a[i], i) = v. Known upstream." },
  { id := "desugar-nested-splat-rhs", juliaFile := src, juliaFns := [tupleFn, destructureFn],
    statement := "The output for tuples, splats and assignments has only forms that the later passes know.",
    source := "error message of the later passes: unrecognized form out of desugaring",
    status := .refuted, prop := ``OutputIsDesugared, thm := some ``outputIsDesugared_refuted,
    issue := "none found",
    notes := "Counterexample: (a, b) = ((xs...)...,)." },
  { id := "desugar-begin-end-closure", juliaFile := src, juliaFns := [refFn, beginEndFn],
    statement := "No function in the output reads a temporary of the code around it.",
    source := "error message of scope analysis: Found unexpected binding of kind local",
    status := .refuted, prop := ``TempsStayInFunction, thm := some ``tempsStayInFunction_refuted,
    issue := "none found",
    notes := "Counterexample: f(a)[g(x -> end)]." },
  -- General, open.
  { id := "desugar-destructure-runs-as-written", juliaFile := src, juliaFns := [tupleFn, destructureFn, assignFn, expandFn],
    statement := running ++ "Class: destructuring without splats, chains, nested targets and indexing, in let blocks and calls.",
    source := "manual doc/src/manual/functions.md, Destructuring Assignment and Multiple Return Values",
    status := .todo, prop := ``DestructureRuns,
    notes := "The step for a tuple on the right is proven in general (desugar-tuple-in-order). The whole pass needs a simulation proof between the two trees. " ++ difftest ++ " No counterexample." },
  { id := "desugar-broadcast-fusion", juliaFile := src, juliaFns := ["expand_dotcall(ctx, ex)", "expand_fuse_broadcast(ctx, ex)"],
    statement := running ++ "Class: dotted calls of + and * in let blocks, whose arguments change nothing.",
    source := "manual doc/src/manual/functions.md, Dot Syntax for Vectorizing Functions",
    status := .todo, prop := ``BroadcastRuns,
    notes := "Proven for small programs (desugar-broadcast-small). " ++ difftest ++ " No counterexample." }
]

end JuliaLean.Proofs.JuliaLowering.src.desugaring.assign
