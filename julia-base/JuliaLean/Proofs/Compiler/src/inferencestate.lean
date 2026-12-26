import JuliaLean.Registry.Types
import JuliaLean.Proofs.Compiler.src.inferencestate.TryCatchFinal
import JuliaLean.Proofs.Compiler.src.inferencestate.Worklist
import JuliaLean.Proofs.Compiler.src.inferencestate.DefUse

/-!
Properties of `Compiler/src/inferencestate.jl`: `ComputeTryCatch` (the current handler and
exception of every statement), `BitSetBoundedMinPrioritySet` and `TwoPhaseDefUseMap`.
The model is `JuliaLean/Compiler/src/inferencestate.lean`.

Files under `inferencestate/`: `TryCatchSpec` (the definition by paths, and the statements),
`TryCatchBasic` (the first loop), `TryCatchWalk` and `TryCatchVisit` (the invariant of the second
loop), `TryCatchTerm` (termination), `TryCatchFinal`, `Worklist` and `DefUse`.
-/

namespace JuliaLean.Proofs.Compiler.src.inferencestate

open JuliaLean.Registry

private def src : String := "Compiler/src/inferencestate.jl"

private def tcFns : List String :=
  ["(::ComputeTryCatch{Handler})(code::Vector{Any}, bbs::Union{Vector{BasicBlock},Nothing}=nothing) where Handler"]

/-- Registry entries of `Compiler/src/inferencestate.jl`. -/
def entries : List Entry := [
  { id := "compiler-inferencestate-trycatch-paths", juliaFile := src,
    juliaFns := tcFns ++ ["gethandler(handler_info::HandlerInfo, pc::Int)"],
    statement := "Whenever ComputeTryCatch returns, then at every statement and for every path of control flow to it, the handler it gives is the innermost try block active on that path, and the exception it gives is the innermost caught one. So all paths to a statement agree on both. Paths keep full stacks: :enter pushes its handler on the way into the try block, and its exception on the way into the catch block; :leave pops one handler for each token that is still an :enter; :pop_exception restores the exceptions of its token. With and without bbs. Assumed: blocks are consecutive ranges of statements, every :enter has its own try and catch block, no catch block is statement 1, and :pop_exception names a caught exception.",
    source := "docstring Compiler/src/inferencestate.jl:545-559; comments lines 593-595 and 257",
    status := .proven, prop := ``HandlersMatchPaths, thm := some ``handlersMatchPaths,
    notes := "General, by an invariant of the worklist: every visited statement has handed its state on, and every index in handler_at of a reached statement stands for an :enter that was visited. The definition by paths does not use the algorithm. The lost enclosing try that JuliaLang/julia#66043 fixed would refute this. difftest/compiler/trycatch.jl checks the assumptions and the same definition, written in Julia, on every method of Base with a try, on its optimized IR and on generated programs." },
  { id := "compiler-inferencestate-trycatch-nothrow", juliaFile := src, juliaFns := tcFns,
    statement := "ComputeTryCatch returns on well-formed code: no @assert fails and no index is out of bounds, whatever the order of the visits. Well-formed is defined by the paths: jumps go to a statement, :leave ends active handlers and its tokens are :enter or deleted statements, :pop_exception names a caught exception, a value is returned outside of any try, and all paths to a statement agree on the innermost handler and exception; and every :enter is followed by a statement and has its own blocks.",
    source := "comment Compiler/src/inferencestate.jl:593-595; the @asserts of the function",
    status := .proven, prop := ``NoThrowOnWellFormed, thm := some ``noThrowOnWellFormed,
    notes := "General. The BoundsError at index 0 on a nested try with an early return, seen on 1.13.4 and f755f49a9e, was the bug JuliaLang/julia#66043 fixed: the same generated programs give it there and not at fde6b21ac5." },
  { id := "compiler-inferencestate-trycatch-terminates", juliaFile := src, juliaFns := tcFns,
    statement := "ComputeTryCatch terminates on every input, also on malformed code: length(code) + 1 passes of each loop are enough.",
    source := "invariant: inference of a method terminates",
    status := .proven, prop := ``Terminates, thm := some ``computeTryCatch_terminates,
    notes := "General. The number of statements not reached yet falls with every pass." },
  { id := "compiler-inferencestate-trycatch-nothing", juliaFile := src, juliaFns := tcFns,
    statement := "ComputeTryCatch returns nothing exactly when the code has no :enter.",
    source := "docstring Compiler/src/inferencestate.jl:546; lines 589-591",
    status := .proven, prop := ``NothingIffNoEnter, thm := some ``nothingIffNoEnter },
  { id := "compiler-inferencestate-bsbmp-queue", juliaFile := src,
    juliaFns := ["isempty(bsbmp::BitSetBoundedMinPrioritySet)", "popfirst!(bsbmp::BitSetBoundedMinPrioritySet)",
      "push!(bsbmp::BitSetBoundedMinPrioritySet, idx::Int)", "_advance_bsbmp!(bsbmp::BitSetBoundedMinPrioritySet)",
      "BitSetBoundedMinPrioritySet(max::Int)"],
    statement := "For every BitSetBoundedMinPrioritySet built by push! of 1:max, popfirst! and isempty: isempty is true exactly when no element waits, and changes nothing; popfirst! returns the least waiting element and removes it alone, and throws an ArgumentError when none waits; after push!(s, x), x waits, and so does every element other than max that waited before. An element of elems below min does not count as waiting.",
    source := "invariant: a priority queue; field comments Compiler/src/inferencestate.jl:9-10",
    status := .proven, prop := ``QueueSpec, thm := some ``queueSpec,
    notes := "General. No push below max is lost, which is what the worklists need. The three ways it is not a set are the refuted entries compiler-inferencestate-bsbmp-*." },
  { id := "compiler-inferencestate-bsbmp-iterate-min", juliaFile := src,
    juliaFns := ["iterate(bsbmp::BitSetBoundedMinPrioritySet, s...)", "append!(bsbmp::BitSetBoundedMinPrioritySet, itr)"],
    statement := "A for loop over a BitSetBoundedMinPrioritySet sees exactly the elements that were pushed.",
    source := "invariant: BitSetBoundedMinPrioritySet <: AbstractSet{Int}; Compiler/test/datastructures.jl",
    status := .refuted, prop := ``IterateSeesElements, thm := some ``iterateSeesElements_refuted,
    issue := "none found",
    notes := "Counterexample: push!(s, 3) on an empty set stores 3 in min alone, and iterate reads elems. check_inconsistentcy! starts from such a loop, so a method that reads a Ref in a while loop gets :consistent, and a call is folded to a stale value (the reproducer)." },
  { id := "compiler-inferencestate-bsbmp-push-loses-max", juliaFile := src,
    juliaFns := ["push!(bsbmp::BitSetBoundedMinPrioritySet, idx::Int)"],
    statement := "push! keeps every element that waits, max included.",
    source := "invariant: push! on a set",
    status := .refuted, prop := ``PushKeepsElements, thm := some ``pushKeepsElements_refuted,
    issue := "none found",
    notes := "Counterexample: max = 5, push! 5 and then 3. The test bsbmp.min < bsbmp.max skips an exact min equal to max." },
  { id := "compiler-inferencestate-bsbmp-pop-stale", juliaFile := src,
    juliaFns := ["popfirst!(bsbmp::BitSetBoundedMinPrioritySet)", "in(idx::Int, bsbmp::BitSetBoundedMinPrioritySet)"],
    statement := "After popfirst! returned m, m is not in the set.",
    source := "invariant: popfirst! removes the element",
    status := .refuted, prop := ``PopRemoves, thm := some ``popRemoves_refuted,
    issue := "none found",
    notes := "Counterexample: push! 1 and 2, popfirst!, push! 2, popfirst!. The worklists only visit a statement once more. No caller asks for membership in a set that it pops from." },
  { id := "compiler-inferencestate-defuse-build", juliaFile := src,
    juliaFns := ["TwoPhaseDefUseMap(nssas::Int)", "count!(tpdum::TwoPhaseDefUseMap, arg::SSAValue)",
      "complete!(tpdum::TwoPhaseDefUseMap)", "getindex(tpdum::TwoPhaseDefUseMap, idx::Int)",
      "push!(tpvv::TwoPhaseVectorView, v::Int)", "getindex(tpvv::TwoPhaseVectorView, i::Int)"],
    statement := "For every n and every list of pairs (def, use) with def in 1:n and use not 0: count! for each pair, complete!, and push!(tpdum[def], use) for each pair succeed, and then tpdum[d] is the list of the uses of d in that order, for every d in 1:n.",
    source := "docstring Compiler/src/inferencestate.jl:92-109",
    status := .proven, prop := ``DefUseSpec, thm := some ``defUseSpec,
    notes := "General: the places of two definitions do not overlap, and the first 0 ends the uses." },
  { id := "compiler-inferencestate-defuse-kill-loses-uses", juliaFile := src,
    juliaFns := ["kill_def_use!(tpdum::TwoPhaseDefUseMap, def::Int, use::Int)"],
    statement := "On a complete TwoPhaseDefUseMap, kill_def_use!(tpdum, def, use) removes that use of def and leaves its other uses.",
    source := "invariant: the name, and docstring Compiler/src/inferencestate.jl:92-109",
    status := .refuted, prop := ``KillRemovesOneUse, thm := some ``killRemovesOneUse_refuted,
    issue := "none found",
    notes := "Counterexample: definition 1 has one use and definition 2 the uses 6, 7 and 8. Killing 6 leaves [7]. idx is an index into data, and lastindex(range) is the length of the range." }
]

end JuliaLean.Proofs.Compiler.src.inferencestate
