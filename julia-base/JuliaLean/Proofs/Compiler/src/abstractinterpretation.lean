import JuliaLean.Registry.Types
import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Sem
import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Refine
import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Join
import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Call
import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Condition
import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Tables

/-!
Properties of `Compiler/src/abstractinterpretation.jl`. The statements and proofs are in the topic
files under `abstractinterpretation/`; this module collects their registry entries.
-/

namespace JuliaLean.Proofs.Compiler.src.abstractinterpretation

open JuliaLean.Registry

/-- Registry entries of `Compiler/src/abstractinterpretation.jl`. -/
def entries : List Entry := [
  { id := "compiler-absint-conditional-change-sound", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["conditional_change(𝕃ᵢ::AbstractLattice, currstate::VarTable, condt::Conditional, then_or_else::Symbol)", "conditional_valid(condt::Conditional, currstate::VarTable)"],
    statement := "If the state is right about the slot values of a run and a current Conditional has the value of the branch taken, the state with the refinement of that branch is right too: the slot's value is in its new type, and undef is false only for a slot that is defined.",
    source := "invariant: the types of the state after a branch hold for every run that takes the branch",
    status := .proven, prop := ``ConditionalChangeSound, thm := some ``conditionalChangeSound_proven,
    notes := "Values and the membership of a value in a lattice element are parameters. No law of subtyping is needed." },
  { id := "compiler-absint-assignment-sound", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["stoverwrite1!(state::VarTable, change::StateUpdate)"],
    statement := "After an assignment to a slot at statement pc, the state is right about the new slot values, although Conditionals and MustAliases about the old value stay in the table: a condition never refines a slot that was assigned after the test.",
    source := "docstring of Conditional (ssadef), Compiler/src/typelattice.jl",
    status := .proven, prop := ``AssignmentSound, thm := some ``assignmentSound_proven,
    notes := "The premise is that nothing in the table refers to the definition pc yet. That this holds in a loop follows from the join at the loop header (compiler-absint-join-sound), but the argument over the whole control-flow graph is not proven." },
  { id := "compiler-absint-join-sound", juliaFile := "Compiler/src/typelattice.jl",
    juliaFns := ["stupdate!(lattice::AbstractLattice, state::VarTable, changes::VarTable, join_pc::Int)", "renumber_slotwrapper(typ, from::VarTable, to::VarTable, join_pc::Int)", "smerge(lattice, sa, sb, join_pc)", "schanged(lattice, n, o, join_pc)"],
    statement := "The state that stupdate! stores is right for every run that arrives with either of the two states, with the Conditionals and MustAliases in it and with the new definitions the join gives to slots.",
    source := "comment Compiler/src/typelattice.jl:769-771 (renumber to the effective phi node where sound or otherwise drop the wrapper)",
    status := .proven, prop := ``StateJoinSound, thm := some ``stateJoinSound_proven,
    notes := "Assumes the laws of ===, the partial order and tmerge for well-formed elements (JoinLaws). This is the fix of the wrong result in bugs/compiler-isa-flag-loop.yaml." },
  { id := "compiler-absint-from-interconditional-sound", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["from_interconditional(𝕃ᵢ, rt::InterConditional, sv, arginfo, maybecondinfo, vtypes)", "propagate_conditional(rt::InterConditional, cond::Conditional)", "can_propagate_conditional(rt, argtypes)", "form_mustalias_conditional(alias, thentype, elsetype)"],
    statement := "The condition that a caller stores for a call result is true of the caller's slots: the refined slot (or the aliased field of it) holds the argument that the callee tested, also with varargs, and Union{} is returned only for a call that cannot have returned.",
    source := "comments in from_interconditional, Compiler/src/abstractinterpretation.jl:501-590",
    status := .proven, prop := ``FromInterconditionalSound, thm := some ``fromInterconditionalSound_proven,
    notes := "The premise ArgsOk says that argtypes[i] has the value of argument i and that the slot found for it holds that argument. compiler-absint-opaque-closure-self is a caller that breaks it. Soundness of tmeet, widenconst and form_mustalias_refinement is assumed (CallLaws)." },
  { id := "compiler-absint-conditional-argtype-sound", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["conditional_argtype(𝕃ᵢ, rt, sig, argtypes, i)"],
    statement := "The two types that conditional_argtype gives for argument i hold for the argument when the call returned true and when it returned false.",
    source := "comments in conditional_argtype, Compiler/src/abstractinterpretation.jl",
    status := .proven, prop := ``ConditionalArgtypeSound, thm := some ``conditionalArgtypeSound_proven,
    notes := "Soundness of tmeet and widenconst is assumed (CallLaws)." },
  { id := "compiler-absint-isa-condition-covers", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["isa_condition(xt, ty, max_union_splitting, rt)"],
    statement := "Both branches of isa(x, T) together cover the type of x: the then type has every x with isa(x, T), and the else type has every other x.",
    source := "invariant: a Conditional's branch types hold on their branch",
    status := .proven, prop := ``IsaConditionCovers, thm := some ``isaConditionCovers_proven,
    notes := "Assumes that typeintersect and typesubtract are right (CondLaws). The known counterexample of typesubtract is bugs/compiler-unionsplit-typesubtract-unionall-diagonal.yaml." },
  { id := "compiler-absint-egal-condition-covers", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["egal_condition(c::Const, xt, max_union_splitting, rt)"],
    statement := "Both branches of x === c together cover the type of x: the then type has the constant, and the else type has every other value of the type of x.",
    source := "invariant: a Conditional's branch types hold on their branch",
    status := .proven, prop := ``EgalConditionCovers, thm := some ``egalConditionCovers_proven,
    notes := "Assumes that typesubtract is right (CondLaws) and that a singleton type has one value." },
  { id := "compiler-absint-not-int-sound", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["abstract_call_builtin(interp, f::Builtin, arginfo, vtypes, sv) (not_int branch)"],
    statement := "The condition that inference stores for not_int(c) of a current condition c is true of the slot, also when the result is a constant.",
    source := "invariant: a Conditional's branch types hold on their branch",
    status := .proven, prop := ``NotIntCallSound, thm := some ``notIntCallSound_proven },
  { id := "compiler-absint-widen-stale", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["widen_stale_slotwrapper(typ, vtypes)"],
    statement := "widen_stale_slotwrapper returns only slot wrappers whose slot still has the definition they are about, and it loses no value of the element.",
    source := "invariant: every slot wrapper that is read from an SSA value is current",
    status := .proven, prop := ``WidenStaleSlotwrapperSpec, thm := some ``widenStaleSlotwrapperSpec_proven },
  { id := "compiler-absint-alias-table-sound", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["clear_slot_aliases!(aliases, slot)", "update_alias_table!(aliases, stmt, sv, defs, bbstart, currpc)", "intersect_alias_tables!(dest, src)"],
    statement := "The slot alias table only records slots that hold the same value: it stays right over newvar, over an assignment that copies a slot, and over a join.",
    source := "comments at the alias table functions, Compiler/src/abstractinterpretation.jl",
    status := .proven, prop := ``AliasTableSound, thm := some ``aliasTableSound_proven,
    notes := "The premise for lhs = rhs is that the slot found by the walk over SSA values still has the value of rhs when it was read in the same block and not assigned since." },
  { id := "compiler-absint-slot-ssadef-before", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["slot_ssadef_before(sv, slot::Int, pc::Int)"],
    statement := "slot_ssadef_before returns the last statement of the block before pc that defines the slot, or the definition at the entry of the block when there is none.",
    source := "invariant: the definition that a run through the block has at pc",
    status := .proven, prop := ``SlotSsadefBeforeSpec, thm := some ``slotSsadefBeforeSpec_proven },
  { id := "compiler-absint-constprop-nesting", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["is_constprop_edge_recursed(edge::MethodInstance, sv)", "is_constprop_method_recursed(method::Method, sv)", "is_constprop_recursed(result, mi, sv)"],
    statement := "Constant propagation never nests in itself for one method instance, so a stack has at most one constant-propagation frame per method instance, even when the constants of a recursive call grow without end.",
    source := "invariant: inference of a recursive function ends",
    status := .proven, prop := ``ConstpropNestingBounded, thm := some ``constpropNestingBounded_proven,
    notes := "The premise is that edgecycle is set when the method instance is on the stack. The limit on growing signatures in abstract_call_method has no model, so this does not bound the number of method instances." },
  { id := "compiler-absint-latestworld-loop", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["update_bbstate!(𝕃ᵢ, frame, bb::Int, vartable::VarTable, saw_latestworld::Bool)"],
    statement := "When update_bbstate! reports no change, the block's latestworld flag is what it was.",
    source := "invariant: a block is inferred again when its entry state changes",
    status := .refuted, prop := ``UpdateBbstateReportsLatestworld, thm := some ``updateBbstateReportsLatestworld_refuted,
    issue := "none found (queries: latestworld loop, bb_saw_latestworld, update_bbstate)" },
  { id := "compiler-absint-opaque-closure-self", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["abstract_call_unknown(interp, ft, arginfo::ArgInfo, si, vtypes, sv, max_methods)"],
    statement := "The argument types that abstract_call_unknown passes on for an opaque closure are the types of the slots that the argument expressions read.",
    source := "invariant: ArgInfo.argtypes[i] is the type of ArgInfo.fargs[i]",
    status := .refuted, prop := ``OpaqueClosureArgsPaired, thm := some ``opaqueClosureArgsPaired_refuted,
    issue := "66141" },
  { id := "compiler-absint-assigned-argument-condition", juliaFile := "Compiler/src/abstractinterpretation.jl",
    juliaFns := ["bool_rt_to_conditional(rt, slot_id::Int, info::BestguessInfo)"],
    statement := "A Bool result becomes an InterConditional only about a slot that still holds the argument at the return.",
    source := "invariant: an InterConditional is about an argument (the ssadef == 0 check in widenreturn)",
    status := .refuted, prop := ``BoolRtToConditionalAboutArgument, thm := some ``boolRtToConditionalAboutArgument_refuted,
    issue := "66154" }
]

end JuliaLean.Proofs.Compiler.src.abstractinterpretation
