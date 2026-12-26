import JuliaLean.Compiler.Prelude
import JuliaLean.Compiler.src.typeutils
import JuliaLean.Compiler.src.typeutils.lattice
import JuliaLean.Compiler.src.abstractlattice
import JuliaLean.Compiler.src.typelattice
import JuliaLean.Compiler.src.typelimits
import JuliaLean.Compiler.src.tfuncs
import JuliaLean.Compiler.src.inferenceresult

/-!
`Compiler/src/abstractinterpretation.jl`: conditions and slot refinement, the recursion checks on
the call stack, and the const-prop heuristics that read only lattice elements.

What is modelled:

* the construction of `Conditional`s for `isa`, `===` and `not_int` (`isa_condition`,
  `egal_condition` and those branches of `abstract_call_builtin`);
* their translation through a call (`propagate_conditional`, `conditional_argtype`,
  `from_interconditional`, `from_intermustalias`) and into a return value (`widenreturn`,
  `bool_rt_to_conditional`);
* their use on a branch (`conditional_valid`, `conditional_change`, `apply_refinement!`,
  `propagate_aliased_condition!`, `widen_stale_slotwrapper`), with the slot alias table;
* the entry state of a basic block (`update_bbstate!`);
* which slots an SSA value stands for (`foreach_slot_source` and its callers);
* `matches_sv`, `is_constprop_edge_recursed`, `is_constprop_method_recursed` and
  `const_prop_rettype_heuristic`.

`argtype_by_index` is modelled in `inferenceresult.lean`, which uses it.

What is left out:

* `abstract_call_builtin` for `isdefined`, `getfield` and `Core.ifelse`. The model returns
  `unmodelled` for them. Its input `rt` is the result of `builtin_tfunction`.
* `abstract_call_method` as a whole, `edge_matches_sv` and `abstract_iteration`. They need method
  lookup and running inference frames.
* `const_prop_function_heuristic`, `const_prop_methodinstance_heuristic` and
  `concrete_eval_eligible`. They read the type name of `f` and cached code.
* `widenreturn` of a `PartialStruct`.

Statements are reduced to what the slot code reads (`SlotStmt`). `ssa_def_slot` is computed first and
passed as a list, one entry per argument. It has no side effects, so the order does not matter.
Every function that calls the subtype code takes an explicit fuel `n`.
-/

namespace JuliaLean.Compiler

open JuliaLean.C

/-! ## Conditions through a call -/

/-- `is_const_bool_or_bottom(b)`

Julia source: Compiler/src/abstractinterpretation.jl:16-16 @ 66a914b83c971861d1ff169732955a965a517586
```julia
is_const_bool_or_bottom(@nospecialize(b)) = (isa(b, Const) && isa(b.val, Bool)) || b == Bottom
```
-/
def isConstBoolOrBottom (b : LElt) : Bool :=
  match b with
  | .const v => (asBool? v).isSome
  | b => b.isBottom

/-- `can_propagate_conditional(rt, argtypes)`

Julia source: Compiler/src/abstractinterpretation.jl:17-26 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function can_propagate_conditional(@nospecialize(rt), argtypes::Vector{Any})
    isa(rt, InterConditional) || return false
    if rt.slot > length(argtypes)
        # In the vararg tail - can't be conditional
        @assert isvarargtype(argtypes[end])
        return false
    end
    return isa(argtypes[rt.slot], Conditional) &&
        is_const_bool_or_bottom(rt.thentype) && is_const_bool_or_bottom(rt.elsetype)
end
```
-/
def canPropagateConditional (rt : LElt) (argtypes : List LElt) : CM Bool := do
  let .interConditional slot thentype elsetype := rt | return false
  if slot > argtypes.length then
    if !(← jlIndex argtypes argtypes.length).isVarargElt then
      jlThrow "AssertionError" "isvarargtype(argtypes[end])"
    return false
  return (← jlIndex argtypes slot.toNat).isConditional && isConstBoolOrBottom thentype &&
    isConstBoolOrBottom elsetype

/-- `x === Const(b)` -/
def LElt.isConstBool (x : LElt) (b : Bool) : Bool :=
  match x with
  | .const v => asBool? v == some b
  | _ => false

/-- `propagate_conditional(rt, cond)`

Julia source: Compiler/src/abstractinterpretation.jl:28-39 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function propagate_conditional(rt::InterConditional, cond::Conditional)
    new_thentype = rt.thentype === Const(false) ? cond.elsetype : cond.thentype
    new_elsetype = rt.elsetype === Const(true) ? cond.thentype : cond.elsetype
    if rt.thentype == Bottom
        @assert rt.elsetype != Bottom
        return Conditional(cond.slot, cond.ssadef, Bottom, new_elsetype)
    elseif rt.elsetype == Bottom
        @assert rt.thentype != Bottom
        return Conditional(cond.slot, cond.ssadef, new_thentype, Bottom)
    end
    return Conditional(cond.slot, cond.ssadef, new_thentype, new_elsetype)
end
```
-/
def propagateConditional (rt cond : LElt) : CM LElt := do
  let .interConditional _ rthen relse := rt | jlThrow "MethodError" "propagate_conditional"
  let .conditional slot ssadef cthen celse _ := cond | jlThrow "MethodError" "propagate_conditional"
  let newThen := if rthen.isConstBool false then celse else cthen
  let newElse := if relse.isConstBool true then cthen else celse
  if rthen.isBottom then
    if relse.isBottom then jlThrow "AssertionError" "rt.elsetype != Bottom"
    return ← mkConditional slot ssadef (.ty .bottom) newElse
  else if relse.isBottom then
    return ← mkConditional slot ssadef newThen (.ty .bottom)
  mkConditional slot ssadef newThen newElse

/-- `argtype_tail(argtypes, i)`

Julia source: Compiler/src/abstractinterpretation.jl:2186-2192 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function argtype_tail(argtypes::Vector{Any}, i::Int)
    n = length(argtypes)
    if isvarargtype(argtypes[n]) && i > n
        i = n
    end
    return argtypes[i:n]
end
```
-/
def argtypeTail (argtypes : List LElt) (i : Nat) : CM (List LElt) := do
  let n := argtypes.length
  let i := if (← jlIndex argtypes n).isVarargElt && i > n then n else i
  if i ≤ n && i == 0 then jlThrow "BoundsError" "getindex"
  return argtypes.drop (i - 1)

/-- `fieldtype(T, i)` for a `DataType` or a `UnionAll` of one. -/
def fieldtypeJ (n : Nat) (E : CEnv) (T : Val) (i : Nat) : CM Val := do
  if !T.isUnionall then return ← fieldtypeIdx E T i
  rewrapUnionallJ n E (← fieldtypeIdx E T.unwrapUnionall i) T

/-- `conditional_argtype(𝕃ᵢ, rt, sig, argtypes, i)`

Julia source: Compiler/src/abstractinterpretation.jl:592-608 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function conditional_argtype(𝕃ᵢ::AbstractLattice, @nospecialize(rt), @nospecialize(sig),
                             argtypes::Vector{Any}, i::Int)
    argt = widenslotwrapper(argtypes[i])
    if isvarargtype(argt)
        @assert fieldcount(sig) == i
        argt = unwrapva(argt)
    end
    argt = tmeet(𝕃ᵢ, argt, fieldtype(sig, i))
    if isa(rt, InterConditional) && rt.slot == i
        return InterConditional(i, tmeet(𝕃ᵢ, rt.thentype, widenconst(argt)), tmeet(𝕃ᵢ, rt.elsetype, widenconst(argt)))
    end
    thentype = elsetype = argt
    condval = maybe_extract_const_bool(rt)
    condval === true && (elsetype = Bottom)
    condval === false && (thentype = Bottom)
    return InterConditional(i, thentype, elsetype)
end
```
-/
def conditionalArgtype (ops : TmeetOps) (n : Nat) (E : CEnv) (L : Lattice) (rt : LElt) (sig : Val)
    (argtypes : List LElt) (i : Nat) : CM LElt := do
  let mut argt ← widenslotwrapper (← jlIndex argtypes i)
  if argt.isVarargElt then
    if (← fieldcount E sig) != i then jlThrow "AssertionError" "fieldcount(sig) == i"
    if let .ty t := argt then argt := .ty (unwrapva t)
  argt ← tmeet ops n E L argt (← fieldtypeJ n E sig i)
  if let .interConditional slot rthen relse := rt then
    if slot == i then
      let wt ← widenconst n E argt
      return .interConditional i (← tmeet ops n E L rthen wt) (← tmeet ops n E L relse wt)
  let condval := maybeExtractConstBool rt
  return .interConditional i (if condval == some false then .ty .bottom else argt)
    (if condval == some true then .ty .bottom else argt)

/-! ## Refinement of an aliased field -/

/-- `form_mustalias_refinement(alias, newtyp)`; `none` is `nothing`.

@@tl:@nospecializeinfer function form_mustalias_refinement@@
-/
def formMustaliasRefinement (n : Nat) (E : CEnv) (alias newtyp : LElt) : CM (Option LElt) := do
  let .mustAlias _ _ vartyp fldidx _ := alias | jlThrow "MethodError" "form_mustalias_refinement"
  if newtyp.isBottom then return none
  if let .partialStruct typ undefs fields _ _ := vartyp then
    if 1 ≤ fldidx && fldidx ≤ fields.length then
      let k := fldidx.toNat - 1
      return some (← mkPartialStruct n E typ (undefs.set k (some false)) (fields.set k newtyp))
    return some (← mkPartialStruct n E typ undefs fields)
  let vt ← widenconst n E vartyp
  let nf ← fieldcount E vt
  let fields ← (List.range' 1 nf).mapM fun (i : Nat) =>
    if (i : Int) == fldidx then pure newtyp else LElt.ty <$> fieldtypeJ n E vt i
  match ← partialstructInitUndefs E vt fields with
  | none => return none
  | some undefs => return some (← mkPartialStruct n E vt undefs fields)

/-- `form_mustalias_conditional(alias, thentype, elsetype)`

@@tl:@nospecializeinfer function form_mustalias_conditional@@
-/
def formMustaliasConditional (n : Nat) (E : CEnv) (alias thentype elsetype : LElt) : CM LElt := do
  let .mustAlias slot ssadef _ _ _ := alias | jlThrow "MethodError" "form_mustalias_conditional"
  let refine (t : LElt) : CM LElt := do
    if t.isBottom then return .ty .bottom
    return (← formMustaliasRefinement n E alias t).getD (.ty .bottom)
  let thenR ← refine thentype
  let elseR ← refine elsetype
  mkConditional slot ssadef thenR elseR

/-! ## `VarTable` changes -/

/-- `state[slot]` for a 1-based `slot`. -/
def vtGet (state : List VarState) (slot : Int) : CM VarState :=
  if slot < 1 then jlThrow "BoundsError" "getindex" else jlIndex state slot.toNat

/-- The refinement information about the arguments: the two vectors that the caller has already
computed, or the signature of the matched method. -/
inductive CondInfo where
  | refined (thentypes elsetypes : List LElt)
  | sig (t : Val)

/-- The loop state of `from_interconditional`. -/
structure IcState where
  slot : Int := 0
  alias : Option LElt := none
  thentype : LElt := .ty anyType
  elsetype : LElt := .ty anyType

/-- Which refinement target the argument offers: the old type, the slot, and the alias.
`none` is the `continue`. -/
def icTarget (n : Nat) (E : CEnv) (st : IcState) (argtyp : LElt) (arg : Option Int) :
    CM (Option (LElt × Int × Option LElt)) := do
  match st.alias with
  | none =>
    if let some id := arg then
      if (← widenslotwrapper argtyp).isTypeElt then return some (argtyp, id, none)
    match argtyp with
    | .mustAlias aslot _ _ _ fldtyp =>
      if st.slot == 0 then return some (fldtyp, aslot, some argtyp)
      return none
    | _ => return none
  | some alias =>
    if argtyp.isMustAlias then
      if ← issubalias (sqsub n E) argtyp alias then
        match alias with
        | .mustAlias aslot _ _ _ fldtyp => return some (fldtyp, aslot, some argtyp)
        | _ => return none
    return none

/-- Intersect the refinement so far with a new one: `new ⊑ old ? new : old ⊓ widenconst(new)`. -/
def icNarrow (ops : TmeetOps) (n : Nat) (E : CEnv) (L : Lattice) (old new : LElt) : CM LElt := do
  if ← sqsub n E L new old then return new
  tmeet ops n E L old (← widenconst n E new)

/-- One iteration of the loop of `from_interconditional`, for the argument `i` (1-based) with type
`argtyp` that stands for the slot `arg`. -/
def icStep (ops : TmeetOps) (n : Nat) (E : CEnv) (L : Lattice) (rt : LElt) (info : CondInfo)
    (argtypes : List LElt) (condval : Option Bool) (st : IcState) (i : Nat) (argtyp : LElt)
    (arg : Option Int) : CM IcState := do
  let some (old, id, argalias) ← icTarget n E st argtyp arg | return st
  if !(st.slot == 0 || id == st.slot) then return st
  let (newThen, newElse) ← match info with
    | .refined ts es => do pure (← jlIndex ts i, ← jlIndex es i)
    | .sig sig => do
      let .interConditional _ t e ← conditionalArgtype ops n E L rt sig argtypes i
        | jlThrow "ErrorException" "unreachable"
      pure (t, e)
  let thentype ← if condval == some false then pure (.ty .bottom)
    else icNarrow ops n E L st.thentype newThen
  let elsetype ← if condval == some true then pure (.ty .bottom)
    else icNarrow ops n E L st.elsetype newElse
  if st.slot > 0 || condval != some false then
    if ← sqsubStrictNe n E L thentype old then return ⟨id, argalias, thentype, elsetype⟩
  if st.slot > 0 || condval != some true then
    if ← sqsubStrictNe n E L elsetype old then return ⟨id, argalias, thentype, elsetype⟩
  return {}

/-- The loop of `from_interconditional` over the arguments from `i` on. -/
def icLoop (ops : TmeetOps) (n : Nat) (E : CEnv) (L : Lattice) (rt : LElt) (info : CondInfo)
    (argtypes : List LElt) (condval : Option Bool) :
    List (LElt × Option Int) → Nat → IcState → CM IcState
  | [], _, st => pure st
  | (argtyp, arg) :: rest, i, st => do
    let st ← icStep ops n E L rt info argtypes condval st i argtyp arg
    icLoop ops n E L rt info argtypes condval rest (i + 1) st

/-- `from_interconditional(𝕃ᵢ, rt, sv, arginfo, maybecondinfo, vtypes)`. `slots` is `nothing` if
`arginfo.fargs` is, otherwise it holds `ssa_def_slot(fargs[i], vtypes, sv)` for each argument.

Julia source: Compiler/src/abstractinterpretation.jl:501-590 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function from_interconditional(𝕃ᵢ::AbstractLattice, @nospecialize(rt), sv::AbsIntState,
                               arginfo::ArgInfo, @nospecialize(maybecondinfo), vtypes::Union{VarTable,Nothing})
    has_conditional(𝕃ᵢ, sv) || return widenconditional(rt)
    (; fargs, argtypes) = arginfo
    fargs === nothing && return widenconditional(rt)
    if can_propagate_conditional(rt, argtypes)
        return propagate_conditional(rt, argtypes[rt.slot]::Conditional)
    end
    slot = 0
    alias = nothing
    thentype = elsetype = Any
    condval = maybe_extract_const_bool(rt)
    ⊑, ⋤, ⊓ = partialorder(𝕃ᵢ), strictneqpartialorder(𝕃ᵢ), meet(𝕃ᵢ)
    for i in 1:length(fargs)
        # find the first argument which supports refinement,
        # and intersect all equivalent arguments with it
        argtyp = argtypes[i]
        if alias === nothing
            arg = ssa_def_slot(fargs[i], vtypes, sv)
            if isa(arg, SlotNumber) && widenslotwrapper(argtyp) isa Type
                # refine the slot itself
                old = argtyp
                id = slot_id(arg)
                argalias = nothing
            elseif argtyp isa MustAlias && slot == 0
                # refine the field of slot `argtyp.slot` that this argument aliases:
                # the field is a different object from that slot, so it can't be
                # intersected with a refinement target on the slot itself
                old = argtyp.fldtyp
                id = argtyp.slot
                argalias = argtyp
            else
                continue # unlikely to refine
            end
        elseif argtyp isa MustAlias && issubalias(argtyp, alias)
            old = alias.fldtyp
            id = alias.slot
            argalias = argtyp
        else
            continue
        end
        if slot == 0 || id == slot
            if isa(maybecondinfo, Tuple{Vector{Any},Vector{Any}})
                # if we have already computed argument refinement information, apply that now to get the result
                new_thentype = maybecondinfo[1][i]
                new_elsetype = maybecondinfo[2][i]
            else
                # otherwise compute it on the fly
                cnd = conditional_argtype(𝕃ᵢ, rt, maybecondinfo, argtypes, i)
                new_thentype = cnd.thentype
                new_elsetype = cnd.elsetype
            end
            if condval === false
                thentype = Bottom
            elseif new_thentype ⊑ thentype
                thentype = new_thentype
            else
                thentype = thentype ⊓ widenconst(new_thentype)
            end
            if condval === true
                elsetype = Bottom
            elseif new_elsetype ⊑ elsetype
                elsetype = new_elsetype
            else
                elsetype = elsetype ⊓ widenconst(new_elsetype)
            end
            if (slot > 0 || condval !== false) && thentype ⋤ old
                slot = id
                alias = argalias
            elseif (slot > 0 || condval !== true) && elsetype ⋤ old
                slot = id
                alias = argalias
            else # reset: no new useful information for this slot
                slot = 0
                alias = nothing
                thentype = elsetype = Any
            end
        end
    end
    if thentype === Bottom && elsetype === Bottom
        return Bottom # accidentally proved this call to be dead / throw !
    elseif slot > 0
        if alias !== nothing
            return form_mustalias_conditional(alias, thentype, elsetype)
        end
        @assert vtypes !== nothing
        return Conditional(slot, vtypes[slot].ssadef, thentype, elsetype) # record a Conditional improvement to this slot
    end
    return widenconditional(rt)
end
```
The model takes `length(fargs) == length(argtypes)`, which holds when `fargs` exists. -/
def fromInterconditional (ops : TmeetOps) (n : Nat) (E : CEnv) (L : Lattice) (rt : LElt)
    (slots : Option (List (Option Int))) (argtypes : List LElt) (info : CondInfo)
    (vtypes : List VarState) : CM LElt := do
  if !hasConditional L then return ← widenconditional rt
  let some slots := slots | return ← widenconditional rt
  if ← canPropagateConditional rt argtypes then
    if let .interConditional slot _ _ := rt then
      return ← propagateConditional rt (← jlIndex argtypes slot.toNat)
  let condval := maybeExtractConstBool rt
  let st ← icLoop ops n E L rt info argtypes condval (argtypes.zip slots) 1 {}
  if st.thentype.isBottom && st.elsetype.isBottom then return .ty .bottom
  if st.slot > 0 then
    if let some alias := st.alias then
      return ← formMustaliasConditional n E alias st.thentype st.elsetype
    return ← mkConditional st.slot (← vtGet vtypes st.slot).ssadef st.thentype st.elsetype
  widenconditional rt

/-- `from_intermustalias(𝕃ᵢ, rt, arginfo, vtypes, sv)`, with `slots` as in `fromInterconditional`.

Julia source: Compiler/src/abstractinterpretation.jl:484-499 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function from_intermustalias(𝕃ᵢ::AbstractLattice, rt::InterMustAlias, arginfo::ArgInfo, vtypes::Union{VarTable,Nothing}, sv::AbsIntState)
    fargs = arginfo.fargs
    if fargs !== nothing && 1 ≤ rt.slot ≤ length(fargs)
        arg = ssa_def_slot(fargs[rt.slot], vtypes, sv)
        if isa(arg, SlotNumber)
            @assert vtypes !== nothing
            argtyp = widenslotwrapper(arginfo.argtypes[rt.slot])
            ⊑ = partialorder(𝕃ᵢ)
            if rt.vartyp ⊑ argtyp
                vtyp = vtypes[slot_id(arg)]
                return MustAlias(arg, vtyp.ssadef, rt.vartyp, rt.fldidx, rt.fldtyp)
            end
        end
    end
    return widenmustalias(rt)
end
```
-/
def fromIntermustalias (n : Nat) (E : CEnv) (L : Lattice) (rt : LElt)
    (slots : Option (List (Option Int))) (argtypes : List LElt) (vtypes : List VarState) :
    CM LElt := do
  let .interMustAlias rslot vartyp fldidx fldtyp := rt | jlThrow "MethodError" "from_intermustalias"
  if let some slots := slots then
    if 1 ≤ rslot && rslot ≤ slots.length then
      if let some arg ← jlIndex slots rslot.toNat then
        let argtyp ← widenslotwrapper (← jlIndex argtypes rslot.toNat)
        if ← sqsub n E L vartyp argtyp then
          return ← mkMustAlias arg (← vtGet vtypes arg).ssadef vartyp fldidx fldtyp
  widenmustalias rt

/-! ## Conditions of builtin calls -/

/-- The argument types that `abstract_call_unknown(interp, ft::PartialOpaque, arginfo, ...)` passes
on to the closure's method: the first one is the type of the captured variables. `fargs`, and with
it the slots of the arguments, stays the same.

Julia source: Compiler/src/abstractinterpretation.jl:3246-3274 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function abstract_call_unknown(interp::AbstractInterpreter, @nospecialize(ft),
                               arginfo::ArgInfo, si::StmtInfo, vtypes::Union{VarTable,Nothing},
                               sv::AbsIntState, max_methods::Int)
    if isa(ft, PartialOpaque)
        newargtypes = copy(arginfo.argtypes)
        newargtypes[1] = ft.env
        return abstract_call_opaque_closure(interp,
            ft, ArgInfo(arginfo.fargs, newargtypes), si, vtypes, sv, #=check=#true)
    end
    wft = widenconst_split(ft)
    if hasintersect(wft, Builtin)
        add_remark!(interp, sv, "Could not identify method table for call")
        return Future(CallMeta(Any, Any, Effects(), NoCallInfo()))
    elseif hasintersect(wft, Core.OpaqueClosure)
        uft = unwrap_unionall(wft)
        if isa(uft, DataType)
            return Future(CallMeta(rewrap_unionall(uft.parameters[2], wft), Any, Effects(), NoCallInfo()))
        end
        return Future(CallMeta(Any, Any, Effects(), NoCallInfo()))
    elseif wft !== Union{} && wft <: Core.LazyLibraryCallback && !isconcretetype(wft)
        # An abstract call of `LazyLibrary` on-load callbacks must be opaque to
        # inference so that callback code is collected separately in `collectinvokes!`
        return Future(CallMeta(Any, Any, Effects(), NoCallInfo()))
    end
    # non-constant function, but the number of arguments is known and the `f` is not a builtin or intrinsic
    atype = argtypes_to_type(arginfo.argtypes)
    atype === Bottom && return Future(CallMeta(Union{}, Union{}, EFFECTS_THROWS, NoCallInfo())) # accidentally unreachable
    return abstract_call_gf_by_type(interp, nothing, arginfo, si, atype, vtypes, sv, max_methods)::Future
end
```
-/
def opaqueClosureArgtypes (env : LElt) (argtypes : List LElt) : List LElt := argtypes.set 0 env

/-- `ConditionalTypes` (`Compiler/src/abstractinterpretation.jl:2194-2198`). -/
structure ConditionalTypes where
  thentype : LElt
  elsetype : LElt

/-- `isa_condition(xt, ty, max_union_splitting)`

Julia source: Compiler/src/abstractinterpretation.jl:2212-2229 @ 66a914b83c971861d1ff169732955a965a517586
```julia
@inline function isa_condition(@nospecialize(xt), @nospecialize(ty), max_union_splitting::Int)
    tty_ub, isexact_tty = instanceof_tfunc(ty, true)
    tty = widenconst(xt)
    if isexact_tty && !isa(tty_ub, TypeVar)
        tty_lb = tty_ub # TODO: this would be wrong if !isexact_tty, but instanceof_tfunc doesn't preserve this info
        if !has_free_typevars(tty_lb) && !has_free_typevars(tty_ub)
            thentype = typeintersect(tty, tty_ub)
            if iskindtype(tty_ub) && thentype !== Bottom
                # `typeintersect` may be unable narrow down `Type`-type
                thentype = tty_ub
            end
            valid_as_lattice(thentype, true) || (thentype = Bottom)
            elsetype = typesubtract(tty, tty_lb, max_union_splitting)
            return ConditionalTypes(thentype, elsetype)
        end
    end
    return nothing
end
```
-/
def isaCondition (n : Nat) (E : CEnv) (xt ty : LElt) (maxUnionSplitting : Int) :
    CM (Option ConditionalTypes) := do
  let (ttyUb, isexact, _, _) ← instanceofTfunc n E ty true
  let tty ← widenconst n E xt
  if isexact && !ttyUb.isTypevar then
    if !hasFreeTypevars ttyUb then
      let mut thentype ← typeintersect n E tty ttyUb
      if iskindtype ttyUb && thentype != .bottom then thentype := ttyUb
      if !(← validAsLattice n E thentype true) then thentype := .bottom
      let elsetype ← typesubtract n E tty ttyUb maxUnionSplitting
      return some ⟨.ty thentype, .ty elsetype⟩
  return none

/-- `isa_condition(xt, ty, max_union_splitting, rt)`

Julia source: Compiler/src/abstractinterpretation.jl:2200-2211 @ 66a914b83c971861d1ff169732955a965a517586
```julia
@inline function isa_condition(@nospecialize(xt), @nospecialize(ty), max_union_splitting::Int,
    @nospecialize(rt))
    if isa(rt, Const)
        xt = widenslotwrapper(xt)
        if rt.val === false
            return ConditionalTypes(Bottom, xt)
        elseif rt.val === true
            return ConditionalTypes(xt, Bottom)
        end
    end
    return isa_condition(xt, ty, max_union_splitting)
end
```
-/
def isaConditionRt (n : Nat) (E : CEnv) (xt ty : LElt) (maxUnionSplitting : Int) (rt : LElt) :
    CM (Option ConditionalTypes) := do
  let mut xt := xt
  if rt.isConst then
    xt ← widenslotwrapper xt
    if rt.isConstBool false then return some ⟨.ty .bottom, xt⟩
    if rt.isConstBool true then return some ⟨xt, .ty .bottom⟩
  isaCondition n E xt ty maxUnionSplitting

/-- The singleton case of `egal_condition`: subtract `typeof(c.val)`. -/
def egalSubtract (n : Nat) (E : CEnv) (c : Val) (elsetype : LElt) (maxUnionSplitting : Int) :
    CM LElt := do
  if let .ty t := elsetype then
    if t.isType then
      if ← issingletontype n E (typeOf c) then
        return .ty (← typesubtract n E t (typeOf c) maxUnionSplitting)
  return elsetype

/-- `egal_condition(c, xt, max_union_splitting)`

Julia source: Compiler/src/abstractinterpretation.jl:2244-2251 @ 66a914b83c971861d1ff169732955a965a517586
```julia
@inline function egal_condition(c::Const, @nospecialize(xt), max_union_splitting::Int)
    thentype = c
    elsetype = widenslotwrapper(xt)
    if elsetype isa Type && issingletontype(typeof(c.val)) # can only widen a if it is a singleton
        elsetype = typesubtract(elsetype, typeof(c.val), max_union_splitting)
    end
    return ConditionalTypes(thentype, elsetype)
end
```
-/
def egalCondition (n : Nat) (E : CEnv) (c : Val) (xt : LElt) (maxUnionSplitting : Int) :
    CM ConditionalTypes := do
  let elsetype ← widenslotwrapper xt
  return ⟨.const c, ← egalSubtract n E c elsetype maxUnionSplitting⟩

/-- `egal_condition(c, xt, max_union_splitting, rt)`

Julia source: Compiler/src/abstractinterpretation.jl:2231-2243 @ 66a914b83c971861d1ff169732955a965a517586
```julia
@inline function egal_condition(c::Const, @nospecialize(xt), max_union_splitting::Int,
    @nospecialize(rt))
    thentype = c
    elsetype = widenslotwrapper(xt)
    if rt === Const(false)
        thentype = Bottom
    elseif rt === Const(true)
        elsetype = Bottom
    elseif elsetype isa Type && issingletontype(typeof(c.val)) # can only widen a if it is a singleton
        elsetype = typesubtract(elsetype, typeof(c.val), max_union_splitting)
    end
    return ConditionalTypes(thentype, elsetype)
end
```
-/
def egalConditionRt (n : Nat) (E : CEnv) (c : Val) (xt : LElt) (maxUnionSplitting : Int)
    (rt : LElt) : CM ConditionalTypes := do
  let elsetype ← widenslotwrapper xt
  if rt.isConstBool false then return ⟨.ty .bottom, elsetype⟩
  if rt.isConstBool true then return ⟨.const c, .ty .bottom⟩
  return ⟨.const c, ← egalSubtract n E c elsetype maxUnionSplitting⟩

/-- `rt === Bool || (isa(rt, Const) && isa(rt.val, Bool))` -/
def isBoolResult (rt : LElt) : Bool :=
  match rt with
  | .ty t => t == boolTy
  | .const v => (asBool? v).isSome
  | _ => false

/-- The `isa` branch of `abstract_call_builtin`, for `isa(x::a2, T::a3)` with result `rt`. `a` and
`b` are the slots (with their current definition) that the two arguments stand for.

Julia source: Compiler/src/abstractinterpretation.jl:2312-2345 @ 66a914b83c971861d1ff169732955a965a517586
```julia
                    return Conditional(a, vtyp.ssadef, cndt.thentype, cndt.elsetype)
                end
            end
            if isa(a2, MustAlias)
                if !isa(rt, Const) # skip refinement when the field is known precisely (just optimization)
                    cndt = isa_condition(a2, a3, InferenceParams(interp).max_union_splitting)
                    if cndt !== nothing
                        return form_mustalias_conditional(a2, cndt.thentype, cndt.elsetype)
                    end
                end
            end
            # try splitting type argument, based on value
            if isdispatchelem(widenconst(a2)) && a3 isa Union && !has_free_typevars(a3) && !isa(rt, Const)
                b = ssa_def_slot(fargs[3], vtypes, sv)
                if isa(b, SlotNumber)
                    # !(x isa T) implies !(Type{a2} <: T)
                    # TODO: complete splitting, based on which portions of the Union a3 for which isa_tfunc returns Const(true) or Const(false) instead of Bool
                    elsetype = typesubtract(a3, Type{widenconst(a2)}, InferenceParams(interp).max_union_splitting)
                    @assert vtypes !== nothing
                    vtyp = vtypes[slot_id(b)]
                    return Conditional(b, vtyp.ssadef, a3, elsetype)
                end
            end
        elseif f === (===)
            a = ssa_def_slot(fargs[2], vtypes, sv)
            b = ssa_def_slot(fargs[3], vtypes, sv)
            aty = argtypes[2]
            bty = argtypes[3]
            # if doing a comparison to a singleton, consider returning a `Conditional` instead
            if isa(aty, Const)
                if isa(b, SlotNumber)
                    @assert vtypes !== nothing
                    vtyp = vtypes[slot_id(b)]
                    cndt = egal_condition(aty, bty, InferenceParams(interp).max_union_splitting, rt)
```
-/
def isaCall (n : Nat) (E : CEnv) (rt a2 a3 : LElt) (a b : Option (Int × Int))
    (maxUnionSplitting : Int) : CM LElt := do
  if let some (slot, def_) := a then
    if let some c ← isaConditionRt n E a2 a3 maxUnionSplitting rt then
      return ← mkConditional slot def_ c.thentype c.elsetype
  if a2.isMustAlias && !rt.isConst then
    if let some c ← isaCondition n E a2 a3 maxUnionSplitting then
      return ← formMustaliasConditional n E a2 c.thentype c.elsetype
  if ← isdispatchelem E (← widenconst n E a2) then
    if let .ty u := a3 then
      if u.isUnion && !hasFreeTypevars u && !rt.isConst then
        if let some (slot, def_) := b then
          let elsetype ← typesubtract n E u (← mkTypeEq n E (← widenconst n E a2)) maxUnionSplitting
          return ← mkConditional slot def_ a3 (.ty elsetype)
  return rt

/-- The `===` branch of `abstract_call_builtin`.

Julia source: Compiler/src/abstractinterpretation.jl:2346-2411 @ 66a914b83c971861d1ff169732955a965a517586
```julia
                    return Conditional(b, vtyp.ssadef, cndt.thentype, cndt.elsetype)
                elseif isa(bty, MustAlias) && !isa(rt, Const) # skip refinement when the field is known precisely (just optimization)
                    cndt = egal_condition(aty, bty.fldtyp, InferenceParams(interp).max_union_splitting)
                    return form_mustalias_conditional(bty, cndt.thentype, cndt.elsetype)
                end
            elseif isa(bty, Const)
                if isa(a, SlotNumber)
                    @assert vtypes !== nothing
                    vtyp = vtypes[slot_id(a)]
                    cndt = egal_condition(bty, aty, InferenceParams(interp).max_union_splitting, rt)
                    return Conditional(a, vtyp.ssadef, cndt.thentype, cndt.elsetype)
                elseif isa(aty, MustAlias) && !isa(rt, Const) # skip refinement when the field is known precisely (just optimization)
                    cndt = egal_condition(bty, aty.fldtyp, InferenceParams(interp).max_union_splitting)
                    return form_mustalias_conditional(aty, cndt.thentype, cndt.elsetype)
                end
            end
            # TODO enable multiple constraints propagation here, there are two possible improvements:
            # 1. propagate constraints for both lhs and rhs
            # 2. we can propagate both constraints on aliased fields and slots
            # As for 2, for now, we prioritize constraints on aliased fields, since currently
            # different slots that represent the same object can't share same field constraint,
            # and thus binding `MustAlias` to the other slot is less likely useful
            if !isa(rt, Const) # skip refinement when the field is known precisely (just optimization)
                if isa(bty, MustAlias)
                    thentype = widenslotwrapper(aty)
                    elsetype = bty.fldtyp
                    if thentype ⊏ elsetype
                        return form_mustalias_conditional(bty, thentype, elsetype)
                    end
                elseif isa(aty, MustAlias)
                    thentype = widenslotwrapper(bty)
                    elsetype = aty.fldtyp
                    if thentype ⊏ elsetype
                        return form_mustalias_conditional(aty, thentype, elsetype)
                    end
                end
            end
            # narrow the lattice slightly (noting the dependency on one of the slots), to promote more effective smerge
            if isa(b, SlotNumber)
                thentype = rt === Const(false) ? Bottom : widenslotwrapper(bty)
                elsetype = rt === Const(true)  ? Bottom : widenslotwrapper(bty)
                @assert vtypes !== nothing
                vtyp = vtypes[slot_id(b)]
                return Conditional(b, vtyp.ssadef, thentype, elsetype)
            elseif isa(a, SlotNumber)
                thentype = rt === Const(false) ? Bottom : widenslotwrapper(aty)
                elsetype = rt === Const(true)  ? Bottom : widenslotwrapper(aty)
                @assert vtypes !== nothing
                vtyp = vtypes[slot_id(a)]
                return Conditional(a, vtyp.ssadef, thentype, elsetype)
            end
        elseif f === Core.Intrinsics.not_int
            aty = argtypes[2]
            if isa(aty, Conditional)
                thentype = rt === Const(false) ? Bottom : aty.elsetype
                elsetype = rt === Const(true)  ? Bottom : aty.thentype
                @assert vtypes !== nothing
                vtyp = vtypes[aty.slot]
                return Conditional(aty.slot, vtyp.ssadef, thentype, elsetype)
            end
        elseif f === isdefined
            a = ssa_def_slot(fargs[2], vtypes, sv)
            if isa(a, SlotNumber)
                argtype2 = argtypes[2]
                if isa(argtype2, Union)
                    fld = argtypes[3]
```
-/
def egalCall (n : Nat) (E : CEnv) (L : Lattice) (rt aty bty : LElt) (a b : Option (Int × Int))
    (maxUnionSplitting : Int) : CM LElt := do
  if let .const av := aty then
    if let some (slot, def_) := b then
      let c ← egalConditionRt n E av bty maxUnionSplitting rt
      return ← mkConditional slot def_ c.thentype c.elsetype
    else if let .mustAlias _ _ _ _ fldtyp := bty then
      if !rt.isConst then
        let c ← egalCondition n E av fldtyp maxUnionSplitting
        return ← formMustaliasConditional n E bty c.thentype c.elsetype
  else if let .const bv := bty then
    if let some (slot, def_) := a then
      let c ← egalConditionRt n E bv aty maxUnionSplitting rt
      return ← mkConditional slot def_ c.thentype c.elsetype
    else if let .mustAlias _ _ _ _ fldtyp := aty then
      if !rt.isConst then
        let c ← egalCondition n E bv fldtyp maxUnionSplitting
        return ← formMustaliasConditional n E aty c.thentype c.elsetype
  if !rt.isConst then
    if let .mustAlias _ _ _ _ elsetype := bty then
      let thentype ← widenslotwrapper aty
      if ← sqsubStrict n E L thentype elsetype then
        return ← formMustaliasConditional n E bty thentype elsetype
    else if let .mustAlias _ _ _ _ elsetype := aty then
      let thentype ← widenslotwrapper bty
      if ← sqsubStrict n E L thentype elsetype then
        return ← formMustaliasConditional n E aty thentype elsetype
  let narrow (t : LElt) (slot def_ : Int) : CM LElt := do
    let w ← widenslotwrapper t
    mkConditional slot def_ (if rt.isConstBool false then .ty .bottom else w)
      (if rt.isConstBool true then .ty .bottom else w)
  if let some (slot, def_) := b then return ← narrow bty slot def_
  if let some (slot, def_) := a then return ← narrow aty slot def_
  return rt

/-- The `not_int` branch of `abstract_call_builtin`.

Julia source: Compiler/src/abstractinterpretation.jl:2412-2421 @ 66a914b83c971861d1ff169732955a965a517586
```julia
                    thentype = Bottom
                    elsetype = Bottom
                    for ty in uniontypes(argtype2)
                        cnd = isdefined_tfunc(𝕃ᵢ, ty, fld)
                        if isa(cnd, Const)
                            if cnd.val::Bool
                                thentype = thentype ⊔ ty
                            else
                                elsetype = elsetype ⊔ ty
                            end
```
-/
def notIntCall (rt aty : LElt) (vtypes : List VarState) : CM LElt := do
  if let .conditional slot _ thentype elsetype _ := aty then
    return ← mkConditional slot (← vtGet vtypes slot).ssadef
      (if rt.isConstBool false then .ty .bottom else elsetype)
      (if rt.isConstBool true then .ty .bottom else thentype)
  return rt

/-- `abstract_call_builtin` for `isa`, `===` and `not_int`, after the call of
`builtin_tfunction`, whose result is `rt`. `argtypes` leaves out the type of the function.
`slots` holds `ssa_def_slot` of the same arguments. -/
def builtinConditional (n : Nat) (E : CEnv) (L : Lattice) (f : String) (rt : LElt)
    (argtypes : List LElt) (slots : List (Option Int)) (vtypes : List VarState)
    (maxUnionSplitting : Int) : CM LElt := do
  if !(hasConditional L && isBoolResult rt) then return rt
  let at_ (i : Nat) : CM (Option (Int × Int)) := do
    match ← jlIndex slots i with
    | none => return none
    | some s => return some (s, (← vtGet vtypes s).ssadef)
  if f == "isa" then
    isaCall n E rt (← jlIndex argtypes 1) (← jlIndex argtypes 2) (← at_ 1) (← at_ 2)
      maxUnionSplitting
  else if f == "===" then
    egalCall n E L rt (← jlIndex argtypes 1) (← jlIndex argtypes 2) (← at_ 1) (← at_ 2)
      maxUnionSplitting
  else if f == "not_int" then
    notIntCall rt (← jlIndex argtypes 1) vtypes
  else unmodelled s!"abstract_call_builtin({f})"

/-! ## Using a condition on a branch -/

/-- `typemin(Int)`, the definition of a slot in a block that was not reached. -/
def typeminInt : Int := -9223372036854775808

/-- `conditional_valid(condt, currstate)`

Julia source: Compiler/src/abstractinterpretation.jl:5193-5196 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function conditional_valid(condt::Conditional, currstate::VarTable)
    @assert condt.ssadef != typemin(Int)
    return currstate[condt.slot].ssadef == condt.ssadef
end
```
-/
def conditionalValid (condt : LElt) (currstate : List VarState) : CM Bool := do
  let .conditional slot ssadef _ _ _ := condt | jlThrow "MethodError" "conditional_valid"
  if ssadef == typeminInt then jlThrow "AssertionError" "condt.ssadef != typemin(Int)"
  return (← vtGet currstate slot).ssadef == ssadef

/-- `widen_stale_slotwrapper(typ, vtypes)`

Julia source: Compiler/src/abstractinterpretation.jl:3413-3421 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function widen_stale_slotwrapper(@nospecialize(typ), vtypes::Union{VarTable,Nothing})
    vtypes === nothing && return typ
    if isa(typ, Conditional)
        conditional_valid(typ, vtypes) || return widenconditional(typ)
    elseif isa(typ, MustAlias)
        vtypes[typ.slot].ssadef == typ.ssadef || return widenmustalias(typ)
    end
    return typ
end
```
-/
def widenStaleSlotwrapper (typ : LElt) (vtypes : Option (List VarState)) : CM LElt := do
  let some vtypes := vtypes | return typ
  match typ with
  | .conditional .. => if ← conditionalValid typ vtypes then return typ else widenconditional typ
  | .mustAlias slot ssadef .. =>
    if (← vtGet vtypes slot).ssadef == ssadef then return typ else widenmustalias typ
  | _ => return typ

/-- `StateRefinement` (`Compiler/src/typelattice.jl`). -/
structure StateRefinement where
  slot : Int
  newtyp : LElt
  undef : Bool

/-- `strefine1!(state, refinement)`

Julia source: Compiler/src/typelattice.jl:842-846 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function strefine1!(state::VarTable, refinement::StateRefinement)
    (; newtyp, undef, slot) = refinement
    state[slot] = VarState(newtyp, state[slot].ssadef, undef)
    return state
end
```
-/
def strefine1 (state : List VarState) (r : StateRefinement) : CM (List VarState) := do
  let old ← vtGet state r.slot
  return state.set (r.slot.toNat - 1) ⟨r.newtyp, old.ssadef, r.undef⟩

/-- `stoverwrite1!(state, change)`, with the slot and the new `VarState` of the `StateUpdate`.

Julia source: Compiler/src/typelattice.jl:833-840 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function stoverwrite1!(state::VarTable, change::StateUpdate)
    # Note: We no longer need to invalidate Conditional/MustAlias in other slots
    # that reference this slot. The ssadef tracking handles this: when a slot is
    # reassigned, its ssadef changes, and any Conditional/MustAlias referencing
    # the old ssadef will be detected as stale by conditional_valid().
    state[slot_id(change.var)] = change.vtype
    return state
end
```
-/
def stoverwrite1 (state : List VarState) (slot : Int) (vtype : VarState) : CM (List VarState) := do
  let _ ← vtGet state slot
  return state.set (slot.toNat - 1) vtype

/-- `conditional_change(𝕃ᵢ, currstate, condt, then_or_else)`; `thenBranch` is
`then_or_else === :then`.

Julia source: Compiler/src/abstractinterpretation.jl:5198-5225 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function conditional_change(𝕃ᵢ::AbstractLattice, currstate::VarTable, condt::Conditional, then_or_else::Symbol)
    vtype = currstate[condt.slot]
    oldtyp = vtype.typ
    newtyp = if then_or_else === :then
        condt.thentype
    elseif then_or_else === :else
        condt.elsetype
    else @assert false end
    if iskindtype(newtyp)
        # this code path corresponds to the special handling for `isa(x, iskindtype)` check
        # implemented within `abstract_call_builtin`
    elseif ⊑(𝕃ᵢ, newtyp, widenmustalias(ignorelimited(oldtyp)))
        # approximate test for `typ ∩ oldtyp` being better than `oldtyp`
        # since we probably formed these types with `typesubstract`,
        # the comparison is likely simple
    elseif condt.isdefined && then_or_else === :then && vtype.undef
        # For `@isdefined slot`, the type may not be a refinement
        # but the `.undef` information still can be
        return StateRefinement(condt.slot, oldtyp, #= undef =# false)
    else
        return nothing
    end
    newtyp = narrow_mustalias(𝕃ᵢ, newtyp, oldtyp) # intersect with mustalias info from `oldtyp`, if possible
    newtyp = narrow_limited_typ(newtyp, oldtyp)   # intersect with "limited" causes from `oldtyp`
    # if this `Conditional` is from `@isdefined condt.slot`, refine its `undef` information
    newundef = condt.isdefined ? (then_or_else === :else) : vtype.undef
    return StateRefinement(condt.slot, newtyp, newundef)
end
```
-/
def conditionalChange (n : Nat) (E : CEnv) (L : Lattice) (currstate : List VarState) (condt : LElt)
    (thenBranch : Bool) : CM (Option StateRefinement) := do
  let .conditional slot _ thentype elsetype isdefined := condt
    | jlThrow "MethodError" "conditional_change"
  let vtype ← vtGet currstate slot
  let oldtyp := vtype.typ
  let newtyp := if thenBranch then thentype else elsetype
  let kind := match newtyp with | .ty t => iskindtype t | _ => false
  if !kind then
    if !(← sqsub n E L newtyp (← widenmustalias (ignorelimited oldtyp))) then
      if isdefined && thenBranch && vtype.undef then
        return some ⟨slot, oldtyp, false⟩
      return none
  let newtyp ← narrowMustalias n E L newtyp oldtyp
  let newtyp ← narrowLimitedTyp newtyp oldtyp
  return some ⟨slot, newtyp, if isdefined then !thenBranch else vtype.undef⟩

/-- `condition_object_change(currstate, condt, condslot, then_or_else)`

Julia source: Compiler/src/abstractinterpretation.jl:5227-5240 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function condition_object_change(currstate::VarTable, condt::Conditional,
                                 condslot::SlotNumber, then_or_else::Symbol)
    vtype = currstate[slot_id(condslot)]
    if then_or_else === :then
        thentype = condt.thentype
        elsetype = Union{}
    else
        @assert then_or_else === :else
        thentype = Union{}
        elsetype = condt.elsetype
    end
    newcondt = Conditional(condt.slot, condt.ssadef, thentype, elsetype)
    return StateRefinement(slot_id(condslot), newcondt, vtype.undef)
end
```
-/
def conditionObjectChange (currstate : List VarState) (condt : LElt) (condslot : Int)
    (thenBranch : Bool) : CM StateRefinement := do
  let .conditional slot ssadef thentype elsetype _ := condt
    | jlThrow "MethodError" "condition_object_change"
  let vtype ← vtGet currstate condslot
  let newcondt ← mkConditional slot ssadef (if thenBranch then thentype else .ty .bottom)
    (if thenBranch then .ty .bottom else elsetype)
  return ⟨condslot, newcondt, vtype.undef⟩

/-! ## Slot aliases -/

/-- `clear_slot_aliases!(aliases, slot)`

Julia source: Compiler/src/abstractinterpretation.jl:5105-5113 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function clear_slot_aliases!(aliases::Vector{Int}, slot::Int)
    for i in 1:length(aliases)
        if aliases[i] == slot
            aliases[i] = 0
        end
    end
    aliases[slot] = 0
    return aliases
end
```
-/
def clearSlotAliases (aliases : List Nat) (slot : Nat) : List Nat :=
  (aliases.map fun a => if a == slot then 0 else a).set (slot - 1) 0

/-- `intersect_alias_tables!(dest, src)`, returning the new table and `changed`.

Julia source: Compiler/src/abstractinterpretation.jl:4668-4677 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function intersect_alias_tables!(dest::Vector{Int}, src::Vector{Int})
    changed = false
    for i in 1:length(dest)
        if dest[i] != 0 && dest[i] != src[i]
            dest[i] = 0
            changed = true
        end
    end
    return changed
end
```
-/
def intersectAliasTables (dest src : List Nat) : List Nat × Bool :=
  let r := List.zipWith (fun d s => if d != 0 && d != s then 0 else d) dest src
  (r, List.any (dest.zip src) fun (d, s) => d != 0 && d != s)

/-- An operand, as far as the slot code looks at it. -/
inductive SlotExpr where
  | ssa (id : Nat)
  | slot (id : Nat)
  | arg (n : Nat)
  | other
  deriving Repr, Inhabited, BEq, DecidableEq

/-- A statement: a bare operand, `slot = rhs`, a `NewvarNode`, or anything else. -/
inductive SlotStmt where
  | val (e : SlotExpr)
  | assign (lhs : Nat) (rhs : SlotExpr)
  | newvar (slot : Nat)
  | other
  deriving Repr, Inhabited, BEq, DecidableEq

/-- `while isa(rhs, SSAValue); readpc = rhs.id; rhs = code[readpc]; end`. The result is the last
`readpc` and the slot that `rhs` ends at. `fuel` bounds the length of the chain. -/
def chaseSSA (code : List SlotStmt) : Nat → SlotExpr → Nat → CM (Nat × Option Nat)
  | 0, .ssa _, _ => outOfBudget
  | fuel + 1, .ssa id, _ => do
    match ← jlIndex code id with
    | .val e => chaseSSA code fuel e id
    | _ => return (id, none)
  | _, .slot s, readpc => return (readpc, some s)
  | _, _, readpc => return (readpc, none)

/-- `update_alias_table!(aliases, stmt, code, currstate, bbstart, currpc)`. `defs` are the
`ssadef`s of `currstate`.

Julia source: Compiler/src/abstractinterpretation.jl:5117-5154 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function update_alias_table!(aliases::Vector{Int}, @nospecialize(stmt), code::Vector{Any},
                             currstate::VarTable, bbstart::Int, currpc::Int)
    if isa(stmt, NewvarNode)
        # When a slot is killed, also clear any slots that alias it, since
        # those aliases are now stale (the target has a new undefined value).
        clear_slot_aliases!(aliases, slot_id(stmt.slot))
        return
    end
    lhs = rhs = nothing
    if isexpr(stmt, :(=)) && length(stmt.args) == 2
        lhs = stmt.args[1]
        rhs = stmt.args[2]
    end
    isa(lhs, SlotNumber) || return
    lhs_id = slot_id(lhs)
    # When a slot is reassigned, clear any slots that were aliasing it.
    # They still hold the OLD value of lhs, so the alias lhs_id→... is stale.
    clear_slot_aliases!(aliases, lhs_id)
    rhs === nothing && return
    readpc = currpc
    while isa(rhs, SSAValue)
        readpc = rhs.id
        rhs = code[readpc]
    end
    if isa(rhs, SlotNumber)
        rhs_id = slot_id(rhs)
        if readpc != currpc
            # `lhs` holds the value the slot had when it was read at `readpc`, which is
            # stale if the slot was reassigned in between (e.g. `x, y = y, x`).
            # `ssadef` can only order definitions within the current block,
            # so give up on reads from earlier blocks.
            readpc ≥ bbstart || return
            readpc < currstate[rhs_id].ssadef < currpc && return
        end
        rhs_alias = aliases[rhs_id]
        aliases[lhs_id] = rhs_alias == 0 ? rhs_id : rhs_alias
    end
end
```
-/
def updateAliasTable (aliases : List Nat) (stmt : SlotStmt) (code : List SlotStmt) (defs : List Int)
    (bbstart currpc : Nat) : CM (List Nat) := do
  match stmt with
  | .newvar s => return clearSlotAliases aliases s
  | .assign lhs rhs =>
    let aliases := clearSlotAliases aliases lhs
    let (readpc, src) ← chaseSSA code (code.length + 1) rhs currpc
    let some rhsId := src | return aliases
    if readpc != currpc then
      if readpc < bbstart then return aliases
      let d ← jlIndex defs rhsId
      if (readpc : Int) < d && d < currpc then return aliases
    let rhsAlias ← jlIndex aliases rhsId
    return aliases.set (lhs - 1) (if rhsAlias == 0 then rhsId else rhsAlias)
  | _ => return aliases

/-- `apply_refinement!(𝕃ᵢ, slot, newtyp, currstate, currchanges, slot_aliases)`. `changed` is
`currchanges.var`, if there is a change.

Julia source: Compiler/src/abstractinterpretation.jl:5068-5094 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function apply_refinement!(
        𝕃ᵢ::AbstractLattice, slot::SlotNumber, @nospecialize(newtyp),
        currstate::VarTable, currchanges::Union{Nothing,StateUpdate},
        slot_aliases::Vector{Int}
    )
    if currchanges !== nothing && currchanges.var == slot
        return # type propagation from statement (like assignment) should have the precedence
    end
    slotid = slot_id(slot)
    vtype = currstate[slotid]
    oldtyp = vtype.typ
    ⊏ = strictpartialorder(𝕃ᵢ)
    # a slot holding a `MustAlias` still aliases the field after the refinement,
    # so compare with the field type and keep the alias (cf. `conditional_change`)
    if newtyp ⊏ widenmustalias(ignorelimited(oldtyp))
        refinement = StateRefinement(slotid, narrow_mustalias(𝕃ᵢ, newtyp, oldtyp), vtype.undef)
        strefine1!(currstate, refinement)
        for i in 1:length(currstate)
            slot_aliases[i] == slotid || continue
            alias_vtype = currstate[i]
            if newtyp ⊏ widenmustalias(ignorelimited(alias_vtype.typ))
                alias_newtyp = narrow_mustalias(𝕃ᵢ, newtyp, alias_vtype.typ)
                strefine1!(currstate, StateRefinement(i, alias_newtyp, alias_vtype.undef))
            end
        end
    end
end
```
-/
def applyRefinement (n : Nat) (E : CEnv) (L : Lattice) (slot : Nat) (newtyp : LElt)
    (currstate : List VarState) (changed : Option Nat) (aliases : List Nat) :
    CM (List VarState) := do
  if changed == some slot then return currstate
  let vtype ← vtGet currstate slot
  if !(← sqsubStrict n E L newtyp (← widenmustalias (ignorelimited vtype.typ))) then
    return currstate
  let mut state ← strefine1 currstate ⟨slot, ← narrowMustalias n E L newtyp vtype.typ, vtype.undef⟩
  for i in List.range' 1 currstate.length do
    if (← jlIndex aliases i) == slot then
      let v ← vtGet state i
      if ← sqsubStrict n E L newtyp (← widenmustalias (ignorelimited v.typ)) then
        state ← strefine1 state ⟨i, ← narrowMustalias n E L newtyp v.typ, v.undef⟩
  return state

/-- `propagate_aliased_condition!(𝕃ᵢ, state, condt, then_or_else, slot_aliases)`

Julia source: Compiler/src/abstractinterpretation.jl:5157-5170 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function propagate_aliased_condition!(
        𝕃ᵢ::AbstractLattice, state::VarTable, condt::Conditional, then_or_else::Symbol,
        slot_aliases::Vector{Int}
    )
    condslot = condt.slot
    for i in 1:length(state)
        slot_aliases[i] == condslot || continue
        alias_condt = Conditional(i, state[i].ssadef, condt.thentype, condt.elsetype)
        alias_change = conditional_change(𝕃ᵢ, state, alias_condt, then_or_else)
        if alias_change !== nothing
            strefine1!(state, alias_change)
        end
    end
end
```
-/
def propagateAliasedCondition (n : Nat) (E : CEnv) (L : Lattice) (state : List VarState)
    (condt : LElt) (thenBranch : Bool) (aliases : List Nat) : CM (List VarState) := do
  let .conditional condslot _ thentype elsetype _ := condt
    | jlThrow "MethodError" "propagate_aliased_condition!"
  let mut state := state
  for i in List.range' 1 state.length do
    if ((← jlIndex aliases i : Nat) : Int) == condslot then
      let c ← mkConditional i (← vtGet state i).ssadef thentype elsetype
      if let some r ← conditionalChange n E L state c thenBranch then
        state ← strefine1 state r
  return state

/-! ## The entry state of a block -/

/-- The entry state of a basic block: `frame.bb_states[bb]` and `frame.bb_saw_latestworld[bb]`. -/
structure BBState where
  /-- `BBEntryState`: the variable table and the alias table. -/
  entry : Option (List VarState × List Nat)
  sawLatestworld : Bool

/-- `update_bbstate!(𝕃ᵢ, vartable, slot_aliases, bb, saw_latestworld, frame)`, returning the new
state and whether the block must be analysed again. `pc` is the first statement of `bb`.

Julia source: Compiler/src/abstractinterpretation.jl:4679-4698 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function update_bbstate!(
        𝕃ᵢ::AbstractLattice, vartable::VarTable, slot_aliases::Vector{Int}, bb::Int,
        saw_latestworld::Bool, frame::InferenceState
    )
    frame.bb_saw_latestworld[bb] |= saw_latestworld
    bbstate = frame.bb_states[bb]
    if bbstate === nothing
        # if a basic block hasn't been analyzed yet,
        # we can update its state a bit more aggressively
        frame.bb_states[bb] = BBEntryState(copy(vartable), copy(slot_aliases))
        return true
    else
        pc = first(frame.cfg.blocks[bb].stmts)
        # Minus sign marks this as a "virtual" PC so that it is
        # not confused with a real assignment at this PC.
        changed = stupdate!(𝕃ᵢ, bbstate.vartable, vartable, -pc)
        changed |= intersect_alias_tables!(bbstate.aliases, slot_aliases)
        return changed
    end
end
```
-/
def updateBbstate (n : Nat) (E : CEnv) (tmerge : Lattice → LElt → LElt → CM LElt) (L : Lattice)
    (st : BBState) (vartable : List VarState) (aliases : List Nat) (sawLatestworld : Bool)
    (pc : Nat) : CM (BBState × Bool) := do
  let saw := st.sawLatestworld || sawLatestworld
  match st.entry with
  | none => return (⟨some (vartable, aliases), saw⟩, true)
  | some (vt, al) =>
    let (vt, changed) ← stupdate n E tmerge L vt vartable (-(pc : Int))
    let (al, changedAl) := intersectAliasTables al aliases
    return (⟨some (vt, al), saw⟩, changed || changedAl)

/-! ## Conditions in a return value -/

/-- The fields of `BestguessInfo` that `widenreturn` reads; `changes` is the state at the
return. -/
structure BestguessInfo where
  bestguess : LElt
  nargs : Nat
  slottypes : List LElt
  changes : List VarState

/-- `bool_rt_to_conditional(rt, slot_id, info)`

@@ai:@nospecializeinfer function bool_rt_to_conditional#2@@
-/
def boolRtToConditional1 (n : Nat) (E : CEnv) (L : Lattice) (rt : LElt) (slot : Nat)
    (info : BestguessInfo) : CM LElt := do
  let old ← jlIndex info.slottypes slot
  let new ← widenslotwrapper (← jlIndex info.changes slot).typ
  if old.isVarargElt || new.isVarargElt then return rt
  if ← sqsub n E L new old then
    if !(← sqsub n E L old new) then
      if rt.isConstBool true then return .interConditional slot new (.ty .bottom)
      if rt.isConstBool false then return .interConditional slot (.ty .bottom) new
      if let .ty t := rt then
        if t == boolTy then return .interConditional slot new new
  return rt

/-- The search of `bool_rt_to_conditional(rt, info)` over the slots. -/
def boolRtSearch (n : Nat) (E : CEnv) (L : Lattice) (info : BestguessInfo) :
    List Nat → LElt → CM LElt
  | [], rt => pure rt
  | slot :: rest, rt => do
    let rt ← boolRtToConditional1 n E L rt slot info
    if rt.isInterConditional then return rt
    boolRtSearch n E L info rest rt

/-- `bool_rt_to_conditional(rt, info)`

@@ai:@nospecializeinfer function bool_rt_to_conditional#1@@
-/
def boolRtToConditional (n : Nat) (E : CEnv) (L : Lattice) (rt : LElt) (info : BestguessInfo) :
    CM LElt := do
  if let .interConditional slot _ _ := info.bestguess then
    return ← boolRtToConditional1 n E L rt slot.toNat info
  boolRtSearch n E L info (List.range' 1 info.nargs) rt

/-- `widenreturn(𝕃ᵢ, rt, info)` for the lattice of a `NativeInterpreter`. `L` is
`typeinf_lattice(info.interp)`.

@@ai:@nospecializeinfer function widenreturn(𝕃ᵢ::MustAliasesLattice ;; @nospecializeinfer function widenreturn(𝕃ᵢ::ConditionalsLattice@@
The layers below return a `PartialTask`, `PartialOpaque` and `Const` as they are and widen the
rest. A `PartialStruct` is not modelled. -/
def widenreturnNative (n : Nat) (E : CEnv) (rt : LElt) (info : BestguessInfo) : CM LElt := do
  let L := typeinfLattice
  -- MustAliasesLattice
  let mut rt := rt
  if let .mustAlias slot ssadef .. := rt then
    if 1 ≤ slot && slot ≤ info.nargs && ssadef == 0 then rt ← interMustAliasOf rt
    else rt ← widenmustalias rt
  if rt.isInterMustAlias then return rt
  -- ConditionalsLattice
  let Lc : Lattice := .conditionals simpleInferenceLattice
  let bgBool := match info.bestguess with | .ty t => t == boolTy | _ => false
  if !(← sqsub n E ipoLattice info.bestguess (.ty boolTy)) || bgBool then
    rt ← widenconditional rt
  else
    if let .conditional slot _ thentype elsetype _ := rt then
      if 1 ≤ slot && slot ≤ info.nargs then
        let oldId ← widenconditional (← jlIndex info.slottypes slot.toNat)
        let noNew (t : LElt) : CM Bool := do
          if !(← sqsub n E Lc t oldId) then return true
          sqsub n E Lc oldId t
        if ← noNew thentype then
          if ← noNew elsetype then rt ← widenconditional rt
      else rt ← widenconditional rt
    if let .conditional slot ssadef thentype elsetype _ := rt then
      if ssadef == 0 then rt := .interConditional slot thentype elsetype
      else if ← isLatticeBool n E Lc rt then rt ← boolRtToConditional n E L rt info
    else if ← isLatticeBool n E Lc rt then rt ← boolRtToConditional n E L rt info
  if rt.isInterConditional then return rt
  match rt with
  | .partialStruct .. => unmodelled "widenreturn of a PartialStruct"
  | .partialTask .. | .partialOpaque .. | .const .. => return rt
  | _ => LElt.ty <$> widenconstSplit n E rt

/-! ## The slot that an SSA value stands for -/

/-- What `slot_ssadef_before` and `foreach_slot_source` read of an `InferenceState`. -/
structure SlotView where
  code : List SlotStmt
  /-- `sv.ssavalue_uses`, per statement. -/
  uses : List (List Nat)
  /-- First statement, last statement and the `ssadef`s at entry (`none` if not reached) of each
  block. -/
  blocks : List (Nat × Nat × Option (List Int))
  /-- `sv.currpc` -/
  currpc : Nat

/-- `slot_def_id(e)`

Julia source: Compiler/src/utilities.jl:345-353 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function slot_def_id(@nospecialize e)
    if isexpr(e, :(=))
        lhs = e.args[1]
        isa(lhs, SlotNumber) && return slot_id(lhs)
    elseif isa(e, NewvarNode)
        return slot_id(e.slot)
    end
    return 0
end
```
-/
def slotDefId : SlotStmt → Nat
  | .assign s _ => s
  | .newvar s => s
  | _ => 0

/-- `sv.slot_defs[slot]`: the statements that define `slot`, in order.

Julia source: Compiler/src/utilities.jl:324-343 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function find_slot_defs(body::Vector{Any}, nslots::Int)
    offsets = zeros(Int, nslots + 1)
    for e in body
        id = slot_def_id(e)
        id == 0 || (offsets[id + 1] += 1)
    end
    offsets[1] = 1
    for i = 1:nslots
        offsets[i + 1] += offsets[i]
    end
    data = Vector{Int}(undef, offsets[nslots + 1] - 1)
    cursors = offsets[1:nslots]
    for line = 1:length(body)
        id = slot_def_id(body[line])
        id == 0 && continue
        data[cursors[id]] = line
        cursors[id] += 1
    end
    return SSAUses(offsets, data)
end
```
-/
def slotDefs (code : List SlotStmt) (slot : Nat) : List Nat :=
  (code.zipIdx 1).filterMap fun (s, i) => if slotDefId s == slot then some i else none

/-- `slot_ssadef_before(sv, slot, pc)`

Julia source: Compiler/src/abstractinterpretation.jl:1682-1692 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function slot_ssadef_before(sv::InferenceState, slot::SlotNumber, pc::Int)
    bb = block_for_inst(sv.cfg, pc)
    entry = sv.bb_states[bb]
    entry === nothing && return typemin(Int)
    defs = sv.slot_defs[slot_id(slot)]
    i = searchsortedlast(defs.data, pc - 1, defs.start, defs.stop, Forward)
    if i ≥ defs.start && defs.data[i] ≥ first(sv.cfg.blocks[bb].stmts)
        return defs.data[i]
    end
    return entry.vartable[slot_id(slot)].ssadef
end
```
The binary search is modelled by its specification: the last definition at or before `pc - 1`. -/
def slotSsadefBefore (sv : SlotView) (slot pc : Nat) : CM Int := do
  let some (first, _, entry) := sv.blocks.find? (fun b => b.1 ≤ pc && pc ≤ b.2.1)
    | jlThrow "BoundsError" "block_for_inst"
  let some entry := entry | return typeminInt
  if let some d := ((slotDefs sv.code slot).filter (· ≤ pc - 1)).getLast? then
    if first ≤ d then return d
  jlIndex entry slot

/-- `while isa(code[init], SSAValue)` -/
def chaseInit (code : List SlotStmt) : Nat → Nat → CM Nat
  | 0, _ => outOfBudget
  | fuel + 1, init => do
    match ← jlIndex code init with
    | .val (.ssa id) => chaseInit code fuel id
    | _ => return init

/-- `foreach_slot_source(f, arg, sv)`, as the list of the calls `f(slot, def)`; `none` is the
`nothing` of `def`. The callers stop at the first result that is not `nothing`.

Julia source: Compiler/src/abstractinterpretation.jl:1628-1655 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function foreach_slot_source(f::F, @nospecialize(arg), sv::InferenceState) where {F}
    isa(arg, Argument) && (arg = SlotNumber(arg.n))
    isa(arg, SlotNumber) && return f(arg, nothing)
    isa(arg, SSAValue) || return nothing
    code = sv.src.code
    init = arg.id
    while isa(code[init], SSAValue)
        init = (code[init]::SSAValue).id
    end
    src = code[init]
    isa(src, Argument) && (src = SlotNumber(src.n))
    if isa(src, SlotNumber) # %init = x
        r = f(src, slot_ssadef_before(sv, src, init))
        r === nothing || return r
    end
    def = SSAValue(init)
    for i in sv.ssavalue_uses[init] # x = %init
        e = code[i]
        if isexpr(e, :(=)) && e.args[2] === def
            lhs = e.args[1]
            if isa(lhs, SlotNumber)
                r = f(lhs, i)
                r === nothing || return r
            end
        end
    end
    return nothing
end
```
-/
def slotSources (sv : SlotView) (arg : SlotExpr) : CM (List (Nat × Option Int)) := do
  match arg with
  | .arg s | .slot s => return [(s, none)]
  | .other => return []
  | .ssa id =>
    let init ← chaseInit sv.code (sv.code.length + 1) id
    let direct ← match ← jlIndex sv.code init with
      | .val (.slot s) | .val (.arg s) => do pure [(s, some (← slotSsadefBefore sv s init))]
      | _ => pure []
    let assigned ← (← jlIndex sv.uses init).filterMapM fun i => do
      match ← jlIndex sv.code i with
      | .assign lhs (.ssa d) => return if d == init then some (lhs, some (i : Int)) else none
      | _ => return none
    return direct ++ assigned

/-- `slot_has_def(slot, def, vtypes, sv)`; `defs` are the `ssadef`s of `vtypes`.

Julia source: Compiler/src/abstractinterpretation.jl:1658-1666 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function slot_has_def(slot::SlotNumber, def::Union{Int,Nothing}, vtypes::Union{VarTable,Nothing},
                      sv::InferenceState)
    def === nothing && return true
    def == typemin(Int) && return false
    if vtypes === nothing
        return slot_ssadef_before(sv, slot, sv.currpc) == def
    end
    return vtypes[slot_id(slot)].ssadef == def
end
```
-/
def slotHasDef (slot : Nat) (def_ : Option Int) (defs : Option (List Int)) (sv : SlotView) :
    CM Bool := do
  let some d := def_ | return true
  if d == typeminInt then return false
  match defs with
  | none => return (← slotSsadefBefore sv slot sv.currpc) == d
  | some defs => return (← jlIndex defs slot) == d

/-- `holds_slot_value(arg, slot, ssadef, sv)`

Julia source: Compiler/src/abstractinterpretation.jl:1668-1673 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Whether `arg` holds the value of slot `slot` from its current definition `ssadef`.
holds_slot_value(@nospecialize(arg), slot::Int, ssadef::Int, sv::InferenceState) =
    foreach_slot_source(arg, sv) do s::SlotNumber, def::Union{Int,Nothing}
        slot_id(s) == slot && (def === nothing || def == ssadef) ? true : nothing
    end === true
holds_slot_value(@nospecialize(arg), ::Int, ::Int, ::IRInterpretationState) = false
```
-/
def holdsSlotValue (arg : SlotExpr) (slot : Nat) (ssadef : Int) (sv : SlotView) : CM Bool := do
  return (← slotSources sv arg).any fun (s, d) => s == slot && (d == none || d == some ssadef)

/-- The first source that still has its definition. -/
def firstCurrent (defs : Option (List Int)) (sv : SlotView) :
    List (Nat × Option Int) → CM (Option Nat)
  | [] => pure none
  | (s, d) :: rest => do
    if ← slotHasDef s d defs sv then return some s
    firstCurrent defs sv rest

/-- `ssa_def_slot(arg, vtypes, sv)`

Julia source: Compiler/src/abstractinterpretation.jl:1675-1679 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# A slot whose current value `arg` holds, to attach a `Conditional` or `MustAlias` to.
ssa_def_slot(@nospecialize(arg), vtypes::Union{VarTable,Nothing}, sv::InferenceState) =
    foreach_slot_source(arg, sv) do s::SlotNumber, def::Union{Int,Nothing}
        slot_has_def(s, def, vtypes, sv) ? s : nothing
    end
```
-/
def ssaDefSlot (arg : SlotExpr) (defs : Option (List Int)) (sv : SlotView) : CM (Option Nat) := do
  firstCurrent defs sv (← slotSources sv arg)

/-- `find_constrained_arg(cnd, fargs, sv)` for a `Conditional` on `slot` at `ssadef`.

Julia source: Compiler/src/abstractinterpretation.jl:1277-1282 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function find_constrained_arg(cnd::Conditional, fargs::Vector{Any}, sv::InferenceState)
    for i in 1:length(fargs)
        holds_slot_value(fargs[i], cnd.slot, cnd.ssadef, sv) && return i
    end
    return nothing
end
```
-/
def findConstrainedArg (slot : Nat) (ssadef : Int) (sv : SlotView) :
    List SlotExpr → Nat → CM (Option Nat)
  | [], _ => pure none
  | a :: rest, i => do
    if ← holdsSlotValue a slot ssadef sv then return some i
    findConstrainedArg slot ssadef sv rest (i + 1)

/-! ## Recursion checks and const-prop decisions -/

/-- A frame on the inference stack, as far as the recursion checks read it: `frame_instance`, its
`def`, `method_for_inference_limit_heuristics` and `is_constproped`. -/
structure FrameView where
  mi : ObjId
  method : ObjId
  token : Option ObjId := none
  constproped : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- `matches_sv(parent, sv)`

Julia source: Compiler/src/abstractinterpretation.jl:871-875 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function matches_sv(parent::AbsIntState, sv::AbsIntState)
    # limit only if user token match
    return (frame_instance(parent).def === frame_instance(sv).def &&
            method_for_inference_limit_heuristics(sv) === method_for_inference_limit_heuristics(parent))
end
```
-/
def matchesSv (parent sv : FrameView) : Bool :=
  parent.method == sv.method && sv.token == parent.token

/-- `is_constprop_edge_recursed(edge, caller)`; `stack` is `AbsIntStackUnwind(caller)`.

Julia source: Compiler/src/abstractinterpretation.jl:877-881 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_constprop_edge_recursed(edge::MethodInstance, caller::AbsIntState)
    return any(AbsIntStackUnwind(caller)) do sv::AbsIntState
        return edge === frame_instance(sv) && is_constproped(sv)
    end
end
```
-/
def isConstpropEdgeRecursed (edge : ObjId) (stack : List FrameView) : Bool :=
  stack.any fun sv => edge == sv.mi && sv.constproped

/-- `is_constprop_method_recursed(method, caller)`

Julia source: Compiler/src/abstractinterpretation.jl:883-887 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_constprop_method_recursed(method::Method, caller::AbsIntState)
    return any(AbsIntStackUnwind(caller)) do sv::AbsIntState
        return method === frame_instance(sv).def && is_constproped(sv)
    end
end
```
-/
def isConstpropMethodRecursed (method : ObjId) (stack : List FrameView) : Bool :=
  stack.any fun sv => method == sv.method && sv.constproped

/-- `is_constprop_recursed(result, mi, sv)`

Julia source: Compiler/src/abstractinterpretation.jl:1159-1170 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_constprop_recursed(result::MethodCallResult, mi::MethodInstance, sv::AbsIntState)
    result.edgecycle || return false
    if result.edgelimited
        return is_constprop_method_recursed(mi.def::Method, sv)
    else
        # if the type complexity limiting didn't decide to limit the call signature (as
        # indicated by `result.edgelimited === false`), we can relax the cycle detection
        # by comparing `MethodInstance`s and allow inference to propagate different
        # constant elements if the recursion is finite over the lattice
        return is_constprop_edge_recursed(mi, sv)
    end
end
```
-/
def isConstpropRecursed (edgecycle edgelimited : Bool) (mi method : ObjId)
    (stack : List FrameView) : Bool :=
  edgecycle && (if edgelimited then isConstpropMethodRecursed method stack
    else isConstpropEdgeRecursed mi stack)

/-- `const_prop_rettype_heuristic(interp, result, si, sv, force)`. `unused` is
`call_result_unused(si)`, `nothrow` is `is_nothrow(result.effects)`.

Julia source: Compiler/src/abstractinterpretation.jl:1208-1247 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function const_prop_rettype_heuristic(interp::AbstractInterpreter, result::MethodCallResult,
                                      si::StmtInfo, sv::AbsIntState, force::Bool)
    rt = result.rt
    if rt isa LimitedAccuracy
        # optimizations like inlining are disabled for limited frames,
        # thus there won't be much benefit in constant-prop' here
        # N.B. don't allow forced constprop' for safety (xref #52763)
        add_remark!(interp, sv, "[constprop] Disabled by rettype heuristic (limited accuracy)")
        return false
    elseif force
        return true
    elseif call_result_unused(si) && result.edgecycle
        add_remark!(interp, sv, "[constprop] Disabled by rettype heuristic (edgecycle with unused result)")
        return false
    end
    # check if this return type is improvable (i.e. whether it's possible that with more
    # information, we might get a more precise type)
    if isa(rt, Type)
        # could always be improved to `Const`, `PartialStruct` or just a more precise type,
        # unless we're already at `Bottom`
        if rt === Bottom
            add_remark!(interp, sv, "[constprop] Disabled by rettype heuristic (erroneous result)")
            return false
        end
        return true
    elseif isa(rt, PartialStruct) || isa(rt, InterConditional) || isa(rt, InterMustAlias)
        # could be improved to `Const` or a more precise wrapper
        return true
    elseif isa(rt, Const)
        if is_nothrow(result.effects)
            add_remark!(interp, sv, "[constprop] Disabled by rettype heuristic (nothrow const)")
            return false
        end
        # Could still be improved to Bottom (or at least could see the effects improved)
        return true
    else
        add_remark!(interp, sv, "[constprop] Disabled by rettype heuristic (unimprovable result)")
        return false
    end
end
```
-/
def constPropRettypeHeuristic (rt : LElt) (edgecycle unused nothrow force : Bool) : Bool :=
  if rt.isLimited then false
  else if force then true
  else if unused && edgecycle then false
  else match rt with
    | .ty t => t.isType && t != .bottom
    | .partialStruct .. | .interConditional .. | .interMustAlias .. => true
    | .const _ => !nothrow
    | _ => false

/-- `collect_limitations!(typ, sv)`, returning the type and the new `sv.pclimitations`.

Julia source: Compiler/src/abstractinterpretation.jl:476-482 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function collect_limitations!(@nospecialize(typ), sv::InferenceState)
    if isa(typ, LimitedAccuracy)
        union!(sv.pclimitations, typ.causes)
        return typ.typ
    end
    return typ
end
```
-/
def collectLimitations (typ : LElt) (pclimitations : List ObjId) : LElt × List ObjId :=
  match typ with
  | .limitedAccuracy t cs _ => (t, idsetUnion pclimitations cs)
  | _ => (typ, pclimitations)

end JuliaLean.Compiler
