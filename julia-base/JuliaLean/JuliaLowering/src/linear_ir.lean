/-!
Source-mirrored model of `JuliaLowering/src/linear_ir.jl` at
66a914b83c971861d1ff169732955a965a517586: the last lowering pass, which turns the tree of one
lambda into a flat list of statements with gotos and exception handler instructions.

Modelling choices:

* `Ex` is a syntax tree: a head and its children, as `SyntaxTree` is. The input heads are the ones
  that `Core` code with control flow and exceptions uses. Julia's `:value` nodes are `int` and
  `bool`. Source locations are left out.
* A binding is its number, as in Julia. `St.bindings` holds the `BindingInfo` fields this pass
  reads. New bindings and new labels get the same numbers as in Julia.
* A label is its number. Julia's label nodes compare by that number too.
* `St.code` has the newest statement first. The other stacks keep the order of Julia, except the
  stacks of finally handlers and break labels, which have the innermost entry first.
* `compile` calls itself on trees it builds (`&&`, `||`), so it takes fuel. Running out is
  `LErr.fuel`, a model failure and never a Julia outcome.
* A `LoweringError` is one constructor of `LErr` for each message. `LErr.internal` stands for a
  failed `@jl_assert` and for a missing key.

Left out: return types (`rettype`), methods, opaque closures and nested lambdas, global and
constant assignments, `latestworld`, `meta` and the other annotation forms, static parameters,
dynamic scopes of `tryfinally`, and `Slot` metadata. An unknown head gives `LErr.unsupported`.
Two or more reassigned arguments are also left out, because Julia copies them in `Dict` order.
-/

namespace JuliaLean.JuliaLowering.linear_ir

/-- The name of a `:symboliclabel`. `cont n` is `"n#cont"`, the target of `continue n`. -/
inductive Lab where
  | loopExit | loopCont
  | name (n : Nat)
  | cont (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The functions that appear by name: `Core` and `Base` functions that desugaring inserts, and
the functions of the test programs. The pass does not look at them. -/
inductive Fn where
  | egal | getfield | notInt | iterate | rethrow | colon
  /-- Log a value and return it. -/
  | lg
  /-- Log a value, then throw it or return it. -/
  | mt
  /-- Log a value and return a `Bool`. -/
  | cd
  /-- Log the exception stack. -/
  | cx
  /-- Throw a value. -/
  | thr
  /-- Any other global. The programs never use it. -/
  | other
  deriving DecidableEq, Repr, Inhabited

/-- Heads of syntax tree nodes, with the payload of leaves. -/
inductive K where
  -- Leaves of the input
  | bindingid (id : Nat) | int (n : Int) | bool (b : Bool) | nothing
  | top (f : Fn) | core (f : Fn) | theException | placeholder | tombstone
  | symboliclabel (l : Lab) | symbolicgoto (l : Lab)
  -- Inner nodes of the input
  | call | assign | block | symbolicblock (l : Lab) | brk (l : Lab) | ret | removable
  | and | or | ite | trycatchelse | tryfinally | while_ | doWhile | isdefined | newvar
  -- Statements and leaves of the output
  | label (id : Nat) | goto | gotoifnot | enter | leave | popException
  | ssavalue (i : Nat) | slot (i : Nat) | globalref (f : Fn)
  deriving DecidableEq, Repr, Inhabited

/-- A syntax tree node. -/
inductive Ex where
  | mk (k : K) (cs : List Ex)
  deriving Repr, Inhabited

namespace Ex
def head : Ex → K | mk k _ => k
def children : Ex → List Ex | mk _ cs => cs
end Ex

/-- A leaf. -/
abbrev leaf (k : K) : Ex := .mk k []
abbrev bid (id : Nat) : Ex := leaf (.bindingid id)
abbrev lbl (id : Nat) : Ex := leaf (.label id)

/-- `kind` of a binding. Global bindings carry the function they name. -/
inductive BKind where
  | localVar | argument | global (f : Fn)
  deriving DecidableEq, Repr, Inhabited

/-- The fields of `BindingInfo` (`JuliaLowering/src/bindings.jl`) that this pass reads. -/
structure BInfo where
  kind : BKind := .localVar
  isSsa : Bool := false
  isAlwaysDefined : Bool := false
  isAssigned : Bool := false
  isAssignedOnce : Bool := false
  isCaptured : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Failures: the `LoweringError`s of this pass, and model failures. -/
inductive LErr where
  | jumpIntoCatch | jumpIntoTry | breakOutside | continueOutside | continueLabel | breakLabel
  | plainBreak | continueAnonymous | breakValue | duplicateLabel | misplacedLabel
  | gotoSymbolicBlock | gotoUndefined | placeholderValue
  | internal | unsupported | fuel
  deriving DecidableEq, Repr, Inhabited

/-- Target of a jump, with the open `try` and `catch` blocks around it.

Julia source: JuliaLowering/src/linear_ir.jl:23-30 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Target to jump to, including info on try handler nesting and catch block
# nesting
struct JumpTarget
    label::SyntaxTree
    handler_token_stack::Vector{SyntaxTree}
    catch_token_stack::Vector{SyntaxTree}
    result_var::Union{SyntaxTree, Nothing}  # for symbolicblock valued breaks
end
```
Julia source: JuliaLowering/src/linear_ir.jl:32-34 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function JumpTarget(label::SyntaxTree, ctx, result_var=nothing)
    JumpTarget(label, copy(ctx.handler_token_stack), copy(ctx.catch_token_stack), result_var)
end
```
-/
structure JumpTarget where
  label : Nat
  handlerTokenStack : List Nat
  catchTokenStack : List Nat
  resultVar : Option Nat := none
  deriving Repr, Inhabited

/-- A `@goto`, whose statements `compile_body` fills in. `index` is 0-based here.

Julia source: JuliaLowering/src/linear_ir.jl:36-41 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct JumpOrigin
    goto::SyntaxTree
    index::Int
    handler_token_stack::Vector{SyntaxTree}
    catch_token_stack::Vector{SyntaxTree}
end
```
Julia source: JuliaLowering/src/linear_ir.jl:43-45 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function JumpOrigin(goto::SyntaxTree, index, ctx)
    JumpOrigin(goto, index, copy(ctx.handler_token_stack), copy(ctx.catch_token_stack))
end
```
-/
structure JumpOrigin where
  goto : Lab
  index : Nat
  handlerTokenStack : List Nat
  catchTokenStack : List Nat
  deriving Repr, Inhabited

/-- One entry of `exit_actions`: `(:return, value)` or `(:break, ex)`. The `break` never has a
value, so its label is enough. -/
inductive ExitAction where
  | ret (value : Ex)
  | brk (l : Lab)
  deriving Repr, Inhabited

/-- An open `try` block that has a `finally`.

Julia source: JuliaLowering/src/linear_ir.jl:47-51 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct FinallyHandler
    tagvar::SyntaxTree
    target::JumpTarget
    exit_actions::Vector{Tuple{Symbol,Union{Nothing,SyntaxTree}}}
end
```
Julia source: JuliaLowering/src/linear_ir.jl:53-56 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function FinallyHandler(tagvar::SyntaxTree, target::JumpTarget)
    FinallyHandler(tagvar, target,
        Vector{Tuple{Symbol, Union{Nothing,SyntaxTree}}}())
end
```
-/
structure FinallyHandler where
  tagvar : Nat
  target : JumpTarget
  exitActions : List ExitAction
  deriving Repr, Inhabited

/-- The mutable context of the pass.

Julia source: JuliaLowering/src/linear_ir.jl:58-82 @ 66a914b83c971861d1ff169732955a965a517586
```julia
"""
Context for creating linear IR.

One of these is created per lambda expression to flatten the body down to
a sequence of statements (linear IR), which eventually becomes one CodeInfo.
"""
mutable struct LinearIRContext <: AbstractLoweringContext
    const code::Vector{SyntaxTree}
    const bindings::Bindings
    const next_label_id::Base.RefValue{Int}
    const is_toplevel_thunk::Bool
    const lambda_bindings::LambdaBindings
    const argmap::Dict{IdTag, IdTag}
    const rettype_ssa::Base.RefValue{Union{Nothing,SyntaxTree}}
    const break_targets::Dict{NameKey, JumpTarget}
    const break_label_stack::Vector{NameKey}  # tracks nesting order of symbolicblock labels
    const handler_token_stack::Vector{SyntaxTree}
    const catch_token_stack::Vector{SyntaxTree}
    const finally_handlers::Vector{FinallyHandler}
    const symbolic_jump_targets::Dict{NameKey,JumpTarget}
    const symbolic_jump_origins::Vector{JumpOrigin}
    const symbolic_block_labels::Set{NameKey}  # labels that are symbolic blocks (not allowed as @goto targets)
    const meta::Dict{Symbol, Any}
    const mod::Module
end
```
`locals` are the slots of the lambda other than its arguments, in the order of their numbers. -/
structure St where
  code : List Ex := []
  bindings : List BInfo := []
  nextLabelId : Nat := 0
  locals : List Nat := []
  argmap : List (Nat × Nat) := []
  breakTargets : List (Lab × JumpTarget) := []
  breakLabelStack : List Lab := []
  handlerTokenStack : List Nat := []
  catchTokenStack : List Nat := []
  finallyHandlers : List FinallyHandler := []
  symbolicJumpTargets : List (Lab × JumpTarget) := []
  symbolicJumpOrigins : List JumpOrigin := []
  symbolicBlockLabels : List Lab := []
  deriving Repr, Inhabited

/-- The pass can fail and changes the context. -/
abbrev M := StateT St (Except LErr)

/-- `get_binding(ctx, id)` -/
def getBinding (id : Nat) : M BInfo := do
  match (← get).bindings[id - 1]? with
  | some b => pure b
  | none => throw .internal

/-- `ssavar(ctx, ex)`: a new binding for an SSA value. -/
def ssavar : M Nat := do
  let s ← get
  set { s with bindings := s.bindings ++ [({ isSsa := true, isAlwaysDefined := true } : BInfo)] }
  pure (s.bindings.length + 1)

/-- `new_local_binding(ctx, ex, "")`: a new slot. -/
def newLocalBinding : M Nat := do
  let s ← get
  let id := s.bindings.length + 1
  set { s with bindings := s.bindings ++ [({} : BInfo)], locals := s.locals ++ [id] }
  pure id

/-- `is_ssa(ctx, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:19-21 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_ssa(ctx, ex)
    head(ex) == :bindingid && get_binding(ctx, ex).is_ssa
end
```
-/
def isSsa (ex : Ex) : M Bool := do
  match ex.head with
  | .bindingid id => return (← getBinding id).isSsa
  | _ => pure false

/-- `is_simple_atom(ctx, ex)` (`JuliaLowering/src/ast.jl`) -/
def isSimpleAtom (ex : Ex) : M Bool := do
  match ex.head with
  | .int _ | .bool _ | .nothing => pure true
  | _ => isSsa ex

/-- `is_valid_ir_argument(ctx, ex)`. No binding has the kind `:slot`, so a binding is valid only
as an SSA value.

Julia source: JuliaLowering/src/linear_ir.jl:5-17 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_valid_ir_argument(ctx, ex)
    k = head(ex)
    if is_simple_atom(ctx, ex) ||
            k in (:inert, :syntaxinert, :top, :core, :quote, :static_eval, :foreignsymbol)
        true
    elseif k == :bindingid
        binfo = get_binding(ctx, ex)
        bk = binfo.kind
        bk === :slot
    else
        false
    end
end
```
-/
def isValidIrArgument (ex : Ex) : M Bool := do
  if ← isSimpleAtom ex then return true
  match ex.head with
  | .top _ | .core _ => pure true
  | _ => pure false

/-- `is_valid_body_ir_argument(ctx, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:104-112 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_valid_body_ir_argument(ctx, ex)
    if is_valid_ir_argument(ctx, ex)
        true
    elseif head(ex) == :bindingid
        get_binding(ctx, ex).is_always_defined
    else
        false
    end
end
```
-/
def isValidBodyIrArgument (ex : Ex) : M Bool := do
  if ← isValidIrArgument ex then return true
  match ex.head with
  | .bindingid id => return (← getBinding id).isAlwaysDefined
  | _ => pure false

/-- `is_simple_arg(ctx, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:114-120 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_simple_arg(ctx, ex)
    k = head(ex)
    return is_simple_atom(ctx, ex) || k == :bindingid || k == :quote ||
        k == :inert || k == :syntaxinert || k == :top ||
        k == :core || k == :globalref || k == :static_eval ||
        k == :foreignsymbol
end
```
-/
def isSimpleArg (ex : Ex) : M Bool := do
  if ← isSimpleAtom ex then return true
  match ex.head with
  | .bindingid _ | .top _ | .core _ => pure true
  | _ => pure false

/-- `is_single_assign_var(ctx, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:122-128 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# flisp note: arguments are always counted as single-assign, so effects on
# arguments within compile_args are thrown out (intentional?)
function is_single_assign_var(ctx::LinearIRContext, ex)
    head(ex) == :bindingid || return false
    binfo = get_binding(ctx, ex)
    return binfo.kind == :argument || binfo.is_assigned_once
end
```
-/
def isSingleAssignVar (ex : Ex) : M Bool := do
  match ex.head with
  | .bindingid id =>
    let b ← getBinding id
    return b.kind == .argument || b.isAssignedOnce
  | _ => pure false

/-- `is_const_read_arg(ctx, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:130-138 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_const_read_arg(ctx, ex)
    k = head(ex)
    # Even if we have side effects, we know that singly-assigned
    # locals cannot be affected by them so we can inline them anyway.
    # TODO from flisp: "We could also allow const globals here"
    return k == :inert || k == :syntaxinert || k == :top ||
        k == :core || k == :static_eval || k == :foreignsymbol ||
        is_simple_atom(ctx, ex) || is_single_assign_var(ctx, ex)
end
```
-/
def isConstReadArg (ex : Ex) : M Bool := do
  match ex.head with
  | .top _ | .core _ => pure true
  | _ => if ← isSimpleAtom ex then return true else isSingleAssignVar ex

/-- `is_valid_ir_rvalue(ctx, lhs, rhs)`

Julia source: JuliaLowering/src/linear_ir.jl:140-147 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_valid_ir_rvalue(ctx, lhs, rhs)
    return is_ssa(ctx, lhs) ||
           is_valid_ir_argument(ctx, rhs) ||
           (head(lhs) == :bindingid &&
            # FIXME: add: invoke ?
            head(rhs) in (:new, :splatnew, :cfunction, :isdefined, :call, :foreigncall,
                          :foreignglobal, :gc_preserve_begin, :new_opaque_closure))
end
```
-/
def isValidIrRvalue (lhs : Nat) (rhs : Ex) : M Bool := do
  if (← getBinding lhs).isSsa then return true
  if ← isValidIrArgument rhs then return true
  match rhs.head with
  | .isdefined | .call => pure true
  | _ => pure false

/-- `emit(ctx, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:171-174 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function emit(ctx::LinearIRContext, ex)
    push!(ctx.code, ex)
    return ex
end
```
-/
def emit (ex : Ex) : M Unit := modify fun s => { s with code := ex :: s.code }

/-- `emit_assign_tmp(ctx, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:176-181 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Emit computation of ex, assigning the result to an ssavar and returning that
function emit_assign_tmp(ctx::LinearIRContext, ex, name="tmp")
    tmp = ssavar(ctx, ex, name)
    emit(ctx, @ast ctx ex [:(=) tmp ex])
    return tmp
end
```
-/
def emitAssignTmp (ex : Ex) : M Ex := do
  let tmp ← ssavar
  emit (.mk .assign [bid tmp, ex])
  pure (bid tmp)

/-- `compile_args(ctx, args)`. `compile` is the recursive call `compile(ctx, arg, true, false)`.

Julia source: JuliaLowering/src/linear_ir.jl:149-169 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# evaluate the arguments of a call, creating temporary locations as needed
function compile_args(ctx, args)
    # First check if all the arguments are simple (and therefore side-effect free).
    # Otherwise, we need to use ssa values for all arguments to ensure proper
    # left-to-right evaluation semantics.
    all_simple = all(a->is_simple_arg(ctx, a), args)
    args_out = SyntaxList()
    for arg in args
        arg_val = compile(ctx, arg, true, false)
        if isnothing(arg_val)
            # arguments that don't return a value, e.g. `f(return)`
            push!(args_out, nothing_(ctx, arg))
        elseif ((all_simple || is_const_read_arg(ctx, arg_val)) &&
                is_valid_body_ir_argument(ctx, arg_val))
            push!(args_out, arg_val)
        else
            push!(args_out, emit_assign_tmp(ctx, arg_val))
        end
    end
    return args_out
end
```
-/
def compileArgs (compile : Ex → M (Option Ex)) (args : List Ex) : M (List Ex) := do
  let allSimple ← args.allM isSimpleArg
  args.mapM fun arg => do
    match ← compile arg with
    | none => pure (leaf .nothing)
    | some argVal =>
      if (allSimple || (← isConstReadArg argVal)) && (← isValidBodyIrArgument argVal) then
        pure argVal
      else emitAssignTmp argVal

/-- `jump_ok` in the next two functions: the innermost destination block is around the source. -/
def jumpOk (src dest : List Nat) : Bool :=
  let n := dest.length
  n == 0 || (n ≤ src.length && dest[n - 1]? == src[n - 1]?)

/-- `compile_pop_exception(ctx, srcref, src_tokens, dest_tokens)`

Julia source: JuliaLowering/src/linear_ir.jl:183-195 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function compile_pop_exception(ctx, srcref, src_tokens, dest_tokens)
    # It's valid to leave the context of src_tokens for the context of
    # dest_tokens when src_tokens is the same or nested within dest_tokens.
    # It's enough to check the token on the top of the dest stack.
    n = length(dest_tokens)
    jump_ok = n == 0 || (n <= length(src_tokens) && syntax_id(dest_tokens[n]) == syntax_id(src_tokens[n]))
    jump_ok || throw(LoweringError(srcref, "attempt to jump into catch block"))
    if n < length(src_tokens)
        @ast ctx srcref [:pop_exception src_tokens[n+1]]
    else
        nothing
    end
end
```
-/
def compilePopException (src dest : List Nat) : M (Option Ex) := do
  unless jumpOk src dest do throw .jumpIntoCatch
  match src.drop dest.length with
  | t :: _ => pure (some (.mk .popException [bid t]))
  | [] => pure none

/-- `compile_leave_handler(ctx, srcref, src_tokens, dest_tokens)`

Julia source: JuliaLowering/src/linear_ir.jl:197-206 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function compile_leave_handler(ctx, srcref, src_tokens, dest_tokens)
    n = length(dest_tokens)
    jump_ok = n == 0 || (n <= length(src_tokens) && syntax_id(dest_tokens[n]) == syntax_id(src_tokens[n]))
    jump_ok || throw(LoweringError(srcref, "attempt to jump into try block"))
    if n < length(src_tokens)
        @ast ctx srcref [:leave reverse(src_tokens[n+1:end])...]
    else
        nothing
    end
end
```
-/
def compileLeaveHandler (src dest : List Nat) : M (Option Ex) := do
  unless jumpOk src dest do throw .jumpIntoTry
  match src.drop dest.length with
  | [] => pure none
  | ts => pure (some (.mk .leave (ts.reverse.map bid)))

/-- `emit_pop_exception(ctx, srcref, dest_tokens)`

Julia source: JuliaLowering/src/linear_ir.jl:208-213 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function emit_pop_exception(ctx::LinearIRContext, srcref, dest_tokens)
    pexc = compile_pop_exception(ctx, srcref, ctx.catch_token_stack, dest_tokens)
    if !isnothing(pexc)
        emit(ctx, pexc)
    end
end
```
-/
def emitPopException (dest : List Nat) : M Unit := do
  if let some e ← compilePopException (← get).catchTokenStack dest then emit e

/-- `emit_leave_handler(ctx, srcref, dest_tokens)`

Julia source: JuliaLowering/src/linear_ir.jl:215-220 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function emit_leave_handler(ctx::LinearIRContext, srcref, dest_tokens)
    ex = compile_leave_handler(ctx, srcref, ctx.handler_token_stack, dest_tokens)
    if !isnothing(ex)
        emit(ctx, ex)
    end
end
```
-/
def emitLeaveHandler (dest : List Nat) : M Unit := do
  if let some e ← compileLeaveHandler (← get).handlerTokenStack dest then emit e

/-- `enter_finally_block(ctx, srcref, on_exit, value)`

Julia source: JuliaLowering/src/linear_ir.jl:222-236 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Enter the current finally block via a jump (on_exit ∈ (:return, :break)).
#
# An integer tag is created to identify the current code path and select the
# on_exit action to be taken at finally handler exit.
function enter_finally_block(ctx, srcref, on_exit, value)
    @jl_assert on_exit ∈ (:break, :return) srcref
    handler = last(ctx.finally_handlers)
    push!(handler.exit_actions, (on_exit, value))
    tag = length(handler.exit_actions)
    emit(ctx, @ast ctx srcref [:(=) handler.tagvar tag::value])
    emit_pop_exception(ctx, srcref, handler.target.catch_token_stack)
    emit_leave_handler(ctx, srcref, handler.target.handler_token_stack[1:end-1])
    emit(ctx, @ast ctx srcref [:goto handler.target.label])
    tag
end
```
-/
def enterFinallyBlock (action : ExitAction) : M Unit := do
  let s ← get
  match s.finallyHandlers with
  | [] => throw .internal
  | h :: hs =>
    let h := { h with exitActions := h.exitActions ++ [action] }
    set { s with finallyHandlers := h :: hs }
    emit (.mk .assign [bid h.tagvar, leaf (.int h.exitActions.length)])
    emitPopException h.target.catchTokenStack
    emitLeaveHandler h.target.handlerTokenStack.dropLast
    emit (.mk .goto [lbl h.target.label])

/-- `_actually_return(ctx, ex)`, for a lambda without a return type.

Julia source: JuliaLowering/src/linear_ir.jl:238-254 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Helper function for emit_return
function _actually_return(ctx, ex)
    # TODO: Handle the implicit return coverage hack for #53354 ?
    if (rett = rettype(ctx); !isnothing(rett))
        ex = compile(ctx, convert_for_type_decl(ctx, rett, ex, rett, true), true, false)
    end
    simple_ret_val = isempty(ctx.catch_token_stack) ?
        # returning lambda directly is needed for @generated
        (is_valid_ir_argument(ctx, ex) || head(ex) == :lambda) :
        is_simple_atom(ctx, ex)
    if !simple_ret_val
        ex = emit_assign_tmp(ctx, ex, "return_tmp")
    end
    emit_pop_exception(ctx, ex, SyntaxList())
    emit(ctx, @ast ctx ex [:return ex])
    return nothing
end
```
-/
def actuallyReturn (ex : Ex) : M Unit := do
  let simple ← if (← get).catchTokenStack.isEmpty then isValidIrArgument ex else isSimpleAtom ex
  let ex ← if simple then pure ex else emitAssignTmp ex
  emitPopException []
  emit (.mk .ret [ex])

/-- `emit_return(ctx, srcref, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:256-284 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function emit_return(ctx, srcref, ex)
    # todo: Mark implicit returns
    if isnothing(ex)
        return
    elseif isempty(ctx.handler_token_stack)
        _actually_return(ctx, ex)
        return
    end
    # TODO: What's this !is_ssa(ctx, ex) here about?
    x = if is_simple_atom(ctx, ex) && !(is_ssa(ctx, ex) && !isempty(ctx.finally_handlers))
        ex
    elseif !isempty(ctx.finally_handlers)
        # todo: Why does flisp lowering create a mutable variable here even
        # though we don't mutate it?
        # tmp = ssavar(ctx, srcref, "returnval_via_finally") # <- can we use this?
        tmp = new_local_binding(ctx, srcref, "")
        emit(ctx, @ast ctx srcref [:(=) tmp ex])
        tmp
    else
        emit_assign_tmp(ctx, ex, "returnval_via_finally")
    end
    if !isempty(ctx.finally_handlers)
        enter_finally_block(ctx, srcref, :return, x)
    else
        emit(ctx, @ast ctx srcref [:leave reverse(ctx.handler_token_stack)...])
        _actually_return(ctx, x)
    end
    return nothing
end
```
-/
def emitReturn : Option Ex → M Unit
  | none => pure ()
  | some ex => do
    let s ← get
    if s.handlerTokenStack.isEmpty then
      actuallyReturn ex
    else
      let x ← if (← isSimpleAtom ex) && !((← isSsa ex) && !s.finallyHandlers.isEmpty) then pure ex
        else if !s.finallyHandlers.isEmpty then do
          let tmp ← newLocalBinding
          emit (.mk .assign [bid tmp, ex])
          pure (bid tmp)
        else emitAssignTmp ex
      if !s.finallyHandlers.isEmpty then
        enterFinallyBlock (.ret x)
      else
        emit (.mk .leave (s.handlerTokenStack.reverse.map bid))
        actuallyReturn x

/-- `emit_simple_assignment(ctx, srcref, lhs, rhs)`, for a local `lhs`.

Julia source: JuliaLowering/src/linear_ir.jl:345-360 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# `op` may be either :(=) (where global assignments are converted to setglobal!)
# or :constdecl.  flisp: emit-assignment-or-setglobal
function emit_simple_assignment(ctx, srcref, lhs, rhs, op=:(=))
    binfo = get_binding(ctx, lhs)
    if binfo.kind == :global
        emit(ctx, @ast ctx srcref [
            :call
            op == :constdecl ? "declare_const"::core : "setglobal!"::core
            binfo.mod::value
            binfo.name::symbol
            rhs
        ])
    else
        emit(ctx, @ast ctx srcref [op lhs rhs])
    end
end
```
-/
def emitSimpleAssignment (lhs : Nat) (rhs : Ex) : M Unit := do
  match (← getBinding lhs).kind with
  | .global _ => throw .unsupported
  | _ => emit (.mk .assign [bid lhs, rhs])

/-- `emit_assignment(ctx, srcref, lhs, rhs)`

Julia source: JuliaLowering/src/linear_ir.jl:362-376 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function emit_assignment(ctx, srcref, lhs, rhs, op=:(=))
    if !isnothing(rhs)
        if is_valid_ir_rvalue(ctx, lhs, rhs)
            emit_simple_assignment(ctx, srcref, lhs, rhs, op)
        else
            r = emit_assign_tmp(ctx, rhs)
            emit_simple_assignment(ctx, srcref, lhs, r, op)
        end
    else
        # in unreachable code (such as after return); still emit the assignment
        # so that the structure of those uses is preserved
        emit_simple_assignment(ctx, srcref, lhs, nothing_(ctx, srcref), op)
        nothing
    end
end
```
-/
def emitAssignment (lhs : Nat) (rhs : Option Ex) : M Unit := do
  match rhs with
  | some rhs =>
    if ← isValidIrRvalue lhs rhs then emitSimpleAssignment lhs rhs
    else emitSimpleAssignment lhs (← emitAssignTmp rhs)
  | none => emitSimpleAssignment lhs (leaf .nothing)

/-- The name checks of `emit_break` for `loop-exit`: a named block is in the way.
`contains(lbl, '#')` holds for `cont n` only. -/
def namedBlockBefore : List Lab → Bool
  | [] | .loopExit :: _ => false
  | .name _ :: _ => true
  | _ :: ls => namedBlockBefore ls

/-- The checks of `emit_break` for `loop-cont`: an anonymous block is in the way. -/
def anonymousBlockBefore : List Lab → Bool
  | [] | .loopCont :: _ => false
  | .loopExit :: _ => true
  | _ :: ls => anonymousBlockBefore ls

/-- `emit_break(ctx, ex)`. `value` is the second child, if there is one.

Julia source: JuliaLowering/src/linear_ir.jl:290-343 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function emit_break(ctx, ex)
    nk = NameKey(ex[1])
    target = get(ctx.break_targets, nk, nothing)
    if isnothing(target)
        if nk.name == "loop-exit"
            throw(LoweringError(ex, "`break` must be used inside a `while`, `for` loop, or `@label` block"))
        elseif nk.name == "loop-cont"
            throw(LoweringError(ex, "`continue` must be used inside a `while` or `for` loop"))
        elseif endswith(nk.name, "#cont")
            label = nk.name[1:end-5]
            throw(LoweringError(ex, "`continue $label` is not inside a `@label $label` loop"))
        else
            throw(LoweringError(ex, "`break $(nk.name)` is not inside a `@label $(nk.name)` block"))
        end
    end
    # If targeting loop-exit, check for intervening named @label blocks
    if nk.name == "loop-exit"
        for i in lastindex(ctx.break_label_stack):-1:1
            lbl = ctx.break_label_stack[i].name
            lbl == "loop-exit" && break
            if lbl != "loop-cont" && !contains(lbl, '#')
                throw(LoweringError(ex,
                    "plain `break` inside `@label $lbl` block is disallowed; use `break $lbl` to exit the block"))
            end
        end
    end
    # If targeting loop-cont, check for intervening loop-exit (@label block)
    if nk.name == "loop-cont"
        for i in lastindex(ctx.break_label_stack):-1:1
            lbl = ctx.break_label_stack[i].name
            lbl == "loop-cont" && break
            if lbl == "loop-exit"
                throw(LoweringError(ex, "`continue` inside an anonymous `@label` block is not allowed"))
            end
        end
    end
    # Handle valued break (break name val)
    if numchildren(ex) >= 2
        if isnothing(target.result_var)
            throw(LoweringError(ex, "break with value not allowed for label `$(nk.name)`"))
        end
        val = compile(ctx, ex[2], true, false)
        emit_assignment(ctx, ex, target.result_var, val)
    end
    if (!isempty(ctx.finally_handlers) && length(target.handler_token_stack) <
        length(last(ctx.finally_handlers).target.handler_token_stack))
        enter_finally_block(ctx, ex, :break, @ast ctx ex [:break ex[1]])
        return
    else
        emit_pop_exception(ctx, ex, target.catch_token_stack)
        emit_leave_handler(ctx, ex, target.handler_token_stack)
        emit(ctx, @ast ctx ex [:goto target.label])
    end
end
```
-/
def emitBreak (compile : Ex → M (Option Ex)) (l : Lab) (value : Option Ex) : M Unit := do
  let s ← get
  let some target := s.breakTargets.lookup l | throw (match l with
    | .loopExit => .breakOutside | .loopCont => .continueOutside
    | .cont _ => .continueLabel | .name _ => .breakLabel)
  if l == .loopExit && namedBlockBefore s.breakLabelStack then throw .plainBreak
  if l == .loopCont && anonymousBlockBefore s.breakLabelStack then throw .continueAnonymous
  if let some v := value then
    let some r := target.resultVar | throw .breakValue
    let val ← compile v
    emitAssignment r val
  let s ← get
  let viaFinally := match s.finallyHandlers with
    | [] => false
    | h :: _ => target.handlerTokenStack.length < h.target.handlerTokenStack.length
  if viaFinally then
    enterFinallyBlock (.brk l)
  else
    emitPopException target.catchTokenStack
    emitLeaveHandler target.handlerTokenStack
    emit (.mk .goto [lbl target.label])

/-- `make_label(ctx, srcref)`

Julia source: JuliaLowering/src/linear_ir.jl:378-382 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function make_label(ctx, srcref)
    id = ctx.next_label_id[]
    ctx.next_label_id[] += 1
    newleaf(srcref, :label, id)
end
```
-/
def makeLabel : M Nat := do
  let s ← get
  set { s with nextLabelId := s.nextLabelId + 1 }
  pure s.nextLabelId

/-- `emit_label(ctx, srcref)`: a label at this place, which may be the last statement.

Julia source: JuliaLowering/src/linear_ir.jl:384-396 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# flisp: make&mark-label
function emit_label(ctx, srcref)
    if !isempty(ctx.code)
        # Use current label if available
        e = ctx.code[end]
        if head(e) == :label
            return e
        end
    end
    l = make_label(ctx, srcref)
    emit(ctx, l)
    l
end
```
-/
def emitLabel : M Nat := do
  match (← get).code with
  | .mk (.label id) _ :: _ => pure id
  | _ =>
    let l ← makeLabel
    emit (lbl l)
    pure l

/-- `compile_condition_term(ctx, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:404-411 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function compile_condition_term(ctx, ex)
    cond = compile(ctx, ex, true, false)
    isnothing(cond) && return nothing
    if !is_valid_body_ir_argument(ctx, cond)
        cond = emit_assign_tmp(ctx, cond)
    end
    return cond
end
```
-/
def compileConditionTerm (compile : Ex → M (Option Ex)) (ex : Ex) : M (Option Ex) := do
  match ← compile ex with
  | none => pure none
  | some cond =>
    if ← isValidBodyIrArgument cond then pure (some cond) else some <$> emitAssignTmp cond

/-- `flatten_ex(ex)`: the terms of nested `&&` or nested `||`.

Julia source: JuliaLowering/src/linear_ir.jl:413-419 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# note (&& 1 (&&)) becomes (&& 1), like in flisp.  Is that what we want?
function flatten_ex(ex, terms=SyntaxList())
    for e in children(ex)
        head(e) === head(ex) ? flatten_ex(e, terms) : push!(terms, e)
    end
    @mknode(ex; children=terms)
end
```
-/
def flattenEx (k : K) : Nat → List Ex → M (List Ex)
  | 0, _ => throw .fuel
  | _, [] => pure []
  | n + 1, e :: es => do
    let here ← if e.head = k then flattenEx k n e.children else pure [e]
    return here ++ (← flattenEx k n es)

/-- `compile_conditional(ctx, ex, false_label)`. The first argument is `compile(ctx, _, v, false)`.

Julia source: JuliaLowering/src/linear_ir.jl:421-456 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# flisp: emit-cond
function compile_conditional(ctx, ex, false_label)
    if head(ex) == :block && numchildren(ex) >= 1
        for i in 1:numchildren(ex)-1
            compile(ctx, ex[i], false, false)
        end
        test = ex[end]
    else
        test = ex
    end
    k = head(test)
    if k == :||
        true_label = make_label(ctx, test)
        for (i,e) in enumerate(children(test))
            if i < numchildren(test)
                next_term_label = make_label(ctx, test)
                # Jump over short circuit
                compile_conditional(ctx, e, next_term_label)
                # Short circuit to true
                emit(ctx, @ast ctx e [:goto true_label])
                emit(ctx, next_term_label)
            else
                compile_conditional(ctx, e, false_label)
            end
        end
        isempty(children(test)) && emit(ctx, @ast ctx test [:goto false_label])
        emit(ctx, true_label)
    elseif k == :&&
        for e in children(test)
            compile_conditional(ctx, e, false_label)
        end
    else
        c = compile_condition_term(ctx, test)
        isnothing(c) || emit(ctx, @ast ctx test [:gotoifnot c false_label])
    end
end
```
-/
def compileConditional (compile : Bool → Ex → M (Option Ex)) : Nat → Ex → Nat → M Unit
  | 0, _, _ => throw .fuel
  | n + 1, ex, falseLabel => do
    let test ← match ex.head, ex.children.getLast? with
      | .block, some last => do
        for e in ex.children.dropLast do
          let _ ← compile false e
        pure last
      | _, _ => pure ex
    match test.head with
    | .or =>
      let trueLabel ← makeLabel
      let terms := test.children
      for e in terms.dropLast do
        let next ← makeLabel
        compileConditional compile n e next
        emit (.mk .goto [lbl trueLabel])
        emit (lbl next)
      match terms.getLast? with
      | some e => compileConditional compile n e falseLabel
      | none => emit (.mk .goto [lbl falseLabel])
      emit (lbl trueLabel)
    | .and =>
      for e in test.children do
        compileConditional compile n e falseLabel
    | _ =>
      match ← compileConditionTerm (compile true) test with
      | none => pure ()
      | some c => emit (.mk .gotoifnot [c, lbl falseLabel])

mutual
/-- `code_trivially_effect_free(ctx, st)`

Julia source: JuliaLowering/src/linear_ir.jl:458-473 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function code_trivially_effect_free(ctx, st)
    h = head(st)
    if h === :block
        for c in children(st)
            code_trivially_effect_free(ctx, c) || return false
        end
        true
    elseif h === :bindingid
        b = get_binding(ctx, st)
        b.is_ssa || b.is_always_defined
    elseif h === :value || h === :nothing
        true
    else
        false
    end
end
```
-/
def codeTriviallyEffectFree : Ex → M Bool
  | .mk k cs =>
    match k with
    | .block => codesTriviallyEffectFree cs
    | .bindingid id => return let b := ← getBinding id; b.isSsa || b.isAlwaysDefined
    | .int _ | .bool _ | .nothing => pure true
    | _ => pure false
/-- The loop over the children of a block. -/
def codesTriviallyEffectFree : List Ex → M Bool
  | [] => pure true
  | e :: es => do if ← codeTriviallyEffectFree e then codesTriviallyEffectFree es else pure false
end

mutual
/-- `_find_assigned_ssavars!` (`JuliaLowering/src/utils.jl`): the assigned SSA values in the order
of their assignments. A second assignment to one of them gives it another new number. -/
def findAssignedSsavars : Ex → List (Nat × Nat) → M (List (Nat × Nat))
  | .mk k cs, m => do
    let m ← match k, cs with
      | .assign, .mk (.bindingid id) _ :: _ => do
        if (← getBinding id).isSsa then pure ((id, ← ssavar) :: m) else pure m
      | _, _ => pure m
    findAssignedSsavarsL cs m
def findAssignedSsavarsL : List Ex → List (Nat × Nat) → M (List (Nat × Nat))
  | [], m => pure m
  | e :: es, m => do findAssignedSsavarsL es (← findAssignedSsavars e m)
end

mutual
/-- `_replace_binding_ids` (`JuliaLowering/src/utils.jl`) -/
def replaceBindingIds (m : List (Nat × Nat)) : Ex → Ex
  | .mk (.bindingid id) cs => .mk (.bindingid ((m.lookup id).getD id)) cs
  | .mk k cs => .mk k (replaceBindingIdsL m cs)
def replaceBindingIdsL (m : List (Nat × Nat)) : List Ex → List Ex
  | [] => []
  | e :: es => replaceBindingIds m e :: replaceBindingIdsL m es
end

/-- `renumber_assigned_ssavalues(ctx, st)` (`JuliaLowering/src/utils.jl`): a copy of `st` that
assigns new SSA values. -/
def renumberAssignedSsavalues (st : Ex) : M Ex := do
  return replaceBindingIds (← findAssignedSsavars st []) st

/-- `compile_try(ctx, ex, needs_value, in_tail_pos)`. `compile` is the recursive call.

Julia source: JuliaLowering/src/linear_ir.jl:562-694 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function compile_try(ctx::LinearIRContext, ex, needs_value, in_tail_pos)
    (try_block, catch_block, else_block, finally_block, catch_label, scope) = @stm ex begin
        [:trycatchelse t c] -> (t, c, nothing, nothing, make_label(ctx, c), nothing)
        [:trycatchelse t c e] -> (t, c, e, nothing, make_label(ctx, c), nothing)
        [:tryfinally t f scope...] -> begin
            # if finally is effect free, it can be omitted
            scope = length(scope) == 0 ? nothing : length(scope) == 1 ? scope[1] :
                @jl_assert false ex
            lab = make_label(ctx, f)
            c = @ast ctx f [:call "rethrow"::top]
            if code_trivially_effect_free(ctx, f)
                f = nothing
            end
            (t, c, nothing, f, lab, scope)
        end
     end

    has_finally_block = !isnothing(finally_block)
    end_label = !in_tail_pos || has_finally_block ? make_label(ctx, ex) : nothing
    try_result = needs_value && !in_tail_pos ? new_local_binding(ctx, ex, "") : nothing

    enter_scope_arg = SyntaxList()
    if scope !== nothing
        args = SyntaxList()
        push!(args, scope)
        enter_scope_arg = compile_args(ctx, args)
    end
    # Exception handler block prefix
    handler_token = ssavar(ctx, ex, "handler_token")
    emit(ctx, @ast ctx ex [:(=)
        handler_token
        [:enter catch_label enter_scope_arg...]
    ])
    push!(ctx.handler_token_stack, handler_token)
    if has_finally_block
        finally_handler = FinallyHandler(new_local_binding(ctx, finally_block, ""),
                                         JumpTarget(end_label, ctx))
        push!(ctx.finally_handlers, finally_handler)
        emit(ctx, @ast ctx finally_block [:(=) finally_handler.tagvar (-1)::value])
    end

    # Try block code.
    try_val = compile(ctx, try_block, needs_value, false)
    # Exception handler block postfix
    if isnothing(else_block)
        if in_tail_pos
            if !isnothing(try_val)
                emit_return(ctx, try_val)
            end
        else
            if needs_value && !isnothing(try_val)
                emit_assignment(ctx, try_val, try_result, try_val)
            end
            emit(ctx, @ast ctx ex [:leave handler_token])
        end
        pop!(ctx.handler_token_stack)
    else
        if !isnothing(try_val) && (in_tail_pos || needs_value)
            emit(ctx, try_val) # TODO: Only for any side effects ?
        end
        emit(ctx, @ast ctx ex [:leave handler_token])
        pop!(ctx.handler_token_stack)
        # Else block code
        else_val = compile(ctx, else_block, needs_value, in_tail_pos)
        if !in_tail_pos
            if needs_value && !isnothing(else_val)
                emit_assignment(ctx, else_val, try_result, else_val)
            end
        end
    end
    if !in_tail_pos
        emit(ctx, @ast ctx ex [:goto end_label])
    end

    # Catch pad
    # Emit either catch or finally block. A combined try/catch/finally block
    # was split into separate trycatchelse and tryfinally blocks earlier.
    emit(ctx, catch_label) # <- Exceptional control flow enters here
    if has_finally_block
        @assert @isdefined(finally_handler) "compiler hint"
        pop!(ctx.finally_handlers)
        push!(ctx.catch_token_stack, handler_token)
        compile(ctx, finally_block, false, false)
        emit(ctx, @ast ctx finally_block [:call "rethrow"::top])
        emit_return(ctx, nothing_(ctx, ex)) # unreachable
        pop!(ctx.catch_token_stack)
        emit(ctx, end_label) # <- Non-exceptional control flow enters here
        compile(ctx, renumber_assigned_ssavalues(ctx, finally_block), false, false)
        # Finally block postfix: Emit a branch for every code path which enters
        # the block to dynamically decide which return/break exit action to take
        for (tag, (on_exit, value)) in Iterators.reverse(
                enumerate(finally_handler.exit_actions))
            next_action_label = !in_tail_pos || tag != 1 || on_exit != :return ?
                make_label(ctx, finally_block) : nothing
            if !isnothing(next_action_label)
                tmp = ssavar(ctx, finally_block, "do_finally_action")
                emit(ctx, @ast ctx finally_block [:(=) tmp
                    [:call
                        "==="::core
                        finally_handler.tagvar
                        tag::value
                    ]
                ])
                emit(ctx, @ast ctx finally_block [:gotoifnot tmp next_action_label])
            end
            if on_exit === :return
                emit_return(ctx, value)
            elseif on_exit === :break
                emit_break(ctx, value)
            else
                @jl_assert false finally_block
            end
            if !isnothing(next_action_label)
                emit(ctx, next_action_label)
            end
        end
    else
        @assert !isnothing(catch_block)
        push!(ctx.catch_token_stack, handler_token)
        catch_val = compile(ctx, catch_block, needs_value, in_tail_pos)
        if !isnothing(try_result) && !isnothing(catch_val)
            emit_assignment(ctx, catch_val, try_result, catch_val)
        end
        if !in_tail_pos
            emit(ctx, @ast ctx ex [:pop_exception handler_token])
            emit(ctx, end_label)
        else
            # (pop_exception done in emit_return)
        end
        pop!(ctx.catch_token_stack)
    end
    try_result
end
```
-/
def compileTry (compile : Ex → Bool → Bool → M (Option Ex)) (tryBlock : Ex)
    (catchBlock elseBlock finallyBlock : Option Ex) (needsValue inTailPos : Bool) :
    M (Option Ex) := do
  let catchLabel ← makeLabel
  let finallyBlock ← match finallyBlock with
    | some f => pure (if ← codeTriviallyEffectFree f then none else some f)
    | none => pure none
  let endLabel ← if !inTailPos || finallyBlock.isSome then some <$> makeLabel else pure none
  let tryResult ← if needsValue && !inTailPos then some <$> newLocalBinding else pure none
  -- Exception handler block prefix
  let handlerToken ← ssavar
  emit (.mk .assign [bid handlerToken, .mk .enter [lbl catchLabel]])
  modify fun s => { s with handlerTokenStack := s.handlerTokenStack ++ [handlerToken] }
  if finallyBlock.isSome then
    let tagvar ← newLocalBinding
    let some endLabel := endLabel | throw .internal
    modify fun s => { s with finallyHandlers :=
      ⟨tagvar, ⟨endLabel, s.handlerTokenStack, s.catchTokenStack, none⟩, []⟩ :: s.finallyHandlers }
    emit (.mk .assign [bid tagvar, leaf (.int (-1))])
  -- Try block code
  let tryVal ← compile tryBlock needsValue false
  let popHandler : M Unit :=
    modify fun s => { s with handlerTokenStack := s.handlerTokenStack.dropLast }
  match elseBlock with
  | none =>
    if inTailPos then
      emitReturn tryVal
    else
      if let (some r, some v) := (tryResult, tryVal) then emitAssignment r (some v)
      emit (.mk .leave [bid handlerToken])
    popHandler
  | some elseBlock =>
    if let some v := tryVal then
      if inTailPos || needsValue then emit v
    emit (.mk .leave [bid handlerToken])
    popHandler
    let elseVal ← compile elseBlock needsValue inTailPos
    if let (some r, some v) := (tryResult, elseVal) then emitAssignment r (some v)
  if !inTailPos then
    let some endLabel := endLabel | throw .internal
    emit (.mk .goto [lbl endLabel])
  -- Catch pad
  emit (lbl catchLabel)
  let pushCatch : M Unit :=
    modify fun s => { s with catchTokenStack := s.catchTokenStack ++ [handlerToken] }
  let popCatch : M Unit :=
    modify fun s => { s with catchTokenStack := s.catchTokenStack.dropLast }
  match finallyBlock with
  | some finallyBlock =>
    let s ← get
    let handler :: outer := s.finallyHandlers | throw .internal
    set { s with finallyHandlers := outer }
    pushCatch
    let _ ← compile finallyBlock false false
    emit (.mk .call [leaf (.top .rethrow)])
    emitReturn (some (leaf .nothing))
    popCatch
    let some endLabel := endLabel | throw .internal
    emit (lbl endLabel)
    let _ ← compile (← renumberAssignedSsavalues finallyBlock) false false
    -- Finally block postfix: the last action first. `rest.length` is `tag - 1`.
    let rec exits : List ExitAction → M Unit
      | [] => pure ()
      | action :: rest => do
        let tag := rest.length + 1
        let isRet := match action with | .ret _ => true | .brk _ => false
        let next ← if !inTailPos || tag != 1 || !isRet then some <$> makeLabel else pure none
        if let some next := next then
          let tmp ← ssavar
          emit (.mk .assign [bid tmp,
            .mk .call [leaf (.core .egal), bid handler.tagvar, leaf (.int tag)]])
          emit (.mk .gotoifnot [bid tmp, lbl next])
        match action with
        | .ret value => emitReturn (some value)
        | .brk l => emitBreak (fun e => compile e true false) l none
        if let some next := next then emit (lbl next)
        exits rest
    exits handler.exitActions.reverse
  | none =>
    pushCatch
    let catchBlock := catchBlock.getD (.mk .call [leaf (.top .rethrow)])
    let catchVal ← compile catchBlock needsValue inTailPos
    if let (some r, some v) := (tryResult, catchVal) then emitAssignment r (some v)
    if !inTailPos then
      emit (.mk .popException [bid handlerToken])
      let some endLabel := endLabel | throw .internal
      emit (lbl endLabel)
    popCatch
  return tryResult.map bid

/-- `compile(ctx, ex, needs_value, in_tail_pos)`: emit the statements of `ex` and return an
expression for its value, or `none` when it has no value or is not needed. The branches for heads
outside `K` are left out.

Julia source: JuliaLowering/src/linear_ir.jl:696-725 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# This pass behaves like an interpreter on the given code.
# To perform stateful operations, it calls `emit` to record that something
# needs to be done. In value position, it returns an expression computing
# the needed value.
function compile(ctx::LinearIRContext, ex, needs_value, in_tail_pos)
    k = head(ex)
    if k == :bindingid || k == :value || k == :nothing ||
            k == :inert || k == :syntaxinert || k == :top ||
            k == :core || k == :symbol || k == :copyast ||
            k == :sourcelocation || k == :static_eval ||
            k == :foreignsymbol || k == :static_parameter
        ex1 = ex
        if head(ex1) == :bindingid
            binfo = get_binding(ctx, ex1)
            if haskey(ctx.argmap, binfo.id)
                ex1 = newleaf(ex1, :bindingid, ctx.argmap[binfo.id])
            end
        end
        if in_tail_pos
            emit_return(ctx, ex1)
        elseif needs_value
            ex1
        else
            if k == :bindingid && !is_ssa(ctx, ex1)
                emit(ctx, ex1) # keep identifiers for undefined-var checking
            end
            nothing
        end
    elseif k == :placeholder
        if needs_value
```
Julia source: JuliaLowering/src/linear_ir.jl:726-782 @ 66a914b83c971861d1ff169732955a965a517586
```julia
            throw(LoweringError(ex, "all-underscore identifiers are write-only and their values cannot be used in expressions"))
        end
        nothing
    elseif k == :tombstone
        @jl_assert !needs_value (ex,"TOMBSTONE encountered in value position")
        nothing
    elseif k == :call || k == :new || k == :splatnew || k == :foreigncall ||
            k == :foreignglobal || k == :cfunction ||
            k == :throw_undef_if_not
        callex = @mknode(ex; head=k, children=compile_args(ctx, children(ex)))
        if in_tail_pos
            emit_return(ctx, ex, callex)
        elseif needs_value
            callex
        else
            emit(ctx, callex)
            nothing
        end
    elseif k == :(=) || k == :constdecl
        lhs = ex[1]
        res = if head(lhs) == :placeholder
            compile(ctx, ex[2], needs_value, in_tail_pos)
        elseif k == :constdecl && numchildren(ex) == 1
            # No RHS - make undefined constant
            mod, name = if head(ex[1]) == :bindingid
                binfo = get_binding(ctx, ex[1])
                binfo.mod, binfo.name
            else
                @jl_assert head(ex[1]) == :value && typeof(ex[1].value) === GlobalRef ex
                gr = ex[1].value
                gr.mod, String(gr.name)
            end
            emit(ctx, @ast ctx ex [:call "declare_const"::core
                                   mod::value name::symbol])
        else
            rhs = compile(ctx, ex[2], true, false)
            if head(lhs) == :bindingid
                binfo = get_binding(ctx, lhs)
                if haskey(ctx.argmap, binfo.id)
                    lhs = newleaf(lhs, :bindingid, ctx.argmap[binfo.id])
                end
            end
            if needs_value && !isnothing(rhs)
                r = emit_assign_tmp(ctx, rhs)
                emit_simple_assignment(ctx, ex, lhs, r, k)
                if in_tail_pos
                    emit_return(ctx, ex, r)
                else
                    r
                end
            else
                emit_assignment(ctx, ex, lhs, rhs, k)
            end
        end
        k == :constdecl && emit_latestworld(ctx, ex)
        res
    elseif k == :block || k == :scope_block
```
Julia source: JuliaLowering/src/linear_ir.jl:783-801 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        nc = numchildren(ex)
        if nc == 0
            if in_tail_pos
                emit_return(ctx, nothing_(ctx, ex))
            elseif needs_value
                nothing_(ctx, ex)
            else
                nothing
            end
        else
            res = nothing
            for i in 1:nc
                islast = i == nc
                res = compile(ctx, ex[i], islast && needs_value, islast && in_tail_pos)
            end
            res
        end
    elseif k == :symbolicblock
        nk = NameKey(ex[1])
```
Julia source: JuliaLowering/src/linear_ir.jl:802-878 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        # Skip duplicate check for default-scope labels (loop-exit, loop-cont) which allow nesting
        if nk.name != "loop-exit" && nk.name != "loop-cont"
            if haskey(ctx.symbolic_jump_targets, nk) || nk in ctx.symbolic_block_labels
                throw(LoweringError(ex, "label `$(nk.name)` defined multiple times"))
            end
            push!(ctx.symbolic_block_labels, nk)
        end
        end_label = make_label(ctx, ex)
        need_value = needs_value || in_tail_pos
        result_var = need_value ? new_local_binding(ctx, ex, "") : nothing
        outer_target = get(ctx.break_targets, nk, nothing)
        ctx.break_targets[nk] = JumpTarget(end_label, ctx, result_var)
        push!(ctx.break_label_stack, nk)
        body_val = compile(ctx, ex[2], need_value, false)
        pop!(ctx.break_label_stack)
        if !isnothing(result_var) && !isnothing(body_val)
            emit_assignment(ctx, ex, result_var, body_val)
        end
        if isnothing(outer_target)
            delete!(ctx.break_targets, nk)
        else
            ctx.break_targets[nk] = outer_target
        end
        emit(ctx, end_label)
        # Use isdefined to handle the case where initialization was
        # skipped (e.g., by @goto jumping into a loop body).
        if !isnothing(result_var)
            defined_label = make_label(ctx, ex)
            done_label = make_label(ctx, ex)
            isdef = emit_assign_tmp(ctx, @ast ctx ex [:isdefined result_var])
            emit(ctx, @ast ctx ex [:gotoifnot isdef defined_label])
            emit(ctx, @ast ctx ex [:goto done_label])
            emit(ctx, defined_label)
            emit_assignment(ctx, ex, result_var, nothing_(ctx, ex))
            emit(ctx, done_label)
        end
        if in_tail_pos
            emit_return(ctx, ex, result_var)
            nothing
        elseif needs_value
            result_var
        end
    elseif k == :break
        emit_break(ctx, ex)
        nothing
    elseif k == :symboliclabel
        label = emit_label(ctx, ex)
        nk = NameKey(ex)
        if haskey(ctx.symbolic_jump_targets, nk) || nk in ctx.symbolic_block_labels
            throw(LoweringError(ex, "label `$(nk.name)` defined multiple times"))
        end
        push!(ctx.symbolic_jump_targets, nk=>JumpTarget(label, ctx))
        if in_tail_pos
            emit_return(ctx, ex, nothing_(ctx, ex))
        elseif needs_value
            throw(LoweringError(ex, "misplaced label in value position"))
        end
    elseif k == :symbolicgoto
        push!(ctx.symbolic_jump_origins, JumpOrigin(ex, length(ctx.code)+1, ctx))
        emit(ctx, newleaf(ex, :tombstone)) # ? pop_exception
        emit(ctx, newleaf(ex, :tombstone)) # ? leave
        emit(ctx, newleaf(ex, :tombstone)) # ? goto
        nothing
    elseif k == :return
        compile(ctx, ex[1], true, true)
        nothing
    elseif k == :removable
        if needs_value
            compile(ctx, ex[1], needs_value, in_tail_pos)
        else
            nothing
        end
    elseif k === :&& || k === :||
        v = @stm flatten_ex(ex) begin
            [:&&] -> @ast ctx ex true::value
            [:||] -> @ast ctx ex false::value
            [:&& x] -> x
```
Julia source: JuliaLowering/src/linear_ir.jl:879-928 @ 66a914b83c971861d1ff169732955a965a517586
```julia
            [:|| x] -> x
            [:&& xs... x] -> @ast ctx ex [:if [:&& xs...] x false::value]
            [:|| x1 xs...] -> if needs_value
                c = compile_condition_term(ctx, x1)
                rest = @mknode(ex; head=k, children=xs)
                isnothing(c) ? rest : @ast ctx ex [:if c c rest]
            else
                @ast ctx ex [:if x1 true::value [:|| xs...]]
            end
        end
        compile(ctx, v, needs_value, in_tail_pos)
    elseif k == :if || k == :elseif
        @jl_assert numchildren(ex) <= 3 ex
        has_else = numchildren(ex) > 2
        else_label = make_label(ctx, ex)
        compile_conditional(ctx, ex[1], else_label)
        if in_tail_pos
            compile(ctx, ex[2], needs_value, in_tail_pos)
            emit(ctx, else_label)
            if has_else
                compile(ctx, ex[3], needs_value, in_tail_pos)
            else
                emit_return(ctx, ex, nothing_(ctx, ex))
            end
            nothing
        else
            val = needs_value && new_local_binding(ctx, ex, "")
            v1 = compile(ctx, ex[2], needs_value, in_tail_pos)
            if needs_value
                emit_assignment(ctx, something(v1, ex), val, v1)
            end
            if has_else || needs_value
                end_label = make_label(ctx, ex)
                emit(ctx, @ast ctx ex [:goto end_label])
            else
                end_label = nothing
            end
            emit(ctx, else_label)
            v2 = if has_else
                compile(ctx, ex[3], needs_value, in_tail_pos)
            elseif needs_value
                nothing_(ctx, ex)
            end
            if needs_value
                emit_assignment(ctx, something(v2, ex), val, v2)
            end
            if !isnothing(end_label)
                emit(ctx, end_label)
            end
            val
```
Julia source: JuliaLowering/src/linear_ir.jl:1050-1088 @ 66a914b83c971861d1ff169732955a965a517586
```julia
            end
        end
    elseif k == :_while
        end_label = make_label(ctx, ex)
        top_label = emit_label(ctx, ex)
        compile_conditional(ctx, ex[1], end_label)
        compile(ctx, ex[2], false, false)
        emit(ctx, @ast ctx ex [:goto top_label])
        emit(ctx, end_label)
        if needs_value
            compile(ctx, nothing_(ctx, ex), needs_value, in_tail_pos)
        end
    elseif k == :_do_while
        end_label = make_label(ctx, ex)
        top_label = emit_label(ctx, ex)
        compile(ctx, ex[1], false, false)
        compile_conditional(ctx, ex[2], end_label)
        emit(ctx, @ast ctx ex [:goto top_label])
        emit(ctx, end_label)
        if needs_value
            compile(ctx, nothing_(ctx, ex), needs_value, in_tail_pos)
        end
    elseif k == :isdefined || k == :captured_local ||
        k == :boundscheck || k == :the_exception
        if in_tail_pos
            emit_return(ctx, ex)
        elseif needs_value
            ex
        end
    elseif k == :newvar
        @jl_assert !needs_value ex
        is_duplicate = !isempty(ctx.code) &&
            (e = last(ctx.code); head(e) == :newvar && syntax_id(e[1]) == syntax_id(ex[1]))
        if !is_duplicate
            # TODO: also exclude deleted vars
            emit(ctx, ex)
        end
    elseif k == :latestworld
        emit_latestworld(ctx, ex)
```
-/
def compile : Nat → Ex → Bool → Bool → M (Option Ex)
  | 0, _, _, _ => throw .fuel
  | n + 1, ex, needsValue, inTailPos => do
    let sub := compile n
    let value := fun e => sub e true false
    /- The end of most branches: return the value, hand it on, or drop it. -/
    let finish (v : Ex) : M (Option Ex) := do
      if inTailPos then emitReturn (some v); return none
      else return if needsValue then some v else none
    match ex.head, ex.children with
    | .bindingid id, _ => do
      let ex1 := bid (((← get).argmap.lookup id).getD id)
      if inTailPos then emitReturn (some ex1); return none
      else if needsValue then return some ex1
      else
        unless ← isSsa ex1 do emit ex1
        return none
    | .int _, _ | .bool _, _ | .nothing, _ | .top _, _ | .core _, _ => finish ex
    | .placeholder, _ => if needsValue then throw .placeholderValue else return none
    | .tombstone, _ => if needsValue then throw .internal else return none
    | .call, args => do
      let callex := Ex.mk .call (← compileArgs value args)
      if inTailPos then emitReturn (some callex); return none
      else if needsValue then return some callex
      else emit callex; return none
    | .assign, [lhs, rhs] => do
      match lhs.head with
      | .placeholder => sub rhs needsValue inTailPos
      | .bindingid id => do
        let v ← value rhs
        let lhs := ((← get).argmap.lookup id).getD id
        match needsValue, v with
        | true, some v => do
          let r ← emitAssignTmp v
          emitSimpleAssignment lhs r
          if inTailPos then emitReturn (some r); return none
          else return some r
        | _, _ => emitAssignment lhs v; return none
      | _ => throw .unsupported
    | .block, es =>
      match es.getLast? with
      | none => finish (leaf .nothing)
      | some last => do
        for e in es.dropLast do
          let _ ← sub e false false
        sub last needsValue inTailPos
    | .symbolicblock l, [body] => do
      if l != .loopExit && l != .loopCont then
        let s ← get
        if (s.symbolicJumpTargets.lookup l).isSome || s.symbolicBlockLabels.contains l then
          throw .duplicateLabel
        set { s with symbolicBlockLabels := l :: s.symbolicBlockLabels }
      let endLabel ← makeLabel
      let needValue := needsValue || inTailPos
      let resultVar ← if needValue then some <$> newLocalBinding else pure none
      let outer := (← get).breakTargets
      modify fun s => { s with
        breakTargets := (l, ⟨endLabel, s.handlerTokenStack, s.catchTokenStack, resultVar⟩) :: outer
        breakLabelStack := l :: s.breakLabelStack }
      let bodyVal ← sub body needValue false
      modify fun s => { s with breakLabelStack := s.breakLabelStack.tail }
      if let (some r, some v) := (resultVar, bodyVal) then emitAssignment r (some v)
      modify fun s => { s with breakTargets := outer }
      emit (lbl endLabel)
      match resultVar with
      | none => return none
      | some r => do
        let definedLabel ← makeLabel
        let doneLabel ← makeLabel
        let isdef ← emitAssignTmp (.mk .isdefined [bid r])
        emit (.mk .gotoifnot [isdef, lbl definedLabel])
        emit (.mk .goto [lbl doneLabel])
        emit (lbl definedLabel)
        emitAssignment r (some (leaf .nothing))
        emit (lbl doneLabel)
        finish (bid r)
    | .brk l, vs => emitBreak value l vs.head?; return none
    | .symboliclabel l, _ => do
      let label ← emitLabel
      let s ← get
      if (s.symbolicJumpTargets.lookup l).isSome || s.symbolicBlockLabels.contains l then
        throw .duplicateLabel
      set { s with symbolicJumpTargets :=
        (l, ⟨label, s.handlerTokenStack, s.catchTokenStack, none⟩) :: s.symbolicJumpTargets }
      if inTailPos then emitReturn (some (leaf .nothing)); return none
      else if needsValue then throw .misplacedLabel
      else return none
    | .symbolicgoto l, _ => do
      modify fun s => { s with symbolicJumpOrigins := s.symbolicJumpOrigins ++
        [⟨l, s.code.length, s.handlerTokenStack, s.catchTokenStack⟩] }
      emit (leaf .tombstone)
      emit (leaf .tombstone)
      emit (leaf .tombstone)
      return none
    | .ret, [e] => do
      let _ ← sub e true true
      return none
    | .removable, [e] => if needsValue then sub e needsValue inTailPos else return none
    | .and, _ => do
      let e ← match ← flattenEx .and n ex.children with
        | [] => pure (leaf (.bool true))
        | [x] => pure x
        | xs => pure (.mk .ite [.mk .and xs.dropLast, xs.getLast?.getD (leaf .nothing), leaf (.bool false)])
      sub e needsValue inTailPos
    | .or, _ => do
      let e ← match ← flattenEx .or n ex.children with
        | [] => pure (leaf (.bool false))
        | [x] => pure x
        | x1 :: xs =>
          let rest := Ex.mk .or xs
          if needsValue then
            match ← compileConditionTerm value x1 with
            | none => pure rest
            | some c => pure (.mk .ite [c, c, rest])
          else pure (.mk .ite [x1, leaf (.bool true), rest])
      sub e needsValue inTailPos
    | .ite, cond :: thenEx :: elseEx => do
      let elseLabel ← makeLabel
      compileConditional (fun v e => sub e v false) n cond elseLabel
      if inTailPos then
        let _ ← sub thenEx needsValue inTailPos
        emit (lbl elseLabel)
        match elseEx with
        | e :: _ => let _ ← sub e needsValue inTailPos
        | [] => emitReturn (some (leaf .nothing))
        return none
      else
        let val ← if needsValue then some <$> newLocalBinding else pure none
        let v1 ← sub thenEx needsValue inTailPos
        if let some val := val then emitAssignment val v1
        let endLabel ← if !elseEx.isEmpty || needsValue then do
            let l ← makeLabel
            emit (.mk .goto [lbl l])
            pure (some l)
          else pure none
        emit (lbl elseLabel)
        let v2 ← match elseEx with
          | e :: _ => sub e needsValue inTailPos
          | [] => pure (if needsValue then some (leaf .nothing) else none)
        if let some val := val then emitAssignment val v2
        if let some l := endLabel then emit (lbl l)
        return val.map bid
    | .trycatchelse, [t, c] => compileTry sub t (some c) none none needsValue inTailPos
    | .trycatchelse, [t, c, e] => compileTry sub t (some c) (some e) none needsValue inTailPos
    | .tryfinally, [t, f] => compileTry sub t none none (some f) needsValue inTailPos
    | .while_, [cond, body] => do
      let endLabel ← makeLabel
      let topLabel ← emitLabel
      compileConditional (fun v e => sub e v false) n cond endLabel
      let _ ← sub body false false
      emit (.mk .goto [lbl topLabel])
      emit (lbl endLabel)
      if needsValue then sub (leaf .nothing) needsValue inTailPos else return none
    | .doWhile, [body, cond] => do
      let endLabel ← makeLabel
      let topLabel ← emitLabel
      let _ ← sub body false false
      compileConditional (fun v e => sub e v false) n cond endLabel
      emit (.mk .goto [lbl topLabel])
      emit (lbl endLabel)
      if needsValue then sub (leaf .nothing) needsValue inTailPos else return none
    | .isdefined, _ | .theException, _ => finish ex
    | .newvar, [.mk (.bindingid id) _] => do
      if needsValue then throw .internal
      let dup := match (← get).code with
        | .mk .newvar [.mk (.bindingid id') _] :: _ => id == id'
        | _ => false
      unless dup do emit ex
      return none
    | _, _ => throw .unsupported

mutual
/-- `_remove_vars_with_isdefined_check!(vars, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:1115-1125 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _remove_vars_with_isdefined_check!(vars, ex)
    if is_leaf(ex) || is_quoted(ex) || head(ex) == :static_eval
        return
    elseif head(ex) == :isdefined
        delete!(vars, syntax_id(ex[1]))
    else
        for e in children(ex)
            _remove_vars_with_isdefined_check!(vars, e)
        end
    end
end
```
-/
def removeVarsWithIsdefinedCheck : Ex → List Nat → List Nat
  | .mk .isdefined (.mk (.bindingid id) _ :: _), vars => vars.filter (· != id)
  | .mk _ cs, vars => removeVarsWithIsdefinedCheckL cs vars
def removeVarsWithIsdefinedCheckL : List Ex → List Nat → List Nat
  | [], vars => vars
  | e :: es, vars => removeVarsWithIsdefinedCheckL es (removeVarsWithIsdefinedCheck e vars)
end

/-- `unnecessary_newvar_ids(ctx, stmts)`

Julia source: JuliaLowering/src/linear_ir.jl:1127-1159 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Find newvar nodes that are unnecessary because
# 1. The variable is not captured and
# 2. The variable is assigned before any branches.
#
# This is used to remove newvar nodes that are not needed for re-initializing
# variables to undefined (see Julia issue #11065). It doesn't look for variable
# *uses*, because any variables used-before-def that also pass this test are
# *always* used undefined, and therefore don't need to be reinitialized. The
# one exception to that is `@isdefined`, which can observe an undefined
# variable without throwing an error.
function unnecessary_newvar_ids(ctx, stmts)
    vars = Set{IdTag}()
    ids_assigned_before_branch = Set{IdTag}()
    for ex in stmts
        _remove_vars_with_isdefined_check!(vars, ex)
        k = head(ex)
        if k == :newvar
            id = syntax_id(ex[1])
            if !get_binding(ctx, id).is_captured
                push!(vars, id)
            end
        elseif k == :goto || k == :gotoifnot || (k == :(=) && head(ex[2]) == :enter)
            empty!(vars)
        elseif k == :(=)
            id = syntax_id(ex[1])
            if id in vars
                delete!(vars, id)
                push!(ids_assigned_before_branch, id)
            end
        end
    end
    ids_assigned_before_branch
end
```
-/
def unnecessaryNewvarIds (stmts : List Ex) : M (List Nat) :=
  go stmts [] []
where
  go : List Ex → List Nat → List Nat → M (List Nat)
    | [], _, ids => pure ids
    | ex :: stmts, vars, ids => do
      let vars := removeVarsWithIsdefinedCheck ex vars
      match ex with
      | .mk .newvar (.mk (.bindingid id) _ :: _) =>
        if (← getBinding id).isCaptured then go stmts vars ids else go stmts (id :: vars) ids
      | .mk .goto _ | .mk .gotoifnot _ | .mk .assign [_, .mk .enter _] => go stmts [] ids
      | .mk .assign (.mk (.bindingid id) _ :: _) =>
        if vars.contains id then go stmts (vars.filter (· != id)) (id :: ids) else go stmts vars ids
      | _ => go stmts vars ids

/-- Replace the first placeholders at `i` by `new`. Each one must still be a tombstone. -/
def fillTombstones : List Ex → Nat → List Ex → M (List Ex)
  | code, _, [] => pure code
  | code, i, e :: es => do
    match code[i]? with
    | some (.mk .tombstone _) => fillTombstones (code.set i e) (i + 1) es
    | _ => throw .internal

/-- `compile_body(ctx, ex)`. Returns the statements in program order.

Julia source: JuliaLowering/src/linear_ir.jl:1161-1201 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# flisp: compile-body
function compile_body(ctx::LinearIRContext, ex)
    compile(ctx, ex, true, true)

    # Fix up any symbolic gotos. (We can't do this earlier because the goto
    # might precede the label definition in unstructured control flow.)
    for origin in ctx.symbolic_jump_origins
        nk = NameKey(origin.goto)
        target = get(ctx.symbolic_jump_targets, nk, nothing)
        if isnothing(target)
            # Check if it's a symbolic block label
            if nk in ctx.symbolic_block_labels
                throw(LoweringError(origin.goto, "cannot use @goto to jump to @label block `$(nk.name)`"))
            end
            throw(LoweringError(origin.goto, "label `$(nk.name)` referenced but not defined"))
        end
        i = origin.index
        pop_ex = compile_pop_exception(ctx, origin.goto, origin.catch_token_stack,
                                     target.catch_token_stack)
        if !isnothing(pop_ex)
            @jl_assert head(ctx.code[i]) == :tombstone ctx.code[i]
            ctx.code[i] = pop_ex
            i += 1
        end
        leave_ex = compile_leave_handler(ctx, origin.goto, origin.handler_token_stack,
                                         target.handler_token_stack)
        if !isnothing(leave_ex)
            @jl_assert head(ctx.code[i]) == :tombstone ctx.code[i]
            ctx.code[i] = leave_ex
            i += 1
        end
        @jl_assert head(ctx.code[i]) == :tombstone ctx.code[i]
        ctx.code[i] = @ast ctx origin.goto [:goto target.label]
    end

    # Filter out unnecessary newvar nodes
    ids_assigned_before_branch = unnecessary_newvar_ids(ctx, ctx.code)
    filter!(ctx.code) do ex
        !(head(ex) == :newvar && syntax_id(ex[1]) in ids_assigned_before_branch)
    end
end
```
-/
def compileBody (fuel : Nat) (ex : Ex) : M (List Ex) := do
  let _ ← compile fuel ex true true
  let s ← get
  let mut code := s.code.reverse
  for origin in s.symbolicJumpOrigins do
    match s.symbolicJumpTargets.lookup origin.goto with
    | none =>
      if s.symbolicBlockLabels.contains origin.goto then throw .gotoSymbolicBlock
      throw .gotoUndefined
    | some target =>
      let popEx ← compilePopException origin.catchTokenStack target.catchTokenStack
      let leaveEx ← compileLeaveHandler origin.handlerTokenStack target.handlerTokenStack
      code ← fillTombstones code origin.index
        (popEx.toList ++ leaveEx.toList ++ [.mk .goto [lbl target.label]])
  let ids ← unnecessaryNewvarIds code
  return code.filter fun
    | .mk .newvar (.mk (.bindingid id) _ :: _) => !ids.contains id
    | _ => true

/-- The three tables of `renumber_body`. -/
structure Tables where
  ssaRewrites : List (Nat × Nat)
  slotRewrites : List (Nat × Nat)
  labelTable : List (Nat × Nat)

mutual
/-- `_renumber(ctx, ssa_rewrites, slot_rewrites, label_table, ex)`

Julia source: JuliaLowering/src/linear_ir.jl:1205-1247 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Recursively renumber an expression within linear IR
# flisp: renumber-stuff
function _renumber(ctx, ssa_rewrites, slot_rewrites, label_table, ex)
    k = head(ex)
    if k == :bindingid
        id = syntax_id(ex)
        if haskey(ssa_rewrites, id)
            newleaf(ex, :ssavalue, ssa_rewrites[id])
        else
            new_id = get(slot_rewrites, id, nothing)
            binfo = get_binding(ctx, id)
            if !isnothing(new_id)
                sk = binfo.kind == :local || binfo.kind == :argument ? :slot             :
                     binfo.kind == :static_parameter                 ? :static_parameter :
                     throw(LoweringError(ex, "Found unexpected binding of kind $(binfo.kind)"))
                newleaf(ex, sk, new_id)
            else
                if binfo.kind !== :global
                    throw(LoweringError(ex, "Found unexpected binding of kind $(binfo.kind)"))
                end
                @mknode(ex; head=:globalref, value=binfo.name, mod=binfo.mod)
            end
        end
    elseif k == :meta || k == :static_eval
        # Somewhat-hack for Expr(:meta, :generated, gen) which has
        # weird top-level semantics for `gen`, but we still need to translate
        # the binding it contains to a globalref. (TODO: use
        # static_eval for this meta, somehow)
        mapchildren(ex) do e
            _renumber(ctx, ssa_rewrites, slot_rewrites, label_table, e)
        end
    elseif k == :value || is_quoted(ex)
        ex
    elseif k == :label
        @ast ctx ex label_table[syntax_id(ex)]::label
    elseif k == :code_info
        ex
    else
        mapchildren(ex) do e
            _renumber(ctx, ssa_rewrites, slot_rewrites, label_table, e)
        end
    end
end
```
-/
def renumber (t : Tables) : Ex → M Ex
  | .mk (.bindingid id) _ => do
    match t.ssaRewrites.lookup id, t.slotRewrites.lookup id with
    | some i, _ => pure (leaf (.ssavalue i))
    | none, some i => pure (leaf (.slot i))
    | none, none => match (← getBinding id).kind with
      | .global f => pure (leaf (.globalref f))
      | _ => throw .internal
  | .mk (.label id) _ => do
    match t.labelTable.lookup id with
    | some i => pure (lbl i)
    | none => throw .internal
  -- The input of the pass has none of these.
  | .mk (.ssavalue _) _ | .mk (.slot _) _ => throw .unsupported
  | .mk k cs => return .mk k (← renumberL t cs)
def renumberL (t : Tables) : List Ex → M (List Ex)
  | [] => pure []
  | e :: es => return (← renumber t e) :: (← renumberL t es)
end

/-- Step 1 of `renumber_body`: drop labels and assignments to SSA values, and number the rest.
`n` is the number of statements kept so far. -/
def dropLabels : List Ex → Nat → List (Nat × Nat) → List (Nat × Nat) →
    M (List Ex × List (Nat × Nat) × List (Nat × Nat))
  | [], _, ssa, labels => pure ([], ssa, labels)
  | ex :: input, n, ssa, labels => do
    let keep (e : Ex) (ssa : List (Nat × Nat)) := do
      let (code, r) ← dropLabels input (n + 1) ssa labels
      return (e :: code, r)
    match ex with
    | .mk .assign [.mk (.bindingid lhs) _, rhs] =>
      if (← getBinding lhs).isSsa then
        if (ssa.lookup lhs).isSome then throw .internal
        match ← isSsa rhs, rhs.head with
        | true, .bindingid r => match ssa.lookup r with
          | some i => dropLabels input n ((lhs, i) :: ssa) labels
          | none => throw .internal
        | _, _ => keep rhs ((lhs, n + 1) :: ssa)
      else keep ex ssa
    | .mk (.label id) _ => dropLabels input n ssa ((id, n + 1) :: labels)
    | .mk .tombstone _ => dropLabels input n ssa labels
    | _ => keep ex ssa

/-- `renumber_body(ctx, input_code, slot_rewrites)`

Julia source: JuliaLowering/src/linear_ir.jl:1249-1290 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# flisp: renumber-lambda, compact-ir
function renumber_body(ctx, input_code, slot_rewrites)
    # Step 1: Remove any assignments to SSA variables, record the indices of labels
    ssa_rewrites = Dict{IdTag,IdTag}()
    label_table = Dict{Int,Int}()
    code = SyntaxList()
    for ex in input_code
        k = head(ex)
        ex_out = nothing
        if k == :(=) && (b = get_binding(ctx, ex[1]); b.is_ssa || b.kind == :typevar)
            lhs_id = syntax_id(ex[1])
            @jl_assert(!haskey(ssa_rewrites, lhs_id),
                       (ex, "multiple assignments to ssavalue"))
            @jl_assert ctx.is_toplevel_thunk || b.kind !== :typevar binding_ex(ctx, b)
            if is_ssa(ctx, ex[2])
                # For SSA₁ = SSA₂, record that all uses of SSA₁ should be replaced by SSA₂
                ssa_rewrites[lhs_id] = ssa_rewrites[syntax_id(ex[2])]
            else
                # Otherwise, record which `code` index this SSA value refers to
                ssa_rewrites[lhs_id] = length(code) + 1
                ex_out = ex[2]
            end
        elseif k == :label
            label_table[syntax_id(ex)] = length(code) + 1
        elseif k == :tombstone
            # remove statement
        else
            ex_out = ex
        end
        if !isnothing(ex_out)
            push!(code, ex_out)
        end
    end

    # Step 2:
    # * Translate any SSA uses and labels into indices in the code table
    # * Translate locals into slot indices
    for i in 1:length(code)
        code[i] = _renumber(ctx, ssa_rewrites, slot_rewrites, label_table, code[i])
    end
    code
end
```
-/
def renumberBody (input : List Ex) (slotRewrites : List (Nat × Nat)) : M (List Ex) := do
  let (code, ssa, labels) ← dropLabels input 0 [] []
  renumberL ⟨ssa, slotRewrites, labels⟩ code

/-- A lambda before this pass: its bindings, the numbers of its arguments and of its other locals
that are not captured (in increasing order), and its body. -/
structure Lambda where
  bindings : List BInfo
  params : List Nat
  locals : List Nat
  body : Ex
  deriving Repr, Inhabited

/-- `compile_lambda(outer_ctx, ex)` up to the statement list, before `renumber_body`: the
statements with binding and label numbers, and the slots.

Julia source: JuliaLowering/src/linear_ir.jl:1302-1329 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function compile_lambda(outer_ctx, ex)
    k = head(ex)
    lbs = lambda_bindings(ex[1])
    lambda_args = ex[2]
    static_parameters = ex[3]
    ctx = LinearIRContext(
        outer_ctx, k === :toplevel_lambda, lbs)
    if numchildren(ex) == 5
        tmp = ssavar(ctx, ex[5], "rett")
        ctx.rettype_ssa[] = tmp
        compile(ctx, @ast(ctx, ex[5], [:(=) tmp ex[5]]), false, false)
    end
    for arg in children(lambda_args)
        head(arg) == :placeholder && continue
        @jl_assert head(arg) == :bindingid ex
        binfo = get_binding(ctx, arg)
        if binfo.is_assigned
            @jl_assert !haskey(ctx.argmap, binfo.id) ex arg
            ctx.argmap[binfo.id] = syntax_id(new_local_binding(ctx, binding_ex(ctx, binfo), binfo.name))
        end
    end
    compile_body(ctx, ex[4])
    for (id, remapped) in pairs(ctx.argmap)
        binding = binding_ex(ctx, id)
        local_slot = binding_ex(ctx, remapped)
        pushfirst!(ctx.code, @ast ctx binding [:(=) local_slot binding])
    end
    slots = Vector{Slot}()
```
-/
def compileLambdaBody (fuel : Nat) (lam : Lambda) : M (List Ex × List (Nat × Nat)) := do
  set ({ bindings := lam.bindings, locals := lam.locals } : St)
  for id in lam.params do
    if (← getBinding id).isAssigned then
      let tmp ← newLocalBinding
      modify fun s => { s with argmap := s.argmap ++ [(id, tmp)] }
  let code ← compileBody fuel lam.body
  let s ← get
  if s.argmap.length > 1 then throw .unsupported
  let code := s.argmap.map (fun (id, tmp) => .mk .assign [bid tmp, bid id]) ++ code
  let slots := lam.params ++ s.locals
  return (code, slots.zip (List.range' 1 slots.length))

/-- `compile_lambda(outer_ctx, ex)`: the statements of the `CodeInfo`. -/
def compileLambda (fuel : Nat) (lam : Lambda) : Except LErr (List Ex) :=
  (·.1) <$> (do
    let (code, slots) ← compileLambdaBody fuel lam
    renumberBody code slots : M (List Ex)).run {}

end JuliaLean.JuliaLowering.linear_ir
