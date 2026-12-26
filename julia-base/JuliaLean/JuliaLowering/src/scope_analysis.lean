import JuliaLean.JuliaLowering.src.bindings

/-!
Source-mirrored model of `JuliaLowering/src/scope_analysis.jl` at
66a914b83c971861d1ff169732955a965a517586: every name becomes a binding (local, global, argument,
static parameter or type variable), then each binding gets the facts that closure conversion uses.

* The input is a whole tree after desugaring, so the tree of any real Julia code can be used.
* `St` holds both contexts, `ScopeResolutionContext` and `VariableAnalysisContext`. The immutable
  fields of the second one, and its stacks, are the parameter `VCtx`.
* `defined` answers `is_defined_and_owned_global` for the module and name.
* A `LoweringError` has one short code per message. `LErr.internal` stands for a failed
  `@jl_assert` and for a missing key.
* The recursion takes fuel. Running out is `LErr.fuel`, never a Julia outcome.
* Left out: the warning about ambiguous locals (the flag that triggers it is kept).
-/

namespace JuliaLean.JuliaLowering.scope

/-- Julia source: JuliaLowering/src/scope_analysis.jl:2-26 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct ScopeInfo
    # index into ctx.scopes
    id::ScopeId
    # 0 if top-level thunk
    parent_id::ScopeId
    # Own ID if lambda, else some parent ID
    lambda_id::ScopeId
    # Tree introducing this scope
    node_id::SyntaxTree
    # True in the top-level scope, and any neutral scope nested within it not
    # protected by a hard scope.  Becomes soft if `ctx.enable_soft_scopes`.
    is_permeable::Bool
    # True for :method_defs and its non-lambda children where all new locals
    # should participate in standard scope resolution, but then be associated
    # with the top-level thunk by the end of this pass.
    is_lifted::Bool
    assignments::Dict{NameKey, SyntaxTree}
    # Map from variable names to binding IDs for resolution.  Includes all
    # locals, args, sparams, and explicit globals belonging to this scope.
    # Variables captured from an outer scope are not included.
    vars::Dict{NameKey,IdTag}
    # See `LambdaBindings`. Nothing if not a lambda scope.  This is the final
    # collecting place for locals going in to closure conversion.
    locals_capt::Union{Nothing, Dict{IdTag,Bool}}
end
```
`nodeIsToplevel` is `head(node_id) === :toplevel_lambda`, the only use of `node_id`. -/
structure ScopeInfo where
  id : Nat
  parentId : Nat
  lambdaId : Nat
  nodeIsToplevel : Bool
  isPermeable : Bool
  isLifted : Bool
  assignments : List (NameKey × Syn) := []
  vars : List (NameKey × Nat) := []
  localsCapt : Option (List (Nat × Bool)) := none
  deriving Repr, Inhabited

/-- `struct ClosureKey`

Julia source: JuliaLowering/src/scope_analysis.jl:671-674 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct ClosureKey
    binding::IdTag
    lam::ScopeId
end
```
-/
structure ClosureKey where
  binding : Nat
  lam : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `struct ClosureBindings`. A lambda is given by its scope.

Julia source: JuliaLowering/src/scope_analysis.jl:663-667 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct ClosureBindings
    name_stack::Vector{String}      # Names of functions the closure is nested within
    lambdas::Vector{LambdaBindings} # Bindings for each method of the closure
    capt_sp::Set{IdTag}
end
```
-/
structure ClosureBindings where
  nameStack : List String
  lambdas : List Nat := []
  captSp : List Nat := []
  deriving Repr, Inhabited

inductive LErr where
  | lowering (code : String)
  | internal
  | fuel
  deriving DecidableEq, Repr, Inhabited

/-- What a run reads and never changes. -/
structure Env where
  /-- `ctx.layer` -/
  ctxLayer : Nat
  enableSoftScopes : Bool
  /-- Pairs `(mod, name)` with `is_defined_and_owned_global(mod, name, ctx.world)`. -/
  defined : List (Nat × String)
  deriving Repr, Inhabited

structure St where
  bindings : List BindingInfo := []
  scopes : List ScopeInfo := []
  /-- `ctx.scope_stack`, innermost scope first. -/
  stack : List Nat := []
  /-- `mod` and `escaped !== nothing` of each layer. -/
  layers : List (Nat × Bool) := []
  layerIds : List (Nat × Nat) := []
  globals : List ((Nat × String) × Nat) := []
  spTypevars : List (Nat × Nat) := []
  tvDeps : List (Nat × List Nat) := []
  thisfunctionVar : List (Nat × Nat) := []
  closureBindings : List (ClosureKey × ClosureBindings) := []
  deriving Repr, Inhabited

abbrev M := StateT St (Except LErr)

def err (code : String) : M α := throw (.lowering code)
def internal : M α := throw .internal

/-- `x::T` or `d[k]` where the value has to be there. -/
def req : Option α → M α
  | some x => pure x
  | none => internal

/-- `bindings.info[id]` -/
def binfo (id : Nat) : M BindingInfo := do
  if id == 0 then internal else req ((← get).bindings[id - 1]?)

def modBinding (id : Nat) (f : BindingInfo → BindingInfo) : M Unit :=
  modify fun s => { s with bindings := s.bindings.modify (id - 1) f }

/-- `ctx.scopes[id]` -/
def scopeAt (id : Nat) : M ScopeInfo := do
  if id == 0 then internal else req ((← get).scopes[id - 1]?)

def modScope (id : Nat) (f : ScopeInfo → ScopeInfo) : M Unit :=
  modify fun s => { s with scopes := s.scopes.modify (id - 1) f }

/-- `_new_binding(bindings, srcref, name, kind; kws...)`. The caller gives the other fields.

Julia source: JuliaLowering/src/bindings.jl:125-133 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _new_binding(bindings::Bindings, srcref::SyntaxTree,
                      name::AbstractString, kind::Symbol; kws...)
    # A binding is only useful when it shows up in the tree, so create its tree
    # node eagerly and share it among uses (see `binding_ex`)
    bid = next_binding_id(bindings)
    ex = @mknode(srcref; value=bid, head=:bindingid, children=nothing)
    b = BindingInfo(bindings, name, kind, ex; kws...)
    return b
end
```
-/
def newBinding (b : BindingInfo) : M Nat := do
  let s ← get
  let id := s.bindings.length + 1
  set { s with bindings := s.bindings ++ [{ b with id }] }
  return id

/-- `syntax_id` of a `:bindingid`. -/
def syntaxId (e : Syn) : M Nat := if e.head = .bindingid then pure e.attr.id else internal

def layerMod (l : Nat) : M Nat := do return (← req (← get).layers[l]?).1
/-- `syntax_module(st)`

Julia source: base/syntax.jl:340-344 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function syntax_module(st::Syntax)
    st_mod = st.mod
    st_mod === nothing || return st_mod::Module
    syntax_module(st.context)
end
```
-/
def syntaxModule (e : Syn) : M Nat :=
  match e.attr.mod with
  | some m => pure m
  | none => layerMod e.attr.layer
/-- `is_base_layer(sc)` -/
def isBaseLayer (l : Nat) : M Bool := do return !(← req (← get).layers[l]?).2

/-- `ScopeInfo(ctx, parent_id, ex)`

Julia source: JuliaLowering/src/scope_analysis.jl:28-53 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function ScopeInfo(ctx, parent_id, ex::SyntaxTree)
    id = length(ctx.scopes) + 1
    k = head(ex)
    if parent_id == 0
        @jl_assert k === :lambda || k === :toplevel_lambda || k === :generated_lambda ex
        lambda_id = id
        is_permeable = k == :toplevel_lambda
        is_lifted = false
        lambda_bindings = Dict{IdTag, Bool}()
    else
        @jl_assert k === :lambda || k === :method_defs || k === :scope_block ex
        parent = ctx.scopes[parent_id]
        lambda_id = k === :lambda ? id : parent.lambda_id
        is_permeable = (k === :scope_block &&
            head(ex[1]) === :neutral_scope &&
            parent_id != 0 && parent.is_permeable)
        is_lifted = k === :method_defs ||
            (k !== :lambda && parent.is_lifted)
        lambda_bindings = k === :lambda ? Dict{IdTag, Bool}() : nothing
    end
    s = ScopeInfo(
        id, parent_id, lambda_id, ex, is_permeable, is_lifted,
        Dict{NameKey, SyntaxTree}(), Dict{NameKey,IdTag}(), lambda_bindings)
    push!(ctx.scopes, s)
    return s
end
```
-/
def newScope (parentId : Nat) (ex : Syn) : M Nat := do
  let id := (← get).scopes.length + 1
  let k := ex.head
  let s : ScopeInfo ← (do
    if parentId == 0 then
      if !(k == .lambda || k == .toplevelLambda || k == .generatedLambda) then internal
      else return { id, parentId, lambdaId := id, nodeIsToplevel := k == .toplevelLambda,
                    isPermeable := k == .toplevelLambda, isLifted := false, localsCapt := some [] }
    else
      if !(k == .lambda || k == .methodDefs || k == .scopeBlock) then internal
      else
        let parent ← scopeAt parentId
        let neutral := match ex.children with | c :: _ => c.head == .neutralScope | [] => false
        return { id, parentId, nodeIsToplevel := false
                 lambdaId := if k == .lambda then id else parent.lambdaId
                 isPermeable := k == .scopeBlock && neutral && parent.isPermeable
                 isLifted := k == .methodDefs || (k != .lambda && parent.isLifted)
                 localsCapt := if k == .lambda then some [] else none })
  modify fun st => { st with scopes := st.scopes ++ [s] }
  return id

/-- `needs_resolution(ex)`

Julia source: JuliaLowering/src/scope_analysis.jl:210-213 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function needs_resolution(ex)
    head(ex) === :identifier ||
        !is_leaf(ex) && !is_quoted(ex) && head(ex) !== :toplevel && head(ex) !== :module
end
```
-/
def needsResolution (e : Syn) : Bool :=
  e.head == .identifier ||
    (!e.isLeaf && !isQuoted e && e.head != .toplevel && e.head != .module_)

/-- `contains_softscope_marker(ex)`

Julia source: JuliaLowering/src/scope_analysis.jl:81-90 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function contains_softscope_marker(ex)
    head(ex) == :softscope && return true
    if needs_resolution(ex) &&
        !(head(ex) in (:scope_block, :lambda, :method_defs, :generated_lambda))
        for c in children(ex)
            contains_softscope_marker(c) && return true
        end
    end
    return false
end
```
-/
def containsSoftscopeMarker : Nat → Syn → Bool
  | 0, _ => false
  | n + 1, e => e.head == .softscope ||
    (needsResolution e &&
      !(e.head == .scopeBlock || e.head == .lambda || e.head == .methodDefs ||
        e.head == .generatedLambda) &&
      e.children.any (containsSoftscopeMarker n))

/-- `is_top_scope(scope)`

Julia source: JuliaLowering/src/scope_analysis.jl:92-96 @ 66a914b83c971861d1ff169732955a965a517586
```julia
top_scope(ctx) = ctx.scopes[1]
is_top_scope(scope::ScopeInfo) = scope.parent_id === 0
enclosing_lambda(ctx, scope::ScopeInfo) = ctx.scopes[scope.lambda_id]
parent(ctx, scope::ScopeInfo) = is_top_scope(scope) ? nothing :
    ctx.scopes[scope.parent_id]
```
-/
def ScopeInfo.isTop (s : ScopeInfo) : Bool := s.parentId == 0
def enclosingLambda (s : ScopeInfo) : M ScopeInfo := scopeAt s.lambdaId

/-- `add_lambda_local!(ctx, scope, b)`

Julia source: JuliaLowering/src/scope_analysis.jl:174-185 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function add_lambda_local!(ctx, scope::ScopeInfo, b)
    if b.kind === :global || b.is_ssa
        return
    end
    lam = scope.is_lifted ? top_scope(ctx) : enclosing_lambda(ctx, scope)
    b.kind == :typevar && @jl_assert scope.is_lifted binding_ex(ctx, b)
    @jl_assert !haskey(lam.locals_capt, b.id) (
        binding_ex(ctx, b), "adding lambda local twice")
    lam.locals_capt[b.id] = false
    b.lambda_id = lam.id
    nothing
end
```
-/
def addLambdaLocal (scope : Nat) (bid : Nat) : M Unit := do
  let b ← binfo bid
  if b.kind = .global || b.isSsa then return
  let s ← scopeAt scope
  let lam ← if s.isLifted then scopeAt 1 else enclosingLambda s
  if b.kind = .typevar && !s.isLifted then internal
  let lc ← req lam.localsCapt
  if (look lc bid).isSome then internal
  modScope lam.id fun l => { l with localsCapt := some (put lc bid false) }
  modBinding bid fun b => { b with lambdaId := lam.id }

/-- `get_global_binding!(ctx, ex)`

Julia source: JuliaLowering/src/scope_analysis.jl:143-150 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function get_global_binding!(ctx, ex)
    nk = NameKey(ex)
    mod = syntax_module(ex)
    is_internal = ex.context.internal || getmeta(ex, :is_internal, false)::Bool
    get!(ctx.globals, (mod, nk.name)) do
        _new_binding(ctx.bindings, ex, nk.name, :global; mod, is_internal).id
    end
end
```
-/
def getGlobalBinding (ex : Syn) : M Nat := do
  let mod ← syntaxModule ex
  match look (← get).globals (mod, ex.attr.str) with
  | some id => return id
  | none =>
    let id ← newBinding { id := 0, name := ex.attr.str, kind := .global, mod := some mod,
                          isInternal := ex.attr.internal }
    modify fun s => { s with globals := put s.globals (mod, ex.attr.str) id }
    return id

/-- `declare_in_scope!(ctx, scope, ex, bk; ...)`

Julia source: JuliaLowering/src/scope_analysis.jl:152-172 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function declare_in_scope!(ctx, scope::ScopeInfo, ex, bk::Symbol;
                           is_nospecialize::Bool=false,
                           is_specialize::Bool=false,
                           is_ambiguous_local::Bool=false)
    nk = NameKey(ex)
    if bk === :global
        bid = get_global_binding!(ctx, ex)
    else
        is_internal = ex.context.internal ||
            getmeta(ex, :is_internal, false)::Bool
        @jl_assert ex.mod === nothing ex
        bid = _new_binding(ctx.bindings, ex, nk.name, bk;
                         is_internal, is_nospecialize, is_specialize,
                         is_ambiguous_local).id
    end
    if !(ex.mod isa Module)
        scope.vars[nk] = bid
    end
    add_lambda_local!(ctx, scope, get_binding(ctx, bid))
    return bid
end
```
-/
def declareInScope (scope : Nat) (ex : Syn) (bk : Kind) (isNospecialize := false)
    (isSpecialize := false) (isAmbiguousLocal := false) : M Nat := do
  let bid ← if bk = .global then getGlobalBinding ex
    else if ex.attr.mod.isSome then internal
    else newBinding { id := 0, name := ex.attr.str, kind := bk, isInternal := ex.attr.internal,
                      isNospecialize, isSpecialize, isAmbiguousLocal,
                      isAlwaysDefined := bk = .argument }
  if ex.attr.mod.isNone then
    modScope scope fun s => { s with vars := put s.vars ex.nameKey bid }
  addLambdaLocal scope bid
  return bid

/-- `explicit_declare_in_scope!(ctx, scope, ex, new_k)`. The callers only use the result for static
parameters, where it is a number.

Julia source: JuliaLowering/src/scope_analysis.jl:105-140 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Declare `ex` in `scope`, unless a binding already exists with the same name in
# scope, or `ex` is pre-resolved.  Throw an error if a name conflict occurs.
# The rules for conflict: declaring a local (or global) twice with the same name
# is a no-op, but doing so with an argument or static parameter is an error.  A
# variable usually can't be two things in one scope, but flisp has quirks.
function explicit_declare_in_scope!(ctx, scope::ScopeInfo, ex, new_k::Symbol)
    if head(ex) === :placeholder
        return nothing
    elseif ex.mod isa Module
        new_k === :global || throw(LoweringError(
            ex, "cannot use GlobalRef as local identifier"))
        return nothing
    end
    bid = get(scope.vars, NameKey(ex), nothing)
    old_k = isnothing(bid) ? nothing : get_binding(ctx, bid).kind
    if isnothing(old_k)
        if new_k === :argument
            declare_in_scope!(ctx, scope, ex, :argument;
                              is_nospecialize=getmeta(ex, :nospecialize, false),
                              is_specialize=getmeta(ex, :specialize, false))
        else
            real_k = new_k === :destructured_arg ? :local : new_k
            declare_in_scope!(ctx, scope, ex, real_k)
        end
    elseif old_k === new_k
        (new_k === :global || new_k === :local) && return bid
        throw(LoweringError(ex, "function $(_var_str(new_k)) name not unique"))
    # See note in test/scopes.jl: "globals may overlap args or sparams"
    # elseif new_k === :global && old_k in (:argument, :static_parameter)
    #     declare_in_scope!(ctx, scope, ex, :global)
    else
        throw(LoweringError(ex, """
        $(_var_str(new_k)) name `$(NameKey(ex).name)` conflicts with an \
        existing $(_var_str(old_k)) from the same scope"""))
    end
end
```
-/
def explicitDeclareInScope (scope : Nat) (ex : Syn) (newK : Kind) : M (Option Nat) := do
  if ex.head = .placeholder then return none
  else if ex.attr.mod.isSome then
    if newK = .global then return none else err "globalref-local"
  match look (← scopeAt scope).vars ex.nameKey with
  | none =>
    if newK = .argument then
      return some (← declareInScope scope ex .argument ex.attr.nospecialize ex.attr.specialize)
    else
      return some (← declareInScope scope ex (if newK = .destructuredArg then .local_ else newK))
  | some bid =>
    let oldK := (← binfo bid).kind
    if oldK = newK then
      if newK = .global || newK = .local_ then return some bid
      else err "name-not-unique"
    else err "name-conflict"

/-- `resolve_name(ctx, ex; exclude_toplevel_globals)`: the binding of the name in the innermost scope
that has it, or `none`.

Julia source: JuliaLowering/src/scope_analysis.jl:216-235 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function resolve_name(ctx, ex; exclude_toplevel_globals=false)
    # TODO: probably want to cache these lookups
    nk = NameKey(ex)
    ex.mod isa Module || for sid in Iterators.reverse(ctx.scope_stack)
        bid = get(ctx.scopes[sid].vars, nk, nothing)
        isnothing(bid) && continue
        b = get_binding(ctx, bid)
        if b.kind === :typevar
            # only visible to lifted scopes in the same lambda (we should only
            # hit this when we filter sparams with `used_typevars`)
            s0 = ctx.scopes[ctx.scope_stack[end]]
            s0.is_lifted && ctx.scopes[sid].lambda_id == s0.lambda_id || continue
        end
        if !exclude_toplevel_globals || sid !== top_scope(ctx).id ||
            b.kind !== :global || head(top_scope(ctx).node_id) !== :toplevel_lambda
            return b
        end
    end
    return nothing
end
```
-/
def resolveName (ex : Syn) (excludeToplevelGlobals := false) : M (Option Nat) := do
  if ex.attr.mod.isSome then return none
  let st ← get
  go st.stack.head? ex.nameKey excludeToplevelGlobals st.stack
where
  go (cur : Option Nat) (nk : NameKey) (excl : Bool) : List Nat → M (Option Nat)
    | [] => pure none
    | sid :: rest => do
      let s ← scopeAt sid
      match look s.vars nk with
      | none => go cur nk excl rest
      | some bid =>
        let b ← binfo bid
        let hidden ← if b.kind = .typevar then do
            let s0 ← scopeAt (← req cur)
            pure !(s0.isLifted && s.lambdaId == s0.lambdaId)
          else pure false
        if hidden then go cur nk excl rest
        else
          let top ← scopeAt 1
          if !excl || sid != top.id || b.kind != .global || !top.nodeIsToplevel then
            return some bid
          else go cur nk excl rest

/-- `_typevar_refs!(out, ctx, ex)`

Julia source: JuliaLowering/src/scope_analysis.jl:237-246 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Collect typevar bindings referenced in `ex` (a resolved typevar bound)
function _typevar_refs!(out, ctx, ex)
    k = head(ex)
    if k == :bindingid
        b = get_binding(ctx, ex)
        b.kind === :typevar && !(b.id in out) && push!(out, b.id)
    elseif !is_leaf(ex) && needs_resolution(ex)
        foreach(e->_typevar_refs!(out, ctx, e), children(ex))
    end
end
```
-/
def typevarRefs : Nat → List Nat → Syn → M (List Nat)
  | 0, _, _ => throw .fuel
  | n + 1, out, ex => do
    if ex.head = .bindingid then
      let b ← binfo ex.attr.id
      return if b.kind = .typevar && !out.contains b.id then out ++ [b.id] else out
    else if !ex.isLeaf && needsResolution ex then
      ex.children.foldlM (typevarRefs n) out
    else return out

/-- `_record_layer!(ctx, ex)`

Julia source: JuliaLowering/src/scope_analysis.jl:248-252 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _record_layer!(ctx, ex)
    ex.context.layer isa ScopeLayer || return
    sl = ex.context.layer
    get!(ctx.layer_ids, sl, length(ctx.layer_ids)+1)
end
```
-/
def recordLayer (ex : Syn) : M Unit :=
  modify fun s => { s with layerIds := putNew s.layerIds ex.attr.layer (s.layerIds.length + 1) }

/-- `_find_scope_decls!(ctx, scope, ex)`: declare what `local` and `global` name, and collect the
assigned names, without going into inner scopes.

Julia source: JuliaLowering/src/scope_analysis.jl:254-292 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _find_scope_decls!(ctx, scope, ex)
    k = head(ex)
    _record_layer!(ctx, ex)
    if k === :local && head(ex[1]) === :identifier
        var_k = getmeta(ex, :is_destructured_arg, false) ?
            :destructured_arg : :local
        explicit_declare_in_scope!(ctx, scope, ex[1], var_k)
    elseif k === :global && head(ex[1]) === :identifier
        explicit_declare_in_scope!(ctx, scope, ex[1], :global)
    elseif k === :function_decl
        k1 = head(ex[1])
        if k1 === :identifier
            _record_layer!(ctx, ex[1])
            ex[1].mod isa Module && return
            get!(scope.assignments, NameKey(ex[1]), ex[1])
        else
            @jl_assert false (ex, "unknown kind in assignment")
        end
    elseif k === :(=) || k === :constdecl || k === :assign_or_constdecl_if_global
        k1 = head(ex[1])
        if k1 === :identifier
            _record_layer!(ctx, ex[1])
            ex[1].mod === nothing &&
                get!(scope.assignments, NameKey(ex[1]), ex[1])
        elseif k1 === :placeholder || k1 === :bindingid
            # nothing to declare
        else
            @jl_assert false (ex, "unknown kind in assignment")
        end
        if !(k == :constdecl && numchildren(ex) == 1)
            _find_scope_decls!(ctx, scope, ex[2])
        end
    elseif needs_resolution(ex) && k !== :scope_block && k !== :lambda && k !== :method_defs
        for e in children(ex)
            _find_scope_decls!(ctx, scope, e)
        end
    end
    nothing
end
```
-/
def findScopeDecls (scope : Nat) : Nat → Syn → M Unit
  | 0, _ => throw .fuel
  | n + 1, ex => do
    let k := ex.head
    recordLayer ex
    let addAssignment (e : Syn) : M Unit :=
      modScope scope fun s => { s with assignments := putNew s.assignments e.nameKey e }
    let generic : M Unit := do
      if needsResolution ex && k != .scopeBlock && k != .lambda && k != .methodDefs then
        for e in ex.children do findScopeDecls scope n e
    match k, ex.children with
    | .local_, c :: _ =>
      if c.head = .identifier then
        let varK := if ex.attr.isDestructuredArg then Kind.destructuredArg else .local_
        discard <| explicitDeclareInScope scope c varK
      else generic
    | .global, c :: _ =>
      if c.head = .identifier then discard <| explicitDeclareInScope scope c .global
      else generic
    | .functionDecl, c :: _ =>
      if c.head = .identifier then
        recordLayer c
        if c.attr.mod.isSome then return
        addAssignment c
      else internal
    | .assign, c :: cs | .constdecl, c :: cs | .assignOrConstdeclIfGlobal, c :: cs => do
      if c.head = .identifier then
        recordLayer c
        if c.attr.mod.isNone then addAssignment c
      else if c.head = .placeholder || c.head = .bindingid then pure ()
      else internal
      match cs with
      | [] => if k = .constdecl then return else internal
      | rhs :: _ => findScopeDecls scope n rhs
    | _, _ => generic

/-- `x < y` for `(nk.name, ctx.layer_ids[nk.layer])` -/
def keyLt (ids : List (Nat × Nat)) (x y : NameKey) : Bool :=
  x.name < y.name || (x.name == y.name && (look ids x.layer).getD 0 < (look ids y.layer).getD 0)

/-- The loop body of `enter_scope!` for one assigned name. -/
def resolveAssignment (env : Env) (isToplevelThunk : Bool) (scopeId : Nat) (vk : NameKey)
    (ex : Syn) : M Unit := do
  let scope ← scopeAt scopeId
  let hygienicToplevel := !(← isBaseLayer ex.attr.layer) && ex.attr.layer != env.ctxLayer
  match ← resolveName ex with
  | none =>
    if isToplevelThunk && !hygienicToplevel then
      discard <| declareInScope 1 ex .global
    else if scope.isPermeable && !hygienicToplevel &&
        env.defined.contains (← layerMod ex.attr.layer, vk.name) then
      if !env.enableSoftScopes then
        discard <| declareInScope scopeId ex .local_ (isAmbiguousLocal := true)
    else
      discard <| declareInScope scopeId ex .local_
  | some bid =>
    let b ← binfo bid
    if b.kind = .global then
      if isToplevelThunk then return
      if (← resolveName ex (excludeToplevelGlobals := true)).isSome then return
      if env.enableSoftScopes && scope.isPermeable && !hygienicToplevel then return
      discard <| declareInScope scopeId ex .local_ (isAmbiguousLocal := scope.isPermeable)
    else if b.kind = .staticParameter then err "assign-sparam"

/-- `enter_scope!(ctx, ex)`: a new scope with every name that `ex` declares or assigns in it. Returns
the number of the scope.

Julia source: JuliaLowering/src/scope_analysis.jl:294-377 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Produce a complete ScopeInfo and add it to the stack of active scopes.  This
# means finding all variables declared and used in the scope `ex` and generating
# the (identifier,layer)=>binding_id mapping `scope.vars`
function enter_scope!(ctx, ex)
    @jl_assert head(ex) in (:lambda, :scope_block, :method_defs, :toplevel_lambda,
                            :generated_lambda) ex
    # Note that generated functions produce lambdas with this false
    is_toplevel_thunk = head(ex) === :toplevel_lambda
    parent_id = (is_toplevel_thunk || isempty(ctx.scope_stack)) ?
        0 : ctx.scopes[ctx.scope_stack[end]].id
    scope = ScopeInfo(ctx, parent_id, ex)

    #---------------------------------------------------------------------------
    # Find explicit decls that may influence assignment assignment resolution
    if head(ex) in (:lambda, :toplevel_lambda, :generated_lambda)
        for c in children(ex[1])
            @jl_assert head(c) in (:identifier, :placeholder) c
            explicit_declare_in_scope!(ctx, scope, c, :argument)
        end
        for c in children(ex[2])
            head(c) === :placeholder && continue
            @jl_assert head(c) === :identifier c
            sp_id = explicit_declare_in_scope!(ctx, scope, c, :static_parameter)
            p = parent(ctx, scope)
            if !isnothing(p) # usually true, false for generated functions
                ctx.sp_typevars[sp_id] = p.vars[NameKey(c)]
            end
        end
        for c in children(ex)[3:end]
            _find_scope_decls!(ctx, scope, c)
        end
    else
        for c in children(ex)
            _find_scope_decls!(ctx, scope, c)
        end
    end
    push!(ctx.scope_stack, scope.id) # influences resolution below

    #---------------------------------------------------------------------------
    # Find assignment targets, possibly introducing implicit locals and globals
    for (vk, ex) in sort!(collect(scope.assignments);
                          by=x->let nk=x[1]; (nk.name, ctx.layer_ids[nk.layer]); end)
        @jl_assert ex.mod === nothing ex
        b = resolve_name(ctx, ex)
        if b === nothing
            sc = ex.context
            # Top-level assignments are locals in hygienic expansions.  We may
            # need to adjust this, as flisp makes them name-mangled globals.
            hygienic_toplevel = !is_base_layer(sc) && sc.layer !== ctx.layer
            if is_toplevel_thunk && !hygienic_toplevel
                # top-level assignments in no scope and no expansion
                declare_in_scope!(ctx, top_scope(ctx), ex, :global)
            elseif scope.is_permeable && !hygienic_toplevel &&
                is_defined_and_owned_global(
                    syntax_module(sc), Symbol(vk.name), ctx.world)
                # special soft scope rules: existing global variables are assigned to
                if !ctx.enable_soft_scopes
                    declare_in_scope!(ctx, scope, ex, :local; is_ambiguous_local=true)
                end
            else
                declare_in_scope!(ctx, scope, ex, :local)
            end
        elseif b.kind === :global
            # Assign to existing global if one of (1) we're at top level, (2)
            # the global is not from top level, (3) the global is from top level
            # but we're in a soft permeable scope
            sc = ex.context
            hygienic_toplevel = !is_base_layer(sc) && sc.layer !== ctx.layer
            if is_toplevel_thunk ||
                !isnothing(resolve_name(ctx, ex; exclude_toplevel_globals=true)) ||
                (ctx.enable_soft_scopes && scope.is_permeable && !hygienic_toplevel)
            else
                declare_in_scope!(ctx, scope, ex, :local;
                                  is_ambiguous_local=scope.is_permeable)
            end
        elseif b.kind === :static_parameter
            throw(LoweringError(ex, "cannot overwrite a static parameter"))
        elseif b.kind === :local || b.kind === :argument
            # unambiguous assignment to existing variable
        end
    end

    return scope
end
```
-/
def enterScope (env : Env) (fuel : Nat) (ex : Syn) : M Nat := do
  let isLam := ex.head == .lambda || ex.head == .toplevelLambda || ex.head == .generatedLambda
  if !(isLam || ex.head == .scopeBlock || ex.head == .methodDefs) then internal
  let isToplevelThunk := ex.head == .toplevelLambda
  let cur := (← get).stack.head?
  let parentId := if isToplevelThunk then 0 else cur.getD 0
  let scope ← newScope parentId ex
  if isLam then
    match ex.children with
    | args :: sps :: rest =>
      for c in args.children do
        discard <| explicitDeclareInScope scope c .argument
      for c in sps.children do
        if c.head = .placeholder then continue
        if c.head != .identifier then internal
        let spId ← req (← explicitDeclareInScope scope c .staticParameter)
        if parentId != 0 then
          let tv ← req (look (← scopeAt parentId).vars c.nameKey)
          modify fun s => { s with spTypevars := put s.spTypevars spId tv }
      for c in rest do findScopeDecls scope fuel c
    | _ => internal
  else
    for c in ex.children do findScopeDecls scope fuel c
  modify fun s => { s with stack := scope :: s.stack }
  let ids := (← get).layerIds
  let asgn := sortBy (fun x y => keyLt ids x.1 y.1) (← scopeAt scope).assignments
  for (vk, e) in asgn do
    resolveAssignment env isToplevelThunk scope vk e
  return scope

/-- `add_local_decls!(ctx, stmts, srcref, scope)`: the statements to add.

Julia source: JuliaLowering/src/scope_analysis.jl:379-388 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function add_local_decls!(ctx, stmts, srcref, scope)
    # Add local decls to start of block so that closure conversion can
    # initialize if necessary.
    for id in sort!(collect(values(scope.vars)))
        binfo = get_binding(ctx, id)
        if binfo.kind == :local
            push!(stmts, @ast ctx srcref [:local binding_ex(ctx, id)])
        end
    end
end
```
-/
def addLocalDecls (scope : Nat) : M (List Syn) := do
  let ids := sortBy (fun a b => decide (a < b)) ((← scopeAt scope).vars.map (·.2))
  let ids ← ids.filterM fun id => return (← binfo id).kind = .local_
  return ids.map fun id => node .local_ [bindingEx id]

def popScope : M Unit := modify fun s => { s with stack := s.stack.tail }

/-- The `:locals` branch of `_resolve_scopes`, after the names already seen. -/
def localsStmts (dict : Nat) : List String → List Nat → M (List Syn)
  | _, [] => pure []
  | seen, sid :: rest => do
    let vars := sortBy (fun a b => decide (a.2 < b.2)) (← scopeAt sid).vars
    let mut seen := seen
    let mut out := []
    for (nk, id) in vars do
      let b ← binfo id
      if b.kind = .global || b.isInternal || b.kind = .typevar || !(← isBaseLayer nk.layer) ||
          seen.contains b.name then continue
      seen := b.name :: seen
      out := out ++ [node .if_ [node .isdefined [bindingEx id],
        node .call [leaf .top "setindex!", bindingEx dict, bindingEx id, leaf .symbol b.name]]]
    return out ++ (← localsStmts dict seen rest)

def boolNode (b : Bool) : Syn := leaf .value (toString b)

/-- `_resolve_scopes(ctx, ex, scope)`. `scope` is `none` for the outermost call.

Julia source: JuliaLowering/src/scope_analysis.jl:390-659 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _resolve_scopes(ctx::ScopeResolutionContext, ex::SyntaxTree,
                         @nospecialize(scope::Union{Nothing, ScopeInfo}))
    k = head(ex)
    @jl_assert scope isa ScopeInfo || k === :lambda ||
        k === :toplevel_lambda || k === :generated_lambda ex
    if k == :identifier
        b = resolve_name(ctx, ex)
        # Unresolved names are assumed global
        if isnothing(b)
            b = get_binding(ctx, get_global_binding!(ctx, ex))
        end
        # Body-level @nospecialize sets :nospecialize metadata on identifiers.
        # Propagate this to the binding so the slot gets the nospecialize flag.
        if getmeta(ex, :nospecialize, false) && b.kind === :argument
            b.is_nospecialize = true
        end
        if getmeta(ex, :is_called, false)
            b.is_called = true
        end
        newleaf(ex, :bindingid, b.id)
    elseif k === :bindingid
        ex
    elseif k == :softscope
        newleaf(ex, :tombstone)
    elseif !needs_resolution(ex)
        ex
    elseif k == :local
        # Local declarations have a value of `nothing` according to flisp
        # lowering.
        # TODO: Should local decls be disallowed in value position?
        @ast ctx ex (::nothing)
    elseif k == :decl
        ex_out = mapchildren(e->_resolve_scopes(ctx, e, scope), ex)
        name = ex_out[1]
        if head(name) != :placeholder
            binfo = get_binding(ctx, name)
            if binfo.kind == :global && !is_top_scope(enclosing_lambda(ctx, scope))
                throw(LoweringError(ex, "type declarations for global variables must be at top level, not inside a function"))
            end
        end
        id = ex_out[1]
        if head(id) != :placeholder
            binfo = get_binding(ctx, id)
            if !isnothing(binfo.type) && binfo.kind !== :global
                throw(LoweringError(ex, "multiple type declarations found for `$(binfo.name)`"))
            end
            binfo.type = ex_out[2]
        end
        ex_out
    elseif k == :always_defined
        resolve_name(ctx, ex[1]).is_always_defined = true
        newleaf(ex, :tombstone)
    elseif k === :lambda || k === :toplevel_lambda || k === :generated_lambda
        # opaque closures are the exception
        # scope isa ScopeInfo && @jl_assert scope.is_lifted ex
        newscope = enter_scope!(ctx, ex)
        arg_bindings = _resolve_scopes(ctx, ex[1], newscope)
        sparam_bindings = SyntaxList()
        for sp in children(ex[2])
            head(sp) === :placeholder && continue
            push!(sparam_bindings, _resolve_scopes(ctx, sp, newscope))
        end
        self_id = if numchildren(arg_bindings) === 0
            0
        elseif getmeta(ex[1][1], :is_kwcall_self, false)
            syntax_id(arg_bindings[3])
        else
            syntax_id(arg_bindings[1])
        end
        body = _resolve_scopes(ctx, ex[3], newscope)
        body_stmts = SyntaxList()
        add_local_decls!(ctx, body_stmts, ex, newscope)
        thisfunction = get(ctx.thisfunction_var, newscope.id, nothing)
        if thisfunction !== nothing
            tfself = arg_bindings[1] # different from self_id in kw cases
            for i in eachindex(children(ex[1]))
                getmeta(ex[1][i], :thisfunction_original, false) &&
                    (tfself = arg_bindings[i])
            end
            push!(body_stmts, @ast ctx ex [:(=) thisfunction::bindingid tfself])
        end
        if head(body) == :block
            append!(body_stmts, children(body))
        else
            push!(body_stmts, body)
        end
        ret_var = numchildren(ex) == 4 ?
            _resolve_scopes(ctx, ex[4], newscope) : nothing
        pop!(ctx.scope_stack)
        @ast ctx ex [k
            LambdaBindings(self_id, newscope.id, newscope.locals_capt)::lambdabindings
            arg_bindings
            [:block sparam_bindings...]
            [:block body_stmts...]
            ret_var
        ]
    elseif k == :scope_block
        newscope = enter_scope!(ctx, ex)
        stmts = SyntaxList()
        add_local_decls!(ctx, stmts, ex, newscope)
        for e in children(ex)[2:end]
            push!(stmts, _resolve_scopes(ctx, e, newscope))
        end
        pop!(ctx.scope_stack)
        @ast ctx ex [:block stmts...]
    elseif k == :method_defs
        newscope = enter_scope!(ctx, ex)
        mname = _resolve_scopes(ctx, ex[1], scope)
        tvs = SyntaxList()
        for tv in children(ex[2]) # hack. flisp: replace-vars
            rhs = _resolve_scopes(ctx, tv[2], newscope)
            if head(tv[1]) === :placeholder
                @ast ctx tv [:(=) tv[1] rhs]
            else
                bid = declare_in_scope!(ctx, newscope, tv[1], :typevar)
                get_binding(ctx, bid).is_always_defined = true
                deps = Vector{IdTag}()
                _typevar_refs!(deps, ctx, rhs)
                isempty(deps) || (ctx.tv_deps[bid] = deps)
                push!(tvs, @ast ctx tv [:(=) binding_ex(ctx, bid) rhs])
            end
        end
        stmts = SyntaxList()
        add_local_decls!(ctx, stmts, ex, newscope)
        push!(stmts, _resolve_scopes(ctx, ex[3], newscope))
        pop!(ctx.scope_stack)
        @ast ctx ex [:method_defs mname [:block tvs...] [:block stmts...]]
    elseif k == :islocal
        e1 = ex[1]
        islocal = head(e1) == :identifier &&
            let b = resolve_name(ctx, e1)
                !isnothing(b) && b.kind !== :global
            end
        @ast ctx ex islocal::value
    elseif k == :isglobal
        e1 = ex[1]
        isglobal = head(e1) == :identifier &&
            let b = resolve_name(ctx, e1)
                isnothing(b) || b.kind === :global
            end
        @ast ctx ex isglobal::value
    elseif k == :locals
        stmts = SyntaxList()
        locals_dict = ssavar(ctx, ex, "locals_dict")
        push!(stmts, @ast ctx ex [:(=)
            locals_dict
            [:call
                [:call
                    "apply_type"::core
                    "Dict"::top
                    "Symbol"::core
                    "Any"::core
                ]
            ]
        ])
        seen = Set{String}()
        for sid in Iterators.reverse(ctx.scope_stack)
            for (nk, id) in sort!(collect(ctx.scopes[sid].vars); by=last)
                binfo = get_binding(ctx, id)
                # skip hygienic locals of macro expansions (TODO: would it be
                # more useful to return this layer's locals instead of the base
                # layer's?)
                if binfo.kind == :global || binfo.is_internal ||
                    binfo.kind == :typevar || nk.layer.escaped !== nothing ||
                    binfo.name in seen
                    continue
                end
                push!(seen, binfo.name)
                binding = binding_ex(ctx, id)
                push!(stmts, @ast ctx ex [:if
                    [:isdefined binding]
                    [:call
                        "setindex!"::top
                        locals_dict
                        binding
                        binfo.name::symbol
                    ]
                ])
            end
        end
        push!(stmts, locals_dict)
        @mknode(ex; head=:block, children=stmts)
    elseif k == :thisfunction
        scope::ScopeInfo
        lam = enclosing_lambda(ctx, scope)
        bid = get!(ctx.thisfunction_var, lam.id) do
            declare_in_scope!(ctx, lam, newsym(ctx, ex, ""), :local)
        end
        get_binding(ctx, bid).node_id
    elseif k == :assert
        etype = extension_type(ex)
        if etype == "require_existing_locals"
            for v in ex[2:end]
                b = resolve_name(ctx, v)
                if isnothing(b) || !(b.kind in (:local, :argument))
                    throw(LoweringError(v, "`outer` annotations must match with a local variable in an outer scope but no such variable was found"))
                end
            end
        elseif etype == "global_toplevel_only"
            if !is_top_scope(scope)
                e = ex[2][1]
                throw(LoweringError(e, "$(head(e)) is only allowed in global scope"))
            end
        elseif etype == "toplevel_only"
            if !is_top_scope(enclosing_lambda(ctx, scope))
                e = ex[2][1]
                throw(LoweringError(e, "this syntax is only allowed in top level code"))
            end
        else
            @jl_assert false (ex, "unknown syntax assertion")
        end
        newleaf(ex, :tombstone)
    elseif k === :relayered_global
        bid = get(scope.vars, NameKey(ex[1]), nothing)
        !isnothing(bid) && let b = get_binding(ctx, bid)
            b.kind !== :global && throw(LoweringError(ex, string(
                "unhygienic global name `$(NameKey(ex[1]).name)` conflicts ",
                "with an existing $(_var_str(b.kind))")))
        end
        newleaf(ex, :tombstone)
    elseif k == :function_decl
        resolved = mapchildren(e->_resolve_scopes(ctx, e, scope), ex)
        name = resolved[1]
        if head(name) == :bindingid
            bk = get_binding(ctx, name).kind
            if bk == :argument
                throw(LoweringError(name, "cannot add method to a function argument"))
            elseif bk == :global && !is_top_scope(enclosing_lambda(ctx, scope))
                throw(LoweringError(name, """
                    global method definition needs to be placed at the top \
                    level, or use `eval()`"""))
            end
        end
        resolved
    elseif k == :constdecl
        if !is_top_scope(enclosing_lambda(ctx, scope))
            throw(LoweringError(ex, "unsupported `const` inside function"))
        end
        resolved = mapchildren(e->_resolve_scopes(ctx, e, scope), ex)
        if head(resolved[1]) !== :placeholder
            @jl_assert head(resolved[1]) === :bindingid resolved
            if get_binding(ctx, syntax_id(resolved[1])).kind === :local
                throw(LoweringError(ex, "unsupported `const` declaration on local variable"))
            end
        end
        resolved
    elseif k == :assign_or_constdecl_if_global
        @jl_assert numchildren(ex) === 2 ex
        id = _resolve_scopes(ctx, ex[1], scope)
        assignment_kind =
            head(id) === :placeholder ||
            (get_binding(ctx, id).kind !== :global) ? :(=) : :constdecl
        @ast ctx ex _resolve_scopes(ctx, [assignment_kind ex[1] ex[2]], scope)
    elseif k === :global_if_global
        out = _resolve_scopes(ctx, ex[1], scope)
        get_binding(ctx, out).kind !== :global ? (@ast ctx ex (::tombstone)) :
            @ast ctx ex [:global out]
    else
        mapchildren(e->_resolve_scopes(ctx, e, scope), ex)
    end
end

function _resolve_scopes(ctx::ScopeResolutionContext, exs::AbstractVector, scope)
    out = SyntaxList()
    for e in exs
        push!(out, _resolve_scopes(ctx, e, scope))
    end
    out
end

```
-/
def resolveScopesRec (env : Env) : Nat → Option Nat → Syn → M Syn
  | 0, _, _ => throw .fuel
  | n + 1, scope?, ex => do
    let k := ex.head
    let isLam := k == .lambda || k == .toplevelLambda || k == .generatedLambda
    if scope?.isNone && !isLam then internal
    let scope := scope?.getD 0
    let rec? := resolveScopesRec env n scope?
    let mapchildren : M Syn := return .mk k ex.attr (← ex.children.mapM rec?)
    let inTopLambda : M Bool := do return (← enclosingLambda (← scopeAt scope)).isTop
    if k = .identifier then
      let bid ← match ← resolveName ex with
        | some b => pure b
        | none => getGlobalBinding ex
      if ex.attr.nospecialize && (← binfo bid).kind = .argument then
        modBinding bid fun b => { b with isNospecialize := true }
      if ex.attr.isCalled then modBinding bid fun b => { b with isCalled := true }
      return bindingEx bid
    else if k = .bindingid then return ex
    else if k = .softscope then return leaf .tombstone
    else if !needsResolution ex then return ex
    else match k, ex.children with
    | .local_, _ => return leaf .nothing
    | .decl, _ =>
      let exOut ← mapchildren
      match exOut.children with
      | name :: ty =>
        if name.head != .placeholder then
          let bid ← syntaxId name
          let b ← binfo bid
          if b.kind = .global && !(← inTopLambda) then err "global-type-decl"
          if b.type.isSome && b.kind != .global then err "multiple-type-decls"
          let ty ← req ty.head?
          modBinding bid fun b => { b with type := some ty }
        return exOut
      | [] => internal
    | .alwaysDefined, c :: _ =>
      let bid ← req (← resolveName c)
      modBinding bid fun b => { b with isAlwaysDefined := true }
      return leaf .tombstone
    | .lambda, args :: sps :: rest | .toplevelLambda, args :: sps :: rest
    | .generatedLambda, args :: sps :: rest => do
      let new ← enterScope env n ex
      let argB ← resolveScopesRec env n (some new) args
      let mut spB := []
      for sp in sps.children do
        if sp.head = .placeholder then continue
        spB := spB ++ [← resolveScopesRec env n (some new) sp]
      let selfId ← match args.children, argB.children with
        | a :: _, b :: bs =>
          if a.attr.isKwcallSelf then syntaxId (← req bs[1]?) else syntaxId b
        | _, _ => pure 0
      match rest with
      | bodyIn :: ret =>
        let body ← resolveScopesRec env n (some new) bodyIn
        let mut stmts ← addLocalDecls new
        match look (← get).thisfunctionVar new with
        | some tf =>
          let mut tfself ← req argB.children.head?
          for (a, b) in args.children.zip argB.children do
            if a.attr.thisfunctionOriginal then tfself := b
          stmts := stmts ++ [node .assign [bindingEx tf, tfself]]
        | none => pure ()
        if body.head = .block then stmts := stmts ++ body.children
        else stmts := stmts ++ [body]
        let ret ← match ret with
          | [r] => pure [← resolveScopesRec env n (some new) r]
          | _ => pure []
        popScope
        return node k ([Syn.mk .lambdabindings { leaf := true, id := new, self := selfId } [], argB,
          node .block spB, node .block stmts] ++ ret)
      | [] => internal
    | .scopeBlock, _ :: cs =>
      let new ← enterScope env n ex
      let decls ← addLocalDecls new
      let stmts ← cs.mapM (resolveScopesRec env n (some new))
      popScope
      return node .block (decls ++ stmts)
    | .methodDefs, name :: tvsIn :: body :: _ =>
      let new ← enterScope env n ex
      let mname ← rec? name
      let mut tvs := []
      for tv in tvsIn.children do
        match tv.children with
        | t :: r :: _ =>
          let rhs ← resolveScopesRec env n (some new) r
          if t.head != .placeholder then
            let bid ← declareInScope new t .typevar
            modBinding bid fun b => { b with isAlwaysDefined := true }
            let deps ← typevarRefs n [] rhs
            if !deps.isEmpty then modify fun s => { s with tvDeps := put s.tvDeps bid deps }
            tvs := tvs ++ [node .assign [bindingEx bid, rhs]]
        | _ => internal
      let decls ← addLocalDecls new
      let body ← resolveScopesRec env n (some new) body
      popScope
      return node .methodDefs [mname, node .block tvs, node .block (decls ++ [body])]
    | .islocal, e1 :: _ =>
      if e1.head != .identifier then return boolNode false
      match ← resolveName e1 with
      | some b => return boolNode ((← binfo b).kind != .global)
      | none => return boolNode false
    | .isglobal, e1 :: _ =>
      if e1.head != .identifier then return boolNode false
      match ← resolveName e1 with
      | some b => return boolNode ((← binfo b).kind = .global)
      | none => return boolNode true
    | .locals, _ =>
      let dict ← newBinding { id := 0, name := "locals_dict", kind := .local_, isSsa := true,
                              isInternal := true, isAlwaysDefined := true }
      let stmts ← localsStmts dict [] (← get).stack
      return node .block ([node .assign [bindingEx dict, node .call [node .call
        [leaf .core "apply_type", leaf .top "Dict", leaf .core "Symbol", leaf .core "Any"]]]] ++
        stmts ++ [bindingEx dict])
    | .thisfunction, _ =>
      let lam ← enclosingLambda (← scopeAt scope)
      match look (← get).thisfunctionVar lam.id with
      | some bid => return bindingEx bid
      | none =>
        let mod ← syntaxModule ex
        let layer := (← get).layers.length
        modify fun s => { s with layers := s.layers ++ [(mod, false)] }
        let sym : Syn := .mk .identifier { ex.attr with str := "", layer, internal := true,
                                                        leaf := true, mod := none } []
        let bid ← declareInScope lam.id sym .local_
        modify fun s => { s with thisfunctionVar := put s.thisfunctionVar lam.id bid }
        return bindingEx bid
    | .assert, etype :: rest =>
      if etype.attr.str == "require_existing_locals" then
        for v in rest do
          match ← resolveName v with
          | none => err "outer"
          | some b =>
            let kind := (← binfo b).kind
            if !(kind = .local_ || kind = .argument) then err "outer"
      else if etype.attr.str == "global_toplevel_only" then
        if !(← scopeAt scope).isTop then err "global-scope-only"
      else if etype.attr.str == "toplevel_only" then
        if !(← inTopLambda) then err "toplevel-only"
      else internal
      return leaf .tombstone
    | .relayeredGlobal, c :: _ =>
      match look (← scopeAt scope).vars c.nameKey with
      | some bid => if (← binfo bid).kind != .global then err "unhygienic-global"
      | none => pure ()
      return leaf .tombstone
    | .functionDecl, _ =>
      let resolved ← mapchildren
      match resolved.children with
      | name :: _ =>
        if name.head = .bindingid then
          let bk := (← binfo name.attr.id).kind
          if bk = .argument then err "method-on-argument"
          else if bk = .global && !(← inTopLambda) then err "global-method-in-function"
        return resolved
      | [] => internal
    | .constdecl, _ => constdecl inTopLambda mapchildren
    | .assignOrConstdeclIfGlobal, [e1, e2] =>
      let id ← rec? e1
      let isAssign ← if id.head = .placeholder then pure true
        else pure <|  (← binfo (← syntaxId id)).kind != .global
      let children : M (List Syn) := return [← rec? e1, ← rec? e2]
      if isAssign then return node .assign (← children)
      else constdecl inTopLambda (return node .constdecl (← children))
    | .globalIfGlobal, c :: _ =>
      let out ← rec? c
      if (← binfo (← syntaxId out)).kind != .global then return leaf .tombstone
      else return node .global [out]
    | .alwaysDefined, _ | .lambda, _ | .toplevelLambda, _ | .generatedLambda, _ | .scopeBlock, _
    | .methodDefs, _ | .islocal, _ | .isglobal, _ | .assert, _ | .relayeredGlobal, _
    | .assignOrConstdeclIfGlobal, _ | .globalIfGlobal, _ => internal
    | _, _ => mapchildren
where
  constdecl (inTopLambda : M Bool) (mapchildren : M Syn) : M Syn := do
    if !(← inTopLambda) then err "const-in-function"
    let resolved ← mapchildren
    match resolved.children with
    | name :: _ =>
      if name.head != .placeholder then
        if (← binfo (← syntaxId name)).kind = .local_ then err "const-local"
      return resolved
    | [] => internal

/-! ### Variable analysis -/

/-- The immutable fields of `VariableAnalysisContext`, and its three stacks. They are balanced: each
`push!` is undone by the same call. `lam` is `lambda_bindings.scope_id`.

Julia source: JuliaLowering/src/scope_analysis.jl:679-695 @ 66a914b83c971861d1ff169732955a965a517586
```julia
mutable struct VariableAnalysisContext <: AbstractLoweringContext
    const layer::ScopeLayer
    const bindings::Bindings
    const scopes::Vector{ScopeInfo}
    const lambda_bindings::LambdaBindings
    const lifted::Bool
    # Stack of method definitions for closure naming
    const method_def_stack::Vector{SyntaxTree}
    const closure_key_stack::Vector{ClosureKey}
    # Collection of information about each closure, principally which methods
    # are part of the closure (and hence captures).
    const closure_bindings::Dict{ClosureKey,ClosureBindings}
    const sp_typevars::Dict{IdTag, IdTag}
    const tv_deps::Dict{IdTag, Vector{IdTag}}
    # Prevents infinite loops when analyzing a binding's type
    const types_in_analysis::Set{IdTag}
end
```
-/
structure VCtx where
  lam : Nat
  lifted : Bool
  methodDefStack : List Syn := []
  closureKeyStack : List ClosureKey := []
  typesInAnalysis : List Nat := []
  deriving Repr, Inhabited

def bindingsOf (scope : Nat) : M (List (Nat × Bool)) := do req (← scopeAt scope).localsCapt

/-- `ensure_captured!(ctx, b, scope)`. The fuel bounds the depth of nested lambdas.

Julia source: JuliaLowering/src/scope_analysis.jl:187-208 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function ensure_captured!(
    ctx, b, scope::ScopeInfo=ctx.scopes[ctx.lambda_bindings.scope_id])
    if b.kind === :global || b.kind === :typevar || b.is_ssa
        return
    elseif ctx.lifted && b.lambda_id == top_scope(ctx).id
        # Not quite correct w.r.t. recursion, but as good as flisp
        # `function g(::Val{x->2x}) end`
        return
    end
    lam = enclosing_lambda(ctx, scope)
    if !haskey(lam.locals_capt, b.id)
        # assert is opaque closure, or b not static_parameter
        b.is_captured = true
        lam.locals_capt[b.id] = true
        s2 = parent(ctx, lam)
        @jl_assert !isnothing(s2) (
            binding_ex(ctx, b),
            "tried to capture local before declaration in any parent")
        ensure_captured!(ctx, b, s2)
    end
    nothing
end
```
-/
def ensureCaptured (c : VCtx) (bid : Nat) : Nat → Nat → M Unit
  | 0, _ => throw .fuel
  | n + 1, scope => do
    let b ← binfo bid
    if b.kind = .global || b.kind = .typevar || b.isSsa then return
    else if c.lifted && b.lambdaId == 1 then return
    let lam ← enclosingLambda (← scopeAt scope)
    let lc ← req lam.localsCapt
    if (look lc bid).isSome then return
    modBinding bid fun b => { b with isCaptured := true }
    modScope lam.id fun l => { l with localsCapt := some (put lc bid true) }
    if lam.isTop then internal
    ensureCaptured c bid n lam.parentId

/-- `init_closure_bindings!(ctx, fname)`

Julia source: JuliaLowering/src/scope_analysis.jl:697-711 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function init_closure_bindings!(ctx, fname)
    bid = syntax_id(fname)
    ck = closure_key(ctx, fname)
    @jl_assert get_binding(ctx, bid).kind === :local fname
    get!(ctx.closure_bindings, ck) do
        name_stack = Vector{String}()
        for parentname in ctx.method_def_stack
            if head(parentname) == :bindingid
                push!(name_stack, get_binding(ctx, parentname).name)
            end
        end
        push!(name_stack, get_binding(ctx, bid).name)
        ClosureBindings(name_stack)
    end
end
```
-/
def initClosureBindings (c : VCtx) (fname : Syn) : M ClosureKey := do
  let bid ← syntaxId fname
  let ck : ClosureKey := ⟨bid, c.lam⟩
  let b ← binfo bid
  if b.kind != .local_ then internal
  if (look (← get).closureBindings ck).isNone then
    let names ← (c.methodDefStack.filter (·.head == .bindingid)).mapM fun e =>
      return (← binfo e.attr.id).name
    modify fun s => { s with
      closureBindings := put s.closureBindings ck { nameStack := names ++ [b.name] } }
  return ck

/-- `static_eval_disallowed_binding(ctx, ex)`: whether there is one.

Julia source: JuliaLowering/src/scope_analysis.jl:713-736 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# sparams, globals, and top-level locals interpolated into global methods are OK
# (the last may or may not work intentionally)
function static_eval_disallowed_binding(ctx, ex)
    k = head(ex)
    if k == :bindingid
        b = get_binding(ctx, syntax_id(ex))
        if b.kind != :global && b.kind != :static_parameter
            lam = ctx.scopes[ctx.lambda_bindings.scope_id]
            if is_top_scope(lam) ||
                !(b.lambda_id == top_scope(ctx).id &&
                enclosing_lambda(ctx, parent(ctx, lam)).id == top_scope(ctx).id)
                return ex
            end
        end
    elseif !is_leaf(ex) && !is_quoted(ex)
        for e in children(ex)
            r = static_eval_disallowed_binding(ctx, e)
            if !isnothing(r)
                return r
            end
        end
    end
    return nothing
end
```
-/
def staticEvalDisallowed (c : VCtx) : Nat → Syn → M Bool
  | 0, _ => throw .fuel
  | n + 1, ex => do
    if ex.head = .bindingid then
      let b ← binfo ex.attr.id
      if b.kind != .global && b.kind != .staticParameter then
        let lam ← scopeAt c.lam
        if lam.isTop then return true
        if b.lambdaId != 1 then return true
        return (← enclosingLambda (← scopeAt lam.parentId)).id != 1
      return false
    else if !ex.isLeaf && !isQuoted ex then ex.children.anyM (staticEvalDisallowed c n)
    else return false

/-- `add_assign!(b)`

Julia source: JuliaLowering/src/scope_analysis.jl:738-741 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function add_assign!(b::BindingInfo)
    b.is_assigned_once = !b.is_assigned
    b.is_assigned = true
end
```
-/
def addAssign (b : BindingInfo) : BindingInfo :=
  { b with isAssignedOnce := !b.isAssigned, isAssigned := true }

/-- The `while` loop of `expand_captured_sp_deps!`. `todo` has the last element first. -/
def expandSpLoop (c : VCtx) (ck : ClosureKey) : Nat → List Nat → List Nat → M Unit
  | 0, _, _ => throw .fuel
  | _ + 1, _, [] => pure ()
  | n + 1, sps, sp :: todo => do
    let owner ← scopeAt (← binfo sp).lambdaId
    let st ← get
    let deps := (look st.tvDeps (← req (look st.spTypevars sp))).getD []
    let mut sps := sps
    let mut todo := todo
    for depTv in deps do
      let ids ← ((← req owner.localsCapt).map (·.1)).filterM fun id =>
        return (← binfo id).kind = .staticParameter && (look st.spTypevars id).getD 0 == depTv
      match ids with
      | [] => err "sparam-bounds-capture"
      | depSp :: _ =>
        if sps.contains depSp then continue
        sps := depSp :: sps
        modify fun s => { s with closureBindings := s.closureBindings.map fun (k, cb) =>
          if k = ck then (k, { cb with captSp := ins cb.captSp depSp }) else (k, cb) }
        ensureCaptured c depSp ((← get).scopes.length + 1) c.lam
        todo := depSp :: todo
    expandSpLoop c ck n sps todo

/-- `expand_captured_sp_deps!(ctx, cb)`

Julia source: JuliaLowering/src/scope_analysis.jl:743-774 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# When a closure captures `T` and `T`'s typevar bound references `S`, it must
# capture `S` too
function expand_captured_sp_deps!(ctx, cb::ClosureBindings)
    sps = copy(cb.capt_sp)
    for lb in cb.lambdas, (id, is_capt) in lb.locals_capt
        is_capt && get_binding(ctx, id).kind === :static_parameter && push!(sps, id)
    end
    todo = collect(sps)
    while !isempty(todo)
        sp = pop!(todo)
        owner = ctx.scopes[get_binding(ctx, sp).lambda_id]
        for dep_tv in get(ctx.tv_deps, ctx.sp_typevars[sp], ())
            # The sparam for dep_tv in the same lambda that owns `sp`
            dep_sp = nothing
            for id in keys(owner.locals_capt)
                b = get_binding(ctx, id)
                if b.kind === :static_parameter &&
                        get(ctx.sp_typevars, b.id, IdTag(0)) == dep_tv
                    dep_sp = id
                    break
                end
            end
            isnothing(dep_sp) && throw(LoweringError(
                binding_ex(ctx, dep_tv), "unimplemented capture in sparam bounds"))
            dep_sp in sps && continue
            push!(sps, dep_sp)
            push!(cb.capt_sp, dep_sp)
            ensure_captured!(ctx, get_binding(ctx, dep_sp))
            push!(todo, dep_sp)
        end
    end
end
```
-/
def expandCapturedSpDeps (c : VCtx) (ck : ClosureKey) : M Unit := do
  let cb ← req (look (← get).closureBindings ck)
  let mut sps := cb.captSp
  for lb in cb.lambdas do
    for (id, isCapt) in ← bindingsOf lb do
      if isCapt && (← binfo id).kind = .staticParameter then sps := ins sps id
  expandSpLoop c ck ((← get).bindings.length + 1) sps sps

/-- `analyze_variables!(ctx, ex)`

Julia source: JuliaLowering/src/scope_analysis.jl:785-916 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Update ctx.bindings metadata based on binding usage
function analyze_variables!(ctx, ex)
    k = head(ex)
    if k == :bindingid
        b = get_binding(ctx, ex)
        b.is_read = true
        # The type of typed locals is invisible in the previous pass,
        # but is filled in here.
        ensure_captured!(ctx, b)
        @jl_assert (b.kind === :global || b.kind === :typevar || b.is_ssa ||
            haskey(ctx.lambda_bindings.locals_capt, b.id) ||
            (ctx.lifted && b.lambda_id == top_scope(ctx).id)) ex binding_ex(ctx, b.id)
        if b.kind === :static_parameter && ctx.lifted
            cb = current_closure_bindings(ctx)
            isnothing(cb) || push!(cb.capt_sp, b.id)
        end
        if (b.kind === :local || b.kind === :argument) && !isnothing(b.type) &&
            !(b.id in ctx.types_in_analysis)
            push!(ctx.types_in_analysis, b.id)
            analyze_variables!(ctx, binding_type_ex(ctx, b))
            delete!(ctx.types_in_analysis, b.id)
        end
    elseif k == :identifier
        @jl_assert false ex
    elseif !needs_resolution(ex)
        return
    elseif k == :static_eval || k == :foreignsymbol
        badvar = static_eval_disallowed_binding(ctx, ex[1])
        if !isnothing(badvar)
            default = k == :foreignsymbol ?
                "function name and library expression" : "syntax"
            name_hint = getmeta(ex, :name_hint, default)::String
            throw(LoweringError(badvar, "$(name_hint) cannot reference local variable"))
        end
        analyze_variables!(ctx, ex[1])
        return
    elseif k == :local || k == :global
        # Presence of BindingId within local/global is ignored.
        return
    elseif k == :(=)
        lhs = ex[1]
        if head(lhs) != :placeholder
            b = get_binding(ctx, lhs)
            add_assign!(b)
            ensure_captured!(ctx, b)
            if !isnothing(b.type)
                # Assignments introduce a variable's type later during closure
                # conversion, but we must model that explicitly here.
                analyze_variables!(ctx, binding_type_ex(ctx, b))
            end
        end
        analyze_variables!(ctx, ex[2])
    elseif k == :function_decl
        name = ex[1]
        b = get_binding(ctx, name)
        if b.kind === :local
            init_closure_bindings!(ctx, name)
        end
        add_assign!(b)
    elseif k == :function_type
        if head(ex[1]) != :bindingid || get_binding(ctx, ex[1]).kind !== :local
            analyze_variables!(ctx, ex[1])
        end
    elseif k == :constdecl && numchildren(ex) == 2
        if head(ex[1]) !== :placeholder
            b = get_binding(ctx, ex[1])
            b.is_const = true
            add_assign!(b)
        end
        analyze_variables!(ctx, ex[2])
    elseif k == :call
        name = ex[1]
        if head(name) == :bindingid
            get_binding(ctx, name).is_called = true
        end
        foreach(e->analyze_variables!(ctx, e), children(ex))
    elseif k == :method_defs
        push!(ctx.method_def_stack, ex[1])
        is_closure = head(ex[1]) == :bindingid &&
            get_binding(ctx, ex[1]).kind === :local
        ctx2 = VariableAnalysisContext(
            ctx.layer, ctx.bindings, ctx.scopes,
            ctx.lambda_bindings, true, ctx.method_def_stack,
            ctx.closure_key_stack,
            ctx.closure_bindings, ctx.sp_typevars, ctx.tv_deps,
            ctx.types_in_analysis)
        if is_closure
            push!(ctx.closure_key_stack, closure_key(ctx2, ex[1]))
            cb = init_closure_bindings!(ctx2, ex[1])
        end
        analyze_variables!(ctx2, ex[2])
        analyze_variables!(ctx2, ex[3])
        if is_closure
            # All captures are known now; close them over typevar-bound deps
            expand_captured_sp_deps!(ctx2, cb)
            pop!(ctx.closure_key_stack)
        end
        pop!(ctx.method_def_stack)
    elseif k == :_opaque_closure
        name = ex[1]
        init_closure_bindings!(ctx, name)
        push!(ctx.method_def_stack, name)
        push!(ctx.closure_key_stack, closure_key(ctx, ex[1]))
        analyze_variables!(ctx, ex[2])
        analyze_variables!(ctx, ex[3])
        analyze_variables!(ctx, ex[4])
        analyze_variables!(ctx, ex[9])
        pop!(ctx.method_def_stack)
        pop!(ctx.closure_key_stack)
    elseif k === :lambda || k === :toplevel_lambda || k === :generated_lambda
        lbs = lambda_bindings(ex[1])
        if !isempty(ctx.closure_key_stack)
            # Record all lambdas for the same closure type in one place
            ck = last(ctx.closure_key_stack)
            if get_binding(ctx, ck.binding).kind === :local
                push!(ctx.closure_bindings[ck].lambdas, lbs)
            end
        end
        let ctx2 = VariableAnalysisContext(
            ctx.layer, ctx.bindings, ctx.scopes,
            lbs, false, ctx.method_def_stack,
            ctx.closure_key_stack, ctx.closure_bindings,
            ctx.sp_typevars, ctx.tv_deps, ctx.types_in_analysis)
            foreach(e->analyze_variables!(ctx2, e), ex[4:end])
        end
    else
        for e in children(ex)
            analyze_variables!(ctx, e)
        end
    end
    nothing
end
```
-/
def analyzeVariables : Nat → VCtx → Syn → M Unit
  | 0, _, _ => throw .fuel
  | n + 1, c, ex => do
    let k := ex.head
    let capture (bid : Nat) : M Unit := do
      ensureCaptured c bid ((← get).scopes.length + 1) c.lam
    let lambda (e : Syn) : M Unit := do
      match e.children with
      | lbs :: _ :: _ :: rest =>
        match c.closureKeyStack with
        | ck :: _ =>
          if (← binfo ck.binding).kind = .local_ then
            let cb ← req (look (← get).closureBindings ck)
            let cb := { cb with lambdas := cb.lambdas ++ [lbs.attr.id] }
            modify fun s => { s with closureBindings := put s.closureBindings ck cb }
        | [] => pure ()
        for e in rest do
          analyzeVariables n { c with lam := lbs.attr.id, lifted := false } e
      | _ => internal
    if k = .bindingid then
      let bid := ex.attr.id
      modBinding bid fun b => { b with isRead := true }
      capture bid
      let b ← binfo bid
      if !(b.kind = .global || b.kind = .typevar || b.isSsa ||
          (look (← bindingsOf c.lam) bid).isSome || (c.lifted && b.lambdaId == 1)) then internal
      if b.kind = .staticParameter && c.lifted then
        match c.closureKeyStack with
        | ck :: _ => modify fun s => { s with closureBindings := s.closureBindings.map fun (k, cb) =>
            if k = ck then (k, { cb with captSp := ins cb.captSp bid }) else (k, cb) }
        | [] => pure ()
      if b.kind = .local_ || b.kind = .argument then
        if let some ty := b.type then
          if !c.typesInAnalysis.contains bid then
            analyzeVariables n { c with typesInAnalysis := bid :: c.typesInAnalysis } ty
    else if k = .identifier then internal
    else if !needsResolution ex then return
    else match k, ex.children with
    | .staticEval, e :: _ | .foreignsymbol, e :: _ => do
      if ← staticEvalDisallowed c n e then err "static-eval-local"
      analyzeVariables n c e
    | .local_, _ | .global, _ => return
    | .assign, lhs :: rhs :: _ =>
      if lhs.head != .placeholder then
        let bid ← syntaxId lhs
        discard <| binfo bid
        modBinding bid addAssign
        capture bid
        if let some ty := (← binfo bid).type then analyzeVariables n c ty
      analyzeVariables n c rhs
    | .functionDecl, name :: _ =>
      let bid ← syntaxId name
      if (← binfo bid).kind = .local_ then discard <| initClosureBindings c name
      modBinding bid addAssign
    | .functionType, e :: _ =>
      let loc ← if e.head != .bindingid then pure false else pure <| (← binfo e.attr.id).kind = .local_
      if !loc then analyzeVariables n c e
    | .constdecl, [lhs, rhs] =>
      if lhs.head != .placeholder then
        let bid ← syntaxId lhs
        discard <| binfo bid
        modBinding bid fun b => addAssign { b with isConst := true }
      analyzeVariables n c rhs
    | .call, name :: _ =>
      if name.head = .bindingid then
        discard <| binfo name.attr.id
        modBinding name.attr.id fun b => { b with isCalled := true }
      for e in ex.children do analyzeVariables n c e
    | .methodDefs, name :: tvs :: body :: _ =>
      let c2 := { c with lifted := true, methodDefStack := c.methodDefStack ++ [name] }
      let isClosure ← if name.head != .bindingid then pure false
        else pure <| (← binfo name.attr.id).kind = .local_
      let c2 ← if isClosure then do
          let ck ← initClosureBindings c2 name
          pure { c2 with closureKeyStack := ck :: c.closureKeyStack }
        else pure c2
      analyzeVariables n c2 tvs
      analyzeVariables n c2 body
      if isClosure then expandCapturedSpDeps c2 ⟨name.attr.id, c.lam⟩
    | .opaqueClosure, [name, a, b, d, _, _, _, _, lam] =>
      let ck ← initClosureBindings c name
      let c2 := { c with methodDefStack := c.methodDefStack ++ [name],
                         closureKeyStack := ck :: c.closureKeyStack }
      for e in [a, b, d, lam] do analyzeVariables n c2 e
    | .lambda, _ | .toplevelLambda, _ | .generatedLambda, _ => lambda ex
    | .staticEval, _ | .foreignsymbol, _ | .assign, _ | .functionDecl, _ | .functionType, _
    | .methodDefs, _ | .opaqueClosure, _ | .call, _ => internal
    | _, _ => for e in ex.children do analyzeVariables n c e

/-- Fuel for every pass. A run on a tree of depth `d` uses about `2d`. -/
def defaultFuel : Nat := 20000

/-- `resolve_scopes(ctx, ex)` with the name resolution only.

Julia source: JuliaLowering/src/scope_analysis.jl:930-937 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function resolve_scopes(ctx::ScopeResolutionContext, ex)
    if !(head(ex) in (:lambda, :toplevel_lambda, :generated_lambda))
        # Wrap in a top level thunk if we're not already expanding a lambda.
        # (Maybe this should be done elsewhere?)
        ex = @ast ctx ex [:toplevel_lambda [:block] [:block] ex]
    end
    _resolve_scopes(ctx, ex, nothing)
end
```
-/
def resolveOnly (env : Env) (fuel : Nat) (ex : Syn) : M Syn :=
  let ex := if ex.head == .lambda || ex.head == .toplevelLambda || ex.head == .generatedLambda
    then ex else node .toplevelLambda [node .block [], node .block [], ex]
  resolveScopesRec env fuel none ex

end JuliaLean.JuliaLowering.scope
