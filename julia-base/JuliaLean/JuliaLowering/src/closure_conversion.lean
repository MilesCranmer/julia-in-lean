import JuliaLean.JuliaLowering.src.binding_analysis

/-!
Source-mirrored model of `JuliaLowering/src/closure_conversion.jl` at
66a914b83c971861d1ff169732955a965a517586: local functions become structs with one field for each
captured variable, variables that need it get a `Core.Box`, and assignments to typed or global
variables get their conversions.

* The input is the tree that `resolveScopes` returns, in the same state `St`.
* `CSt` adds the mutable fields of `ClosureConversionCtx`. `CCtx` has the immutable ones.
* `toplevel_stmts` is one list, `CSt.stmts`. Julia passes a new vector to the children of a
  top-level form and drops it afterwards, so only the innermost one is in use. The same holds for
  the list of captured locals of a global method (`CSt.interp`).
* A closure type is named after counters of the module. The model writes `#?` for such a counter.
* The number that the pass writes as a field name of an opaque closure is a `:value` leaf with that
  number as `str`. A module is a `:value` leaf with `mod`.
* Provenance (`srcref`) is left out.
* The recursion takes fuel. Running out is `LErr.fuel`, never a Julia outcome.
-/

namespace JuliaLean.JuliaLowering.scope

/-- `struct LambdaBindings`, given by its scope. `locals_capt` is in the state.

Julia source: JuliaLowering/src/bindings.jl:180-194 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# One lambda's variables
struct LambdaBindings
    # Binding ID of #self#
    self::IdTag
    # For finding the parent lambda in variable analysis
    scope_id::ScopeId
    # A map from every referenced local binding ID to whether the local is
    # captured (true) or native to this lambda (false).  References in inner
    # lambdas count: `inner.locals_capt[id]` implies `haskey(locals_capt, id)`
    # TODO: If we use scope ID as a lambda ID and give BindingInfo a field
    # noting which lambda it belongs to, we could just make this a BitSet of
    # vars present, where we tell if a binding is captured by comparing
    # this.scope_id with the BindingInfo's scope_id.
    locals_capt::Dict{IdTag,Bool}
end
```
-/
structure LB where
  self : Nat := 0
  scope : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- `lambda_bindings(st)` -/
def lambdaBindings (e : Syn) : LB := { self := e.attr.self, scope := e.attr.id }

/-- `struct ClosureInfo`

Julia source: JuliaLowering/src/closure_conversion.jl:1-11 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct ClosureInfo
    closure_key::ClosureKey
    # Global name of the type of the closure
    type_name::SyntaxTree
    # Names of fields for use with getfield, in order
    field_names::Vector{SyntaxTree}
    # Map from the original BindingId of closed-over vars to the index of the
    # associated field in the closure type.
    field_inds::Dict{IdTag,Int}
    capt_sp::Vector{SyntaxTree}
end
```
-/
structure ClosureInfo where
  key : ClosureKey
  typeName : Syn
  fieldNames : List Syn
  fieldInds : List (Nat × Nat)
  captSp : List Nat
  deriving Repr, Inhabited

/-- `capture_rewriting`: `nothing`, a `ClosureInfo`, or the vector in `CSt.interp`. -/
inductive Rewrite where
  | none
  | info (ci : ClosureInfo)
  | interp
  deriving Repr, Inhabited

/-- The immutable fields of `ClosureConversionCtx`. The other ones are in `CSt`.

Julia source: JuliaLowering/src/closure_conversion.jl:13-37 @ 66a914b83c971861d1ff169732955a965a517586
```julia
mutable struct ClosureConversionCtx <: AbstractLoweringContext
    const bindings::Bindings
    const mod::Module
    const closure_bindings::Dict{ClosureKey,ClosureBindings}
    const capture_rewriting::Union{Nothing,ClosureInfo,
                                   Vector{SyntaxTree}}
    const top_bindings::LambdaBindings
    const lambda_bindings::LambdaBindings
    const sp_typevars::Dict{IdTag, IdTag}
    # True if we're in a section of code which preserves top-level sequencing
    # such that closure types can be emitted inline with other code.
    const toplevel::Bool
    # toplevel, or contained by method_defs and no lambda within it
    const lifted::Bool
    # True if this expression should not have toplevel effects, namely, it
    # should not declare the globals it references.  This allows generated
    # functions to refer to globals that have already been declared, without
    # triggering the "function body AST not pure" error.
    const toplevel_pure::Bool
    const toplevel_stmts::Vector{SyntaxTree}
    const closure_infos::Dict{ClosureKey,ClosureInfo}
    # Populated with function_decl, then unpopulated with the first
    # corresponding method_defs
    const closure_structs::Dict{ClosureKey,SyntaxTree}
end
```
-/
structure CCtx where
  mod : Nat
  rewriting : Rewrite := .none
  top : LB
  lam : LB
  toplevel : Bool
  lifted : Bool
  toplevelPure : Bool
  deriving Repr, Inhabited

/-- The mutable part of `ClosureConversionCtx`. -/
structure CSt where
  st : St
  /-- `ctx.toplevel_stmts` -/
  stmts : List Syn := []
  interp : List Syn := []
  infos : List (ClosureKey × ClosureInfo) := []
  structs : List (ClosureKey × Syn) := []
  deriving Repr, Inhabited

abbrev C := StateT CSt (Except LErr)

def cinternal : C α := throw .internal
def creq : Option α → C α
  | some x => pure x
  | none => cinternal

/-- `get_binding(ctx, id)` -/
def cb (id : Nat) : C BindingInfo := do
  if id == 0 then cinternal else creq ((← get).st.bindings[id - 1]?)

/-- `current_lambda_bindings(ctx)`

Julia source: JuliaLowering/src/closure_conversion.jl:39-41 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function current_lambda_bindings(ctx::ClosureConversionCtx)
    ctx.lifted ? ctx.top_bindings : ctx.lambda_bindings
end
```
-/
def CCtx.cur (c : CCtx) : LB := if c.lifted then c.top else c.lam

abbrev coreL (n : String) : Syn := leaf .core n
abbrev symL (n : String) : Syn := leaf .symbol n
abbrev valB (b : Bool) : Syn := leaf .value (toString b)
abbrev valN (n : Nat) : Syn := leaf .value (toString n)
abbrev modL (m : Option Nat) : Syn := .mk .value { leaf := true, mod := m } []
abbrev tomb : Syn := leaf .tombstone
abbrev nothingL : Syn := leaf .nothing
abbrev callN (f : Syn) (args : List Syn) : Syn := node .call (f :: args)
abbrev svec (args : List Syn) : Syn := callN (coreL "svec") args
abbrev latestworldIfToplevel : Syn := leaf (.other "latestworld_if_toplevel")

/-- `_new_binding(ctx.bindings, srcref, name, kind; kws...)`. It gives the new number.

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
def newB (b : BindingInfo) : C Nat := do
  let s ← get
  let id := s.st.bindings.length + 1
  set { s with st := { s.st with bindings := s.st.bindings ++ [{ b with id }] } }
  return id

/-- `ssavar(ctx, srcref, name)`

Julia source: JuliaLowering/src/bindings.jl:135-139 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Create a new SSA binding
function ssavar(ctx::AbstractLoweringContext, srcref, name="tmp")
    binding_ex(ctx, _new_binding(ctx.bindings, srcref, name, :local;
                                 is_ssa=true, is_internal=true))
end
```
-/
def ssavar (name : String := "tmp") : C Nat :=
  newB { id := 0, name, kind := .local_, isSsa := true, isInternal := true, isAlwaysDefined := true }

/-- `init_lambda_binding(bindings, b, false)`, for the bindings with scope `scope`.

Julia source: JuliaLowering/src/bindings.jl:199-202 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function init_lambda_binding(bindings::LambdaBindings, b::BindingInfo, capt::Bool)
    bindings.locals_capt[b.id] = capt
    b.lambda_id = bindings.scope_id
end
```
-/
def initLambdaBinding (scope id : Nat) : C Unit :=
  modify fun s => { s with st := { s.st with
    bindings := s.st.bindings.modify (id - 1) fun b => { b with lambdaId := scope }
    scopes := s.st.scopes.modify (scope - 1) fun i =>
    { i with localsCapt := i.localsCapt.map (put · id false) } } }

/-- `new_local_binding(ctx, srcref, name; is_always_defined)`

Julia source: JuliaLowering/src/bindings.jl:141-152 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Create a new local mutable binding or lambda argument
function new_local_binding(ctx::AbstractLoweringContext, srcref, name;
                           kind=:local, kws...)
    @jl_assert kind === :local || kind === :argument srcref
    nameref = newleaf(srcref, :identifier, name)
    b = _new_binding(ctx.bindings, nameref, name, kind; is_internal=true, kws...)
    lbindings = current_lambda_bindings(ctx)
    if !isnothing(lbindings)
        init_lambda_binding(lbindings, b, false)
    end
    binding_ex(ctx, b)
end
```
-/
def newLocal (c : CCtx) (name : String) (isAlwaysDefined := false) : C Nat := do
  let id ← newB { id := 0, name, kind := .local_, isInternal := true, isAlwaysDefined }
  initLambdaBinding c.cur.scope id
  return id

/-- `new_global_binding(ctx, srcref, name, mod)`

Julia source: JuliaLowering/src/bindings.jl:154-158 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function new_global_binding(ctx::AbstractLoweringContext, srcref, name, mod; kws...)
    nameref = newleaf(srcref, :identifier, name)
    binding_ex(ctx, _new_binding(
        ctx.bindings, nameref, name, :global; is_internal=true, mod=mod, kws...))
end
```
-/
def newGlobal (name : String) (mod : Nat) : C Nat :=
  newB { id := 0, name, kind := .global, isInternal := true, mod := some mod }

/-! ### Renumbering of single assignment variables -/

mutual
/-- `_find_assigned_ssavars!(ctx, ssamap, st)`

Julia source: JuliaLowering/src/utils.jl:269-281 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _find_assigned_ssavars!(ctx, ssamap, st)
    (is_leaf(st) || is_quoted(st)) && return
    if head(st) == :(=) && head(st[1]) == :bindingid
        b = get_binding(ctx, st[1])
        if b.is_ssa
            ssamap[b.id] = syntax_id(ssavar(ctx, st[1], b.name))
        elseif b.kind == :typevar
            ssamap[b.id] = _new_binding(
                ctx.bindings, b.node_id, b.name, :typevar).id
        end
    end
    foreach(e->_find_assigned_ssavars!(ctx, ssamap, e), children(st))
end
```
-/
def findAssigned : Syn → List (Nat × Nat) → C (List (Nat × Nat))
  | .mk h a cs, m => do
    if a.leaf || isQuoted (.mk h a cs) then return m
    let m ← match h, cs with
      | .assign, lhs :: _ =>
        if lhs.head = .bindingid then do
          let b ← cb lhs.attr.id
          if b.isSsa then return put m b.id (← ssavar b.name)
          else if b.kind = .typevar then
            return put m b.id (← newB { id := 0, name := b.name, kind := .typevar })
          else return m
        else return m
      | _, _ => pure m
    findAssignedL cs m
def findAssignedL : List Syn → List (Nat × Nat) → C (List (Nat × Nat))
  | [], m => return m
  | e :: es, m => do findAssignedL es (← findAssigned e m)
end

mutual
/-- `_replace_binding_ids(ctx, ssamap, st)`

Julia source: JuliaLowering/src/utils.jl:282-291 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _replace_binding_ids(ctx, ssamap, st)
    if head(st) == :bindingid
        id = get(ssamap, syntax_id(st), nothing)
        isnothing(id) ? st : newleaf(st, :bindingid, id)
    elseif is_leaf(st) || is_quoted(st)
        st
    else
        mapchildren(e->_replace_binding_ids(ctx, ssamap, e), st)
    end
end
```
-/
def replaceIds (m : List (Nat × Nat)) : Syn → Syn
  | .mk h a cs =>
    if h = .bindingid then
      match look m a.id with
      | some id => bindingEx id
      | none => .mk h a cs
    else if a.leaf || isQuoted (.mk h a cs) then .mk h a cs
    else .mk h a (replaceIdsL m cs)
def replaceIdsL (m : List (Nat × Nat)) : List Syn → List Syn
  | [] => []
  | e :: es => replaceIds m e :: replaceIdsL m es
end

/-- `renumber_assigned_ssavalues(ctx, st)`

Julia source: JuliaLowering/src/utils.jl:261-268 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Hack.  Used for assignment to variables with `decl`, since the type may change
# between assignments.  flisp: renumber-assigned-ssavalues
function renumber_assigned_ssavalues(ctx, st)
    ssamap = Dict{IdTag, IdTag}()
    _find_assigned_ssavars!(ctx, ssamap, st)
    isempty(ssamap) && return st
    _replace_binding_ids(ctx, ssamap, st)
end
```
-/
def renumber (e : Syn) : C Syn := do
  let m ← findAssigned e []
  return if m.isEmpty then e else replaceIds m e

/-! ### Blocks -/

mutual
/-- `_flatten_blocks(st)` and `flatten_blocks(st)`

Julia source: JuliaLowering/src/utils.jl:231-259 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _flatten_blocks(st::SyntaxTree)
    if head(st) === :block
        out = SyntaxList()
        for c in children(st)
            append!(out, _flatten_blocks(c))
        end
        # special case: an empty final block has value nothing
        if (length(children(st)) > 0 && head(st[end]) === :block &&
            numchildren(st[end]) == 0)
            push!(out, @ast _ st[end] (::nothing))
        end
        return out
    elseif is_quoted(st)
        SyntaxList(st)
    else
        SyntaxList(mapchildren(flatten_blocks, st))
    end
end

# Splat the contents of any block in `st` whose parent is also a block
function flatten_blocks(st::SyntaxTree)
    if head(st) === :block
        @mknode(st; children=_flatten_blocks(st))
    elseif is_quoted(st)
        st
    else
        mapchildren(flatten_blocks, st)
    end
end
```
-/
def flattenIn : Syn → List Syn
  | .mk h a cs =>
    if h = .block then
      flattenInL cs ++ (match cs.getLast? with
        | some (.mk .block _ []) => [nothingL]
        | _ => [])
    else [.mk h a (if isQuoted (.mk h a cs) then cs else flattenBlocksL cs)]
def flattenInL : List Syn → List Syn
  | [] => []
  | e :: es => flattenIn e ++ flattenInL es
def flattenBlocks : Syn → Syn
  | .mk h a cs =>
    if h = .block then
      .mk h a (flattenInL cs ++ (match cs.getLast? with
        | some (.mk .block _ []) => [nothingL]
        | _ => []))
    else .mk h a (if isQuoted (.mk h a cs) then cs else flattenBlocksL cs)
def flattenBlocksL : List Syn → List Syn
  | [] => []
  | e :: es => flattenBlocks e :: flattenBlocksL es
end

/-! ### Access to variables -/

/-- `is_boxed(binfo)`

Julia source: JuliaLowering/src/closure_conversion.jl:289-303 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# No box needed for:
# - non-captured vars
# - static params (can't be reassigned)
# - any local our optimizations have determined to be unboxed
function is_boxed(binfo::BindingInfo)
    binfo.kind === :static_parameter && return false
    binfo.kind === :typevar && return false
    binfo.unboxed && return false
    binfo.kind === :argument && !binfo.is_assigned && return false
    return binfo.is_captured
end

function is_boxed(ctx, x)
    is_boxed(get_binding(ctx, x))
end
```
-/
def isBoxed (b : BindingInfo) : Bool :=
  if b.kind = .staticParameter then false
  else if b.kind = .typevar then false
  else if b.unboxed then false
  else if b.kind = .argument && !b.isAssigned then false
  else b.isCaptured

/-- `is_self_captured(ctx, x)`

Julia source: JuliaLowering/src/closure_conversion.jl:305-316 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Is a field in the closure argument `self`.  Exception: non-OC sparams are type
# params to the `self` type, and are rewritten later in linearization.
function is_self_captured(ctx, x)
    b = get_binding(ctx, x)
    out = get(current_lambda_bindings(ctx).locals_capt, b.id, false)
    if out && (b.kind === :static_parameter || b.kind === :typevar)
        ctx.capture_rewriting isa ClosureInfo &&
            haskey(ctx.capture_rewriting.field_inds, b.id)
    else
        out
    end
end
```
-/
def isSelfCaptured (c : CCtx) (id : Nat) : C Bool := do
  let b ← cb id
  let locals ← creq ((← get).st.scopes[c.cur.scope - 1]?.bind (·.localsCapt))
  let out := (look locals id).getD false
  if out && (b.kind = .staticParameter || b.kind = .typevar) then
    match c.rewriting with
    | .info ci => return (look ci.fieldInds id).isSome
    | _ => return false
  else return out

/-- `captured_var_access(ctx, ex)`

Julia source: JuliaLowering/src/closure_conversion.jl:43-61 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Access captured variable from inside a closure
function captured_var_access(ctx, ex)
    cap_rewrite = ctx.capture_rewriting
    if cap_rewrite isa ClosureInfo
        field_sym = cap_rewrite.field_names[cap_rewrite.field_inds[syntax_id(ex)]]
        @ast ctx ex [:call
            "getfield"::core
            binding_ex(ctx, current_lambda_bindings(ctx).self)
            field_sym
        ]
    else
        interpolations = cap_rewrite
        @jl_assert !isnothing(cap_rewrite) ex
        if isempty(interpolations) || !is_same_identifier_like(interpolations[end], ex)
            push!(interpolations, ex)
        end
        @ast ctx ex [:captured_local length(interpolations)::value]
    end
end
```
-/
def capturedVarAccess (c : CCtx) (id : Nat) : C Syn := do
  match c.rewriting with
  | .info ci =>
    let i ← creq (look ci.fieldInds id)
    let field ← creq (if i = 0 then none else ci.fieldNames[i - 1]?)
    if c.cur.self = 0 then cinternal
    return callN (coreL "getfield") [bindingEx c.cur.self, field]
  | .none => cinternal
  | .interp =>
    let l := (← get).interp
    unless (l.getLast?.map (·.attr.id)) = some id do
      modify fun s => { s with interp := s.interp ++ [bindingEx id] }
    return node (.other "captured_local") [valN (← get).interp.length]

/-- `is_self_captured(ctx, x) ? captured_var_access(ctx, x) : x` -/
def access (c : CCtx) (id : Nat) : C Syn := do
  if ← isSelfCaptured c id then capturedVarAccess c id else return bindingEx id

/-- `get_box_contents(ctx, var, box_ex)`. `cv` is `_convert_closures`.

Julia source: JuliaLowering/src/closure_conversion.jl:63-91 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function get_box_contents(ctx::ClosureConversionCtx, var, box_ex)
    b = get_binding(ctx, var)
    box = ssavar(ctx, box_ex)
    undef_var = new_local_binding(ctx, var, b.name)
    box_access =
        @ast ctx var [:call "getfield"::core box "contents"::symbol]
    if !isnothing(b.type)
        box_access = @ast ctx var [:call
            "typeassert"::core
            box_access
            _convert_closures(ctx, renumber_assigned_ssavalues(
                ctx, binding_type_ex(ctx, b)))
        ]
    end
    @ast ctx var [:block
        [:(=) box box_ex]
        # Lower in an UndefVar check to a similarly named variable
        # (ref #20016) so that closure lowering Box introduction
        # doesn't impact the error message and the compiler is expected
        # to fold away the extraneous null check
        #
        # TODO: Ideally the runtime would rely on provenance info for
        # this error and we can remove the isdefined check.
        [:if [:call "isdefined"::core box "contents"::symbol]
            (::tombstone)
            [:block [:newvar undef_var] undef_var]]
        box_access
    ]
end
```
-/
def getBoxContents (cv : CCtx → Syn → C Syn) (c : CCtx) (id : Nat) (boxEx : Syn) : C Syn := do
  let b ← cb id
  let box := bindingEx (← ssavar)
  let undefVar := bindingEx (← newLocal c b.name)
  let contents := callN (coreL "getfield") [box, symL "contents"]
  let boxAccess ← match b.type with
    | none => pure contents
    | some ty => pure (callN (coreL "typeassert") [contents, ← cv c (← renumber ty)])
  return node .block [
    node .assign [box, boxEx],
    node .if_ [callN (coreL "isdefined") [box, symL "contents"], tomb,
      node .block [node (.other "newvar") [undefVar], undefVar]],
    boxAccess]

/-- `convert_for_type_decl(ctx, srcref, ex, type, do_typeassert)`

Julia source: JuliaLowering/src/closure_conversion.jl:93-123 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Convert `ex` to `type` by calling `convert(type, ex)` when necessary.
#
# Used for converting the right hand side of an assignment to a typed local or
# global and for converting the return value of a function call to the declared
# return type.
function convert_for_type_decl(ctx, srcref, ex, type, do_typeassert)
    # Use a slot to permit union-splitting this in inference
    tmp = new_local_binding(ctx, srcref, "tmp", is_always_defined=true)

    @ast ctx srcref [:block
        type_tmp := renumber_assigned_ssavalues(ctx, type)
        [:(=) tmp ex]
        [:if
            [:call "isa"::core tmp type_tmp]
            (::nothing)
            [:(=)
                tmp
                if do_typeassert
                    [:call
                        "typeassert"::core
                        [:call "convert"::top type_tmp tmp]
                        type_tmp
                    ]
                else
                    [:call "convert"::top type_tmp tmp]
                end
            ]
        ]
        tmp
    ]
end
```
-/
def convertForTypeDecl (c : CCtx) (ex type : Syn) (doTypeassert : Bool) : C Syn := do
  let tmp := bindingEx (← newLocal c "tmp" true)
  let type ← renumber type
  let typeTmp := bindingEx (← ssavar "type_tmp")
  let converted := callN (leaf .top "convert") [typeTmp, tmp]
  return node .block [
    node .assign [typeTmp, type],
    node .assign [tmp, ex],
    node .if_ [callN (coreL "isa") [tmp, typeTmp], nothingL,
      node .assign [tmp,
        if doTypeassert then callN (coreL "typeassert") [converted, typeTmp] else converted]],
    tmp]

/-! ### Assignments and declarations -/

/-- `push!(ctx.toplevel_stmts, e)` -/
def pushTop (e : Syn) : C Unit := modify fun s => { s with stmts := s.stmts ++ [e] }

/-- `make_globaldecl(ctx, src_ex, mod, name, strong, type)`

Julia source: JuliaLowering/src/closure_conversion.jl:125-143 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# TODO: Avoid producing redundant calls to declare_global
function make_globaldecl(ctx, src_ex, mod, name, strong=false, type=nothing)
    decl = @ast ctx src_ex [:block
        [:call
            "declare_global"::core
            mod::value name::symbol strong::value
            type
        ]
        (::latestworld)
        (::nothing)
    ]
    ctx.toplevel_pure && return newleaf(decl, :tombstone)
    if !ctx.toplevel
        push!(ctx.toplevel_stmts, decl)
        newleaf(decl, :tombstone)
    else
        return decl
    end
end
```
-/
def makeGlobaldecl (c : CCtx) (mod : Option Nat) (name : String) (strong : Bool)
    (type : Option Syn := none) : C Syn := do
  let decl := node .block [
    callN (coreL "declare_global") ([modL mod, symL name, valB strong] ++ type.toList),
    leaf (.other "latestworld"),
    nothingL]
  if c.toplevelPure then return tomb
  if !c.toplevel then
    pushTop decl
    return tomb
  return decl

/-- `is_simple_atom(ctx, ex)`

Julia source: JuliaLowering/src/ast.jl:372-376 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_simple_atom(ctx, ex)
    k = head(ex)
    # TODO thismodule
    k == :symbol || k == :value || is_ssa(ctx, ex) || k == :nothing
end
```
-/
def isSimpleAtom (e : Syn) : C Bool := do
  match e.head with
  | .symbol | .value | .nothing => return true
  | .bindingid => return (← cb e.attr.id).isSsa
  | _ => return false

/-- `convert_global_assignment(ctx, ex, var, rhs0)`

Julia source: JuliaLowering/src/closure_conversion.jl:145-182 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function convert_global_assignment(ctx, ex, var, rhs0)
    binfo = get_binding(ctx, var)
    @jl_assert binfo.kind == :global ex var
    stmts = SyntaxList()
    decl = make_globaldecl(ctx, ex, binfo.mod, binfo.name, true)
    if head(decl) !== :tombstone
        push!(stmts, decl)
    end
    rhs1 = if is_simple_atom(ctx, rhs0)
        rhs0
    else
        tmp = ssavar(ctx, rhs0)
        push!(stmts, @ast ctx rhs0 [:(=) tmp rhs0])
        tmp
    end
    rhs = if binfo.is_const && isnothing(binfo.type)
        # const global assignments without a type declaration don't need us to
        # deal with the binding type at all.
        rhs1
    else
        type_var = ssavar(ctx, ex, "binding_type")
        push!(stmts, @ast ctx ex [:(=)
            type_var
            [:call
                "get_binding_type"::core
                binfo.mod::value
                binfo.name::symbol
            ]
        ])
        do_typeassert = false # Global assignment type checking is done by the runtime
        convert_for_type_decl(ctx, ex, rhs1, type_var, do_typeassert)
    end
    push!(stmts, @ast ctx ex [:(=) var rhs])
    @ast ctx ex [:block
        stmts...
        rhs1
    ]
end
```
-/
def convertGlobalAssignment (c : CCtx) (id : Nat) (rhs0 : Syn) : C Syn := do
  let b ← cb id
  let decl ← makeGlobaldecl c b.mod b.name true
  let stmts := if decl.head = .tombstone then [] else [decl]
  let (stmts, rhs1) ← if ← isSimpleAtom rhs0 then pure (stmts, rhs0)
    else do
      let tmp := bindingEx (← ssavar)
      pure (stmts ++ [node .assign [tmp, rhs0]], tmp)
  let (stmts, rhs) ← if b.isConst && b.type.isNone then pure (stmts, rhs1)
    else do
      let typeVar := bindingEx (← ssavar "binding_type")
      let stmts := stmts ++ [node .assign [typeVar,
        callN (coreL "get_binding_type") [modL b.mod, symL b.name]]]
      pure (stmts, ← convertForTypeDecl c rhs1 typeVar false)
  return node .block (stmts ++ [node .assign [bindingEx id, rhs], rhs1])

/-- The part of `convert_assignment(ctx, ex)` after `rhs0`, for a variable.

Julia source: JuliaLowering/src/closure_conversion.jl:184-229 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Convert assignment to a closed variable to a `setfield!` call and generate
# `convert` calls for variables with declared types.
#
# When doing this, the original value needs to be preserved, to ensure the
# expression `a=b` always returns exactly `b`.
function convert_assignment(ctx, ex)
    var = ex[1]
    rhs0 = _convert_closures(ctx, ex[2])
    if head(var) == :placeholder
        return @ast ctx ex [:(=) var rhs0]
    end
    @jl_assert head(var) == :bindingid ex
    binfo = get_binding(ctx, var)
    if binfo.kind == :global
        convert_global_assignment(ctx, ex, var, rhs0)
    else
        @jl_assert binfo.kind in (:local, :argument, :typevar) ex
        boxed = is_boxed(binfo)
        if isnothing(binfo.type) && !boxed
            @ast ctx ex [:(=) var rhs0]
        else
            # Typed local
            tmp_rhs0 = ssavar(ctx, rhs0)
            rhs = isnothing(binfo.type) ? tmp_rhs0 :
                convert_for_type_decl(
                    ctx, ex, tmp_rhs0,
                    _convert_closures(ctx, binding_type_ex(ctx, binfo)),
                    true)
            assignment = if boxed
                @ast ctx ex [:call
                    "setfield!"::core
                    is_self_captured(ctx, var) ? captured_var_access(ctx, var) : var
                    "contents"::symbol
                    rhs
                ]
            else
                @ast ctx ex [:(=) var rhs]
            end
            @ast ctx ex [:block
                [:(=) tmp_rhs0 rhs0]
                assignment
                tmp_rhs0
            ]
        end
    end
end
```
-/
def assignVar (cv : CCtx → Syn → C Syn) (c : CCtx) (id : Nat) (rhs0 : Syn) : C Syn := do
  let b ← cb id
  if b.kind = .global then convertGlobalAssignment c id rhs0
  else if b.kind = .local_ || b.kind = .argument || b.kind = .typevar then
    let boxed := isBoxed b
    if b.type.isNone && !boxed then return node .assign [bindingEx id, rhs0]
    let tmp := bindingEx (← ssavar)
    let rhs ← match b.type with
      | none => pure tmp
      | some ty => do convertForTypeDecl c tmp (← cv c ty) true
    let assignment ← if boxed then
        pure (callN (coreL "setfield!") [← access c id, symL "contents", rhs])
      else pure (node .assign [bindingEx id, rhs])
    return node .block [node .assign [tmp, rhs0], assignment, tmp]
  else cinternal

/-- `convert_assignment(ctx, ex)` -/
def convertAssignment (cv : CCtx → Syn → C Syn) (c : CCtx) (var rhs : Syn) : C Syn := do
  let rhs0 ← cv c rhs
  if var.head = .placeholder then return node .assign [var, rhs0]
  if var.head != .bindingid then cinternal
  assignVar cv c var.attr.id rhs0

/-! ### Closure types -/

/-- Fields of a closure type. -/
structure Fields where
  syms : List Syn
  /-- `field_orig_bindings` -/
  origs : List Nat
  isBox : List Bool
  captSp : List Nat
  deriving Repr, Inhabited

/-- `field_inds` -/
def Fields.inds (f : Fields) : List (Nat × Nat) := f.origs.zipIdx 1

def ltNat (a b : Nat) : Bool := decide (a < b)

/-- The `while haskey(field_names, name)` loop. -/
def uniqueName (taken : List String) (name0 : String) : Nat → Nat → String → String
  | 0, _, name => name
  | n + 1, i, name =>
    if taken.contains name then uniqueName taken name0 n (i + 1) s!"{name0}#{i}" else name

/-- The loop that fills `field_names`. -/
def nameFields : List (Nat × String) → List (String × Nat) → List (String × Nat)
  | [], acc => acc
  | (id, name0) :: l, acc =>
    nameFields l (acc ++ [(uniqueName (acc.map (·.1)) name0 (acc.length + 1) 1 name0, id)])

/-- The captured bindings of a closure: the calls of `add_capt`, in order. -/
def capturesOf (cbs : ClosureBindings) : C (List Nat) := do
  let s := (← get).st
  let l ← cbs.lambdas.mapM fun lb => creq (s.scopes[lb - 1]?.bind (·.localsCapt))
  return (l.flatMap fun l => (l.filter (·.2)).map (·.1)) ++ cbs.captSp

/-- `closure_type_fields(ctx, srcref, closure_binds, is_opaque)`

Julia source: JuliaLowering/src/closure_conversion.jl:231-287 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Compute fields for a closure type, one field for each captured variable.
function closure_type_fields(ctx, srcref, closure_binds, is_opaque)
    capt_locals = Set{IdTag}()
    capt_sp = Set{IdTag}()
    add_capt(id) = push!(
        get_binding(ctx, id).kind !== :static_parameter || is_opaque ?
            capt_locals : capt_sp, id)
    for lambda_bindings in closure_binds.lambdas
        for (id, is_capt) in lambda_bindings.locals_capt
            is_capt && add_capt(id)
        end
    end
    foreach(add_capt, closure_binds.capt_sp)

    field_syms = SyntaxList()
    if is_opaque
        field_orig_bindings = sort!(collect(capt_locals))
        # For opaque closures we don't try to generate sensible names for the
        # fields as there's no closure type to generate.
        for i in eachindex(field_orig_bindings)
            push!(field_syms, @ast ctx srcref i::value)
        end
    else
        field_names = Dict{String,IdTag}()
        for id in sort!(collect(capt_locals))
            binfo = get_binding(ctx, id)
            # We name each field of the closure after the variable which was closed
            # over, for clarity. Adding a suffix can be necessary when collisions
            # occur due to macro expansion and generated bindings
            name0 = binfo.name
            name = name0
            i = 1
            while haskey(field_names, name)
                name = "$name0#$i"
                i += 1
            end
            field_names[name] = id
        end
        field_orig_bindings = Vector{IdTag}()
        for (name,id) in sort!(collect(field_names))
            push!(field_syms, @ast ctx srcref name::symbol)
            push!(field_orig_bindings, id)
        end
    end
    field_inds = Dict{IdTag,Int}()
    field_is_box = Vector{Bool}()
    for (i,id) in enumerate(field_orig_bindings)
        push!(field_is_box, is_boxed(ctx, id))
        field_inds[id] = i
    end
    capt_sp2 = SyntaxList()
    for sp in sort!(collect(capt_sp))
        push!(capt_sp2, binding_ex(ctx, sp))
    end

    return field_syms, field_orig_bindings, field_inds, field_is_box, capt_sp2
end
```
-/
def closureTypeFields (cbs : ClosureBindings) (isOpaque : Bool) : C Fields := do
  let capts ← (← capturesOf cbs).mapM cb
  let isSp (b : BindingInfo) : Bool := b.kind = .staticParameter && !isOpaque
  let setOf (l : List BindingInfo) : List Nat := sortBy ltNat ((l.map (·.id)).foldl ins [])
  let captLocals ← (setOf (capts.filter (!isSp ·))).mapM cb
  let captSp := setOf (capts.filter isSp)
  let named : List (Syn × Nat) :=
    if isOpaque then captLocals.zipIdx.map fun (b, i) => (valN (i + 1), b.id)
    else
      let names := nameFields (captLocals.map fun b => (b.id, b.name)) []
      (sortBy (fun a b => decide (a.1 < b.1)) names).map fun (n, id) => (symL n, id)
  let isBox ← named.mapM fun (_, id) => return isBoxed (← cb id)
  return { syms := named.map (·.1), origs := named.map (·.2), isBox, captSp }

/-- `closure_type_name(ctx, ck)`. A counter is `?`.

Julia source: JuliaLowering/src/closure_conversion.jl:318-328 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Should comply with whatever `jl_demangle_typename` expects
function closure_type_name(ctx, ck)
    stack = ctx.closure_bindings[ck].name_stack
    counter() = module_unique_name(ctx.mod, first(stack))
    self = last(stack)
    # This should probably be a stack of identifiers instead of strings so
    # is_internal works.  Hygiene likely doesn't matter here.
    base = self == "#anon#" || self == "#->#" ? "#" * counter() :
        startswith(self, '#') ? self : "#" * self
    name_str = string(base, "#", counter())
end
```
-/
def closureTypeName (stack : List String) : String :=
  let self := stack.getLastD ""
  let base := if self == "#anon#" || self == "#->#" then "#?"
    else if self.startsWith "#" then self else "#" ++ self
  base ++ "#?"

/-- The part of `convert_local_function_decl` that makes the closure out of its fields. -/
def newClosure (c : CCtx) (ck : ClosureKey) (typeName : Syn) (f : Fields) (nospec : List Bool)
    (define : List Syn) : C Syn := do
  let spParams ← f.captSp.mapM (access c)
  let args ← f.origs.mapM (access c)
  let typeParams := spParams ++ ((args.zip (f.isBox.zip nospec)).filter fun (_, b, n) => !b && !n).map
    fun (a, _) => callN (coreL "_typeof_captured_variable") [a]
  let clstruct := bindingEx (← ssavar)
  modify fun s => { s with structs := put s.structs ck clstruct }
  let closureType := bindingEx (← ssavar "closure_type")
  return node .block (define ++ [
    latestworldIfToplevel,
    node .assign [closureType, if typeParams.isEmpty then typeName
      else callN (coreL "apply_type") (typeName :: typeParams)],
    node .assign [clstruct, node (.other "new") (closureType :: args)],
    tomb])

/-- `convert_local_function_decl(ctx, ex)`

Julia source: JuliaLowering/src/closure_conversion.jl:330-394 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function convert_local_function_decl(ctx, ex)
    ck = closure_key(ctx, ex[1])
    haskey(ctx.closure_infos, ck) && return @ast ctx ex (::tombstone)

    closure_binds = ctx.closure_bindings[ck]
    field_syms, field_orig_bindings, field_inds, field_is_box, capt_sp =
        closure_type_fields(ctx, ex, closure_binds, false)
    name_str = closure_type_name(ctx, ck)
    global_clstruct = new_global_binding(ctx, ex, name_str, ctx.mod)
    sp_syms = mapsyntax(sp->newleaf(sp, :symbol,
                                    get_binding(ctx, syntax_id(sp)).name),
                        capt_sp)
    field_is_nospec = Bool[
        !boxed && get_binding(ctx, id).is_nospecialize &&
            !is_self_captured(ctx, binding_ex(ctx, id))
        for (id, boxed) in zip(field_orig_bindings, field_is_box)]
    nospec_arg = !any(field_is_nospec) ? nothing :
        @ast ctx ex [:call "svec"::core [f::value for f in field_is_nospec]...]
    define_clstruct = type_ex = @ast ctx ex [:call
        "eval_closure_type"::core
        ctx.mod::value
        name_str::symbol
        [:call "svec"::core sp_syms...]
        [:call "svec"::core field_syms...]
        [:call "svec"::core [f::value for f in field_is_box]...]
        nospec_arg
    ]
    if !ctx.toplevel
        push!(ctx.toplevel_stmts, define_clstruct)
        push!(ctx.toplevel_stmts, @ast ctx ex (::latestworld_if_toplevel))
        define_clstruct = nothing
    end
    ctx.closure_infos[ck] =
        ClosureInfo(ck, global_clstruct, field_syms, field_inds, capt_sp)
    type_params = mapsyntax(capt_sp) do sp
        is_self_captured(ctx, sp) ? captured_var_access(ctx, sp) : sp
    end
    init_closure_args = SyntaxList()
    for (id, boxed, nospec) in zip(field_orig_bindings, field_is_box, field_is_nospec)
        field_val = binding_ex(ctx, id)
        if is_self_captured(ctx, field_val)
            # Access from outer closure if necessary but do not
            # unbox to feed into the inner nested closure.
            field_val = captured_var_access(ctx, field_val)
        end
        push!(init_closure_args, field_val)
        if !boxed && !nospec
            push!(type_params, @ast ctx ex [:call
                  "_typeof_captured_variable"::core
                  field_val])
        end
    end
    ctx.closure_structs[ck] = clstruct = ssavar(ctx, ex[1])
    @ast ctx ex [:block
        define_clstruct
        (::latestworld_if_toplevel)
        closure_type := if isempty(type_params)
            global_clstruct
        else
            [:call "apply_type"::core global_clstruct type_params...]
        end
        [:(=) clstruct [:new closure_type init_closure_args...]]
        (::tombstone)
    ]
end
```
-/
def convertLocalFunctionDecl (c : CCtx) (fname : Nat) : C Syn := do
  let ck : ClosureKey := ⟨fname, c.lam.scope⟩
  if (look (← get).infos ck).isSome then return tomb
  let cbs ← creq (look (← get).st.closureBindings ck)
  let f ← closureTypeFields cbs false
  let nameStr := closureTypeName cbs.nameStack
  let typeName := bindingEx (← newGlobal nameStr c.mod)
  let spSyms ← f.captSp.mapM fun sp => return symL (← cb sp).name
  let nospec ← (f.origs.zip f.isBox).mapM fun (id, boxed) => do
    if !boxed && (← cb id).isNospecialize then return !(← isSelfCaptured c id) else return false
  let define := callN (coreL "eval_closure_type") ([modL (some c.mod), symL nameStr, svec spSyms,
    svec f.syms, svec (f.isBox.map valB)] ++
    (if nospec.any id then [svec (nospec.map valB)] else []))
  let define ← if !c.toplevel then do
      pushTop define
      pushTop latestworldIfToplevel
      pure []
    else pure [define]
  modify fun s => { s with infos := put s.infos ck {
    key := ck, typeName, fieldNames := f.syms, fieldInds := f.inds, captSp := f.captSp } }
  newClosure c ck typeName f nospec define

/-! ### Trees -/

/-- `mapchildren(f, ex)` -/
def mapChildrenC (f : Syn → C Syn) (e : Syn) : C Syn := do
  if e.isLeaf then return e
  return .mk e.head e.attr (← e.children.mapM f)

/-- `map_cl_convert(ctx, ex)`

Julia source: JuliaLowering/src/closure_conversion.jl:396-430 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# We want to change the order of children as little as necessary to get all
# top-level-only forms out to top level (extra movement is hard to reason about,
# as there is currently a somewhat brittle ordering of forms enforced by
# desugaring).  For top-level `st`, this means setting up a new `toplevel_stmts`
# catcher for all children of `st` to add to.  Otherwise, expressions use their
# parent's catcher.  An exception to "as little as necessary" is made for loops
# for performance reasons.
function map_cl_convert(ctx::ClosureConversionCtx, ex)
    if !ctx.toplevel
        mapchildren(e->_convert_closures(ctx, e), ex)
    elseif head(ex) === :_while || head(ex) === :_do_while
        mapchildren(e->_convert_closures(
            ClosureConversionCtx(
                ctx.bindings, ctx.mod,
                ctx.closure_bindings, ctx.capture_rewriting, ctx.top_bindings,
                ctx.lambda_bindings, ctx.sp_typevars, false, ctx.lifted,
                ctx.toplevel_pure, ctx.toplevel_stmts, ctx.closure_infos,
                ctx.closure_structs),
            e), ex)
    else
        toplevel_stmts = SyntaxList()
        ctx2 = ClosureConversionCtx(
            ctx.bindings, ctx.mod,
            ctx.closure_bindings, ctx.capture_rewriting, ctx.top_bindings,
            ctx.lambda_bindings, ctx.sp_typevars, true, ctx.lifted,
            ctx.toplevel_pure, toplevel_stmts, ctx.closure_infos,
            ctx.closure_structs)
        res = mapchildren(e->_convert_closures(ctx2, e), ex)
        if isempty(toplevel_stmts)
            res
        else
            @ast ctx ex [:block toplevel_stmts... res]
        end
    end
end
```
-/
def mapClConvert (cv : CCtx → Syn → C Syn) (c : CCtx) (e : Syn) : C Syn := do
  if !c.toplevel then mapChildrenC (cv c) e
  else if e.head = .while_ || e.head = .doWhile then
    mapChildrenC (cv { c with toplevel := false }) e
  else
    let saved := (← get).stmts
    modify fun s => { s with stmts := [] }
    let res ← mapChildrenC (cv c) e
    let stmts := (← get).stmts
    modify fun s => { s with stmts := saved }
    return if stmts.isEmpty then res else node .block (stmts ++ [res])

/-- `closure_convert_lambda(ctx, ex, sps)`

Julia source: JuliaLowering/src/closure_conversion.jl:636-697 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function closure_convert_lambda(ctx, ex, sps)
    k = head(ex)
    @jl_assert k === :lambda || k === :toplevel_lambda || k === :generated_lambda ex
    lbs = lambda_bindings(ex[1])
    interpolations = nothing
    if isnothing(ctx.capture_rewriting)
        # Global method which may capture locals
        interpolations = SyntaxList()
        cap_rewrite = interpolations
    else
        cap_rewrite = ctx.capture_rewriting
    end
    ctx2 = ClosureConversionCtx(
        ctx.bindings, ctx.mod,
        ctx.closure_bindings, cap_rewrite, ctx.top_bindings,
        lbs, ctx.sp_typevars,
        k === :toplevel_lambda, k === :toplevel_lambda,
        ctx.toplevel_pure && k == :generated_lambda,
        ctx.toplevel_stmts, ctx.closure_infos, ctx.closure_structs)
    lambda_children = SyntaxList()
    push!(lambda_children, ex[1])
    push!(lambda_children, ex[2])
    push!(lambda_children, @ast ctx ex[3] [:block sps...])

    # Add box initializations for arguments which are captured by an inner lambda
    body_stmts = SyntaxList()
    for arg in children(ex[2])
        head(arg) != :placeholder || continue
        if is_boxed(ctx, arg)
            push!(body_stmts, @ast ctx arg [:(=)
                arg
                [:call "Box"::core arg]
            ])
        end
    end
    # Convert body.
    input_body_stmts = head(ex[4]) != :block ? ex[4:4] : ex[4][1:end]
    for e in input_body_stmts
        push!(body_stmts, _convert_closures(ctx2, e))
    end
    push!(lambda_children, @ast ctx2 ex[4] [:block body_stmts...])

    if numchildren(ex) > 4
        # Convert return type
        @jl_assert numchildren(ex) == 5 ex
        push!(lambda_children, _convert_closures(ctx2, ex[5]))
    end

    lam = @mknode(ex; children=lambda_children)
    if !isnothing(interpolations) && !isempty(interpolations)
        @ast ctx ex [:call
            "replace_captured_locals"::core
            lam
            [:call
                "svec"::core
                interpolations...
            ]
        ]
    else
        lam
    end
end
```
-/
def closureConvertLambda (cv : CCtx → Syn → C Syn) (c : CCtx) (ex : Syn) (sps : List Syn) :
    C Syn := do
  let k := ex.head
  if !(k = .lambda || k = .toplevelLambda || k = .generatedLambda) then cinternal
  match ex.children with
  | lbs :: args :: _ :: body :: ret =>
    let saved := (← get).interp
    let global := match c.rewriting with | .none => true | _ => false
    if global then modify fun s => { s with interp := [] }
    let isTop : Bool := k = .toplevelLambda
    let c2 : CCtx := { c with
      rewriting := if global then .interp else c.rewriting
      lam := lambdaBindings lbs, toplevel := isTop, lifted := isTop
      toplevelPure := c.toplevelPure && k = .generatedLambda }
    let boxes ← (args.children.filter (·.head != .placeholder)).filterM fun a =>
      return isBoxed (← cb a.attr.id)
    let boxes := boxes.map fun a => node .assign [a, callN (coreL "Box") [a]]
    let body ← (if body.head = .block then body.children else [body]).mapM (cv c2)
    let ret ← match ret with
      | [] => pure []
      | [r] => pure [← cv c2 r]
      | _ => cinternal
    let lam := node k ([lbs, args, node .block sps, node .block (boxes ++ body)] ++ ret)
    let interps := (← get).interp
    if global then modify fun s => { s with interp := saved }
    return if global && !interps.isEmpty then
        callN (coreL "replace_captured_locals") [lam, svec interps]
      else lam
  | _ => cinternal

/-- The value of a closure, when this is the first `:method_defs` or `:no_method_defs` of it. -/
def takeStruct (cv : CCtx → Syn → C Syn) (c : CCtx) (name : Nat) : C (Option Syn) := do
  let ck : ClosureKey := ⟨name, c.lam.scope⟩
  match look (← get).structs ck with
  | none => return none
  | some cl =>
    modify fun s => { s with structs := s.structs.filter (·.1 != ck) }
    return some (← convertAssignment cv c (bindingEx name) cl)

/-- `head(name) == :bindingid && get_binding(ctx, name).kind === :local` -/
def isLocalName (name : Syn) : C Bool := do
  if name.head = .bindingid then return (← cb name.attr.id).kind = .local_ else return false

def spTypevar (id : Nat) : C Syn := do
  return bindingEx (← creq (look (← get).st.spTypevars id))

/-- `_convert_closures(ctx, ex)`

Julia source: JuliaLowering/src/closure_conversion.jl:432-634 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _convert_closures(ctx::ClosureConversionCtx, ex)
    k = head(ex)
    if k == :bindingid
        b = get_binding(ctx, ex)
        if ctx.lifted && haskey(ctx.sp_typevars, b.id)
            binding_ex(ctx, ctx.sp_typevars[b.id])
        else
            access = is_self_captured(ctx, ex) ? captured_var_access(ctx, ex) : ex
            is_boxed(ctx, ex) ? get_box_contents(ctx, ex, access) : access
        end
    elseif is_leaf(ex) || k == :inert || k == :syntaxinert
        ex
    elseif k == :(=)
        convert_assignment(ctx, ex)
    elseif k == :isdefined
        if head(ex[1]) === :static_parameter
            ex
        elseif (b = get_binding(ctx, ex[1]); b.kind === :global)
            @ast ctx ex [:call "isdefinedglobal"::core b.mod::value b.name::symbol]
        elseif !b.is_captured
            ex
        elseif is_boxed(b)
            access = is_self_captured(ctx, ex[1]) ? captured_var_access(ctx, ex[1]) : ex[1]
            @ast ctx ex [:call "isdefined"::core access "contents"::symbol]
        else
            @ast ctx ex true::value
        end
    elseif k == :decl
        @jl_assert head(ex[1]) == :bindingid ex
        binfo = get_binding(ctx, ex[1])
        if binfo.kind == :global
            # flisp has this, but our :assert handling is in a previous pass
            # [:assert "toplevel_only"::symbol [:syntaxinert ex]]
            make_globaldecl(ctx, ex, binfo.mod, binfo.name, true, _convert_closures(ctx, ex[2]))
        else
            newleaf(ex, :tombstone)
        end
    elseif k == :global
        # Leftover `global` forms become weak globals.
        mod, name = if head(ex[1]) == :bindingid
            binfo = get_binding(ctx, ex[1])
            @jl_assert binfo.kind == :global ex
            binfo.mod, binfo.name
        else
            # See note about using eval on Expr(:global/:const, GlobalRef(...))
            @jl_assert ex[1].value isa GlobalRef ex[1]
            ex[1].value.mod, String(ex[1].value.name)
        end
        @ast ctx ex [:unused_only make_globaldecl(ctx, ex, mod, name, false)]
    elseif k == :local
        var = ex[1]
        binfo = get_binding(ctx, var)
        if is_boxed(binfo)
            @ast ctx ex [:(=) var [:call "Box"::core]]
        elseif !binfo.is_always_defined
            @ast ctx ex [:newvar var]
        else
            newleaf(ex, :tombstone)
        end
    elseif k == :lambda || k == :toplevel_lambda || k == :generated_lambda
        @jl_assert false (ex, "lambda should be at top level or in `method`")
    elseif k == :function_decl
        func_name = ex[1]
        @jl_assert head(func_name) == :bindingid ex
        if haskey(ctx.closure_bindings, closure_key(ctx, func_name))
            convert_local_function_decl(ctx, ex)
        else
            @ast ctx ex [:block [:method func_name] (::tombstone)]
        end
    elseif k == :method
        @jl_assert ctx.lifted ex
        # The method sp svec needs every sp the body and sig capture
        cr = ctx.capture_rewriting
        sp_ids = IdTag[syntax_id(c) for c in children(ex[3][3])]
        if cr isa ClosureInfo
            append!(sp_ids, syntax_id(sp) for sp in cr.capt_sp)
        end
        sort!(sp_ids)
        sps = SyntaxList()
        for id in sp_ids
            push!(sps, binding_ex(ctx, id))
        end
        tvs = mapsyntax(c->binding_ex(ctx, ctx.sp_typevars[syntax_id(c)]), sps)

        # rm method table argument if it's a closure id, since it's unnecessary
        # and requires the `(= id (new ...))` call to be lifted above the
        # method.  flisp might be messing up overlays when it does this, since
        # it removes all locals, not just closure ids.
        mtable = head(ex[1]) === :bindingid &&
            haskey(ctx.closure_bindings, closure_key(ctx, ex[1])) ?
            @ast(ctx, ex[1], (::nothing)) : _convert_closures(ctx, ex[1])
        @ast ctx ex [:method
            mtable
            [:call "svec"::core
                _convert_closures(ctx, ex[2])
                [:call "svec"::core tvs...]
                (::sourcelocation)]
            closure_convert_lambda(ctx, ex[3], sps)
        ]
    elseif k == :function_type
        func_name = ex[1]
        if head(func_name) == :bindingid && get_binding(ctx, func_name).kind === :local
            ck = closure_key(ctx, ex[1])
            @jl_assert(haskey(ctx.closure_infos, ck),
                       (ex, "function_type of local without known closure type"))
            ci = ctx.closure_infos[ck]
            if isempty(ci.capt_sp) || ci !== ctx.capture_rewriting
                ci.type_name
            else
                # flisp: fix-function-arg-type
                tvs = mapsyntax(
                    sp->binding_ex(ctx, ctx.sp_typevars[syntax_id(sp)]),
                    ci.capt_sp)
                @ast ctx ex [:call "apply_type"::core ci.type_name tvs...]
            end
        else
            @ast ctx ex [:call TypeEqOf::core _convert_closures(ctx, func_name)]
        end
    elseif k == :method_defs
        name = ex[1]
        is_closure = head(name) == :bindingid && get_binding(ctx, name).kind === :local
        cap_rewrite = is_closure ? ctx.closure_infos[closure_key(ctx, name)] : nothing
        ctx2 = ClosureConversionCtx(
            ctx.bindings, ctx.mod,
            ctx.closure_bindings, cap_rewrite,
            ctx.top_bindings, ctx.lambda_bindings, ctx.sp_typevars,
            ctx.toplevel, true, ctx.toplevel_pure, ctx.toplevel_stmts,
            ctx.closure_infos, ctx.closure_structs)
        tvs = map_cl_convert(ctx2, ex[2])
        assign_fname = !is_closure ? nothing : let ck = closure_key(ctx, name)
            cl_ssa = get(ctx.closure_structs, ck, nothing)
            if cl_ssa === nothing
                nothing
            else
                delete!(ctx.closure_structs, ck)
                convert_assignment(ctx, @ast ctx ex [:(=) name cl_ssa])
            end
        end
        if is_closure && !ctx.toplevel
            push!(ctx2.toplevel_stmts, tvs)
            push!(ctx2.toplevel_stmts, map_cl_convert(ctx2, ex[3]))
            @ast ctx ex [:block assign_fname (::tombstone)]
        else
            @ast ctx ex [:block tvs map_cl_convert(ctx2, ex[3]) assign_fname]
        end
    elseif k == :no_method_defs
        name = ex[1]
        if head(name) == :bindingid && get_binding(ctx, name).kind === :local
            ck = closure_key(ctx, name)
            cl_ssa = get(ctx.closure_structs, ck, nothing)
            if cl_ssa === nothing
                @ast ctx ex (::tombstone)
            else
                delete!(ctx.closure_structs, ck)
                convert_assignment(ctx, @ast ctx ex [:(=) name cl_ssa])
            end
        else
            @ast ctx ex (::tombstone)
        end
    elseif k == :_opaque_closure
        ck = closure_key(ctx, ex[1])
        closure_binds = ctx.closure_bindings[ck]
        field_syms, field_orig_bindings, field_inds, _field_is_box, capt_sp =
            closure_type_fields(ctx, ex, closure_binds, true)

        capture_rewrites = ClosureInfo(
            ck, ex #=unused=#, field_syms, field_inds, capt_sp)
        ctx2 = ClosureConversionCtx(
            ctx.bindings, ctx.mod,
            ctx.closure_bindings, capture_rewrites, ctx.top_bindings,
            ctx.lambda_bindings, ctx.sp_typevars, false, false,
            ctx.toplevel_pure, ctx.toplevel_stmts, ctx.closure_infos,
            ctx.closure_structs)
        argt = _convert_closures(ctx, ex[2])
        rt_lb = _convert_closures(ctx, ex[3])
        rt_ub = _convert_closures(ctx, ex[4])

        init_closure_args = SyntaxList()
        for id in field_orig_bindings
            init_arg = binding_ex(ctx, id)
            if is_self_captured(ctx, init_arg)
                init_arg = captured_var_access(ctx, init_arg)
            end
            push!(init_closure_args, init_arg)
        end
        @ast ctx ex [:new_opaque_closure
            argt # arg type tuple
            rt_lb # return_lower_bound
            rt_ub # return_upper_bound
            ex[5] # allow_partial
            [:opaque_closure_method
                (::nothing)
                ex[6] # nargs
                ex[7] # is_va
                ex[8] # functionloc
                closure_convert_lambda(ctx2, ex[9], SyntaxList())
            ]
            init_closure_args...
        ]
    else
        map_cl_convert(ctx, ex)
    end
end
```
-/
def convertClosuresRec : Nat → CCtx → Syn → C Syn
  | 0, _, _ => throw .fuel
  | n + 1, c, ex => do
    let cv := convertClosuresRec n
    let key (e : Syn) : ClosureKey := ⟨e.attr.id, c.lam.scope⟩
    if ex.head = .bindingid then
      let id := ex.attr.id
      let b ← cb id
      let tvs := (← get).st.spTypevars
      match if c.lifted then look tvs id else none with
      | some tv => return bindingEx tv
      | none =>
        let a ← access c id
        if isBoxed b then getBoxContents cv c id a else return a
    else if ex.isLeaf || ex.head = .inert || ex.head = .syntaxinert then return ex
    else match ex.head, ex.children with
    | .assign, var :: rhs :: _ => convertAssignment cv c var rhs
    | .isdefined, x :: _ =>
      if x.head = .other "static_parameter" then return ex
      let b ← cb (← if x.head = .bindingid then pure x.attr.id else cinternal)
      if b.kind = .global then return callN (coreL "isdefinedglobal") [modL b.mod, symL b.name]
      else if !b.isCaptured then return ex
      else if isBoxed b then
        return callN (coreL "isdefined") [← access c x.attr.id, symL "contents"]
      else return valB true
    | .decl, x :: rest =>
      if x.head != .bindingid then cinternal
      let b ← cb x.attr.id
      if b.kind = .global then
        match rest with
        | ty :: _ => makeGlobaldecl c b.mod b.name true (some (← cv c ty))
        | [] => cinternal
      else return tomb
    | .global, x :: _ =>
      let (mod, name) ← if x.head = .bindingid then do
          let b ← cb x.attr.id
          if b.kind != .global then cinternal
          pure (b.mod, b.name)
        else do
          if x.head != .value || x.attr.mod.isNone then cinternal
          pure (x.attr.mod, x.attr.str)
      return node (.other "unused_only") [← makeGlobaldecl c mod name false]
    | .local_, x :: _ =>
      let b ← cb x.attr.id
      if isBoxed b then return node .assign [x, callN (coreL "Box") []]
      else if !b.isAlwaysDefined then return node (.other "newvar") [x]
      else return tomb
    | .lambda, _ | .toplevelLambda, _ | .generatedLambda, _ => cinternal
    | .functionDecl, name :: _ =>
      if name.head != .bindingid then cinternal
      if (look (← get).st.closureBindings (key name)).isSome then
        convertLocalFunctionDecl c name.attr.id
      else return node .block [node .method [name], tomb]
    | .method, name :: sig :: lam :: _ =>
      if !c.lifted then cinternal
      let own ← match lam.children with
        | _ :: _ :: sps :: _ => pure (sps.children.map (·.attr.id))
        | _ => cinternal
      let extra := match c.rewriting with | .info ci => ci.captSp | _ => []
      let sps := sortBy ltNat (own ++ extra)
      let tvs ← sps.mapM spTypevar
      let isClosureName ← if name.head = .bindingid then
          pure (look (← get).st.closureBindings (key name)).isSome
        else pure false
      let mtable ← if isClosureName then pure nothingL else cv c name
      let sig ← cv c sig
      let lam ← closureConvertLambda cv c lam (sps.map bindingEx)
      return node .method [mtable, svec [sig, svec tvs, leaf (.other "sourcelocation")], lam]
    | .functionType, name :: _ =>
      if ← isLocalName name then
        let ci ← creq (look (← get).infos (key name))
        let same := match c.rewriting with | .info r => decide (r.key = ci.key) | _ => false
        if ci.captSp.isEmpty || !same then return ci.typeName
        return callN (coreL "apply_type") (ci.typeName :: (← ci.captSp.mapM spTypevar))
      else return callN (coreL "TypeEqOf") [← cv c name]
    | .methodDefs, name :: tvs :: defs :: _ =>
      let isClosure ← isLocalName name
      let rewriting ← if isClosure then pure (Rewrite.info (← creq (look (← get).infos (key name))))
        else pure Rewrite.none
      let c2 : CCtx := { c with rewriting, lifted := true }
      let tvs ← mapClConvert cv c2 tvs
      let assignFname ← if isClosure then takeStruct cv c name.attr.id else pure none
      if isClosure && !c.toplevel then
        pushTop tvs
        pushTop (← mapClConvert cv c2 defs)
        return node .block (assignFname.toList ++ [tomb])
      else return node .block ([tvs, ← mapClConvert cv c2 defs] ++ assignFname.toList)
    | .noMethodDefs, name :: _ =>
      if ← isLocalName name then return (← takeStruct cv c name.attr.id).getD tomb
      else return tomb
    | .opaqueClosure, [name, argt, rtLb, rtUb, allowPartial, nargs, isVa, loc, lam] =>
      let cbs ← creq (look (← get).st.closureBindings (key name))
      let f ← closureTypeFields cbs true
      let c2 : CCtx := { c with
        rewriting := .info { key := key name, typeName := ex, fieldNames := f.syms
                             fieldInds := f.inds, captSp := f.captSp }
        toplevel := false, lifted := false }
      let argt ← cv c argt
      let rtLb ← cv c rtLb
      let rtUb ← cv c rtUb
      let args ← f.origs.mapM (access c)
      return node (.other "new_opaque_closure") ([argt, rtLb, rtUb, allowPartial,
        node (.other "opaque_closure_method") [nothingL, nargs, isVa, loc,
          ← closureConvertLambda cv c2 lam []]] ++ args)
    | .assign, _ | .isdefined, _ | .decl, _ | .global, _ | .local_, _ | .functionDecl, _
    | .method, _ | .functionType, _ | .methodDefs, _ | .noMethodDefs, _ | .opaqueClosure, _ =>
      cinternal
    | _, _ => mapClConvert cv c ex

/-- `convert_closures(ctx, ex)`

Julia source: JuliaLowering/src/closure_conversion.jl:700-733 @ 66a914b83c971861d1ff169732955a965a517586
```julia
"""
For each local function decl with closure key `ck`, we:
1. Declare the closure type, populating `closure_infos[ck]`
2. Define all methods
3. Instantiate the closure with `new`, storing it in `closure_structs[ck]`, and
   assigning this to the function name

Also in this pass:
* Deal with typed variables (:decl) and their assignments
* Deal with const and non-const global assignments
* Lower variables captured by closures into boxes, etc, as necessary

Invariants:
* This pass must not introduce new :identifier - only :bindingid
* Any new binding IDs must be added to the enclosing lambda locals
"""
@fzone "JL: closures" function convert_closures(
    ctx::VariableAnalysisContext, ex::SyntaxTree
)
    # TODO: ctx.mod is used instead of syntax_module(ex) beyond this point,
    # which is dubious
    lbs = lambda_bindings(ex[1])
    ctx_out = ClosureConversionCtx(ctx.bindings, ctx.layer.mod,
                                   ctx.closure_bindings, nothing,
                                   lbs, lbs, ctx.sp_typevars,
                                   false, true, true, SyntaxList(),
                                   Dict{ClosureKey,ClosureInfo}(),
                                   Dict{ClosureKey,SyntaxTree}())
    ex_out = closure_convert_lambda(ctx_out, ex, children(ex[3]))
    if !isempty(ctx_out.toplevel_stmts)
        throw(LoweringError(first(ctx_out.toplevel_stmts), "top level code was found outside any top level context. `@generated` functions may not contain closures, including `do` syntax and generators/comprehension"))
    end
    ctx_out, flatten_blocks(ex_out)
end
```
-/
def convertClosures (mod : Nat) (ex : Syn) (fuel : Nat := defaultFuel) : C Syn := do
  match ex.children with
  | lbs :: _ :: sps :: _ =>
    let lb := lambdaBindings lbs
    let c : CCtx := { mod, top := lb, lam := lb, toplevel := false, lifted := true, toplevelPure := true }
    let out ← closureConvertLambda (convertClosuresRec fuel) c ex sps.children
    if !(← get).stmts.isEmpty then throw (.lowering "closure-in-generated")
    return flattenBlocks out
  | _ => cinternal

end JuliaLean.JuliaLowering.scope
