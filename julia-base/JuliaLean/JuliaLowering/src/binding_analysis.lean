import JuliaLean.JuliaLowering.src.scope_analysis

/-!
Source-mirrored model of `JuliaLowering/src/binding_analysis.jl` at
66a914b83c971861d1ff169732955a965a517586: the def-use analysis that decides which captured
variables do not need a `Core.Box`, and which locals are always defined.

The visitors take fuel and return `none` when it runs out. The sets of `DefUseState` are lists
without repeats. `Caps` holds the facts about closures that the visitor looks up: the captured
bindings of a lambda, and the lambdas of a closure type.

`resolveScopes` at the end is the whole pass, `resolve_scopes(ctx::DesugaringContext, ...)`.
-/

namespace JuliaLean.JuliaLowering.scope

/-- `mutable struct DefUseState`. `lambda_id` and `args` do not change, so they are in `DuEnv`.

Julia source: JuliaLowering/src/binding_analysis.jl:62-102 @ 66a914b83c971861d1ff169732955a965a517586
```julia
"""
    DefUseState

State for def-use analysis (flisp-compatible tables for tracking variable def and use).

Fields:
- `unused`: candidate variables not yet used (read) in current block
- `live`: variables that have been assigned in current block
- `seen`: all variables we've seen assigned
- `decl`: variables scoped in current scope (via `local` or an argument)
- `decl_outside_loop`: variables scoped in scope outside loop (via `local` or an argument)
- `args`: argument variables (never undefined, special handling in mark_used!)
"""
mutable struct DefUseState
    const lambda_id::ScopeId
    const unused::Set{IdTag}
    const live::Set{IdTag}
    const seen::Set{IdTag}
    decl::Set{IdTag}
    decl_outside_loop::Set{IdTag}
    const args::Set{IdTag}

    function DefUseState(lambda_id, ctx, candidates)
        unused = copy(candidates)
        live = Set{IdTag}()
        seen = Set{IdTag}()
        decl = Set{IdTag}()
        decl_outside_loop = Set{IdTag}()
        args = Set{IdTag}()
        # Initialize decl and args with arguments since they're implicitly declared outside any loop
        for id in candidates
            binfo = get_binding(ctx, id)
            if binfo.kind == :argument
                push!(decl, id)
                push!(args, id)
            end
        end
        return new(lambda_id, unused, live, seen, decl, decl_outside_loop, args)
    end
end

```
-/
structure DefUse where
  unused : List Nat
  live : List Nat := []
  seen : List Nat := []
  decl : List Nat := []
  declOutsideLoop : List Nat := []
  deriving Repr, Inhabited, DecidableEq

structure DuEnv where
  lambdaId : Nat
  args : List Nat
  /-- Captured bindings of the lambda with this scope: the keys of `locals_capt` that map to `true`. -/
  captured : Nat → List Nat
  /-- `ctx.closure_bindings[ck].lambdas`, or `none` without the key. -/
  closure : ClosureKey → Option (List Nat)

def unionL (a b : List Nat) : List Nat := b.foldl ins a

/-- `du_kill!(state)`

Julia source: JuliaLowering/src/binding_analysis.jl:104-111 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# so variables assigned in one branch may not have been assigned.
# Move live variables back to unused to require re-assignment.
# NOTE: This is NOT needed at branch points (return/break/goto) because
# code after them is unreachable - only at merge points (if/while/label).
function du_kill!(state::DefUseState)
    union!(state.unused, state.live)
    empty!(state.live)
end
```
-/
def DefUse.kill (s : DefUse) : DefUse := { s with unused := unionL s.unused s.live, live := [] }

/-- `du_restore!(state, prev)`

Julia source: JuliaLowering/src/binding_analysis.jl:113-130 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Restore live to a previous state, moving new additions back to unused
function du_restore!(state::DefUseState, prev)
    for id in state.decl_outside_loop
        if (id in prev) && !(id in state.unused)
            # This variable was 'used' inside this branch, but it's declared
            # outside of a loop so it may see the dominating assignment execute
            # multiple times. Invalidate it here for soundness.
            delete!(prev, id)
        end
    end
    for id in state.live
        if !(id in prev)
            push!(state.unused, id)
        end
    end
    empty!(state.live)
    union!(state.live, prev)
end
```
-/
def DefUse.restore (s : DefUse) (prev : List Nat) : DefUse :=
  let prev := prev.filter fun id => !(s.declOutsideLoop.contains id && !s.unused.contains id)
  { s with unused := unionL s.unused (s.live.filter fun id => !prev.contains id), live := prev }

/-- `du_enter_loop!(state)`. The caller keeps the old state for `leaveLoop`.

Julia source: JuliaLowering/src/binding_analysis.jl:132-144 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# At the beginning of a loop, move all active decls into the "decl_outside_loop" set.
function du_enter_loop!(state::DefUseState)
    prev_decl_outside_loop = state.decl_outside_loop
    state.decl_outside_loop = state.decl
    state.decl = copy(state.decl)
    return prev_decl_outside_loop
end

# At the end of a loop, restore the previous set of "declared" variables.
function du_leave_loop!(state::DefUseState, prev_decl_outside_loop)
    state.decl = state.decl_outside_loop
    state.decl_outside_loop = prev_decl_outside_loop
end
```
-/
def DefUse.enterLoop (s : DefUse) : DefUse := { s with declOutsideLoop := s.decl }
def DefUse.leaveLoop (s : DefUse) (prevDeclOutsideLoop : List Nat) : DefUse :=
  { s with decl := s.declOutsideLoop, declOutsideLoop := prevDeclOutsideLoop }

/-- `du_mark_used!(state, var_id)`

Julia source: JuliaLowering/src/binding_analysis.jl:146-153 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# When a variable is used (read), remove from unused.
# Note: arguments are only "used" for purposes of this analysis when
# they are captured, since they are never undefined.
function du_mark_used!(state::DefUseState, var_id)
    if var_id in state.unused && !(var_id in state.args)
        delete!(state.unused, var_id)
    end
end
```
-/
def DefUse.markUsed (s : DefUse) (args : List Nat) (v : Nat) : DefUse :=
  if s.unused.contains v && !args.contains v then { s with unused := del s.unused v } else s

/-- `du_mark_captured!(state, var_id)`

Julia source: JuliaLowering/src/binding_analysis.jl:155-160 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# When a variable is captured by a nested lambda before being assigned
function du_mark_captured!(state::DefUseState, var_id)
    if var_id in state.unused
        delete!(state.unused, var_id)
    end
end
```
-/
def DefUse.markCaptured (s : DefUse) (v : Nat) : DefUse :=
  if s.unused.contains v then { s with unused := del s.unused v } else s

/-- `du_assign!(state, var_id)`

Julia source: JuliaLowering/src/binding_analysis.jl:162-169 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# When a variable is assigned, move from unused to live
function du_assign!(state::DefUseState, var_id)
    if var_id in state.unused
        push!(state.live, var_id)
        push!(state.seen, var_id)
        delete!(state.unused, var_id)
    end
end
```
-/
def DefUse.assign (s : DefUse) (v : Nat) : DefUse :=
  if s.unused.contains v then
    { s with live := ins s.live v, seen := ins s.seen v, unused := del s.unused v }
  else s

/-- `du_declare!(state, var_id)`

Julia source: JuliaLowering/src/binding_analysis.jl:171-176 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Track local declarations for loop handling
function du_declare!(state::DefUseState, var_id)
    if var_id in state.unused
        push!(state.decl, var_id)
    end
end
```
-/
def DefUse.declare (s : DefUse) (v : Nat) : DefUse :=
  if s.unused.contains v then { s with decl := ins s.decl v } else s

/-- `children(flatten_ex(ex))`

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
def flattenEx (k : H) : Nat → List Syn → Option (List Syn)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, e :: es => do
    let xs ← if e.head = k then flattenEx k n e.children else some [e]
    return xs ++ (← flattenEx k n es)

/-- Heads that `du_visit!` skips by name.

Julia source: JuliaLowering/src/binding_analysis.jl:356-360 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        k in (:local, :always_defined, :meta, :inbounds, :boundscheck, :noinline,
              :loopinfo, :decl, :with_static_parameters, :toplevel_butfirst, :global,
              :globalref, :constdecl, :atomic, :toplevel, :module, :error,
              :gc_preserve_begin, :gc_preserve_end, :export, :public, :inline)

```
-/
def duIgnored (e : Syn) : Bool :=
  e.isLeaf || isQuoted e ||
  match e.head with
  | .local_ | .alwaysDefined | .meta_ | .inbounds | .noinline | .loopinfo | .decl | .global
  | .globalref | .constdecl | .toplevel | .module_ | .inline => true
  | .other s => ["boundscheck", "with_static_parameters", "toplevel_butfirst", "atomic", "error",
      "gc_preserve_begin", "gc_preserve_end", "export", "public"].contains s
  | _ => false

/-- Visit in order and combine the results with `|`. -/
def duList (f : Syn → DefUse → Option (Bool × DefUse)) :
    List Syn → Bool → DefUse → Option (Bool × DefUse)
  | [], hl, s => some (hl, s)
  | e :: es, hl, s =>
    match f e s with
    | none => none
    | some (h, s) => duList f es (hl || h) s

/-- The first loop of the `&&`/`||` branch: also returns `prevs`, the last one first. -/
def duTerms (f : Syn → DefUse → Option (Bool × DefUse)) :
    List Syn → List (List Nat) → Bool → DefUse → Option (List (List Nat) × Bool × DefUse)
  | [], prevs, hl, s => some (prevs, hl, s)
  | e :: es, prevs, hl, s =>
    match f e s.kill with
    | none => none
    | some (h, s') => duTerms f es (s.live :: prevs) (hl || h) s'

/-- The second loop of the `&&`/`||` branch. -/
def duUnwind (hasLabel : Bool) (prevs : List (List Nat)) (s : DefUse) : DefUse :=
  prevs.foldl (fun s prev => if hasLabel then s.kill else s.kill.restore prev) s

/-- The children loop of the `if`/`try` branch, which calls `du_kill!` after each child. -/
def duBranches (f : Syn → DefUse → Option (Bool × DefUse)) :
    List Syn → Bool → DefUse → Option (Bool × DefUse)
  | [], hl, s => some (hl, s)
  | e :: es, hl, s =>
    match f e s with
    | none => none
    | some (h, s) => duBranches f es (hl || h) s.kill

def duMarkAll (vs : List Nat) (s : DefUse) : DefUse := vs.foldl (·.markCaptured ·) s

mutual
/-- `du_visit_test!(ctx, state, e)`

Julia source: JuliaLowering/src/binding_analysis.jl:178-194 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function du_visit_test!(ctx, state::DefUseState, e)
    k = head(e)
    has_label = false
    if k === :&&
        for term in children(flatten_ex(e))
            has_label |= du_visit!(ctx, state, term)
        end
        return has_label
    elseif k === :block && numchildren(e) >= 1
        for child in children(e)[1:end-1]
            has_label |= du_visit!(ctx, state, child)
        end
        return has_label | du_visit_test!(ctx, state, e[end])
    else
        return du_visit!(ctx, state, e)
    end
end
```
-/
def duVisitTest (env : DuEnv) : Nat → Syn → DefUse → Option (Bool × DefUse)
  | 0, _, _ => none
  | n + 1, e, s =>
    match e.head with
    | .and => do duList (duVisit env n) (← flattenEx .and n e.children) false s
    | .block =>
      match e.children.getLast? with
      | none => duVisit env n e s
      | some l => do
        let (h, s) ← duList (duVisit env n) e.children.dropLast false s
        let (h', s) ← duVisitTest env n l s
        return (h || h', s)
    | _ => duVisit env n e s

/-- `du_visit!(ctx, state, e)`: whether `e` contains a `@label`, and the new state.

Julia source: JuliaLowering/src/binding_analysis.jl:196-371 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Returns whether e contained a symboliclabel
function du_visit!(ctx, state::DefUseState, e)
    k = head(e)

    if k == :bindingid
        du_mark_used!(state, syntax_id(e))
        return false

    elseif k == :symboliclabel
        # Must check BEFORE is_leaf since symboliclabel is a leaf node
        du_kill!(state)
        return true

    elseif k == :label
        du_kill!(state)
        return false

    elseif k === :break || k === :symbolicgoto
        # this kill!() is not required for soundness since these are branch points
        # not merge points, but it's here for parity with flisp
        du_kill!(state)
        return false

    elseif k == :(=)
        # Visit RHS first, then record assignment
        has_label = du_visit!(ctx, state, e[2])
        lhs = e[1]
        if head(lhs) == :bindingid
            du_assign!(state, syntax_id(lhs))
        end
        return has_label

    elseif k == :lambda
        # Check captures from nested lambda
        for (id, is_capt) in lambda_bindings(e[1]).locals_capt
            if is_capt
                du_mark_captured!(state, id)
            end
        end
        # Don't recurse into nested lambdas - they have their own analysis
        return false

    elseif k == :local
        # Track local declarations for loop handling
        # Note: For typed locals like `local x::T`, the :local node only
        # contains the BindingId after desugaring. The type info is in
        # a separate :decl node. So we only need to handle :bindingid here.
        for child in children(e)
            if head(child) == :bindingid
                du_declare!(state, syntax_id(child))
            end
        end
        return false

    elseif k == :decl
        # Don't recurse into decl nodes - the BindingId is just a declaration,
        # not a use. We only need to visit the type expression.
        if numchildren(e) >= 2
            return du_visit!(ctx, state, e[2])
        end
        return false

    elseif k == :function_decl
        # [function_decl] defines and instantiates the closure type
        @assert head(e[1]) == :bindingid
        func_id = syntax_id(e[1])
        func_id in state.seen && return false
        ck = ClosureKey(func_id, state.lambda_id)
        if haskey(ctx.closure_bindings, ck)
            for lam in ctx.closure_bindings[ck].lambdas
                for (id, capt) in lam.locals_capt
                    capt && du_mark_captured!(state, id)
                end
            end
        end
        return false

    elseif k == :method_defs
        # XXX: the assignment is executed after the body, but flisp also makes
        # the mistake of modelling the assignment as dominating the body, so we
        # introduce boxes if it's corrected.
        if head(e[1]) === :bindingid
            du_assign!(state, syntax_id(e[1]))
        end
        has_label = false
        for child in children(e)
            has_label |= du_visit!(ctx, state, child)
        end
        return has_label

    elseif k == :no_method_defs
        du_assign!(state, syntax_id(e[1]))
        return false

    elseif k == :return
        has_label = numchildren(e) >= 1 ? du_visit!(ctx, state, e[1]) : false
        du_kill!(state) # not necessary, but included for flisp parity
        return has_label

    elseif k === :&& || k === :||
        prevs = Set{IdTag}[]
        has_label = false
        for (i, term) in enumerate(children(flatten_ex(e)))
            if i > 1
                push!(prevs, copy(state.live))
                du_kill!(state)
            end
            has_label |= du_visit!(ctx, state, term)
        end
        while !isempty(prevs)
            du_kill!(state)
            prev = pop!(prevs)
            has_label || du_restore!(state, prev)
        end
        return has_label

    elseif k === :if || k === :elseif || k === :trycatchelse || k === :tryfinally
        prev = copy(state.live)
        has_label = false
        for (i, child) in enumerate(children(e))
            has_label |= i == 1 && (k === :if || k === :elseif) ?
                du_visit_test!(ctx, state, child) : du_visit!(ctx, state, child)
            du_kill!(state)
        end
        if has_label
            # If there's a label inside, we could have skipped a prior
            # variable initialization
            return true
        else
            du_restore!(state, prev)
            return false
        end

    elseif k === :_while || k === :_do_while
        prev = copy(state.live)
        old_decl = du_enter_loop!(state)
        has_label = false
        for (i, child) in enumerate(children(e))
            has_label |= i == 1 && k === :_while ?
                du_visit_test!(ctx, state, child) : du_visit!(ctx, state, child)
        end
        du_leave_loop!(state, old_decl)
        if has_label
            du_kill!(state)
            return true
        else
            du_restore!(state, prev)
            return false
        end

    elseif k == :symbolicblock
        # Skip the first child (break target label) - it's not a @goto target
        # No save/restore needed: the body always executes (break just exits early)
        has_label = false
        for child in children(e)[2:end]
            has_label |= du_visit!(ctx, state, child)
        end
        return has_label

    elseif is_leaf(e) || is_quoted(e) ||
        k in (:local, :always_defined, :meta, :inbounds, :boundscheck, :noinline,
              :loopinfo, :decl, :with_static_parameters, :toplevel_butfirst, :global,
              :globalref, :constdecl, :atomic, :toplevel, :module, :error,
              :gc_preserve_begin, :gc_preserve_end, :export, :public, :inline)

        # Forms that don't interact with locals or affect control flow (likely more than is necessary).
        # flisp: `lambda-opt-ignored-exprs`
        return false

    else
        has_label = false
        for child in children(e)
            has_label |= du_visit!(ctx, state, child)
        end
        return has_label
    end
```
-/
def duVisit (env : DuEnv) : Nat → Syn → DefUse → Option (Bool × DefUse)
  | 0, _, _ => none
  | n + 1, e, s =>
    let visit := duVisit env n
    match e.head, e.children with
    | .bindingid, _ => some (false, s.markUsed env.args e.attr.id)
    | .symboliclabel, _ => some (true, s.kill)
    | .label, _ | .break_, _ | .symbolicgoto, _ => some (false, s.kill)
    | .assign, lhs :: rhs :: _ => do
      let (h, s) ← visit rhs s
      return (h, if lhs.head = .bindingid then s.assign lhs.attr.id else s)
    | .lambda, lbs :: _ => some (false, duMarkAll (env.captured lbs.attr.id) s)
    | .local_, cs =>
      some (false, cs.foldl (fun s c => if c.head = .bindingid then s.declare c.attr.id else s) s)
    | .decl, _ :: ty :: _ => visit ty s
    | .decl, _ => some (false, s)
    | .functionDecl, name :: _ =>
      if s.seen.contains name.attr.id then some (false, s)
      else match env.closure ⟨name.attr.id, env.lambdaId⟩ with
        | some lams => some (false, duMarkAll (lams.flatMap env.captured) s)
        | none => some (false, s)
    | .methodDefs, name :: _ =>
      duList visit e.children false (if name.head = .bindingid then s.assign name.attr.id else s)
    | .noMethodDefs, name :: _ => some (false, s.assign name.attr.id)
    | .return_, cs => do
      let (h, s) ← match cs with | c :: _ => visit c s | [] => some (false, s)
      return (h, s.kill)
    | .and, cs | .or, cs => do
      match ← flattenEx e.head n cs with
      | [] => return (false, s)
      | t :: ts =>
        let (h, s) ← visit t s
        let (prevs, h, s) ← duTerms visit ts [] h s
        return (h, duUnwind h prevs s)
    | .if_, c :: cs | .elseif, c :: cs => do
      let prev := s.live
      let (h, s) ← duVisitTest env n c s
      let (h, s) ← duBranches visit cs h s.kill
      return (h, if h then s else s.restore prev)
    | .trycatchelse, cs | .tryfinally, cs => do
      let prev := s.live
      let (h, s) ← duBranches visit cs false s
      return (h, if h then s else s.restore prev)
    | .while_, c :: cs => do
      let prev := s.live
      let old := s.declOutsideLoop
      let (h, s) ← duVisitTest env n c s.enterLoop
      let (h, s) ← duList visit cs h s
      let s := s.leaveLoop old
      return (h, if h then s.kill else s.restore prev)
    | .doWhile, cs => do
      let prev := s.live
      let old := s.declOutsideLoop
      let (h, s) ← duList visit cs false s.enterLoop
      let s := s.leaveLoop old
      return (h, if h then s.kill else s.restore prev)
    | .symbolicblock, _ :: cs => duList visit cs false s
    | _, cs => if duIgnored e then some (false, s) else duList visit cs false s
end

/-- The state at the start: `DefUseState(lambda_id, ctx, candidates)`. -/
def DefUse.init (candidates args : List Nat) : DefUse := { unused := candidates, decl := args }

/-- `_analyze_lambda_vars!(ctx, ex)`

Julia source: JuliaLowering/src/binding_analysis.jl:374-416 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _analyze_lambda_vars!(ctx::VariableAnalysisContext, ex)
    candidates = Set{IdTag}()
    for (id, from_outer_lambda) in lambda_bindings(ex[1]).locals_capt
        b = get_binding(ctx, id)
        from_outer_lambda && continue
        if b.is_assigned_once && b.kind in (:local, :argument)
            push!(candidates, id)
        end
    end
    isempty(candidates) && return

    state = DefUseState(lambda_bindings(ex[1]).scope_id, ctx, candidates)
    @stm ex begin
        [:lambda _ _ _ body] -> du_visit!(ctx, state, body)
        [:lambda _ _ _ body rett] -> (du_visit!(ctx, state, body);
                                      du_visit!(ctx, state, rett))
        [:toplevel_lambda _ _ _ body] -> du_visit!(ctx, state, body)
        [:generated_lambda _ _ _ body] -> du_visit!(ctx, state, body)
    end

    for id in union(state.live, state.unused)
        if id in state.seen
            b = get_binding(ctx, id)
            b.unboxed = true
            b.is_always_defined = true
        end
    end

    # A single (scope-dominating) assignment implies unboxed even if we gave up above
    for id in candidates
        b = get_binding(ctx, id)
        # XXX: This uses is-always-defined to imply that the assignment is defined
        #      everywhere in its scope, which then implies that the one definition
        #      executes only once dynamically.
        #      (i.e. it forbids single-assignment to `x` in an inner loop)
        #
        #      If this flag becomes broader and only considers definedness-at-use
        #      then this check (taken from `julia-syntax.scm`) becomes unsound.
        if b.kind === :local && b.is_always_defined && b.is_assigned_once
            b.unboxed = true
        end
    end
end
```
-/
def analyzeLambdaVars (fuel : Nat) (ex : Syn) : M Unit := do
  match ex.children with
  | lbs :: _ :: _ :: body :: ret =>
    let own := ((← bindingsOf lbs.attr.id).filter (!·.2)).map (·.1)
    let candidates ← own.filterM fun id => do
      let b ← binfo id
      return b.isAssignedOnce && (b.kind = .local_ || b.kind = .argument)
    if candidates.isEmpty then return
    let args ← candidates.filterM fun id => return (← binfo id).kind = .argument
    let st ← get
    let env : DuEnv := {
      lambdaId := lbs.attr.id, args
      captured := fun sid => (((st.scopes[sid - 1]?.bind (·.localsCapt)).getD []).filter (·.2)).map (·.1)
      closure := fun ck => (look st.closureBindings ck).map (·.lambdas) }
    if !ret.isEmpty && ex.head != .lambda then internal
    match duList (duVisit env fuel) (body :: ret) false (.init candidates args) with
    | none => throw .fuel
    | some (_, s) =>
      for id in unionL s.live s.unused do
        if s.seen.contains id then
          modBinding id fun b => { b with unboxed := true, isAlwaysDefined := true }
      for id in candidates do
        modBinding id fun b =>
          if b.kind = .local_ && b.isAlwaysDefined && b.isAssignedOnce then { b with unboxed := true }
          else b
  | _ => internal

/-- `_analyze_nested_lambdas!(ctx, ex)`, with `analyze_def_and_use!` for a lambda.

Julia source: JuliaLowering/src/binding_analysis.jl:23-60 @ 66a914b83c971861d1ff169732955a965a517586
```julia

"""
    analyze_def_and_use!(ctx, ex)

Perform tree-based def-use analysis to find captured variables that are assigned
before any closure captures them and not modified afterward. For such variables,
as an abuse of binding flags we can mark them as `unboxed=true` to avoid
unnecessary `Core.Box` allocations during closure conversion.

This is called on the outermost lambda, and recursively processes nested lambdas.
"""
function analyze_def_and_use!(ctx, ex)
    @stm ex begin
        [:lambda _ _ _ body _...] -> begin
            _analyze_nested_lambdas!(ctx, body)
            _analyze_lambda_vars!(ctx, ex)
        end
        [:toplevel_lambda _ _ _ body _...] -> begin
            _analyze_nested_lambdas!(ctx, body)
            _analyze_lambda_vars!(ctx, ex)
        end
        [:generated_lambda _ _ _ body _...] -> begin
            _analyze_nested_lambdas!(ctx, body)
            _analyze_lambda_vars!(ctx, ex)
        end
    end
end

function _analyze_nested_lambdas!(ctx, ex)
    k = head(ex)
    if k === :lambda || k === :toplevel_lambda || k === :generated_lambda
        analyze_def_and_use!(ctx, ex)
    elseif !is_leaf(ex) && !is_quoted(ex)
        for child in children(ex)
            _analyze_nested_lambdas!(ctx, child)
        end
    end
end
```
-/
def analyzeDefAndUse : Nat → Syn → M Unit
  | 0, _ => throw .fuel
  | n + 1, ex => do
    if ex.head = .lambda || ex.head = .toplevelLambda || ex.head = .generatedLambda then
      match ex.children with
      | _ :: _ :: _ :: body :: _ =>
        analyzeDefAndUse n body
        analyzeLambdaVars n ex
      | _ => internal
    else if !ex.isLeaf && !isQuoted ex then
      for e in ex.children do analyzeDefAndUse n e

/-- `resolve_scopes(ctx::DesugaringContext, ex, warn, softscope; world)`

Julia source: JuliaLowering/src/scope_analysis.jl:939-973 @ 66a914b83c971861d1ff169732955a965a517586
```julia
"""
This pass analyzes scopes and the names (locals/globals etc) used within them.

Names of kind `:identifier` are transformed into binding identifiers of
kind `:bindingid`. The associated `Bindings` table in the context records
metadata about each binding.

This pass also records the set of binding IDs used locally within the
enclosing lambda form and information about variables captured by closures.
"""
@fzone "JL: resolve_scopes" function resolve_scopes(ctx::DesugaringContext, ex,
                                                    warn::Bool, softscope::Bool;
                                                    world::UInt=ctx.world)
    enable_soft_scopes = softscope || contains_softscope_marker(ex)
    ctx2 = ScopeResolutionContext(ctx.layer, ctx.bindings,
                                  Dict{ScopeLayer, Int}(),
                                  Vector{ScopeInfo}(), Vector{ScopeId}(),
                                  Dict(), Dict{IdTag, IdTag}(),
                                  Dict{IdTag, Vector{IdTag}}(),
                                  enable_soft_scopes,
                                  world, Dict{ScopeId, IdTag}())
    ex2 = resolve_scopes(ctx2, ex)
    warn && !enable_soft_scopes && (Base.JLOptions().warn_scope == 1) &&
        for b in ctx2.bindings.info
            b.is_ambiguous_local && warn_ambiguous_local(ctx2, b)
        end
    ctx3 = VariableAnalysisContext(ctx2.layer, ctx2.bindings,
                                   ctx2.scopes, lambda_bindings(ex2[1]), true,
                                   SyntaxList(), Vector{ClosureKey}(),
                                   Dict{ClosureKey,ClosureBindings}(),
                                   ctx2.sp_typevars, ctx2.tv_deps, Set{IdTag}())
    analyze_variables!(ctx3, ex2)
    analyze_def_and_use!(ctx3, ex2)
    ctx3, ex2
end
```
-/
def resolveScopes (env : Env) (ex : Syn) (fuel : Nat := defaultFuel) : M Syn := do
  let env := { env with
    enableSoftScopes := env.enableSoftScopes || containsSoftscopeMarker fuel ex }
  let ex2 ← resolveOnly env fuel ex
  match ex2.children with
  | lbs :: _ =>
    analyzeVariables fuel { lam := lbs.attr.id, lifted := true } ex2
    analyzeDefAndUse fuel ex2
    return ex2
  | [] => internal

end JuliaLean.JuliaLowering.scope
