/-!
Source-mirrored model of a part of `JuliaLowering/src/desugaring.jl` at
66a914b83c971861d1ff169732955a965a517586: assignment, destructuring, comparison chains, indexing,
fused broadcasting, generators and comprehensions, concatenation, `let`, `for`, named tuples and
calls. The pass rewrites a tree to a tree with fewer kinds of nodes.

* `Ex` is a syntax tree after `est_to_dst`. A node is a `K` (its head, and its value for a leaf)
  and its children. The user's names are numbers.
* `newsym` gives a name in a scope layer of its own, so no name of the user is equal to it. Here it
  is `Nm.new n`. `ssavar` gives `K.ssa n`. The numbers are used in another order than in Julia.
* `F` lists the functions and types that the pass or a test program names. `Orig.ident` is a name
  in the source, `Orig.top` is `Base.name` and `Orig.core` is `Core.name`.
* A `LoweringError` has one short code per message. `Err.internal` is a failed `@jl_assert`.
* The recursion takes fuel. Running out is `Err.fuel`, never a Julia outcome.
* `St.fixed` is not in Julia. It turns on a small fix for each known wrong result (see `bugs/`), so
  that the difftest can check that nothing else changes what a program does. It is `false` in all
  statements about Julia.
* Left out, with the error `unmodelled`: function definitions (`->` is kept, with an expanded body),
  `const` and `global`, `try`, assignment to `T{X}`, `::` around another target than a name,
  functions as `let` bindings, and `return`.
* Left out without an error: source locations, the attribute `is_called`, and macro hygiene.
-/

namespace JuliaLean.JuliaLowering.desugar

/-- Functions and types that a tree can name. -/
inductive F where
  -- names in test programs
  | lg | arr | add | mul | lt | eq | pairArrow | colon | tyInt | tyAny | kf | mat | box
  | itr
  -- `top` and `core` names
  | setindex | getindex | firstindex | lastindex | length | indexedIterate | rest | splitRest
  | iterate | getproperty | setproperty | broadcasted | broadcastedKwsyntax | andand | oror
  | dotview | dotgetproperty | identity | materialize | materializeB | band | first
  | linearIndices | addInt | iteratorSize | sizeUnknown | arrayFor | push | product | filter
  | generator | flatten | collect | notInt | vect | hcat | typedHcat | vcat | typedVcat | hvcat
  | typedHvcat | hvcatRows | typedHvcatRows | hvncat | typedHvncat | merge | isempty | string
  | convert | broadcastFunction
  | getfield | tuple | applyIterate | kwcall | namedTuple | typeassert | isa | egal | applyType
  deriving DecidableEq, Repr, Inhabited

/-- Where the name of an `F` comes from. -/
inductive Orig where
  | ident | top | core
  deriving DecidableEq, Repr, Inhabited

/-- Names of variables, fields and keywords. `user 1` is `_`. -/
inductive Nm where
  | user (n : Nat) | begin_ | end_ | new (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Labels of blocks: the two of a loop, and the names of the user. -/
inductive Lab where
  | loopExit | loopCont | name (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Heads of nodes. The comment is the head in Julia when it is not clear. -/
inductive K where
  -- leaves
  | ident (x : Nm) | placeholder | ssa (n : Nat) | int (n : Int) | bool (b : Bool) | nothing
  | symbol (x : Nm) | fn (o : Orig) (f : F) | hardScope | neutralScope
  /-- `:symbol`, the name of an `:assert`: `require_existing_locals` -/
  | requireExistingLocals
  -- forms that the pass keeps
  | call | block | assign | local_ | decl | alwaysDefined | removable | if_ | and | or
  | scopeBlock | symbolicblock (l : Lab) | while_ | doWhile | brk (l : Lab) | assert | arrow
  -- forms that the pass removes
  | dotcall | tuple | splat | ref | dot
  /-- `(. op)`, a dotted operator in a comparison -/
  | dotop
  | parameters | kw
  /-- `::` -/
  | dcl
  | comparison | dotand | dotor
  /-- `op=`, `.op=` and `.=` -/
  | update | dotupdate | dotassign
  | let_ | for_ | whileSrc | iteration | in_ | filter | outer | generator | comprehension
  | typedComprehension | break_ | continue_ | vect | hcat | typedHcat | vcat | typedVcat | row
  | nrow | ncat | typedNcat | curly | string
  deriving DecidableEq, Repr, Inhabited

inductive Ex where
  | mk (k : K) (cs : List Ex)
  deriving Repr, Inhabited

namespace Ex
def k : Ex → K | mk k _ => k
def cs : Ex → List Ex | mk _ cs => cs
end Ex

mutual
def Ex.beq : Ex → Ex → Bool
  | .mk k cs, .mk k' cs' => k = k' && Ex.beqL cs cs'
def Ex.beqL : List Ex → List Ex → Bool
  | [], [] => true
  | a :: as, b :: bs => Ex.beq a b && Ex.beqL as bs
  | _, _ => false
end
instance : BEq Ex := ⟨Ex.beq⟩

abbrev nd (k : K) (cs : List Ex) : Ex := .mk k cs
abbrev lf (k : K) : Ex := .mk k []
def top (f : F) : Ex := lf (.fn .top f)
def core (f : F) : Ex := lf (.fn .core f)
def int (n : Nat) : Ex := lf (.int n)
def call (f : Ex) (args : List Ex) : Ex := nd .call (f :: args)
def assign (l r : Ex) : Ex := nd .assign [l, r]
def block (cs : List Ex) : Ex := nd .block cs

/-- Codes of the `LoweringError`s of the modelled functions, and the ways to have no answer. -/
inductive Err where
  | invalidLocation | multipleSlurp | tooFewValues | propertySemicolon | misplacedAssignment
  | semicolonInArray | semicolonInTuple | dotcallTarget | typedHcatTarget | typedVcatTarget
  | vectTarget | multipleLocation | letLocation | fieldName | splatFieldValue | repeatedName
  | invalidElement | nestedRows | badDimension | mixedRows | ncatSplat | iterationSpec
  | internal | unmodelled | fuel
  deriving DecidableEq, Repr, Inhabited

/-- `mutable struct DesugaringContext`: only the counters for new names.

Julia source: JuliaLowering/src/desugaring.jl:3-8 @ 66a914b83c971861d1ff169732955a965a517586
```julia
mutable struct DesugaringContext <: AbstractLoweringContext
    const layer::ScopeLayer
    const bindings::Bindings
    const ssa_mapping::Dict{Int, IdTag}
    const world::UInt
end
```
-/
structure St where
  nextSsa : Nat := 0
  nextName : Nat := 0
  /-- Use the candidate fixes. -/
  fixed : Bool := false
  deriving Repr, Inhabited

abbrev M := StateT St (Except Err)

/-- `ssavar(ctx, srcref)` -/
def ssavar : M Ex := fun s => .ok (lf (.ssa s.nextSsa), { s with nextSsa := s.nextSsa + 1 })

/-- `newsym(ctx, src, name)`

Julia source: JuliaLowering/src/desugaring.jl:92-99 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Generating a new_local_binding or ssaval should only be done if we can
# guarantee there's some scope it's declared in, and that it's not declared or
# used outside of that scope (binding capture is OK).  This is the alternative.
function newsym(ctx, src::SyntaxTree, name::String; unused=false)
    h = unused ? :placeholder : :identifier
    out = @mknode(; head=h, source=src, value=name, children=nothing,
                  meta=src.meta, context=new_internal_context(src))
end
```
-/
def newsym : M Ex := fun s =>
  .ok (lf (.ident (.new s.nextName)), { s with nextName := s.nextName + 1 })

def fixed : M Bool := fun s => .ok (s.fixed, s)

/-- `is_identifier_like(ex)`

Julia source: JuliaLowering/src/ast.jl:378-381 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_identifier_like(ex)
    k = head(ex)
    k == :identifier || k == :bindingid || k == :placeholder
end
```
-/
def isIdentifierLike (e : Ex) : Bool := match e.k with
  | .ident _ | .fn .ident _ | .ssa _ | .placeholder => true
  | _ => false

/-- `is_ssa(ctx, ex)` -/
def isSsa (e : Ex) : Bool := match e.k with | .ssa _ => true | _ => false

/-- `is_same_identifier_like(ex, y)`

Julia source: JuliaLowering/src/desugaring.jl:19-24 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Return true when `x` and `y` are "the same identifier", but also works with
# bindings (and hence ssa vars). See also `is_identifier_like()`
function is_same_identifier_like(ex::SyntaxTree, y::SyntaxTree)
    return (head(ex) == :identifier && head(y) == :identifier && NameKey(ex) == NameKey(y)) ||
           (head(ex) == :bindingid  && head(y) == :bindingid  && syntax_id(ex) == syntax_id(y))
end
```
-/
def isSameIdentifierLike (x y : Ex) : Bool := match x.k, y.k with
  | .ident a, .ident b => a = b
  | .fn .ident a, .fn .ident b => a = b
  | .ssa a, .ssa b => a = b
  | _, _ => false

/-- `is_leaf(ex) || is_quoted(ex)`, for the forms that the model has. -/
def isLeaf (e : Ex) : Bool := match e.k with
  | .ident _ | .placeholder | .ssa _ | .int _ | .bool _ | .nothing | .symbol _ | .fn _ _
  | .hardScope | .neutralScope | .requireExistingLocals => true
  | _ => false

/-- `is_effect_free(ex)`

Julia source: JuliaLowering/src/desugaring.jl:55-64 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Identify some expressions that are safe to repeat
#
# TODO: Can we use this in more places?
function is_effect_free(ex)
    k = head(ex)
    # TODO: metas
    is_identifier_like(ex) || k == :symbol ||
        k == :inert || k == :syntaxinert || k == :top ||
        k == :core || k == :value || k == :nothing
end
```
-/
def isEffectFree (e : Ex) : Bool := isIdentifierLike e || match e.k with
  | .symbol _ | .fn _ _ | .int _ | .bool _ | .nothing => true
  | _ => false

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
def isSimpleAtom (e : Ex) : Bool := match e.k with
  | .symbol _ | .int _ | .bool _ | .ssa _ | .nothing => true
  | _ => false

def isSplat (e : Ex) : Bool := e.k == .splat
def isParameters (e : Ex) : Bool := e.k == .parameters

/-- `has_parameters(args)`: `est_to_dst` puts the `:parameters` last. -/
def hasParameters (args : List Ex) : Bool := match args.getLast? with
  | some e => isParameters e
  | none => false

/-- `any_assignment(exs)` -/
def anyAssignment (es : List Ex) : Bool := es.any (·.k == .assign)

/-- `check_no_parameters(ex, msg)`

Julia source: JuliaLowering/src/desugaring.jl:66-71 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function check_no_parameters(ex::SyntaxTree, msg)
    i = find_parameters_ind(children(ex))
    if i > 0
        throw(LoweringError(ex[i], msg))
    end
end
```
-/
def checkNoParameters (args : List Ex) (e : Err) : M Unit :=
  if hasParameters args then throw e else pure ()

/-- `check_no_assignment(exs, msg)`

Julia source: JuliaLowering/src/desugaring.jl:73-78 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function check_no_assignment(exs, msg="misplaced assignment statement in `[ ... ]`")
    i = findfirst(head(e) == :(=) || head(e) == :kw for e in exs)
    if !isnothing(i)
        throw(LoweringError(exs[i], msg))
    end
end
```
-/
def checkNoAssignment (es : List Ex) : M Unit :=
  if es.any fun e => e.k == .assign || e.k == .kw then throw .misplacedAssignment else pure ()

/-- `emit_assign_tmp(stmts, ctx, ex)`. It gives the statements to add and the variable.

Julia source: JuliaLowering/src/ast.jl:103-111 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function emit_assign_tmp(stmts::Vector{SyntaxTree}, ctx, ex, name="tmp")
    if is_ssa(ctx, ex)
        return ex
    end
    var = ssavar(ctx, ex, name)
    push!(stmts, @mknode(;source=ex, context=ex.context,
                         head=:(=), children=SyntaxList(var, ex)))
    var
end
```
-/
def emitAssignTmp (e : Ex) : M (List Ex × Ex) := do
  if isSsa e then return ([], e)
  let v ← ssavar
  return ([assign v e], v)

/-! ### Destructuring -/

/-- The end of the loop for a slurp in `tuple_to_assignments`: terms of both sides, last first,
that match in pairs. It leaves one term on the right. The results are the terms before the pairs
and the pairs, in source order. -/
def matchEnds : List Ex → List Ex → List Ex → List Ex → List Ex × List Ex × List Ex × List Ex
  | l :: ls, r :: r' :: rs, tl, tr =>
    if isSplat l || isSplat r then ((l :: ls).reverse, (r :: r' :: rs).reverse, tl, tr)
    else matchEnds ls (r' :: rs) (l :: tl) (r :: tr)
  | ls, rs, tl, tr => (ls.reverse, rs.reverse, tl, tr)

/-- The second loop of `tuple_to_assignments`. The first argument is fuel: one for each term. -/
def assignTerms : Nat → List Ex → List Ex → M (List Ex)
  | _, [], _ => return []
  | 0, _, _ => throw .fuel
  | n + 1, l :: ls, rs =>
    if isSplat l then do
      let (ml, mr, tl, tr) := matchEnds ls.reverse rs.reverse [] []
      let (s, middle) ← emitAssignTmp (nd .tuple mr)
      let a := if ml.isEmpty then assign (l.cs.headD default) middle
        else assign (nd .tuple (l :: ml)) middle
      return s ++ a :: (← assignTerms n tl tr)
    else match rs with
      | [] => throw .internal
      | r :: rs =>
        if isSplat r then return [assign (nd .tuple (l :: ls)) (r.cs.headD default)]
        else return assign l r :: (← assignTerms n ls rs)

/-- The first loop of `tuple_to_assignments`: temporaries for the right side. -/
def rhsTmps : List Ex → M (List Ex × List Ex)
  | [] => return ([], [])
  | rh :: rhs => do
    let r := if isSplat rh then rh.cs.headD default else rh
    let (s, t) ← match r.k with
      | .int _ | .bool _ | .symbol _ | .fn .top _ | .fn .core _ => pure ([], rh)
      | _ => do
        let (s, tmp) ← emitAssignTmp r
        pure (s, if isSplat rh then nd .splat [tmp] else tmp)
    let (ss, ts) ← rhsTmps rhs
    return (s ++ ss, t :: ts)

/-- `tuple_to_assignments(ctx, ex, is_const)`

Julia source: JuliaLowering/src/desugaring.jl:147-266 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Convert things like `(x,y,z) = (a,b,c)` to assignments, eliminating the
# tuple. Includes support for slurping/splatting. This function assumes that
# `_tuple_sides_match` returns true, so the following have already been
# checked:
#   * There's max one `...` on the left hand side
#   * There's max one `...` on the right hand side, in the last place, or
#     matched with an lhs... in the last place. (required so that
#     pairwise-matching terms from the right is valid)
#   * Neither side has any key=val terms or parameter blocks
#
# Tuple elimination must act /as if/ the right hand side tuple was first
# constructed followed by destructuring. In particular, any side effects due to
# evaluating the individual terms in the right hand side tuple must happen in
# order.
function tuple_to_assignments(ctx, ex, is_const)
    lhs = ex[1]
    rhs = ex[2]
    wrap(asgn) = is_const ? (@ast ctx ex [:const asgn]) : asgn

    # Tuple elimination aims to turn assignments between tuples into lists of assignments.
    #
    # However, there's a complex interplay of side effects due to the
    # individual assignments and these can be surprisingly complicated to
    # model. For example `(x[i], y) = (f(), g)` can contain the following
    # surprises:
    # * `tmp = f()` calls `f` which might throw, or modify the bindings for
    #   `x` or `y`.
    # * `x[i] = tmp` is lowered to `setindex!` which might throw or modify the
    #   bindings for `x` or `y`.
    # * `g` might throw an `UndefVarError`
    #
    # Thus for correctness we introduce temporaries for all right hand sides
    # with observable side effects and ensure they're evaluated in order.
    n_lhs = numchildren(lhs)
    n_rhs = numchildren(rhs)
    stmts = SyntaxList()
    rhs_tmps = SyntaxList()
    for i in 1:n_rhs
        rh = rhs[i]
        r = if head(rh) == :...
            rh[1]
        else
            rh
        end
        k = head(r)
        if k == :value || k == :symbol || k == :inert ||
            k == :syntaxinert || k == :top || k == :core
            # Effect-free and nothrow right hand sides do not need a temporary
            # (we require nothrow because the order of rhs terms is observable
            #  due to sequencing, thus identifiers are not allowed)
        else
            # Example rhs which need a temporary
            # * `f()` - arbitrary side effects to any binding
            # * `z`   - might throw UndefVarError
            tmp = emit_assign_tmp(stmts, ctx, r)
            rh = head(rh) == :... ? @ast(ctx, rh, [:... tmp]) : tmp
        end
        push!(rhs_tmps, rh)
    end

    il = 0
    ir = 0
    while il < n_lhs
        il += 1
        ir += 1
        lh = lhs[il]
        if head(lh) == :...
            # Exactly one lhs `...` occurs in the middle somewhere, with a
            # general rhs which has at least as many non-`...` terms or one
            # `...` term at the end.
            # Examples:
            #   (x, ys..., z) = (a, b, c, d)
            #   (x, ys..., z) = (a, bs...)
            #   (xs..., y)    = (a, bs...)
            #   (xs...) = (a, b, c)
            # in this case we can pairwise-match arguments from the end
            # backward and emit a general tuple assignment for the middle.
            jl = n_lhs
            jr = n_rhs
            while jl > il && jr > ir
                if head(lhs[jl]) == :... || head(rhs_tmps[jr]) == :...
                    break
                end
                jl -= 1
                jr -= 1
            end
            middle = emit_assign_tmp(stmts, ctx,
                @ast(ctx, rhs, [:tuple rhs_tmps[ir:jr]...]),
                "rhs_tmp"
            )
            if il == jl
                # (x, ys...) = (a,b,c)
                # (x, ys...) = (a,bs...)
                # (ys...)    = ()
                push!(stmts, wrap(@ast ctx ex [:(=) lh[1] middle]))
            else
                # (x, ys..., z) = (a, b, c, d)
                # (x, ys..., z) = (a, bs...)
                # (xs..., y)    = (a, bs...)
                push!(stmts, wrap(@ast ctx ex [:(=) [:tuple lhs[il:jl]...] middle]))
            end
            # Continue with the remainder of the list of non-splat terms
            il = jl
            ir = jr
        else
            rh = rhs_tmps[ir]
            if head(rh) == :...
                push!(stmts, wrap(@ast ctx ex [:(=) [:tuple lhs[il:end]...] rh[1]]))
                break
            else
                push!(stmts, wrap(@ast ctx ex [:(=) lh rh]))
            end
        end
    end

    @ast ctx ex [:block
        stmts...
        [:removable [:tuple rhs_tmps...]]
    ]
end
```
-/
def tupleToAssignments (lhs rhs : List Ex) : M Ex := do
  let (s, tmps) ← rhsTmps rhs
  let as ← assignTerms (lhs.length + 1) lhs tmps
  return block (s ++ as ++ [nd .removable [nd .tuple tmps]])

/-- `sink_assignment(ctx, srcref, lhs, rhs)`

Julia source: JuliaLowering/src/desugaring.jl:268-283 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Create an assignment `$lhs = $rhs` where `lhs` must be "simple". If `rhs` is
# a block, sink the assignment into the last statement of the block to keep
# more expressions at top level. `rhs` should already be expanded.
#
# flisp: sink-assignment
function sink_assignment(ctx, srcref, lhs, rhs)
    @jl_assert is_identifier_like(lhs) lhs
    if head(rhs) == :block && numchildren(rhs) > 0
        @ast ctx srcref [:block
            rhs[1:end-1]...
            sink_assignment(ctx, rhs[end], lhs, rhs[end])
        ]
    else
        @ast ctx srcref [:(=) lhs rhs]
    end
end
```
-/
def sinkAssignment (lhs : Ex) : Nat → Ex → Ex
  | n + 1, .mk .block (c :: cs) =>
    let l := (c :: cs).getLast (by simp)
    block ((c :: cs).dropLast ++ [sinkAssignment lhs n l])
  | _, rhs => assign lhs rhs

/-- `_tuple_sides_match(lhs, rhs)`

Julia source: JuliaLowering/src/desugaring.jl:285-307 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _tuple_sides_match(lhs, rhs)
    N = max(length(lhs), length(rhs))
    for i = 1:N+1
        if i > length(lhs)
            # (x, y)        = (a, b)      # match
            # (x,)          = (a, b)      # no match
            return i > length(rhs)
        elseif head(lhs[i]) == :...
            # (x, ys..., z) = (a, b)      # match
            # (x, ys...)    = (a,)        # match
            return true
        elseif i > length(rhs)
            # (x, y)        = (a,)        # no match
            # (x, y, zs...) = (a,)        # no match
            return false
        elseif head(rhs[i]) == :...
            # (x, y)        = (as...,)    # match
            # (x, y, z)     = (a, bs...)  # match
            # (x, y)        = (as..., b)  # no match
            return i == length(rhs)
        end
    end
end
```
-/
def tupleSidesMatch : List Ex → List Ex → Bool
  | [], rs => rs.isEmpty
  | l :: ls, rs =>
    if isSplat l then true
    else match rs with
      | [] => false
      | r :: rs => if isSplat r then rs.isEmpty else tupleSidesMatch ls rs

/-- `lower_tuple_assignment(ctx, srcref, lhss, rhs)`

Julia source: JuliaLowering/src/desugaring.jl:309-322 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Lower `(lhss...) = rhs` in contexts where `rhs` must be a tuple at runtime
# by assuming that `getfield(rhs, i)` works and is efficient.
function lower_tuple_assignment(ctx, assignment_srcref, lhss, rhs)
    stmts = SyntaxList()
    tmp = emit_assign_tmp(stmts, ctx, rhs, "rhs_tmp")
    for (i, lh) in enumerate(lhss)
        push!(stmts, @ast ctx assignment_srcref [:(=)
            lh
            [:call "getfield"::core tmp i::value]
        ])
    end
    @mknode(;source=assignment_srcref, context=assignment_srcref.context,
            head=:block, children=stmts)
end
```
-/
def lowerTupleAssignment (lhss : List Ex) (rhs : Ex) : M Ex := do
  let (s, tmp) ← emitAssignTmp rhs
  return block (s ++ (lhss.zipIdx 1).map fun (l, i) =>
    assign l (call (core .getfield) [tmp, int i]))

/-- The loop of `_destructure`. `i` is the number of terms before this one since the last `...`.
The results are the statements and the statements for the end. -/
def destructureLoop (rec : Ex → M Ex) (iterstate : Ex) : List Ex → Nat → Ex → M (List Ex × List Ex)
  | [], _, _ => return ([], [])
  | lh :: lhs, i, rhs => do
    let i := i + 1
    let state := if i > 1 then [iterstate] else []
    let last := lhs.isEmpty
    let target := if isSplat lh then lh.cs.headD default else lh
    let direct := isIdentifierLike target && (target.k == .placeholder || !(← fixed))
    let (lh1, ends) ← if direct then pure (target, []) else do
      let tmp ← ssavar
      pure (tmp, [← rec (assign target tmp)])
    if isSplat lh then
      if last then
        let s ← if lh1.k == .placeholder then pure [] else
          pure [← rec (assign lh1 (call (top .rest) (rhs :: state)))]
        return (s, ends)
      else
        let tail ← ssavar
        let s ← rec (← lowerTupleAssignment [lh1, tail]
          (call (top .splitRest) ([rhs, int lhs.length] ++ state)))
        let (ss, es) ← destructureLoop rec iterstate lhs 0 tail
        return (s :: ss, ends ++ es)
    else
      let s ← rec (← lowerTupleAssignment (if last then [lh1] else [lh1, iterstate])
        (call (top .indexedIterate) ([rhs, int i] ++ state)))
      let (ss, es) ← destructureLoop rec iterstate lhs i rhs
      return ((if last then [] else [nd .local_ [iterstate]]) ++ s :: ss, ends ++ es)

/-- `_destructure(ctx, assignment_srcref, stmts, lhs, rhs, is_const)`. It gives the statements.

Julia source: JuliaLowering/src/desugaring.jl:324-426 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Implement destructuring with `lhs` a tuple expression (possibly with
# slurping) and `rhs` a general expression.
#
# Destructuring in this context is done via the iteration interface, though
# calls `Base.indexed_iterate()` to allow for a fast path in cases where the
# right hand side is directly indexable.
function _destructure(ctx, assignment_srcref, stmts, lhs, rhs, is_const)
    n_lhs = numchildren(lhs)
    iterstate = n_lhs > 0 ? newsym(ctx, rhs, "") : nothing

    end_stmts = SyntaxList()
    wrap(asgn) = is_const ? (@ast ctx assignment_srcref [:const asgn]) : asgn

    i = 0
    for lh in children(lhs)
        i += 1
        if head(lh) == :...
            lh1 = if is_identifier_like(lh[1]) && !is_const
                lh[1]
            else
                lhs_tmp = ssavar(ctx, lh[1], "lhs_tmp")
                push!(end_stmts, expand_forms_2(ctx, wrap(@ast ctx lh[1] [:(=) lh[1] lhs_tmp])))
                lhs_tmp
            end
            if i == n_lhs
                # Slurping as last lhs, eg, for `zs` in
                #   (x, y, zs...) = rhs
                if head(lh1) != :placeholder
                    push!(stmts, expand_forms_2(ctx,
                        @ast ctx assignment_srcref [:(=)
                            lh1
                            [:call
                                "rest"::top
                                rhs
                                if i > 1
                                    iterstate
                                end
                            ]
                        ]
                    ))
                end
            else
                # Slurping before last lhs. Eg, for `xs` in
                #   (xs..., y, z) = rhs
                # For this we call
                #   (xs, tail) = Base.split_rest(...)
                # then continue iteration with `tail` as new rhs.
                tail = ssavar(ctx, lh, "tail")
                push!(stmts,
                    expand_forms_2(ctx,
                        lower_tuple_assignment(ctx,
                            assignment_srcref,
                            (lh1, tail),
                            @ast ctx assignment_srcref [:call
                                "split_rest"::top
                                rhs
                                (n_lhs - i)::value
                                if i > 1
                                    iterstate
                                end
                            ]
                        )
                    )
                )
                rhs = tail
                n_lhs = n_lhs - i
                i = 0
            end
        else
            # Normal case, eg, for `y` in
            #   (x, y, z) = rhs
            lh1 = if is_identifier_like(lh) && !is_const
                lh
            # elseif is_eventually_call(lh) (TODO??)
            else
                lhs_tmp = ssavar(ctx, lh, "lhs_tmp")
                push!(end_stmts, expand_forms_2(ctx, wrap(@ast ctx lh [:(=) lh lhs_tmp])))
                lhs_tmp
            end
            i != n_lhs && push!(stmts, @ast ctx rhs [:local iterstate])
            push!(stmts,
                expand_forms_2(ctx,
                    lower_tuple_assignment(ctx,
                        assignment_srcref,
                        i == n_lhs ? (lh1,) : (lh1, iterstate),
                        @ast ctx assignment_srcref [:call
                            "indexed_iterate"::top
                            rhs
                            i::value
                            if i > 1
                                iterstate
                            end
                        ]
                    )
                )
            )
        end
    end
    # Actual assignments must happen after the whole iterator is destructured
    # (https://github.com/JuliaLang/julia/issues/40574)
    append!(stmts, end_stmts)
    stmts
end
```
-/
def destructure (rec : Ex → M Ex) (lhs : List Ex) (rhs : Ex) : M (List Ex) := do
  if lhs.isEmpty then return []
  let iterstate ← newsym
  let (ss, es) ← destructureLoop rec iterstate lhs 0 rhs
  return ss ++ es

/-- `expand_property_destruct(ctx, ex, is_const)`

Julia source: JuliaLowering/src/desugaring.jl:428-457 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Expands cases of property destructuring
function expand_property_destruct(ctx, ex, is_const)
    @jl_assert numchildren(ex) == 2 ex
    lhs = ex[1]
    @jl_assert head(lhs) == :tuple ex
    if numchildren(lhs) != 1
        throw(LoweringError(lhs, "property destructuring must use a single `;` before the property names, eg `(; a, b) = rhs`"))
    end
    params = lhs[1]
    @jl_assert head(params) == :parameters ex
    rhs = ex[2]
    stmts = SyntaxList()
    rhs1 = emit_assign_tmp(stmts, ctx, expand_forms_2(ctx, rhs))
    for prop in children(params)
        propname = head(prop) == :identifier                           ? prop    :
                   head(prop) == :(::) && head(prop[1]) == :identifier ? prop[1] :
                   throw(LoweringError(prop, "invalid assignment location"))
        asgn = @ast ctx rhs1 [:(=)
            prop
            [:call
                "getproperty"::top
                rhs1
                propname=>:symbol
            ]
        ]
        push!(stmts, expand_forms_2(ctx, is_const ? @ast(ctx, ex, [:const asgn]) : asgn))
    end
    push!(stmts, @ast ctx rhs1 [:removable rhs1])
    @mknode(;source=ex, context=ex.context, head=:block, children=stmts)
end
```
-/
def expandPropertyDestruct (rec : Ex → M Ex) (lhs : List Ex) (rhs : Ex) : M Ex := do
  let [params] := lhs | throw .propertySemicolon
  let (s, rhs1) ← emitAssignTmp (← rec rhs)
  let props ← params.cs.mapM fun prop => do
    let x ← match prop with
      | .mk (.ident x) _ | .mk .dcl [.mk (.ident x) _, _] => pure x
      | _ => throw .invalidLocation
    rec (assign prop (call (top .getproperty) [rhs1, lf (.symbol x)]))
  return block (s ++ props ++ [nd .removable [rhs1]])

/-- `expand_tuple_destruct(ctx, ex, is_const)`

Julia source: JuliaLowering/src/desugaring.jl:459-499 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Expands all cases of general tuple destructuring, eg
#   (x,y) = (a,b)
function expand_tuple_destruct(ctx, ex, is_const)
    lhs = ex[1]
    @jl_assert head(lhs) == :tuple ex
    rhs = ex[2]

    num_slurp = 0
    for lh in children(lhs)
        num_slurp += (head(lh) == :...)
        if num_slurp > 1
            throw(LoweringError(lh, "multiple `...` in destructuring assignment are ambiguous"))
        end
    end

    if head(rhs) == :tuple
        num_splat = sum(head(rh) == :... for rh in children(rhs); init=0)
        if num_splat == 0 && !has_parameters(rhs) &&
                (numchildren(lhs) - num_slurp) > numchildren(rhs)
            throw(LoweringError(ex, "more variables on left hand side than right hand in tuple assignment"))
        end

        if !any_assignment(children(rhs)) && !has_parameters(rhs) &&
                _tuple_sides_match(children(lhs), children(rhs))
            return expand_forms_2(ctx, tuple_to_assignments(ctx, ex, is_const))
        end
    end

    stmts = SyntaxList()
    rhs1 = if is_ssa(ctx, rhs) ||
            (is_identifier_like(rhs) &&
             !any(is_same_identifier_like(head(l) == :... ? l[1] : l, rhs)
                  for l in children(lhs)))
        rhs
    else
        emit_assign_tmp(stmts, ctx, expand_forms_2(ctx, rhs))
    end
    _destructure(ctx, ex, stmts, lhs, rhs1, is_const)
    push!(stmts, @ast ctx rhs1 [:removable rhs1])
    @mknode(;source=ex, context=ex.context, head=:block, children=stmts)
end
```
-/
def expandTupleDestruct (rec : Ex → M Ex) (lhs : List Ex) (rhs : Ex) : M Ex := do
  let numSlurp := lhs.countP isSplat
  if numSlurp > 1 then throw .multipleSlurp
  if rhs.k == .tuple then
    let rs := rhs.cs
    if rs.countP isSplat == 0 && !hasParameters rs && lhs.length - numSlurp > rs.length then
      throw .tooFewValues
    if !anyAssignment rs && !hasParameters rs && tupleSidesMatch lhs rs &&
        !((← fixed) && rs.any isSplat) then
      return ← rec (← tupleToAssignments lhs rs)
  let keep := !(← fixed)
  let (s, rhs1) ← if isSsa rhs || (keep && isIdentifierLike rhs && !lhs.any fun l =>
      isSameIdentifierLike (if isSplat l then l.cs.headD default else l) rhs) then pure ([], rhs)
    else emitAssignTmp (← rec rhs)
  return block (s ++ (← destructure rec lhs rhs1) ++ [nd .removable [rhs1]])

/-! ### Comparison chains -/

def isDotted (e : Ex) : Bool := e.k == .dotop

/-- `expand_scalar_compare_chain(ctx, srcref, terms, i)`. `lhs` is `terms[i]`, and the list holds
the terms after it. The results are the comparison, `terms[i]` for the new `i`, and the rest.

Julia source: JuliaLowering/src/desugaring.jl:592-630 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_scalar_compare_chain(ctx, srcref, terms, i)
    comparisons = nothing

    while i+2 <= length(terms)
        lhs = terms[i]
        op = terms[i+1]
        rhs = terms[i+2]

        is_dotted(op) && break

        rhs = if i + 2 < length(terms) && !is_effect_free(rhs)
            rhs_ident = ssavar(ctx, rhs, "rhs_ident")
            terms[i+2] = rhs_ident
            @ast ctx rhs [:block
                @ast ctx rhs [:(=) rhs_ident rhs]
                rhs_ident
            ]
        else
            rhs
        end

        comp = @ast ctx op [:call
            op
            lhs
            rhs
        ]

        comparisons = if isnothing(comparisons)
            comp
        else
            @ast ctx srcref [:&&
                comparisons
                comp
            ]
        end
        i+=2
    end
    (comparisons, i)
end
```
-/
def scalarChain (comparisons : Option Ex) (lhs : Ex) : List Ex → M (Option Ex × Ex × List Ex)
  | op :: rhs :: ts => do
    if isDotted op then return (comparisons, lhs, op :: rhs :: ts)
    let (rhs, next) ← if ts.length ≥ 2 && !isEffectFree rhs then do
        let v ← ssavar
        pure (block [assign v rhs, v], v)
      else pure (rhs, rhs)
    let comp := call op [lhs, rhs]
    scalarChain (some (match comparisons with | none => comp | some c => nd .and [c, comp])) next ts
  | ts => return (comparisons, lhs, ts)

/-- `findnext(is_dotted, terms, i+3)`, and the change of the term before it: the operand of a
following dotted comparison gets a temporary. `lhs :: ts` starts at `terms[i]`. -/
def hoistDotOperand : List Ex → M (Option Ex × List Ex)
  | op :: rhs :: op' :: ts => do
    if isDotted op' then
      if isEffectFree rhs then return (none, op :: rhs :: op' :: ts)
      let v ← ssavar
      return (some (assign v rhs), op :: v :: op' :: ts)
    let (h, ts) ← hoistDotOperand (op' :: ts)
    return (h, op :: rhs :: ts)
  | ts => return (none, ts)

/-- The loop of `expand_compare_chain`. The first argument is fuel: one for each comparison. -/
def compareLoop : Nat → Option Ex → Ex → List Ex → M (Option Ex)
  | 0, _, _, _ => throw .fuel
  | n + 1, comparisons, lhs, op :: rhs :: ts => do
    let (sub, next, ts) ← if isDotted op then do
        let (rhs, next) ← if !ts.isEmpty && !isEffectFree rhs then do
            let v ← ssavar
            pure (block [assign v rhs, v], v)
          else pure (rhs, rhs)
        pure (nd .dotcall [op.cs.headD default, lhs, rhs], next, ts)
      else do
        let (head, ts) ← hoistDotOperand (op :: rhs :: ts)
        let (c, next, ts) ← scalarChain none lhs ts
        let some c := c | throw .internal
        pure (match head with | some h => block [h, c] | none => c, next, ts)
    compareLoop n (some (match comparisons with
      | none => sub
      | some c => nd .dotcall [top .band, c, sub])) next ts
  | _, comparisons, _, _ => return comparisons

/-- `expand_compare_chain(ctx, ex)`

Julia source: JuliaLowering/src/desugaring.jl:506-590 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Expanding comparison chains: (comparison a op b op c ...)
#
# We use && to combine pairs of adjacent scalar comparisons and .& to combine
# vector-vector and vector-scalar comparisons. Combining scalar comparisons are
# treated as having higher precedence than vector comparisons, thus:
#
# a < b < c   ==>  (a < b) && (b < c)
# a .< b .< c   ==>  (a .< b) .& (b .< c)
# a < b < c .< d .< e   ==>  (a < b && b < c) .& (c .< d) .& (d .< e)
# a .< b .< c < d < e   ==>  (a .< b) .& (b .< c) .& (c < d && d < e)
function expand_compare_chain(ctx, ex)
    @jl_assert head(ex) === :comparison ex
    terms = copy(children(ex))
    @jl_assert numchildren(ex) >= 3 ex
    @jl_assert isodd(numchildren(ex)) ex

    comparisons = nothing
    i = 1

    while i+2 <= length(terms)
        subcomparison = if is_dotted(terms[i+1])
            lhs = terms[i]
            op = terms[i+1]
            rhs = terms[i+2]

            rhs = if i + 2 < length(terms) && !is_effect_free(rhs)
                rhs_ident = ssavar(ctx, rhs, "rhs_ident")
                terms[i+2] = rhs_ident
                @ast ctx rhs [:block
                    [:(=) rhs_ident rhs]
                    rhs_ident
                ]
            else
                rhs
            end

            i += 2

            @ast ctx op [:dotcall
                    op[1]
                    lhs
                    rhs
                ]
        else
            dotchain_head = nothing
            # move the first evaluation of a following dot-chain to the top
            # in order to avoid it getting skipped by short circuiting
            next_dotop = findnext(is_dotted, terms, i+3)
            if !isnothing(next_dotop)
                dotop_lhs = terms[next_dotop-1]
                if !is_effect_free(dotop_lhs)
                    dotop_lhs_ident = ssavar(ctx, dotop_lhs, "dotop_lhs_ident")
                    terms[next_dotop-1] = dotop_lhs_ident
                    dotchain_head = @ast ctx dotop_lhs [:(=) dotop_lhs_ident dotop_lhs]
                end
            end

            (scalar_chain, i) = expand_scalar_compare_chain(ctx, ex, terms, i)
            if !isnothing(dotchain_head)
                @ast ctx ex [:block dotchain_head scalar_chain]
            else
                scalar_chain
            end
        end

        comparisons = if isnothing(comparisons)
            subcomparison
        else
            @ast ctx ex [:dotcall
            "&"::top
            # ^^ NB: Flisp bug. Flisp lowering essentially does
            #     adopt_scope("&"::identifier, ctx.mod)
            # here which seems wrong if the comparison chain arose from
            # a macro in a different module. One fix would be to use
            #     adopt_scope("&"::identifier, ex)
            # to get the module of the comparison expression for the
            # `&` operator. But a simpler option is probably to always
            # use `Base.&` so we do that.
            comparisons
            subcomparison
        ]
        end
    end
    return comparisons
end
```
-/
def expandCompareChain (terms : List Ex) : M Ex := do
  if terms.length < 3 || terms.length % 2 == 0 then throw .internal
  match terms with
  | t :: ts =>
    let some c ← compareLoop (ts.length + 1) none t ts | throw .internal
    return c
  | [] => throw .internal

/-! ### Indexing -/

/-- `_arg_to_temp(ctx, stmts, ex)`

Julia source: JuliaLowering/src/desugaring.jl:633-647 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Expansion of array indexing
function _arg_to_temp(ctx, stmts, ex)
    k = head(ex)
    if is_effect_free(ex)
        ex
    elseif k == :...
        @ast ctx ex [k _arg_to_temp(ctx, stmts, ex[1])]
    elseif k == :kw
        @ast ctx ex [k ex[1] _arg_to_temp(ctx, stmts, ex[2])]
    elseif k === :parameters
        ex
    else
        emit_assign_tmp(stmts, ctx, ex)
    end
end
```
-/
def argToTemp (e : Ex) : M (List Ex × Ex) :=
  if isEffectFree e then return ([], e)
  else match e with
    | .mk .splat [x] => do
      let (s, x) ← argToTemp x
      return (s, nd .splat [x])
    | .mk .kw [n, x] => do
      let (s, x) ← argToTemp x
      return (s, nd .kw [n, x])
    | .mk .parameters _ => return ([], e)
    | _ => emitAssignTmp e

/-- `f` for each tree in order, with the statements that it gives. -/
def mapTemps (f : Ex → M (List Ex × Ex)) : List Ex → M (List Ex × List Ex)
  | [] => return ([], [])
  | e :: es => do
    let (s, e) ← f e
    let (ss, es) ← mapTemps f es
    return (s ++ ss, e :: es)

/-- `remove_argument_side_effects(ctx, stmts, ex)`

Julia source: JuliaLowering/src/desugaring.jl:649-667 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Make the *arguments* of an expression safe for multiple evaluation, for
# example
#
#   a[f(x)] => (temp=f(x); a[temp])
#
# Any assignments are added to `stmts` and a result expression returned which
# may be used in further desugaring.
function remove_argument_side_effects(ctx, stmts, ex)
    if is_effect_free(ex)
        ex
    else
        k = head(ex)
        if k == :let
            emit_assign_tmp(stmts, ctx, ex)
        else
            mapchildren(e->_arg_to_temp(ctx, stmts, e), ex)
        end
    end
end
```
-/
def removeArgumentSideEffects (e : Ex) : M (List Ex × Ex) := do
  if isEffectFree e then return ([], e)
  if e.k == .let_ then return ← emitAssignTmp e
  let (s, cs) ← mapTemps argToTemp e.cs
  return (s, nd e.k cs)

mutual
/-- `replace_beginend(ctx, ex, arr, n, splats, is_last)`

Julia source: JuliaLowering/src/desugaring.jl:669-714 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Replace any `begin` or `end` symbols with an expression indexing the array
# `arr` in the `n`th index. `splats` are a list of the splatted arguments that
# precede index `n` `is_last` is true when this is this
# last index
function replace_beginend(ctx, ex, arr, n, splats, is_last)
    k = head(ex)
    if k == :identifier && syntax_name(ex) in ("begin", "end")
        indexfunc = @ast ctx ex (syntax_name(ex) == "begin" ? "firstindex" : "lastindex")::top
        if length(splats) == 0
            if is_last && n == 1
                @ast ctx ex [:call indexfunc arr]
            else
                @ast ctx ex [:call indexfunc arr n::value]
            end
        else
            splat_lengths = SyntaxList()
            for splat in splats
                push!(splat_lengths, @ast ctx ex [:call "length"::top splat])
            end
            @ast ctx ex [:call
                indexfunc
                arr
                [:call
                    "+"::top
                    (n - length(splats))::value
                    splat_lengths...
                ]
            ]
        end
    elseif is_leaf(ex) || is_quoted(ex)
        ex
    elseif k == :ref
        # inside ref, only replace within the first argument
        @ast ctx ex [k
            replace_beginend(ctx, ex[1], arr, n, splats, is_last)
            ex[2:end]...
        ]
    elseif k == :kw
        # note from flisp
        # TODO: this probably should not be allowed since keyword args aren't
        # positional, but in this context we have just used their positions anyway
        @ast ctx ex [:kw ex[1] replace_beginend(ctx, ex[2], arr, n, splats, is_last)]
    else
        mapchildren(e->replace_beginend(ctx, e, arr, n, splats, is_last), ex)
    end
end
```
-/
def replaceBeginend (arr : Ex) (n : Nat) (splats : List Ex) (isLast : Bool) : Ex → Ex
  | .mk k cs =>
    let index (f : F) : Ex :=
      if splats.isEmpty then
        if isLast && n == 1 then call (top f) [arr] else call (top f) [arr, int n]
      else call (top f) [arr, call (top .add)
        (lf (.int (n - splats.length : Nat)) :: splats.map fun s => call (top .length) [s])]
    match k with
    | .ident .begin_ => index .firstindex
    | .ident .end_ => index .lastindex
    | .ref => match cs with
      | a :: is => .mk .ref (replaceBeginend arr n splats isLast a :: is)
      | [] => .mk .ref []
    | .kw => match cs with
      | [x, v] => .mk .kw [x, replaceBeginend arr n splats isLast v]
      | cs => .mk .kw cs
    | k => .mk k (replaceBeginendL arr n splats isLast cs)
def replaceBeginendL (arr : Ex) (n : Nat) (splats : List Ex) (isLast : Bool) : List Ex → List Ex
  | [] => []
  | e :: es => replaceBeginend arr n splats isLast e :: replaceBeginendL arr n splats isLast es
end

/-- `process_indices(sctx, arr, idxs)`

Julia source: JuliaLowering/src/desugaring.jl:716-737 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Go through indices and replace the `begin` or `end` symbol
# `arr` - array being indexed
# `idxs` - list of indices
# returns the expanded indices. Any statements that need to execute first are
# added to ctx.stmts.
function process_indices(sctx::StatementListCtx, arr, idxs)
    has_splats = any(head(i) == :... for i in idxs)
    idxs_out = SyntaxList()
    splats = SyntaxList()
    for (n, idx0) in enumerate(idxs)
        is_splat = head(idx0) == :...
        val = replace_beginend(sctx, is_splat ? idx0[1] : idx0,
                               arr, n, splats, n == length(idxs))
        idx = head(val) === :kw || !has_splats || is_simple_atom(sctx, val) ?
            val : emit_assign_tmp(sctx, val)
        if is_splat
            push!(splats, idx)
        end
        push!(idxs_out, is_splat ? @ast(sctx, idx0, [:... idx]) : idx)
    end
    return idxs_out
end
```
-/
def processIndices (arr : Ex) (hasSplats : Bool) : List Ex → Nat → List Ex → M (List Ex × List Ex)
  | [], _, _ => return ([], [])
  | idx0 :: idxs, n, splats => do
    let splat := isSplat idx0
    let val := replaceBeginend arr n splats idxs.isEmpty (if splat then idx0.cs.headD default else idx0)
    let (s, idx) ← if val.k == .kw || !hasSplats || isSimpleAtom val then pure ([], val)
      else emitAssignTmp val
    let (ss, is) ← processIndices arr hasSplats idxs (n + 1) (if splat then splats ++ [idx] else splats)
    return (s ++ ss, (if splat then nd .splat [idx] else idx) :: is)

mutual
/-- `contains_identifier(ex, "begin", "end")`

Julia source: JuliaLowering/src/desugaring.jl:30-53 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Hack.  Scopes aren't resolved, so only use this where a false positive is
# still a correct answer.
function contains_identifier(ex::SyntaxTree, idents::AbstractVector{<:SyntaxTree})
    contains_unquoted(ex) do e
        any(is_same_identifier_like(e, id) for id in idents)
    end
end

function contains_identifier(ex::SyntaxTree, idents...)
    contains_unquoted(ex) do e
        any(is_same_identifier_like(e, id) for id in idents)
    end
end

# Return true if `f(e)` is true for any unquoted child of `ex`, recursively.
function contains_unquoted(f::Function, ex::SyntaxTree)
    if f(ex)
        return true
    elseif !is_leaf(ex) && !(head(ex) in (:quote, :inert, :syntaxinert, :meta))
        return any(contains_unquoted(f, e) for e in children(ex))
    else
        return false
    end
end
```
-/
def containsBeginend : Ex → Bool
  | .mk k cs => k = .ident .begin_ || k = .ident .end_ || containsBeginendL cs
def containsBeginendL : List Ex → Bool
  | [] => false
  | e :: es => containsBeginend e || containsBeginendL es
end

/-- `expand_ref_components(sctx, ex)`: the statements, the array and the indices.

Julia source: JuliaLowering/src/desugaring.jl:739-754 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Expand things like `f()[i,end]`, add to `sctx.stmts` (temporaries for
# computing indices) and return
# * `arr` -  The array (may be a temporary ssa value)
# * `idxs` - List of indices
function expand_ref_components(sctx::StatementListCtx, ex)
    check_no_parameters(ex, "unexpected semicolon in array expression")
    @jl_assert head(ex) == :ref ex
    @jl_assert numchildren(ex) >= 1 ex
    arr = ex[1]
    idxs = ex[2:end]
    if any(contains_identifier(e, "begin", "end") for e in idxs)
        arr = emit_assign_tmp(sctx, arr)
    end
    new_idxs = process_indices(sctx, arr, idxs)
    return (arr, new_idxs)
end
```
-/
def expandRefComponents (cs : List Ex) : M (List Ex × Ex × List Ex) := do
  checkNoParameters cs .semicolonInArray
  match cs with
  | [] => throw .internal
  | arr :: idxs =>
    let (s, arr) ← if idxs.any containsBeginend then emitAssignTmp arr else pure ([], arr)
    let (ss, is) ← processIndices arr (idxs.any isSplat) idxs 1 []
    return (s ++ ss, arr, is)

/-- `expand_setindex(ctx, ex)`. The call is expanded here and again by the caller.

Julia source: JuliaLowering/src/desugaring.jl:756-772 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_setindex(ctx, ex)
    @jl_assert head(ex) == :(=) && numchildren(ex) == 2 ex
    lhs = ex[1]
    sctx = with_stmts(ctx)
    (arr, idxs) = expand_ref_components(sctx, lhs)
    rhs = emit_assign_tmp(sctx, ex[2])
    @ast ctx ex [:block
        sctx.stmts...
        expand_forms_2(ctx, [:call
            "setindex!"::top
            arr
            rhs
            idxs...
        ])
        [:removable rhs]
    ]
end
```
-/
def expandSetindex (rec : Ex → M Ex) (lhs : List Ex) (rhs : Ex) : M Ex := do
  let (s, arr, idxs) ← expandRefComponents lhs
  let (s', rhs) ← emitAssignTmp rhs
  return block (s ++ s' ++ [← rec (call (top .setindex) (arr :: rhs :: idxs)), nd .removable [rhs]])

/-! ### Broadcasting -/

/-- `remove_kw_args!(ctx, args)`: the positional arguments and the keywords.

Julia source: JuliaLowering/src/desugaring.jl:1964-1992 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function remove_kw_args!(ctx, args::Vector{SyntaxTree})
    kws = nothing
    j = 0
    for i in 1:length(args)
        arg = args[i]
        k = head(arg)
        if k == :kw
            if isnothing(kws)
                kws = SyntaxList()
            end
            push!(kws, arg)
        elseif k == :parameters
            if numchildren(arg) == 0
                continue # ignore empty parameters (issue #18845)
            end
            if isnothing(kws)
                kws = SyntaxList()
            end
            append!(kws, children(arg))
        else
            j += 1
            if j < i
                args[j] = args[i]
            end
        end
    end
    resize!(args, j)
    return kws
end
```
-/
def removeKwArgs (args : List Ex) : List Ex × Option (List Ex) :=
  let kws := args.flatMap fun a => match a with
    | .mk .kw _ => [a]
    | .mk .parameters cs => cs
    | _ => []
  (args.filter fun a => a.k != .kw && !(isParameters a && !a.cs.isEmpty) && !isParameters a,
    if args.any (fun a => a.k == .kw || (isParameters a && !a.cs.isEmpty)) then some kws else none)

/-- `expand_dotcall(ctx, ex)`

Julia source: JuliaLowering/src/desugaring.jl:777-806 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_dotcall(ctx, ex)
    k = head(ex)
    if k == :dotcall
        @jl_assert numchildren(ex) >= 1 ex
        farg = setmeta(ex[1], :is_called, true)
        args = SyntaxList()
        append!(args, ex[2:end])
        kws = remove_kw_args!(ctx, args)
        @ast ctx ex [:call
            (isnothing(kws) ? "broadcasted" : "broadcasted_kwsyntax")::top
            farg    # todo: What about (z=f).(x,y) ?
            (expand_dotcall(ctx, arg) for arg in args)...
            if !isnothing(kws)
                [:parameters
                    kws...
                ]
            end
        ]
    elseif k == :comparison
        expand_dotcall(ctx, expand_compare_chain(ctx, ex))
    elseif k == :.&& || k == :.||
        @ast ctx ex [:call
            "broadcasted"::top
            (k == :.&& ? "andand" : "oror")::top
            (expand_dotcall(ctx, arg) for arg in children(ex))...
        ]
    else
        ex
    end
end
```
-/
def expandDotcall : Nat → Ex → M Ex
  | 0, _ => throw .fuel
  | n + 1, e => match e with
    | .mk .dotcall [] => throw .internal
    | .mk .dotcall (f :: args) => do
      let (args, kws) := removeKwArgs args
      let args ← args.mapM (expandDotcall n)
      match kws with
      | none => return call (top .broadcasted) (f :: args)
      | some kws => return call (top .broadcastedKwsyntax) (f :: args ++ [nd .parameters kws])
    | .mk .comparison ts => do expandDotcall n (← expandCompareChain ts)
    | .mk .dotand cs => return call (top .broadcasted) (top .andand :: (← cs.mapM (expandDotcall n)))
    | .mk .dotor cs => return call (top .broadcasted) (top .oror :: (← cs.mapM (expandDotcall n)))
    | e => return e

/-- `expand_fuse_broadcast(ctx, ex)`

Julia source: JuliaLowering/src/desugaring.jl:808-853 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_fuse_broadcast(ctx, ex)
    if head(ex) == :.= || head(ex) == :var".op="
        @jl_assert numchildren(ex) == 2 ex
        lhs = ex[1]
        kl = head(lhs)
        rhs = expand_dotcall(ctx, ex[2])
        @ast ctx ex [:block
            dest := if kl == :ref
                sctx = with_stmts(ctx)
                (arr, idxs) = expand_ref_components(sctx, lhs)
                [:block
                    sctx.stmts...
                    [:call
                        "dotview"::top
                        arr
                        idxs...
                    ]
                ]
            elseif kl == :. && numchildren(lhs) == 2
                [:call
                    "dotgetproperty"::top
                    children(lhs)...
                ]
            else
                lhs
            end
            bc := if !(head(rhs) == :call && head(rhs[1]) == :top && syntax_name(rhs[1]) == "broadcasted")
                # Ensure the rhs of .= is always wrapped in a call to `broadcasted()`
                [:call(rhs)
                    "broadcasted"::top
                    "identity"::top
                    rhs
                ]
            else
                rhs
            end
            [:call "materialize!"::top dest bc]
            dest
        ]
    else
        @ast ctx ex [:call
            "materialize"::top
            expand_dotcall(ctx, ex)
        ]
    end
end
```
-/
def expandFuseBroadcast (fuel : Nat) (e : Ex) : M Ex := do
  match e with
  | .mk .dotassign [lhs, rhs] =>
    let rhs ← expandDotcall fuel rhs
    let destEx ← match lhs with
      | .mk .ref cs => do
        let (s, arr, idxs) ← expandRefComponents cs
        pure (block (s ++ [call (top .dotview) (arr :: idxs)]))
      | .mk .dot [a, b] => pure (call (top .dotgetproperty) [a, b])
      | _ => pure lhs
    let dest ← ssavar
    let bcEx := match rhs with
      | .mk .call (.mk (.fn .top .broadcasted) _ :: _) => rhs
      | _ => call (top .broadcasted) [top .identity, rhs]
    let bc ← ssavar
    return block [assign dest destEx, assign bc bcEx, call (top .materializeB) [dest, bc], dest]
  | _ => return call (top .materialize) [← expandDotcall fuel e]

/-! ### Generators and comprehensions -/

mutual
/-- `foreach_lhs_name(f, ex)`: the names in the order in which `f` sees them.

Julia source: JuliaLowering/src/desugaring.jl:2350-2366 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Iterate over the variable names assigned to from a "fancy assignment left hand
# side" such as nested tuple destructuring, curlies, and calls.
function foreach_lhs_name(f::Function, ex)
    k = head(ex)
    if k == :placeholder
        # Ignored
    elseif is_identifier_like(ex)
        f(ex)
    elseif (k === :(::) && numchildren(ex) === 2) || k in (:call, :curly, :where)
        foreach_lhs_name(f, ex[1])
    elseif k === :tuple || k === :parameters
        for c in children(ex)
            foreach_lhs_name(f, c)
        end
    end
    return nothing
end
```
-/
def lhsNames : Ex → List Ex
  | .mk k cs => match k, cs with
    | .placeholder, _ => []
    | .ident x, _ => [lf (.ident x)]
    | .fn .ident f, _ => [lf (.fn .ident f)]
    | .ssa n, _ => [lf (.ssa n)]
    | .dcl, [x, _] => lhsNames x
    | .tuple, cs | .parameters, cs => lhsNamesL cs
    | _, _ => []
def lhsNamesL : List Ex → List Ex
  | [] => []
  | e :: es => lhsNames e ++ lhsNamesL es
end

/-- `func_for_generator(ctx, body, iter_value_destructuring)`

Julia source: JuliaLowering/src/desugaring.jl:890-909 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Return the anonymous function taking an iterated value, for use with the
# first argument to `Base.Generator`
function func_for_generator(ctx, body, iter_value_destructuring)
    if is_same_identifier_like(iter_value_destructuring, body)
        # Use Base.identity for generators which are filters such as
        # `(x for x in xs if f(x))`. This avoids creating a new type.
        @ast ctx body "identity"::top
    elseif !is_identifier_like(iter_value_destructuring)
        # compat: arg::T should convert, not assert, and duplicated arg is OK
        arg = newsym(ctx, iter_value_destructuring, "")
        @ast ctx body [:->
            [:tuple arg]
            [:block
                lhs_local_defs(ctx, iter_value_destructuring)...
                [:(=) iter_value_destructuring arg]
                body]]
    else
        @ast ctx body [:-> [:tuple iter_value_destructuring] [:block body]]
    end
end
```
-/
def funcForGenerator (body iterValue : Ex) : M Ex := do
  if isSameIdentifierLike iterValue body then return top .identity
  else if !isIdentifierLike iterValue then
    let arg ← newsym
    return nd .arrow [nd .tuple [arg], block (
      (lhsNames iterValue).map (fun x => nd .local_ [x]) ++ [assign iterValue arg, body])]
  else return nd .arrow [nd .tuple [iterValue], block [body]]

/-- The iteration specifications of one `for`, and its filter. -/
def splitFilter : Ex → Ex × Option Ex
  | .mk .filter [it, cond] => (it, some cond)
  | e => (e, none)

/-- The loop of `expand_generator`, from the last `for` to the first. -/
def generatorLoop (body : Ex) (last : Bool) : List Ex → M Ex
  | [] => return body
  | specs :: rest => do
    let (specs, test) := splitFilter specs
    if specs.k != .iteration then throw .iterationSpec
    if specs.cs.any fun s => s.k != .in_ || s.cs.length != 2 then throw .internal
    let lhss := specs.cs.map fun s => s.cs.headD default
    let ranges := specs.cs.map fun s => s.cs.getLastD default
    let iterValue := match lhss with
      | [l] => l
      | ls => nd .tuple ls
    let iter ← match ranges with
      | [] => throw .internal
      | [r] => pure r
      | rs => pure (call (top .product) rs)
    let iter ← match test with
      | some t => do pure (call (top .filter) [← funcForGenerator t iterValue, iter])
      | none => pure iter
    let body := call (top .generator) [← funcForGenerator body iterValue, iter]
    generatorLoop (if last then body else call (top .flatten) [body]) false rest

/-- `expand_generator(ctx, ex)`

Julia source: JuliaLowering/src/desugaring.jl:911-992 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_generator(ctx, ex)
    @jl_assert numchildren(ex) >= 2 ex
    body = ex[1]
    (!is_flisp_compat(ex) || numchildren(ex) == 2) && check_no_return(ex)
    if numchildren(ex) > 2
        outervar_assignments = SyntaxList()
        for iterspecs in ex[2:end-1]
            if head(iterspecs) == :filter
                iterspecs = iterspecs[1]
            end
            for iterspec in children(iterspecs)
                foreach_lhs_name(iterspec[1]) do var
                    @jl_assert head(var) == :identifier ex # Todo: :bindingid?
                    push!(outervar_assignments, @ast ctx var [:(=) var var])
                end
            end
        end
        body = @ast ctx ex [:let
            [:block
                outervar_assignments...
            ]
            [:block
                body
            ]
        ]
    end
    for iterspecs_ind in numchildren(ex):-1:2
        iterspecs = ex[iterspecs_ind]
        filter_test = nothing
        if head(iterspecs) == :filter
            filter_test = iterspecs[2]
            iterspecs = iterspecs[1]
        end
        if head(iterspecs) != :iteration
            throw(LoweringError(ex, """expected `:iteration` iteration specification in generator"""))
        end
        iter_ranges = SyntaxList()
        iter_lhss = SyntaxList()
        for iterspec in children(iterspecs)
            @jl_assert head(iterspec) == :in iterspec
            @jl_assert numchildren(iterspec) == 2 iterspec
            push!(iter_lhss, iterspec[1])
            push!(iter_ranges, iterspec[2])
        end
        iter_value_destructuring = if numchildren(iterspecs) == 1
            iterspecs[1][1]
        else
            iter_lhss = SyntaxList()
            for iterspec in children(iterspecs)
                push!(iter_lhss, iterspec[1])
            end
            @ast ctx iterspecs [:tuple iter_lhss...]
        end
        iter = if length(iter_ranges) > 1
            @ast ctx iterspecs [:call
                "product"::top
                iter_ranges...
            ]
        else
            iter_ranges[1]
        end
        if !isnothing(filter_test)
            iter = @ast ctx ex [:call
                "Filter"::top
                func_for_generator(ctx, filter_test, iter_value_destructuring)
                iter
            ]
        end
        body = @ast ctx ex [:call
            "Generator"::top
            func_for_generator(ctx, body, iter_value_destructuring)
            iter
        ]
        if iterspecs_ind < numchildren(ex)
            body = @ast ctx ex [:call
                "Flatten"::top
                body
            ]
        end
    end
    body
end
```
-/
def expandGenerator (cs : List Ex) : M Ex := do
  match cs with
  | body :: s :: specs =>
    let all := s :: specs
    let body := if specs.isEmpty then body else
      let names := all.dropLast.flatMap fun s =>
        (splitFilter s).1.cs.flatMap fun s => lhsNames (s.cs.headD default)
      nd .let_ [block (names.map fun x => assign x x), block [body]]
    generatorLoop body true all.reverse
  | _ => throw .internal

/-- `expand_comprehension_to_loops(ctx, ex)`

Julia source: JuliaLowering/src/desugaring.jl:994-1042 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_comprehension_to_loops(ctx, ex)
    @jl_assert head(ex) == :typed_comprehension ex
    element_type = ex[1]
    gen = ex[2]
    @jl_assert head(gen) == :generator ex
    body = gen[1]
    check_no_return(body)
    # TODO: check_no_break_continue
    iterspecs = gen[2]
    @jl_assert head(iterspecs) == :iteration ex
    new_iterspecs = SyntaxList()
    iters = SyntaxList()
    iter_defs = SyntaxList()
    for iterspec in children(iterspecs)
        iter = emit_assign_tmp(iter_defs, ctx, iterspec[2], "iter")
        push!(iters, iter)
        push!(new_iterspecs, @ast ctx iterspec [:in iterspec[1] iter])
    end
    # Lower to nested for loops
    idx = newsym(ctx, iterspecs, "")
    @ast ctx ex [:block
        [:local idx]
        iter_defs...
        full_iter := if length(iters) == 1
            iters[1]
        else
            [:call
                "product"::top
                iters...
            ]
        end
        iter_size := [:call "IteratorSize"::top full_iter]
        size_unknown := [:call "isa"::core iter_size "SizeUnknown"::top]
        result    := [:call "_array_for"::top element_type full_iter iter_size]
        [:(=) idx [:call "first"::top [:call "LinearIndices"::top result]]]
        [:for [:iteration Iterators.reverse(new_iterspecs)...]
            [:block
                val := body
                # TODO: inbounds setindex
                [:if size_unknown
                    [:call "push!"::top result val]
                    [:call "setindex!"::top result val idx]
                ]
                [:(=) idx [:call "add_int"::top idx 1::value]]
            ]
        ]
        result
    ]
end
```
-/
def expandComprehensionToLoops (elementType body : Ex) (specs : List Ex) : M Ex := do
  let iters ← specs.mapM fun s => do
    let (s', v) ← emitAssignTmp (s.cs.getLastD default)
    pure (s', v, nd .in_ [s.cs.headD default, v])
  let vars := iters.map (·.2.1)
  let idx ← newsym
  let fullIter ← ssavar
  let iterSize ← ssavar
  let sizeUnknown ← ssavar
  let result ← ssavar
  let val ← ssavar
  return block ([nd .local_ [idx]] ++ iters.flatMap (·.1) ++ [
    assign fullIter (match vars with | [v] => v | vs => call (top .product) vs),
    assign iterSize (call (top .iteratorSize) [fullIter]),
    assign sizeUnknown (call (core .isa) [iterSize, top .sizeUnknown]),
    assign result (call (top .arrayFor) [elementType, fullIter, iterSize]),
    assign idx (call (top .first) [call (top .linearIndices) [result]]),
    nd .for_ [nd .iteration (iters.map (·.2.2)).reverse, block [
      assign val body,
      nd .if_ [sizeUnknown, call (top .push) [result, val], call (top .setindex) [result, val, idx]],
      assign idx (call (top .addInt) [idx, int 1])]],
    result])

/-! ### Calls and arrays -/

/-- `_wrap_unsplatted_args(ctx, call_ex, args)`. `run` holds the arguments without `...` so far.

Julia source: JuliaLowering/src/desugaring.jl:1044-1069 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Mimics native lowerer's tuple-wrap function (julia-syntax.scm:2723-2736)
# Unwraps only ONE layer of `...` and wraps sequences of non-splat args in tuples.
# Example: `[a, b, xs..., c]` -> `[tuple(a, b), xs, tuple(c)]`
function _wrap_unsplatted_args(ctx, call_ex, args)
    result = SyntaxList()
    non_splat_run = SyntaxList()
    for arg in args
        if head(arg) == :...
            # Flush any accumulated non-splat args
            if !isempty(non_splat_run)
                push!(result, @ast ctx call_ex [:call "tuple"::core non_splat_run...])
                non_splat_run = SyntaxList()
            end
            # Unwrap only ONE layer of `...` (corresponds to (cadr x) in native lowerer)
            push!(result, arg[1])
        else
            # Accumulate non-splat args
            push!(non_splat_run, arg)
        end
    end
    # Flush any remaining non-splat args
    if !isempty(non_splat_run)
        push!(result, @ast ctx call_ex [:call "tuple"::core non_splat_run...])
    end
    result
end
```
-/
def wrapUnsplattedArgs (run : List Ex) : List Ex → List Ex
  | [] => if run.isEmpty then [] else [call (core .tuple) run]
  | .mk .splat [x] :: args =>
    (if run.isEmpty then [] else [call (core .tuple) run]) ++ x :: wrapUnsplattedArgs [] args
  | a :: args => wrapUnsplattedArgs (run ++ [a]) args

/-- `expand_splat(ctx, ex, topfunc, args)`

Julia source: JuliaLowering/src/desugaring.jl:1071-1096 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_splat(ctx, ex, topfunc, args)
    # Matches native lowerer's algorithm
    # https://github.com/JuliaLang/julia/blob/f362f47338de099cdeeb1b2d81b3ec1948443274/src/julia-syntax.scm#L2761-2762:
    # 1. Unwrap one layer of `...` from each argument (via _wrap_unsplatted_args)
    # 2. Create `_apply_iterate(iterate, f, wrapped_args...)` WITHOUT expanding args yet
    # 3. Recursively expand the entire call - if any wrapped_arg still contains `...`,
    #    the recursive expansion will handle it, naturally building nested structure
    #
    # Example: tuple((xs...)...) recursion:
    #   Pass 1: unwrap outer `...` -> _apply_iterate(iterate, tuple, (xs...))
    #   Pass 2: expand sees (xs...) in call context, unwraps again
    #           -> _apply_iterate(iterate, _apply_iterate, tuple(iterate, tuple), xs)

    wrapped_args = _wrap_unsplatted_args(ctx, ex, args)

    # Construct the unevaluated _apply_iterate call
    result = @ast ctx ex [:call
        "_apply_iterate"::core
        "iterate"::top
        setmeta(topfunc, :is_called, true)
        wrapped_args...
    ]

    # Recursively expand the entire call (matching native's expand-forms)
    return expand_forms_2(ctx, result)
end
```
-/
def expandSplat (rec : Ex → M Ex) (f : Ex) (args : List Ex) : M Ex :=
  rec (call (core .applyIterate) (top .iterate :: f :: wrapUnsplattedArgs [] args))

/-- `expand_array(ctx, ex, topfunc)`

Julia source: JuliaLowering/src/desugaring.jl:1098-1110 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_array(ctx, ex, topfunc)
    args = children(ex)
    check_no_assignment(args)
    topfunc = @ast ctx ex topfunc::top
    if any(head(arg) == :... for arg in args)
        expand_splat(ctx, ex, topfunc, args)
    else
        @ast ctx ex [:call
            topfunc
            expand_forms_2(ctx, args)...
        ]
    end
end
```
-/
def expandArray (rec : Ex → M Ex) (f : F) (args : List Ex) : M Ex := do
  checkNoAssignment args
  if args.any isSplat then expandSplat rec (top f) args
  else return call (top f) (← args.mapM rec)

/-- `expand_vcat(ctx, ex)`. `eltype` is the type of a `:typed_vcat`.

Julia source: JuliaLowering/src/desugaring.jl:1115-1181 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_vcat(ctx, ex)
    check_no_parameters(ex, "unexpected semicolon in array expression")
    check_no_assignment(children(ex))
    had_row = false
    had_row_splat = false
    had_other_splat = false
    is_typed = head(ex) == :typed_vcat
    eltype   = is_typed ? ex[1]     : nothing
    elements = is_typed ? ex[2:end] : ex[1:end]
    for e in elements
        k = head(e)
        if k == :row
            had_row = true
            had_row_splat = had_row_splat || any(head(e1) == :... for e1 in children(e))
        elseif k == :...
            had_other_splat = true
        end
    end
    # With rows, a splat outside a row is a row by itself, eg `t...` in `[t...; 3 4]`
    if had_row_splat || (had_row && had_other_splat)
        # In case there is splatting inside `hvcat`, collect each row as a
        # separate tuple and pass those to `hvcat_rows` instead (ref #38844)
        rows = SyntaxList()
        for e in elements
            if head(e) == :row
                push!(rows, @ast ctx e [:tuple children(e)...])
            else
                push!(rows, @ast ctx e [:tuple e])
            end
        end
        fname = is_typed ? "typed_hvcat_rows" : "hvcat_rows"
        @ast ctx ex [:call
            fname::top
            eltype
            rows...
        ]
    else
        row_sizes = SyntaxList()
        flat_elems = SyntaxList()
        for e in elements
            if head(e) == :row
                rowsize = numchildren(e)
                append!(flat_elems, children(e))
            else
                rowsize = 1
                push!(flat_elems, e)
            end
            push!(row_sizes, @ast ctx e rowsize::value)
        end
        if had_row
            fname = is_typed ? "typed_hvcat" : "hvcat"
            @ast ctx ex [:call
                fname::top
                eltype
                [:tuple row_sizes...]
                flat_elems...
            ]
        else
            fname = is_typed ? "typed_vcat" : "vcat"
            @ast ctx ex [:call
                fname::top
                eltype
                flat_elems...
            ]
        end
    end
end
```
-/
def expandVcat (eltype : Option Ex) (elements : List Ex) : M Ex := do
  checkNoParameters elements .semicolonInArray
  checkNoAssignment (eltype.toList ++ elements)
  let hadRow := elements.any (·.k == .row)
  let hadRowSplat := elements.any fun e => e.k == .row && e.cs.any isSplat
  let hadOtherSplat := elements.any isSplat
  let typed := eltype.isSome
  if hadRowSplat || (hadRow && hadOtherSplat) then
    let rows := elements.map fun e => if e.k == .row then nd .tuple e.cs else nd .tuple [e]
    return call (top (if typed then .typedHvcatRows else .hvcatRows)) (eltype.toList ++ rows)
  let sizes := elements.map fun e => int (if e.k == .row then e.cs.length else 1)
  let flat := elements.flatMap fun e => if e.k == .row then e.cs else [e]
  if hadRow then
    return call (top (if typed then .typedHvcat else .hvcat)) (eltype.toList ++ nd .tuple sizes :: flat)
  return call (top (if typed then .typedVcat else .vcat)) (eltype.toList ++ flat)

mutual
/-- `ncat_contains_row(ex)`

Julia source: JuliaLowering/src/desugaring.jl:1183-1192 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function ncat_contains_row(ex)
    k = head(ex)
    if k == :row
        return true
    elseif k == :nrow
        return any(ncat_contains_row(e) for e in children(ex))
    else
        return false
    end
end
```
-/
def ncatContainsRow : Ex → Bool
  | .mk .row _ => true
  | .mk .nrow cs => ncatContainsRowL cs
  | _ => false
def ncatContainsRowL : List Ex → Bool
  | [] => false
  | e :: es => ncatContainsRow e || ncatContainsRowL es
end

/-- `nrow_flipdim(row_major, d)`

Julia source: JuliaLowering/src/desugaring.jl:1194-1199 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# flip first and second dimension for row major layouts
function nrow_flipdim(row_major, d)
    return !row_major ? d :
           d == 1     ? 2 :
           d == 2     ? 1 : d
end
```
-/
def nrowFlipdim (rowMajor : Bool) (d : Nat) : Nat :=
  if !rowMajor then d else if d == 1 then 2 else if d == 2 then 1 else d

def intValue (e : Ex) : M Nat := match e.k with
  | .int n => pure n.toNat
  | _ => throw .internal

/-- `m, m-1, ..., lo`, or nothing when `lo > m` -/
def downTo (m lo : Nat) : List Nat := (List.range' lo (m + 1 - lo)).reverse

mutual
/-- `flatten_ncat_rows!(flat_elems, nrow_spans, row_major, parent_layout_dim, ex)`: the elements
and spans to add.

Julia source: JuliaLowering/src/desugaring.jl:1201-1237 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function flatten_ncat_rows!(flat_elems, nrow_spans, row_major, parent_layout_dim, ex)
    # Note that most of the checks for valid nesting here are also checked in
    # the parser - they can only fail when nrcat is constructed
    # programmatically (eg, by a macro).
    k = head(ex)
    if k == :row
        layout_dim = 1
        elems = children(ex)
        parent_layout_dim != 1 || throw(LoweringError(ex,"badly nested rows in `ncat`"))
    elseif k == :nrow
        dim = ex[1].value::Int
        elems = children(ex)[2:end]
        dim > 0                || throw(LoweringError(ex,"unsupported dimension $dim in ncat"))
        !row_major || dim != 2 || throw(LoweringError(ex,"2D `nrow` cannot be mixed with `row` in `ncat`"))
        layout_dim = nrow_flipdim(row_major, dim)
    elseif head(ex) == :...
        throw(LoweringError(ex, "splatting ... in an `ncat` with multiple dimensions is not supported"))
    else
        push!(flat_elems, ex)
        for ld in parent_layout_dim-1:-1:1
            push!(nrow_spans, (ld, 1))
        end
        return
    end
    row_start = length(flat_elems)
    parent_layout_dim > layout_dim || throw(LoweringError(ex, "badly nested rows in `ncat`"))
    for e in elems
        if layout_dim == 1
            head(e) ∉ (:nrow, :row) || throw(LoweringError(e, "badly nested rows in `ncat`"))
        end
        flatten_ncat_rows!(flat_elems, nrow_spans, row_major, layout_dim, e)
    end
    n_elems_in_row = length(flat_elems) - row_start
    for ld in parent_layout_dim-1:-1:layout_dim
        push!(nrow_spans, (ld, n_elems_in_row))
    end
end
```
-/
def flattenNcatRows (rowMajor : Bool) (parentDim : Nat) : Ex → M (List Ex × List (Nat × Nat))
  | .mk .row cs => do
    if parentDim == 1 then throw .nestedRows
    if !(parentDim > 1) then throw .nestedRows
    let (fl, sp) ← flattenNcatRowsL rowMajor 1 cs
    return (fl, sp ++ (downTo (parentDim - 1) 1).map (·, fl.length))
  | .mk .nrow (.mk (.int d) _ :: cs) => do
    let dim := d.toNat
    if dim == 0 then throw .badDimension
    if rowMajor && dim == 2 then throw .mixedRows
    let layoutDim := nrowFlipdim rowMajor dim
    if !(parentDim > layoutDim) then throw .nestedRows
    let (fl, sp) ← flattenNcatRowsL rowMajor layoutDim cs
    return (fl, sp ++ (downTo (parentDim - 1) layoutDim).map (·, fl.length))
  | .mk .nrow _ => throw .internal
  | .mk .splat _ => throw .ncatSplat
  | e => return ([e], (downTo (parentDim - 1) 1).map (·, 1))
def flattenNcatRowsL (rowMajor : Bool) (layoutDim : Nat) : List Ex → M (List Ex × List (Nat × Nat))
  | [] => return ([], [])
  | e :: es => do
    if layoutDim == 1 && (e.k == .nrow || e.k == .row) then throw .nestedRows
    let (fl, sp) ← flattenNcatRows rowMajor layoutDim e
    let (fl', sp') ← flattenNcatRowsL rowMajor layoutDim es
    return (fl ++ fl', sp ++ sp')
end

/-- The spans of one layout dimension, in order. After `sort!`, they are next to each other. -/
def spansOf (spans : List (Nat × Nat)) (d : Nat) : List Nat :=
  (spans.filter (·.1 == d)).map (·.2)

/-- The lengths of the dimensions, when all spans of each dimension are equal. -/
def balancedLengths (spans : List (Nat × Nat)) : List Nat → Nat → M (Option (List Nat))
  | [], _ => return some []
  | d :: ds, prev => match spansOf spans d with
    | [] => return (← balancedLengths spans ds prev).map (0 :: ·)
    | s :: ss => do
      if ss.any (· != s) then return none
      if s % prev != 0 then throw .internal
      return (← balancedLengths spans ds s).map (s / prev :: ·)

/-- `expand_ncat(ctx, ex)`

Julia source: JuliaLowering/src/desugaring.jl:1239-1336 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# ncat comes in various layouts which we need to lower to special cases
# - one dimensional along some dimension
# - balanced column first or row first
# - ragged column first or row first
function expand_ncat(ctx, ex)
    is_typed = head(ex) == :typed_ncat
    eltype      = is_typed ? ex[1]     : nothing
    outer_dim   = is_typed ? ex[2].value::Int : ex[1].value::Int
    elements    = is_typed ? ex[3:end] : ex[2:end]
    hvncat_name = is_typed ? "typed_hvncat" : "hvncat"
    @jl_assert outer_dim > 0 (ex,"Unsupported dimension in ncat")
    if !any(head(e) === :row || head(e) === :nrow for e in elements)
        # One-dimensional ncat along some dimension
        #   [a ;;; b ;;; c]
        return @ast ctx ex [:call
            hvncat_name::top
            eltype
            outer_dim::value
            elements...
        ]
    end
    # N-dimensional case. May be
    # * column first or row first:
    #   [a;b ;;; c;d]
    #   [a b ;;; c d]
    # * balanced or ragged:
    #   [a ; b ;;; c ; d]
    #   [a ; b ;;; c]
    row_major = any(ncat_contains_row, elements)
    @jl_assert !row_major || outer_dim != 2 (ex,"2D `nrow` cannot be mixed with `row` in `ncat`")
    flat_elems = SyntaxList()
    # `ncat` syntax nests lower dimensional `nrow` inside higher dimensional
    # ones (with the exception of :row when `row_major` is true). Each nrow
    # spans a number of elements and we first extract that.
    nrow_spans = Vector{Tuple{Int,Int}}()
    for e in elements
        flatten_ncat_rows!(flat_elems, nrow_spans, row_major,
                           nrow_flipdim(row_major, outer_dim), e)
    end
    push!(nrow_spans, (outer_dim, length(flat_elems)))
    # Construct the shape specification by postprocessing the flat list of
    # spans.
    sort!(nrow_spans, by=first) # depends on a stable sort
    is_balanced = true
    i = 1
    dim_lengths = zeros(Int, outer_dim)
    prev_dimspan = 1
    while i <= length(nrow_spans)
        layout_dim, dimspan = nrow_spans[i]
        while i <= length(nrow_spans) && nrow_spans[i][1] == layout_dim
            if dimspan != nrow_spans[i][2]
                is_balanced = false
                break
            end
            i += 1
        end
        is_balanced || break
        @jl_assert dimspan % prev_dimspan == 0 ex
        dim_lengths[layout_dim] = Int(dimspan ÷ prev_dimspan)
        prev_dimspan = dimspan
    end
    shape_spec = SyntaxList()
    if is_balanced
        if row_major
            dim_lengths[1], dim_lengths[2] = dim_lengths[2], dim_lengths[1]
        end
        # For balanced concatenations, the shape is specified by the length
        # along each dimension.
        for dl in dim_lengths
            push!(shape_spec, @ast ctx ex dl::value)
        end
    else
        # For unbalanced/ragged concatenations, the shape is specified by the
        # number of elements in each N-dimensional slice of the array, from layout
        # dimension 1 to N. See the documentation for `hvncat` for details.
        i = 1
        while i <= length(nrow_spans)
            groups_for_dim = Int[]
            layout_dim = nrow_spans[i][1]
            while i <= length(nrow_spans) && nrow_spans[i][1] == layout_dim
                push!(groups_for_dim, nrow_spans[i][2])
                i += 1
            end
            push!(shape_spec,
                @ast ctx ex [:tuple
                    [i::value for i in groups_for_dim]...
                ]
            )
        end
    end
    @ast ctx ex [:call
        hvncat_name::top
        eltype
        [:tuple shape_spec...]
        row_major::value
        flat_elems...
    ]
end
```
-/
def expandNcat (eltype : Option Ex) (outerDim : Nat) (elements : List Ex) : M Ex := do
  let f := top (if eltype.isSome then .typedHvncat else .hvncat)
  if outerDim == 0 then throw .internal
  if !elements.any fun e => e.k == .row || e.k == .nrow then
    return call f (eltype.toList ++ int outerDim :: elements)
  let rowMajor := elements.any ncatContainsRow
  if rowMajor && outerDim == 2 then throw .internal
  let parts ← elements.mapM (flattenNcatRows rowMajor (nrowFlipdim rowMajor outerDim))
  let flat := parts.flatMap (·.1)
  let spans := parts.flatMap (·.2) ++ [(outerDim, flat.length)]
  let dims := List.range' 1 outerDim
  let shape ← match ← balancedLengths spans dims 1 with
    | some ls =>
      let ls := match rowMajor, ls with
        | true, a :: b :: ls => b :: a :: ls
        | _, ls => ls
      pure (ls.map int)
    | none => pure ((dims.map (spansOf spans)).filter (!·.isEmpty) |>.map fun g => nd .tuple (g.map int))
  return call f (eltype.toList ++ [nd .tuple shape, lf (.bool rowMajor)] ++ flat)

/-! ### Assignment -/

/-- The targets of `a = b = ... = rhs`, first to last, and `rhs`. -/
def chain : Ex → List Ex × Ex
  | .mk .assign [l, r] => let (ls, e) := chain r; (l :: ls, e)
  | e => ([], e)

/-- `expand_assignment(ctx, ex, is_const=false)`

Julia source: JuliaLowering/src/desugaring.jl:1357-1497 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Expand general assignment syntax, including
#   * UnionAll definitions
#   * Chained assignments
#   * Setting of structure fields
#   * Assignments to array elements
#   * Destructuring
#   * Typed variable declarations
function expand_assignment(ctx, ex, is_const=false)
    @jl_assert numchildren(ex) == 2 ex
    lhs = ex[1]
    rhs = ex[2]
    kl = head(lhs)
    if kl == :curly
        expand_unionall_def(ctx, ex, lhs, rhs, is_const)
    elseif head(rhs) == :(=)
        # Expand chains of assignments
        # a = b = rhs  ==>  rr=rhs; b=rr; a=rr
        stmts = SyntaxList()
        rhs_end = rhs; while head(rhs_end) === :(=)
            rhs_end = rhs_end[2]
        end
        if !is_identifier_like(rhs_end)
            rr = ssavar(ctx, rhs_end, "rhs")
            assign_rr = @ast ctx rhs_end [:(=) rr rhs_end]
        else
            rr = rhs_end
            assign_rr = nothing
        end
        ex_i = ex; while head(ex_i) === :(=)
            push!(stmts, @ast ctx ex_i [:(=) ex_i[1] rr])
            ex_i = ex_i[2]
        end
        # In const a = b = c, only a is const
        is_const && (stmts[1] = @ast ctx stmts[1] [:const stmts[1]])

        out = @ast ctx ex [:block assign_rr reverse!(stmts)... [:removable rr]]
        expand_forms_2(ctx, out)
    elseif kl == :ssavalue
        sink_assignment(ctx, ex, _resolve_ssavalue(ctx, lhs), expand_forms_2(ctx, rhs))
    elseif is_identifier_like(lhs)
        if is_const
            rr = ssavar(ctx, ex)
            @ast ctx ex [:block
                sink_assignment(ctx, ex, rr, expand_forms_2(ctx, rhs))
                [:constdecl lhs rr]
                [:removable rr]
            ]
        else
            sink_assignment(ctx, ex, lhs, expand_forms_2(ctx, rhs))
        end
    elseif kl == :.
        # a.b = rhs  ==>  setproperty!(a, :b, rhs)
        @jl_assert !is_const (ex, "cannot declare `.` form const")
        @jl_assert numchildren(lhs) == 2 lhs
        a = lhs[1]
        b = lhs[2]
        stmts = SyntaxList()
        # TODO: Do we need these first two temporaries?
        if !is_identifier_like(a)
            a = emit_assign_tmp(stmts, ctx, expand_forms_2(ctx, a), "a_tmp")
        end
        if head(b) != :symbol
            b = emit_assign_tmp(stmts, ctx, expand_forms_2(ctx, b), "b_tmp")
        end
        if !is_identifier_like(rhs) && !(head(rhs) === :value)
            rhs = emit_assign_tmp(stmts, ctx, expand_forms_2(ctx, rhs), "rhs_tmp")
        end
        @ast ctx ex [:block
            stmts...
            [:call "setproperty!"::top a b rhs]
            [:removable rhs]
        ]
    elseif kl == :tuple
        if has_parameters(lhs)
            expand_property_destruct(ctx, ex, is_const)
        else
            expand_tuple_destruct(ctx, ex, is_const)
        end
    elseif kl == :ref
        # a[i1, i2] = rhs
        @jl_assert !is_const (ex, "cannot declare ref form const")
        expand_forms_2(ctx, expand_setindex(ctx, ex))
    elseif kl == :(::) && numchildren(lhs) == 2
        x = lhs[1]
        T = lhs[2]
        res = if is_const
            out = if head(x) === :placeholder
                @ast ctx ex [:const [:(=) lhs[1] rhs]]
            else
                tmp = newsym(ctx, ex, "")
                type_tmp = ssavar(ctx, T)
                @ast ctx ex [:const [:(=) lhs[1] [:block
                    [:(=) type_tmp T]
                    [:(=) tmp rhs] [:local tmp] [:always_defined tmp]
                    [:if [:call "isa"::core tmp type_tmp]
                        (::nothing)
                        [:(=) tmp [:call "typeassert"::core
                            [:call "convert"::top type_tmp tmp]
                            type_tmp]]]
                    tmp]]]
            end
            expand_forms_2(ctx, out)
        elseif is_identifier_like(x)
            # Identifier in lhs[1] is a variable type declaration, eg
            # x::T = rhs
            @ast ctx ex [:block
                if head(x) !== :placeholder
                     [:decl x T]
                end
                [:(=) x rhs]
            ]
        else
            # Otherwise just a type assertion, eg
            # a[i]::T = rhs  ==>  (a[i]::T; a[i] = rhs)
            # a[f(x)]::T = rhs  ==>  (tmp = f(x); a[tmp]::T; a[tmp] = rhs)
            stmts = SyntaxList()
            l1 = remove_argument_side_effects(ctx, stmts, lhs[1])
            # TODO: What about (f(z),y)::T = rhs? That's broken syntax and
            # needs to be detected somewhere but won't be detected here. Maybe
            # it shows that remove_argument_side_effects() is not the ideal
            # solution here?
            # TODO: handle underscore?
            @ast ctx ex [:block
                stmts...
                [:(::) l1 lhs[2]]
                [:(=) l1 rhs]
            ]
        end
        expand_forms_2(ctx, res)
    elseif kl == :dotcall
        throw(LoweringError(lhs, "invalid dot call syntax on left hand side of assignment"))
    elseif kl == :typed_hcat
        throw(LoweringError(lhs, "invalid spacing in left side of indexed assignment"))
    elseif kl == :typed_vcat || kl == :typed_ncat
        throw(LoweringError(lhs, "unexpected `;` in left side of indexed assignment"))
    elseif kl == :vect || kl == :hcat || kl == :vcat || kl == :ncat
        throw(LoweringError(lhs, "use `(a, b) = ...` to assign multiple values"))
    else
        throw(LoweringError(lhs, "invalid assignment location"))
    end
end
```
-/
def expandAssignment (rec : Ex → M Ex) (lhs rhs : Ex) : M Ex := do
  if lhs.k == .curly then throw .unmodelled
  if rhs.k == .assign then
    let (targets, rhsEnd) := chain rhs
    let (s, rr) ← if isIdentifierLike rhsEnd && (isSsa rhsEnd || !(← fixed)) then pure ([], rhsEnd) else do
      let v ← ssavar
      pure ([assign v rhsEnd], v)
    return ← rec (block (s ++ (lhs :: targets).reverse.map (assign · rr) ++ [nd .removable [rr]]))
  if isIdentifierLike lhs then return sinkAssignment lhs 1000 (← rec rhs)
  match lhs with
  | .mk .dot [a, b] =>
    let (s1, a) ← if isIdentifierLike a then pure ([], a) else do emitAssignTmp (← rec a)
    let (s2, b) ← match b.k with
      | .symbol _ => pure ([], b)
      | _ => do emitAssignTmp (← rec b)
    let (s3, rhs) ← match rhs.k with
      | .int _ | .bool _ => pure ([], rhs)
      | _ => if isIdentifierLike rhs then pure ([], rhs) else do emitAssignTmp (← rec rhs)
    return block (s1 ++ s2 ++ s3 ++ [call (top .setproperty) [a, b, rhs], nd .removable [rhs]])
  | .mk .tuple ls =>
    if hasParameters ls then expandPropertyDestruct rec ls rhs else expandTupleDestruct rec ls rhs
  | .mk .ref cs => rec (← expandSetindex rec cs rhs)
  | .mk .dcl [x, t] =>
    if isIdentifierLike x then
      rec (block ((if x.k == .placeholder then [] else [nd .decl [x, t]]) ++ [assign x rhs]))
    else throw .unmodelled
  | .mk .dotcall _ => throw .dotcallTarget
  | .mk .typedHcat _ => throw .typedHcatTarget
  | .mk .typedVcat _ | .mk .typedNcat _ => throw .typedVcatTarget
  | .mk .vect _ | .mk .hcat _ | .mk .vcat _ | .mk .ncat _ => throw .vectTarget
  | _ => throw .invalidLocation

mutual
def containsSsa : Ex → Bool
  | .mk k cs => (match k with | .ssa _ => true | _ => false) || containsSsaL cs
def containsSsaL : List Ex → Bool
  | [] => false
  | e :: es => containsSsa e || containsSsaL es
end

/-- `expand_update_operator(ctx, ex)`. Literal powers are left out.

Julia source: JuliaLowering/src/desugaring.jl:1499-1556 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_update_operator(ctx, ex)
    k = head(ex)
    dotted = k == :var".op="

    @jl_assert numchildren(ex) == 3 ex
    lhs = ex[1]
    op = ex[2]
    rhs = ex[3]

    stmts = SyntaxList()

    declT = nothing
    if head(lhs) == :(::)
        # eg `a[i]::T += 1`
        declT = lhs[2]
        decl_lhs = lhs
        lhs = lhs[1]
    end

    if head(lhs) == :ref
        # eg `a[end] = rhs`
        sctx = with_stmts(ctx, stmts)
        (arr, idxs) = expand_ref_components(sctx, lhs)
        lhs = @ast ctx lhs [:ref arr idxs...]
    end

    lhs = remove_argument_side_effects(ctx, stmts, lhs)

    if dotted
        if !(head(lhs) == :ref || (head(lhs) == :. && numchildren(lhs) == 2))
            # `f() .+= rhs`
            lhs = emit_assign_tmp(stmts, ctx, lhs)
        end
    else
        if head(lhs) == :tuple && contains_unquoted(
                e->head(e) == :bindingid && get_binding(ctx, e).is_ssa,
                lhs)
            # If remove_argument_side_effects needed to replace an expression
            # with an ssavalue, then it can't be updated by assignment
            # (JuliaLang/julia#30062)
            throw(LoweringError(lhs, "invalid multiple assignment location"))
        end
    end

    call = _expand_literal_pow(@ast ctx ex [(dotted ? :dotcall : :call)
        op
        if isnothing(declT)
            lhs
        else
            [:(::)(decl_lhs) lhs declT]
        end
        rhs
    ])
    @ast ctx ex [:block
        stmts...
        [(dotted ? :.= : :(=)) lhs call]
    ]
end
```
-/
def expandUpdateOperator (dotted : Bool) (lhs op rhs : Ex) : M Ex := do
  let (lhs, declT) := match lhs with
    | .mk .dcl [l, t] => (l, some t)
    | l => (l, none)
  let (s, lhs) ← match lhs with
    | .mk .ref cs => do
      let (s, arr, idxs) ← expandRefComponents cs
      pure (s, nd .ref (arr :: idxs))
    | l => pure ([], l)
  let (s', lhs) ← if (← fixed) && lhs.k == .ref then do
      let (s, cs) ← mapTemps (fun e => match e.k with
        | .ident _ => emitAssignTmp e
        | _ => argToTemp e) lhs.cs
      pure (s, nd .ref cs)
    else removeArgumentSideEffects lhs
  let (s'', lhs) ← if dotted then
      match lhs with
      | .mk .ref _ | .mk .dot [_, _] => pure ([], lhs)
      | _ => emitAssignTmp lhs
    else if lhs.k == .tuple && containsSsa lhs then throw .multipleLocation
    else pure ([], lhs)
  let old := match declT with
    | some t => nd .dcl [lhs, t]
    | none => lhs
  return block (s ++ s' ++ s'' ++
    [nd (if dotted then .dotassign else .assign) [lhs, nd (if dotted then .dotcall else .call) [op, old, rhs]]])

/-! ### `let` and `for` -/

/-- One binding of `expand_let`, around the block `blk`. -/
def letBinding (scope : Ex) (binding blk : Ex) : M Ex := do
  if binding.k == .dcl || isIdentifierLike binding then
    return nd .scopeBlock [scope, nd .local_ [binding], blk]
  match binding with
  | .mk .assign [lhs, rhs] =>
    let simple (x : Ex) (d : Ex) : M Ex := do
      if x.k == .placeholder then return block [rhs, nd .scopeBlock [scope, blk]]
      let tmp ← ssavar
      return block [assign tmp rhs, nd .scopeBlock
        [scope, nd .local_ [d], nd .alwaysDefined [x], assign x tmp, blk]]
    if isIdentifierLike lhs then return ← simple lhs lhs
    match lhs with
    | .mk .dcl [x, _] =>
      if !isIdentifierLike x then throw .letLocation
      simple x lhs
    | .mk .tuple _ =>
      let tmp ← ssavar
      return block [assign tmp rhs, nd .scopeBlock (scope ::
        (lhsNames lhs).flatMap (fun x => [nd .local_ [x], nd .alwaysDefined [x]]) ++
        [assign lhs tmp, blk])]
    | _ => throw .letLocation
  | _ => throw .unmodelled

/-- `expand_let(ctx, ex)`

Julia source: JuliaLowering/src/desugaring.jl:1561-1659 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_let(ctx, ex)
    scope_type = numchildren(ex) == 3 && head(ex[3]) === :neutral_scope ?
        ex[3] : @ast ctx ex [:hard_scope]
    @jl_assert numchildren(ex) == 2 || head(scope_type) === :neutral_scope ex
    bindings = ex[1]
    @jl_assert head(bindings) == :block bindings
    blk = ex[2]
    if numchildren(bindings) == 0
        return @ast ctx ex [:scope_block scope_type blk]
    end
    for binding in Iterators.reverse(children(bindings))
        kb = head(binding)
        if kb == :(::) || is_identifier_like(binding)
            blk = @ast ctx ex [:scope_block scope_type
                [:local binding]
                blk
            ]
        elseif kb == :(=)
            lhs = binding[1]
            rhs = binding[2]
            if is_identifier_like(lhs)
                if head(lhs) === :placeholder
                    blk = @ast ctx binding [:block rhs [:scope_block(ex) scope_type blk]]
                else
                    blk = @ast ctx binding [:block
                        tmp := rhs
                        [:scope_block(ex) scope_type
                            [:local(lhs) lhs]
                            [:always_defined lhs]
                            [:(=)(binding) lhs tmp]
                            blk
                        ]
                    ]
                end
            elseif head(lhs) == :(::)
                var = lhs[1]
                if !is_identifier_like(var)
                    throw(LoweringError(var, "invalid assignment location in let syntax"))
                elseif head(var) === :placeholder
                    # do a typeassert/convert here? (this falls through flisp as
                    # a typed global...)
                    blk = @ast ctx binding [:block rhs [:scope_block(ex) scope_type blk]]
                else
                    blk = @ast ctx binding [:block
                        tmp := rhs
                        # type := lhs[2]
                        [:scope_block(ex) scope_type
                            # n.b. the declared type is referenced directly (not
                            # hoisted into a temporary) so that the declaration
                            # works for variables captured into other lambdas, where
                            # it is re-evaluated at each assignment like flisp does
                            [:local(lhs) [:(::) var lhs[2]]]
                            [:always_defined var]
                            [:(=)(binding) var tmp]
                            blk
                        ]
                    ]
                end
            elseif head(lhs) == :tuple
                lhs_locals = SyntaxList()
                foreach_lhs_name(lhs) do var
                    push!(lhs_locals, @ast ctx var [:local var])
                    push!(lhs_locals, @ast ctx var [:always_defined var])
                end
                blk = @ast ctx binding [:block
                    tmp := rhs
                    [:scope_block(ex) scope_type
                        lhs_locals...
                        [:(=)(binding) lhs tmp]
                        blk
                    ]
                ]
            else
                throw(LoweringError(lhs, "invalid assignment location in let syntax"))
            end
        elseif head(binding) == :function
            sig = binding[1]
            func_name = assigned_function_name(sig)
            if isnothing(func_name)
                # Some valid function syntaxes define methods on existing types and
                # don't really make sense with let:
                #    let A.f() = 1 ... end
                #    let (obj::Callable)() = 1 ... end
                throw(LoweringError(sig, "function signature does not define a local function name"))
            end
            blk = @ast ctx binding [:block
                [:scope_block(ex) scope_type
                    [:local(func_name) func_name]
                    # note no always_defined, as it's stronger than flisp's local-def
                    binding
                    blk
                ]
            ]
        else
            @jl_assert false (binding, "invalid binding in let")
        end
    end
    return blk
end
```
-/
def expandLet (cs : List Ex) : M Ex := do
  let (bindings, blk, scope) ← match cs with
    | [b, blk] => pure (b, blk, lf .hardScope)
    | [b, blk, .mk .neutralScope _] => pure (b, blk, lf .neutralScope)
    | _ => throw .internal
  if bindings.k != .block then throw .internal
  if bindings.cs.isEmpty then return nd .scopeBlock [scope, blk]
  bindings.cs.foldrM (letBinding scope) blk

/-- The loop of `expand_for`, from the last iteration specification to the first. -/
def forLoops (copied : List Ex) (innermost : Bool) (loop : Ex) : List Ex → M Ex
  | [] => return loop
  | spec :: rest => do
    let .mk .in_ [lhs, iterEx] := spec | throw .internal
    let (outer, lhs) := match lhs with
      | .mk .outer [l] => (true, l)
      | l => (false, l)
    let names := lhsNames lhs
    let next ← newsym
    let state ← ssavar
    let collection ← ssavar
    let body := block ((if outer then [] else names.map fun x => nd .local_ [x]) ++
      [← lowerTupleAssignment [lhs, state] next, loop])
    let body := if innermost then
        nd (.symbolicblock .loopCont) [nd .let_ [block copied, body, lf .neutralScope]]
      else nd .scopeBlock [lf .neutralScope, body]
    let running := call (top .notInt) [call (core .egal) [next, lf .nothing]]
    let loop := block ((if outer then [nd .assert (lf .requireExistingLocals :: names)] else []) ++ [
      nd .local_ [next],
      assign collection iterEx,
      assign next (call (top .iterate) [collection]),
      nd .if_ [running, nd .doWhile [
        block [body, assign next (call (top .iterate) [collection, state])], running]]])
    forLoops copied false loop rest

/-- `expand_for(ctx, ex)`

Julia source: JuliaLowering/src/desugaring.jl:2057-2159 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_for(ctx, ex)
    iterspecs = ex[1]

    @jl_assert head(iterspecs) == :iteration ex

    # Loop variables not declared `outer` are reassigned for each iteration of
    # the innermost loop in case the user assigns them to something else.
    # (Maybe we should filter these to remove vars not assigned in the loop?
    # But that would ideally happen after the variable analysis pass, not
    # during desugaring.)
    copied_vars = SyntaxList()
    for iterspec in iterspecs[1:end-1]
        @jl_assert head(iterspec) == :in iterspec
        lhs = iterspec[1]
        if head(lhs) != :outer
            foreach_lhs_name(lhs) do var
                push!(copied_vars, @ast ctx var [:(=) var var])
            end
        end
    end

    loop = ex[2]
    for i in numchildren(iterspecs):-1:1
        iterspec = iterspecs[i]
        lhs = iterspec[1]

        outer = head(lhs) == :outer
        lhs_local_defs = SyntaxList()
        lhs_outer_defs = SyntaxList()
        if outer
            lhs = lhs[1]
        end
        foreach_lhs_name(lhs) do var
            if outer
                push!(lhs_outer_defs, @ast ctx var var)
            else
                push!(lhs_local_defs, @ast ctx var [:local var])
            end
        end

        iter_ex = iterspec[2]
        next = newsym(ctx, iterspec, "")
        state = ssavar(ctx, iterspec, "state")
        collection = ssavar(ctx, iter_ex, "collection")

        # Assign iteration vars and next state
        body = @ast ctx iterspec [:block
            lhs_local_defs...
            lower_tuple_assignment(ctx, iterspec, (lhs, state), next)
            loop
        ]

        body = if i == numchildren(iterspecs)
            # Innermost loop gets the continue label and copied vars
            @ast ctx ex [:symbolicblock
                loop_cont_label(ex)
                [:let
                     [:block
                         copied_vars...
                     ]
                     body
                    [:neutral_scope]
                ]
            ]
        else
            # Outer loops get a scope block to contain the iteration vars
            @ast ctx ex [:scope_block [:neutral_scope] body]
        end

        loop = @ast ctx ex [:block
            if outer
                [:assert
                    "require_existing_locals"::symbol
                    lhs_outer_defs...
                ]
            end
            [:local(iterspec) next]
            [:(=)(iter_ex) collection iter_ex]
            # First call to iterate is unrolled
            #   next = top.iterate(collection)
            [:(=)(iterspec) next [:call "iterate"::top collection]]
            [:if(iterspec) # if next !== nothing
                [:call(iterspec)
                    "not_int"::top
                    [:call "==="::core next (::nothing)]
                ]
                [:_do_while(ex)
                    [:block
                        body
                        # Advance iterator
                        [:(=)(iterspec) next [:call "iterate"::top collection state]]
                    ]
                    [:call(iterspec)
                        "not_int"::top
                        [:call "==="::core next (::nothing)]
                    ]
                ]
            ]
        ]
    end

    @ast ctx ex [:symbolicblock loop_exit_label(ex) loop]
end
```
-/
def expandFor (specs : List Ex) (body : Ex) : M Ex := do
  let copied := specs.dropLast.flatMap fun s =>
    let l := s.cs.headD default
    if l.k == .outer then [] else (lhsNames l).map fun x => assign x x
  return nd (.symbolicblock .loopExit) [← forLoops copied true body specs.reverse]

/-! ### Named tuples and calls -/

/-- `_named_tuple_expr(ctx, srcref, names, values)`

Julia source: JuliaLowering/src/desugaring.jl:1664-1675 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _named_tuple_expr(ctx, srcref, names, values)
    if isempty(names)
        @ast ctx srcref [:call "NamedTuple"::core]
    else
        @ast ctx srcref [:call
            [:curly "NamedTuple"::core [:tuple names...]]
            # NOTE: don't use `tuple` head, so an assignment expression as a value
            # doesn't turn this into another named tuple.
            [:call "tuple"::core values...]
        ]
    end
end
```
-/
def namedTupleExpr (names values : List Ex) : Ex :=
  if names.isEmpty then call (core .namedTuple) []
  else call (nd .curly [core .namedTuple, nd .tuple names]) [call (core .tuple) values]

/-- `_merge_named_tuple(ctx, srcref, old, new)`

Julia source: JuliaLowering/src/desugaring.jl:1677-1683 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _merge_named_tuple(ctx, srcref, old, new)
    if isnothing(old)
        new
    else
        @ast ctx srcref [:call "merge"::top old new]
    end
end
```
-/
def mergeNamedTuple (old : Option Ex) (new : Ex) : Ex := match old with
  | none => new
  | some old => call (top .merge) [old, new]

/-- The loop of `expand_named_tuple`. -/
def namedTupleLoop : List Ex → List Nm → List Ex → List Ex → Option Ex → M Ex
  | [], _, names, values, cur =>
    if !names.isEmpty || cur.isNone then return mergeNamedTuple cur (namedTupleExpr names values)
    else match cur with
      | some c => return c
      | none => throw .internal
  | kw :: kws, seen, names, values, cur => do
    let named (x : Nm) (value : Ex) : M Ex := do
      if seen.contains x then throw .repeatedName
      namedTupleLoop kws (x :: seen) (names ++ [lf (.symbol x)]) (values ++ [value]) cur
    let append (new : Ex) (cur : Option Ex) : M Ex :=
      let cur := if names.isEmpty then cur
        else some (mergeNamedTuple cur (namedTupleExpr names values))
      namedTupleLoop kws seen [] [] (some (mergeNamedTuple cur new))
    match kw with
    | .mk (.ident x) _ => named x kw
    | .mk .kw [l, r] | .mk .assign [l, r] => match l.k with
      | .ident x => if isSplat r then throw .splatFieldValue else named x r
      | .placeholder => if isSplat r then throw .splatFieldValue else named (.user 1) r
      | _ => throw .fieldName
    | .mk .dot [_, .mk (.symbol x) _] => named x kw
    | .mk .dot _ => throw .invalidElement
    | .mk .call [.mk (.fn .ident .pairArrow) _, a, b] => append (namedTupleExpr [a] [b]) cur
    | .mk .splat [x] => append x (if cur.isNone && names.isEmpty then some (namedTupleExpr [] []) else cur)
    | _ => throw .invalidElement

/-- `expand_named_tuple(ctx, ex, kws)`

Julia source: JuliaLowering/src/desugaring.jl:1685-1760 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_named_tuple(ctx, ex, kws; field_name="named tuple field",
                            element_name="named tuple element")
    name_strs = Set{String}()
    names = SyntaxList()
    values = SyntaxList()
    current_nt = nothing
    for kw in kws
        k = head(kw)
        appended_nt = nothing
        name = value = nothing
        if k == :identifier
            # x  ==>  x = x
            name = to_symbol(ctx, kw)
            value = kw
        elseif k == :kw || k == :(=)
            # syntax TODO: This should parse to :kw
            # x = a
            if head(kw[1]) != :identifier && head(kw[1]) != :placeholder
                throw(LoweringError(kw[1], "invalid $field_name name"))
            end
            if head(kw[2]) == :...
                throw(LoweringError(kw[2], "`...` cannot be used in a value for a $field_name"))
            end
            name = to_symbol(ctx, kw[1])
            value = kw[2]
        elseif k == :.
            # a.x ==> x=a.x
            if head(kw[2]) != :symbol
                throw(LoweringError(kw, "invalid $element_name"))
            end
            name = to_symbol(ctx, kw[2])
            value = kw
        elseif k == :call && numchildren(kw) == 3 &&
                is_same_identifier_like(kw[1], "=>")
            # a=>b   ==>  $a=b
            appended_nt = _named_tuple_expr(ctx, kw, (kw[2],), (kw[3],))
            nothing, nothing
        elseif k == :...
            # args...  ==> splat pairs
            appended_nt = kw[1]
            if isnothing(current_nt) && isempty(names)
                # Must call merge to create NT from an initial splat
                current_nt = _named_tuple_expr(ctx, ex, (), ())
            end
            nothing, nothing
        else
            throw(LoweringError(kw, "invalid $element_name"))
        end
        if !isnothing(name) && !isnothing(value)
            if head(name) == :symbol
                name_str = syntax_name(name)
                if name_str in name_strs
                    throw(LoweringError(name, "repeated $field_name name"))
                end
                push!(name_strs, name_str)
            end
            push!(names, name)
            push!(values, value)
        end
        if !isnothing(appended_nt)
            if !isempty(names)
                current_nt = _merge_named_tuple(ctx, ex, current_nt,
                                                _named_tuple_expr(ctx, ex, names, values))
                empty!(names)
                empty!(values)
            end
            current_nt = _merge_named_tuple(ctx, ex, current_nt, appended_nt)
        end
    end
    if !isempty(names) || isnothing(current_nt)
        current_nt = _merge_named_tuple(ctx, ex, current_nt,
                                        _named_tuple_expr(ctx, ex, names, values))
    end
    @jl_assert !isnothing(current_nt) ex
    current_nt
end
```
-/
def expandNamedTuple (kws : List Ex) : M Ex := namedTupleLoop kws [] [] [] none

/-- `expand_kw_call(ctx, st)`

Julia source: JuliaLowering/src/desugaring.jl:1765-1787 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_kw_call(ctx, st)
    stmts = Syntax[]
    st = remove_argument_side_effects(ctx, stmts, st)
    args = copy(st[2:end])
    func = setmeta(st[1], :is_called, true)
    kws = remove_kw_args!(ctx, args)
    @ast ctx st [:block
        stmts...
        kw_container := expand_named_tuple(ctx, st, kws;
                                           field_name="keyword argument",
                                           element_name="keyword argument")
        if all(head(kw) == :... for kw in kws)
            # In this case need to check kws nonempty at runtime
            [:if
                [:call "isempty"::top kw_container]
                [:call func args...]
                [:call "kwcall"::core kw_container func args...]
            ]
        else
            [:call "kwcall"::core kw_container func args...]
        end
    ]
end
```
-/
def expandKwCall (cs : List Ex) : M Ex := do
  let (s, st) ← if ← fixed then do
      let (s, cs) ← mapTemps (fun e => match e.k with
        | .ident _ => emitAssignTmp e
        | _ => argToTemp e) cs
      pure (s, nd .call cs)
    else removeArgumentSideEffects (nd .call cs)
  match st.cs with
  | [] => throw .internal
  | f :: args =>
    let (args, kws) := removeKwArgs args
    let kws := kws.getD []
    let nt ← expandNamedTuple kws
    let v ← ssavar
    let kwcall := call (core .kwcall) (v :: f :: args)
    return block (s ++ [assign v nt,
      if kws.all isSplat then nd .if_ [call (top .isempty) [v], call f args, kwcall] else kwcall])

/-- `expand_call(ctx, ex)`. `ccall`, `cglobal` and `include` are left out.

Julia source: JuliaLowering/src/desugaring.jl:1994-2034 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function has_kwargs(args)
    for a in args
        head(a) === :kw && return true
        head(a) === :parameters && numchildren(a) > 0 && return true
    end
    false
end

function expand_call(ctx, ex)
    farg = ex[1]
    if head(farg) === :identifier && syntax_name(farg) === "ccall"
        return expand_ccall(ctx, ex)
    elseif head(farg) === :identifier && syntax_name(farg) === "cglobal"
        return expand_cglobal(ctx, ex)
    end
    args = copy(ex[2:end])
    if has_kwargs(args)
        return expand_forms_2(ctx, expand_kw_call(ctx, ex))
    end
    filter!(arg -> head(arg) !== :parameters, args)
    if any(head(arg) == :... for arg in args)
        # Splatting, eg, `f(a, xs..., b)`
        expand_splat(ctx, ex, expand_forms_2(ctx, farg), args)
    elseif head(farg) == :identifier && syntax_name(farg) === "include"
        # world age special case
        r = ssavar(ctx, ex)
        @ast ctx ex [:block
            [:(=) r [:call
                expand_forms_2(ctx, farg)
                expand_forms_2(ctx, args)...
            ]]
            (::latestworld_if_toplevel)
            r
        ]
    else
        @ast ctx ex [:call
            expand_forms_2(ctx, farg)
            expand_forms_2(ctx, args)...
        ]
    end
end
```
-/
def expandCall (rec : Ex → M Ex) (cs : List Ex) : M Ex := do
  match cs with
  | [] => throw .internal
  | f :: args =>
    if args.any fun a => a.k == .kw || (isParameters a && !a.cs.isEmpty) then
      return ← rec (← expandKwCall cs)
    let args := args.filter (!isParameters ·)
    if args.any isSplat then expandSplat rec (← rec f) args
    else return call (← rec f) (← args.mapM rec)

/-- `expand_dot(ctx, ex)`

Julia source: JuliaLowering/src/desugaring.jl:2038-2052 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_dot(ctx, ex)
    @stm ex begin
        # eg, `f = .+`
        # Upstream TODO: Remove the (. +) representation and replace with use
        # of DOTOP_FLAG? This way, `:.` will be exclusively used for
        # getproperty.
        [:. op] -> @ast ctx ex [:call "BroadcastFunction"::top op]
        [:. l [:syntaxinert r]] ->
            @ast ctx ex [:call "getproperty"::top l [:inert r]]
        [:. l r] -> begin
            @jl_assert (is_leaf(r) || head(r) === :inert || head(r) === :syntaxinert) ex
            @ast ctx ex [:call "getproperty"::top l r]
        end
    end
end
```
-/
def expandDot : List Ex → M Ex
  | [op] => return call (top .broadcastFunction) [op]
  | [l, r] => return call (top .getproperty) [l, r]
  | _ => throw .internal

/-- `make_lhs_decls(ctx, stmts, :local, declmeta, ex, type_decls)`

Julia source: JuliaLowering/src/desugaring.jl:2267-2310 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Create local/global declarations, and possibly type declarations for each name
# on an assignment LHS.  Works recursively with complex left hand side
# assignments containing tuple destructuring.  Eg, given
#   (x::T, (y::U, z))
#   strip out stmts = (local x) (decl x T) (local x) (decl y U) (local z)
function make_lhs_decls(ctx, stmts, declkind, declmeta, ex, type_decls=true)
    @nospecialize declmeta
    declname = @stm ex begin
        [:identifier] -> ex
        [:placeholder] -> nothing
        ([:(::) [:identifier] t], when=type_decls) -> let x = ex[1]
            t2 = expand_forms_2(ctx, t)
            push!(stmts, @mknode(;source=ex, context=ex.context,
                                 head=:decl, children=SyntaxList(x, t2)))
            make_lhs_decls(ctx, stmts, declkind, declmeta, x, type_decls)
        end
        ([:(::) [:placeholder] t], when=type_decls) -> let
            # TODO: Currently, this ignores the LHS in `_::T = val`.
            # We should probably do one of the following:
            # - Throw a LoweringError if that's not too breaking
            # - `convert(T, rhs)::T` and discard the result which is what
            #   `x::T = rhs` would do if x is never used again.
        end
        ([:(::) x t], when=!type_decls) ->
            make_lhs_decls(ctx, stmts, declkind, declmeta, x, type_decls)
        (_, when=head(ex) in (:call, :curly, :where)) ->
            make_lhs_decls(ctx, stmts, declkind, declmeta, ex[1], type_decls)
        [:tuple xs...] -> for x in xs
            make_lhs_decls(ctx, stmts, declkind, declmeta, x, type_decls)
        end
        [:parameters xs...] -> for x in xs
            make_lhs_decls(ctx, stmts, declkind, declmeta, x, type_decls)
        end
        [:... x] -> nothing # from recursion above
        [:ref _ _...] -> nothing # decl is ignored; syntax TODO
        [:. _ _] -> nothing # decl is ignored; syntax TODO
    end

    if !isnothing(declname)
        stmt = @ast ctx ex [declkind(;meta=declmeta) declname]
        push!(stmts, stmt)
    end
    return nothing
end
```
-/
def makeLhsDecls (rec : Ex → M Ex) (typeDecls : Bool) : Nat → Ex → M (List Ex)
  | 0, _ => throw .fuel
  | n + 1, e => match e with
    | .mk (.ident x) _ => return [nd .local_ [lf (.ident x)]]
    | .mk (.fn .ident f) _ => return [nd .local_ [lf (.fn .ident f)]]
    | .mk .placeholder _ => return []
    | .mk .dcl [x, t] => do
      if !typeDecls then return ← makeLhsDecls rec typeDecls n x
      match x.k with
      | .ident _ => return nd .decl [x, ← rec t] :: (← makeLhsDecls rec typeDecls n x)
      | .placeholder => return []
      | _ => throw .unmodelled
    | .mk .tuple cs | .mk .parameters cs => return (← cs.mapM (makeLhsDecls rec typeDecls n)).flatten
    | .mk .splat [_] | .mk .ref _ | .mk .dot [_, _] => return []
    | _ => throw .unmodelled

/-- `expand_decls(ctx, ex)` for `:local`

Julia source: JuliaLowering/src/desugaring.jl:2312-2348 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Separate decls and assignments (which require re-expansion)
# local x, (y=2), z ==> local x; local z; y = 2
function expand_decls(ctx, ex)
    declkind = head(ex)
    @jl_assert declkind === :local || declkind === :global ex
    stmts = SyntaxList()
    val_nothing = !(numchildren(ex) == 1 && is_leaf(children(ex)[1]))
    for c in children(ex)
        simple = head(c) === :identifier || head(c) === :(::) || head(c) === :placeholder
        val_nothing &= simple
        if declkind === :global
            if head(c) === :(=)
                (lhs, relayered) = relayer_global_if_unhygienic(ctx, c[1]);
                !isempty(relayered) && (c = @ast ctx c [:(=) lhs c[2]])
            elseif simple
                (c, relayered) = relayer_global_if_unhygienic(ctx, c);
            end
            @isdefined(relayered) && for x in relayered
                push!(stmts, @ast ctx x [:relayered_global x])
            end
        end
        lhs = @stm c begin
            (_, when=simple) -> c
            [:(=) x _] -> x
            [:.= x _] -> x
            [:var"op=" x _ _] -> x
            [:var".op=" x _ _] -> x
            [:function x _...] -> x
        end
        # type decls are handled elsewhere unless simple
        make_lhs_decls(ctx, stmts, declkind, ex.meta, lhs, simple)
        simple || push!(stmts, expand_forms_2(ctx, c))
    end
    # flisp quirk: if not a plain `global x` or `local x`, value is readable
    val_nothing && push!(stmts, @ast ctx ex (::nothing))
    @mknode(;source=ex, context=ex.context, head=:block, children=stmts)
end
```
-/
def expandDecls (rec : Ex → M Ex) (cs : List Ex) : M Ex := do
  let isSimple (c : Ex) : Bool := match c.k with
    | .ident _ | .fn .ident _ | .dcl | .placeholder => true
    | _ => false
  let valNothing := !(match cs with | [c] => isLeaf c | _ => false) && cs.all isSimple
  let ss ← cs.mapM fun c => do
    if isSimple c then makeLhsDecls rec true 1000 c
    else match c with
      | .mk .assign (l :: _) | .mk .dotassign (l :: _) | .mk .update (l :: _)
      | .mk .dotupdate (l :: _) => return (← makeLhsDecls rec false 1000 l) ++ [← rec c]
      | _ => throw .unmodelled
  return block (ss.flatten ++ if valNothing then [lf .nothing] else [])

/-! ### The pass -/

/-- One node of `expand_forms_2`. `rec` expands another tree, with less fuel `n`. -/
def expandNode (n : Nat) (rec : Ex → M Ex) (e : Ex) : M Ex :=
  match e with
  | .mk .call cs => expandCall rec cs
  | .mk .dotcall _ | .mk .dotand _ | .mk .dotor _ | .mk .dotassign _ => do
    rec (← expandFuseBroadcast n e)
  | .mk .dot cs => do rec (← expandDot cs)
  | .mk .dcl [x, t] => return call (core .typeassert) [← rec x, ← rec t]
  | .mk .dcl _ => throw .internal
  | .mk .update [l, op, r] => do rec (← expandUpdateOperator false l op r)
  | .mk .dotupdate [l, op, r] => do rec (← expandUpdateOperator true l op r)
  | .mk .assign [l, r] => expandAssignment rec l r
  | .mk .break_ [] => return nd (.brk .loopExit) []
  | .mk .continue_ [] => return nd (.brk .loopCont) []
  | .mk .comparison ts => do rec (← expandCompareChain ts)
  | .mk .for_ [.mk .iteration specs, body] => do rec (← expandFor specs body)
  | .mk .comprehension [.mk .generator cs] =>
    return call (top .collect) [← rec (nd .generator cs)]
  | .mk .typedComprehension [t, .mk .generator cs] => match cs with
    | [body, .mk .iteration specs] => do
      if ← fixed then return call (top .collect) [← rec t, ← rec (nd .generator cs)]
      rec (← expandComprehensionToLoops t body specs)
    | _ => return call (top .collect) [← rec t, ← rec (nd .generator cs)]
  | .mk .generator cs => do rec (← expandGenerator cs)
  | .mk .arrow [params, body] => do
    let name ← newsym
    return block [nd .local_ [name], nd .arrow [params, ← rec body]]
  | .mk .let_ cs => do rec (← expandLet cs)
  | .mk .local_ cs => expandDecls rec cs
  | .mk .string cs => rec (call (top .string) cs)
  | .mk .tuple cs => do
    if hasParameters cs then
      match cs with
      | [p] => rec (← expandNamedTuple p.cs)
      | _ => throw .semicolonInTuple
    else if anyAssignment cs then rec (← expandNamedTuple cs)
    else rec (call (core .tuple) cs)
  | .mk .ref cs => do
    let (s, arr, idxs) ← expandRefComponents cs
    rec (block (s ++ [call (top .getindex) (arr :: idxs)]))
  | .mk .curly cs => rec (call (core .applyType) cs)
  | .mk .vect cs => do
    checkNoParameters cs .semicolonInArray
    expandArray rec .vect cs
  | .mk .hcat cs => expandArray rec .hcat cs
  | .mk .typedHcat cs => expandArray rec .typedHcat cs
  | .mk .vcat cs => do rec (← expandVcat none cs)
  | .mk .typedVcat (t :: cs) => do rec (← expandVcat (some t) cs)
  | .mk .ncat (d :: cs) => do rec (← expandNcat none (← intValue d) cs)
  | .mk .typedNcat (t :: d :: cs) => do rec (← expandNcat (some t) (← intValue d) cs)
  | .mk .whileSrc [c, body] =>
    return nd (.symbolicblock .loopExit) [nd .while_ [← rec c,
      nd (.symbolicblock .loopCont) [nd .scopeBlock [lf .neutralScope, ← rec body]]]]
  | .mk k cs => if isLeaf e then return e else return nd k (← cs.mapM rec)

/-- `expand_forms_2(ctx, ex)`

Julia source: JuliaLowering/src/desugaring.jl:4320-4578 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_forms_2(ctx::DesugaringContext, ex::SyntaxTree, docs=nothing)
    @nospecialize docs
    k = head(ex)
    if k == :atomic
        throw(LoweringError(ex, "unimplemented or unsupported atomic declaration"))
    elseif k == :call
        expand_call(ctx, ex)
    elseif k == :dotcall || k == :.&& || k == :.|| || k == :.=
        expand_forms_2(ctx, expand_fuse_broadcast(ctx, ex))
    elseif k == :.
        expand_forms_2(ctx, expand_dot(ctx, ex))
    elseif k == :?
        @jl_assert numchildren(ex) == 3 ex
        expand_forms_2(ctx, @ast ctx ex [:if children(ex)...])
    elseif k == :(::)
        @jl_assert numchildren(ex) == 2 (ex, "`::` must be written `value::type` outside function argument lists")
        @ast ctx ex [:call
            "typeassert"::core
            expand_forms_2(ctx, ex[1])
            expand_forms_2(ctx, ex[2])
        ]
    elseif k == :<: || k == :>: || k == :-->
        expand_forms_2(ctx, @ast ctx ex [:call
            adopt_scope(ex, string(k)::identifier)
            children(ex)...
        ])
    elseif k == :var"op=" || k == :var".op="
        expand_forms_2(ctx, expand_update_operator(ctx, ex))
    elseif k == :(=)
        expand_assignment(ctx, ex)
    elseif k == :break
        @stm ex begin
            [:break] ->
                @ast ctx ex [:break loop_exit_label(ex)]
            [:break [:placeholder]] ->
                @ast ctx ex [:break loop_exit_label(ex)]
            [:break [:identifier]] ->
                @ast ctx ex [:break break_label(ex[1])]
            [:break [:placeholder] val] ->
                @ast ctx ex [:break loop_exit_label(ex)
                             expand_forms_2(ctx, val)]
            [:break [:identifier] val] ->
                @ast ctx ex [:break break_label(ex[1])
                             expand_forms_2(ctx, val)]
        end
    elseif k == :continue
        @stm ex begin
            [:continue] ->
                @ast ctx ex [:break loop_cont_label(ex)]
            [:continue [:placeholder]] ->
                @ast ctx ex [:break loop_cont_label(ex)]
            [:continue [:identifier]] ->
                let lab = @mknode(ex[1]; head=:symboliclabel,
                                  value=string(syntax_name(ex[1]), "#cont"))
                    @ast ctx ex [:break lab]
                end
        end
    elseif k == :comparison
        expand_forms_2(ctx, expand_compare_chain(ctx, ex))
    elseif k == :doc
        @jl_assert numchildren(ex) == 2 ex
        expand_doc(ctx, ex[2], ex)
    elseif k == :for
        expand_forms_2(ctx, expand_for(ctx, ex))
    elseif k == :comprehension
        @jl_assert numchildren(ex) == 1 ex
        @jl_assert head(ex[1]) == :generator ex
        @ast ctx ex [:call
            "collect"::top
            expand_forms_2(ctx, ex[1])
        ]
    elseif k == :typed_comprehension
        @jl_assert numchildren(ex) == 2 ex
        @jl_assert head(ex[2]) == :generator ex
        if numchildren(ex[2]) == 2 && head(ex[2][2]) == :iteration
            # Hack to lower simple typed comprehensions to loops very early,
            # greatly reducing the number of functions and load on the compiler
            expand_forms_2(ctx, expand_comprehension_to_loops(ctx, ex))
        else
            @ast ctx ex [:call
                "collect"::top
                expand_forms_2(ctx, ex[1])
                expand_forms_2(ctx, ex[2])
            ]
        end
    elseif k == :generator
        expand_forms_2(ctx, expand_generator(ctx, ex))
    elseif k == :function
        if numchildren(ex) == 1
            return @ast ctx ex [:block
                [:global_if_global ex[1]]
                [:function_decl ex[1]]
                [:no_method_defs ex[1]]
                ex[1]]
        end
        sig, wheres = flatten_wheres(ex[1])
        name, args, rett = @stm sig begin
            [:(::) [:call f as...] t] -> (f, as, t)
            [:call f as...] -> (f, as, @ast(ctx, sig, "Any"::core))
            [:tuple as...] -> (nothing, as, @ast(ctx, sig, "Any"::core))
        end
        if isnothing(name)
            name = newsym(ctx, sig, "#anon#")
            @ast ctx ex [:block [:local name] expand_function_def(
                ctx, ex, SyntaxList(name, args...), wheres, ex[2], rett)]
        else
            expand_function_def(
                ctx, ex, SyntaxList(name, args...), wheres, ex[2], rett)
        end
    elseif k == :->
        sig, wheres = flatten_wheres(ex[1])
        @jl_assert head(sig) === :tuple ex
        name = newsym(ctx, sig, "#->#")
        rett = @ast(ctx, sig, "Any"::core)
        @ast ctx ex [:block [:local name] expand_function_def(
            ctx, ex, SyntaxList(name, children(sig)...), wheres, ex[2], rett)]
    elseif k == :macro
        @ast ctx ex [:block
            [:assert
                "global_toplevel_only"::symbol
                [:syntaxinert ex]
            ]
            expand_forms_2(ctx, expand_macro_def(ctx, ex))
        ]
    elseif k == :let
        expand_forms_2(ctx, expand_let(ctx, ex))
    elseif k == :const
        expand_const_decl(ctx, ex)
    elseif k == :local || k == :global
        expand_decls(ctx, ex)
    elseif k == :where
        expand_forms_2(ctx, expand_wheres(ctx, ex))
    elseif k == :string
        expand_forms_2(ctx, @ast ctx ex [:call "string"::top children(ex)...])
    elseif k == :try
        expand_forms_2(ctx, expand_try(ctx, ex))
    elseif k == :tuple
        if has_parameters(ex)
            if numchildren(ex) > 1
                throw(LoweringError(ex[end], "unexpected semicolon in tuple - use `,` to separate tuple elements"))
            end
            expand_forms_2(ctx, expand_named_tuple(ctx, ex, children(ex[1])))
        elseif any_assignment(children(ex))
            expand_forms_2(ctx, expand_named_tuple(ctx, ex, children(ex)))
        else
            expand_forms_2(ctx, @ast ctx ex [:call
                "tuple"::core
                children(ex)...
            ])
        end
    elseif k == :$
        throw(LoweringError(ex, "`\$` expression outside string or quote block"))
    elseif k == :module
        throw(LoweringError(ex, "`module` is only allowed at top level"))
    elseif k == :import || k == :using
        expand_import_or_using(ctx, ex)
    elseif k == :export || k == :public
        expand_public(ctx, ex)
    elseif k == :abstract || k == :primitive
        expand_forms_2(ctx, expand_abstract_or_primitive_type(ctx, ex))
    elseif k == :struct
        expand_struct_def(ctx, ex, docs)
    elseif k == :typegroup
        expand_typegroup_def(ctx, ex)
    elseif k == :ref
        sctx = with_stmts(ctx)
        (arr, idxs) = expand_ref_components(sctx, ex)
        expand_forms_2(ctx,
            @ast ctx ex [:block
                sctx.stmts...
                [:call
                    "getindex"::top
                    arr
                    idxs...
                ]
            ]
        )
    elseif k == :curly
        expand_forms_2(ctx, expand_curly(ctx, ex))
    elseif k == :toplevel
        tmp = ssavar(ctx, ex)
        # Temporary: It would make more sense to return this unchanged once
        # toplevel iteration over SyntaxTree exists, but for now, a call to
        # `eval` lets JuliaLowering retain provenance and hygiene here.
        # (alternatively, insert eval in flisp too, simplifying the interpreter)
        ex2 = @ast ctx ex [:block
            [:assert "toplevel_only"::symbol [:syntaxinert ex]]
            [:(=) tmp [:call
                at_eval_hook::value
                # a macro expanding to toplevel does not change the eval module,
                # but does change the name resolution module
                ctx.layer.mod::value
                [:syntaxinert ex]
            ]]
            (::latestworld)
            tmp
        ]
        expand_forms_2(ctx, ex2)
    elseif k == :vect
        check_no_parameters(ex, "unexpected semicolon in array expression")
        expand_array(ctx, ex, "vect")
    elseif k == :hcat
        expand_array(ctx, ex, "hcat")
    elseif k == :typed_hcat
        expand_array(ctx, ex, "typed_hcat")
    elseif k == :opaque_closure
        expand_opaque_closure(ctx, ex)
    elseif k == :vcat || k == :typed_vcat
        expand_forms_2(ctx, expand_vcat(ctx, ex))
    elseif k == :ncat || k == :typed_ncat
        expand_forms_2(ctx, expand_ncat(ctx, ex))
    elseif k == :while
        @jl_assert numchildren(ex) == 2 ex
        @ast ctx ex [:symbolicblock loop_exit_label(ex)
            [:_while
                expand_forms_2(ctx, ex[1])
                [:symbolicblock loop_cont_label(ex)
                    [:scope_block [:neutral_scope]
                         expand_forms_2(ctx, ex[2])
                    ]
                ]
            ]
        ]
    elseif k == :inert || k == :syntaxinert || k == :foreignsymbol
        ex
    elseif k == :foreignglobal
        @ast ctx ex [:foreignglobal expand_csymbol(ctx, ex[1]) children(ex)[2:end]...]
    elseif k == :foreigncall
        # Assume user macros may produce this, but static_eval means desugaring
        # has already occurred.
        args = SyntaxList()
        for i in 2:numchildren(ex)
            c = ex[i]
            if head(c) === :static_eval
                push!(args, c)
            elseif i <= 3
                push!(args, @ast ctx ex [:static_eval expand_forms_2(ctx, c)])
            else
                push!(args, expand_forms_2(ctx, c))
            end
        end
        @ast ctx ex [:foreigncall expand_csymbol(ctx, ex[1]) args...]
    elseif k == :gc_preserve
        @ast ctx ex [:block
            s := [:gc_preserve_begin children(ex)[2:end]...]
            r := expand_forms_2(ctx, children(ex)[1])
            [:gc_preserve_end s]
            r
        ]
    elseif k == :ssavalue
        _resolve_ssavalue(ctx, ex)
    elseif is_leaf(ex)
        ex
    elseif k == :return && numchildren(ex) == 0
        @ast ctx ex [:return (::nothing)]
    else
        mapchildren(e->expand_forms_2(ctx,e), ex)
    end
end
```
-/
def expand : Nat → Ex → M Ex
  | 0, _ => throw .fuel
  | n + 1, e => expandNode n (expand n) e

/-- Expand a whole program. -/
def desugar (fuel : Nat) (e : Ex) (fixed : Bool := false) : Except Err Ex :=
  (expand fuel e).run' { fixed }

end JuliaLean.JuliaLowering.desugar
