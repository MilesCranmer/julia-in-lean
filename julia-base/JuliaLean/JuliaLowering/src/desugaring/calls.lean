/-!
Model of the calls with keyword arguments and of `ccall` in `JuliaLowering/src/desugaring.jl` at
66a914b83c971861d1ff169732955a965a517586: in which order the arguments run, and which values the
callee gets.

An argument is an expression `E` over integer variables, which can log a number and assign to a
variable. The lowering first replaces some arguments by temporaries. Here a temporary is a literal
with the value of the argument. The other arguments are read when the call runs.

Left out: splatted positional arguments, a function expression with effects, `a.x` and `x` as short
forms of a keyword, exceptions, and the check for `isempty` when all keywords are splats. In the
latter case the callee gets no keywords on both branches.
-/

namespace JuliaLean.JuliaLowering.calls

abbrev Name := Nat

/-- `set x e` is the assignment `(x = e)`, and `log n e` is a call `lg(n, e)`, which logs `n` and
returns the value of `e`. -/
inductive E where
  | lit (v : Int) | var (x : Name) | set (x : Name) (e : E) | log (n : Int) (e : E)
  deriving DecidableEq, Repr, Inhabited

structure S where
  env : Name → Int
  log : List Int := []

def S.set (s : S) (x : Name) (v : Int) : S := { s with env := fun y => if y = x then v else s.env y }

/-- Evaluate an expression. -/
def ev : E → S → Int × S
  | .lit v, s => (v, s)
  | .var x, s => (s.env x, s)
  | .set x e, s => let (v, s) := ev e s; (v, s.set x v)
  | .log n e, s => let (v, s) := ev e s; (v, { s with log := s.log ++ [n] })

abbrev NT := List (Name × Int)

/-- Evaluate named values from left to right. -/
def evKvs : List (Name × E) → S → NT × S
  | [], s => ([], s)
  | (x, e) :: l, s =>
    let (v, s) := ev e s
    let (r, s) := evKvs l s
    ((x, v) :: r, s)

/-- A keyword argument: `x = e`, `:x => e`, or `lg(n, (; kvs...))...`. -/
inductive Kw where
  | kw (x : Name) (e : E) | pair (x : Name) (e : E) | splat (n : Int) (kvs : List (Name × E))
  deriving DecidableEq, Repr, Inhabited

/-- An argument before the `;`. -/
inductive Arg where
  | pos (e : E) | kw (x : Name) (e : E)
  deriving DecidableEq, Repr, Inhabited

/-- `f(args...; params...)` -/
structure Call where
  args : List Arg
  params : List Kw := []
  deriving DecidableEq, Repr, Inhabited

/-! ### Temporaries -/

/--
Julia source: JuliaLowering/src/desugaring.jl:58-64 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_effect_free(ex)
    k = head(ex)
    # TODO: metas
    is_identifier_like(ex) || k == :symbol ||
        k == :inert || k == :syntaxinert || k == :top ||
        k == :core || k == :value || k == :nothing
end
```
-/
def isEffectFree : E → Bool
  | .lit _ | .var _ => true
  | _ => false

/--
Julia source: JuliaLowering/src/desugaring.jl:634-648 @ 66a914b83c971861d1ff169732955a965a517586
```julia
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
def argToTemp (e : E) (s : S) : E × S :=
  if isEffectFree e then (e, s) else let (v, s) := ev e s; (.lit v, s)

/--
Julia source: JuliaLowering/src/desugaring.jl:656-667 @ 66a914b83c971861d1ff169732955a965a517586
```julia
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
def removeArgumentSideEffects : List Arg → S → List Arg × S
  | [], s => ([], s)
  | .pos e :: l, s =>
    let (e, s) := argToTemp e s
    let (l, s) := removeArgumentSideEffects l s
    (.pos e :: l, s)
  | .kw x e :: l, s =>
    let (e, s) := argToTemp e s
    let (l, s) := removeArgumentSideEffects l s
    (.kw x e :: l, s)

/-! ### Named tuples -/

/-- The code that makes the container of the keywords. `splat` is an argument of `merge`. -/
inductive NTE where
  | tuple (kvs : List (Name × E)) | splat (n : Int) (kvs : List (Name × E)) | merge (a b : NTE)
  deriving Repr, Inhabited

/-- `merge(a::NamedTuple, b::NamedTuple)` of `base/namedtuple.jl`: the names of `a`, then the new
names of `b`. The value of `b` wins. -/
def merge (a b : NT) : NT :=
  a.map (fun (k, v) => (k, (b.lookup k).getD v)) ++ b.filter (fun (k, _) => (a.lookup k).isNone)

def evNT : NTE → S → NT × S
  | .tuple kvs, s => evKvs kvs s
  | .splat n kvs, s => let (r, s) := evKvs kvs s; (r, { s with log := s.log ++ [n] })
  | .merge a b, s =>
    let (a, s) := evNT a s
    let (b, s) := evNT b s
    (merge a b, s)

/--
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
def mergeNamedTuple (old : Option NTE) (new : NTE) : NTE :=
  match old with
  | none => new
  | some old => .merge old new

/-- The loop of `expand_named_tuple` over `kws`, with `current_nt`, and `names` with `values`. -/
def namedTupleLoop : Option NTE → List (Name × E) → List Kw → NTE
  | cur, names, [] =>
    if names ≠ [] ∨ cur.isNone then mergeNamedTuple cur (.tuple names) else cur.getD (.tuple [])
  | cur, names, .kw x e :: l => namedTupleLoop cur (names ++ [(x, e)]) l
  | cur, names, .pair x e :: l => append cur names (.tuple [(x, e)]) l
  | cur, names, .splat n kvs :: l =>
    append (if cur.isNone ∧ names = [] then some (.tuple []) else cur) names (.splat n kvs) l
where
  append (cur : Option NTE) (names : List (Name × E)) (appended : NTE) (l : List Kw) : NTE :=
    let cur := if names ≠ [] then some (mergeNamedTuple cur (.tuple names)) else cur
    namedTupleLoop (some (mergeNamedTuple cur appended)) [] l

/--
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
def expandNamedTuple (kws : List Kw) : NTE := namedTupleLoop none [] kws

/-- The names that lowering knows. It rejects a call that repeats one of them. -/
def staticNames (kws : List Kw) : List Name :=
  kws.filterMap fun | .kw x _ => some x | _ => none

/-! ### Calls with keywords -/

/--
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
def removeKwArgs (args : List Arg) : List Kw × List E :=
  (args.filterMap fun | .kw x e => some (.kw x e) | _ => none,
   args.filterMap fun | .pos e => some e | _ => none)

/-- Read or run the arguments of the final call. -/
def evList : List E → S → List Int × S
  | [], s => ([], s)
  | e :: l, s =>
    let (v, s) := ev e s
    let (r, s) := evList l s
    (v :: r, s)

/--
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
def expandKwCall (c : Call) (s : S) : (NT × List Int) × S :=
  let (args, s) := removeArgumentSideEffects c.args s
  let (kws, pos) := removeKwArgs args
  let (nt, s) := evNT (expandNamedTuple (kws ++ c.params)) s
  let (vs, s) := evList pos s
  ((nt, vs), s)

/--
Julia source: JuliaLowering/src/desugaring.jl:2002-2034 @ 66a914b83c971861d1ff169732955a965a517586
```julia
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
def expandCall (c : Call) (s : S) : (NT × List Int) × S :=
  let (kws, pos) := removeKwArgs c.args
  if kws ++ c.params ≠ [] then expandKwCall c s
  else
    let (vs, s) := evList pos s
    (([], vs), s)

/-- Lowering accepts the call, and each splatted named tuple has different names. -/
def Call.wf (c : Call) : Prop :=
  (staticNames ((removeKwArgs c.args).1 ++ c.params)).Nodup ∧
    ∀ k ∈ c.params, ∀ n kvs, k = .splat n kvs → (kvs.map (·.1)).Nodup

/-! ### `ccall` -/

/-- An argument of `ccall`: whether its type is `Any`, and the expression. -/
abbrev CArg := Bool × E

/-- The temporaries for `cconvert(T, arg)`. An argument of type `Any` stays in the call. -/
def ccallTemps : List CArg → S → List E × S
  | [], s => ([], s)
  | (isAny, e) :: l, s =>
    let (e, s) := if isAny then (e, s) else let (v, s) := ev e s; (.lit v, s)
    let (l, s) := ccallTemps l s
    (e :: l, s)

/--
Julia source: JuliaLowering/src/desugaring.jl:1885-1944 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    gc_roots = SyntaxList()
    unsafe_args  = SyntaxList()
    for (i,arg) in enumerate(args)
        if i > length(expanded_types)
            raw_argt = expanded_types[end]
            push!(expanded_types, raw_argt)
            argt = types_for_conv[end]
        else
            raw_argt = expanded_types[i]
            argt = types_for_conv[i]
        end
        exarg = expand_forms_2(ctx, arg)
        if is_core_Any(raw_argt)
            push!(unsafe_args, exarg)
        else
            cconverted_arg = emit_assign_tmp(sctx,
                @ast ctx argt [:call
                    "cconvert"::top
                    argt
                    exarg
                ]
            )
            push!(gc_roots, cconverted_arg)
            push!(unsafe_args,
                @ast ctx argt [:call
                    "unsafe_convert"::top
                    argt
                    cconverted_arg
                ]
            )
        end
    end
    @ast ctx ex [:block
        sctx.stmts...
        [:foreigncall
            expand_csymbol(ctx, cfunc_name)
            [:static_eval(;meta=name_hint("ccall return type"))
                expand_forms_2(ctx, return_type)
            ]
            [:static_eval(;meta=name_hint("ccall argument type"))
                [:call
                    "svec"::core
                    expanded_types...
                ]
            ]
            (cconv !== nothing && head(cconv) === :cconv ? cconv[2].value :
                isnothing(vararg_type) ? 0 :
                length(arg_types))::value
            if isnothing(cconv)
                "ccall"::symbol
            elseif head(cconv) === :cconv
                @ast ctx cconv [:inert cconv[1]]
            else
                cconv=>:symbol
            end
            unsafe_args...
            gc_roots... # GC roots
        ]
    ]
end
```
-/
def expandCcall (args : List CArg) (s : S) : List Int × S :=
  let (unsafeArgs, s) := ccallTemps args s
  evList unsafeArgs s

/-! ### The rules -/

/-- Give `x` the value `v`. A new name goes to the end. -/
def put (nt : NT) (p : Name × Int) : NT :=
  if (nt.lookup p.1).isSome then nt.map fun (k, v) => (k, if k = p.1 then p.2 else v) else nt ++ [p]

/-- The arguments before the `;`, from left to right. -/
def Rules.args : List Arg → S → (List (Name × Int) × List Int) × S
  | [], s => (([], []), s)
  | .pos e :: l, s =>
    let (v, s) := ev e s
    let ((ks, vs), s) := Rules.args l s
    ((ks, v :: vs), s)
  | .kw x e :: l, s =>
    let (v, s) := ev e s
    let ((ks, vs), s) := Rules.args l s
    (((x, v) :: ks, vs), s)

/-- The keywords after the `;`, from left to right. -/
def Rules.params : List Kw → S → NT × S
  | [], s => ([], s)
  | .kw x e :: l, s | .pair x e :: l, s =>
    let (v, s) := ev e s
    let (r, s) := Rules.params l s
    ((x, v) :: r, s)
  | .splat n kvs :: l, s =>
    let (a, s) := evKvs kvs s
    let (r, s) := Rules.params l { s with log := s.log ++ [n] }
    (a ++ r, s)

/-- Evaluate all arguments from left to right. A later keyword replaces an earlier one. -/
def Rules.call (c : Call) (s : S) : (NT × List Int) × S :=
  let ((ks, vs), s) := Rules.args c.args s
  let (r, s) := Rules.params c.params s
  (((ks ++ r).foldl put [], vs), s)

end JuliaLean.JuliaLowering.calls
