/-!
Model of the function definitions of `JuliaLowering/src/desugaring.jl` at
66a914b83c971861d1ff169732955a965a517586: the methods that one definition with optional positional
arguments and keyword arguments becomes, and what calls of these methods do.

A definition `Def` is what `expand_function_def` gets after it normalized the arguments: names,
declared types, default values, a vararg, keywords, a slurp `kw...`, and type variables with an
upper bound. `desugar` returns the methods. `call` runs a call: it finds the method for the
arguments, gives the static parameters their values, and evaluates the body.

Names are numbers. 0 to 7 are the global types of `tyNames`; a program can use one of these
numbers as the name of an argument, which then shadows the type. Values know their type.

Left out: lower bounds, assignments in default values, defaults that use the vararg or contain a
splat, destructured arguments, `return` types, generated functions, metadata, closures (`mtable`
is a global function), and types other than those of `Ty`. `matchSig` gives each type variable one
type of `CTy`. Julia can also choose a `Union`, for a type variable that is the type of two arguments
and that the vararg or a bound uses in `Vector{T}`.
-/

namespace JuliaLean.JuliaLowering.functions

/-- Names of variables and of global types. See `tyNames` for the numbers below 8. -/
abbrev Name := Nat

def tInt : Name := 0
def tFloat : Name := 1
def tString : Name := 2
def tNothing : Name := 3
def tAny : Name := 4
def tDataType : Name := 5
def tInteger : Name := 6
def tReal : Name := 7
def tyNames : List String :=
  ["Int", "Float64", "String", "Nothing", "Any", "DataType", "Integer", "Real"]

/-- A closed type: a global type, or `Vector` of one. -/
inductive CTy where
  | atom (n : Name) | vec (n : Name)
  deriving DecidableEq, Repr, Inhabited

/-- A type that is written in a signature. `orNothing t` is `Union{t, Nothing}`. -/
inductive Ty where
  | any | nm (x : Name) | vec (t : Ty) | orNothing (t : Ty)
  deriving DecidableEq, Repr, Inhabited

/-- Run-time values. `flt n` is `n + 0.5`, `vec n` is an empty `Vector` of a concrete type, and `type t`
is a type used as a value. -/
inductive V where
  | int (n : Int) | flt (n : Int) | str (n : Nat) | nothing | vec (elt : Name) | type (t : CTy)
  deriving DecidableEq, Repr, Inhabited

def V.typeof : V → CTy
  | int _ => .atom tInt
  | flt _ => .atom tFloat
  | str _ => .atom tString
  | nothing => .atom tNothing
  | vec e => .vec e
  | type _ => .atom tDataType

/-- Default values. `call n es` is a call `lg(n, es...)`: it logs `n` and returns its last argument,
or `n` without one. `undefKw x` is `throw(UndefKeywordError(:x))`. -/
inductive E where
  | lit (v : V) | var (x : Name) | call (n : Int) (es : List E) | undefKw (x : Name)
  deriving Repr, Inhabited

inductive Err where
  | undefVar (x : Name) | undefKw (x : Name) | method | type
  deriving DecidableEq, Repr, Inhabited

/-- Local variables, newest first. `none` is a variable that is declared but has no value. -/
abbrev Env := List (Name × Option V)
abbrev NT := List (Name × V)
abbrev M (α : Type) := ExceptT Err (StateM (List Int)) α

/-! ### Names in expressions -/

/-- `contains_identifier` for types and default values.

Julia source: JuliaLowering/src/desugaring.jl:32-53 @ 66a914b83c971861d1ff169732955a965a517586
```julia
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
def Ty.mentions (x : Name) : Ty → Bool
  | .any => false
  | .nm y => x == y
  | .vec t | .orNothing t => t.mentions x

mutual
@[inherit_doc Ty.mentions]
def E.mentions (x : Name) : E → Bool
  | .var y => x == y
  | .call _ es => E.mentionsL x es
  | _ => false
@[inherit_doc Ty.mentions]
def E.mentionsL (x : Name) : List E → Bool
  | [] => false
  | e :: es => e.mentions x || E.mentionsL x es
end

/-! ### Definitions and methods -/

/-- An argument `name::ty`. -/
structure Param where
  name : Name
  ty : Ty
  deriving Repr, Inhabited

/-- A type variable `name<:ub`. Without a bound, `ub` is `Any`. A bound that names another type variable
is `Vector{T}`, which fixes `T`. -/
structure TV where
  name : Name
  ub : Ty := .any
  deriving Repr, Inhabited

/-- `function f(req..., opt..., va...; kws..., rest...) where {sp...}`. A keyword without a default is
required. -/
structure Def where
  sp : List TV := []
  req : List Param := []
  opt : List (Param × E) := []
  va : Option Param := none
  kws : List (Param × Option E) := []
  rest : Bool := false
  deriving Repr, Inhabited

/-- The functions that methods belong to: `f`, `Core.kwcall(kws, f, ...)`, and the hidden body
function `#f#kw_body#`. -/
inductive Fn where
  | main | kwcall | body
  deriving DecidableEq, Repr, Inhabited

/-- One `kw_temp = if isdefined(kws, :name) ... else default end` of a `Core.kwcall` method. With
`check`, a value that the caller gave must be a `ty`. -/
structure KwArg where
  name : Name
  ty : Ty
  check : Bool
  dflt : E
  deriving Repr, Inhabited

/-- What the body of a method does. -/
inductive Impl where
  /-- The body that the user wrote. -/
  | user
  /-- `let a = e; ...; f(args...)`, with the keywords of the caller in a `Core.kwcall` method. -/
  | wrap (lets : List (Name × E)) (args : List E)
  /-- `let k = e; ...; body(kws..., pairs(NamedTuple()), f, args...)` -/
  | noKw (lets : List (Name × E)) (kws : List E) (args : List Name)
  /-- The full `Core.kwcall` method. With `ssa`, the values of the keywords go to SSA values, and
  the names of the keywords are locals without a value. -/
  | withKw (ssa : Bool) (kws : List KwArg) (rest : Bool) (args : List Name)
  deriving Repr, Inhabited

structure Method where
  fn : Fn
  sp : List TV
  ps : List Param
  va : Option Param
  impl : Impl
  deriving Repr, Inhabited

/-! ### Desugaring -/

/-- `select_used_typevars(uses, typevars)`, with `uses x` for "`x` is in one of the uses". The source
follows the bounds with a worklist. A bound can only name an earlier type variable, so one pass from
the last to the first gives the same set.

Julia source: JuliaLowering/src/desugaring.jl:2411-2450 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Select static parameters which are used in function arguments `arg_types`, or
# transitively used.
#
# The transitive usage check probably doesn't guarantee that the types are
# inferable during dispatch as they may only be part of the bounds of another
# type. Thus we might get false positives here but we shouldn't get false
# negatives.
function select_used_typevars(uses::Vector{SyntaxTree}, typevars::Vector{SyntaxTree})
    used = BitVector(undef, length(typevars))
    for (i, tv) in enumerate(typevars)
        @jl_assert head(tv) === :_typevar tv
        for u in uses
            contains_identifier(u, tv[1]) && (used[i] = true)
        end
    end
    # now find transitive uses
    todo = findall(used)
    while !isempty(todo)
        tv_i = pop!(todo)
        tv = typevars[tv_i]
        # for each typevar `prev` before tv, if our bounds reference `prev` (and
        # `prev` is not already used), add it to used and todo
        for prev_i in 1:tv_i-1
            used[prev_i] && continue
            prevname = typevars[prev_i][1]
            if contains_identifier(tv[2], prevname) ||
                    contains_identifier(tv[3], prevname)
                used[prev_i] = true
                push!(todo, prev_i)
            end
        end
    end
    return used
end

used_typevars(uses::Vector{SyntaxTree}, tvs::Vector{SyntaxTree}) =
    tvs[select_used_typevars(uses, tvs)]

unused_typevars(uses::Vector{SyntaxTree}, tvs::Vector{SyntaxTree}) =
    tvs[map(!, select_used_typevars(uses, tvs))]
```
-/
def usedTypevars (uses : Name → Bool) (tvs : List TV) : List TV :=
  tvs.foldr (fun tv used =>
    if uses tv.name || used.any (·.ub.mentions tv.name) then tv :: used else used) []

/-- `sp_known_by[sp]`: the 1-based position of the last optional argument whose type names `x`,
or 0. -/
def knownBy (opt : List (Param × E)) (x : Name) : Nat :=
  opt.zipIdx.foldl (fun k (o, i) => if o.1.ty.mentions x then i + 1 else k) 0

/-- `deps[i]` for the optional argument with the default `e`. -/
def depOf (sp : List TV) (opt : List (Param × E)) (e : E) : Nat :=
  sp.foldl (fun d tv => if e.mentions tv.name then max d (knownBy opt tv.name) else d) 0

/-- The wrapper that gets the required arguments and the first `i` optional ones. -/
def wrapper (fn : Fn) (sp : List TV) (req : List Param) (opt : List (Param × E)) (i : Nat) : Method :=
  let passed := req ++ (opt.take i).map (·.1)
  let names := passed.map (E.var ·.name)
  let todo := opt.drop i
  let impl :=
    if (todo.drop 1).all fun o => depOf sp opt o.2 ≤ i then
      .wrap (todo.dropLast.map fun o => (o.1.name, o.2))
        (names ++ todo.dropLast.map (E.var ·.1.name) ++ (todo.getLast?.map (·.2)).toList)
    else .wrap [] (names ++ (todo.head?.map (·.2)).toList)
  { fn, sp := usedTypevars (fun x => passed.any (·.ty.mentions x)) sp, ps := passed, va := none, impl }

/-- `method_def_expr`, with `optional_positional_defs` for the optional arguments.

Julia source: JuliaLowering/src/desugaring.jl:2538-2562 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Produce all `method` exprs for the given `argl`
# - one wrapper per optional positional arg
# - one containing the body
# - possibly one generated method
function method_def_expr(ctx, src, mtable, sparams, argl, body,
                         rett=@ast(ctx, src, "Any"::core))
    @jl_assert length(argl) > 0 src
    @jl_assert head(argl[end]) !== :parameters src argl[end]
    if length(pos_opt_args(argl)) > 0
        return optional_positional_defs(
            ctx, src, mtable, sparams, argl, body, rett)
    elseif head(body) === :_generated_body
        return generated_method_defs(
            ctx, src, mtable, sparams, argl, body, rett)
    end
    # Needs to be done per method, not per function (may create ssavalues)
    arg_types = mapsyntax(a->expand_forms_2(ctx, a[2]), argl)
    @ast ctx src [:method mtable
        [:call "svec"::core arg_types...]
        [:lambda(body)
            [:block mapindex(argl, 1)...]
            [:block mapindex(sparams, 1)...]
            expand_forms_2(ctx, body)
            is_core_Any(rett) ? nothing : expand_forms_2(ctx, rett)]]
end
```

Julia source: JuliaLowering/src/desugaring.jl:2646-2716 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Semantically, we want each wrapper method's body to call the method with one
# additional default (on top of its args, `passed`) until we reach the body
# method with all args filled.  As an optimization, a wrapper can fill all
# remaining default values as long as we can rule out any of the additional
# default values depending on the values of non-`passed` arguments.
#
# flisp checks dependencies by searching each additional default for every
# subexpression of `arg::type` for every non-`passed` `arg` before it.  We only
# check that static params in `::type` are not referenced in later defaults, and
# use `(let (= arg default) body)` to handle references to `arg`. (flisp likely
# does this search to accomplish what we do with scope_nest)
function optional_positional_defs(ctx, src, mtable, sparams, argl, body, rett)
    opt = pos_opt_args(argl)
    opt_decls = mapindex(opt, 1)
    opt_names = mapindex(opt_decls, 1)
    opt_defaults = mapindex(opt, 2)

    # the final optarg (index into `opt`) that might reference `sp` in its type
    sp_known_by = zeros(Int, length(sparams))
    for sp_i in eachindex(sparams)
        for (i, arg) in Iterators.reverse(enumerate(opt_decls))
            if contains_identifier(arg[2], sparams[sp_i][1])
                sp_known_by[sp_i] = i
                break
            end
        end
    end
    # `deps[i] = j` is the largest `j<i` such that `opt_decls[j]` may affect the
    # value of `opt_defaults[i]`
    deps = zeros(Int, length(opt))
    for i in eachindex(opt)
        for sp_i in eachindex(sparams)
            if contains_identifier(opt_defaults[i], sparams[sp_i][1])
                deps[i] = max(deps[i], sp_known_by[sp_i])
            end
        end
    end
    req = pos_req_args(argl)
    passed = copy(req)
    prop_metas = getmeta(body, :method_metas, nothing)
    methods = SyntaxList()
    for i in eachindex(opt)
        @jl_assert i == length(passed)-length(req)+1 src
        wrapper_body = if all((<)(i), deps[i+1:end])
            # fill-all-defaults case.  note that the final default may be a
            # splat, and doesn't have further args referring to it by name, so
            # we put it directly in the call (see #50563 for some notes)
            scope_nest(
                ctx,
                make_assigns(ctx, opt_names[i:end-1], opt_defaults[i:end-1]),
                @ast ctx src [:call mapindex(passed, 1)...
                    opt_names[i:end-1]... opt_defaults[end]])
        else
            @ast ctx src [:block
                [:call mapindex(passed, 1)... opt_defaults[i]]]
        end
        wrapper_body = prepend_method_metas(ctx, src, wrapper_body, prop_metas)
        # this function and method_def_expr need sp bounds because of this
        push!(methods, method_def_expr(
            ctx, src, mtable, used_typevars(passed, sparams),
            passed, wrapper_body))
        push!(passed, opt_decls[i])
    end
    if length(opt) + length(req) < length(argl)
        # positional vararg
        @jl_assert length(passed) == length(opt) + length(req) == length(argl) - 1 src
        push!(passed, argl[end])
    end
    push!(methods, method_def_expr(ctx, src, mtable, sparams, passed, body, rett))
    @ast ctx src [:block methods...]
end
```
-/
def positionalDefs (fn : Fn) (sp : List TV) (req : List Param) (opt : List (Param × E))
    (va : Option Param) (impl : Impl) : List Method :=
  (List.range opt.length).map (wrapper fn sp req opt) ++
    [{ fn, sp, ps := req ++ opt.map (·.1), va, impl }]

/-- `expand_function_def` and `keywords_method_def_expr`. Every keyword without a default gets
`throw(UndefKeywordError(...))` as its default in `expand_kw_args`.

Julia source: JuliaLowering/src/desugaring.jl:2718-2747 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function expand_kw_args(ctx, kws)
    kargl, restkw = @stm kws begin
        [:parameters xs... [:... va]] -> (xs, va)
        [:parameters xs...] -> (xs, nothing)
    end
    kw_decls = SyntaxList()
    kw_syms = SyntaxList()
    kw_defaults = SyntaxList()
    for raw_a in kargl
        a = expand_function_arg(ctx, raw_a, false)
        @stm a begin
            [:kw [:(::) n t] v] -> begin
                push!(kw_decls, a[1])
                push!(kw_defaults, v)
            end
            [:(::) n t] -> begin
                push!(kw_decls, a)
                push!(kw_defaults, @ast ctx a [:call "throw"::core
                    [:call "UndefKeywordError"::core a[1]=>:symbol]])
            end
        end
    end
    kw_names = mapindex(kw_decls, 1)
    kw_syms = mapsyntax(x->@mknode(x; head=:symbol), kw_names)
    restkw_list = isnothing(restkw) ? SyntaxList() :
        SyntaxList(@ast ctx restkw [:(::)
            restkw [:call "pairs"::top "NamedTuple"::core]])

    return (kw_decls, kw_names, kw_syms, kw_defaults, restkw_list)
end
```

Julia source: JuliaLowering/src/desugaring.jl:2757-2911 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function keywords_method_def_expr(ctx, src, mtable, sparams, argl, body, rett, overlay)
    kws = argl[end]
    pargl = argl[1:end-1]
    @jl_assert head(kws) === :parameters src
    pos_decls = mapsyntax(a->head(a)===:kw ? a[1] : a, pargl)
    # Mark the wrapper, not the body method, as the "self" arg to @__FUNCTION__.
    # TODO: We could probably unify this with is_kwcall_self with a generic
    # "closure not on first arg" flag if we're willing to pass the closure to
    # the body method through this arg instead of the first.
    pos_decls[1] = let p = pos_decls[1]
        @ast ctx p [:(::) setmeta(p[1], :thisfunction_original, true) p[2]]
    end

    # Positional names and splatted vararg so we can `(call f forward_pargl...)`
    forward_pargl = let l = mapindex(pos_decls, 1)
        pos_va = @stm argl[end-1] begin
            [:kw [:(::) _... t] _...] -> is_vararg_type_expr(t)
            [:(::) _... t] -> is_vararg_type_expr(t)
            _ -> false
        end
        pos_va && (l[end] = @ast ctx l[end] [:... l[end]])
        l
    end
    (kw_decls, kw_names, kw_syms, kw_defaults, restkw) = expand_kw_args(ctx, kws)
    ordered_defaults = any(val->contains_identifier(val, kw_names), kw_defaults)
    pos_sparams = used_typevars(pargl, sparams)
    prop_metas = getmeta(body, :method_metas, nothing)

    m1_name = let n = head(mtable) !== :identifier ? "_" : syntax_name(mtable),
        mangled = string("#", n, "#kw_body#", module_unique_name(ctx.layer.mod))
        # probably not desirable, but fixes eval-into-closed-module
        m1_sc = escape_layer(mtable.context, true)
        @mknode(newsym(ctx, mtable, mangled);
                context=SyntaxContext(
                    m1_sc.layer, m1_sc.unexpanded, m1_sc.edition, true))
    end
    # (1) Body method.  This contains the actual function body, and requires
    # every possible default to be filled.  `rett` is only passed here since it
    # can reference any argument.
    mdefs1 = let arg1 = @ast ctx m1_name [:(::) m1_name [:function_type m1_name]]
        nkw = @ast ctx kws [:meta "nkw"::symbol numchildren(kws)::value]
        method_def_expr(
            ctx, src, m1_name, sparams,
            SyntaxList(arg1, kw_decls..., restkw..., pos_decls...),
            prepend_function_body(ctx, body, nkw), rett)
    end
    # (2) nokw methods (one per optarg).  Lowering wouldn't know to call
    # Core.kwcall given no kws in a call, so this method initializes kw defaults
    # and calls the body method.
    mdefs2 = let rkw = isempty(restkw) ? nothing :
            @ast ctx restkw[1] [:call
                "pairs"::top [:call "NamedTuple"::core]]
        body2 = if !ordered_defaults
            @ast ctx src [:call m1_name kw_defaults... rkw forward_pargl...]
        else
            scope_nest(ctx, make_assigns(ctx, kw_names, kw_defaults),
                @ast ctx src [:call m1_name kw_names... rkw forward_pargl...])
        end
        nokw_body = prepend_method_metas(
            ctx, src, @ast(ctx, src, [:block [:return body2]]), prop_metas)
        method_def_expr(
            ctx, src, mtable, pos_sparams, pargl, nokw_body)
    end
    # (3) Core.kwcall(arg2::NamedTuple, pargl...) methods (one per optarg).
    # - for each kwarg:
    #   - kw_temp = if kwname in arg2, extract and typecheck it, else use default
    # - collect excess kws (caller-provided fields in arg2 minus `kw_names`)
    # - call body method using all kw_temps
    # sig: (kwcall_self::typeof(Core.kwcall) kw_namedtuple pargl...)
    mdefs3 = let
        arg2_name = newsym(ctx, kws, "kws")
        # The type of `kws` includes the type of every keyword
        any(d->getmeta(d[1], :nospecialize, false), [kw_decls; restkw]) &&
            setmeta!(arg2_name, :nospecialize, true)
            # If kwargs don't depend on each other, and their defaults don't contain
            # assignments, then we can use ssavalues instead of slots
            use_ssa_kw_temps = !ordered_defaults &&
                !any(val->contains_unquoted(e->head(e) == :(=), val), kw_defaults)
        kw_temps = use_ssa_kw_temps ?
            mapsyntax(x->ssavar(ctx, x, syntax_name(x)), kw_names) : kw_names
        tempslot = newsym(ctx, kws, "#kwtmp#")
        keyword_only_spnames = mapindex(unused_typevars(pargl, sparams), 1)

        kw_assigns = SyntaxList()
        for (tmp, sym, decl, default) in zip(kw_temps, kw_syms, kw_decls, kw_defaults)
            get_kw = @ast ctx decl [:call "getfield"::core arg2_name sym]
            if !is_core_Any(decl[2]) &&
                    !contains_identifier(decl[2], keyword_only_spnames)
                # static parameters don't have values yet, so don't assert the
                # declared kw type here if it contains any static params.  bad
                # types will trigger a MethodError when calling body instead.
                get_kw = @ast ctx decl [:block
                    getkw_tmp := get_kw
                    [:if [:call "isa"::core getkw_tmp decl[2]]
                        (::nothing)
                        [:call "throw"::core
                            [:new "TypeError"::core
                                "keyword argument"::symbol
                                sym decl[2] getkw_tmp]]]
                    getkw_tmp]
            end
            push!(kw_assigns, @ast ctx decl [:(=) tmp [:block
                [:if [:call "isdefined"::core arg2_name sym]
                    [:(=) tempslot get_kw]
                    [:(=) tempslot default]]
                tempslot]])
        end

        # bundle and forward excess if there's a restkw, else throw kwerr
        handle_excess = if !isempty(restkw)
            # could be an ssavalue, but show(::Method) expects this...
            excess_kw = newsym(
                ctx, restkw[1][1], string(syntax_name(restkw[1][1]), "..."))
            @ast ctx src [:(=)
                excess_kw
                [:call "pairs"::top
                   isempty(kw_names) ? arg2_name :
                   [:call "structdiff"::top arg2_name
                       [:curly "NamedTuple"::core [:tuple kw_syms...]]]]]
        else
            @ast ctx src [:if
                [:call "isempty"::top
                    [:call "diff_names"::top
                        [:call "keys"::top arg2_name]
                        [:tuple kw_syms...]]]
                (::nothing)
                [:call "kwerr"::top arg2_name forward_pargl...]]
        end
        final_call = @ast ctx kws [:call
            m1_name
            kw_temps...
            isempty(restkw) ? nothing : excess_kw
            forward_pargl...]
        kwcall_body = if use_ssa_kw_temps
            for n in kw_names
                # If not using slots for the keyword argument values, still
                # declare them for reflection purposes
                push!(kw_assigns, @ast ctx n [:local setmeta(n, :is_internal, true)])
            end
            @ast(ctx, src, [:block kw_assigns... handle_excess final_call])
        else
            scope_nest(ctx, kw_assigns,
                       @ast ctx src [:block handle_excess final_call])
        end
        kwcall_body = prepend_method_metas(ctx, src, kwcall_body, prop_metas)
        # Core.kwcall method has its own first argument.  Ensure closure
        # conversion knows not to put the closure there.
        let arg1_name = setmeta!(
            newsym(ctx, kws, "#kwcall_self#"; unused=length(pos_opt_args(pargl)) == 0),
            :is_kwcall_self, true)
            arg1 = @ast ctx src [:(::) arg1_name
                [:call "typeof"::core "kwcall"::core]
            ]
            arg2 = @ast ctx arg2_name [:(::) arg2_name "NamedTuple"::core]
            method_def_expr(
```
-/
def desugar (d : Def) : List Method :=
  if d.kws.isEmpty && !d.rest then positionalDefs .main d.sp d.req d.opt d.va .user else
  let kwDefaults := d.kws.map fun (p, e) => (p.name, e.getD (.undefKw p.name))
  let kwNames := kwDefaults.map (·.1)
  let ordered := kwDefaults.any fun (_, e) => kwNames.any fun x => e.mentions x
  let inPargl (x : Name) : Bool :=
    d.req.any (·.ty.mentions x) || d.opt.any (fun o => o.1.ty.mentions x || o.2.mentions x)
      || d.va.any (·.ty.mentions x)
  let posSparams := usedTypevars inPargl d.sp
  let kwOnly := (d.sp.map (·.name)).filter fun x => !(posSparams.map (·.name)).contains x
  let pos := d.req ++ d.opt.map (·.1)
  let posNames := pos.map (·.name)
  { fn := .body, sp := d.sp, ps := d.kws.map (·.1) ++ pos, va := d.va, impl := .user } ::
    positionalDefs .main posSparams d.req d.opt d.va
      (if ordered then .noKw kwDefaults (kwNames.map .var) posNames
       else .noKw [] (kwDefaults.map (·.2)) posNames) ++
    positionalDefs .kwcall posSparams d.req d.opt d.va
      (.withKw (!ordered)
        (d.kws.map fun (p, e) =>
          { name := p.name, ty := p.ty, dflt := e.getD (.undefKw p.name)
            check := !(p.ty matches .any) && !kwOnly.any p.ty.mentions })
        d.rest posNames)

/-! ### Running a call -/

/-- `a <: b` for global types. -/
def atomSub (a b : Name) : Bool :=
  a == b || b == tAny || ((b == tInteger || b == tReal) && a == tInt)
    || (b == tReal && (a == tFloat || a == tInteger))

/-- What `c <: t` says about the type variables `sp`: the value that each one must have, or `none`
if it cannot hold. -/
def constraints (sp : List Name) : Ty → CTy → Option (List (Name × CTy))
  | .any, _ => some []
  | .nm x, c =>
    if sp.contains x then some [(x, c)]
    else match c with
      | .atom a => if atomSub a x then some [] else none
      | .vec _ => if x == tAny then some [] else none
  | .vec t, .vec a => match t with
    | .any => if a == tAny then some [] else none
    | .nm x => if sp.contains x then some [(x, .atom a)] else if a == x then some [] else none
    | _ => none
  | .vec _, .atom _ => none
  | .orNothing t, c => if c = .atom tNothing then some [] else constraints sp t c

/-- The constraints of an argument list. -/
def argConstraints (sp : List Name) : List (Ty × V) → Option (List (Name × CTy))
  | [] => some []
  | (t, v) :: l => do return (← constraints sp t v.typeof) ++ (← argConstraints sp l)

/-- Add the constraints that come from the bounds, from the last type variable to the first. -/
def boundConstraints (sp : List Name) : List TV → List (Name × CTy) → Option (List (Name × CTy))
  | [], cs => some cs
  | tv :: tvs, cs => do
    let cs ← boundConstraints sp tvs cs
    match cs.lookup tv.name with
    | none => some cs
    | some c => return cs ++ (← constraints sp tv.ub c)

/-- The values of the static parameters when the arguments match the signature. All types of values
are concrete, so a type variable can have only one value. -/
def matchSig (sp : List TV) (args : List (Ty × V)) : Option (List (Name × CTy)) := do
  let names := sp.map (·.name)
  let cs ← boundConstraints names sp (← argConstraints names args)
  if cs.all fun (x, c) => cs.lookup x == some c then some cs else none

/-- Read a variable: a local, a static parameter or a global. -/
def lookup (g : NT) (env : Env) (x : Name) : M V :=
  match env.lookup x with
  | some (some v) => return v
  | some none => throw (.undefVar x)
  | none => match g.lookup x with
    | some v => return v
    | none => throw (.undefVar x)

mutual
def eval (g : NT) (env : Env) : E → M V
  | .lit v => return v
  | .var x => lookup g env x
  | .undefKw x => throw (.undefKw x)
  | .call n es => do
    let vs ← evalL g env es
    modifyGet fun log => ((), n :: log)
    return vs.getLastD (.int n)
def evalL (g : NT) (env : Env) : List E → M (List V)
  | [] => return []
  | e :: es => do
    let v ← eval g env e
    return v :: (← evalL g env es)
end

/-- `let x = e; let ...`. Each default sees the variables before it. -/
def evalLets (g : NT) : Env → List (Name × E) → M Env
  | env, [] => return env
  | env, (x, e) :: l => do
    let v ← eval g env e
    evalLets g ((x, some v) :: env) l

/-- Evaluate a type that is used as a value: `isa(tmp, decl[2])` runs in the scope of the method. A
name that has a value which is not a type gives a `TypeError`. -/
def resolveTy (g : NT) (env : Env) : Ty → M Ty
  | .any => return .any
  | .nm x => do
    match ← lookup g env x with
    | .type (.atom n) => return .nm n
    | .type (.vec n) => return .vec (.nm n)
    | _ => throw .type
  | .vec t => return .vec (← resolveTy g env t)
  | .orNothing t => return .orNothing (← resolveTy g env t)

def isa (v : V) (t : Ty) : Bool := (constraints [] t v.typeof).isSome

/-- The global types. -/
def baseGlobals : NT := (List.range tyNames.length).map fun n => (n, .type (.atom n))

/-- What the body of the user returns: its arguments (keywords first), the vararg, the keywords in the
slurp, and the static parameters. -/
structure Out where
  args : List V
  va : List V
  rest : NT
  sp : List (Option CTy)
  deriving DecidableEq, Repr, Inhabited

/-- The value of one keyword in a `Core.kwcall` method: the one that the caller gave, or the default. -/
def kwValue (g : NT) (nt : NT) (env : Env) (k : KwArg) : M V :=
  match nt.lookup k.name with
  | some v => do
    if k.check then
      let t ← resolveTy g env k.ty
      if !isa v t then throw .type
    return v
  | none => eval g env k.dflt

/-- The keywords of a `Core.kwcall` method, from left to right. -/
def evalKws (g : NT) (ssa : Bool) (nt : NT) : Env → List KwArg → M (List V × Env)
  | env, [] => return ([], env)
  | env, k :: ks => do
    let v ← kwValue g nt env k
    let (vs, env) ← evalKws g ssa nt (if ssa then env else (k.name, some v) :: env) ks
    return (v :: vs, env)

/-- The method and the values of its static parameters, if it is for this function and these
arguments. -/
def applies (fn : Fn) (args : List V) (m : Method) : Option (Method × List (Name × CTy)) :=
  let n := m.ps.length
  if m.fn == fn && (args.length == n || (m.va.isSome && args.length ≥ n)) then
    (matchSig m.sp ((m.ps.map (·.ty)).zip args ++
      (args.drop n).map (((m.va.map (·.ty)).getD .any, ·)))).map ((m, ·))
  else none

/-- The local variables at the start of a method: the arguments and the static parameters. -/
def methodEnv (m : Method) (cs : List (Name × CTy)) (args : List V) : Env :=
  (m.ps.map (·.name)).zip (args.map some)
    ++ m.sp.map fun tv => (tv.name, (cs.lookup tv.name).map .type)

/-- Call a function with the keywords `nt` (the slurp for the body function) and the arguments
`args`. `fuel` bounds how many methods call each other. -/
def callFn (ms : List Method) (g : NT) : Nat → Fn → NT → List V → M Out
  | 0, _, _, _ => throw .method
  | fuel + 1, fn, nt, args => do
    let some (m, cs) := ms.findSome? (applies fn args) | throw .method
    let env := methodEnv m cs args
    let va := args.drop m.ps.length
    match m.impl with
    | .user =>
      return { args := args.take m.ps.length, va, rest := nt, sp := m.sp.map (cs.lookup ·.name) }
    | .wrap lets es => do
      let env ← evalLets g env lets
      callFn ms g fuel fn nt (← evalL g env es)
    | .noKw lets kws pos => do
      let env ← evalLets g env lets
      let kws ← evalL g env kws
      let pos ← evalL g env (pos.map .var)
      callFn ms g fuel .body [] (kws ++ pos ++ va)
    | .withKw ssa kws hasRest pos => do
      let env := if ssa then kws.map (fun k => (k.name, none)) ++ env else env
      let (vs, env) ← evalKws g ssa nt env kws
      let excess := nt.filter fun p => !kws.any (·.name == p.1)
      if !hasRest && !excess.isEmpty then throw .method
      let pos ← evalL g env (pos.map .var)
      callFn ms g fuel .body excess (vs ++ pos ++ va)

/-- `f(args...; nt...)`. Without keywords, the call goes to `f` itself (`expand_kw_call`). -/
def call (d : Def) (g : NT) (nt : NT) (args : List V) : Except Err Out × List Int :=
  let r := callFn (desugar d) (g ++ baseGlobals) (2 * d.opt.length + 3)
    (if nt.isEmpty then .main else .kwcall) nt args
  let (o, log) := r.run []
  (o, log.reverse)

end JuliaLean.JuliaLowering.functions
