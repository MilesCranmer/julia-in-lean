# Differential test of the Lean models of src/subtype.c and src/jltypes.c (JuliaLean/src/subtype_c
# and jltypes_c) against the pinned Julia (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/subtype.jl --cases 50000 --seed 1 [--corpus 1] [--depth 3]
#         [--signatures 0.7]
#
# The generator builds random types, heavy on edge cases: Vararg with free and fixed lengths,
# nested UnionAlls with dependent bounds, diagonal variables, Type{T}, Type{Union{}}, TypeEgal,
# kinds, Unions, and tuples inside invariant parameters. Each case takes two related or
# independent types and one operation. `--corpus 1` also runs Julia's own test/subtype.jl and
# test/specificity.jl, records every pair of types they compare, and draws half of the cases from
# those pairs. Prints `AGREE k/n`.
#
# Three kinds of answers depend on object identity, which the model does not have. They count as
# agreement and are also counted on their own:
#   TYPECACHE: the type cache returned an older type whose parameter is `==` to the requested one
#     but not egal, e.g. `Vector{Core.TypeofBottom}` for `Vector{Type{Union{}}}` (`adoptCached`
#     in CompilerDiff.lean).
#   COPIES: `ty.obv` found egal parts that are different objects, so C's pointer check failed and
#     it answered "unknown" where the model answers "true".
#   SWITCH: `switch_union_tuple` joins the tuples `A where S<:B` and `C where S1<:B`. It uses one
#     variable for both only if the bounds `B` are the same object. When Julia's result has two
#     such variables with egal bounds that are different objects, the case runs again, and the
#     model must agree with Julia's result after S replaces S1 (`merge_copies`).
#
# NOLAYOUT cases are not agreement: the model reached a concrete type that is in neither the
# arguments nor the result, so its layout was not recorded, and it gave no answer.
#
# Operations: `ty.sub` (`<:`), `ty.eq` (`==`), `ty.isect` (`typeintersect`), `ty.empty`
# (jl_has_empty_intersection), `ty.msp` (jl_type_morespecific), `ty.isa`, `ty.egal` (`===`),
# `ty.uneq` (jl_obviously_unequal), `ty.obv` (jl_obvious_subtype), `ty.free`
# (has_free_typevars), `ty.has` (has_typevar), `ty.union` (`Union{a,b}`), `ty.where`
# (`UnionAll(v, b)`), `ty.inst` (`a{b}`).
#
# Runs (2026-12-24, compilerdiff at the fde6b21 model, pinned Julia fde6b21ac58):
#   --corpus 1, seeds 1, 2, 3, 100000 cases each: AGREE 100000/100000 each
#     (TYPECACHE 34, 47, 32; COPIES 51, 51, 54)
#   --depth 4, seeds 21, 22, 60000 cases each: AGREE 60000/60000 and 59999/59999
#     (TYPECACHE 22, 14; COPIES 27, 28; NOLAYOUT 0, 1, not answered)
#
# Runs, 2026-12-26, compilerdiff at the 66a914b model, Julia 1.15.0-DEV.1496 66a914b83c:
#   --corpus 1, seeds 1, 2, 3, 100000 cases each: AGREE 100000/100000 each
#     (TYPECACHE 41, 37, 41; COPIES 36, 55, 53; SWITCH 0, 0, 0)
#   --depth 4, seed 21, 60000 cases: AGREE 60000/60000 (TYPECACHE 22, COPIES 33)
#
# `--signatures 0.7` makes this share of the pairs from tuples whose elements share variables, like
# the signatures of methods.
#
# Runs, 2026-12-26, same Julia, after the loops of subtype_c got their bounds from ranges and
# `inst_type_w_` got the case of a variable that becomes `Union{}`:
#   --signatures 0.7, seeds 81, 82, 83, 60000 cases each: AGREE 59999/59999, 60000/60000,
#     60000/60000 (NOLAYOUT 1, 0, 0, not answered)
#   --corpus 1 --signatures 0.4, seed 74, 60000 cases: AGREE 60000/60000
#   seed 71, 50000 cases: AGREE 49999/49999 (NOLAYOUT 1, not answered)

include(joinpath(@__DIR__, "common.jl"))
using .LatticeSer
using Random

function parse_args(args)
    opts = Dict("cases" => "2000", "seed" => "1", "exe" => joinpath(@__DIR__, "..", "..",
                ".lake", "build", "bin", "compilerdiff"), "show" => "20", "corpus" => "0", "depth" => "3",
                "signatures" => "0")
    i = 1
    while i <= length(args)
        startswith(args[i], "--") || error("unexpected argument $(args[i])")
        opts[args[i][3:end]] = args[i+1]
        i += 2
    end
    return opts
end

abstract type A1{T,N} end
struct B1{T,N,R} <: A1{T,N} end
struct Q2{T,S} end
struct RealBox{T<:Real} end
struct Dep{T,S<:Ref{T}} end
struct TupBox{T<:Tuple} end

# A serializer that already has the concrete types that the models build from a lower bound `Union{}`.
function new_ser()
    s = Ser()
    foreach(t -> sval(s, t), (TupBox{Union{}}, RealBox{Union{}}, Q2{Union{},Union{}}, B1{Union{},Union{},Union{}}))
    return s
end

subtype(@nospecialize(a), @nospecialize(b)) = ccall(:jl_subtype, Cint, (Any, Any), a, b) != 0
types_equal(@nospecialize(a), @nospecialize(b)) = ccall(:jl_types_equal, Cint, (Any, Any), a, b) != 0
intersection(@nospecialize(a), @nospecialize(b)) = ccall(:jl_type_intersection, Any, (Any, Any), a, b)
empty_intersection(@nospecialize(a), @nospecialize(b)) =
    ccall(:jl_has_empty_intersection, Cint, (Any, Any), a, b) != 0
morespecific(@nospecialize(a), @nospecialize(b)) =
    ccall(:jl_type_morespecific, Cint, (Any, Any), a, b) != 0
unequal(@nospecialize(a), @nospecialize(b)) = ccall(:jl_obviously_unequal, Cint, (Any, Any), a, b) != 0
function obvious(@nospecialize(a), @nospecialize(b))
    r = Ref{Cint}(-1)
    ccall(:jl_obvious_subtype, Cint, (Any, Any, Ptr{Cint}), a, b, r) == 0 ? nothing : r[] != 0
end
isa_(@nospecialize(a), @nospecialize(b)) = ccall(:jl_isa, Cint, (Any, Any), a, b) != 0
type_union(@nospecialize(a), @nospecialize(b)) = ccall(:jl_type_union, Any, (Ptr{Any}, Csize_t), Any[a, b], 2)
free_typevars(@nospecialize(a), @nospecialize(_)) = Base.has_free_typevars(a)
instantiate(@nospecialize(a), @nospecialize(b)) = ccall(:jl_instantiate_unionall, Any, (Any, Any), a, b)

# Every pair of types that test/subtype.jl and test/specificity.jl compare.
module Corpus
using Test
const PAIRS = Any[]
const SEEN = Set{Tuple{UInt,UInt}}()
const LIMIT = Ref(0)
function record(@nospecialize(a), @nospecialize(b))
    a isa Union{Type,TypeVar} && b isa Union{Type,TypeVar} || return
    length(PAIRS) < LIMIT[] || return
    k = (objectid(a), objectid(b))
    k in SEEN && return
    push!(SEEN, k); push!(PAIRS, (a, b))
    return
end
function (<:)(@nospecialize(a), @nospecialize(b))
    record(a, b)
    return Core.:(<:)(a, b)
end
typeintersect(@nospecialize(a), @nospecialize(b)) = (record(a, b); Base.typeintersect(a, b))
const WATCHED = (:jl_subtype, :jl_type_morespecific, :jl_type_intersection, :jl_types_equal,
                 :jl_has_empty_intersection, :jl_obviously_unequal)
function watch(@nospecialize(ex))
    ex isa Expr || return ex
    ex = Expr(ex.head, Any[watch(x) for x in ex.args]...)
    if ex.head === :call && length(ex.args) == 6 && ex.args[1] === :ccall &&
            ex.args[2] isa QuoteNode && ex.args[2].value in WATCHED
        return :($record($(ex.args[5]), $(ex.args[6])); $ex)
    end
    return ex
end
function load()
    dir = joinpath(Sys.BINDIR, "..", "share", "julia", "test")
    for f in ("specificity.jl", "subtype.jl")
        LIMIT[] += 30000
        try
            Base.include(watch, @__MODULE__, joinpath(dir, f))
        catch e
            println(stderr, "corpus: $f stopped: ", first(sprint(showerror, e), 300))
        end
    end
end
end

const FREE_T = TypeVar(:T, Integer)
const FREE_S = TypeVar(:S)

const LEAVES = Any[
    Any, Any, Union{}, Int, Int, Int8, Float64, String, Integer, Real, Number, Symbol, Bool,
    Nothing, Tuple{}, Tuple, NTuple, DataType, UnionAll, Union, Type, Core.TypeofBottom, TypeVar,
    Core.TypeEq, Core.TypeEgal, Core.AnyType, Type{Union{}}, Type{Int}, Core.TypeEgal{Int},
    Core.TypeEgal{Vector}, Type{Vector}, Type{Any}, Type{Union{Int,Float64}}, Type{Type{Int}},
    Type{Type}, Type{DataType}, Vector, Array, Matrix, Vector{Int}, Ref, Ref{Int}, Val, Val{1},
    Val{2}, Val{Int}, AbstractVector, AbstractArray, Tuple{Int}, Tuple{Int,Int}, Tuple{Vararg{Int}},
    NTuple{2}, Pair, Pair{Int,Int}, Q2, A1, B1, RealBox, Dep, TupBox, NamedTuple,
    NamedTuple{(:a,),Tuple{Int}}, Core.TypeEgal{Union{}}, Type{Tuple{Vararg{Int}}},
    Type{NTuple{N,Int} where N}, Tuple{Vararg{T}} where T, Tuple{T,T} where T,
]
const VALUES = Any[0, 1, 2, 3, :a, :b, true, nothing, (1,), (:a, :b), 1.5, sin, 0x01]

struct Gen
    rng::Random.Xoshiro
    depth::Int       # of the random types
    signatures::Float64  # the share of pairs that are method signatures
end
Gen(rng, depth) = Gen(rng, depth, 0.0)

const NAMES = (:T, :S, :N, :R, :U)

# A random type variable whose bounds may mention the variables already in scope.
function tvar(g::Gen, depth, env)
    rng = g.rng
    name = rand(rng, NAMES)
    # The only value of such a variable is `Union{}`, which makes a type like `Tuple{T}` invalid.
    rand(rng) < 0.05 && return TypeVar(name, Union{})
    r = rand(rng)
    return try
        if r < 0.5
            TypeVar(name)
        elseif r < 0.78
            TypeVar(name, rt(g, depth - 1, env))
        elseif r < 0.88
            TypeVar(name, rt(g, depth - 1, env), Any)
        else
            lb = rt(g, 0, env)
            TypeVar(name, lb, rand(rng) < 0.4 ? lb : Union{lb,rt(g, depth - 1, env)})
        end
    catch
        TypeVar(name)
    end
end

function tuple_type(g::Gen, depth, env)
    rng = g.rng
    n = rand(rng, (0, 1, 1, 2, 2, 2, 3, 3))
    ps = Any[rt(g, depth - 1, env) for _ in 1:n]
    if n >= 2 && rand(rng) < 0.25
        ps[2] = ps[1]
    end
    r = rand(rng)
    if r < 0.25
        push!(ps, Vararg{rt(g, depth - 1, env)})
    elseif r < 0.33
        push!(ps, Vararg{rt(g, depth - 1, env),isempty(env) ? 2 : rand(rng, env)})
    elseif r < 0.36
        push!(ps, Vararg{rt(g, depth - 1, env),rand(rng, 0:3)})
    end
    return Tuple{ps...}
end

function rt(g::Gen, depth, env=TypeVar[])
    rng = g.rng
    if !isempty(env) && rand(rng) < 0.33
        return rand(rng, env)
    end
    depth <= 0 && return rand(rng, LEAVES)
    r = rand(rng)
    try
        if r < 0.12
            return rand(rng, LEAVES)
        elseif r < 0.37
            return tuple_type(g, depth, env)
        elseif r < 0.47
            return Union{rt(g, depth - 1, env),rt(g, depth - 1, env)}
        elseif r < 0.70
            # `fieldtype` can make types that bind one variable in two places
            v = !isempty(env) && rand(rng) < 0.07 ? rand(rng, env) : tvar(g, depth, env)
            return UnionAll(v, rt(g, depth - (rand(rng) < 0.5), TypeVar[env; v; v]))
        elseif r < 0.78
            return Type{rt(g, depth - 1, env)}
        elseif r < 0.81
            return Core.TypeEgal{rt(g, depth - 1)}
        elseif r < 0.97
            w = rand(rng, (Ref, Vector, Array, AbstractArray, Pair, Pair, Q2, A1, B1, RealBox, Dep,
                           TupBox, Val, AbstractVector))
            k = rand(rng, 1:3)
            t = w
            for _ in 1:k
                t isa UnionAll || break
                p = rand(rng) < (w === Val ? 0.5 : 0.04) ? rand(rng, VALUES) :
                    w === TupBox ? tuple_type(g, depth, env) : rt(g, depth - 1, env)
                t = t{p}
            end
            return t
        else
            return NamedTuple{(:a, :b)[1:rand(rng, 1:2)],tuple_type(g, depth, env)}
        end
    catch
        return rand(rng, LEAVES)
    end
end

function children(@nospecialize(t))
    t isa Union && return Any[t.a, t.b]
    t isa UnionAll && return Any[t.body, t.var.ub, t.var.lb]
    t isa DataType && return Any[p for p in t.parameters if p isa Type || p isa TypeVar]
    return Any[]
end

# Replace one random part of `t`, so that the two types of a case are often close.
function mutate(g::Gen, @nospecialize(t), env=TypeVar[])
    rng = g.rng
    rand(rng) < 0.25 && return rt(g, 1, env)
    try
        if t isa Union
            return rand(rng, Bool) ? Union{mutate(g, t.a, env),t.b} : Union{t.a,mutate(g, t.b, env)}
        elseif t isa UnionAll
            r = rand(rng)
            r < 0.2 && return t{rt(g, 1, env)}
            if r < 0.4
                v = tvar(g, 1, env)
                return UnionAll(v, t{v})
            end
            return UnionAll(t.var, mutate(g, t.body, TypeVar[env; t.var]))
        elseif t isa DataType && !isempty(t.parameters)
            ps = Any[t.parameters...]
            i = rand(rng, eachindex(ps))
            p = ps[i]
            if p isa Core.TypeofVararg
                T = isdefined(p, :T) ? p.T : Any
                r = rand(rng)
                if r < 0.3
                    pop!(ps)
                elseif r < 0.6
                    ps[i] = T; push!(ps, p)
                elseif r < 0.8
                    ps[i] = Vararg{T}
                else
                    ps[i] = Vararg{mutate(g, T, env)}
                end
            elseif p isa Type || p isa TypeVar
                r = rand(rng)
                if t <: Tuple && r < 0.2 && i == length(ps)
                    ps[i] = Vararg{p}
                else
                    ps[i] = mutate(g, p, env)
                end
            else
                ps[i] = rand(rng, VALUES)
            end
            return t.name.wrapper{ps...}
        elseif t isa Core.TypeEq
            return Type{mutate(g, t.T, env)}
        end
    catch
    end
    return rt(g, 1, env)
end

function related(g::Gen, @nospecialize(a))
    rng = g.rng
    r = rand(rng)
    r < 0.06 && return a
    r < 0.5 && return mutate(g, a)
    r < 0.6 && return mutate(g, mutate(g, a))
    if r < 0.7
        return try Union{a,rt(g, 1)} catch; Any end
    elseif r < 0.75 && a isa DataType
        return supertype(a)
    end
    return rt(g, g.depth)
end

# One type for all calls: a closure would have a new type, and a new compilation, for each case.
struct Call
    f::Any
    a::Any
    b::Any
end
(c::Call)() = c.f(c.a, c.b)

const OPS = ["ty.sub", "ty.sub", "ty.sub", "ty.eq", "ty.eq", "ty.isect", "ty.isect", "ty.isect",
             "ty.empty", "ty.msp", "ty.msp", "ty.isa", "ty.egal", "ty.uneq", "ty.obv", "ty.free",
             "ty.has", "ty.union", "ty.where", "ty.inst"]

const RESULTS = Dict{String,Tuple{Symbol,Any}}(
    "ty.sub" => (:bool, subtype), "ty.eq" => (:bool, types_equal),
    "ty.isect" => (:val, intersection), "ty.empty" => (:bool, empty_intersection),
    "ty.msp" => (:bool, morespecific), "ty.isa" => (:bool, isa_), "ty.egal" => (:bool, ===),
    "ty.uneq" => (:bool, unequal), "ty.obv" => (:optbool, obvious),
    "ty.free" => (:bool, free_typevars), "ty.has" => (:bool, Base.has_typevar),
    "ty.union" => (:val, type_union), "ty.where" => (:val, UnionAll),
    "ty.inst" => (:val, instantiate))

# The variables and `UnionAll` bodies inside `t`: types with free variables.
function open_part(g::Gen, @nospecialize(t))
    for _ in 1:rand(g.rng, 1:3)
        c = children(t)
        isempty(c) && break
        t = rand(g.rng, c)
    end
    return t
end

# Tuples whose slots share variables: the shape of method signatures.
function signature(g::Gen)
    rng = g.rng
    env = TypeVar[]
    for _ in 1:rand(rng, 0:3)
        push!(env, tvar(g, rand(rng, 0:g.depth), env))
    end
    ps = Any[rt(g, rand(rng, 0:g.depth), env) for _ in 1:rand(rng, 1:3)]
    r = rand(rng)
    r < 0.2 && push!(ps, Vararg{rt(g, 1, env)})
    0.2 < r < 0.3 && !isempty(env) && push!(ps, Vararg{rt(g, 1, env),rand(rng, env)})
    t = Tuple{ps...}
    for v in reverse(env)
        (Base.has_typevar(t, v) || rand(rng) < 0.05) && (t = UnionAll(v, t))
    end
    return t
end

function gen_pair(g::Gen, op)
    rng = g.rng
    if g.signatures > 0 && rand(rng) < g.signatures
        a = signature(g)
        b = rand(rng, Bool) ? signature(g) : related(g, a)
        rand(rng, Bool) && ((a, b) = (b, a))
    elseif !isempty(Corpus.PAIRS) && rand(rng) < 0.5
        a, b = rand(rng, Corpus.PAIRS)
        r = rand(rng)
        r < 0.3 && ((a, b) = (b, a))
        r > 0.8 && a isa Type && (b = mutate(g, a))
    else
        a = rt(g, g.depth)
        b = related(g, a)
        rand(rng, Bool) && ((a, b) = (b, a))
    end
    if op == "ty.where" || op == "ty.has"
        t = a isa UnionAll ? a : rt(g, g.depth)
        v = t isa UnionAll ? t.var : FREE_S
        body = t isa UnionAll ? t.body : t
        rand(rng) < 0.2 && (body = open_part(g, body))
        rand(rng) < 0.1 && (body = Vararg{body})
        a, b = op == "ty.where" ? (v, body) : (body, v)
    elseif op == "ty.inst"
        while !(a isa UnionAll)
            a = rt(g, g.depth)
        end
        rand(rng) < 0.7 && (b = rt(g, 1))
        rand(rng) < 0.1 && (b = rand(rng, VALUES))
    elseif op == "ty.isa"
        rand(rng) < 0.6 && (b = rand(rng, Bool) ? Type{b} : rand(rng, LEAVES))
        rand(rng) < 0.1 && (a = rand(rng, VALUES))
    elseif op == "ty.free" || op == "ty.egal" || op == "ty.uneq"
        op == "ty.free" && rand(rng) < 0.5 && (a = open_part(g, a))
    end
    return a, b
end

# Instantiation can build a concrete type and then throw. Encode the instances of the parts of
# `body`, so that their layouts are in the universe even when the result does not mention them.
function register_instances(s::Ser, v::TypeVar, @nospecialize(body), @nospecialize(p))
    for c in children(body)
        c isa Type && Base.has_typevar(c, v) || continue
        try sval(s, instantiate(UnionAll(v, c), p)) catch end
        register_instances(s, v, c, p)
    end
end

function gen_case(g::Gen, s::Ser, id::Int, io::IO)
    while true
        op = rand(g.rng, OPS)
        a, b = try gen_pair(g, op) catch e
            e isa InterruptException && rethrow()
            continue
        end
        # `<:` and the other type operations take types; a free variable is a legal argument only
        # inside one.
        op in ("ty.isa", "ty.where", "ty.has", "ty.inst", "ty.egal", "ty.free") ||
            (a isa Type && b isa Type) || continue
        args = [sval(s, a), sval(s, b)]
        sum(length, args) > 6000 && continue
        op == "ty.inst" && register_instances(s, a.var, a.body, b)
        kind, f = RESULTS[op]
        write_case(io, s, id, op, "typeinf", args, expected(s, kind, Call(f, a, b)))
        return op, (a, b)
    end
end

# The model's error when it reaches a concrete type whose layout the driver did not record.
const NOLAYOUT = "no recorded layout"

# Whether `a` and `b` contain egal parts that are different objects.
function has_copies(@nospecialize(a), @nospecialize(b))
    parts = IdDict{Any,Ptr{Cvoid}}()
    address(@nospecialize(x)) = ccall(:jl_value_ptr, Ptr{Cvoid}, (Any,), x)
    function walk(f, @nospecialize(x))
        x isa Union{Type,TypeVar,Core.TypeofVararg} || return false
        f(x) && return true
        kids = x isa DataType ? x.parameters : x isa UnionAll ? (x.var, x.body) :
            x isa Union ? (x.a, x.b) : x isa TypeVar ? (x.lb, x.ub) :
            x isa Core.TypeofVararg ? (isdefined(x, :T) ? (x.T,) : ()) :
            x === Union{} ? () : (getfield(x, :T),)
        return any(k -> walk(f, k), kids)
    end
    walk(x -> (parts[x] = address(x); false), a)
    return walk(x -> haskey(parts, x) && parts[x] != address(x), b)
end

# The types that `t` becomes when one variable replaces another among its leading `where` variables,
# for every pair with the same name and egal bounds that are different objects.
function merge_one(@nospecialize(t))
    vars = TypeVar[]
    while t isa UnionAll
        push!(vars, t.var); t = t.body
    end
    address(@nospecialize(x)) = ccall(:jl_value_ptr, Ptr{Cvoid}, (Any,), x)
    out = Any[]
    for i in eachindex(vars), j in i+1:length(vars)
        v, w = vars[i], vars[j]
        v.name === w.name && v.lb === w.lb && v.ub === w.ub || continue
        (address(v.lb), address(v.ub)) == (address(w.lb), address(w.ub)) && continue
        r = foldr(UnionAll, vars[j+1:end]; init=t)
        r = UnionAll(w, r){v}
        push!(out, foldr(UnionAll, vars[1:j-1]; init=r))
    end
    return out
end

# `t` and all types that repeated `merge_one` gives, at most 50.
function merge_copies(@nospecialize(t))
    all = Any[t]
    k = 1
    while k <= length(all) && length(all) < 50
        foreach(u -> any(x -> x === u, all) || push!(all, u), merge_one(all[k]))
        k += 1
    end
    return all
end

# Run the cases `ids` again. `other(id)` gives their other accepted answers (`merge_copies`). Returns
# the ids for which one of them agrees.
function rerun(exe, casefile, s::Ser, ids, other)
    isempty(ids) && return Set{Int}()
    again = tempname()
    open(again, "w") do io
        cases = String[]
        for line in eachline(casefile)
            m = match(r"\"id\":(\d+),\"op\"", line)
            m === nothing && (println(io, line); continue)
            id = parse(Int, m[1])
            id in ids || continue
            exps = other(id)
            for new in exps[2:end]
                push!(cases, replace(line, "\"exp\":" * exps[1] => "\"exp\":" * new))
            end
        end
        LatticeSer.flush_universe(io, s)
        foreach(l -> println(io, l), cases)
    end
    out = read(pipeline(`$exe`, stdin=again), String)
    rm(again)
    return Set(parse(Int, match(r"\"id\":(\d+)", l)[1]) for l in split(out, '\n'; keepempty=false)
               if occursin("\"agree\":true", l))
end

function main(args=ARGS)
    opts = parse_args(args)
    n = parse(Int, opts["cases"]); seed = parse(Int, opts["seed"])
    if opts["corpus"] == "1"
        Corpus.load()
        println("CORPUS $(length(Corpus.PAIRS)) pairs")
    end
    g = Gen(Random.Xoshiro(seed), parse(Int, opts["depth"]), parse(Float64, opts["signatures"])); s = new_ser()
    dir = mktempdir()
    casefile = joinpath(dir, "cases.jsonl")
    cases = Dict{Int,Any}()
    open(casefile, "w") do io
        for id in 1:n
            cases[id] = Base.invokelatest(gen_case, g, s, id, io)
        end
    end
    if haskey(opts, "dump")
        cp(casefile, opts["dump"]; force=true)
        println("WROTE $n cases to $(opts["dump"])")
    end
    out = read(pipeline(`$(opts["exe"])`, stdin=casefile), String)
    bad = Int[]; lines = Dict{Int,String}(); seen = 0; agree = 0; cached = 0; copies = 0; nolayout = 0
    perop = Dict{String,Vector{Int}}()
    for line in split(out, '\n'; keepempty=false)
        m = match(r"\"id\":(\d+)", line)
        if m === nothing
            println("UNREADABLE ", line); continue
        end
        id = parse(Int, m[1]); seen += 1
        st = get!(perop, cases[id][1], [0, 0])
        if occursin("\"agree\":true", line)
            agree += 1; st[1] += 1
            cached += occursin("typecache", line)
        elseif cases[id][1] == "ty.obv" && occursin("\"exp\":{\"optbool\":null},\"got\":{\"optbool\":true}", line) &&
                Base.invokelatest(has_copies, cases[id][2]...)
            agree += 1; copies += 1; st[1] += 1
        elseif occursin(NOLAYOUT, line)
            nolayout += 1
        else
            push!(bad, id); lines[id] = line; st[2] += 1
        end
    end
    switched = rerun(opts["exe"], casefile, s, filter(id -> cases[id][1] == "ty.isect", bad),
        id -> String["{\"val\":$(sval(s, t))}" for t in merge_copies(intersection(cases[id][2]...))])
    filter!(!in(switched), bad)
    agree += length(switched)
    for id in switched
        perop[cases[id][1]] += [1, -1]
    end
    for (op, st) in sort(collect(perop))
        println(rpad(op, 12), " agree=", st[1], " disagree=", st[2])
    end
    sort!(bad; by=id -> length(string(cases[id][2])))
    for id in first(bad, parse(Int, opts["show"]))
        op, (a, b) = cases[id]
        println("DISAGREE ", id, " ", op, "\n    a = ", a, "\n    b = ", b, "\n    ", lines[id])
    end
    println("SEED $seed CASES $n ANSWERED $seen")
    println("TYPECACHE $cached COPIES $copies SWITCH $(length(switched)) NOLAYOUT $nolayout")
    println("AGREE $agree/$(n - nolayout)")
    rm(dir; recursive=true)
    return isempty(bad) && seen == n ? 0 : 1
end

# methodmatch.jl includes this file for its generator.
abspath(PROGRAM_FILE) == @__FILE__() && exit(main())
