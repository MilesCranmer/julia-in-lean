# Search for wrong results of `jl_type_intersection` in a real Julia, without the Lean model.
#
# Run from julia-base:
#     $JULIA difftest/compiler/intersect_props.jl --cases 100000 --seed 1 [--depth 2] [--show 20] [--known 0]
#
# `--known 0` leaves out the types of `known_type`, so that other failures are easier to see.
#
# Each case takes two types `A` and `B` from the generator of subtype.jl. It builds witnesses:
# types `X` that have no free choice left (like the tuple type of a call), with `X <: A` and
# `X <: B`. Then it checks the properties below. Any failure is shrunk and printed.
#   error:  the intersection does not throw
#   sound:  `X <: typeintersect(A, B)`
#   swap:   `X <: typeintersect(B, A)`
#   empty:  `jl_has_empty_intersection(A, B)` is false
#   self:   `X` is a subtype of `typeintersect(X, B)`
#   sub:    if `A <: B` then `A <: typeintersect(A, B)`
#   env:    a static parameter of `B` that `jl_type_intersection_with_env(A, B)` reports as known
#           has that value for `X`, too; one that it reports as a variable has a value in its bounds
#
# Failures of `sound` and `swap` that are only about the length of a trailing `Vararg` are counted
# as `length` (bugs/intersect-empty-trailing-vararg.yaml). It exits with 1 if any property fails.
#
# Runs, 2026-12-26:
#   Julia 66a914b83c (master), seed 2, 300000 cases, 329857 witnesses: swap 15, sound 128, self 2
#   same, --known 0, seed 41, 300000 cases, 138158 witnesses: sound 6
#   Julia b5ef0b048e (next), --known 0, seeds 41 and 42, 600000 cases each, 583604 witnesses:
#     swap 3, sound 2
#   No run had a failure of `error`, `empty` or `sub`. Runs also had 443 to 3107 failures of `env`.
#   The ones we looked at are variables with a lower bound such as `T>:Int`, and types as arguments.
# The causes are in bugs/intersect-*.yaml and bugs/subtype-env-type-argument-kind.yaml.
include(joinpath(@__DIR__, "subtype.jl"))

struct RefSub{T} <: Ref{T} end
abstract type NoConc end

const GROUND = Any[Int, Int8, Float64, String, Bool, Nothing, Symbol, Vector{Int}, Ref{Int}, Real, Integer,
    Number, Any, Union{}, Union{Int,Float64}, Tuple{Int}, Tuple{}, Tuple{Int,Int}, Tuple{Vararg{Int}},
    Type{Int}, Core.TypeEgal{Int}, DataType, Vector, Pair{Int,Int}, Tuple{Real}, RealBox{Int}, Val{1}, Type, Array]
const LEAF = Any[Int, Int, Float64, String, Bool, Nothing, Symbol, Vector{Int}, Vector{Any}, Vector{Real},
    Base.RefValue{Int}, Tuple{}, Tuple{Int}, Tuple{Int,Int}, Tuple{Int,Float64}, DataType, Core.TypeofBottom,
    Core.TypeEgal{Int}, Core.TypeEgal{Vector}, Core.TypeEgal{Union{}}, Core.TypeEgal{Union{Int,Float64}}, Pair{Int,Int}, Val{1}, Val{2},
    RealBox{Int}, Q2{Int,Int}, B1{Int,1,Int}]

# A value for the variable `v`, or `nothing`.
function pick_value(rng, v::TypeVar, extra)
    v.lb === v.ub && return Some{Any}(v.lb)
    for _ in 1:12
        r = rand(rng)
        x = r < 0.15 ? v.ub : r < 0.25 ? v.lb : r < 0.5 && !isempty(extra) ? rand(rng, extra) :
            r < 0.62 ? ground(rng, v.ub, extra) : r < 0.7 ? rand(rng, Any[0, 1, 2, 3]) : rand(rng, GROUND)
        x isa Some && (x = x.value)
        x === nothing && continue
        if x isa Type
            Base.has_free_typevars(x) && continue
            subtype(v.lb, x) && subtype(x, v.ub) && return Some{Any}(x)
        elseif v.lb === Union{} && v.ub === Any
            return Some{Any}(x)
        end
    end
    return nothing
end

# A type below `t` in a covariant position that a value has as its type, or `nothing`.
function ground(rng, @nospecialize(t), extra)
    if t isa UnionAll
        v = pick_value(rng, t.var, extra)
        v === nothing && return nothing
        u = try t{v.value} catch; return nothing end
        return ground(rng, u, extra)
    elseif t isa Union
        return ground(rng, rand(rng, Bool) ? t.a : t.b, extra)
    elseif t === Union{}
        return nothing
    elseif t === Any
        return rand(rng, LEAF)
    elseif t isa Core.TypeEgal
        return t
    elseif t isa Core.TypeEq
        t.T isa TypeVar && return nothing
        return Core.TypeEgal{t.T}
    elseif t isa DataType && t.name === Tuple.name
        ps = Any[]
        for p in t.parameters
            if p isa Core.TypeofVararg
                T = isdefined(p, :T) ? p.T : Any
                n = isdefined(p, :N) ? p.N : rand(rng, 0:3)
                n isa Int && 0 <= n < 6 || return nothing
                same = nothing
                for _ in 1:n
                    x = same !== nothing && rand(rng, Bool) ? same : ground(rng, T, extra)
                    x === nothing && return nothing
                    same = x
                    push!(ps, x)
                end
            else
                p isa Type || return nothing
                x = ground(rng, p, extra)
                x === nothing && return nothing
                push!(ps, x)
            end
        end
        return Tuple{ps...}
    elseif t isa DataType
        isconcretetype(t) && return t
        t.name === Ref.body.name && return Base.RefValue{t.parameters[1]}
        t.name === AbstractArray.body.body.name && t.parameters[2] isa Int && return Array{t.parameters...}
        t.name === A1.body.body.name && return B1{t.parameters...,rand(rng, GROUND)}
        t === Type && return Core.TypeEgal{rand(rng, GROUND)}
        c = filter(x -> subtype(x, t), LEAF)
        isempty(c) && return nothing
        return rand(rng, c)
    end
    return nothing
end

# The ground types inside `t`, which are likely values for variables of the other type.
function parts!(out, @nospecialize(t))
    if t isa Type
        length(out) > 40 && return out
        !Base.has_free_typevars(t) && !(t isa Core.TypeofVararg) && push!(out, t)
        foreach(c -> parts!(out, c), children(t))
        (t isa Core.TypeEq || t isa Core.TypeEgal) && parts!(out, t.T)
    elseif t isa Core.TypeofVararg
        isdefined(t, :T) && parts!(out, t.T)
    end
    return out
end

with_env(@nospecialize(a), @nospecialize(b)) =
    ccall(:jl_type_intersection_with_env, Any, (Any, Any), a, b)::Core.SimpleVector

const KINDS = Any[DataType, UnionAll, Union, Core.TypeofBottom, Core.TypeEq, Core.TypeEgal]
is_kind_of(@nospecialize(w), @nospecialize(k)) = any(x -> x === w, KINDS) && !empty_intersection(w, k)

# `t` with its last `Vararg` replaced so that it has `n` elements, or `nothing`.
function fix_length(@nospecialize(t), n)
    if t isa UnionAll
        b = fix_length(t.body, n)
        return b === nothing ? nothing : Base.has_typevar(b, t.var) ? UnionAll(t.var, b) : b
    elseif t isa Union
        a, b = fix_length(t.a, n), fix_length(t.b, n)
        return a === nothing ? b : b === nothing ? a : Union{a,b}
    end
    t isa DataType && t.name === Tuple.name || return t
    ps = Any[t.parameters...]
    if !isempty(ps) && ps[end] isa Core.TypeofVararg
        v = pop!(ps)
        T = isdefined(v, :T) ? v.T : Any
        m = n - length(ps)
        m < 0 && return nothing
        N = isdefined(v, :N) ? v.N : m
        append!(ps, Any[T for _ in 1:m])
        t = Tuple{ps...}
        return N isa TypeVar ? UnionAll(N, t){m} : N == m ? t : nothing
    end
    return length(ps) == n ? t : nothing
end
# Whether the failure is only about the length of the last `Vararg`s of `A` and `B`: a known bug.
function only_length(@nospecialize(A), @nospecialize(B), @nospecialize(X))
    X isa DataType && X <: Tuple || return false
    n = length(X.parameters)
    a, b = try fix_length(A, n), fix_length(B, n) catch; return false end
    (a === nothing || b === nothing || (a === A && b === B)) && return false
    return subtype(X, a) && subtype(X, b) && subtype(X, intersection(a, b)) && subtype(X, intersection(b, a))
end

function env_bad(@nospecialize(A), @nospecialize(B), @nospecialize(X))
    B isa UnionAll && Base.unwrap_unionall(B) isa DataType && B <: Tuple || return false
    E = with_env(A, B)[2]::Core.SimpleVector
    x = with_env(X, B)
    subtype(X, x[1]) || return false
    e = x[2]
    length(E) == length(e) || return false
    for i in 1:length(E)
        k = E[i]; w = e[i]
        # `svec(value, constrained)` is a value known only up to `==`, or a variable. It is
        # surely defined only if `constrained`.
        k isa Core.SimpleVector && k[2] && w isa Core.SimpleVector && !w[2] && return true
        k isa Core.SimpleVector && (k = k[1])
        w isa Core.SimpleVector && (w = w[1])
        w isa TypeVar && continue
        k isa Core.TypeofVararg && w isa Int && continue
        w isa Type && Base.has_free_typevars(w) && continue
        if k isa TypeVar
            w isa Type || continue
            Base.has_free_typevars(k.ub) || subtype(w, k.ub) || is_kind_of(w, k.ub) || return true
            Base.has_free_typevars(k.lb) || subtype(k.lb, w) || return true
        elseif k isa Type
            Base.has_free_typevars(k) && continue
            # `subtype-env-type-tag`: a known bug. The variable is the kind of the argument.
            is_kind_of(w, k) && continue
            (w isa Type && types_equal(w, k)) || return true
        else
            w === k || return true
        end
    end
    return false
end

# The error that intersecting `A` and `B` throws, or `nothing`.
isect_error(@nospecialize(A), @nospecialize(B)) = try intersection(A, B); nothing catch e; e end

const PROPS = Pair{Symbol,Any}[
    :error => (A, B, X) -> isect_error(A, B) !== nothing || isect_error(B, A) !== nothing,
    :sound => (A, B, X) -> !subtype(X, intersection(A, B)),
    :swap => (A, B, X) -> !subtype(X, intersection(B, A)),
    :empty => (A, B, X) -> empty_intersection(A, B) || empty_intersection(B, A),
    :self => (A, B, X) -> !subtype(X, intersection(X, B)) || !subtype(X, intersection(B, X)),
    :sub => (A, B, X) -> subtype(A, B) && !(subtype(A, intersection(A, B)) && subtype(A, intersection(B, A))),
    :env => env_bad]

function report((name, A, B, X))
    show_isect(a, b) = (e = isect_error(a, b); e === nothing ? string(intersection(a, b)) : string(typeof(e)))
    println("FAIL $name\n  A = $A\n  B = $B\n  X = $X\n  I = $(show_isect(A, B))   swapped: $(show_isect(B, A))")
    name === :env && println("  env = $(with_env(A, B)[2])  envX = $(with_env(X, B)[2])")
    flush(stdout)
end

fails(f, A, B, X) = try
    subtype(X, A) && subtype(X, B) && f(A, B, X)
catch e
    e isa InterruptException && rethrow()
    false
end

# Smaller types in the place of `t`.
function smaller(@nospecialize(t))
    out = Any[]
    add(f) = try push!(out, f()) catch end
    t isa Type || return out
    if !Base.has_free_typevars(t)
        t !== Int && t !== Any && push!(out, Int, Any)
    end
    if t isa Union
        push!(out, t.a, t.b)
        for a in smaller(t.a) add(() -> Union{a,t.b}) end
        for b in smaller(t.b) add(() -> Union{t.a,b}) end
    elseif t isa UnionAll
        Base.has_typevar(t.body, t.var) || push!(out, t.body)
        for p in (Int, Any, Union{}, t.var.ub, 1) add(() -> t{p}) end
        for b in smaller(t.body) add(() -> UnionAll(t.var, b)) end
        nv(lb, ub) = (v = TypeVar(t.var.name, lb, ub); UnionAll(v, t{v}))
        t.var.lb === Union{} || add(() -> nv(Union{}, t.var.ub))
        t.var.ub === Any || add(() -> nv(t.var.lb, Any))
        for u in smaller(t.var.ub) add(() -> nv(t.var.lb, u)) end
        for l in smaller(t.var.lb) add(() -> nv(l, t.var.ub)) end
    elseif t isa DataType && !isempty(t.parameters)
        ps = Any[t.parameters...]
        foreach(p -> p isa Type && push!(out, p), ps)
        for i in eachindex(ps)
            w = t.name.wrapper
            if t <: Tuple
                add(() -> Tuple{ps[1:i-1]...,ps[i+1:end]...})
            end
            p = ps[i]
            if p isa Core.TypeofVararg
                T = isdefined(p, :T) ? p.T : Any
                add(() -> Tuple{ps[1:i-1]...,T})
                add(() -> Tuple{ps[1:i-1]...,Vararg{T}})
                for q in smaller(T)
                    add(() -> Tuple{ps[1:i-1]...,isdefined(p, :N) ? Vararg{q,p.N} : Vararg{q}})
                end
            else
                for q in smaller(p) add(() -> w{ps[1:i-1]...,q,ps[i+1:end]...}) end
            end
        end
    elseif t isa Core.TypeEq
        for q in smaller(t.T) add(() -> Type{q}) end
    elseif t isa Core.TypeEgal
        for q in smaller(t.T) add(() -> Core.TypeEgal{q}) end
    end
    return out
end

function weight(@nospecialize(t))
    t isa UnionAll && return 2 + weight(t.body) + (t.var.ub === Any ? 0 : 1 + weight(t.var.ub)) +
        (t.var.lb === Union{} ? 0 : 1 + weight(t.var.lb))
    t isa Union && return 1 + weight(t.a) + weight(t.b)
    t isa Core.TypeofVararg && return 2 + (isdefined(t, :T) ? weight(t.T) : 1) + isdefined(t, :N)
    (t isa Core.TypeEq || t isa Core.TypeEgal) && return 1 + weight(t.T)
    t isa DataType && return 1.0 + sum(Float64[weight(p) for p in t.parameters]; init=0.0) +
        (t in (Int, Any) ? 0 : 0.2)
    return 1
end

function shrink(f, A, B, X)
    budget = 20000; stop = time() + 10
    @label again
    w = weight(A) + weight(B) + weight(X)
    # Paired tuple slots shrink together.
    if A isa DataType && B isa DataType && X isa DataType && A <: Tuple && B <: Tuple &&
            length(A.parameters) == length(B.parameters) == length(X.parameters) > 1
        for i in 1:length(A.parameters)
            a, b, x = try map(t -> Tuple{Any[t.parameters[j] for j in 1:length(t.parameters) if j != i]...}, (A, B, X)) catch; continue end
            fails(f, a, b, x) && (A = a; B = b; X = x; @goto again)
        end
    end
    for k in 1:3
        for t in smaller((A, B, X)[k])
            ((budget -= 1) < 0 || time() > stop) && return A, B, X
            weight(t) < weight((A, B, X)[k]) || continue
            a, b, x = k == 1 ? (t, B, X) : k == 2 ? (A, t, X) : (A, B, t)
            x isa Type && a isa Type && b isa Type || continue
            Base.has_free_typevars(a) || Base.has_free_typevars(b) || Base.has_free_typevars(x) && continue
            Base.has_free_typevars(a) && continue
            Base.has_free_typevars(b) && continue
            k == 3 && !is_ground(x) && continue
            known_type(a) && !known_type(A) && continue
            known_type(b) && !known_type(B) && continue
            known_type(x) && !known_type(X) && continue
            fails(f, a, b, x) && (A = a; B = b; X = x; @goto again)
        end
    end
    # A slot of `X` with the matching slots of `A` and `B`, when a slot is removed from all three.
    if X isa DataType && X <: Tuple
        for i in 1:length(X.parameters)
            a, b, x = drop_slot(A, i), drop_slot(B, i), drop_slot(X, i)
            (a === nothing || b === nothing || x === nothing) && continue
            fails(f, a, b, x) && (A = a; B = b; X = x; @goto again)
        end
    end
    return A, B, X
end
function drop_slot(@nospecialize(t), i)
    if t isa UnionAll
        b = drop_slot(t.body, i)
        return b === nothing ? nothing : Base.has_typevar(b, t.var) ? UnionAll(t.var, b) : b
    end
    t isa DataType && t <: Tuple && i <= length(t.parameters) && !(t.parameters[i] isa Core.TypeofVararg) || return nothing
    return try Tuple{Any[t.parameters[j] for j in 1:length(t.parameters) if j != i]...} catch; nothing end
end
# Whether `x` can be the type of a call's arguments.
# A tuple inside a tuple has the kind of an element that is a type, not `TypeEgal`.
is_ground(@nospecialize(x)) = x isa Core.TypeEgal || x isa DataType && (isconcretetype(x) ||
    x.name === Tuple.name && all(p -> p isa Core.TypeEgal || p isa Type && isconcretetype(p), x.parameters))

# Whether a part of `t` passes `f`.
function has_part(f, @nospecialize(t))
    f(t) && return true
    t isa Union && return has_part(f, t.a) || has_part(f, t.b)
    t isa UnionAll && return has_part(f, t.var) || has_part(f, t.body)
    t isa TypeVar && return (t.lb !== Union{} && has_part(f, t.lb)) || has_part(f, t.ub)
    t isa Core.TypeofVararg && return isdefined(t, :T) && has_part(f, t.T)
    (t isa Core.TypeEq || t isa Core.TypeEgal) && return has_part(f, t.T)
    t isa DataType && return any(p -> has_part(f, p), t.parameters)
    return false
end
# Shapes with known bugs: `Vararg`s that can be empty, `Union{}` as a parameter, and a variable
# whose two bounds are the same variable.
known_type(@nospecialize(t)) = has_part(p -> p isa Core.TypeofVararg || p === Union{} ||
    p isa TypeVar && p.lb === p.ub, t)

function prop_pair(g::Gen)
    if rand(g.rng) < 0.5
        a = signature(g)
        b = rand(g.rng) < 0.5 ? signature(g) : related(g, a)
        return rand(g.rng, Bool) ? (a, b) : (b, a)
    end
    return gen_pair(g, "ty.isect")
end

function contains_egal(xs, @nospecialize(x))
    for y in xs
        y === x && return true
    end
    return false
end

function one_case(g::Gen, stats, found, skip_known)
    rng = g.rng
    A, B = try prop_pair(g) catch e
        e isa InterruptException && rethrow()
        return
    end
    A isa Type && B isa Type || return
    (Base.has_free_typevars(A) || Base.has_free_typevars(B)) && return
    weight(A) + weight(B) > 80 && return
    skip_known && (known_type(A) || known_type(B)) && return
    extra = parts!(parts!(Any[], A), B)
    seen = Any[]
    for k in 1:12
        X = try ground(rng, isodd(k) ? A : B, extra) catch; nothing end
        X === nothing && continue
        contains_egal(seen, X) && continue
        is_ground(X) && !(skip_known && known_type(X)) && subtype(X, A) && subtype(X, B) || continue
        push!(seen, X)
        stats[1] += 1
        for (name, f) in PROPS
            fails(f, A, B, X) || continue
            only_length(A, B, X) && (get!(stats[2], :length, 0); stats[2][:length] += 1; break)
            get!(stats[2], name, 0); stats[2][name] += 1
            stats[2][name] > stats[4] && break
            r = shrink((a, b, x) -> f(a, b, x) && !only_length(a, b, x), A, B, X)
            key = (name, r...)
            any(o -> o[1] === name && o[2] == r[1] && o[3] == r[2], found) || (push!(found, key); report(key))
            break
        end
    end
    isempty(seen) || (stats[3] += 1)
    return
end

function prop_main(args=ARGS)
    opts = parse_args(["--known"; "1"; args])
    n = parse(Int, opts["cases"]); seed = parse(Int, opts["seed"])
    opts["corpus"] == "1" && Corpus.load()
    g = Gen(Random.Xoshiro(seed), parse(Int, opts["depth"]))
    stats = Any[0, Dict{Symbol,Int}(), 0, parse(Int, opts["show"])]
    found = Any[]
    for _ in 1:n
        one_case(g, stats, found, opts["known"] == "0")
    end
    println("COMMIT $(Base.GIT_VERSION_INFO.commit) SEED $seed CASES $n WITH_WITNESS $(stats[3]) WITNESSES $(stats[1])")
    println("FAILURES ", stats[2])
    return isempty(stats[2]) && stats[1] > 0 ? 0 : 1
end

abspath(PROGRAM_FILE) == @__FILE__() && exit(prop_main())
