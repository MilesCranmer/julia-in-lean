# Differential test of the Lean model of src/typemap.c (JuliaLean/src/typemap_c) on its own, against
# the pinned Julia (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/typemap.jl --cases 20000 --seed 1 [--oracle 1]
#
# Each case makes 1 to 24 typemap entries with random related signatures, world ranges and guard
# signatures, inserts them in order into one typemap, and does one lookup in it. The functions are
# not exported, so the driver finds them with `nm` in libjulia-internal.
#
# Operations:
#   tm.sub: jl_typemap_assoc_by_type with subtype=1, as the dispatch cache uses it.
#   tm.eq: the same with subtype=0, as jl_methtable_lookup uses it.
#   tm.exact: jl_typemap_assoc_exact, with argument values instead of types.
#   tm.isect: jl_typemap_intersection_visitor; compares the visited entries in order, with
#     `issubty`. In half of the cases the callback calls typemap_bottom_search, as ml_matches does.
# The answer is the position of the entry that was found, so the order inside the tree counts too.
#
# `--oracle 1` also compares Julia's tree with a linear scan of the same entries, in Julia only, and
# prints the cases where the tree misses an entry (`MISSED`) or where the lookup by values and the
# lookup by types find different things (`EXACTSUB`). These lines do not change the exit code.
#
# Runs, 2026-12-26, compilerdiff at the 66a914b model, Julia 1.15.0-DEV.1496 66a914b83c:
#   seeds 1, 2, 3, 25000 cases each: AGREE 25000/25000 each (NOLAYOUT 0)

include(joinpath(@__DIR__, "methodmatch.jl"))
using Libdl

const LIBINTERNAL = only(filter(l -> occursin("libjulia-internal", l), Libdl.dllist()))
const SYMS = let d = Dict{String,UInt}(), base = UInt(0)
    for l in eachline(`nm $LIBINTERNAL`)
        p = split(l)
        length(p) == 3 && (d[p[3]] = parse(UInt, p[1]; base=16))
    end
    a = Libdl.dlsym(Libdl.dlopen(LIBINTERNAL), :ijl_get_world_counter)
    offset = UInt(a) - d["ijl_get_world_counter"]
    Dict{String,Ptr{Cvoid}}(k => Ptr{Cvoid}(v + offset) for (k, v) in d if occursin("typemap", k))
end
const P_ALLOC = SYMS["jl_typemap_alloc"]
const P_INSERT = SYMS["jl_typemap_insert"]
const P_BYTYPE = SYMS["jl_typemap_assoc_by_type"]
const P_ENTRY_EXACT = SYMS["jl_typemap_entry_assoc_exact"]
const P_LEVEL_EXACT = SYMS["jl_typemap_level_assoc_exact"]
const P_ISECT = SYMS["jl_typemap_intersection_visitor"]
const P_BOTTOM = SYMS["typemap_bottom_search"]

struct Assoc
    types::Ptr{Cvoid}
    world::UInt
    env::Ptr{Cvoid}
end
struct IsectEnv # struct typemap_intersection_env
    fptr::Ptr{Cvoid}
    type::Ptr{Cvoid}
    va::Ptr{Cvoid}
    search_bottom::UInt
    min_valid::UInt
    max_valid::UInt
    ti::Ptr{Cvoid}
    env::Ptr{Cvoid}
    issubty::Cint
    emptiness_only::Cint
    entry_filter::Ptr{Cvoid}
end
const ISSUBTY_OFFSET = fieldoffset(IsectEnv, 9)

mutable struct Root
    @atomic map::Any
end
address(@nospecialize(x)) = ccall(:jl_value_ptr, Ptr{Cvoid}, (Any,), x)

struct EntrySpec
    sig::Any
    guards::Vector{Any}
    min::UInt
    max::UInt
end

alloc(e::EntrySpec, i::Int) = ccall(P_ALLOC, Any, (Any, Any, Any, UInt, UInt),
    e.sig, Core.svec(e.guards...), i, e.min, e.max)
function build(es, idx, offs)
    r = Root(nothing)
    for i in idx
        ccall(P_INSERT, Cvoid, (Ptr{Cvoid}, Any, Any, Int8), pointer_from_objref(r), r, alloc(es[i], i), offs)
    end
    return r.map
end
position_of(p::Ptr{Cvoid}) = p == C_NULL ? 0 : (unsafe_pointer_to_objref(p)::Core.TypeMapEntry).func::Int

function by_type(@nospecialize(map), @nospecialize(q), world, offs, subtype)
    s = Ref(Assoc(address(q), world, C_NULL))
    GC.@preserve q position_of(ccall(P_BYTYPE, Ptr{Cvoid}, (Any, Ptr{Assoc}, Int8, UInt8), map, s, offs, subtype))
end
function exact(@nospecialize(map), args::Vector{Any}, world, offs)
    n = length(args)
    rest = args[2:end]
    map isa Core.TypeMapEntry &&
        return position_of(ccall(P_ENTRY_EXACT, Ptr{Cvoid}, (Any, Any, Ptr{Any}, Csize_t, Csize_t), map, args[1], rest, n, world))
    return position_of(ccall(P_LEVEL_EXACT, Ptr{Cvoid}, (Any, Any, Ptr{Any}, Csize_t, Int8, Csize_t),
                             map, args[1], rest, n, offs, world))
end
const VISITED = Tuple{Int,Bool}[]
const BOTTOM = Ref(false)
function visit(ml::Ptr{Cvoid}, closure::Ptr{Cvoid})
    push!(VISITED, (position_of(ml), unsafe_load(Ptr{Cint}(closure + ISSUBTY_OFFSET)) != 0))
    BOTTOM[] && ccall(P_BOTTOM, Cvoid, (Ptr{Cvoid}, Ptr{Cvoid}), ml, closure)
    return Cint(1)
end
function intersections(@nospecialize(map), @nospecialize(q), world, offs, bottom, empty)
    empty!(VISITED); BOTTOM[] = bottom
    ps = Base.unwrap_unionall(q).parameters
    va = !isempty(ps) && ps[end] isa Core.TypeofVararg ? Base.unwrapva(ps[end]) : nothing
    env = Ref(IsectEnv(@cfunction(visit, Cint, (Ptr{Cvoid}, Ptr{Cvoid})), address(q),
        va === nothing ? C_NULL : address(va), 0, world, world, C_NULL, C_NULL, 0, empty, C_NULL))
    GC.@preserve q va ccall(P_ISECT, Cint, (Any, Cint, Ptr{IsectEnv}), map, offs, env)
    return copy(VISITED)
end

const OPEN = Vector{TypeVar(:T)}
const TM_ARGS = Any[1, 0x01, 1.5, "a", :a, true, nothing, (), (1,), (1, 2.0), [1], Any[], Ref(1), Val(1), Val(2),
    Val(Int), cos, 1=>2, Int, Float64, Union{}, Any, Type, Type{Int}, Type{Type{Int}}, Type{Union{}}, Core.TypeofBottom,
    DataType, UnionAll, Union{Int,Float64}, Vector, Vector{Int}, Array, Tuple, Tuple{Int}, Tuple{Vararg{Int}},
    Integer, Real, Core.TypeEgal{Int}, Ref{Int}, AbstractVector, OPEN, Union{Tuple{Int},Tuple{String}},
    Tuple{Union{Int,String}}, NTuple{2}, Val, Pair{Int}]

# A type for a slot of the argument values `vals`, as a dispatch cache entry or a method could have.
function slot_for(g::Gen, @nospecialize(v))
    rng = g.rng
    r = rand(rng)
    v isa Type || return r < 0.6 ? typeof(v) : r < 0.75 ? Any : r < 0.9 ? supertype(typeof(v)) : Union{typeof(v),rt(g, 1)}
    Base.has_free_typevars(v) && return r < 0.4 ? Core.TypeEgal{v} : r < 0.7 ? Type : Type{<:Vector}
    return r < 0.3 ? Core.TypeEgal{v} : r < 0.4 ? Type{v} : r < 0.55 ? Type : r < 0.65 ? Any : r < 0.75 ? typeof(v) :
        r < 0.85 ? Type{<:v} : r < 0.92 ? Type{<:supertype_of(v)} : Union{Type{v},rt(g, 1)}
end
supertype_of(@nospecialize(v)) = v isa DataType && v !== Union{} ? supertype(v) : Any

function tm_case(g::Gen, s::Ser, id::Int, io::IO)
    rng = g.rng
    slots = Any[]
    for _ in 1:rand(rng, 2:5)
        a = rt(g, rand(rng, 1:2))
        push!(slots, a)
        rand(rng) < 0.6 && push!(slots, related(g, a))
    end
    rand(rng) < 0.3 && push!(slots, Type{Union{}}, rand(rng, (Core.TypeofBottom, Type{Type{Union{}}}, Type)))
    filter!(t -> t isa Type && t !== Union{}, slots)
    isempty(slots) && push!(slots, Any)
    offs = rand(rng) < 0.8 ? 0 : 1
    # argument values that some of the signatures are made from
    pool = Any[rand(rng, TM_ARGS) for _ in 1:rand(rng, 1:4)]
    vals() = Any[i == 0 ? (rand(rng) < 0.9 ? sin : rand(rng, pool)) : rand(rng, rand(rng) < 0.85 ? pool : TM_ARGS)
                 for i in 0:rand(rng, (0, 1, 1, 2, 2, 3))]
    es = EntrySpec[]
    small_tail = rand(rng) < 0.05 # many entries with only `Any` after the first arguments
    n = rand(rng, (1, 3, 6, 8, 9, 12, 16, 24))
    while length(es) < n
        sig = try
            r = rand(rng)
            if small_tail
                Tuple{typeof(sin), rand(rng, (Any, AbstractVector{Val{length(es)}}, Union{Int,Val{length(es)}})), Vararg{Any}}
            elseif r < 0.55
                ps = Any[slot_for(g, v) for v in vals()]
                r2 = rand(rng)
                r2 < 0.12 && push!(ps, Vararg{rand(rng) < 0.5 ? Any : rand(rng, slots)})
                r2 > 0.9 && (ps[end] = Vararg{ps[end]})
                Tuple{ps...}
            elseif r < 0.6 && !isempty(es)
                rand(rng, es).sig
            else
                signature(call_type(g, slots)...)
            end
        catch e
            e isa InterruptException && rethrow()
            continue
        end
        ok(sig) || continue
        guards = Any[]
        if rand(rng) < 0.12
            for _ in 1:rand(rng, 1:2)
                q = try Tuple{(slot_for(g, v) for v in vals())...} catch; continue end
                ok(q) && push!(guards, q)
            end
        end
        lo = rand(rng, (1, 1, 1, 2, 3)); hi = rand(rng) < 0.75 ? typemax(UInt) : UInt(rand(rng, 1:4))
        push!(es, EntrySpec(sig, guards, lo, hi))
    end
    world = UInt(rand(rng, 1:4))
    op = rand(rng, ("tm.sub", "tm.sub", "tm.eq", "tm.exact", "tm.exact", "tm.isect", "tm.isect"))
    args = vals()
    local q
    while true
        q = try
            r = rand(rng)
            r < 0.2 ? rand(rng, es).sig : r < 0.35 ? mutate(g, rand(rng, es).sig) :
                r < 0.7 ? Tuple{(v isa Type ? Core.TypeEgal{v} : typeof(v) for v in args)...} :
                signature(call_type(g, slots)...)
        catch e
            e isa InterruptException && rethrow()
            continue
        end
        ok(q) && break
    end
    # Only a cache lookup has a function with free type variables in its arguments.
    op != "tm.sub" && Base.has_free_typevars(q) && (op = "tm.sub")
    op == "tm.exact" && any(e -> e.sig isa UnionAll, es) && (es = filter(e -> !(e.sig isa UnionAll), es))
    isempty(es) && return tm_case(g, s, id, io)
    map = build(es, eachindex(es), offs)
    bottom = op == "tm.isect" && rand(rng, Bool); empty = rand(rng, Bool)
    exp = try
        if op == "tm.isect"
            v = intersections(map, q, world, offs, bottom, empty)
            "{\"list\":[" * join(["{\"val\":{\"long\":$i}},{\"bool\":$b}" for (i, b) in v], ",") * "]}"
        else
            i = op == "tm.exact" ? exact(map, args, world, offs) : by_type(map, q, world, offs, op == "tm.sub")
            i == 0 ? "{\"nothing\":true}" : "{\"val\":{\"long\":$i}}"
        end
    catch e
        "{\"err\":\"$(nameof(typeof(e)))\"}"
    end
    entries = ["{\"sig\":$(sval(s, e.sig)),\"g\":[" * join([sval(s, x) for x in e.guards], ",") *
               "],\"lo\":$(e.min),\"hi\":$(e.max)}" for e in es]
    extra = "\"es\":[" * join(entries, ",") * "],\"offs\":$offs,\"w\":$world,\"bs\":$bottom,\"eo\":$empty,\"args\":[" *
        join([sval(s, x) for x in args], ",") * "]"
    buf = IOBuffer()
    write_case(buf, s, id, op, "typeinf", [sval(s, q)], exp)
    lines = split(String(take!(buf)), '\n'; keepempty=false)
    foreach(l -> println(io, l), lines[1:end-1])
    println(io, "{", extra, ",", SubString(lines[end], 2))
    return (; op, q, es, offs, world, bottom, empty, args, exp)
end

# A slot `T` with `T<:Union{}` makes a tuple type without instances, for which nothing is promised.
empty_slot(@nospecialize(q)) = any(Base.unwrap_unionall(q).parameters) do p
    p isa Core.TypeofVararg && (p = Base.unwrapva(p))
    while p isa TypeVar; p = p.ub; end
    p === Union{}
end

function ok(@nospecialize(q))
    q isa Type || return false
    u = Base.unwrap_unionall(q)
    return u isa DataType && u <: Tuple && !isempty(u.parameters) && (q isa DataType || !Base.has_free_typevars(q))
end

# Compare the tree with a scan of the entries one by one.
function oracle(c)
    singles = [build(c.es, i:i, c.offs) for i in eachindex(c.es)]
    map = build(c.es, eachindex(c.es), c.offs)
    out = Tuple{String,Int,Int}[]
    check(name, tree, f) = begin
        scan = [i for (i, m) in enumerate(singles) if f(m) != 0]
        (tree == 0) == isempty(scan) && (tree == 0 || tree in scan) || push!(out, (name, tree, isempty(scan) ? 0 : scan[1]))
    end
    check("MISSED tm.sub", by_type(map, c.q, c.world, c.offs, true), m -> by_type(m, c.q, c.world, c.offs, true))
    if !Base.has_free_typevars(c.q)
        check("MISSED tm.eq", by_type(map, c.q, c.world, c.offs, false), m -> by_type(m, c.q, c.world, c.offs, false))
        v = sort!(first.(intersections(map, c.q, c.world, c.offs, false, true)))
        w = [i for (i, m) in enumerate(singles) if !isempty(intersections(m, c.q, c.world, c.offs, false, true))]
        v == w || empty_slot(c.q) || empty_slot(c.es[first(symdiff(v, w))].sig) || push!(out, ("MISSED tm.isect", 0, first(symdiff(v, w))))
    end
    if !any(e -> e.sig isa UnionAll, c.es)
        ex(m) = exact(m, c.args, c.world, c.offs)
        check("MISSED tm.exact", ex(map), ex)
        tt = Tuple{(v isa Type ? Core.TypeEgal{v} : typeof(v) for v in c.args)...}
        for (i, m) in enumerate(singles)
            (ex(m) == 0) == (by_type(m, tt, c.world, c.offs, true) == 0) || push!(out, ("EXACTSUB", ex(m), i))
        end
    end
    return out
end

function tm_main(args)
    opts = merge(Dict("oracle" => "0"), parse_args(args))
    n = parse(Int, opts["cases"]); seed = parse(Int, opts["seed"])
    g = Gen(Random.Xoshiro(seed), parse(Int, opts["depth"])); s = new_ser()
    Random.seed!(seed)
    casefile = tempname()
    cases = Any[]
    open(casefile, "w") do io
        for id in 1:n
            push!(cases, tm_case(g, s, id, io))
        end
    end
    if opts["oracle"] == "1"
        counts = Dict{String,Int}(); shown = Dict{String,Int}()
        found = Any[]
        for (id, c) in enumerate(cases), (name, tree, i) in oracle(c)
            counts[name] = get(counts, name, 0) + 1
            push!(found, (name, length(string(c.q, c.es[i == 0 ? 1 : i])), id, tree, i))
        end
        for (name, _, id, tree, i) in sort!(found)
            (shown[name] = get(shown, name, 0) + 1) > parse(Int, opts["show"]) && continue
            c = cases[id]
            println("$name case=$id tree=$tree scan=$i world=$(c.world)\n    q = ", occursin("exact", name) || name == "EXACTSUB" ? c.args : c.q,
                    "\n    e = ", i == 0 ? "" : c.es[i])
        end
        println("ORACLE ", counts)
        opts["exe"] == "none" && return 0
    end
    haskey(opts, "dump") && cp(casefile, opts["dump"]; force=true)
    out = read(pipeline(`$(opts["exe"])`, stdin=casefile), String)
    agree = 0; nolayout = 0; seen = 0; answered = 0; bad = Tuple{Int,String}[]
    for line in split(out, '\n'; keepempty=false)
        m = match(r"\"id\":(\d+)", line)
        m === nothing && (println("UNREADABLE ", first(line, 400)); continue)
        seen += 1
        if occursin("\"agree\":true", line)
            agree += 1; answered += 1
        elseif occursin(NOLAYOUT, line)
            nolayout += 1
        else
            answered += 1; push!(bad, (parse(Int, m[1]), line))
        end
    end
    sort!(bad; by=x -> length(string(cases[x[1]].es)))
    for (id, line) in first(bad, parse(Int, opts["show"]))
        c = cases[id]
        println("DISAGREE $id $(c.op) world=$(c.world) offs=$(c.offs) bottom=$(c.bottom) empty=$(c.empty)\n    q = $(c.q)\n    args = $(c.args)")
        foreach(((i, t),) -> println("    e$i = ", t.sig, " ", t.guards, " ", Int(t.min), ":", t.max == typemax(UInt) ? "inf" : Int(t.max)), enumerate(c.es))
        println("    ", first(line, 700))
    end
    for op in ("tm.sub", "tm.eq", "tm.exact", "tm.isect")
        cs = [c for c in cases if c.op == op]
        println(rpad(op, 9), " cases=", length(cs), " found=", count(c -> occursin("long", c.exp), cs))
    end
    println("SEED $seed CASES $n SEEN $seen NOLAYOUT $nolayout")
    println("AGREE $agree/$(n - nolayout)")
    rm(casefile)
    return isempty(bad) && seen == n && answered > 0 ? 0 : 1
end

abspath(PROGRAM_FILE) == @__FILE__() && exit(tm_main(Base.ARGS))
