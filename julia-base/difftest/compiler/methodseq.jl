# Differential test of method insertion, deletion, lookup and invalidation (JuliaLean/src/gf_c and
# gf_invalidation_c, for src/gf.c) against the pinned Julia (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/methodseq.jl --cases 20000 --seed 1
#
# Each case is a sequence of steps on a new `Core.MethodTable`: define a method, define one again
# with the same signature, delete one, look up a type in the current or an older world, or add a
# caller. A caller is a real `CodeInstance` without code. Its edges are those that inference writes
# for a lookup or an `invoke`, or an edge to an earlier caller, and it gets the same backedges.
#
# Compared for each lookup: the ambiguity flag, both world bounds, the methods in order with
# `fully_covers`, and `dispatch_status` of every `MethodInstance`. Compared after each change:
# `dispatch_status` and `interferences` of every method, `max_world` of every `CodeInstance`, and
# `dispatch_status` of every `MethodInstance`.
#
# The dispatch cache is emptied before and after each lookup, since the model has none. The lookups
# that write the edges of a caller can set METHOD_SIG_LATEST_ONLY, too: the case tells the model
# where that happened.
#
# The model has no object identity either, so no type is drawn that has two equal parts which are
# different objects (`has_copies`; COPIES in subtype.jl).
#
# NOLAYOUT is as in subtype.jl: the model gave no answer.
#
# Runs on 66a914b83c: seeds 1, 2 and 3 with 25000 cases each, 75000/75000 agree, NOLAYOUT 0. They
# have 195271 callers, 91911 of them invalidated, and 88590 deletions.

include(joinpath(@__DIR__, "subtype.jl"))
using .LatticeSer: obj, arr, jstr

const LOWERED = Base.code_lowered((x...) -> nothing)[1]
callee(x...) = nothing
caller(x...) = nothing

function define(mt, atypes::Vector{Any}, tvars::Vector{Any})
    n = length(atypes)
    ci = copy(LOWERED)
    ci.nargs = n
    ci.isva = atypes[n] isa Core.TypeofVararg
    ci.slotnames = Symbol[Symbol(:a, i) for i in 1:n]
    ci.slotflags = zeros(UInt8, n)
    ccall(:jl_method_def, Any, (Any, Any, Any, Any),
          Core.svec(Core.svec(atypes...), Core.svec(tvars...), LineNumberNode(1, :difftest)),
          mt, ci, @__MODULE__)::Method
end

const SLOTS = Any[Any, Integer, Real, Number, Int, Bool, String, Union{Int,String}, Union{Integer,String},
                  Union{Int,Bool}, Union{Real,String}, Signed, Union{Signed,Bool}, Type{Int}, Type{<:Integer}, Type]
const BOUNDS = Any[Any, Integer, Real, Union{Int,String}, Signed]

# The parts of a signature. Unions, a shared variable and a `Vararg` in overlapping slots give many
# ambiguous pairs, and triples for which `morespecific` is not transitive.
function parts(g::Gen, slots)
    rng = g.rng
    ps = Any[typeof(callee)]
    v = TypeVar(:T, rand(rng, BOUNDS))
    slot() = (r = rand(rng); r < 0.25 ? v : r < 0.3 ? Type{v} : r < 0.35 ? Union{v,String} : rand(rng, slots))
    for _ in 1:rand(rng, (1, 1, 1, 2, 2, 3))
        push!(ps, slot())
    end
    r = rand(rng)
    if r < 0.4
        push!(ps, Vararg{slot()})
    elseif r < 0.5
        ps[end] = Vararg{ps[end]}
    end
    return ps, any(p -> Base.has_typevar(p, v), ps) ? Any[v] : Any[]
end
# `cache_insert` compares types by identity. The model has none, so such a lookup counts as one that
# does not go into the cache.
is_copy(@nospecialize(a), @nospecialize(b)) = a === b &&
    ccall(:jl_value_ptr, Ptr{Cvoid}, (Any,), a) != ccall(:jl_value_ptr, Ptr{Cvoid}, (Any,), b)

# Two equal parts of `t` are different objects. `jl_type_intersection` then introduces two variables
# where it needs one for the same object, which the model cannot tell apart.
function has_copies(@nospecialize(t), seen=Any[])
    if !(t isa TypeVar) && !Base.has_free_typevars(t)
        any(x -> is_copy(x, t), seen) && return true
        push!(seen, t)
    end
    return any(c -> has_copies(c, seen), children(t))
end

signature(ps, tvs) = isempty(tvs) ? Tuple{ps...} : UnionAll(tvs[1], Tuple{ps...})

function query(g::Gen, slots, ms)
    rng = g.rng
    r = rand(rng)
    if r < 0.5
        n = rand(rng, 1:3)
        t = Tuple{typeof(callee),(rand(rng, (Int, Int, Int, Bool, String, Float64, Core.TypeEgal{Int})) for _ in 1:n)...}
    elseif r < 0.6 && !isempty(ms)
        t = rand(rng, ms).sig
    elseif r < 0.7 && !isempty(ms)
        t = mutate(g, rand(rng, ms).sig)
    else
        t = signature(parts(g, slots)...)
    end
    u = Base.unwrap_unionall(t)
    t isa Type && u isa DataType && u <: Tuple && !Base.has_free_typevars(t) &&
        length(u.parameters) > 0 && u.parameters[1] === typeof(callee) && !has_copies(t) ||
        return query(g, slots, ms)
    return t
end

world_counter() = ccall(:jl_get_world_counter, UInt, ())

function lookup(mt, @nospecialize(q), lim, amb, world)
    lo = Ref(typemin(UInt)); hi = Ref(typemax(UInt)); flag = Ref{Int32}(0)
    @atomic mt.cache.cache = nothing
    r = ccall(:jl_matching_methods, Any, (Any, Any, Cint, Cint, UInt, Ptr{UInt}, Ptr{UInt}, Ptr{Int32}),
              q, mt, lim, amb, world, lo, hi, flag)
    @atomic mt.cache.cache = nothing
    return r === nothing ? nothing : Vector{Any}(r), lo[], hi[], flag[] != 0
end


mutable struct Seq
    mt::Core.MethodTable
    w0::UInt                 # the world before the first change
    ms::Vector{Method}
    live::Vector{Method}
    mis::Vector{Core.MethodInstance}
    known::Int               # the number of `mis` that the model has
    cis::Vector{Core.CodeInstance}
    dummies::Vector{Method}
    steps::Vector{String}
    out::Vector{String}
    log::Vector{String}
end

world(q::Seq, w::UInt) = w == typemax(UInt) ? "\"max\"" : string(w <= q.w0 ? 0 : w - q.w0)

function state(q::Seq)
    ids = IdDict{Any,Int}(m => i - 1 for (i, m) in enumerate(q.ms))
    mjson(m) = arr(string.(Int[m.dispatch_status; [ids[m.interferences[k]] for k in 1:length(m.interferences)
                                                    if isassigned(m.interferences, k)]]))
    return arr([arr(map(mjson, q.ms)), arr([world(q, c.max_world) for c in q.cis]),
                arr([string(Int(mi.dispatch_status)) for mi in q.mis])])
end

function latest!(q::Seq, before)
    # an instance that this step adds is written with its status at the end of the step
    for (i, b) in enumerate(before[1:q.known])
        if q.mis[i].dispatch_status != b
            push!(q.steps, obj("t" => jstr("latest"), "mi" => string(i - 1)))
        end
    end
end

function change!(q::Seq, f)
    w = world_counter()
    f()
    world_counter() == w + 1 || error("the world changed more than once")
    push!(q.out, state(q))
end

function mi_index!(q::Seq, s, new, mi::Core.MethodInstance)
    i = findfirst(x -> x === mi, q.mis)
    i === nothing || return i - 1
    push!(q.mis, mi)
    push!(new, mi)
    return length(q.mis) - 1
end

function mi_json(q::Seq, s, mi::Core.MethodInstance)
    m = findfirst(x -> x === mi.def, q.ms)
    return obj("m" => string(m === nothing ? -1 : m - 1), "d" => sval(s, mi.def.sig), "s" => sval(s, mi.specTypes),
               "st" => string(Int(mi.dispatch_status)))
end

specialize(m::Core.MethodMatch) = ccall(:jl_specializations_get_linfo, Ref{Core.MethodInstance}, (Any, Any, Any),
                                        m.method, m.spec_types, m.sparams)

# The edges of a call of type `t`, as `add_edges_impl` in Compiler/src/stmtinfo.jl writes them.
function call_edges!(g::Gen, q::Seq, s, new, edges, js, backs, @nospecialize(t))
    before = [mi.dispatch_status for mi in q.mis]
    ms, _, _, amb = lookup(q.mt, t, -1, false, world_counter())
    latest!(q, before)
    length(ms) > 8 && return
    covers = any(m -> m.fully_covers, ms)
    st = sval(s, t)
    if !covers
        push!(edges, t, Core.methodtable)
        push!(js, obj("k" => jstr("missing"), "s" => st))
        push!(backs, () -> c -> ccall(:jl_method_table_add_backedge, Cvoid, (Any, Any), t, c))
    end
    amb |= rand(g.rng) < 0.05 # an edge may keep the mark longer than it has to
    mark() = amb && (push!(edges, Core.PossiblyAmbiguous()); push!(js, obj("k" => jstr("ambig"))))
    callees = map(specialize, ms)
    if !(length(ms) == 1 && covers && callees[1].specTypes === ms[1].spec_types)
        mark()
        n = covers ? length(ms) : -length(ms)
        push!(edges, n, t)
        push!(js, obj("k" => jstr("count"), "n" => string(n), "s" => st))
    else
        mark()
    end
    for mi in callees
        push!(edges, mi)
        push!(js, obj("k" => jstr("mi"), "i" => string(mi_index!(q, s, new, mi))))
        push!(backs, () -> c -> ccall(:jl_method_instance_add_backedge, Cvoid, (Any, Any, Any), mi, nothing, c))
    end
end

function invoke_edge!(q::Seq, s, new, edges, js, backs, @nospecialize(t))
    before = [mi.dispatch_status for mi in q.mis]
    ms, _, _, amb = lookup(q.mt, t, -1, false, world_counter())
    latest!(q, before)
    length(ms) == 1 && !amb && ms[1].fully_covers || return
    mi = specialize(ms[1])
    push!(edges, t, mi)
    push!(js, obj("k" => jstr("invoke"), "s" => sval(s, t), "i" => string(mi_index!(q, s, new, mi))))
    push!(backs, () -> c -> ccall(:jl_method_instance_add_backedge, Cvoid, (Any, Any, Any), mi, t, c))
end

function add_caller!(g::Gen, q::Seq, s, slots)
    rng = g.rng
    isempty(q.dummies) && return
    edges = Any[]; js = String[]; new = Core.MethodInstance[]; backs = Any[]
    for _ in 1:rand(rng, (1, 1, 1, 2, 3))
        r = rand(rng)
        valid = findall(c -> c.max_world == typemax(UInt), q.cis)
        if r < 0.75
            call_edges!(g, q, s, new, edges, js, backs, query(g, slots, q.live))
        elseif r < 0.9 || isempty(valid)
            invoke_edge!(q, s, new, edges, js, backs, query(g, slots, q.live))
        else
            i = rand(rng, valid); c0 = q.cis[i]
            push!(edges, c0)
            push!(js, obj("k" => jstr("ci"), "i" => string(i - 1)))
            push!(backs, () -> c -> ccall(:jl_method_instance_add_backedge, Cvoid, (Any, Any, Any), c0.def, nothing, c))
        end
    end
    if isempty(edges)
        q.known = length(q.mis)
        isempty(new) && return
    end
    m = popfirst!(q.dummies)
    mi = ccall(:jl_specializations_get_linfo, Ref{Core.MethodInstance}, (Any, Any, Any), m, m.sig, Core.svec())
    ci = Core.CodeInstance(mi, nothing, Any, Any, nothing, nothing, Int32(0), world_counter(), typemax(UInt),
                           UInt32(0), nothing, nothing, Core.svec(edges...))
    ccall(:jl_mi_cache_insert, Cvoid, (Any, Any), mi, ci)
    push!(q.cis, ci)
    foreach(b -> b()(ci), backs)
    k = mi_index!(q, s, new, mi)
    push!(q.steps, obj("t" => jstr("caller"), "mis" => arr([mi_json(q, s, mi) for mi in new]), "mi" => string(k), "edges" => arr(js)))
    q.known = length(q.mis)
    push!(q.log, "caller $(length(q.cis) - 1): edges $(join(map(e -> e isa Core.MethodTable ? "missing" : string(e), edges), ", "))")
    return
end

function gen_seq(g::Gen, s::Ser, id::Int, io::IO)
    rng = g.rng
    slots = rand(rng, SLOTS, rand(rng, 2:6))
    rand(rng) < 0.3 && append!(slots, filter!(t -> t isa Type && t !== Union{}, Any[rt(g, 1) for _ in 1:2]))
    new_table(name) = ccall(:jl_new_method_table, Any, (Any, Any), name, @__MODULE__)
    dmt = new_table(:callers)
    dummies = Method[define(dmt, Any[typeof(caller), Val{k}], Any[]) for k in 1:6]
    q = Seq(new_table(:table), world_counter(), [], [], [], 0, [], dummies, [], [], [])
    for _ in 1:rand(rng, 4:22)
        r = rand(rng)
        if r < 0.38 || isempty(q.live)
            ps, tvs = parts(g, slots)
            any(has_copies, ps) && continue
            before = world_counter()
            m = try define(q.mt, ps, tvs) catch e
                e isa Union{TypeError,ErrorException,ArgumentError} || rethrow()
                world_counter() == before || rethrow()
                continue
            end
        elseif r < 0.45
            t = rand(rng, q.live).sig; tvs = Any[]
            while t isa UnionAll
                push!(tvs, t.var); t = t.body
            end
            m = define(q.mt, Any[t.parameters...], tvs)
        elseif r < 0.55
            m = popat!(q.live, rand(rng, eachindex(q.live)))
            i = findfirst(x -> x === m, q.ms) - 1
            change!(q, () -> Base.delete_method(m))
            push!(q.steps, obj("t" => jstr("del"), "m" => string(i)))
            push!(q.log, "delete $i")
            continue
        elseif r < 0.8
            add_caller!(g, q, s, slots)
            continue
        else
            t = query(g, slots, q.live)
            w = rand(rng, Bool) ? world_counter() : rand(rng, q.w0+1:world_counter())
            lim = rand(rng, (-1, -1, -1, 0, 1, 2, 3)); amb = rand(rng, Bool)
            # `ml_matches` can add to the cache and then give up on the limit, which is not modelled
            lim == 0 && Base.isdispatchtuple(t) && (lim = 1)
            ids = IdDict{Any,Int}(m => i - 1 for (i, m) in enumerate(q.ms))
            ms, lo, hi, flag = lookup(q.mt, t, lim, amb, w)
            push!(q.out, ms === nothing ? arr(["null", world(q, lo), world(q, hi)]) :
                  arr([string(flag), world(q, lo), world(q, hi),
                       (arr([string(ids[m.method]), m.fully_covers ? "1" : "0"]) for m in ms)...]))
            push!(q.steps, obj("t" => jstr("look"), "q" => sval(s, t), "lim" => string(lim), "amb" => string(amb), "w" => world(q, w),
                              "dt" => string(Base.isdispatchtuple(t) && !any(mi -> is_copy(mi.specTypes, t), q.mis))))
            push!(q.log, "lookup $t lim=$lim amb=$amb world=$(world(q, w)) -> $(q.out[end])")
            push!(q.out, arr([string(Int(mi.dispatch_status)) for mi in q.mis]))
            continue
        end
        push!(q.ms, m); push!(q.live, m)
        push!(q.steps, obj("t" => jstr("def"), "sig" => sval(s, m.sig)))
        push!(q.out, state(q)); push!(q.log, "define $(length(q.ms) - 1): $(m.sig)")
        m.primary_world == q.w0 + count(x -> startswith(x, "define") || startswith(x, "delete"), q.log) || error("unexpected world")
    end
    # the edges to missing methods are in the global table
    ccall(:jl_eqtable_pop, Any, (Any, Any, Any, Ptr{Cint}), Core.methodtable.backedges, typeof(callee).name, nothing, C_NULL)
    exp = obj("json" => arr(q.out))
    buf = IOBuffer()
    write_case(buf, s, id, "gfs.seq", "typeinf", String[], exp)
    lines = split(String(take!(buf)), '\n'; keepempty=false)
    foreach(l -> println(io, l), lines[1:end-1])
    println(io, "{\"steps\":", arr(q.steps), ",", SubString(lines[end], 2))
    return q
end

function seq_main(args=ARGS)
    opts = parse_args(args)
    n = parse(Int, opts["cases"]); seed = parse(Int, opts["seed"])
    g = Gen(Random.Xoshiro(seed), 2); s = new_ser()
    casefile = tempname()
    logs = Dict{Int,String}(); stats = zeros(Int, 5)
    fixed = Base.get_world_counter()
    open(casefile, "w") do io
        for id in 1:n
            q = Base.invoke_in_world(fixed, gen_seq, g, s, id, io)::Seq
            logs[id] = join(q.log, "\n    ") * "\n    exp " * join(q.out, "\n        ")
            stats .+= (length(q.out), length(q.cis), count(c -> c.max_world != typemax(UInt), q.cis),
                       length(q.ms) - length(q.live), count(x -> occursin("lookup", x) && occursin("-> [true", x), q.log))
        end
    end
    haskey(opts, "dump") && cp(casefile, opts["dump"]; force=true)
    out = read(pipeline(`$(opts["exe"])`, stdin=casefile), String)
    agree = 0; nolayout = 0; seen = 0; bad = Tuple{Int,String}[]
    for line in split(out, '\n'; keepempty=false)
        m = match(r"\"id\":(\d+)", line)
        m === nothing && (println("UNREADABLE ", first(line, 400)); continue)
        seen += 1
        if occursin("\"agree\":true", line)
            agree += 1
        elseif occursin(NOLAYOUT, line)
            nolayout += 1
        else
            push!(bad, (parse(Int, m[1]), line))
        end
    end
    sort!(bad; by=x -> length(logs[x[1]]))
    for (id, line) in first(bad, parse(Int, opts["show"]))
        println("DISAGREE $id\n    ", logs[id], "\n    ", first(line, 3000))
    end
    println("RESULTS $(stats[1]) CALLERS $(stats[2]) INVALIDATED $(stats[3]) DELETED $(stats[4]) AMBIGUOUS $(stats[5])")
    println("SEED $seed CASES $n ANSWERED $seen NOLAYOUT $nolayout")
    println("AGREE $agree/$(n - nolayout)")
    rm(casefile)
    return isempty(bad) && seen == n && agree > 0 ? 0 : 1
end

abspath(PROGRAM_FILE) == @__FILE__() && exit(seq_main())
