# Differential test of the Lean model of Compiler/src/stmtinfo.jl (JuliaLean/Compiler/src/
# stmtinfo.lean) against Julia 66a914b83c971861d1ff169732955a965a517586.
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/edges.jl --cases 30000 --seed 1
#
# Builds a small method table in fresh modules, whose signatures come in groups that are `==` but
# not `===` and in groups with the same `edge_sig_hash`. The match lists of the CallInfos come from
# real lookups (`Compiler.findall`), so `fullmatch` and the methods are what inference would get;
# the ambiguity flag, code instances, results and proofs are random. The start list of a case is
# empty, made by earlier random `add_edges!` calls (the lists inference makes), or a random
# sequence of items (lists it never makes, such as a cut-off group). Other CallInfos are taken from
# the inferred IR of real functions.
#
# Ops: e.one (add_one_edge!), e.invoke (add_invoke_edge!), e.inline (add_inlining_edge!), e.proof
# (add_inference_proof!), e.find (find_encoded_lookup), e.missing (has_missing_edge), e.match
# (_add_edges_impl on a MethodMatchInfo, with and without `seen`), e.info (add_edges! on every
# CallInfo type), e.compute (compute_edges! on a real InferenceState with set `edges` and
# `stmt_info`), e.record (record_invoke_edge!), e.mat (materialize_inference_edges on lists with
# nested and shared proofs), e.back (ForwardToBackedgeIterator).
#
# Runs (2026-12-24, Julia fde6b21ac5):
#   seed 1, 30000 cases: AGREE 30000/30000
#   seed 2, 30000 cases: AGREE 30000/30000
#   seed 3, 30000 cases: AGREE 30000/30000
# Run again on the same day with the final model, same seeds: the same result.
#
# Runs, 2026-12-26, compilerdiff at the 66a914b model, Julia 1.15.0-DEV.1496 66a914b83c:
#   seed 1, 30000 cases: AGREE 30000/30000
#   seed 2, 30000 cases: AGREE 30000/30000

include(joinpath(@__DIR__, "common.jl"))
using .LatticeSer
using Random

const LS = LatticeSer
const obj = LS.obj
const arr = LS.arr
const jbool = LS.jbool
const CI = Core.CodeInstance
const MI = Core.MethodInstance
const WR = CC.WorldRange
const TALLY = Dict{String,Int}()
tally!(k) = (TALLY[k] = get(TALLY, k, 0) + 1; nothing)

function parse_args(args)
    opts = Dict("cases" => "2000", "seed" => "1", "exe" => joinpath(@__DIR__, "..", "..",
                ".lake", "build", "bin", "compilerdiff"), "show" => "20")
    for i in 1:2:length(args)
        startswith(args[i], "--") || error("bad arg $(args[i])")
        opts[args[i][3:end]] = args[i+1]
    end
    return opts
end

# ---------------------------------------------------------------- encodings

# One per case: the objects the case mentions, with what the edge functions read from them.
mutable struct Env
    ser::Ser
    done::IdDict{Any,Nothing}
    ci::Vector{String}
    mi::Vector{String}
    m::Vector{String}
    p::Vector{String}
    types::Vector{Any}
    todo::Vector{Any}
end
Env(ser) = Env(ser, IdDict{Any,Nothing}(), String[], String[], String[], String[], Any[], Any[])

function oid!(E::Env, @nospecialize(x))
    if !haskey(E.done, x)
        E.done[x] = nothing
        push!(E.todo, x)
    end
    return string(LS.objid!(E.ser, x))
end

function edge(E::Env, @nospecialize(x))
    x isa Int && return arr(["\"n\"", string(x)])
    x isa Core.PossiblyAmbiguous && return "[\"a\",0]"
    x isa Core.MethodTable && return "[\"M\",0]"
    k = x isa CI ? "c" : x isa MI ? "i" : x isa Method ? "m" : x isa Core.Binding ? "b" :
        x isa CC.LocalInferenceProof ? "p" : x isa Type ? "t" : error("edge $(typeof(x))")
    return arr(["\"$k\"", oid!(E, x)])
end
edges(E::Env, xs) = arr([edge(E, x) for x in xs])
orn(f, x) = x === nothing ? "null" : f(x)

function result(E::Env, r)
    r isa CC.LocalInferenceResult && return arr(["null", edge(E, r.proof)])
    return arr([orn(c -> oid!(E, c), r.edge), orn(p -> edge(E, p), r.proof)])
end

match_(E::Env, m::Core.MethodMatch) =
    arr([oid!(E, m.method), oid!(E, m.spec_types), oid!(E, CC.specialize_method(m))])

minfo(E::Env, i::CC.MethodMatchInfo) =
    obj("r" => arr([match_(E, m) for m in i.results]), "amb" => jbool(CC.any_ambig(i)),
        "at" => oid!(E, i.atype), "full" => jbool(i.fullmatch),
        "e" => arr([orn(c -> oid!(E, c), c) for c in i.edges]),
        "nmi" => arr([jbool(b) for b in i.needs_mi_edges]),
        "cr" => arr([orn(r -> result(E, r), r) for r in i.call_results]))

node(k, xs...) = arr(["\"$k\"", xs...])
invoke_(E, k, i) = node(k, orn(c -> oid!(E, c), i.edge), match_(E, i.match),
                        orn(r -> result(E, r), i.result), oid!(E, i.atype), jbool(i.needs_mi_edge))

function info(E::Env, @nospecialize(i))
    i isa CC.NoCallInfo && return node("none")
    i isa CC.MethodMatchInfo && return node("match", minfo(E, i))
    i isa CC.UnionSplitInfo && return node("split", arr([minfo(E, x) for x in i.split]))
    i isa CC.MethodResultPure && return node("pure", info(E, i.info))
    i isa CC.ApplyCallInfo && return node("apply", info(E, i.call),
        arr([a === nothing ? "null" : arr([info(E, c.info) for c in a.each]) for a in i.arginfo]))
    i isa CC.UnionSplitApplyCallInfo && return node("usapply", arr([info(E, x) for x in i.infos]))
    i isa CC.InvokeCICallInfo && return node("invokeci", oid!(E, i.edge))
    i isa CC.InvokeCallInfo && return invoke_(E, "invoke", i)
    i isa CC.OpaqueClosureCallInfo && return node("oc", orn(c -> oid!(E, c), i.edge),
        match_(E, i.match), orn(r -> result(E, r), i.result), jbool(i.needs_mi_edge))
    i isa CC.OpaqueClosureCreateInfo && return node("occreate", info(E, i.unspec.info))
    i isa CC.ReturnTypeCallInfo && return node("rt", info(E, i.info))
    i isa CC.FinalizerInfo && return node("fin", info(E, i.info))
    i isa CC.ModifyOpInfo && return node("modify", info(E, i.info))
    i isa CC.TaskCallInfo && return node("task", info(E, i.info))
    i isa CC.GlobalAccessInfo && return node("global", oid!(E, i.b))
    if i isa CC.VirtualMethodMatchInfo
        x = i.info
        x isa CC.MethodMatchInfo && return node("vmatch", minfo(E, x))
        x isa CC.UnionSplitInfo && return node("vsplit", arr([minfo(E, y) for y in x.split]))
        return invoke_(E, "vinvoke", x)
    end
    error("CallInfo $(typeof(i))")
end

# Rows for every object the case mentions, and for the objects those rows mention.
function env(E::Env)
    while !isempty(E.todo)
        x = pop!(E.todo)
        id = string(LS.objid!(E.ser, x))
        if x isa CI
            push!(E.ci, arr([id, oid!(E, CC.get_ci_mi(x))]))
        elseif x isa MI
            push!(E.mi, arr([id, oid!(E, x.def), oid!(E, x.specTypes)]))
        elseif x isa Method
            push!(E.m, arr([id, oid!(E, x.sig)]))
        elseif x isa CC.LocalInferenceProof
            push!(E.p, arr([id, edges(E, x.edges)]))
        elseif x isa Type
            push!(E.types, x)
        end
    end
    ty = String[]
    reps = Any[]
    for t in E.types
        k = findfirst(r -> r == t, reps)
        k === nothing && (push!(reps, t); k = length(reps))
        push!(ty, arr([string(LS.objid!(E.ser, t)), string(CC.edge_sig_hash(t)), string(k)]))
    end
    return obj("ci" => arr(E.ci), "mi" => arr(E.mi), "m" => arr(E.m), "p" => arr(E.p), "ty" => arr(ty))
end

function write_edges(io, E::Env, id, op, args, exp)
    println(io, obj("id" => string(id), "op" => "\"$op\"", "a" => arr(args), "env" => env(E), "exp" => exp))
    return op
end

function outcome(f)
    try
        return obj("json" => f())
    catch e
        e isa InterruptException && rethrow()
        tally!("throws " * string(nameof(typeof(e))))
        return obj("err" => LS.jstr(string(nameof(typeof(e)))))
    end
end

# ---------------------------------------------------------------- the pool

struct Pool
    sigs::Vector{Any}             # call signatures
    lookups::Vector{Any}          # (signature, MethodLookupResult, fullmatch)
    matches::Vector{Any}
    mis::Vector{MI}
    cis::Vector{CI}
    methods::Vector{Method}
    bindings::Vector{Core.Binding}
    world::UInt
    real::Vector{Any}             # `stmt_info` lists of real functions
    frame::Any                    # a scratch InferenceState
end

argtypes_() = Any[Int, Float64, String, Integer, Real, Any, Union{Int,Missing}, Union{Missing,Int},
    Union{Int,String}, Vector{T} where T, Vector{S} where S, Vector{T} where T<:Real,
    Vector{S} where S<:Real, Tuple{Union{Int,Missing}}, Tuple{Union{Missing,Int}}, Type{Int},
    Val{Union{Int,Missing}}, Val{1}, Vector{Int}, Union{Int,Missing,String}]

newci(mi) = CI(mi, nothing, Any, Any, nothing, nothing, Int32(0), UInt(1), typemax(UInt), UInt32(0),
               nothing, nothing, Core.svec())

module Src
    @noinline id(@nospecialize x) = x
    a(x) = x + 1
    b(x::Vector{Any}) = (r = 0; for y in x; r += length(string(y)); end; r)
    c(x, y) = (x..., y...)
    d(r) = invoke(id, Tuple{Any}, r[])
    e(x::Union{Int,Float64,String}) = id(x) isa Int ? sin(1.0) : cos(x === nothing ? 1 : 2.0)
    f(x) = Base.promote_op(+, typeof(x), Int)
    g(x) = (t = Threads.@spawn a(x); fetch(t))
    mutable struct M; @atomic x::Int; end
    h(m::M) = @atomic m.x += 1
    fin(m::M) = (m2 = M(m.x); finalizer(identity, m2); m2.x)
    oc(x) = (Base.Experimental.@opaque y -> y + x)(1)
    k(s::Symbol) = getglobal(Src, s)
    z = 1
    kk() = (Core.getglobal(Src, :z), sum(i -> i^2, 1:10))
    l(x::Any) = x == 1 || x < 2
    n(x::Tuple{Vararg{Int}}, y::Vector{Any}) = max(x..., y...)
    o(x::Union{Tuple{Int},Tuple{Int,Int}}) = +(x...)
    p(d::Dict{String,Any}) = (d["a"] = 1; sprint(show, d))
end

function real_infos(world)
    out = Any[]
    add(@nospecialize(f), @nospecialize(tt)) = for (ir, _) in Base.code_ircode(f, tt; optimize_until="CC: CONVERT")
        ir isa CC.IRCode || continue
        infos = CC.CallInfo[ir.stmts[i][:info] for i in 1:length(ir.stmts)]
        any(i -> !(i isa CC.NoCallInfo), infos) && push!(out, infos)
    end
    for n in names(Src; all=true)
        f = getglobal(Src, n)
        f isa Function || continue
        for m in methods(f)
            add(f, Tuple{fieldtypes(Base.unwrap_unionall(m.sig))[2:end]...})
        end
    end
    add(Src.a, Tuple{Int}); add(Src.c, Tuple{Tuple{Int,Int},Vector{Any}}); add(Src.oc, Tuple{Int})
    for (f, tt) in ((sort, (Vector{Any},)), (print, (IO, Any)), (join, (Vector{Any}, String)),
                    (Base.show, (IO, Dict{Any,Any})), (string, (Any, Any)), (parse, (Type{Int}, String)),
                    (sum, (Vector{Any},)), (map, (Function, Vector{Any})), (Base.replace, (String, Pair{String,String})),
                    (Base.require, (Module, Symbol)), (collect, (Any,)), (maximum, (Vector{Union{Int,Missing}},)),
                    (Base.print_matrix, (IO, Matrix{Any})), (split, (String, Char)), (hash, (Any, UInt)))
        add(f, Tuple{tt...})
    end
    return out
end

function build_pool(rng)
    M = Module(:EdgePool)
    fs = Any[Core.eval(M, :(function $(Symbol(:f, i)) end; $(Symbol(:f, i)))) for i in 1:4]
    ats = argtypes_()
    for f in fs, _ in 1:rand(rng, 2:5)
        n = rand(rng, 1:2)
        T = [rand(rng, ats) for _ in 1:n]
        Core.eval(M, :(function (::$(typeof(f)))($((:($(Symbol(:x, k))::$(T[k])) for k in 1:n)...)); $n; end))
    end
    world = Base.get_world_counter()
    interp = CC.NativeInterpreter(world)
    P = Pool(Any[], Any[], Any[], MI[], CI[], Method[], Core.Binding[], world, real_infos(world), nothing)
    for f in fs
        append!(P.methods, methods(f))
        for n in 1:2, _ in 1:12
            push!(P.sigs, Tuple{typeof(f), (rand(rng, ats) for _ in 1:n)...})
        end
        # the signatures of the methods, and equal ones with new variables
        for m in methods(f)
            push!(P.sigs, m.sig)
        end
    end
    for s in P.sigs
        r = CC.findall(s, CC.method_table(interp); limit=-1)
        r === nothing && continue
        push!(P.lookups, (s, r, any(m -> m.fully_covers, r)))
        append!(P.matches, r)
    end
    for m in P.matches
        mi = CC.specialize_method(m)
        any(x -> x === mi, P.mis) && continue
        push!(P.mis, mi)
        for _ in 1:rand(rng, 0:3); push!(P.cis, newci(mi)); end
    end
    Core.eval(M, :(global g1 = 1; global g2 = 2; global g3 = 3))
    for n in (:g1, :g2, :g3)
        push!(P.bindings, convert(Core.Binding, GlobalRef(M, n)))
    end
    mi = CC.specialize_method(only(methods(Src.a)), Tuple{typeof(Src.a),Int}, Core.svec())
    frame = CC.InferenceState(CC.InferenceResult(mi, CC.typeinf_lattice(interp)), CC.CACHE_MODE_LOCAL, interp)
    return Pool(P.sigs, P.lookups, P.matches, P.mis, P.cis, P.methods, P.bindings, world, P.real, frame)
end

# ---------------------------------------------------------------- random objects

sizes(rng) = rand(rng) < 0.7 ? rand(rng, 1:4) : rand(rng, 1:12)

# A proof for the results. Its edges are ones inference makes; proofs can share and nest.
function gen_proof(rng, P, depth=0; wild=false)
    if !isempty(PROOFS) && rand(rng) < 0.4
        return rand(rng, PROOFS)
    end
    es = wild ? wild_list(rng, P, depth + 1) : gen_list(rng, P, depth + 1)
    p = CC.LocalInferenceProof(WR(UInt(1), UInt(1)), Core.svec(es...))
    push!(PROOFS, p)
    return p
end
const PROOFS = Any[]

function gen_result(rng, P, mi, depth)
    rand(rng) < 0.7 && return nothing
    own = [c for c in P.cis if CC.get_ci_mi(c) === mi]
    e = isempty(own) || rand(rng) < 0.2 ? nothing : rand(rng, own)
    proof = depth < 3 && rand(rng) < 0.5 ? gen_proof(rng, P, depth) :
        rand(rng) < 0.3 ? rand(rng, P.cis) : nothing
    e === nothing && proof === nothing && return nothing
    return CC.ConcreteResult(e, CC.Effects(); proof)
end

function gen_mminfo(rng, P, depth=0; wrong=true)
    s, r, full = rand(rng, P.lookups)
    rand(rng) < 0.15 && (s = rand(rng, P.sigs))
    ms = Any[m for m in r]
    wrong && rand(rng) < 0.05 && push!(ms, rand(rng, P.matches))
    wrong && rand(rng) < 0.05 && (full = !full)
    length(ms) > 6 && resize!(ms, 6)
    lk = CC.MethodLookupResult(ms, WR(UInt(1), typemax(UInt)), rand(rng) < 0.25)
    info = CC.MethodMatchInfo(lk, Core.methodtable, s, full)
    for i in eachindex(ms)
        mi = CC.specialize_method(ms[i])
        own = [c for c in P.cis if CC.get_ci_mi(c) === mi]
        !isempty(own) && rand(rng) < 0.5 && (info.edges[i] = rand(rng, own))
        wrong && rand(rng) < 0.01 && (info.edges[i] = rand(rng, P.cis))
        info.needs_mi_edges[i] = rand(rng) < 0.2
        info.call_results[i] = gen_result(rng, P, mi, depth)
    end
    return info
end

function gen_one(rng, P, depth)
    m = rand(rng, P.matches)
    mi = CC.specialize_method(m)
    own = [c for c in P.cis if CC.get_ci_mi(c) === mi]
    e = isempty(own) || rand(rng) < 0.4 ? nothing : rand(rng, own)
    return m, e, gen_result(rng, P, mi, depth)
end
gen_invoke(rng, P, depth) = ((m, e, r) = gen_one(rng, P, depth);
    CC.InvokeCallInfo(e, m, r, rand(rng, Bool) ? m.method.sig : rand(rng, P.sigs), rand(rng) < 0.2))
gen_split(rng, P, depth) = CC.UnionSplitInfo([gen_mminfo(rng, P, depth) for _ in 1:rand(rng, 1:3)])
meta(i) = CC.CallMeta(Any, Any, CC.Effects(), i)

function gen_info(rng, P, depth=0)
    k = depth > 2 ? rand(rng, 1:6) : rand(rng, 1:17)
    k <= 2 && return gen_mminfo(rng, P, depth)
    k == 3 && return gen_split(rng, P, depth)
    k == 4 && return gen_invoke(rng, P, depth)
    k == 5 && return CC.GlobalAccessInfo(rand(rng, P.bindings))
    if k == 6 || k == 7
        m, e, r = gen_one(rng, P, depth)
        i = CC.OpaqueClosureCallInfo(e, m, r, rand(rng) < 0.3)
        return k == 6 ? i : CC.OpaqueClosureCreateInfo(meta(i))
    end
    k == 8 && return CC.InvokeCICallInfo(rand(rng, P.cis))
    k == 9 && return CC.MethodResultPure(gen_info(rng, P, depth + 1))
    k == 10 && return CC.ReturnTypeCallInfo(gen_info(rng, P, depth + 1))
    k == 11 && return CC.FinalizerInfo(gen_info(rng, P, depth + 1), CC.Effects())
    k == 12 && return CC.ModifyOpInfo(gen_info(rng, P, depth + 1))
    k == 13 && return CC.TaskCallInfo(gen_info(rng, P, depth + 1))
    if k == 14 || k == 15
        a() = CC.ApplyCallInfo(gen_info(rng, P, depth + 1), CC.MaybeAbstractIterationInfo[
            rand(rng, Bool) ? nothing : CC.AbstractIterationInfo(
                CC.CallMeta[meta(gen_info(rng, P, depth + 1)) for _ in 1:rand(rng, 0:2)], true)
            for _ in 1:rand(rng, 0:2)])
        return k == 14 ? a() : CC.UnionSplitApplyCallInfo([a() for _ in 1:rand(rng, 1:2)])
    end
    k == 16 && return CC.NoCallInfo()
    x = rand(rng, 1:3)
    return CC.VirtualMethodMatchInfo(x == 1 ? gen_mminfo(rng, P, depth) :
                                     x == 2 ? gen_split(rng, P, depth) : gen_invoke(rng, P, depth))
end

# A list that inference makes.
function gen_list(rng, P, depth=0; n=sizes(rng))
    es = Any[]
    for _ in 1:n
        # a wrong code instance stops `add_edges!` in the middle of a group
        new = copy(es)
        try
            CC.add_edges!(new, gen_info(rng, P, depth))
            es = new
        catch e
            e isa AssertionError || rethrow()
        end
    end
    return es
end

function gen_item(rng, P, depth; proofs=true)
    k = rand(rng, 1:(proofs ? 11 : 10))
    k <= 2 && return Any[rand(rng, P.cis)]
    k <= 4 && return Any[rand(rng, P.mis)]
    k == 5 && return Any[rand(rng, P.methods)]
    k == 6 && return Any[rand(rng, P.bindings)]
    k == 7 && return Any[Core.PossiblyAmbiguous(), rand(rng, Bool) ? rand(rng, P.cis) : rand(rng, P.mis)]
    k == 8 && return Any[rand(rng, P.sigs), Core.methodtable]
    k == 9 && return Any[rand(rng, P.sigs), rand(rng, Bool) ? rand(rng, P.cis) :
                         rand(rng, Bool) ? rand(rng, P.mis) : rand(rng, P.methods)]
    if k == 10
        n = rand(rng, 0:3)
        g = Any[rand(rng, Bool) ? n : -n, rand(rng, P.sigs)]
        for _ in 1:n; push!(g, rand(rng, (P.cis, P.mis, P.methods)) |> x -> rand(rng, x)); end
        rand(rng) < 0.3 && pushfirst!(g, Core.PossiblyAmbiguous())
        return g
    end
    return Any[depth < 4 ? gen_proof(rng, P, depth; wild=true) : rand(rng, P.cis)]
end

function wild_list(rng, P, depth=0; proofs=true)
    es = Any[]
    for _ in 1:sizes(rng); append!(es, gen_item(rng, P, depth; proofs)); end
    # a list cut off in the middle of an item
    depth == 0 && !isempty(es) && rand(rng) < 0.08 && pop!(es)
    return es
end

# Start lists for the ops that change a list. A `proofs=false` list has no proof object.
start(rng, P) = (r = rand(rng); r < 0.1 ? Any[] : r < 0.55 ? gen_list(rng, P) : wild_list(rng, P))

# ---------------------------------------------------------------- cases

# A target to add, often one that the list already has, or another object for the same code.
function target(rng, P, es, T)
    have = Any[x for x in es if x isa T]
    if isempty(have) || rand(rng) < 0.3
        x = rand(rng, rand(rng, (P.cis, P.mis, P.methods)))
        return x isa T ? x : rand(rng, P.cis)
    end
    x = rand(rng, have)
    x isa Method && return rand(rng, Bool) && T === Union{CI,MI,Method} ? x :
        rand(rng, Any[y for y in P.mis if y.def === x])
    rand(rng, Bool) && return x
    mi = x isa CI ? CC.get_ci_mi(x) : x
    return rand(rng, Any[mi; [c for c in P.cis if c.def === mi]])
end

function changed(E, es, f)
    args0 = edges(E, es)
    n0 = length(es)
    r = outcome() do
        f(es)
        edges(E, es)
    end
    tally!(length(es) > n0 ? "list grows" : length(es) < n0 ? "list shrinks" : "same length")
    return args0, r
end

function gen_case(rng, s, P, io, id)
    empty!(PROOFS)
    E = Env(s)
    r = rand(rng)
    if r < 0.12
        es = start(rng, P)
        x = target(rng, P, es, Union{CI,MI})
        pa = rand(rng, Bool)
        a, exp = changed(E, es, es -> CC.add_one_edge!(es, x, pa))
        return write_edges(io, E, id, "e.one", [a, edge(E, x), jbool(pa)], exp)
    elseif r < 0.24
        es = start(rng, P)
        x = target(rng, P, es, Union{CI,MI,Method})
        have = Any[t for t in es if t isa Type]
        t = !isempty(have) && rand(rng, Bool) ? rand(rng, have) : rand(rng, P.sigs)
        a, exp = changed(E, es, es -> CC.add_invoke_edge!(es, t, x))
        return write_edges(io, E, id, "e.invoke", [a, oid!(E, t), edge(E, x)], exp)
    elseif r < 0.33
        es = start(rng, P)
        x = target(rng, P, es, Union{CI,MI})
        a, exp = changed(E, es, es -> CC.add_inlining_edge!(es, x))
        return write_edges(io, E, id, "e.inline", [a, edge(E, x)], exp)
    elseif r < 0.38
        es = start(rng, P)
        x = rand(rng, Bool) ? rand(rng, P.cis) : gen_proof(rng, P)
        pair = rand(rng, Any[nothing, x isa CI ? x : nothing, rand(rng, P.cis), rand(rng, P.mis)])
        a, exp = changed(E, es, es -> CC.add_inference_proof!(es, x, pair))
        return write_edges(io, E, id, "e.proof", [a, edge(E, x), orn(p -> edge(E, p), pair)], exp)
    elseif r < 0.55
        i = gen_mminfo(rng, P)
        es = start(rng, P)
        # often the lookup is in the list already, maybe with weaker targets
        if rand(rng, Bool)
            at = rand(rng, 1:length(es)+1)
            pre = Any[]
            try; CC._add_edges_impl(pre, i, rand(rng) < 0.2); catch; end
            es = rand(rng, Bool) ? Any[pre; es] : Any[es; pre]
        end
        mi = rand(rng) < 0.3
        if r < 0.42
            n = rand(rng) < 0.8 ? length(i.results) : rand(rng, 0:3)
            k = (i.fullmatch ⊻ (rand(rng) < 0.1)) ? n : -n
            a = edges(E, es)
            exp = outcome(() -> (j = CC.find_encoded_lookup(es, i, k, mi); tally!(j == 0 ? "find: none" : "find: found"); string(j)))
            return write_edges(io, E, id, "e.find", [a, minfo(E, i), string(k), jbool(mi)], exp)
        end
        seen = nothing
        if rand(rng, Bool)
            seen = CC.IdSet{UInt}()
            for x in es; x isa Type && push!(seen, CC.edge_sig_hash(x)); end
        end
        seen0 = seen === nothing ? "null" : arr([string(k) for k in seen])
        a = edges(E, es)
        exp = outcome() do
            CC._add_edges_impl(es, i, mi, seen)
            arr([edges(E, es), seen === nothing ? "null" : arr([string(k) for k in sort!(collect(seen))])])
        end
        return write_edges(io, E, id, "e.match", [a, minfo(E, i), jbool(mi), seen0], exp)
    elseif r < 0.58
        es = start(rng, P)
        have = Any[t for t in es if t isa Type]
        t = !isempty(have) && rand(rng) < 0.7 ? rand(rng, have) : rand(rng, P.sigs)
        exp = outcome(() -> (b = CC.has_missing_edge(es, t); tally!("missing: $b"); jbool(b)))
        return write_edges(io, E, id, "e.missing", [edges(E, es), oid!(E, t)], exp)
    elseif r < 0.70
        isreal = rand(rng) < 0.4
        i = isreal ? rand(rng, [x for x in rand(rng, P.real) if !(x isa CC.NoCallInfo)]) : gen_info(rng, P)
        tally!((isreal ? "real " : "made ") * string(nameof(typeof(i))))
        es = start(rng, P)
        a, exp = changed(E, es, es -> CC.add_edges!(es, i))
        return write_edges(io, E, id, "e.info", [a, info(E, i)], exp)
    elseif r < 0.75
        if rand(rng) < 0.5
            infos = rand(rng, P.real)
            tally!("compute: real function")
        else
            some = [gen_mminfo(rng, P; wrong=false) for _ in 1:rand(rng, 1:25)]
            infos = CC.CallInfo[rand(rng) < 0.93 ? rand(rng, some) : gen_info(rng, P) for _ in 1:rand(rng, 1:50)]
        end
        length(infos) > 400 && (infos = infos[1:400])
        es = rand(rng) < 0.5 ? Any[] : gen_list(rng, P; n=rand(rng, 1:30))
        F = P.frame
        a = edges(E, es)
        exp = outcome() do
            empty!(F.edges); append!(F.edges, es)
            resize!(F.stmt_info, length(infos)); copyto!(F.stmt_info, infos)
            F.src.edges = nothing
            CC.compute_edges!(F)
            length(F.edges) > 64 && tally!("compute: over the scan limit")
            edges(E, F.edges)
        end
        return write_edges(io, E, id, "e.compute", [a, arr([info(E, i) for i in infos])], exp)
    elseif r < 0.79
        es = Any[]
        few = rand(rng, P.sigs, 4)
        for _ in 1:rand(rng, 1:12)
            push!(es, rand(rng, Bool) ? rand(rng, few) : rand(rng, P.sigs),
                  rand(rng, Any[Core.methodtable, Core.methodtable, rand(rng, P.mis), P.mis[1], P.cis[1], P.methods[1]]))
        end
        c = CC.EdgeCacheIdDict()
        exp = outcome(() -> arr([jbool(CC.record_invoke_edge!(c, es[k], es[k+1])) for k in 1:2:length(es)]))
        return write_edges(io, E, id, "e.record", [edges(E, es)], exp)
    elseif r < 0.93
        es = rand(rng, Bool) ? gen_list(rng, P; n=rand(rng, 1:8)) : wild_list(rng, P)
        # a marker before a proof is not modelled, and nothing makes one
        any(e -> e isa CC.LocalInferenceProof, es) || (!isempty(es) && es[end] isa Core.PossiblyAmbiguous) ||
            rand(rng) < 0.1 || push!(es, gen_proof(rng, P))
        a = edges(E, es)
        exp = outcome(() -> edges(E, CC.materialize_inference_edges(rand(rng, Bool) ? es : Core.svec(es...))))
        return write_edges(io, E, id, "e.mat", [a], exp)
    else
        es = rand(rng, Bool) ? collect(Any, CC.materialize_inference_edges(gen_list(rng, P))) :
            wild_list(rng, P; proofs=false)
        a = edges(E, es)
        exp = outcome() do
            out = String[]
            for (t, x) in CC.ForwardToBackedgeIterator(Core.svec(es...))
                push!(out, arr([orn(t -> oid!(E, t), t), edge(E, x)]))
            end
            arr(out)
        end
        return write_edges(io, E, id, "e.back", [a], exp)
    end
end

# ---------------------------------------------------------------- main

function main(args=ARGS)
    opts = parse_args(args)
    n = parse(Int, opts["cases"]); seed = parse(Int, opts["seed"])
    rng = Random.Xoshiro(seed)
    s = Ser()
    P = @invokelatest build_pool(rng)
    dir = mktempdir()
    casefile = joinpath(dir, "cases.jsonl")
    ops = Dict{Int,String}()
    open(casefile, "w") do io
        for id in 1:n
            ops[id] = @invokelatest gen_case(rng, s, P, io, id)
        end
    end
    out = read(pipeline(`$(opts["exe"])`, stdin=casefile), String)
    agree = 0; bad = String[]; seen = 0
    perop = Dict{String,Vector{Int}}()
    for line in split(out, '\n'; keepempty=false)
        m = match(r"\"id\":(\d+)", line)
        m === nothing && (push!(bad, line); continue)
        id = parse(Int, m[1]); seen += 1
        st = get!(perop, ops[id], [0, 0])
        if occursin("\"agree\":true", line)
            agree += 1; st[1] += 1
        else
            push!(bad, line); st[2] += 1
        end
    end
    for (op, st) in sort(collect(perop))
        println(rpad(op, 12), " agree=", st[1], " disagree=", st[2])
    end
    for line in first(bad, parse(Int, opts["show"]))
        println("DISAGREE ", first(line, 1500))
    end
    for (k, v) in sort(collect(TALLY))
        println("  ", rpad(k, 40), v)
    end
    println("SEED $seed CASES $n ANSWERED $seen")
    println("AGREE $agree/$seen")
    rm(dir; recursive=true)
    return isempty(bad) && seen == n ? 0 : 1
end

exit(main())
