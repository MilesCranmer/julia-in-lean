# Differential test of the Lean models of src/typemap.c and src/gf.c (JuliaLean/src/typemap_c and
# gf_c) against the pinned Julia (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/methodmatch.jl --cases 20000 --seed 1
#
# Each case makes a new `Core.MethodTable`, inserts 1 to 14 methods with random related signatures
# (from the generator of subtype.jl), and asks for the methods that match a random type. More than
# six methods split the type map into levels. Prints `AGREE k/n`.
#
# Operations: `gf.match` (jl_matching_methods, with random `lim` and `include_ambiguous`) compares
# the ambiguity flag and, in order, the type, the method and `fully_covers` of each match.
# `gf.invoke` (jl_gf_invoke_lookup_worlds) compares the one match. The static parameters and the
# world range of a match are not compared. TYPECACHE, SWITCH and NOLAYOUT are as in subtype.jl.
#
# Runs (2026-12-24, compilerdiff at the fde6b21 model, pinned Julia fde6b21ac58):
#   seeds 1 to 6, 10000 cases each: AGREE 59999/59999 (TYPECACHE 2; NOLAYOUT 1, not answered)
#
# Runs, 2026-12-26, compilerdiff at the 66a914b model, Julia 1.15.0-DEV.1496 66a914b83c:
#   seeds 1, 2, 3, 25000 cases each: AGREE 25000/25000, 24999/24999, 25000/25000
#     (TYPECACHE 0, 2, 0; SWITCH 3, 1, 2; NOLAYOUT 0, 1, 0, not answered)
#   again after the typemap lookups changed, seeds 1, 2, 25000 cases each: AGREE 25000/25000, 24999/24999
#   after the loop change in subtype_c, seeds 11, 12, 25000 cases each: AGREE 24999/24999 each
#     (TYPECACHE 1, 0; SWITCH 3, 0; NOLAYOUT 1, 1, not answered)

include(joinpath(@__DIR__, "subtype.jl"))

const LOWERED = Base.code_lowered((x...) -> nothing)[1]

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

const CALLEES = Any[typeof(sin), typeof(sin), typeof(sin), typeof(sin), typeof(cos), Type{Int},
                    Function, Any, Type{<:Integer}]

# Random parts of a call type: the callee, then up to three arguments.
function parts(g::Gen, slots)
    rng = g.rng
    ps = Any[rand(rng) < 0.85 ? typeof(sin) : rand(rng, CALLEES)]
    for i in 1:rand(rng, (1, 1, 2, 2, 2, 3))
        push!(ps, rand(rng) < 0.75 ? rand(rng, slots) : rt(g, 1))
    end
    r = rand(rng)
    if r < 0.12
        ps[end] = Vararg{ps[end]}
    elseif r < 0.15
        push!(ps, Vararg{rt(g, 1)})
    end
    return ps
end

function call_type(g::Gen, slots)
    rng = g.rng
    ps = parts(g, slots)
    tvs = Any[]
    if rand(rng) < 0.3
        # one variable in several slots, as in `f(::Type{T}, ::T) where T`
        v = tvar(g, 1, TypeVar[])
        wraps = Any[v, v, Type{v}, Ref{v}, Vector{v}, Union{v,Nothing}, Vararg{v}]
        for i in 2:length(ps)
            ps[i] isa Core.TypeofVararg && continue
            w = rand(rng, wraps)
            w isa Core.TypeofVararg && i < length(ps) && continue
            rand(rng) < 0.7 && (ps[i] = w)
        end
        any(p -> Base.has_typevar(p, v), ps) && push!(tvs, v)
    end
    return ps, tvs
end

signature(ps, tvs) = isempty(tvs) ? Tuple{ps...} : UnionAll(tvs[1], Tuple{ps...})

function dispatch_type(@nospecialize(t))
    t isa Type && t !== Union{} && isconcretetype(t) && return t
    return rand((Int, String, Float64, Core.TypeEgal{Int}, Core.TypeEgal{Vector}, Core.TypeofBottom))
end

function gen_case(g::Gen, s::Ser, id::Int, io::IO)
    rng = g.rng
    # a few shared slot types, so that the signatures of one table are related
    slots = Any[]
    for _ in 1:rand(rng, 2:6)
        a = rt(g, rand(rng, 1:2))
        push!(slots, a)
        rand(rng) < 0.6 && push!(slots, related(g, a))
    end
    filter!(t -> t isa Type && t !== Union{}, slots)
    isempty(slots) && push!(slots, Any)
    mt = ccall(:jl_new_method_table, Any, (Any, Any), Symbol(:mt, id), @__MODULE__)
    ms = Method[]
    for _ in 1:rand(rng, (1, 2, 3, 4, 5, 7, 8, 9, 11, 14))
        ps, tvs = call_type(g, slots)
        try push!(ms, define(mt, ps, tvs)) catch e
            e isa Union{TypeError,ErrorException,ArgumentError} || rethrow()
        end
    end
    isempty(ms) && return gen_case(g, s, id, io)
    local q
    while true
        q = try
            r = rand(rng)
            r < 0.2 ? rand(rng, ms).sig : r < 0.4 ? mutate(g, rand(rng, ms).sig) :
                r < 0.6 ? Tuple{typeof(sin),(dispatch_type(rand(rng, slots)) for _ in 1:rand(rng, 1:3))...} :
                signature(call_type(g, slots)...)
        catch e
            e isa InterruptException && rethrow()
            continue
        end
        q isa Type && Base.unwrap_unionall(q) isa DataType && Base.unwrap_unionall(q) <: Tuple &&
            !Base.has_free_typevars(q) && break
    end
    op = rand(rng) < 0.8 ? "gf.match" : "gf.invoke"
    lim = rand(rng, (-1, -1, -1, 0, 1, 2, 3)); amb = rand(rng, Bool)
    ids = IdDict{Any,Int}(m => i - 1 for (i, m) in enumerate(ms))
    out = String[]
    types = Any[]
    function push_match!(m)
        push!(types, m.spec_types)
        push!(out, "{\"val\":$(sval(s, m.spec_types))}", "{\"val\":{\"long\":$(ids[m.method])}}",
              "{\"bool\":$(m.fully_covers)}")
    end
    world = ccall(:jl_get_world_counter, UInt, ()) # newer than the fixed world of this task
    lo = Ref(typemin(UInt)); hi = Ref(typemax(UInt))
    exp = try if op == "gf.match"
        flag = Ref{Int32}(0)
        r = ccall(:jl_matching_methods, Any, (Any, Any, Cint, Cint, UInt, Ptr{UInt}, Ptr{UInt}, Ptr{Int32}),
                  q, mt, lim, amb, world, lo, hi, flag)
        r === nothing || foreach(push_match!, r)
        pushfirst!(out, "{\"bool\":$(flag[] != 0)}")
        r === nothing ? "{\"nothing\":true}" : "{\"list\":[" * join(out, ",") * "]}"
    else
        m = ccall(:jl_gf_invoke_lookup_worlds, Any, (Any, Any, UInt, Ptr{UInt}, Ptr{UInt}), q, mt, world, lo, hi)
        m === nothing || push_match!(m)
        m === nothing ? "{\"nothing\":true}" : "{\"list\":[" * join(out, ",") * "]}"
    end catch e
        "{\"err\":\"$(nameof(typeof(e)))\"}"
    end
    extra = "\"ms\":[" * join([sval(s, m.sig) for m in ms], ",") * "],\"lim\":$lim,\"amb\":$amb"
    buf = IOBuffer()
    write_case(buf, s, id, op, "typeinf", [sval(s, q)], exp)
    lines = split(String(take!(buf)), '\n'; keepempty=false)
    foreach(l -> println(io, l), lines[1:end-1])
    println(io, "{", extra, ",", SubString(lines[end], 2))
    return op, (q, Any[m.sig for m in ms], lim, amb), exp, types
end

# `exp` and the same answer with the types of `merge_copies` for the matches, at most 500.
function other_answers(s::Ser, op, _, exp, types)
    val(@nospecialize(t)) = "{\"val\":$(sval(s, t))}"
    exps = String[exp]
    for new in Iterators.take(Iterators.product(map(merge_copies, types)...), 500)
        # Each match has its own place in `exp`: replace from left to right.
        pos = 1; e = exp
        for (old, t) in zip(types, new)
            r = findnext(val(old), e, pos)
            e = e[1:first(r)-1] * val(t) * e[last(r)+1:end]
            pos = first(r) + ncodeunits(val(t))
        end
        e == exp || push!(exps, e)
    end
    return exps
end

function table_main(args=ARGS)
    opts = parse_args(args)
    n = parse(Int, opts["cases"]); seed = parse(Int, opts["seed"])
    g = Gen(Random.Xoshiro(seed), parse(Int, opts["depth"])); s = new_ser()
    Random.seed!(seed)
    casefile = tempname()
    cases = Any[]
    # A method with callee `Any` invalidates the generator. Its code stays valid in a fixed world.
    fixed = Base.get_world_counter()
    open(casefile, "w") do io
        for id in 1:n
            push!(cases, Base.invoke_in_world(fixed, gen_case, g, s, id, io))
        end
    end
    haskey(opts, "dump") && cp(casefile, opts["dump"]; force=true)
    out = read(pipeline(`$(opts["exe"])`, stdin=casefile), String)
    agree = 0; cached = 0; nolayout = 0; seen = 0; bad = Tuple{Int,String}[]
    for line in split(out, '\n'; keepempty=false)
        m = match(r"\"id\":(\d+)", line)
        m === nothing && (println("UNREADABLE ", first(line, 400)); continue)
        seen += 1
        if occursin("\"agree\":true", line)
            agree += 1; cached += occursin("typecache", line)
        elseif occursin(NOLAYOUT, line)
            nolayout += 1
        else
            push!(bad, (parse(Int, m[1]), line))
        end
    end
    switched = rerun(opts["exe"], casefile, s, first.(bad), id -> other_answers(s, cases[id]...))
    filter!(x -> !(x[1] in switched), bad)
    agree += length(switched)
    sort!(bad; by=x -> length(string(cases[x[1]][2])))
    for (id, line) in first(bad, parse(Int, opts["show"]))
        op, (q, sigs, lim, amb), exp, _ = cases[id]
        println("DISAGREE $id $op lim=$lim amb=$amb\n    q = $q")
        foreach(((i, t),) -> println("    m$(i-1) = ", t), enumerate(sigs))
        println("    exp ", first(exp, 600), "\n    ", line)
    end
    println("NONEMPTY ", count(c -> occursin("long", c[3]), cases), " NOTHING ",
            count(c -> occursin("nothing", c[3]), cases), " MULTI ",
            count(c -> count("\"long\"", c[3]) > 1, cases))
    println("SEED $seed CASES $n ANSWERED $seen TYPECACHE $cached SWITCH $(length(switched)) NOLAYOUT $nolayout")
    println("AGREE $agree/$(n - nolayout)")
    rm(casefile)
    return isempty(bad) && seen == n ? 0 : 1
end

# typemap.jl includes this file for its generator.
abspath(PROGRAM_FILE) == @__FILE__() && exit(table_main())
