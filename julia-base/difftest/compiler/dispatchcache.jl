# Differential test of the Lean model of the dispatch caches of src/gf.c (JuliaLean/src/gf_cache_c)
# against the pinned Julia (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/dispatchcache.jl --cases 20000 --seed 1
#
# Operations:
#   gc.sig: jl_normalize_to_compilable_sig and jl_isa_compileable_sig of its result, for a method
#     with random `@nospecialize` and `called` masks and vararg limits.
#   gc.ok: jl_isa_compileable_sig of any signature.
#   gc.seq: a function with 1 to 14 methods, then 4 to 24 steps. A step deletes a method or makes a
#     call: jl_method_lookup_by_tt (cached), jl_gf_invoke_lookup_worlds (uncached), and
#     jl_recache_method_by_type with the compilation signature. Compares both methods, and the entry
#     that serves the call afterwards: its method, signature, number of guards and whether it is valid
#     in later worlds.
# The static parameters and the compilation signature of a gc.seq call are inputs.
# `CACHED != DIRECT` counts the calls of Julia where the cached lookup finds another method.
#
# Runs, 2026-12-26, compilerdiff at the 66a914b model, Julia 1.15.0-DEV.1496 66a914b83c:
#   seeds 1, 2, 3, 25000 cases each: AGREE 25000/25000 each (NOLAYOUT 0, no `CACHED != DIRECT`)
#   seed 606, 20000 cases: AGREE 19999/20000, one case skipped because `Base.delete_method` threw
#   seed 707, 20000 cases: AGREE 20000/20000
#
# Known disagreement (seed 606, case 12890): `intersect_var` (src/subtype.c:4837) checks with a pointer
# comparison if the bound is the type itself. `intersect` makes a new object for `Type{T}`, so Julia
# returns `Tuple{Int, Type{T}} where T` where the model, which compares values, returns the equal type
# `Tuple{Int, Type}`. Only the second form can be a guard entry, so Julia caches the call alone.
include(joinpath(@__DIR__, "typemap.jl"))

const MT = Core.methodtable
type_with_env(@nospecialize(tt), m::Method) =
    ccall(:jl_type_intersection_with_env, Any, (Any, Any), tt, m.sig)::Core.SimpleVector
poke(m::Method, f::Symbol, v) = GC.@preserve m begin
    i = Base.fieldindex(Method, f)
    unsafe_store!(Ptr{fieldtype(Method, i)}(pointer_from_objref(m) + fieldoffset(Method, i)), v)
end
function mask!(g::Gen, m::Method)
    rng = g.rng
    rand(rng) < 0.5 && poke(m, :nospecialize, rand(rng, Int32(0):Int32(15)))
    poke(m, :called, rand(rng) < 0.6 ? 0x00 : rand(rng, 0x00:0x0f))
end
function max_varargs(m::Method)
    m.max_varargs != 0xff && return Int(m.max_varargs), false
    tn = Base.unwrap_unionall(m.sig).parameters[1].name::Core.TypeName
    return max(0, Int(tn.max_args) + 2 - Int(m.nargs)), true
end
call_sig(@nospecialize(F), args) = Tuple{F,(v isa Type ? Core.TypeEgal{v} : typeof(v) for v in args)...}
closed_args(g::Gen) = Any[a for a in (rand(g.rng, TM_ARGS) for _ in 1:rand(g.rng, 2:6)) if !(a isa Type && Base.has_free_typevars(a))]

const COUNTS = Dict{String,Int}()
tally(k) = COUNTS[k] = get(COUNTS, k, 0) + 1

# Method signatures that some of the argument values of `pool` match.
function method_parts(g::Gen, slots, pool, @nospecialize(F))
    rng = g.rng
    if rand(rng) < 0.5 && !isempty(pool)
        ps = Any[F, (slot_for(g, rand(rng, pool)) for _ in 1:rand(rng, 1:3))...]
        rand(rng) < 0.3 && (ps[end] = Vararg{ps[end]})
        return ps, Any[]
    end
    ps, tvs = call_type(g, slots)
    ps[1] = F
    ps[end] isa Core.TypeofVararg || rand(rng) > 0.25 || push!(ps, Vararg{rand(rng) < 0.5 ? Any : rt(g, 1)})
    return ps, tvs
end
function random_slots(g::Gen)
    slots = Any[]
    for _ in 1:rand(g.rng, 2:5)
        a = rt(g, rand(g.rng, 1:2))
        push!(slots, a)
        rand(g.rng) < 0.6 && push!(slots, related(g, a))
    end
    filter!(t -> t isa Type && t !== Union{}, slots)
    isempty(slots) && push!(slots, Any)
    return slots
end
function try_define(mt, ps, tvs)
    try
        return define(mt, ps, tvs)
    catch e
        e isa Union{TypeError,ErrorException,ArgumentError} || rethrow()
        return nothing
    end
end

function sig_case(g::Gen, s::Ser, id::Int, io::IO)
    rng = g.rng
    slots = random_slots(g); pool = closed_args(g)
    local m, q, env
    while true
        mt = ccall(:jl_new_method_table, Any, (Any, Any), Symbol(:mc, id), @__MODULE__)
        ps, tvs = method_parts(g, slots, pool, typeof(sin))
        m = try_define(mt, ps, tvs)
        m === nothing && continue
        mask!(g, m)
        rand(rng) < 0.7 && poke(m, :max_varargs, rand(rng, 0x00:0x03))
        n = rand(rng, 0:5)
        q = try
            rand(rng) < 0.75 ? call_sig(typeof(sin), rand(rng, pool, isempty(pool) ? 0 : n)) :
                Tuple{typeof(sin),method_parts(g, slots, pool, typeof(sin))[1][2:end]...}
        catch e
            e isa InterruptException && rethrow()
            continue
        end
        ok(q) && !Base.has_free_typevars(q) || continue
        q, env = type_with_env(q, m)
        q isa DataType && q !== Union{} && !Base.has_free_typevars(q) && break
    end
    op = rand(rng) < 0.8 ? "gc.sig" : "gc.ok"
    compileable(@nospecialize(t), env) = ccall(:jl_isa_compileable_sig, Cint, (Any, Any, Any), t, env, m) != 0
    exp = try
        if op == "gc.ok"
            "{\"bool\":$(compileable(q, env))}"
        else
            t = ccall(:jl_normalize_to_compilable_sig, Any, (Any, Any, Any, Cint), q, env, m, 0)
            tally(t === q ? "sig kept" : "sig widened")
            "{\"list\":[{\"val\":$(sval(s, t))},{\"bool\":$(compileable(t, env))}]}"
        end
    catch e
        "{\"err\":\"$(nameof(typeof(e)))\"}"
    end
    maxva, heur = max_varargs(m)
    envs = join([e isa Core.SimpleVector ? "{\"tv\":$(sval(s, e[1]))}" : "{\"v\":$(sval(s, e))}" for e in env], ",")
    extra = "\"sig\":$(sval(s, m.sig)),\"nargs\":$(Int(m.nargs)),\"isva\":$(m.isva),\"nosp\":$(m.nospecialize)," *
        "\"called\":$(Int(m.called)),\"maxva\":$maxva,\"heur\":$heur,\"env\":[$envs]"
    write_with(io, s, id, op, sval(s, q), exp, extra)
    return op, (m.sig, (m.nospecialize, m.called, maxva), env, q), exp
end
function write_with(io, s, id, op, arg, exp, extra)
    buf = IOBuffer()
    write_case(buf, s, id, op, "typeinf", [arg], exp)
    lines = split(String(take!(buf)), '\n'; keepempty=false)
    foreach(l -> println(io, l), lines[1:end-1])
    println(io, "{", extra, ",", SubString(lines[end], 2))
end

try_delete(m::Method) = try
    Base.delete_method(m)
    true
catch e
    e isa TypeError || rethrow()
    false
end

function seq_case(g::Gen, s::Ser, id::Int, io::IO)
    rng = g.rng
    F = Core.eval(@__MODULE__, :(struct $(Symbol(:Callee, id)) end; $(Symbol(:Callee, id))))
    slots = random_slots(g); pool = closed_args(g)
    isempty(pool) && push!(pool, 1)
    ms = Method[]
    for _ in 1:rand(rng, (1, 2, 3, 4, 5, 7, 8, 9, 11, 14))
        ps, tvs = method_parts(g, slots, pool, F)
        m = try_define(MT, ps, tvs)
        m === nothing && continue
        mask!(g, m)
        # A redefined method is known to leave stale entries.
        any(o -> o.sig == m.sig, ms) && return (foreach(try_delete, push!(ms, m)); seq_case(g, s, id, io))
        push!(ms, m)
    end
    isempty(ms) && return seq_case(g, s, id, io)
    uid = IdDict{Any,Int}(m => i - 1 for (i, m) in enumerate(ms))
    mref(m) = m === nothing ? "{\"nothing\":true}" : "{\"val\":{\"long\":$(uid[m])}}"
    alive = copy(ms); steps = String[]; out = String[]; log = Any[]
    for _ in 1:rand(rng, 4:24)
        if length(alive) > 1 && rand(rng) < 0.06
            m = popat!(alive, rand(rng, eachindex(alive)))
            # Deleting can throw for a signature like Tuple{S,Vararg{S,S}}: see
            # bugs/intersect-value-vararg-length-throws.yaml.
            if !try_delete(m)
                foreach(try_delete, alive)
                tally("delete_method threw")
                return seq_case(g, s, id, io)
            end
            push!(steps, "{\"del\":$(uid[m])}"); push!(log, :del => uid[m])
            continue
        end
        tt = call_sig(F, rand(rng, pool, rand(rng, (0, 1, 1, 2, 2, 3, 4, 6))))
        world = Base.get_world_counter()
        lo = Ref(typemin(UInt)); hi = Ref(typemax(UInt))
        mi = ccall(:jl_method_lookup_by_tt, Any, (Any, UInt, Any), tt, world, nothing)
        found = mi === nothing ? nothing : (mi::Core.MethodInstance).def::Method
        match = ccall(:jl_gf_invoke_lookup_worlds, Any, (Any, Any, UInt, Ptr{UInt}, Ptr{UInt}), tt, nothing, world, lo, hi)
        direct = match === nothing ? nothing : match.method
        found === direct || tally("CACHED != DIRECT")
        push!(out, mref(found), mref(direct))
        cs = tt; shares = false
        if found !== nothing
            env = type_with_env(tt, found)[2]
            mi = ccall(:jl_specializations_get_linfo, Any, (Any, Any, Any), found, tt, env)
            new = ccall(:jl_normalize_to_compilable_mi, Any, (Any,), mi)::Core.MethodInstance
            cs = new.specTypes
            shares = env === new.sparam_vals && !any(v -> v isa Core.SimpleVector, env)
            ccall(:jl_recache_method_by_type, Cvoid, (Any, Any, Any, Any, UInt, UInt, UInt, UInt),
                  tt, env, new, cs, world, lo[], hi[], world)
            p = ccall(:jl_mt_find_cache_entry, Ptr{Cvoid}, (Any, Any, UInt), MT.cache, tt, world)
            if p == C_NULL
                push!(out, "{\"nothing\":true}"); tally("no entry")
            else
                e = unsafe_pointer_to_objref(p)::Core.TypeMapEntry
                tally(e.sig === tt ? "entry for the call" : isempty(e.guardsigs) ? "wide entry" : "wide entry with guards")
                push!(out, mref(e.func.def), "{\"val\":$(sval(s, e.sig))}", "{\"val\":{\"long\":$(length(e.guardsigs))}}",
                      "{\"bool\":$(e.max_world == typemax(UInt))}")
            end
        end
        push!(steps, "{\"tt\":$(sval(s, tt)),\"cs\":$(sval(s, cs)),\"sh\":$shares}")
        push!(log, tt => (cs, shares))
    end
    foreach(try_delete, alive)
    extra = "\"ms\":[" * join([sval(s, m.sig) for m in ms], ",") * "],\"st\":[" * join(steps, ",") * "]"
    exp = "{\"list\":[" * join(out, ",") * "]}"
    write_with(io, s, id, "gc.seq", sval(s, Tuple{}), exp, extra)
    return "gc.seq", (Any[m.sig for m in ms], log), exp
end

function dc_main(args)
    opts = parse_args(args)
    n = parse(Int, opts["cases"]); seed = parse(Int, opts["seed"])
    g = Gen(Random.Xoshiro(seed), parse(Int, opts["depth"])); s = new_ser()
    Random.seed!(seed)
    casefile = tempname()
    cases = Any[]
    fixed = Base.get_world_counter()
    open(casefile, "w") do io
        for id in 1:n
            f = rand(g.rng) < 0.7 ? sig_case : seq_case
            push!(cases, Base.invoke_in_world(fixed, f, g, s, id, io))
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
    sort!(bad; by=x -> length(string(cases[x[1]][2])))
    for (id, line) in first(bad, parse(Int, opts["show"]))
        op, info, exp = cases[id]
        println("DISAGREE $id $op")
        foreach(x -> x isa Vector ? foreach(y -> println("        ", y), x) : println("    ", x), info)
        println("    exp ", first(exp, 600), "\n    ", first(line, 900))
    end
    for op in ("gc.sig", "gc.ok", "gc.seq")
        println(op, " cases=", count(c -> c[1] == op, cases))
    end
    println(sort!(collect(COUNTS)))
    println("SEED $seed CASES $n ANSWERED $seen NOLAYOUT $nolayout")
    println("AGREE $agree/$(n - nolayout)")
    rm(casefile)
    return isempty(bad) && seen == n && agree > 0 ? 0 : 1
end

abspath(PROGRAM_FILE) == @__FILE__() && exit(dc_main(Base.ARGS))
