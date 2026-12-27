# Differential test of the Lean model of src/module.c (binding partitions) against the pinned Julia
# (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA --startup-file=no difftest/compiler/module.jl --cases 25000 --seed 1
#
# A case is a random script over a few new, empty modules and one to three names: `using` and
# `@reexport using`, imports by name, `import A`, constants, globals, assignments, `export`, `public`,
# retracted exports, deprecations, `Base.delete_binding`, lookups in the newest and in older worlds, and
# methods that read a binding. Compared are the outcome of each step with the world counter after it, and
# at the end, for each binding, the whole chain of partitions (kind, flags, restriction, first and last
# world), the public flag, the value and the importing bindings, and for each method whether its code is
# still valid. An exception in a step is part of the outcome, with the name of its type unless it is an
# ErrorException, and the script goes on.
#
# `--methods p` is the share of the scripts that define methods. A script that hangs Julia is the last
# line of the file given with `--file`.
#
# Runs (seed, cases, agreement), Julia 1.15.0-DEV.1496 (66a914b83c):
#   seeds 1 and 2, --methods 0.2:  30000 of 30000 agree, each
#   seeds 3, 4 and 5, --methods 1: 30000 of 30000 agree, each
#   seeds 77, 101, 102, 104, 106, --methods 0.2: 30000 of 30000 agree, each
#   seeds 103 and 105, --methods 1: 30000 of 30000 agree, each
#   seed 107, --methods 0.5: 8000 of 8000 agree
# In two scripts of seed 77 an `export` of two names throws an AssertionError, in Julia and in the model
# (bugs/module-export-several-names-throws.yaml).

const SYMS = (:x, :y, :z)
const VALS = (:v1, :v2, :v3)
const TYPES = (Any, Symbol, Union{Symbol,Nothing})

module Readers end

js(x::Bool) = x ? "true" : "false"
js(x::Integer) = string(x)
js(x::Nothing) = "null"
js(x::Union{Symbol,String}) = "\"$x\""
js(x::Union{Tuple,Vector}) = "[" * join((js(y) for y in x), ",") * "]"

value(v) = v === nothing ? nothing : v == 0 ? nothing : VALS[v]

boundp(m, s, allow) = ccall(:jl_boundp, Cint, (Any, Any, Cint), m, s, allow) != 0
latest_bpart(b, w) = ccall(:jl_get_binding_partition, Any, (Any, UInt), b, w)

struct Case
    mods::Vector{Module}
    fun::Function
    readers::Vector{Any}
end

function step!(c::Case, op)
    m(i) = c.mods[op[i]+1]
    s(i) = SYMS[op[i]+1]
    k = op[1]
    if k == "using"
        Core._using(m(2), m(3), op[4] ? 0x1 : 0x0)
    elseif k == "import"
        Core._import(m(2), m(3), s(4), s(5), op[6], op[7] ? 0x1 : 0x0)
    elseif k == "module"
        Core._import(m(2), c.mods[op[4]-100+1], s(3))
    elseif k == "const"
        op[4] === nothing ? Core.declare_const(m(2), s(3)) : Core.declare_const(m(2), s(3), value(op[4]))
    elseif k == "global"
        op[4] === nothing ? Core.declare_global(m(2), s(3), op[5]) : Core.declare_global(m(2), s(3), op[5], TYPES[op[4]+1])
    elseif k == "assign"
        invokelatest(setglobal!, m(2), s(3), value(op[4]))
    elseif k == "public"
        names = Any[SYMS[i+1] for i in op[3]]
        ccall(:jl_module_public, Cvoid, (Any, Ptr{Any}, Csize_t, Cint), m(2), names, length(names), op[4])
    elseif k == "visibility"
        Base.set_binding_visibility!(m(2), s(3), (:none, :public, :export)[op[4]+1])
    elseif k == "deprecate"
        Base.deprecate(m(2), s(3), op[4])
    elseif k == "delete"
        Base.delete_binding(m(2), s(3))
    elseif k == "lookup"
        latest_bpart(GlobalRef(m(2), s(3)).binding, Base.get_world_counter() - op[4])
    elseif k == "isdefined"
        return Int(Base.invoke_in_world(Base.get_world_counter() - op[5], boundp, m(2), s(3), op[4]))
    elseif k == "moduleof"
        r = invokelatest(Base.binding_module, m(2), s(3))
        return findfirst(==(r), c.mods) - 1
    elseif k == "method"
        i = length(c.readers)
        name = Expr(:., Readers, QuoteNode(nameof(c.fun)))
        Core.eval(m(2), Expr(:(=), Expr(:call, name, Expr(:(::), Val{i})), GlobalRef(m(3), s(4))))
        push!(c.readers, Val(i))
    elseif k == "call"
        try
            invokelatest(c.fun, c.readers[op[2]+1])
        catch e
            e isa UndefVarError || rethrow()
        end
    else
        error("bad op $k")
    end
    return 0
end

function encode_restriction(c::Case, p)
    kind = p.kind & 0xf
    kind in (0x7, 0x8, 0x9, 0xa) && return "null"
    r = Base.partition_restriction(p)
    kind == 0x2 && return "\"t$(findfirst(==(r), TYPES) - 1)\""
    r isa Core.Binding && return encode_binding(c, r)
    r isa Module && return string(100 + findfirst(==(r), c.mods) - 1)
    return r === nothing ? "0" : string(findfirst(==(r), VALS))
end
encode_binding(c, b) = js((findfirst(==(b.globalref.mod), c.mods) - 1, findfirst(==(b.globalref.name), SYMS) - 1))
encode_edge(c, e) = e isa Core.Binding ? encode_binding(c, e) : e isa Method ? "\"m\"" : "\"c\""
encode_world(w) = w == typemax(UInt) ? "-1" : string(w)

function encode_state(c::Case, k)
    bs = String[]
    for m in c.mods, s in SYMS[1:k]
        b = ccall(:jl_get_module_binding_or_nothing, Any, (Any, Any), m, s)
        b === nothing && continue
        parts = String[]
        p = isdefined(b, :partitions) ? b.partitions : nothing
        while p isa Core.BindingPartition
            push!(parts, "[$(p.kind),$(encode_restriction(c, p)),$(encode_world(p.min_world)),$(encode_world(p.max_world))]")
            p = p.next
        end
        v = isdefined(b, :value) ? (b.value === nothing ? "0" : string(findfirst(==(b.value), VALS))) : "null"
        edges = isdefined(b, :backedges) ? [encode_edge(c, e) for e in b.backedges] : String[]
        public = ccall(:jl_module_public_p, Cint, (Any, Any), m, s) != 0
        push!(bs, "[$(encode_binding(c, b)),$public,$v,[$(join(parts, ","))],[$(join(edges, ","))]]")
    end
    ms = String[]
    for r in c.readers
        method = which(c.fun, (typeof(r),))
        valid = false
        for mi in Base.specializations(method)
            ci = isdefined(mi, :cache) ? mi.cache : nothing
            while ci !== nothing
                valid |= ci.max_world == typemax(UInt)
                ci = isdefined(ci, :next) ? ci.next : nothing
            end
        end
        push!(ms, js(valid))
    end
    return "\"b\":[$(join(bs, ","))],\"m\":[$(join(ms, ","))]"
end

function random_script(rng, n, k, len)
    ops = Any[]; nread = 0; methods = rand(rng) < METHODS[]
    m() = rand(rng, 0:n-1); s() = rand(rng, 0:k-1)
    from(to) = rand(rng) < 0.03 ? to : mod(to + rand(rng, 1:max(n-1, 1)), n)
    reexports = rand(rng) < 0.5; deprecations = rand(rng) < 0.5
    while length(ops) < len
        r = rand(rng)
        t = m()
        if r < 0.20
            push!(ops, ("using", t, from(t), reexports && rand(rng) < 0.5))
        elseif r < 0.32
            x = s()
            push!(ops, ("import", t, from(t), rand(rng) < 0.8 ? x : s(), x, rand(rng, Bool), rand(rng, Bool)))
        elseif r < 0.34
            push!(ops, ("module", t, s(), 100 + m()))
        elseif r < 0.47
            push!(ops, ("const", t, s(), rand(rng) < 0.05 ? nothing : rand(rng) < 0.04 ? 0 : rand(rng, 1:3)))
        elseif r < 0.55
            strong = rand(rng) < 0.6
            push!(ops, ("global", t, s(), rand(rng) < 0.3 ? rand(rng, 0:2) : nothing, strong))
        elseif r < 0.58
            push!(ops, ("assign", t, s(), rand(rng, 1:3)))
        elseif r < 0.70
            push!(ops, ("public", t, [s() for _ in 1:rand(rng, 1:2)], rand(rng) < 0.9))
        elseif r < 0.72
            push!(ops, ("visibility", t, s(), rand(rng, 0:2)))
        elseif r < 0.77
            deprecations && push!(ops, ("deprecate", t, s(), rand(rng, 0:2)))
        elseif r < 0.81
            push!(ops, ("delete", t, s()))
        elseif r < 0.88
            push!(ops, ("lookup", t, s(), rand(rng) < 0.5 ? 0 : rand(rng, 0:min(length(ops), 8))))
        elseif r < 0.91
            push!(ops, ("isdefined", t, s(), rand(rng, Bool), rand(rng) < 0.5 ? 0 : rand(rng, 0:min(length(ops), 8))))
        elseif r < 0.92
            push!(ops, ("moduleof", t, s()))
        elseif methods && r < 0.95
            push!(ops, ("method", m(), t, s())); nread += 1
            push!(ops, ("call", nread - 1))
        elseif methods && nread > 0
            push!(ops, ("call", rand(rng, 0:nread-1)))
        end
    end
    return ops
end
const METHODS = Ref(0.2)

using Random
function run_case(io, id, n, k, ops)
    mods = [Module(Symbol(:M, i), false, false) for i in 0:n-1]
    fun = any(o -> o[1] == "method", ops) ? Core.eval(Readers, :(function $(gensym(:read)) end)) : identity
    c = Case(mods, fun, Any[])
    w = Base.get_world_counter()
    # The case is written before it runs, so that a case that hangs is the last line of the file.
    print(io, "{\"id\":$id,\"n\":$n,\"k\":$k,\"w\":$w,\"mod\":true,\"ops\":$(js(ops)),"); flush(io)
    out = String[]
    for op in ops
        r = try
            string(step!(c, op))
        catch e
            e isa InterruptException && rethrow()
            e isa ErrorException ? "\"error\"" : js(string(nameof(typeof(e))))
        end
        push!(out, "[$r,$(Base.get_world_counter())]")
    end
    println(io, "\"exp\":{\"r\":[$(join(out, ","))],$(encode_state(c, k))}}")
end

function main(args)
    opts = Dict("cases" => "2000", "seed" => "1", "show" => "5", "methods" => "0.2", "file" => "",
                "exe" => joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff"))
    for i in 1:2:length(args)
        opts[args[i][3:end]] = args[i+1]
    end
    METHODS[] = parse(Float64, opts["methods"])
    rng = Xoshiro(parse(Int, opts["seed"]))
    file = isempty(opts["file"]) ? joinpath(mktempdir(), "cases.jsonl") : opts["file"]
    cases = parse(Int, opts["cases"])
    open(file, "w") do io
        for id in 1:cases
            n = rand(rng, 2:5); k = rand(rng) < 0.7 ? 1 : rand(rng, 2:3)
            run_case(io, id, n, k, random_script(rng, n, k, rand(rng, 3:18)))
        end
    end
    agree = 0; answered = 0; bad = String[]
    for line in eachline(pipeline(`$(opts["exe"])`; stdin=file))
        answered += 1
        occursin("\"agree\":true", line) ? (agree += 1) : push!(bad, line)
    end
    foreach(l -> println("DISAGREE ", first(l, 6000)), first(sort!(bad; by=length), parse(Int, opts["show"])))
    println("SEED $(opts["seed"]) AGREE $agree/$answered of $cases")
    return isempty(bad) && answered == cases ? 0 : 1
end

exit(main(ARGS))
