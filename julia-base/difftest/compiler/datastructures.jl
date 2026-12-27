# Differential test of the Lean models of `BitSetBoundedMinPrioritySet` and `TwoPhaseDefUseMap`
# (Compiler/src/inferencestate.jl) against the pinned Julia
# (66a914b83c971861d1ff169732955a965a517586), and of Julia against a plain set and plain lists.
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/datastructures.jl --cases 30000 --seed 1
#
#   bs   random operations on a BitSetBoundedMinPrioritySet with elements in 1:max; the result of
#        each query and the final state are compared. SPEC counts the queries whose result differs
#        from that of a Set (the known bugs compiler-inferencestate-bsbmp-*).
#   du   count!, complete!, push!(tpdum[d], use), kill_def_use! and collect(tpdum[d]). SPEC counts
#        the reads after a kill that differ from the list of uses
#        (compiler-inferencestate-defuse-kill-loses-uses), and separately those before any kill,
#        which must not differ.
#
# Runs (seed, cases, agreement):
#   Julia 1.15.0-DEV.1444 (fde6b21ac5), wrong of all queries in SPEC:
#   seed 1  60000 of 60000 agree; in 419/27032, isempty 163/18011, iterate 9933/17877,
#           popfirst! 402/49384, uses 0/68797, uses after a kill 191/14275
#   seed 2  60000 of 60000 agree; in 465/27203, isempty 147/17920, iterate 10049/18125,
#           popfirst! 391/49716, uses 0/67614, uses after a kill 173/14410
#
# Runs, 2026-12-26, compilerdiff at the 66a914b model, Julia 1.15.0-DEV.1496 66a914b83c:
#   seed 1: 60000 of 60000 agree
#   seed 2: 60000 of 60000 agree
#   The SPEC counts are the same as in the run above.

include(joinpath(@__DIR__, "common.jl"))
using .CFGSer
using Random
const CC = Base.Compiler

mutable struct Stats; q::Dict{String,Int}; wrong::Dict{String,Int}; end
function spec!(st, what, ok)
    st.q[what] = get(st.q, what, 0) + 1
    ok || (st.wrong[what] = get(st.wrong, what, 0) + 1)
end

jb(b) = b ? "true" : "false"

function bs_case(rng, st)
    max = rand(rng, 1:8)
    s = CC.BitSetBoundedMinPrioritySet(max)
    ref = Set{Int}()
    ops = String[]; out = String[]
    for _ in 1:rand(rng, 1:14)
        r = rand(rng)
        if r < 0.45
            x = rand(rng, 1:max); push!(ops, "[\"push\",$x]")
            CC.push!(s, x); push!(ref, x)
        elseif r < 0.50
            xs = rand(rng, 1:max, rand(rng, 0:3)); push!(ops, "[\"app\",$(ja(xs))]")
            CC.append!(s, xs); union!(ref, xs)
        elseif r < 0.72
            push!(ops, "[\"pop\"]")
            x = tryj(() -> string(CC.popfirst!(s))); push!(out, x)
            spec!(st, "pop", x == (isempty(ref) ? errj(ArgumentError("")) : string(minimum(ref))))
            isempty(ref) || delete!(ref, minimum(ref))
        elseif r < 0.80
            push!(ops, "[\"empty\"]")
            x = CC.isempty(s); push!(out, jb(x)); spec!(st, "isempty", x == isempty(ref))
        elseif r < 0.92
            y = rand(rng, 1:max); push!(ops, "[\"in\",$y]")
            x = CC.in(y, s); push!(out, jb(x)); spec!(st, "in", x == (y in ref))
        else
            push!(ops, "[\"iter\"]")
            xs = Int[]; it = CC.iterate(s)
            while it !== nothing
                push!(xs, it[1]); it = CC.iterate(s, it[2])
            end
            push!(out, ja(xs)); spec!(st, "iterate", xs == sort!(collect(ref)))
        end
    end
    push!(out, ja([ja(sort!(collect(Int, s.elems))), s.min, jb(s.min_exact)]))
    return jo("is" => "\"bs\"", "max" => max, "ops" => ja(ops), "exp" => ja(out))[2:end]
end

function du_case(rng, st)
    n = rand(rng, 1:5)
    t = CC.TwoPhaseDefUseMap(n)
    ops = String[]; out = String[]
    ref = [Int[] for _ in 1:n]; counts = zeros(Int, n); killed = falses(n)
    step(f, op) = (push!(ops, op); r = tryj(() -> (f(); "")); isempty(r) || push!(out, r); isempty(r))
    for _ in 1:rand(rng, 0:10)
        d = rand(rng) < 0.02 ? n + 1 : rand(rng, 1:n)
        step(() -> CC.count!(t, Core.SSAValue(d)), "[\"count\",$d]") && (counts[d] += 1)
    end
    if rand(rng) < 0.2 && any(>(0), counts)
        d = rand(rng, findall(>(0), counts))
        step(() -> CC.kill_def_use!(t, d, 1), "[\"kill\",$d,1]"); counts[d] -= 1
    end
    rand(rng) < 0.98 && step(() -> CC.complete!(t), "[\"complete\"]")
    for _ in 1:rand(rng, 0:16)
        r = rand(rng); d = rand(rng, 1:n)
        if r < 0.5
            length(ref[d]) < counts[d] && !killed[d] || continue
            u = rand(rng, 1:9)
            step(() -> CC.push!(t[d], u), "[\"push\",$d,$u]") && push!(ref[d], u)
        elseif r < 0.65
            isempty(ref[d]) && rand(rng) < 0.9 && continue
            u = isempty(ref[d]) || rand(rng) < 0.05 ? 10 : rand(rng, ref[d])
            if step(() -> CC.kill_def_use!(t, d, u), "[\"kill\",$d,$u]") && u in ref[d]
                deleteat!(ref[d], findfirst(==(u), ref[d])); killed[d] = true
            end
        else
            push!(ops, "[\"get\",$d]")
            x = tryj(() -> ja([t[d][i] for i in 1:length(t[d])])); push!(out, x)
            t.complete && spec!(st, any(killed) ? "uses after a kill" : "uses", x == ja(ref[d]))
        end
    end
    push!(out, ja([ja(t.ssa_uses), ja(t.data)]))
    return jo("is" => "\"du\"", "n" => n, "ops" => ja(ops), "exp" => ja(out))[2:end]
end

function main(args)
    opts = Dict("cases" => "2000", "seed" => "1", "show" => "10",
                "exe" => joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff"))
    for i in 1:2:length(args)
        opts[args[i][3:end]] = args[i+1]
    end
    rng = Xoshiro(parse(Int, opts["seed"])); n = parse(Int, opts["cases"])
    st = Stats(Dict{String,Int}(), Dict{String,Int}())
    dir = mktempdir(); file = joinpath(dir, "cases.jsonl")
    open(file, "w") do io
        for id in 1:n
            println(io, "{\"id\":$id,", rand(rng, Bool) ? bs_case(rng, st) : du_case(rng, st))
        end
    end
    agree = 0; answered = 0; bad = String[]
    for line in eachline(pipeline(`$(opts["exe"])`; stdin=file))
        answered += 1
        occursin("\"agree\":true", line) ? (agree += 1) : push!(bad, line)
    end
    foreach(l -> println("DISAGREE ", first(l, 2000)), first(bad, parse(Int, opts["show"])))
    println("SPEC wrong/queries: ", join(("$k=$(get(st.wrong, k, 0))/$v" for (k, v) in sort!(collect(st.q))), ", "))
    println("SEED $(opts["seed"]) AGREE $agree/$answered of $n")
    return isempty(bad) && answered == n && get(st.wrong, "uses", 0) == 0 ? 0 : 1
end

exit(main(ARGS))
