# Differential test of the Lean model of Compiler/src/ssair/tarjan.jl against the pinned Julia
# (66a914b83c971861d1ff169732955a965a517586), and of Julia against plain graph searches.
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/tarjan.jl --cases 30000 --seed 1 [--base 2000]
#
# A case is a CFG and a sequence of edges to delete with `kill_edge!`. The state after
# `CFGReachability(cfg, domtree)` and after every `kill_edge!` is compared: `scc`, `irreducible`
# (masked for unreachable blocks, where Julia leaves it undefined), the blocks and the callbacks in
# order. The CFGs are random successor lists, `compute_basic_blocks` of random statement lists
# with `:enter`, `GotoIfNot`, `goto` and `return` (`lowered`), loops with two entries that hold a
# catch block (`irrcatch`), and with `--base n` the optimized IR of n methods of Base (`base`).
#
# After every step Julia's state is also checked against the definitions (`check_state`), when no
# edge of the CFG leads from an unreachable block to a reachable one. `kill_edge!` needs that:
# it takes every predecessor that is a forward edge as proof that a block is reachable. The IR
# that irinterp works on has it (`base` cases without it are counted as bad).
#
# Runs (seed, cases, agreement):
#   Julia 1.15.0-DEV.1444 (fde6b21ac5), 40000 random CFGs and 9012 from the IR of Base:
#   seed 1  49012 of 49012 agree; 101859 kills, 140538 blocks killed, oracle bad 0
#   seed 2  49012 of 49012 agree; 101686 kills, 137300 blocks killed, oracle bad 0
#   The BoundsError of compiler-tarjan-catch-in-irreducible-loop, fixed in 66a914b83c, came up
#   6631 and 6643 times.
#
# Runs, 2026-12-26, compilerdiff at the 66a914b model, Julia 1.15.0-DEV.1496 66a914b83c:
#   --cases 40000 --base 10000, seed 1: 70000 of 70000 agree; 185030 kills, 337241 blocks killed,
#     oracle bad 0
#   --cases 40000 --base 10000, seed 2: 70000 of 70000 agree; 184733 kills, 334092 blocks killed,
#     oracle bad 0. No case throws.

include(joinpath(@__DIR__, "common.jl"))
using .CFGSer
using Random
const CC = Base.Compiler

## Definitions

"""Blocks reachable from `from` over the edges that `keep`."""
function reachable(succs, from, keep=(a, b) -> true)
    seen = falses(length(succs)); seen[from] = true; work = [from]
    while !isempty(work)
        a = pop!(work)
        for b in succs[a]
            seen[b] || !keep(a, b) || (seen[b] = true; push!(work, b))
        end
    end
    return seen
end

"""`dom[a, b]`: every path from block 1 to the reachable block `b` goes through `a`."""
function dominance(succs)
    n = length(succs); all_ = reachable(succs, 1)
    dom = falses(n, n)
    for a in 1:n
        without = a == 1 ? falses(n) : reachable(succs, 1, (x, y) -> y != a)
        for b in 1:n
            dom[a, b] = a == b || (all_[b] && !without[b])
        end
    end
    return dom
end

"""Compare `reach` with the definitions, given the dominance of the CFG it was built for."""
function check_state(reach, cfg, dom)
    succs = [b.succs for b in cfg.blocks]; n = length(succs)
    live = reachable(succs, 1)
    fwd = [reachable(succs, a, (x, y) -> !dom[y, x]) for a in 1:n]
    for b in 1:n
        CC.bb_unreachable(reach, b) == !live[b] || return "bb_unreachable($b)"
        live[b] || continue
        same = [c for c in 1:n if live[c] && fwd[b][c] && fwd[c][b]]
        for c in 1:n
            live[c] && ((reach.scc[b] == reach.scc[c]) == (c in same) || return "scc of $b and $c")
        end
        CC.bb_in_irreducible_loop(reach, b) == (length(same) > 1) || return "irreducible[$b]"
        all(p -> p == 0 || live[p], cfg.blocks[b].preds) || return "dead predecessor of $b"
    end
    return nothing
end

## Generators

function from_succs(succs, catches=Int[])
    preds = [Int[] for _ in succs]
    push!(preds[1], 0)
    for (i, ss) in enumerate(succs), s in ss
        push!(preds[s], i)
        s in catches && !(0 in preds[s]) && push!(preds[s], 0)
    end
    return [(preds[i], succs[i]) for i in eachindex(succs)]
end

# In most cases, remove the edges out of unreachable blocks.
function drop_dead(rng, b)
    rand(rng) < 0.15 && return b
    live = reachable([s for (_, s) in b], 1)
    return [(filter(p -> p == 0 || live[p], p), live[i] ? s : Int[]) for (i, (p, s)) in enumerate(b)]
end

function random_cfg(rng)
    n = rand(rng, 1:12)
    return drop_dead(rng, from_succs([unique!(rand(rng, 1:n, rand(rng, (0, 1, 1, 2, 2, 2)))) for _ in 1:n]))
end

function lowered_cfg(rng)
    n = rand(rng, 2:24)
    code = Any[]
    for i in 1:n
        r = rand(rng)
        push!(code, r < 0.40 ? Core.GotoIfNot(true, rand(rng, 1:n)) :
                    r < 0.60 ? Core.GotoNode(rand(rng, 1:n)) :
                    r < 0.68 ? Core.ReturnNode(1) :
                    r < 0.80 && i < n ? Core.EnterNode(rand(rng, 1:n)) : nothing)
    end
    code[n] = Core.ReturnNode(1)
    return drop_dead(rng, [(copy(b.preds), copy(b.succs)) for b in CC.compute_basic_blocks(code).blocks])
end

function irrcatch_cfg(rng)
    # 1 enters the loop {2..k} in two places; some loop blocks are `:enter`s with catch blocks in it
    k = rand(rng, 4:9)
    succs = [Int[] for _ in 1:k+1]
    a, b = shuffle(rng, 2:k)[1:2]
    succs[1] = [a, b]
    catches = Int[]
    for i in 2:k
        next = i == k ? 2 : i + 1
        succs[i] = [next]
        t = rand(rng, 2:k+1)
        t == next && continue
        r = rand(rng)
        if r < 0.45
            pushfirst!(succs[i], t); push!(catches, t)
        elseif r < 0.8
            pushfirst!(succs[i], t)
        end
    end
    return from_succs(succs, catches)
end

function base_cfgs(n)
    out = []
    Base.visit(Core.methodtable) do m
        length(out) >= n && return false
        (m isa Method && m.module in (Base, Base.Compiler, Core)) || return true
        irs = try Base.code_ircode_by_type(m.sig) catch; return true end
        for (ir, _) in irs
            ir isa CC.IRCode && 3 <= length(ir.cfg.blocks) <= 150 &&
                push!(out, [(copy(b.preds), copy(b.succs)) for b in ir.cfg.blocks])
        end
        return true
    end
    return out
end

## Cases

jb(b) = b ? "true" : "false"
enc(reach, cfg, log) = jo("scc" => ja(reach.scc),
    "irr" => ja([reach.scc[i] == 0 ? "null" : jb(reach.irreducible[i]) for i in eachindex(reach.scc)]),
    "b" => enc_blocks(cfg.blocks), "log" => ja(map(ja, log)))

mutable struct Stats; kinds::Dict{String,Int}; deadpreds::Int; kills::Int; killed::Int; bad::Vector{String}; end

function case!(io, st, id, kind, b, rng)
    st.kinds[kind] = get(st.kinds, kind, 0) + 1
    blocks = mkblocks(b)
    cfg = CC.CFG(blocks, Int[])
    dom = dominance([copy(s) for (_, s) in b])
    dt = CC.construct_domtree(cfg)
    reach = CC.CFGReachability(cfg, dt)
    out = [enc(reach, cfg, Any[])]
    kills = Tuple{Int,Int}[]
    live0 = reachable([s for (_, s) in b], 1)
    deadpreds = any(live0[i] && any(p -> p != 0 && !live0[p], b[i][1]) for i in eachindex(b))
    deadpreds && (st.deadpreds += 1)
    bad(r, k) = (deadpreds && kind != "base") || push!(st.bad, "$kind after $k of $kills: $r\n  $(ja([ja([ja(p), ja(s)]) for (p, s) in b]))")
    r = check_state(reach, cfg, dom)
    r === nothing || bad(r, 0)
    for _ in 1:rand(rng, 1:6)
        # now and then an edge from a block that is already unreachable
        any_ = rand(rng) < 0.05
        edges = [(i, s) for i in eachindex(blocks) for s in blocks[i].succs if any_ || reach.scc[i] != 0]
        isempty(edges) && break
        f, t = rand(rng, edges)
        push!(kills, (f, t))
        before = [reach.scc[i] != 0 for i in eachindex(blocks)]
        old = Set((i, s) for i in eachindex(blocks) for s in blocks[i].succs if before[i])
        log = Any[]
        try
            CC.kill_edge!(reach, cfg, f, t, (a, b) -> push!(log, (a, b)), b -> push!(log, (b,)))
        catch e
            e isa InterruptException && rethrow()
            push!(out, errj(e))
            bad("throws $e", length(kills))
            break
        end
        push!(out, enc(reach, cfg, log))
        st.kills += 1
        r = check_state(reach, cfg, dom)
        r === nothing || bad(r, length(kills))
        dead = [i for i in eachindex(blocks) if before[i] && reach.scc[i] == 0]
        st.killed += length(dead)
        sort([l[1] for l in log if length(l) == 1]) == dead || bad("block callbacks $log", length(kills))
        gone = Set(e for e in old if !(e[2] in blocks[e[1]].succs) && reach.scc[e[2]] != 0)
        issubset(gone, Set(l for l in log if length(l) == 2)) || bad("edge callbacks $log", length(kills))
    end
    println(io, jo("id" => id, "is" => "\"tj\"", "b" => ja([ja([ja(p), ja(s)]) for (p, s) in b]),
                   "k" => ja(map(ja, kills)), "exp" => ja(out)))
end

function main(args)
    opts = Dict("cases" => "2000", "seed" => "1", "base" => "0", "show" => "10",
                "exe" => joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff"))
    for i in 1:2:length(args)
        opts[args[i][3:end]] = args[i+1]
    end
    rng = Xoshiro(parse(Int, opts["seed"]))
    st = Stats(Dict{String,Int}(), 0, 0, 0, String[])
    dir = mktempdir(); file = joinpath(dir, "cases.jsonl"); id = 0
    open(file, "w") do io
        for _ in 1:parse(Int, opts["cases"])
            r = rand(rng)
            kind, b = r < 0.35 ? ("random", random_cfg(rng)) :
                      r < 0.75 ? ("lowered", lowered_cfg(rng)) : ("irrcatch", irrcatch_cfg(rng))
            case!(io, st, id += 1, kind, b, rng)
        end
        for b in base_cfgs(parse(Int, opts["base"])), _ in 1:3
            case!(io, st, id += 1, "base", b, rng)
        end
    end
    agree = 0; answered = 0; bad = String[]
    for line in eachline(pipeline(`$(opts["exe"])`; stdin=file))
        answered += 1
        occursin("\"agree\":true", line) ? (agree += 1) : push!(bad, line)
    end
    show = parse(Int, opts["show"])
    foreach(l -> println("DISAGREE ", first(l, 2000)), first(bad, show))
    foreach(l -> println("ORACLE ", first(l, 2000)), first(st.bad, show))
    println("KINDS ", join(("$k=$v" for (k, v) in sort!(collect(st.kinds))), " "))
    println("ORACLE edges from dead blocks=$(st.deadpreds) kills=$(st.kills) blocks killed=$(st.killed) bad=$(length(st.bad))")
    println("SEED $(opts["seed"]) AGREE $agree/$answered of $id")
    return isempty(bad) && isempty(st.bad) && answered == id ? 0 : 1
end

exit(main(ARGS))
