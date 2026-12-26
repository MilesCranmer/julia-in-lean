# Differential test of the Lean model of `ComputeTryCatch` (Compiler/src/inferencestate.jl) against
# the pinned Julia (66a914b83c971861d1ff169732955a965a517586), and of Julia against a path-based
# definition of the current handler and exception written without looking at the algorithm.
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/trycatch.jl --cases 50000 --seed 1 [--programs 300] [--base true]
#
# Inputs:
#   synth     statement lists in the shapes lowering gives: nested try/catch, `else`, `@with`
#             (`:enter` without a catch block), early returns out of any depth, gotos to labels of the
#             same or an enclosing block, loops; 25% of them mutated (unbalanced or malformed).
#             Half of them run with `bbs`.
#   program   functions built from random nested try/catch/else/finally with early returns, loops
#             and `@goto` (`gen_function`): the lowered code, and the IR after three
#             optimizer stages. They are also run, compiled and interpreted, on several inputs.
#   base      every method that contains an `:enter`: its lowered code and its optimized IR.
#
# Every input is also checked against `pathstates`, which walks all paths with the full stacks of
# handlers and exceptions. `ORACLE bad` counts well-formed inputs where Julia throws or differs
# from it.
#
# Runs (seed, cases, agreement):
#   Julia 1.15.0-DEV.1444 (fde6b21ac5), --cases 40000 --programs 1500 --base true:
#   seed 1  48407 of 48407 agree; oracle checked 43071, bad 0; 11772 program runs, bad 0
#   seed 2  48343 of 48343 agree; oracle checked 42934, bad 0; 11724 program runs, bad 0
#   The inputs that the oracle did not check (5336 and 5409) are all mutated and ill-formed.
#
# Runs, 2026-12-26, compilerdiff at the 66a914b model, Julia 1.15.0-DEV.1496 66a914b83c:
#   --cases 40000 --programs 1500 --base true, seed 1: 48407 of 48407 agree, oracle bad 0
#   --cases 40000 --programs 1500 --base true, seed 2: 48343 of 48343 agree, oracle bad 0

include(joinpath(@__DIR__, "common.jl"))
using .CFGSer
using Random
const CC = Base.Compiler
const Enter = Core.EnterNode

## The path-based definition

"""
    pathstates(code, bbs) -> (tops, problems)

Walk every path from the first statement. A state is the statement and the full stacks of
active `:enter`s (handlers) and of caught ones (exceptions). An `:enter` can continue, with
itself on the handler stack, or jump to its catch block, with itself on the exception stack.
`:leave` removes one handler per token. `:pop_exception` removes the exceptions down to its token.
`tops[pc]` is the set of (innermost handler, innermost exception) over all paths to `pc`;
`problems` lists the ways the code breaks the stack discipline.
"""
function pathstates(code::Vector{Any}, bbs=nothing; maxstates=20_000)
    n = length(code)
    start(l) = bbs === nothing ? l : first(bbs[l].stmts)
    ends = Set{Int}()   # last statements of blocks without successors
    bbs === nothing || for b in bbs
        isempty(b.succs) && push!(ends, last(b.stmts))
    end
    S = Tuple{Int,Vector{Int},Vector{Int}}
    seen = Set{S}(); work = S[(1, Int[], Int[])]
    tops = [Set{Tuple{Int,Int}}() for _ in 1:n]
    problems = Set{String}()
    top(v) = isempty(v) ? 0 : v[end]
    while !isempty(work)
        st = pop!(work)
        st in seen && continue
        push!(seen, st)
        length(seen) > maxstates && return (tops, Set(["too many states"]))
        pc, h, e = st
        pc > n && (push!(problems, "falls off the end"); continue)
        push!(tops[pc], (top(h), top(e)))
        length(h) + length(e) > 40 && return (tops, Set(["a stack grows"]))
        s = code[pc]
        fall = !(pc in ends)
        if s isa Core.GotoNode
            push!(work, (start(s.label), h, e)); continue
        elseif s isa Core.GotoIfNot
            push!(work, (start(s.dest), h, e))
        elseif s isa Core.ReturnNode
            isdefined(s, :val) && !isempty(h) && push!(problems, "returns inside a try")
            continue
        elseif s isa Enter
            s.catch_dest != 0 && push!(work, (start(s.catch_dest), h, [e; pc]))
            fall && push!(work, (pc + 1, [h; pc], e))
            continue
        elseif s isa Expr && s.head === :leave
            k = 0
            for a in s.args
                a === nothing && continue
                t = code[a.id]
                t === nothing && continue
                t isa Enter || return (tops, Set(["malformed :leave"]))
                k += 1
            end
            k > length(h) && (push!(problems, ":leave without a try"); continue)
            h = h[1:end-k]
        elseif s isa Expr && s.head === :pop_exception
            i = findlast(==(s.args[1].id), e)
            i === nothing && (push!(problems, ":pop_exception of an inactive exception"); continue)
            e = e[1:i-1]
        end
        fall && push!(work, (pc + 1, h, e))
    end
    any(t -> length(t) > 1, tops) && push!(problems, "paths disagree")
    # the only way into a try or catch block is its :enter
    targets = Int[]
    for (pc, s) in enumerate(code)
        s isa Enter || continue
        pc == length(code) && push!(problems, ":enter at the end")
        push!(targets, pc + 1)
        s.catch_dest != 0 && push!(targets, start(s.catch_dest))
    end
    allunique([1; targets]) || push!(problems, "shared try or catch blocks")
    return tops, problems
end

"""Compare Julia with the definition: `nothing`, `:skip` for ill-formed code, or a description."""
function oracle(code::Vector{Any}, bbs, info)
    any(s -> s isa Enter, code) || return info === nothing ? nothing : "info without :enter"
    tops, problems = pathstates(code, bbs)
    if info isa Exception
        return isempty(problems) ? "throws $info" : :skip
    end
    isempty(problems) || return :skip
    idx(k) = k == 0 ? 0 : CC.get_enter_idx(info.handlers[k])
    for pc in 1:length(code)
        isempty(tops[pc]) && continue
        got = map(idx, info.handler_at[pc])
        got == only(tops[pc]) || return "at $pc: $got, by definition $(only(tops[pc]))"
    end
    return nothing
end

## Synthetic statement lists

mutable struct Emit
    rng::Xoshiro
    code::Vector{Any}
    # label id => (handlers, exceptions) at the label, and its place once emitted
    labels::Vector{Tuple{Vector{Int},Vector{Int}}}
    place::Vector{Int}
    budget::Int
end
emit!(g, s) = (push!(g.code, s); length(g.code))
newlabel!(g, h, e) = (push!(g.labels, (h, e)); push!(g.place, 0); length(g.labels))
here!(g, l) = (g.place[l] = length(g.code) + 1; nothing)

# Leave the blocks between the state (h, e) and the state (h2, e2) that encloses it.
function unwind!(g, h, e, h2, e2)
    if length(h) > length(h2)
        toks = h[end:-1:length(h2)+1]
        emit!(g, Expr(:leave, Any[Core.SSAValue(t) for t in toks]...))
    end
    if length(e) > length(e2)
        emit!(g, Expr(:pop_exception, Core.SSAValue(e[length(e2)+1])))
    end
end

function body!(g::Emit, h, e, open::Vector{Int}, depth)
    rng = g.rng
    mine = copy(open)
    late = Int[]
    if rand(rng) < 0.4
        l = newlabel!(g, h, e); here!(g, l); push!(mine, l)
    end
    if rand(rng) < 0.3
        l = newlabel!(g, h, e); push!(late, l); push!(mine, l)
    end
    for _ in 1:rand(rng, 0:3)
        g.budget -= 1
        r = rand(rng)
        if r < 0.25 || g.budget < 0
            emit!(g, rand(rng) < 0.8 ? Expr(:call, :f) : nothing)
        elseif r < 0.40
            c = emit!(g, Core.GotoIfNot(true, 0))     # early return
            unwind!(g, h, e, Int[], Int[])
            emit!(g, Core.ReturnNode(1))
            g.code[c] = Core.GotoIfNot(true, length(g.code) + 1)
        elseif r < 0.60 && !isempty(mine)
            l = rand(rng, mine)
            h2, e2 = g.labels[l]
            cond = rand(rng) < 0.8
            c = cond ? emit!(g, Core.GotoIfNot(true, 0)) : 0
            unwind!(g, h, e, h2, e2)
            emit!(g, Core.GotoNode(-l))
            cond && (g.code[c] = Core.GotoIfNot(true, length(g.code) + 1))
        elseif r < 0.65
            emit!(g, Core.ReturnNode())
        elseif depth > 0
            try!(g, h, e, mine, depth - 1)
        else
            emit!(g, Expr(:call, :g))
        end
    end
    foreach(l -> here!(g, l), late)
    isempty(late) || emit!(g, nothing)
end

function try!(g::Emit, h, e, open, depth)
    t = emit!(g, Enter(0))
    if rand(g.rng) < 0.12           # `@with`
        body!(g, [h; t], e, open, depth)
        emit!(g, Expr(:leave, Core.SSAValue(t)))
        return
    end
    body!(g, [h; t], e, open, depth)
    emit!(g, Expr(:leave, Core.SSAValue(t)))
    rand(g.rng) < 0.2 && body!(g, h, e, open, depth)      # `else`
    j = emit!(g, Core.GotoNode(0))
    c = length(g.code) + 1
    g.code[t] = Enter(c)
    emit!(g, nothing)
    body!(g, h, [e; t], open, depth)
    rand(g.rng) < 0.1 && emit!(g, Core.ReturnNode())       # `finally`, or rethrow
    emit!(g, Expr(:pop_exception, Core.SSAValue(t)))
    g.code[j] = Core.GotoNode(length(g.code) + 1)
    emit!(g, Expr(:call, :after))
end

function synth(rng)
    g = Emit(rng, Any[], Tuple{Vector{Int},Vector{Int}}[], Int[], rand(rng, 4:18))
    body!(g, Int[], Int[], Int[], rand(rng, 1:4))
    rand(rng) < 0.8 && try!(g, Int[], Int[], Int[], rand(rng, 0:3))
    emit!(g, Core.ReturnNode(2))
    for (i, s) in enumerate(g.code)
        s isa Core.GotoNode && s.label < 0 && (g.code[i] = Core.GotoNode(g.place[-s.label]))
    end
    return g.code
end

function mutate!(rng, code)
    n = length(code)
    for _ in 1:rand(rng, 1:2)
        i = rand(rng, 1:n); r = rand(rng)
        enters = findall(s -> s isa Enter, code)
        tok() = Core.SSAValue(isempty(enters) || rand(rng) < 0.1 ? rand(rng, 1:n) : rand(rng, enters))
        code[i] = r < 0.25 ? Core.GotoNode(rand(rng, 1:n)) :
                  r < 0.45 ? Core.GotoIfNot(true, rand(rng, 1:n)) :
                  r < 0.60 ? Enter(rand(rng, 0:n)) :
                  r < 0.75 ? Expr(:leave, (rand(rng) < 0.2 ? nothing : tok() for _ in 1:rand(rng, 0:3))...) :
                  r < 0.85 ? Expr(:pop_exception, tok()) :
                  r < 0.93 ? nothing : Core.ReturnNode(3)
    end
    code[n] isa Core.ReturnNode || rand(rng) < 0.3 || (code[n] = Core.ReturnNode(2))
    return code
end

# The same code with block numbers for its jump targets, and its blocks, as in `IRCode`.
function with_blocks(rng, code)
    cfg = CC.compute_basic_blocks(code)
    b(l) = CC.block_for_inst(cfg, l)
    out = Any[s isa Core.GotoNode ? Core.GotoNode(b(s.label)) :
              s isa Core.GotoIfNot ? Core.GotoIfNot(s.cond, b(s.dest)) :
              s isa Enter && s.catch_dest != 0 ? Enter(b(s.catch_dest)) : s for s in code]
    if rand(rng) < 0.3
        # a block that ends with a call that throws has no successors
        for (i, bl) in enumerate(cfg.blocks)
            s = out[last(bl.stmts)]
            if s isa Expr && s.head === :call && length(bl.succs) == 1 && rand(rng) < 0.5
                CC.kill_edge!(cfg.blocks, i, bl.succs[1])
            end
        end
    end
    return out, cfg.blocks
end

## Random functions

const VALS = Any[1, 2.0, "s", :sym, nothing, true, 'c']
mutable struct Gen
    rng::Xoshiro
    depth::Int
    stmts::Int
    loops::Int
    nlabels::Int
    goto::Bool
end

function block(g::Gen, labels)
    n = rand(g.rng, 1:3)
    out = Any[]
    own = Symbol[]
    if g.goto && rand(g.rng) < 0.35
        push!(own, Symbol(:lab, g.nlabels += 1))
    end
    at = isempty(own) ? 0 : rand(g.rng, 1:n)
    for i in 1:n
        i == at && push!(out, Expr(:symboliclabel, own[1]))
        push!(out, stmt(g, [labels; own]))
    end
    return Expr(:block, out...)
end

function stmt(g::Gen, labels)
    rng = g.rng
    var = rand(rng, (:x, :y))
    g.stmts += 1
    r = rand(rng)
    if g.depth <= 0 || g.stmts > 40 || r < 0.45
        q = rand(rng)
        q < 0.35 && return :($var = $(QuoteNode(rand(rng, VALS))))
        q < 0.50 && return :($var = val(c, $(QuoteNode(rand(rng, VALS)))))
        q < 0.62 && return :(mayerr(c, $(g.stmts)))
        q < 0.70 && return :(note(c, x, y, nexc()))
        q < 0.78 && return :(ask(c) && return (x, y, $(g.stmts)))
        q < 0.81 && return :(return (y, x))
        q < 0.84 && return :(error($(g.stmts)))
        q < 0.88 && return :($var = wrap(c, y))
        q < 0.93 && g.loops > 0 && return rand(rng, Bool) ? :(ask(c) && break) : :(ask(c) && continue)
        isempty(labels) && return :(note(c, x, y, nexc()))
        l = Expr(:symbolicgoto, rand(rng, labels))
        return rand(rng) < 0.8 ? :(ask(c) && $l) : Expr(:block, :(tick(c)), l)
    end
    g.depth -= 1
    out = if r < 0.57
        :(if ask(c); $(block(g, labels)) else; $(block(g, labels)) end)
    elseif r < 0.66
        g.loops += 1
        b = block(g, labels)
        g.loops -= 1
        :(while ask(c); tick(c); $b end)
    elseif r < 0.70
        :(Base.ScopedValues.@with SV => x $(block(g, Symbol[])))
    else
        t = block(g, labels)
        k = rand(rng)
        cat = k < 0.8 ? block(g, labels) : false
        rand(rng) < 0.12 && cat !== false && push!(cat.args, :(rethrow()))
        fin = (k >= 0.8 || rand(rng) < 0.3) ? block(g, Symbol[]) : false
        ev = cat !== false && rand(rng) < 0.5 ? :e : false
        cat !== false && rand(rng) < 0.2 ? Expr(:try, t, ev, cat, fin, block(g, labels)) :
                                           Expr(:try, t, ev, cat, fin)
    end
    g.depth += 1
    return out
end

function gen_function(rng, name)
    g = Gen(rng, rand(rng, 2:5), 0, 0, 0, rand(rng, Bool))
    b = Expr(:block, (stmt(g, Symbol[]) for _ in 1:rand(rng, 1:3))..., block(g, Symbol[]))
    return Expr(:function, :($name(c)), Expr(:block, :(x = 0), :(y = 0.5), b, :(return (x, y, nexc()))))
end

const HEADER = quote
    using Base.ScopedValues
    const SV = ScopedValue{Any}(0)
    struct Stop <: Exception end
    mutable struct Ctl; s::UInt64; n::Int; log::Vector{Any}; end
    @noinline function tick(c); c.n += 1; c.n > 300 && throw(Stop()); nothing; end
    @noinline function rnd(c); tick(c); c.s = c.s * 0x5851f42d4c957f2d + 0x14057b7ef767814f; c.s >> 33; end
    @noinline ask(c)::Bool = rnd(c) % 2 == 0
    @noinline val(c, v) = rnd(c) % 4 == 0 ? error("val") : v
    @noinline mayerr(c, i) = (rnd(c) % 3 == 0 && error(i); nothing)
    @noinline note(c, x, y, n) = (push!(c.log, (x, y, n, SV[])); nothing)
    @noinline wrap(c, y) = (rnd(c) % 5 == 0 && throw(ArgumentError("wrap")); (y,))
    @noinline nexc() = length(current_exceptions())
end

function run_program(M, f, seed)
    c = Core.eval(M, :(Ctl($(UInt64(seed)), 0, Any[])))
    r = try
        invokelatest(f, c)
    catch e
        string(nameof(typeof(e))) * (e isa ErrorException ? e.msg : "")
    end
    return invokelatest(repr, (r, c.log, c.n, length(current_exceptions()))), r
end

## Cases

jb(b) = b ? "true" : "false"
enc_stmt(@nospecialize s) =
    s isa Core.GotoNode ? "[\"g\",$(s.label)]" :
    s isa Core.GotoIfNot ? "[\"i\",$(s.dest)]" :
    s isa Core.ReturnNode ? "[\"r\",$(jb(isdefined(s, :val)))]" :
    s isa Enter ? "[\"e\",$(s.catch_dest)]" :
    s === nothing ? "[\"n\"]" :
    Meta.isexpr(s, :leave) ? "[\"l\",$(ja([a === nothing ? "null" : a.id for a in s.args]))]" :
    Meta.isexpr(s, :pop_exception) ? "[\"p\",$(s.args[1].id)]" : "[\"o\"]"

mutable struct Stats
    id::Int
    kinds::Dict{String,Int}
    checked::Int
    skipped::Int
    bad::Vector{String}
end

function case!(io, st::Stats, kind, code, bbs)
    st.id += 1
    st.kinds[kind] = get(st.kinds, kind, 0) + 1
    info = try
        CC.compute_trycatch(code, bbs)
    catch e
        e isa InterruptException && rethrow()
        e
    end
    exp = info === nothing ? "null" : info isa Exception ? errj(info) :
        jo("h" => ja([CC.get_enter_idx(h) for h in info.handlers]),
           "at" => ja([ja(t) for t in info.handler_at]))
    fields = Pair{String,Any}["id" => st.id, "is" => "\"tc\"", "c" => ja(map(enc_stmt, code))]
    bbs === nothing || push!(fields, "b" => ja([ja([first(b.stmts), last(b.stmts), jb(isempty(b.succs))])
                                                for b in bbs]))
    println(io, jo(fields..., "exp" => exp))
    r = oracle(code, bbs, info)
    if r === :skip
        st.skipped += 1
        st.kinds["ill-formed " * kind] = get(st.kinds, "ill-formed " * kind, 0) + 1
    else
        st.checked += 1
        r === nothing || push!(st.bad, "$kind: $r\n  $(ja(map(enc_stmt, code)))")
    end
end

function base_cases!(io, st)
    Base.visit(Core.methodtable) do m
        m isa Method || return true
        src = try Base.uncompressed_ast(m) catch; return true end
        src isa Core.CodeInfo && any(s -> s isa Enter, src.code) || return true
        case!(io, st, "base", src.code, nothing)
        irs = try Base.code_ircode_by_type(m.sig) catch; return true end
        for (ir, _) in irs
            ir isa CC.IRCode && case!(io, st, "base-ir", ir.stmts.stmt, ir.cfg.blocks)
        end
        return true
    end
end

function program_cases!(io, st, rng, n)
    MC, MI = Module(:MC), Module(:MI)      # compiled, interpreted
    Core.eval(MI, :(Base.Experimental.@compiler_options compile=min optimize=0 infer=false))
    Core.eval(MC, HEADER); Core.eval(MI, HEADER)
    T = Core.eval(MC, :Ctl)
    runs = 0
    for k in 1:n
        name = Symbol(:prog, k)
        ex = gen_function(rng, name)
        try
            Core.eval(MC, ex); Core.eval(MI, ex)
        catch
            continue    # `@goto` out of a `try` with `finally`, or a label that `finally` copies
        end
        f, h = invokelatest(getglobal, MC, name), invokelatest(getglobal, MI, name)
        case!(io, st, "program", Base.uncompressed_ast(only(methods(f))).code, nothing)
        for until in ("CC: SLOT2REG", "CC: COMPACT_2", nothing)
            ir, _ = only(Base.code_ircode(f, (T,); optimize_until=until))
            case!(io, st, "program-ir", ir.stmts.stmt, ir.cfg.blocks)
        end
        rt = Base.infer_return_type(f, (T,))
        for s in 1:12
            runs += 1
            a, v = run_program(MC, f, 7919s + k)
            b, _ = run_program(MI, h, 7919s + k)
            clean(x) = replace(x, "Main." => "", "MC." => "", "MI." => "")
            clean(a) == clean(b) || push!(st.bad, "compiled $a, interpreted $b\n$ex")
            v isa String || v isa rt || push!(st.bad, "$v is not a $rt\n$ex")
        end
    end
    return runs
end

function main(args)
    opts = Dict("cases" => "2000", "seed" => "1", "programs" => "100", "base" => "false", "show" => "10",
                "exe" => joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff"))
    for i in 1:2:length(args)
        opts[args[i][3:end]] = args[i+1]
    end
    rng = Xoshiro(parse(Int, opts["seed"]))
    st = Stats(0, Dict{String,Int}(), 0, 0, String[])
    dir = mktempdir(); file = joinpath(dir, "cases.jsonl")
    runs = 0
    open(file, "w") do io
        for _ in 1:parse(Int, opts["cases"])
            code = synth(rng)
            kind = "synth"
            rand(rng) < 0.25 && (mutate!(rng, code); kind = "mutated")
            bbs = nothing
            if rand(rng, Bool)
                code, bbs = try with_blocks(rng, code) catch; (code, nothing) end
            end
            case!(io, st, kind * (bbs === nothing ? "" : "-bbs"), code, bbs)
        end
        runs = program_cases!(io, st, rng, parse(Int, opts["programs"]))
        opts["base"] == "true" && base_cases!(io, st)
    end
    agree = 0; answered = 0; bad = String[]
    for line in eachline(pipeline(`$(opts["exe"])`; stdin=file))
        answered += 1
        occursin("\"agree\":true", line) ? (agree += 1) : push!(bad, line)
    end
    show = parse(Int, opts["show"])
    foreach(l -> println("DISAGREE ", first(l, 2000)), first(bad, show))
    foreach(l -> println("ORACLE ", first(l, 3000)), first(st.bad, show))
    println("KINDS ", join(("$k=$v" for (k, v) in sort!(collect(st.kinds))), ", "))
    println("ORACLE checked=$(st.checked) ill-formed=$(st.skipped) program runs=$runs bad=$(length(st.bad))")
    println("SEED $(opts["seed"]) AGREE $agree/$answered of $(st.id)")
    return isempty(bad) && isempty(st.bad) && answered == st.id ? 0 : 1
end

exit(main(ARGS))
