# Differential test of the Lean model of JuliaLowering/src/linear_ir.jl
# (JuliaLean/JuliaLowering/src/linear_ir.lean) against the pinned Julia
# (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/linear_ir.jl --cases 20000 --seed 1 [--every 1] [--flisp true]
#     $JULIA --compile=min difftest/compiler/linear_ir.jl ...      # run the programs interpreted
#
# A case is a random function `f(a)` with blocks, `if`, `&&`, `||`, loops, `break`, `continue`,
# labeled blocks with values, `@goto`, `return`, `try`/`catch`/`else`/`finally` and assignments, in
# statement, value and tail positions. It observes itself with five functions: `lg(v)` logs a
# value, `mt(v)` logs it and may throw it, `cd(v)` logs it and returns a Bool, `cx()` logs the
# exception stack and `thr(v)` throws. A list of Bools (the oracle) decides what `mt` and `cd` do.
#
# Four comparisons:
#   CODE   the statement list of `linearize_ir` equals the one of the model, or both give the same
#          LoweringError
#   MODEL  in Lean, the statement list does what the tree says, for each oracle
#   RUN    the function that `Base.JuliaLowering` lowered, run by Julia, does what the model says
#   FLISP  the function that flisp lowered does the same, or both lowerings give an error
# Julia runs a program only when the model says that it ends. `--every n` runs one case in n.
#
# Runs with Julia 1.15.0-DEV.1496 (66a914b83c), all with --cases 4000:
#   --compile=yes  seeds 101-105 and 201-205    40000 cases
#   --compile=min  seeds 301-305                20000 cases
# 60000 cases in all: the statement lists (52745) and the errors (7255) agree in every case. RUN
# agrees in all 155378 runs, and FLISP in all 155127 runs. MODEL agrees in 156140 runs and differs
# in 19, all from one known bug, STALE BREAK VALUE. The tallies for known bugs (see `bugs/`):
#   STALE BREAK VALUE     19  linear-ir-stale-break-value
#   LABEL PAST THE END   131  linear-ir-label-past-end; not run, since they can crash Julia
#   SSA NOT DOMINATED    152  linear-ir-goto-undefined-ssa; not run, for the same reason
#   FLISP-REJECTS         85  flisp rejects `break b x` when `x` has no value, such as a loop
# NOT BALANCED (handlers or caught exceptions that depend on the path) never occurs.

include(joinpath(@__DIR__, "common.jl"))
using .CFGSer: ja, jo
using Random
const JL = Base.JuliaLowering
const JS = Base.JuliaSyntax

## The functions that programs call

module Env
    struct E; n::Int; end
    code(x::Int) = x
    code(x::Bool) = Int(x)
    code(::Nothing) = -1
    code(::UndefVarError) = -2
    code(::TypeError) = -3
    code(x::E) = 1000 + x.n
    code(@nospecialize x) = -4
    const LOG = Int[]
    const ORACLE = Bool[]
    const CALLS = Ref(0)
    const CURRENT = Ref("")
    function tick()
        CALLS[] += 1
        CALLS[] > 100_000 && (println("RUNAWAY ", CURRENT[]); flush(stdout); exit(3))
    end
    ask() = isempty(ORACLE) ? false : popfirst!(ORACLE)
    @noinline lg(@nospecialize x) = (tick(); push!(LOG, code(x)); x)
    @noinline mt(@nospecialize x) = (lg(x); ask() ? throw(E(code(x))) : x)
    @noinline cd(@nospecialize x) = (lg(x); ask())
    @noinline thr(@nospecialize x) = (tick(); throw(E(code(x))))
    @noinline function cx()
        n = 0
        for e in current_exceptions()
            n = mod(n * 31 + code(e.exception) + 5, 1000003)
        end
        lg(n)
    end
end

## Generator

mutable struct Gen
    rng::Xoshiro
    n::Int                       # next number to log
    label::Int                   # next label number
    gotos::Int                   # number of `@goto` labels, or 0
    placed::Int                  # `@label`s placed so far
    size::Int
end
# What is around a position: the labels that `break` can use, open loops, and whether `@label`
# can stand here.
struct Pos
    depth::Int
    blocks::Vector{Tuple{Int,Bool}}  # label, is it a loop
    loop::Symbol                     # target of a plain `break`: :none, :loop, :anon, :named
    labels::Bool
end
deeper(p::Pos; blocks=p.blocks, loop=p.loop, labels=p.labels) = Pos(p.depth - 1, blocks, loop, labels)

num!(g) = (g.n += 1; g.n)
pick(g, xs) = rand(g.rng, xs)
const VARS = ("a", "x", "y", "z")
var(g) = (r = rand(g.rng); r < 0.1 ? "a" : r < 0.5 ? "x" : r < 0.8 ? "y" : "z")
rare(g, p) = rand(g.rng) < p

function atom(g)
    r = rand(g.rng)
    r < 0.4 ? string(num!(g)) : r < 0.9 ? var(g) : r < 0.95 ? "false" : "true"
end

function cond(g, p)
    r = rand(g.rng)
    p.depth <= 0 || r < 0.6 ? "cd($(num!(g)))" :
    r < 0.70 ? "($(cond(g, deeper(p))) && $(cond(g, deeper(p))))" :
    r < 0.80 ? "($(cond(g, deeper(p))) || $(cond(g, deeper(p))))" :
    r < 0.84 ? "($(cond(g, deeper(p))) || ($(exit_(g, p))))" :
    r < 0.88 ? "($(cond(g, deeper(p))) && $(value(g, deeper(p))))" :
    r < 0.92 ? pick(g, ("true", "false")) :
    r < 0.96 ? "begin\n$(block(g, deeper(p)))\n$(cond(g, deeper(p)))\nend" : value(g, deeper(p))
end

"""An expression that is used for its value."""
function value(g, p)
    g.size -= 1
    q = deeper(p)
    (p.depth <= 0 || g.size < 0) && return rare(g, 0.5) ? atom(g) : "mt($(num!(g)))"
    r = rand(g.rng)
    r < 0.15 ? atom(g) :
    r < 0.30 ? "lg($(value(g, deeper(p; labels=false))))" :
    r < 0.45 ? "mt($(value(g, deeper(p; labels=false))))" :
    r < 0.50 ? "cx()" :
    r < 0.55 ? "begin $(var(g)) = $(value(g, q))\nend" :
    r < 0.60 ? "($(cond(g, q)) $(pick(g, ("&&", "||"))) $(value(g, q)))" :
    r < 0.63 ? "($(exit_(g, p)))" : "begin\n$(compound(g, p, true))\nend"
end

function exit_(g, p)
    q = deeper(p)
    r = rand(g.rng)
    if r < 0.35 && p.loop !== :none
        return p.loop === :anon ? (rare(g, 0.5) ? "break" : "break _ $(value(g, q))") :
               p.loop === :loop ? pick(g, ("break", "continue")) : "break"
    elseif r < 0.7 && !isempty(p.blocks)
        (l, isloop) = pick(g, p.blocks)
        isloop && rare(g, 0.4) && return "continue b$l"
        return rare(g, 0.4) ? "break b$l" : "break b$l $(value(g, q))"
    elseif r < 0.8 && g.gotos > 0
        return "@goto g$(rand(g.rng, 1:g.gotos))"
    elseif r < 0.88
        return "thr($(num!(g)))"
    end
    return rare(g, 0.2) ? "return" : "return $(value(g, q))"
end

function block(g, p)
    n = p.depth <= 0 ? 1 : rand(g.rng, 1:3)
    ss = [stmt(g, p) for _ in 1:n]
    if p.labels && g.placed < g.gotos && rare(g, 0.4)
        g.placed += 1
        insert!(ss, rand(g.rng, 1:length(ss)+1), "@label g$(g.placed)")
        ss[end] == "@label g$(g.placed)" && push!(ss, "lg($(num!(g)))")
    end
    return join(ss, "\n")
end

function compound(g, p, val)
    q = deeper(p)
    tail() = val && rare(g, 0.7) ? "\n" * value(g, q) : ""
    r = rand(g.rng)
    if r < 0.15
        s = "if $(cond(g, q))\n$(block(g, q))$(tail())"
        rare(g, 0.2) && (s *= "\nelseif $(cond(g, q))\n$(block(g, q))$(tail())")
        rare(g, 0.6) && (s *= "\nelse\n$(block(g, q))$(tail())")
        return s * "\nend"
    elseif r < 0.55
        t = "$(block(g, q))$(tail())"
        c = rare(g, 0.7); f = !c || rare(g, 0.5)
        s = "try\n$t"
        c && (s *= "\ncatch$(rare(g, 0.5) ? " e" : "")\n$(rare(g, 0.3) ? "cx()\n" : "")$(block(g, q))$(tail())")
        c && rare(g, 0.25) && (s *= "\nelse\n$(block(g, q))$(tail())")
        f && (s *= "\nfinally\n" * (rare(g, 0.05) ? "" : rare(g, 0.4) ? "lg($(num!(g)))" : block(g, q)))
        return s * "\nend"
    elseif r < 0.75
        l = g.label += 1
        named = rare(g, 0.3)
        bl = named ? vcat(p.blocks, (l, true)) : p.blocks
        r2 = deeper(p; blocks=bl, loop=:loop)
        h = rare(g, 0.5) ? "while $(cond(g, Pos(p.depth - 1, p.blocks, :none, p.labels)))" :
            "for $(rare(g, 0.8) ? "i" : "_") in $(rand(g.rng, 1:2)):$(rand(g.rng, 1:3));"
        return (named ? "@label b$l " : "") * "$h\n$(block(g, r2))\nend"
    elseif r < 0.95
        l = g.label += 1
        rare(g, 0.3) && return "@label begin\n$(block(g, deeper(p; loop=:anon)))$(tail())\nend"
        r2 = deeper(p; blocks=vcat(p.blocks, (l, false)), loop=p.loop === :none ? :none : :named)
        return "@label b$l begin\n$(block(g, r2))$(tail())\nend"
    end
    return "begin\n$(block(g, q))$(tail())\nend"
end

function stmt(g, p)
    g.size -= 1
    (p.depth <= 0 || g.size < 0) && return rare(g, 0.5) ? "lg($(atom(g)))" : "mt($(num!(g)))"
    r = rand(g.rng)
    r < 0.10 ? "lg($(value(g, deeper(p; labels=false))))" :
    r < 0.22 ? "mt($(num!(g)))" :
    r < 0.26 ? "cx()" :
    r < 0.40 ? "$(var(g)) = $(value(g, deeper(p)))" :
    r < 0.42 ? "local w = $(value(g, deeper(p)))\nlg(w)" :
    r < 0.44 ? "lg(@isdefined($(pick(g, ("x", "y", "z")))))" :
    r < 0.46 ? "local v\n$(cond(g, deeper(p))) && (v = $(atom(g)))\nlg(@isdefined(v))" :
    r < 0.58 ? exit_(g, p) :
    r < 0.64 ? "$(cond(g, deeper(p))) $(pick(g, ("&&", "||"))) ($(exit_(g, p)))" :
    compound(g, p, false)
end

function program(rng)
    g = Gen(rng, 0, 0, rand(rng) < 0.3 ? rand(rng, 1:3) : 0, 0, rand(rng, 5:40))
    p = Pos(rand(rng, 2:5), Tuple{Int,Bool}[], :none, true)
    body = block(g, p)
    while g.placed < g.gotos
        g.placed += 1
        body = "$body\n@label g$(g.placed)\nlg($(num!(g)))"
    end
    init = join(("$v = $(num!(g))" for v in ("x", "y", "z") if rare(g, 0.7)), "\n")
    # A valued block that a loop enters twice, and a `try` that only a jump back can end.
    if rare(g, 0.1)
        l = g.label += 1
        q = Pos(rand(rng, 1:3), [(l, false)], :none, false)
        body *= "\nfor _ in 1:$(rand(rng, 2:3)); lg(@label b$l begin\n$(block(g, q))\n$(value(g, q))\nend) end"
    elseif rare(g, 0.03)
        body *= "\ntry\n@label h\n$(block(g, Pos(1, Tuple{Int,Bool}[], :none, false)))\nmt($(num!(g)))\n@goto h\n" *
            "finally\n$(block(g, Pos(2, Tuple{Int,Bool}[], :none, false)))\nend"
        return "function f(a)\nlocal x, y, z\n$body\nend"
    end
    rare(g, 0.5) && (body *= "\n" * value(g, p))
    return "function f(a)\nlocal x, y, z\n$init\n$body\nend"
end

## Serialize syntax trees

const FNS = Dict("===" => "egal", "getfield" => "getfield", "not_int" => "not_int",
                 "iterate" => "iterate", "rethrow" => "rethrow", ":" => "colon", "lg" => "lg",
                 "mt" => "mt", "cd" => "cd", "cx" => "cx", "thr" => "thr")
fname(s) = "\"$(get(FNS, s, "other"))\""

function labnum(s)
    s == "loop-exit" ? -1 : s == "loop-cont" ? -2 : s == "h" ? 2000 : startswith(s, "g") ? 1000 + parse(Int, s[2:end]) :
    endswith(s, "#cont") ? -10 - parse(Int, s[2:end-5]) : parse(Int, s[2:end])
end

function enc(st)
    k = JL.head(st); h = "\"$k\""
    k in (:bindingid, :ssavalue, :slot, :label) && return ja([h, string(st.value)])
    if k === :value
        v = st.value
        return v isa Bool ? ja(["\"bool\"", string(v)]) : v isa Int ? ja(["\"int\"", string(v)]) :
            error("value $v")
    end
    k in (:nothing, :the_exception, :placeholder, :tombstone) && return ja([h])
    k in (:top, :core, :globalref) && return ja([h, fname(string(st.value))])
    k in (:symboliclabel, :symbolicgoto) && return ja([h, string(labnum(string(st.value)))])
    if k in (:symbolicblock, :break)
        cs = JL.children(st)
        return ja(vcat([h, string(labnum(string(cs[1].value)))], map(enc, cs[2:end])))
    end
    k === :elseif && (h = "\"if\"")
    k in (:call, :(=), :block, :return, :removable, :&&, :||, :if, :elseif, :trycatchelse,
          :tryfinally, :_while, :_do_while, :isdefined, :newvar, :goto, :gotoifnot, :enter, :leave,
          :pop_exception) || error("head $k")
    return ja(vcat([h], map(enc, JL.children(st))))
end

find(st, k) = JL.head(st) === k ? st : JL.is_leaf(st) ? nothing :
    (for c in JL.children(st); r = find(c, k); r === nothing || return r; end; nothing)

b01(b) = b ? '1' : '0'
enc_binding(b) = ja([b.kind === :global ? ja([fname(b.name)]) : "\"$(b.kind)\"",
    "\"" * String([b01(b.is_ssa), b01(b.is_always_defined), b01(b.is_assigned),
                   b01(b.is_assigned_once), b01(b.is_captured)]) * "\""])

## Lowering

const ERRORS = ["attempt to jump into catch" => "jumpIntoCatch", "attempt to jump into try" => "jumpIntoTry",
    "`break` must be used" => "breakOutside", "`continue` must be used" => "continueOutside",
    r"^`continue b\d+` is not inside" => "continueLabel", r"^`break b\d+` is not inside" => "breakLabel",
    "plain `break` inside" => "plainBreak", "inside an anonymous" => "continueAnonymous",
    "break with value not allowed" => "breakValue", "defined multiple times" => "duplicateLabel",
    "misplaced label" => "misplacedLabel", "cannot use @goto" => "gotoSymbolicBlock",
    "referenced but not defined" => "gotoUndefined"]
errname(e) = e isa JL.LoweringError ?
    (i = findfirst(p -> occursin(p[1], e.msg), ERRORS); i === nothing ? "? $(e.msg)" : ERRORS[i][2]) : "? $e"

function newmod()
    m = Module()
    Base.set_syntax_version(m, v"1.15")
    for f in (:lg, :mt, :cd, :cx, :thr)
        Core.eval(m, :(const $f = $(getfield(Env, f))))
    end
    return m
end

"""The tree before the last pass, or `nothing` when an earlier pass gives an error."""
function before(m, src)
    st = JS.parsestmt(JL.SyntaxTree, src; version=v"1.15")
    w = Base.get_world_counter()
    try
        st1 = JL.expand_forms_1(JL.rebase_layers(st, m), w, true)
        ctx2, st2 = JL.expand_forms_2(st1, w)
        ctx3, st3 = JL.resolve_scopes(ctx2, st2, false, false)
        return JL.convert_closures(ctx3, st3)
    catch e
        e isa JL.LoweringError || rethrow()
        return e
    end
end

"""Lower with flisp: a thunk, or `nothing` for an error."""
function flisp(m, src)
    ex = JS.parsestmt(Expr, src; version=v"1.15")
    r = Base.fl_lower(m, ex, Base.get_world_counter(), false, LineNumberNode(1, :none))[1]
    return r isa Expr && r.head === :thunk ? r : nothing
end

mutable struct Case
    src::String
    mod::Module
    thunk::Any                    # lowered by JuliaLowering, or nothing
    code::Vector{String}          # its statements
    err::String
    oracles::Vector{Vector{Bool}}
end

function run_once(f, oracle)
    empty!(Env.LOG); empty!(Env.ORACLE); append!(Env.ORACLE, oracle); Env.CALLS[] = 0
    out = try
        "ret $(Env.code(Base.invokelatest(f, 7)))"
    catch e
        e isa InterruptException && rethrow()
        "throw $(Env.code(e))"
    end
    return ja(["\"$out\"", ja(Env.LOG), string(length(Env.ORACLE))])
end

"""Run a thunk in the module it was lowered in and return the function it defines."""
function define(m, thunk)
    Core.eval(m, thunk)
    return Base.invokelatest(getglobal, m, :f)
end

## Main

function main(args)
    opts = Dict("cases" => "2000", "seed" => "1", "every" => "1", "flisp" => "true", "show" => "5",
                "exe" => joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff"))
    for i in 1:2:length(args)
        opts[args[i][3:end]] = args[i+1]
    end
    rng = Xoshiro(parse(Int, opts["seed"]))
    every = parse(Int, opts["every"]); show = parse(Int, opts["show"]); useflisp = opts["flisp"] == "true"
    last = get(opts, "last", nothing)
    cases = Dict{Int,Case}(); tally = Dict{String,Int}(); shown = Dict{String,Vector{String}}()
    note(k) = (tally[k] = get(tally, k, 0) + 1)
    function report(k, c, more)   # keep the shortest programs
        note(k)
        l = push!(get!(shown, k, String[]), "$(c.src)\n$more\n")
        length(l) > show && pop!(sort!(l, by=length))
    end
    file, io = mktemp(); id = 0
    lower = newmod()
    while id < parse(Int, opts["cases"])
        src = program(rng)
        (id + 1) % every == 0 && (lower = newmod())   # each program that runs has its own module
        r = before(lower, src)
        if r isa JL.LoweringError
            note("early error")
            if useflisp && flisp(lower, src) !== nothing
                report("FLISP-ACCEPTS", Case(src, lower, nothing, String[], "", []), r.msg)
            end
            continue
        end
        ctx4, st4 = r
        lam = find(st4, :lambda)
        lb = JL.children(lam)[1].value
        info = ctx4.bindings.info
        params = [c.value for c in JL.children(lam)[2] |> JL.children]
        locals = sort!([k for (k, capt) in lb.locals_capt
                        if !capt && info[k].kind === :local])
        count(p -> info[p].is_assigned, params) > 1 && error("two reassigned arguments")
        oracles = [rand(rng, Bool, rand(rng, 0:12)) for _ in 1:3]
        id += 1
        line = jo("id" => id, "lin" => "\"lambda\"", "b" => ja(map(enc_binding, info)),
                  "p" => ja(params), "l" => ja(locals), "t" => enc(JL.children(lam)[4]),
                  "o" => ja(["\"" * String(map(b01, o)) * "\"" for o in oracles]))
        println(io, line)
        c = cases[id] = Case(src, lower, nothing, String[], "", oracles)
        try
            _, st5 = JL.linearize_ir(ctx4, st4)
            thunk = JL.children(find(st5, :code_info))[2]   # its last call holds the code of `f`
            c.code = map(enc, JL.children(find(thunk, :code_info))[2] |> JL.children)
            id % every == 0 && (c.thunk = JL.to_lowered_expr(st5))
        catch e
            e isa InterruptException && rethrow()
            c.err = errname(e)
        end
    end
    close(io)
    runs = 0; answered = 0
    for line in eachline(pipeline(`$(split(opts["exe"]))`; stdin=file))
        answered += 1
        m = match(r"^\{\"id\":(\d+),\"r\":\{(.*)\}\}$", line)
        m === nothing && (println("BAD ANSWER ", first(line, 500)); note("bad answer"); continue)
        c = pop!(cases, parse(Int, m[1])); r = m[2]
        e = match(r"^\"err\":\"(.*)\"$", r)
        flmod = c.thunk === nothing ? lower : newmod()
        fl = useflisp && (e !== nothing || c.thunk !== nothing) ? flisp(flmod, c.src) : nothing
        if e !== nothing
            e[1] == c.err ? note("CODE ok (error)") : report("CODE", c, "Julia: $(c.err)\nLean:  $(e[1])")
            note("error $(c.err)")
            useflisp && fl !== nothing && report("FLISP-ACCEPTS", c, c.err)
            continue
        end
        p = match(r"^\"chk\":\[(\w+),(\w+),(\w+)\],\"code\":(.*),\"flat\":\[(.*)\],\"tree\":\[(.*)\]$", r)
        ja(c.code) == p[4] ? note("CODE ok") : report("CODE", c, "Julia: $(ja(c.code)) $(c.err)\nLean:  $(p[4])")
        split_(s) = [String(x.match) for x in eachmatch(r"\[\"[^\"]*\",\[[^\]]*\],\d+\]", s)]
        flat = split_(p[5]); tree = split_(p[6])
        inrange, dominated, balanced = p[1] == "true", p[2] == "true", p[3] == "true"
        inrange || report("LABEL PAST THE END", c, "")
        dominated || report("SSA NOT DOMINATED", c, "")
        balanced || report("NOT BALANCED", c, "")
        useflisp && c.thunk !== nothing && fl === nothing && report("FLISP-REJECTS", c, "")
        fs = c.thunk === nothing || !inrange || !dominated ? Any[] :
            fl === nothing ? Any["RUN" => define(c.mod, c.thunk)] :
            Any["RUN" => define(c.mod, c.thunk), "FLISP" => define(flmod, fl)]
        for (i, o) in enumerate(c.oracles)
            if occursin("fuel", tree[i]) || occursin("fuel", flat[i])
                note("no end")
                (occursin("fuel", tree[i]) != occursin("fuel", flat[i])) && note("no end in one evaluator")
                continue
            end
            tree[i] == flat[i] ? note("MODEL ok") :
                report(occursin(r"\bbreak( b\d+)?(\)|$)"m, c.src) ? "STALE BREAK VALUE" : "MODEL", c, "oracle $o\ntree $(tree[i])\nflat $(flat[i])")
            if occursin("stuck", flat[i])
                note("undefined behaviour")
                continue
            end
            for (k, f) in fs
                Env.CURRENT[] = "$k oracle $o\nflat $(flat[i])\n$(c.src)"
                last === nothing || write(last, Env.CURRENT[])   # for a crash of Julia
                got = run_once(f, o); runs += 1
                got == flat[i] ? note("$k ok") :
                    report(k, c, "oracle $o\nflat  $(flat[i])\ntree  $(tree[i])\nJulia $got")
            end
        end
    end
    rm(file)
    for (k, l) in sort!(collect(shown), by=first), x in l
        println("== $k\n$x")
    end
    foreach(k -> println(rpad(k, 28), tally[k]), sort!(collect(keys(tally))))
    println("SEED $(opts["seed"]) compile=$(Base.JLOptions().compile_enabled == 3 ? "min" : "yes") ",
            "ANSWERED $answered of $id, runs in Julia $runs")
    return answered == id && !haskey(tally, "CODE") && !haskey(tally, "RUN") ? 0 : 1
end

exit(main(ARGS))
