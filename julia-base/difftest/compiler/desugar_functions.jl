# Differential test of the function definition model
# (JuliaLean/JuliaLowering/src/desugaring/functions.lean) against Julia.
#
#     julia --compile=min -O0 difftest/compiler/desugar_functions.jl [--cases N] [--seed S] [--flisp true]
#
# Each case defines a random function in a new module, with Julia's own lowering, and calls it. The
# Lean model gets the definition and the calls. Compared: the methods that the definition makes (their
# function, static parameters, number of arguments and vararg), and for each call the value, or the
# type of the exception and its variable, and the log of the evaluated default values.
#
# Covered: 0 to 3 required and 0 to 3 optional arguments, a vararg, 0 to 3 keywords with or without a
# default, `kw...`, up to 3 type variables with bounds, and a global with the name of a type variable.
# Types are `Any`, global types, type variables, `Vector{X}` and `Union{X,Nothing}`. Defaults are
# literals, names (also names of later arguments and of type variables) and logged calls. An argument
# can have the name of a global type. Calls give 0 to 5 arguments, with declared and other keywords.
# Left out: a type variable that two arguments have as their type and that a bound or the vararg uses in
# `Vector{T}`. Julia can give it a `Union` type, which the model does not have.
#
# --rules true compares Julia with the rules of the manual instead (functions/Rules.lean), for the calls
# that these rules allow. It prints the calls that differ, which come from the bugs below or are new:
#   SHADOW   the type of a keyword mentions a name that is also an argument (lowering-kw-type-shadowed)
#   UNBOUND  a given keyword uses a type variable that the positional arguments do not fix
#            (lowering-kw-check-unbound-sparam)
#   BOUND    a default uses a type variable that only the bound of another one mentions
#            (lowering-default-sparam-bound)
#   KWVAR    a default uses a type variable that only keywords fix (JuliaLang/julia#23926)
#
# Runs at 66a914b83c: 10000 calls each with seeds 21 to 26, and 31 and 32 with --flisp true: all 80000
# agree with the model. The old lowering differs in 90 of 2500 definitions, in calls that fail (it
# evaluates the defaults step by step) and in keyword type variables that only a bound mentions.
# --rules true, seeds 41 to 43, 30000 calls: SHADOW 49, UNBOUND 176, KWVAR 10, NEW 0.
#
# --flisp true defines the functions with the old lowering, which is not compared with the model but
# with Julia's own lowering (the summary counts the differences).

const JL = Base.JuliaLowering
using Random
const ROOT = normpath(joinpath(@__DIR__, "..", ".."))
const EXE = joinpath(ROOT, ".lake", "build", "bin", "compilerdiff")
opt(name, default) = (i = findfirst(==(name), ARGS); i === nothing ? default : ARGS[i+1])
const CASES = parse(Int, opt("--cases", "50000"))
const SEED = parse(Int, opt("--seed", "1"))
const RULES = opt("--rules", "false") == "true"
const FLISP = opt("--flisp", "false") == "true"

js(x::AbstractString) = string('"', x, '"')
js(x::Union{Bool,Integer}) = string(x)
js(::Nothing) = "null"
js(xs::Union{AbstractVector,Tuple}) = string("[", join(map(js, xs), ","), "]")

module H
    const LOG = Int[]
    lg(n, xs...) = (push!(LOG, n); isempty(xs) ? n : xs[end])
    struct Undef end
    struct Out; args; va; rest; sp; end
end

## Names and types: see `tyNames` in the model

const TYPES = [Int, Float64, String, Nothing, Any, DataType, Integer, Real]
const TYNAMES = [:Int, :Float64, :String, :Nothing, :Any, :DataType, :Integer, :Real]
sym(n) = n < 8 ? TYNAMES[n+1] : n >= 30 ? (:T, :S, :U)[n-29] : Symbol(:x, n)
const NAMES = Dict(sym(n) => n for n in [0:29; 30:32])
tyex(t) = t === nothing ? :Any : t isa Int ? sym(t) : t[1] == "v" ? :(Vector{$(tyex(t[2]))}) : :(Union{$(tyex(t[2])),Nothing})

strs(n) = string("s", n)
value(v) = v[1] == "i" ? v[2] : v[1] == "f" ? v[2] + 0.5 : v[1] == "s" ? strs(v[2]) : v[1] == "n" ? nothing :
    v[1] == "v" ? Vector{TYPES[v[2]+1]}() : v[2][1] == "a" ? TYPES[v[2][2]+1] : Vector{TYPES[v[2][2]+1]}
tyid(T) = findfirst(==(T), TYPES) - 1
encT(T) = T <: Vector && T !== Union{} ? ("v", tyid(eltype(T))) : ("a", tyid(T))
enc(x::Int) = ("i", x)
enc(x::Float64) = ("f", Int(x - 0.5))
enc(x::String) = ("s", parse(Int, x[2:end]))
enc(::Nothing) = ("n",)
enc(x::Vector) = ("v", tyid(eltype(x)))
enc(x::Type) = ("t", encT(x))
exex(e) = e[1] == "var" ? sym(e[2]) : e[1] == "call" ? Expr(:call, H.lg, e[2], map(exex, e[3])...) : value(e)

## Generator

const RNG = Xoshiro(SEED)
chance(p) = rand(RNG) < p
pick(xs) = rand(RNG, xs)
const N = Ref(0)
val() = (r = rand(RNG); r < 0.45 ? ("i", pick(1:3)) : r < 0.65 ? ("f", pick(1:3)) : r < 0.72 ? ("s", pick(1:3)) :
    r < 0.8 ? ("n",) : r < 0.95 ? ("v", pick(0:2)) : ("t", chance(0.7) ? ("a", pick(0:7)) : ("v", pick(0:2))))
function ty(sps)
    r = rand(RNG)
    atom() = !isempty(sps) && chance(0.7) ? pick(sps) : pick((0, 0, 1, 2, 6, 7))
    r < 0.25 ? nothing : r < 0.65 ? atom() : r < 0.8 ? ("v", (a = atom(); a in (6, 7) ? 0 : a)) : ("o", atom())
end
function dflt(before, all, sps, depth=2)
    r = rand(RNG)
    r < 0.35 && return val()
    if r < 0.8 || depth == 0
        xs = chance(0.12) ? all : chance(0.3) || isempty(before) ? sps : before
        return isempty(xs) ? val() : ("var", pick(xs))
    end
    ("call", N[] += 1, [dflt(before, all, sps, depth - 1) for _ in 1:pick(0:2)])
end
function definition()
    N[] = 100
    sps = 30:29+pick((0, 1, 1, 2, 2, 3))
    nreq, nopt, nkw = pick(0:2), pick(0:3), pick((0, 0, 1, 2, 3))
    n = nreq + nopt + nkw
    names = collect(10:9+n)
    for i in 1:n; chance(0.05) && (t = pick((0, 1, 7)); t in names || (names[i] = t)); end
    sp = [(s, i > 1 && chance(0.4) ? ("v", pick(30:s-1)) :
              chance(0.15) ? pick((6, 7)) : nothing) for (i, s) in enumerate(sps)]
    before(i) = names[1:i-1]
    t() = ty(sps)
    req = [(names[i], t()) for i in 1:nreq]
    opts = [(names[i], t(), dflt(before(i), names, sps)) for i in nreq+1:nreq+nopt]
    va = chance(0.2) ? (20, t()) : nothing
    kws = [(names[i], t(), chance(0.15) ? nothing : dflt(before(i), names, sps)) for i in nreq+nopt+1:n]
    d = (; sp, req, opt=opts, va, kws, rest=chance(nkw > 0 ? 0.25 : 0.1), g=[(s, val()) for s in sps if chance(0.4)])
    any(s -> mayunion(d, s), sps) ? definition() : d
end
# Whether Julia may give type variable `s` a `Union` of the types of several arguments. This needs two
# arguments that have the type `s`, and a use of `s` as a type parameter that can go without a value.
function mayunion(d, s)
    direct(t) = t == s || t == ("o", s)
    count(x -> direct(x[2]), [d.req; d.opt; d.kws]) >= 2 &&
        (d.va !== nothing && d.va[2] == ("v", s) || any(x -> x[2] == ("v", s), d.sp))
end
# A value for a declared type. `inst` gives a type to each type variable.
function valof(t, inst)
    t === nothing && return val()
    t isa Int && (t = get(inst, t, t); return t == 0 ? ("i", pick(1:3)) : t == 1 ? ("f", pick(1:3)) : t == 2 ? ("s", pick(1:3)) :
        t == 6 || t == 7 ? ("i", pick(1:3)) : val())
    t[1] == "o" && return chance(0.4) ? ("n",) : valof(t[2], inst)
    ("v", get(inst, t[2], t[2]))
end
function calls(d)
    k = length(d.req)
    map(1:8) do _
        n = clamp(k + pick(0:length(d.opt)) + (d.va !== nothing && chance(0.5) ? pick(1:2) : 0) - chance(0.03) + chance(0.05), 0, 7)
        kws = Any[]
        for (x, t, e) in d.kws; chance(e === nothing ? 0.9 : 0.4) && push!(kws, (x, val())); end
        for x in 21:22; chance(d.rest ? 0.3 : 0.02) && push!(kws, (x, val())); end
        shuffle!(RNG, kws)
        inst = Dict(s => pick((0, 0, 0, 1, 2)) for (s, _) in d.sp)
        decls = [d.req; d.opt; fill(something(d.va, (0, nothing)), 9)]
        args = Any[chance(0.85) ? valof(decls[i][2], inst) : val() for i in 1:n]
        for i in eachindex(kws), k in d.kws
            k[1] == kws[i][1] && chance(0.85) && (kws[i] = (k[1], valof(k[2], inst)))
        end
        # Make agreement of the types more likely
        chance(0.1) && n > 1 && (args[n] = args[1])
        chance(0.1) && n > 0 && !isempty(kws) && (kws[1] = (kws[1][1], pick(args)))
        (kws, args)
    end
end

## Julia

param((x, t)) = t === nothing ? sym(x) : :($(sym(x))::$(tyex(t)))
function defex(d, f=:f)
    kw = Any[e === nothing ? param((x, t)) : Expr(:kw, param((x, t)), exex(e)) for (x, t, e) in d.kws]
    d.rest && push!(kw, Expr(:..., :rest))
    pos = Any[map(param, d.req); [Expr(:kw, param(o), exex(o[3])) for o in d.opt]]
    d.va === nothing || push!(pos, Expr(:..., param(d.va)))
    sig = Expr(:call, f, (isempty(kw) ? () : (Expr(:parameters, kw...),))..., pos...)
    isempty(d.sp) || (sig = Expr(:where, sig, [t === nothing ? sym(s) : :($(sym(s)) <: $(tyex(t))) for (s, t) in d.sp]...))
    vars = [sym(x[1]) for x in [d.kws; d.req; d.opt]]
    va = d.va === nothing ? () : Expr(:tuple, Expr(:..., sym(d.va[1])))
    sps = [:($(Expr(:isdefined, sym(s))) ? $(sym(s)) : $(H.Undef())) for (s, _) in d.sp]
    Expr(:function, sig, Expr(:block, LineNumberNode(1, :x),
        :(return $(H.Out)($(Expr(:tuple, vars...)), $va, $(d.rest ? :rest : ()), $(Expr(:tuple, sps...))))))
end
# A global cannot be read through a type variable, so programs that mention it in their body do not
# need special care.
function outcome(f, (kws, args))
    empty!(H.LOG)
    nt = (; [sym(x) => value(v) for (x, v) in kws]...)
    r = try
        o = Base.invokelatest(f, map(value, args)...; nt...)::H.Out
        (map(enc, o.args), map(enc, o.va), [(NAMES[k], enc(v)) for (k, v) in pairs(o.rest)],
         map(c -> c === H.Undef() ? nothing : encT(c), o.sp))
    catch e
        e isa UndefVarError ? ("undefvar", NAMES[e.var]) : e isa UndefKeywordError ? ("undefkw", NAMES[e.var]) :
        e isa MethodError ? ("method",) : e isa TypeError ? ("type",) : ("other", string(typeof(e)))
    end
    (r, copy(H.LOG))
end
spnames(@nospecialize s) = s isa UnionAll ? Any[NAMES[s.var.name]; spnames(s.body)] : []
function reflect(m, f)
    row(k, x) = (k, spnames(x.sig), Int(x.nargs), x.isva)
    bodies = [getglobal(m, n) for n in names(m; all=true) if startswith(string(n), "##") || occursin("kw_body", string(n))]
    [[row("main", x) for x in methods(f)];
     [row("kwcall", x) for x in methods(Core.kwcall, Tuple{Any,typeof(f),Vararg})];
     [row("body", x) for b in bodies for x in methods(b)]]
end
function define(d)
    m = Module(:M)
    for (s, v) in d.g; Core.eval(m, :(const $(sym(s)) = $(value(v)))); end
    # Julia warns about unused type variables
    f = redirect_stderr(() -> Core.eval(m, defex(d)), devnull)
    (m, f isa Function ? f : Base.invokelatest(getglobal, m, :f))
end
order(ms) = sort(ms; by=x -> (findfirst(==(x[1]), ("body", "main", "kwcall")), x[3]))

mentions(t, x) = t == x || t isa Tuple && t[1] != "lit" && any(y -> mentions(y, x), t[2:end]) || t isa Vector && any(y -> mentions(y, x), t)
uses(e, x) = e == ("var", x) || e isa Tuple && e[1] == "call" && any(y -> uses(y, x), e[3])
# The known bug that explains why Julia differs from the manual
function cause(d, (kws, args), r)
    given = first.(kws)
    vars = first.([d.req; d.opt; d.kws])
    pos = Any[t for (_, t) in [d.req; d.opt]]; d.va === nothing || push!(pos, d.va[2])
    fixed(ts) = (s = Set(x for (x, _) in d.sp if any(t -> mentions(t, x), ts));
        for (x, t) in reverse(d.sp), (y, _) in d.sp; x in s && mentions(t, y) && push!(s, y); end; s)
    kwt = [t for (x, t, _) in d.kws if x in given]
    kwd = [e for (x, _, e) in d.kws if e !== nothing && !(x in given)]
    any(t -> any(x -> mentions(t, x), vars), kwt) && return "SHADOW"
    any(e -> any(x -> uses(e, x) && !(x in fixed(pos)), first.(d.sp)), kwd) && return "KWVAR"
    missing_ = d.opt[clamp(length(args) - length(d.req) + 1, 1, end + 1):end]
    any(((_, _, e),) -> any(x -> uses(e, x) && !any(t -> mentions(t, x), pos), first.(d.sp)), missing_) && return "BOUND"
    r[1][1] == "undefvar" && any(t -> mentions(t, r[1][2]), kwt) && return "UNBOUND"
    "NEW"
end
function main()
    proc = open(`$EXE`, "r+")
    srcs = Dict{Int,Any}(); info = Dict{Int,Any}(); why = Dict{String,Int}()
    agree = Ref(0); bad = Ref(0); failed = Ref(0); ncalls = Ref(0); kinds = Dict{String,Int}()
    reader = @async for line in eachline(proc)
        local id = parse(Int, match(r"\"id\":(\d+)", line)[1])
        if occursin("\"agree\":true", line)
            agree[] += 1
        elseif occursin("\"error\"", line)
            failed[] += 1; failed[] < 3 && println("MODEL ERROR ", line)
        else
            bad[] += 1
            RULES && for x in eachmatch(r"\d+", match(r"\"got\":\[([\d,]*)\]", line)[1])
                (d, cs, rs) = info[id]; i = parse(Int, x.match)
                k = cause(d, cs[i], rs[i]); why[k] = get(why, k, 0) + 1
                (k == "NEW" || why[k] <= 1) && println(k, " ", srcs[id][1], "\n  globals ", d.g, "\n  call ", cs[i], "\n  Julia ", rs[i])
            end
            RULES && continue
            bad[] <= 4 && println("MISMATCH ", line, "\n  ", srcs[id])
        end
        delete!(srcs, id)
    end
    flisp = 0; rejected = 0; id = 0
    while ncalls[] < CASES
        d = definition(); cs = calls(d)
        m, f = try define(d) catch e; rejected += 1; rejected < 3 && println("REJECTED ", defex(d), "\n  ", sprint(showerror, e)); continue end
        rs = [outcome(f, c) for c in cs]
        for (r, _) in rs; k = r[1] isa String ? r[1] : "value"; kinds[k] = get(kinds, k, 0) + 1; end
        if FLISP
            JL.activate!(false)
            f2 = try define(d)[2] catch; nothing finally JL.activate!(true; freeze_world_age=false) end
            r2 = f2 === nothing ? nothing : [outcome(f2, c) for c in cs]
            if r2 != rs
                flisp += 1
                i = r2 === nothing ? 1 : findfirst(r2 .!= rs)
                flisp <= 6 && println("FLISP ", defex(d), "\n  globals ", d.g, "\n  call ", cs[i], "\n  JL ", rs[i], "\n  FL ", r2 === nothing ? "rejected" : r2[i])
            end
        end
        id += 1; ncalls[] += length(cs)
        RULES && (info[id] = (d, cs, rs))
        srcs[id] = (Base.remove_linenums!(defex(d)), "globals", d.g, "calls", cs)
        println(proc, "{\"id\":", id, ",\"fd\":1,\"sp\":", js(d.sp), ",\"req\":", js(d.req), ",\"opt\":", js(d.opt),
            ",\"va\":", js(d.va), ",\"kws\":", js(d.kws), ",\"rest\":", js(d.rest), ",\"g\":", js(d.g),
            ",\"calls\":", js(cs), ",\"rules\":", js(RULES ? rs : []),
            ",\"exp\":", js(RULES ? [] : (order(Base.invokelatest(reflect, m, f)), rs)), "}")
    end
    close(proc.in); wait(reader)
    println("outcomes: ", join(("$k $v" for (k, v) in sort!(collect(kinds))), ", "))
    RULES && println("differences from the manual: ", why)
    println("seed $SEED: $id definitions, $(ncalls[]) calls; $(agree[]) definitions agree, $(bad[]) differ, ",
        "$(failed[]) not answered, $rejected rejected by Julia", FLISP ? ", $flisp differ from flisp" : "")
    exit(bad[] == 0 && failed[] == 0 && agree[] == id && id > 0 ? 0 : 1)
end
main()
