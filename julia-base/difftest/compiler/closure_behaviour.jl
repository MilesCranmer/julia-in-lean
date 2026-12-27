# Differential test of the two evaluators in
# JuliaLean/JuliaLowering/src/closure_conversion/Semantics.lean against running programs.
#
#     julia --compile=min -O0 difftest/compiler/closure_behaviour.jl [--cases N] [--seed S] [--strict | --validate]
#
# Each program runs in Julia for four series of random choices. `evalT` runs what the model of
# closure conversion returns and has to do the same. `evalS`, the reference where a closure shares its
# variables with the scope around it, runs the tree before closure conversion. It has to do the same
# too, unless it finds a wrong claim of the box analysis. With `--strict` it has to do the same always.
# With `--validate` nothing runs. Instead `covered` has to take each program and its converted form,
# so the theorem `runsLikeReference` covers it.
#
# Runs, Julia 1.15.0-DEV.1496 (66a914b83c), 0 not answered in each:
#   seeds 11 to 20, --cases 6000 each: 52963 agree, 0 differ
#   --validate  seed 101 27000 agree; seed 102 27000 agree; 0 differ
#   --strict    seed 21 830 agree, 36 differ (known: lowering-box-*, closures-method-in-inner-scope)
#
# Programs: local functions and anonymous functions with zero to two arguments, defaults and several
# methods, recursion; captured arguments and locals, with declared types; assignment from both
# sides; `@isdefined`, `let`, `if`, `&&`, `||`, `while`, `break`, `continue`, `@label` blocks with values,
# `try` with `catch`, `else` and `finally`, `return`. A top-level `let` only has declarations and a method
# of each function, because its methods are defined while it runs, which the evaluators leave out.

include("closure_conversion.jl")

module Sem
const LOG = String[]; const ORACLE = Bool[]; const COUNT = Ref(0); const CLS = Any[]
shown(x) = x isa Union{Int,Bool} ? string(x) : x === nothing ? "nothing" : x isa Union{String,Symbol} ? string(x) :
    x isa Type || (x isa Function && parentmodule(typeof(x)) === Sem && !occursin('#', string(nameof(typeof(x)))[2:end])) ?
    string(nameof(x)) : "fn"
rnd() = isempty(ORACLE) ? false : popfirst!(ORACLE)
lg(x...) = (push!(LOG, join(map(shown, x), " ")); nothing)
fresh() = (COUNT[] += 1)
mt() = rnd() ? error() : nothing
keep(f) = (push!(CLS, f); nothing)
function call(@nospecialize f)
    rnd() || return 0
    f isa Function && parentmodule(f) === Sem && !isdefined(Sem, nameof(f)) || return 0
    for args in ((), (1,), (2, 3))
        Base.invokelatest(applicable, f, args...) && return Base.invokelatest(f, args...)
    end
    return 0
end
callall() = rnd() && for c in copy(CLS); call(c); end

const VARS = [:a, :b, :c]; const FNS = [:f, :g]; const LBL = Ref(0)
rv() = rand(VARS)
atom() = (x = rv(); rand((() -> x, () -> x, () -> :(fresh()), () -> :(@isdefined($x)), () -> :(call($(rand(FNS)))), () -> 7))())
block(d, c) = Expr(:block, Any[stmt(d, c) for _ in 1:rand(1:3)]...)
scope(c; kw...) = (; c..., args=Symbol[], kw...)
function method(name, d, c)
    args = Any[rand() < 0.25 ? Expr(:kw, x, atom()) : x for x in unique([rv() for _ in 1:rand(0:2)])]
    args = [filter(a -> a isa Symbol, args); filter(a -> !(a isa Symbol), args)]
    c = (fn=true, lp=false, lbl=Symbol[], args=Symbol[a isa Symbol ? a : a.args[1] for a in args])
    Expr(:function, name === nothing ? Expr(:tuple, args...) : Expr(:call, name, args...), Expr(:block, block(d - 1, c).args..., atom()))
end
value(d, c) = rand((() -> atom(), () -> atom(), () -> :(fresh()), () -> d > 0 ? method(nothing, d, c) : 3,
    () -> d > 0 ? Expr(:let, :($(rv()) = $(value(d - 1, c))), Expr(:block, block(d - 1, scope(c)).args..., atom())) : 4,
    () -> d > 0 ? Expr(:if, :(rnd()), block(d - 1, c), Expr(:block, atom())) : 5))()
function stmt(d, c)
    x = rv(); f = rand(FNS)
    o = Any[() -> :($x = $(value(d, c))), () -> :($x = fresh()), () -> :(lg($x)), () -> :(lg($(atom()), $x)), () -> :(call($f)),
        () -> :(@isdefined($x) ? lg($x) : lg(:undef)), () -> :(callall()), () -> :(rnd() && $f($((atom() for _ in 1:rand(0:2))...)))]
    rand() < 0.3 && !(x in c.args) && push!(o, () -> Expr(:local, x), () -> Expr(:local, :($x = fresh())), () -> Expr(:local, f))
    if d > 0
        push!(o, () -> :(keep($(method(nothing, d, c)))), () -> :(keep($(method(nothing, d, c)))), () -> method(f, d, c), () -> method(f, d, c),
            () -> :(keep($f)), () -> Expr(:block, method(:f, d, c), method(:g, d, c)),
            () -> Expr(:if, rand((:(rnd()), :($x = fresh(); rnd()))), block(d - 1, c), (rand(Bool) ? [block(d - 1, c)] : [])...),
            () -> Expr(:if, :(rnd()), block(d - 1, c), Expr(:elseif, :(rnd()), block(d - 1, c), block(d - 1, c))),
            () -> Expr(rand((:&&, :||)), :(rnd()), block(d - 1, c)),
            () -> Expr(:let, rand((Expr(:block), :($x = fresh()), :($x = $x))), block(d - 1, scope(c))),
            () -> Expr(:let, Expr(:block), Expr(:block, rand((:(local $x::Int), :(local $x::Int = fresh()), :(local $x::Int = $(atom())), :(local $x::Number = $(atom())))),
                                                block(d - 1, scope(c)).args...)),
            () -> Expr(:while, :(rnd()), block(d - 1, scope(c; lp=true))), () -> Expr(:while, :(rnd()), block(d - 1, scope(c; lp=true))),
            () -> Expr(:try, Expr(:block, block(d - 1, scope(c)), :(mt()), block(d - 1, scope(c))), false, block(d - 1, scope(c))),
            () -> Expr(:try, block(d - 1, scope(c)), false, block(d - 1, scope(c)), false, block(d - 1, scope(c))),
            () -> Expr(:try, block(d - 1, scope(c)), false, false, block(d - 1, scope(c; lp=false, lbl=Symbol[]))),
            () -> (l = Symbol(:B, LBL[] += 1); :(@label $l $(block(d - 1, (; c..., lp=false, lbl=[c.lbl; l]))))))
    end
    c.lp && push!(o, () -> :(rnd() && break), () -> :(rnd() && continue))
    isempty(c.lbl) || push!(o, () -> :(rnd() && break $(rand(c.lbl))), () -> Expr(:&&, :(rnd()), Expr(:break, rand(c.lbl), atom())))
    c.fn && push!(o, () -> :(rnd() && return $(atom())))
    rand(o)()
end
function program()
    c = (fn=true, lp=false, lbl=Symbol[], args=Symbol[])
    args = Any[Expr(:kw, x, 0) for x in VARS if rand() < 0.3]
    c = (; c..., args=Symbol[a.args[1] for a in args])
    top = rand() < 0.2
    locals = Any[Expr(:local, rand() < 0.6 && x in VARS ? :($x = fresh()) : x) for x in [VARS; FNS] if (rand() < 0.9 || top && x in FNS) && !(x in c.args)]
    for f in FNS
        rand() < 0.6 && push!(locals, method(f, 1, c))
    end
    ex = Expr(:->, Expr(:tuple, args...), Expr(:block, locals..., block(3, c).args..., block(2, c).args..., atom()))
    top || return ex # a method of a global `f` would change the programs after this one
    Expr(:let, Expr(:block), Expr(:block, locals..., method(nothing, 2, c)))
end
errname(e) = e isa UndefVarError ? "UndefVarError " * replace(string(e.var), r"^#\d+#" => "") : string(nameof(typeof(e)))
end

function behaviour(ex, oracle, f=nothing)
    empty!(Sem.LOG); empty!(Sem.CLS); Sem.COUNT[] = 0; append!(empty!(Sem.ORACLE), oracle)
    r = try
        v = Sem.shown(Base.invokelatest(@something f Core.eval(Sem, ex))); Sem.callall(); v
    catch e
        e isa InterruptException && rethrow()
        startswith(sprint(showerror, e), "syntax:") && return nothing # linear_ir.jl rejects it
        Sem.errname(e)
    end
    (r, copy(Sem.LOG))
end

const STRICT = "--strict" in ARGS
const VALIDATE = "--validate" in ARGS
"The premises of the simulation theorem (`covered` in `closure_conversion/Flatten.lean`) have to hold."
function validcase(id, st1, soft)
    c = cccase(id, st1, false; op="validate")
    c === nothing && return nothing
    occursin("\"exp\":[\"err\"", c) && (bump("rejected"); return nothing)
    i = last(findlast(",\"exp\":", c))
    string(c[1:i], "true}")
end
function semcase(id, st1, soft)
    c = cccase(id, st1, false; op="behaviour")
    c === nothing && return nothing
    ex = SOURCE[]
    oracles = [rand(Bool, 25), rand(25) .< 0.8, rand(25) .< 0.8, trues(20)]
    f = Meta.isexpr(ex, :->) ? try Core.eval(Sem, ex) catch e; e isa InterruptException && rethrow(); nothing end : nothing
    rs = map(o -> behaviour(ex, o, f), oracles)
    rs[1] === nothing && (bump("rejected later"); return nothing)
    rs[1][1] == "StackOverflowError" && return nothing
    bump(occursin("Error", rs[1][1]) ? "outcome " * first(split(rs[1][1], ' ')) : "outcome value")
    occursin("\"exp\":[\"err\"", c) && (bump("rejected"); return nothing)
    i = last(findlast(",\"exp\":", c))
    string(c[1:i], js(rs), ",\"strict\":", js(STRICT), ",\"oracles\":", js(map(collect, oracles)), "}")
end
const SOURCE = Ref{Any}()
newprogram() = SOURCE[] = Sem.program()
semprograms() = ((Sem, newprogram(), false) for _ in 1:CASES)
abspath(PROGRAM_FILE) == @__FILE__() && difftest(VALIDATE ? validcase : semcase, semprograms)
