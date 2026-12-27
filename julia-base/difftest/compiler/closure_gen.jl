# Random programs with many closures, for closure_conversion.jl and closure_run.jl. They always
# terminate, and log what they read. `observe` runs one.
#
# Covered: anonymous functions and local functions with zero to two arguments, defaults, keywords
# and varargs; several methods; recursion and mutual recursion; captured arguments, locals (also with
# a declared type) and static parameters (also with bounds); assignment to a captured variable from both
# sides; `@isdefined`; `let`, `if`, `while`, `for`, `break`, `continue`, `@label` blocks, `@goto`,
# `try`; comprehensions, generators and `do`; opaque closures; top-level and function bodies.

module ClosureGen

const LOG = Any[]; const BUDGET = Ref(0); const COUNT = Ref(0); const SALT = Ref(UInt(0))
const CLS = Any[]
show_(x) = x isa Function || x isa Core.OpaqueClosure ? :fn : x isa Union{Number,Symbol,Nothing,Type} ? x : nameof(typeof(x))
tick() = (BUDGET[] -= 1; BUDGET[] > 0)
lg(x...) = (push!(LOG, map(show_, x)); nothing)
rnd() = (BUDGET[] -= 1; isodd(hash(BUDGET[], SALT[])))
fresh() = (COUNT[] += 1)
mt() = rnd() && rnd() && error()
keep(f) = (push!(CLS, f); nothing)
"Call with as many arguments as `f` takes."
function call(@nospecialize f)
    tick() || return 0
    for args in ((), (1,), (2, 3))
        Base.invokelatest(applicable, f, args...) && return Base.invokelatest(f, args...)
    end
    return 0
end
callall() = tick() && for c in copy(CLS); call(c); end

const VARS = [:a, :b, :c]
const FNS = [:f, :g]
const LBL = Ref(0)
const TOP = Ref(false)

"`fn`: in a function, `fin`: in a `finally` block, where labels are not allowed, `sp`: static parameters in scope, `lp`: in a loop, `lbl`: labels of blocks, `args`: names that `local` cannot declare."
block(d, c) = Expr(:block, Any[stmt(d, c) for _ in 1:rand(1:3)]...)
inner(c; sp=c.sp, args=Symbol[]) = (; c..., fn=true, fin=false, lp=false, lbl=Symbol[], sp, args)
scope(c; kw...) = (; c..., args=Symbol[], kw...)
rv() = rand(VARS)

function atom(c)
    x = rv()
    rand((() -> x, () -> x, () -> :(fresh()), () -> :(@isdefined($x)),
          () -> isempty(c.sp) ? x : rand(c.sp), () -> :(call($(rand(FNS))))))()
end
function arg(c)
    x = rv()
    rand((() -> x, () -> x, () -> :($x::Int), () -> Expr(:kw, x, atom(c)), () -> :($x::$(rand((:S, :T))))))()
end
function method(name, d, c)
    args = unique(x -> x isa Symbol ? x : x.args[1], Any[arg(c) for _ in 1:rand(0:2)])
    kws = filter(a -> Meta.isexpr(a, :kw), args)
    args = [filter(a -> !Meta.isexpr(a, :kw), args); kws]
    kw = rand() < 0.15 ? Any[Expr(:parameters, Expr(:kw, :k, atom(c)))] : []
    sig = name === nothing ? Expr(:tuple, kw..., args...) : Expr(:call, name, kw..., args...)
    sp = Symbol[s for s in (:S, :T) if occursin("::$s", string(sig))]
    for s in sp
        sig = Expr(:where, sig, rand((s, :($s <: Integer), s === :T && !(:S in sp) && :S in c.sp ? :(T <: S) : s)))
    end
    c = inner(c; sp=union(c.sp, sp), args=Symbol[a isa Symbol ? a : a.args[1] for a in args])
    body = block(d - 1, c)
    push!(body.args, atom(c))
    name !== nothing && isempty(sp) && rand() < 0.1 && (sig = Expr(:(::), sig, :Any))
    Expr(name === nothing && rand(Bool) && isempty(sp) ? :-> : :function, sig, body)
end
lambda(d, c) = method(nothing, d, c)

function value(d, c)
    rand((() -> atom(c), () -> atom(c), () -> :(fresh()), () -> d > 0 ? lambda(d, c) : :(fresh()),
        () -> d > 0 ? :(collect($(atom(c)) for $(rv()) in 1:2)) : 1,
        () -> d > 0 ? :([$(atom(c)) for $(rv()) in 1:2 if $(rv()) isa Any]) : 1,
        () -> d > 0 ? Expr(:do, :(map([1])), (y = rv(); Expr(:->, Expr(:tuple, y), block(d - 1, inner(c; args=[y]))))) : 1,
        () -> d > 0 ? Expr(:let, :($(rv()) = $(value(d - 1, c))), Expr(:block, block(d - 1, scope(c)).args..., atom(c))) : 1))()
end

function stmt(d, c)
    x = rv(); f = rand(FNS)
    o = Any[() -> :($x = $(value(d, c))), () -> :($x = fresh()), () -> :(lg($x)), () -> :(lg($(atom(c)))),
        () -> :(@isdefined($x) ? lg($x) : lg(:undef)), () -> :(call($f)), () -> :(callall())]
    rand() < 0.3 && !(x in c.args) && push!(o, () -> Expr(:local, x), () -> Expr(:local, :($x = fresh())), () -> Expr(:local, f))
    if d > 0
        push!(o, () -> :(keep($(lambda(d, c)))), () -> :(keep($(lambda(d, c)))), () -> method(f, d, c), () -> method(f, d, c),
            () -> :(keep($f)), () -> Expr(:block, method(:f, d, c), method(:g, d, c)),
            () -> Expr(:if, :(rnd()), block(d - 1, c), (rand(Bool) ? [block(d - 1, c)] : [])...),
            () -> Expr(rand((:&&, :||)), :(rnd()), block(d - 1, c)),
            () -> Expr(:let, rand((Expr(:block), :($x = fresh()), :($x = $x))), block(d - 1, scope(c))),
            () -> Expr(:let, Expr(:block), Expr(:block, rand((:(local $x::Int), :(local $x::Int = fresh()), :(local $x::Number = $(atom(c))),
                :(local $x::$(isempty(c.sp) ? :Real : rand(c.sp))))), block(d - 1, scope(c)).args...)),
            () -> Expr(:while, :(tick() && rnd()), block(d - 1, scope(c; lp=true))),
            () -> Expr(:for, rand((:($x = 1:2), Expr(:block, :($x = 1:2), :($(rv()) = 1:2)))), block(d - 1, scope(c; lp=true))),
            () -> Expr(:try, Expr(:block, block(d - 1, scope(c)), :(mt()), block(d - 1, scope(c))), rand((false, x)), block(d - 1, scope(c; args=[x]))),
            () -> Expr(:try, block(d - 1, scope(c)), false, false, block(d - 1, scope(c; lp=false, lbl=Symbol[], fin=true))))
        c.fin || push!(o,
            () -> (l = Symbol(:B, LBL[] += 1); :(@label $l $(block(d - 1, (; c..., lp=false, lbl=[c.lbl; l]))))),
            () -> (l = Symbol(:L, LBL[] += 1); Expr(:block, :(rnd() && @goto $l), block(d - 1, c).args..., :(@label $l), stmt(d - 1, c))),
            () -> (l = Symbol(:L, LBL[] += 1); Expr(:block, :(@label $l), block(d - 1, c).args..., :(tick() && rnd() && @goto $l))))
        rand() < 0.2 && push!(o, () -> :(keep(Base.Experimental.@opaque $(rand((:(()), x, :($x::Int)))) -> $(block(d - 1, inner(c; args=[x]))))))
    end
    c.lp && push!(o, () -> :(rnd() && break), () -> :(rnd() && continue))
    isempty(c.lbl) || push!(o, () -> :(rnd() && break $(rand(c.lbl))))
    c.fn && push!(o, () -> :(rnd() && return $(atom(c))))
    rand(o)()
end

const CTX = (fn=true, fin=false, sp=Symbol[], lp=false, lbl=Symbol[], args=Symbol[])
"A function to call without arguments, or top-level code in a `let`."
function program()
    c = CTX
    args = Any[Expr(:kw, x, 0) for x in VARS if rand() < 0.3]
    rand() < 0.3 && (c = (; c..., sp=[:S]))
    locals = Any[Expr(:local, x) for x in [VARS; FNS] if rand() < 0.5 && !(x in map(a -> a.args[1], args))]
    c = (; c..., args=Symbol[a.args[1] for a in args])
    body = Expr(:block, locals..., block(3, c).args..., block(2, c).args..., atom(c))
    f = gensym(:p)
    if isempty(c.sp)
        rand() < 0.1 && return Expr(:block, Expr(:let, Expr(:block), Expr(:block, locals..., block(3, scope(c; fn=false)).args..., nothing)), :(() -> 0))
        return Expr(:function, Expr(:call, f, args...), body)
    end
    Expr(:function, Expr(:where, Expr(:call, f, Expr(:kw, :(z::S), 0), args...), rand((:S, :(S <: Integer)))), body)
end

reset!(salt) = (empty!(LOG); empty!(CLS); BUDGET[] = 60; COUNT[] = 0; SALT[] = salt)
"Run `f` with the random choices of `salt`: what it logs, and its value or exception."
function observe(f, salt)
    reset!(salt)
    r = try
        v = show_(Base.invokelatest(f)); callall(); v
    catch e
        Symbol(nameof(typeof(e)), e isa UndefVarError ? replace(string(e.var), r"^#\d+#" => "", r"^.*#kw_body#\d+$|^\d+$" => "#kw") : "")
    end
    (copy(LOG), r)
end

end
