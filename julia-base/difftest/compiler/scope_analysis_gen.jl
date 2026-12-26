# Program generators for scope_analysis.jl. `programs()` gives `(module, expression, softscope)`.

module T
fresh(args...) = 1
lg(x...) = nothing
const CLS = []
ga = 1; gb = 2
unesc(x) = x
unesc(x::Symbol) = (s = string(x); endswith(s, "_e") ? esc(Symbol(chop(s; tail=2))) : x)
unesc(x::Expr) = x.head in (:quote, :inert) ? x : Expr(x.head, map(unesc, x.args)...)
"Names that end in `_e` are escaped, the others stay hygienic."
macro hyg(ex)
    unesc(ex)
end
end

const NAMES = [:a, :b, :c, :ga, :gb]
const HYG = Ref(false)
rv() = (v = rand(NAMES); HYG[] && rand() < 0.5 ? Symbol(v, "_e") : v)
fnames() = rand([:f, :g, rv()])
const LBL = Ref(0)

block(d, c) = Expr(:block, Any[stmt(d, c) for _ in 1:rand(1:3)]...)
expr(d, c) = rand((
    () -> rv(), () -> :(fresh()), () -> :(fresh($(rv()))), () -> 1, () -> :(@isdefined($(rv()))),
    () -> d > 0 ? :(() -> $(block(d - 1, (loop=false, labels=Symbol[], fn=true)))) : 1,
    () -> d > 0 ? closure(d) : rv(),
    () -> d > 0 ? :([$(rv()) for $(rv()) in 1:2]) : 1,
    () -> d > 0 ? Expr(:let, :($(rv()) = $(expr(d - 1, c))), block(d - 1, c)) : rv(),
    () -> rand() < 0.1 ? :(Base.@locals) : rv()))()
argdecl() = rand((() -> rv(), () -> :($(rv())::Int), () -> :($(rv())::$(rand([:S, :R]))), () -> Expr(:kw, rv(), rv()),
    () -> :($(rv())::Vector{S})))()
function closure(d)
    args = unique([argdecl() for _ in 1:rand(0:2)])
    sig = Expr(:call, fnames(), args...)
    rand() < 0.15 && insert!(sig.args, 2, Expr(:parameters, Expr(:kw, rv(), rv())))
    if occursin("S", string(args)) || occursin("R", string(args))
        sig = Expr(:where, sig, rand((:S, :(S <: Integer))), rand((:R, :(R <: Vector{S}))))
        rand() < 0.5 && (sig = Expr(:where, sig.args[1], sig.args[3], sig.args[2]))
    end
    rand() < 0.2 && sig.head !== :where && (sig = Expr(:(::), sig, :Int))
    body = block(d - 1, (loop=false, labels=Symbol[], fn=true))
    rand() < 0.1 && pushfirst!(body.args, :(var"#self#"))
    Expr(:function, sig, body)
end

function stmt(d, c)
    x = rv()
    o = Any[() -> :($x = $(expr(d, c))), () -> :($x = fresh()), () -> :($x = $(rv())), () -> :(lg($x)),
        () -> :(push!(CLS, () -> lg($x))), () -> :(push!(CLS, () -> lg($x))),
        () -> :(push!(CLS, () -> ($x = 1))), () -> :($x += 1), () -> :(($x, $(rv())) = fresh())]
    rand() < 0.5 && push!(o, () -> Expr(:local, x), () -> Expr(:local, :($x = fresh())), () -> :(local $x::Int),
        () -> :(local $x::Int = $(rv())), () -> Expr(:local, x, rv()))
    rand() < (c.fn ? 0.1 : 0.4) && push!(o, () -> Expr(:global, x), () -> Expr(:global, :($x = fresh())))
    rand() < 0.03 && push!(o, () -> :(const $x = 1), () -> :($x::Int = 1), () -> Expr(:global, :($x::Int)))
    if d > 0
        push!(o, () -> Expr(:if, rand((:(fresh()), :(fresh() && ($x = 1; true)), :(($x = 1; fresh())), :(@isdefined($x)))),
                            block(d - 1, c), (rand(Bool) ? [block(d - 1, c)] : [])...),
            () -> Expr(rand([:&&, :||]), expr(d - 1, c), Expr(rand([:&&, :||]), :(fresh()), block(d - 1, c))),
            () -> Expr(:let, rand((Expr(:block), :($x = $(rv())), Expr(:block, x, :($(rv()) = 1)))), block(d - 1, c)),
            () -> Expr(:while, rand((:(fresh()), :(fresh() && ($x = 1; true)))), block(d - 1, (c..., loop=true))),
            () -> Expr(:for, rand((:($x = 1:2), :(($x, $(rv())) = fresh()), Expr(:block, :($x = 1:2), :($(rv()) = 1:2)))),
                       block(d - 1, (c..., loop=true))),
            () -> Expr(:try, block(d - 1, c), rand(Any[:e, false, x]), block(d - 1, c)),
            () -> Expr(:try, block(d - 1, c), :e, block(d - 1, c), false, block(d - 1, c)),
            () -> Expr(:try, block(d - 1, c), false, false, block(d - 1, (loop=false, labels=Symbol[], fn=c.fn))),
            () -> closure(d), () -> closure(d),
            () -> (l = Symbol(:B, LBL[] += 1); :(@label $l $(block(d - 1, (c..., labels=[c.labels; l]))))),
            () -> (l = Symbol(:L, LBL[] += 1); Expr(:block, :(fresh() && @goto $l), stmt(d - 1, c), :(@label $l), stmt(d - 1, c))),
            () -> (l = Symbol(:L, LBL[] += 1); Expr(:block, :(@label $l), stmt(d - 1, c), :(fresh() && @goto $l))))
        rand() < 0.1 && push!(o, () -> Expr(:for, Expr(:(=), Expr(:outer, x), :(1:2)), block(d - 1, (c..., loop=true))),
            () -> :(Base.Experimental.@opaque $x -> $(block(d - 1, (loop=false, labels=Symbol[], fn=true)))),
            () -> :(@hyg $(block(d - 1, c))), () -> :($(rv()).$(rv()) = 1),
            () -> :(struct $(gensym(:St)); $x::Int; $(gensym(:St))() = new($(rv())); end))
    end
    c.loop && push!(o, () -> :(fresh() && break), () -> :(fresh() && continue))
    isempty(c.labels) || push!(o, () -> :(fresh() && break $(rand(c.labels))))
    c.fn && push!(o, () -> :(fresh() && return $x))
    rand(o)()
end

function gen_fn()
    HYG[] = false
    f = Expr(:function, Expr(:call, gensym(:f), unique([argdecl() for _ in 1:rand(0:2)])...), nothing)
    occursin(r"\bS\b|\bR\b", string(f.args[1])) && (f.args[1] = Expr(:where, f.args[1], :S, :R))
    f.args[2] = block(3, (loop=false, labels=Symbol[], fn=true))
    append!(f.args[2].args, block(2, (loop=false, labels=Symbol[], fn=true)).args)
    return (T, f, rand(Bool))
end
function gen_top()
    HYG[] = rand() < 0.4
    b = stmt(3, (loop=false, labels=Symbol[], fn=false))
    HYG[] && (b = :(@hyg $b))
    return (T, b, rand(Bool))
end

function toplevel_exprs!(f, m, e)
    if e isa Expr && e.head in (:toplevel, :block)
        foreach(x -> toplevel_exprs!(f, m, x), e.args)
    elseif e isa Expr && e.head === :module
        n = e.args[end-1]
        m2 = isdefined(m, n) && getglobal(m, n) isa Module ? getglobal(m, n) : m
        toplevel_exprs!(f, m2, e.args[end])
    elseif e isa Expr
        f(m, e)
    end
end
function real_programs()
    out = Tuple{Module,Any,Bool}[]
    share = normpath(joinpath(Sys.BINDIR, "..", "share", "julia"))
    files = Tuple{Module,String}[]
    walk(m, d) = for (r, _, fs) in walkdir(d; follow_symlinks=true), f in fs
        endswith(f, ".jl") && push!(files, (m, joinpath(r, f)))
    end
    walk(Base, joinpath(share, "base")); walk(Base.Compiler, joinpath(share, "Compiler", "src"))
    walk(JL, joinpath(share, "JuliaLowering", "src")); walk(Main, joinpath(share, "test"))
    for d in readdir(joinpath(share, "stdlib"); join=true), p in readdir(d; join=true)
        isdir(joinpath(p, "src")) && walk(Main, joinpath(p, "src"))
        isdir(joinpath(p, "test")) && walk(Main, joinpath(p, "test"))
    end
    for (m, p) in files
        e = try Meta.parseall(read(p, String); filename=p) catch; continue end
        toplevel_exprs!((m, x) -> push!(out, (m, x, false)), m, e)
    end
    println("$(length(files)) files, $(length(out)) expressions")
    return out
end

programs() = MODE == "real" ? Iterators.take(real_programs(), CASES) :
    (MODE == "fn" ? gen_fn() : gen_top() for _ in 1:CASES)
