# Differential test of the Lean model of the parts of JuliaLowering/src/desugaring.jl for
# assignments, indexing, comparison chains, broadcasting, comprehensions, loops, `let`, arrays and
# calls (JuliaLean/JuliaLowering/src/desugaring/assign.lean) against the pinned Julia
# (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA --compile=min difftest/compiler/desugar_assign.jl --cases 7500 --seed 1 [--run 1] [--show 3]
#     $JULIA difftest/compiler/desugar_assign.jl --file programs.txt    # programs between empty lines
#
# A case is a `let` block with variables for numbers, arrays, tuples, a box and an iterator that can
# run once. Its statements are assignments, destructuring with slurps, splats, `_`, nested targets
# and `(; q, p)`, chains, `op=`, `.=`, `.op=`, `for` with `outer`, `break` and `continue`, `let`,
# `if`, and `local x::Int = y`. Its expressions are indexing with `begin`, `end` and splats,
# comparison chains, dotted calls, comprehensions with filters, named tuples, keyword calls and
# array syntax. `lg(x)` logs `x`, and the last line shows all variables. Function definitions,
# `const`, `global`, `try` and macros are not covered.
#
# Three comparisons:
#   TREE   the tree of `expand_forms_2` equals the one of the model, or both give the same
#          LoweringError. Names and temporaries are numbered by their first use.
#   MODEL  in Lean, the desugared program does what the source program does, by the evaluator in
#          assign/Semantics.lean. The model also has a switch for candidate fixes of the known bugs.
#          A difference is known if it is gone with the fixes.
#   RUN    the program, lowered and run by Julia, does what Lean says about the desugared program
#
# Runs with Julia 1.15.0-DEV.1496 (66a914b83c), all with exit status 0:
#   --compile=min  --cases 7500  seeds 101-108    60000 cases
#   --compile=yes  --cases 2000  seeds 201-203     6000 cases
# 66000 cases in all: the trees (65154) and the errors (846) agree in every case. RUN agrees in all
# 56970 comparable programs. MODEL agrees in 54481 programs. The other tallies of MODEL:
#   known (gone with the fixes)  1291  desugar-destructure-splat-rhs, -chain-rhs-variable,
#                                      -destructure-value, -destructure-index-order,
#                                      -kwcall-argument-order, -typed-comprehension-repeated-variable
#   known (empty splat)            61  desugar-end-empty-splat
#   ORDER                         862  only the order of the log differs. The manual leaves it open
#                                      for `a[f()] = g()` and in comparison chains.
#   ORDER (value)                   3  the same, where the order changes a value: `a[i, x...] = i += 1`
# Not answered: 7539 programs where the source evaluator does not know a value (such as an array of
# mixed types or a variable that desugar-slurp-not-declared does not declare), 901 where only the
# other one does not, and 16 that run out of fuel. RUN leaves out these programs if the desugared one
# has no answer, 106 whose result has no text, and 120 with desugar-nested-splat-rhs.
# 2975 more programs that JuliaSyntax or the first pass rejects were replaced by new ones.

include(joinpath(@__DIR__, "common.jl"))
using .CFGSer: ja, jo
using Random
const JL = Base.JuliaLowering
const JS = Base.JuliaSyntax

## The functions that programs call

module Env
    code(x::Int) = x
    code(x::Bool) = Int(x)
    code(::Nothing) = -1
    code(@nospecialize x) = -4
    const LOG = Int[]
    lg(@nospecialize x) = (push!(LOG, code(x)); x)
    arr(xs...) = Any[xs...]
    mat(a, b, c, d) = (m = Matrix{Any}(undef, 2, 2); m .= reshape(Any[a, b, c, d], 2, 2); m)
    mutable struct Box; x::Any; end
    box(@nospecialize x) = Box(x)
    # An iterator without a length, which each step makes shorter.
    struct Itr; v::Vector{Any}; end
    itr(xs...) = Itr(Any[xs...])
    Base.iterate(s::Itr, _=nothing) = isempty(s.v) ? nothing : (popfirst!(s.v), nothing)
    Base.IteratorSize(::Type{Itr}) = Base.SizeUnknown()
    kf(args...; kws...) = (args, values(kws))

    list(xs) = join(map(text, xs), ",")
    text(x::Int) = string(x)
    text(x::Bool) = string(Int(x))
    text(::Nothing) = "nothing"
    text(x::Tuple) = "($(list(collect(Any, x))))"
    text(x::NamedTuple) = "nt($(list(collect(Any, x))))"
    text(x::UnitRange) = "$(first(x)):$(last(x))"
    text(x::Array) = "[$(join(size(x), ", "))][$(list(vec(x)))]"
    text(x::BitArray) = "[$(join(size(x), ", "))][$(list(vec(x)))]"
    text(x::SubArray) = "[$(join(size(x), ", "))][$(list(vec(collect(x))))]"
    text(x::Box) = "box($(text(x.x)))"
    text(x::Itr) = "itr($(list(x.v)))"
    text(@nospecialize x) = "?"
end

## Generator

mutable struct Gen
    rng::Xoshiro
    n::Int
    size::Int
    loops::Int
    names::Int
    ints::Vector{String}
end
num!(g) = (g.n += 1; string(g.n))
pick(g, xs) = rand(g.rng, xs)
rare(g, p) = rand(g.rng) < p

ivar(g) = pick(g, g.ints)
avar(g) = pick(g, ("a", "a", "b"))
tvar(g) = pick(g, ("t", "u"))
lgn(g) = "lg($(num!(g)))"

"""An index of a dimension with `n` elements."""
function index(g, d, n=3)
    r = rand(g.rng)
    r < 0.25 ? string(rand(g.rng, 1:n)) : r < 0.40 ? "lg($(rand(g.rng, 1:n)))" :
    r < 0.60 ? "end" : r < 0.66 ? "begin" : r < 0.72 ? "end+0" : r < 0.88 ? ivar(g) :
    r < 0.92 ? "begin+$(rand(g.rng, 0:n-1))" : r < 0.96 && d > 0 ? "lg($(index(g, d - 1, n)))" :
    d > 0 ? "$(avar(g))[$(index(g, d - 1))]" : "1"
end
splatidx(g, n) = (r = rand(g.rng); r < 0.3 ? "()..." : r < 0.6 ? "($(rand(g.rng, 1:n)),)..." :
    r < 0.8 ? "lg(($(rand(g.rng, 1:n)),))..." : "(1:1)...")

"""An indexed element, as a target or a value."""
function elem(g, d)
    r = rand(g.rng)
    base = r < 0.6 ? avar(g) : "m"
    rare(g, 0.15) && (base = "lg($base)")
    is = if occursin("m", base)
        rare(g, 0.15) ? [index(g, d)] : rare(g, 0.06) ? [index(g, d, 2), index(g, d, 2), "1"] : [index(g, d, 2), index(g, d, 2)]
    else
        rare(g, 0.08) ? [index(g, d), "1"] : [index(g, d)]
    end
    if rare(g, 0.15)
        insert!(is, rand(g.rng, 1:length(is)+1), splatidx(g, 2))
        rare(g, 0.5) && length(is) > 1 && popat!(is, rand(g.rng, 1:length(is)))
        rare(g, 0.1) && insert!(is, rand(g.rng, 1:length(is)+1), splatidx(g, 2))
    end
    return "$base[$(join(is, ", "))]"
end

function int(g, d)
    g.size -= 1
    r = rand(g.rng)
    (d <= 0 || g.size < 0) && return r < 0.4 ? ivar(g) : r < 0.7 ? lgn(g) : string(rand(g.rng, 1:3))
    r < 0.15 ? ivar(g) : r < 0.30 ? lgn(g) : r < 0.35 ? string(rand(g.rng, 1:3)) :
    r < 0.50 ? "($(int(g, d-1)) $(pick(g, ("+", "*"))) $(int(g, d-1)))" :
    r < 0.70 ? elem(g, d-1) : r < 0.75 ? "$(tvar(g))[$(rand(g.rng, 1:2))]" :
    r < 0.80 ? "r.x" : r < 0.85 ? "lg($(int(g, d-1)))" : r < 0.90 ? "($(cond(g, d-1)) ? $(int(g, d-1)) : $(int(g, d-1)))" :
    r < 0.92 ? "(let $(ivar(g)) = $(int(g, d-1)); $(int(g, d-1)) end)" : r < 0.94 ? "true" :
    r < 0.96 ? "($(int(g, d-1)))::$(pick(g, ("Int", "Any")))" :
    r < 0.97 ? "begin; $(stmt(g, d-1)); $(int(g, d-1)); end" : "begin; $(assign(g, d-1)); end"
end

cmp(g) = pick(g, ("<", "<", "=="))
function cond(g, d)
    r = rand(g.rng)
    r < 0.3 ? "$(int(g, d-1)) < $(int(g, d-1))" :
    r < 0.8 ? join([int(g, d-1); [" $(cmp(g)) $(int(g, d-1))" for _ in 1:rand(g.rng, 2:3)]]) :
    r < 0.9 ? "$(int(g, d-1)) == 1 && $(int(g, d-1)) < 4" : "$(int(g, d-1)) == 1 || $(int(g, d-1)) < 4"
end

"""A dotted expression."""
function dotted(g, d)
    r = rand(g.rng)
    leaf() = (q = rand(g.rng); q < 0.35 ? avar(g) : q < 0.45 ? "lg($(avar(g)))" : q < 0.6 ? "a[1:end]" :
        q < 0.7 ? "arr($(int(g, 0)), $(int(g, 0)), 1)" : q < 0.75 ? "arr($(int(g, 0)))" : q < 0.8 ? "($(int(g, 0)), 2, 3)" : int(g, d - 1))
    d <= 0 && return leaf()
    sub() = rare(g, 0.4) ? dotted(g, d - 1) : leaf()
    r < 0.45 ? "($(sub()) .$(pick(g, ("+", "*"))) $(sub()))" :
    r < 0.60 ? "$(pick(g, ("+", "*"))).($(sub()), $(sub()))" :
    r < 0.80 ? "($(sub()) $(pick(g, (".<", ".==", "<"))) $(sub()) .$(cmp(g)) $(sub())" *
        (rare(g, 0.4) ? " $(rare(g, 0.6) ? "." : "")$(cmp(g)) $(sub()))" : ")") :
    r < 0.88 ? "(($(sub()) .< $(sub())) $(pick(g, (".&&", ".||"))) ($(sub()) .== $(sub())))" :
    "($(sub()) .< $(sub()))"
end

function fresh!(g)
    g.names += 1
    v = "v$(g.names)"
    return v
end

function comprehension(g, d, typed)
    old = copy(g.ints)
    iter(d) = (r = rand(g.rng); r < 0.35 ? "1:$(rand(g.rng, 1:3))" : r < 0.5 ? "lg($(tvar(g)))" : r < 0.6 ? avar(g) :
        r < 0.7 ? "(1, 2)" : r < 0.8 ? "itr(1, 2, 3)" : r < 0.9 ? "1:$(ivar(g))" : "($(int(g, d-1)), 2)")
    clauses = String[]
    for _ in 1:(rare(g, 0.7) ? 1 : 2)
        specs = String[]; new = String[]
        nspecs = rare(g, 0.6) ? 1 : 2
        for _ in 1:nspecs
            v = rare(g, 0.7) ? fresh!(g) : pick(g, ("i", "v0"))
            it = iter(d)
            # `product` reads an iterator more than once.
            nspecs > 1 && startswith(it, "itr") && (it = "a")
            push!(specs, "$v in $it"); push!(new, v)
        end
        append!(g.ints, new)
        push!(clauses, "for $(join(specs, ", "))" * (rare(g, 0.25) ? " if $(cond(g, d-1))" : ""))
    end
    body = rare(g, 0.08) ? "($(ivar(g)) = $(int(g, d-1)))" : rare(g, 0.1) ? "($(ivar(g)), $(ivar(g)))" : int(g, d-1)
    g.ints = old
    return "$(typed ? pick(g, ("Int", "Any")) : "")[$body $(join(clauses, " "))]"
end

function array(g, d)
    g.size -= 1
    r = rand(g.rng)
    (d <= 0 || g.size < 0) && return avar(g)
    r < 0.2 ? avar(g) : r < 0.4 ? "arr($(int(g, d-1)), $(int(g, d-1)), $(int(g, d-1)))" :
    r < 0.45 ? "arr($(tuple_(g, d-1))..., 2)" : r < 0.55 ? "[$(int(g, d-1)), $(int(g, d-1)), $(int(g, 0))]" :
    r < 0.60 ? "$(avar(g))[1:$(index(g, 0))]" : r < 0.8 ? dotted(g, d) : comprehension(g, d, rare(g, 0.5))
end

function tuple_(g, d)
    g.size -= 1
    r = rand(g.rng)
    (d <= 0 || g.size < 0) && return tvar(g)
    r < 0.3 ? tvar(g) : r < 0.55 ? "($(int(g, d-1)), $(int(g, d-1)))" :
    r < 0.65 ? "($(int(g, d-1)), $(tuple_(g, d-1))...)" : r < 0.7 ? "($(tvar(g))..., $(int(g, d-1)))" :
    r < 0.75 ? "lg($(tuple_(g, d-1)))" : r < 0.80 ? "((($(tvar(g)),)...)...,)" :
    r < 0.84 ? "kf($(int(g, d-1)), $(tvar(g))...; q=$(int(g, d-1)))[1]" :
    r < 0.88 ? "kf($(int(g, d-1)), p=$(int(g, d-1)), $(int(g, d-1)))" :
    r < 0.90 ? "kf(; p=$(int(g, d-1)), $(ivar(g)))[2]" :
    r < 0.92 ? "kf($(int(g, d-1)); (; p=$(int(g, d-1)))...)" :
    r < 0.96 ? "(t[1], 2, a...)" : "($(int(g, d-1)), $(assign(g, d-1)) + 1)"
end

value(g, d) = (r = rand(g.rng); r < 0.5 ? int(g, d) : r < 0.75 ? array(g, d) : tuple_(g, d))

"""The target of an assignment and a kind: what it can hold."""
function target(g, d)
    r = rand(g.rng)
    r < 0.45 ? ivar(g) : r < 0.75 ? elem(g, d) : r < 0.82 ? "r.x" : r < 0.86 ? "lg(r).x" :
    r < 0.90 ? "_" : r < 0.94 ? avar(g) : r < 0.97 ? tvar(g) : ivar(g)
end

function pattern(g, d)
    n = rand(g.rng, 1:3)
    ts = [d > 0 && rare(g, 0.12) ? pattern(g, d - 1)[1] : target(g, d) for _ in 1:n]
    slurp = 0
    if rare(g, 0.3)
        slurp = rand(g.rng, 1:n)
        ts[slurp] = pick(g, ("t...", "u...", "a...", "b...", "r.x...", "_...", "lg(r).x...", "i..."))
    end
    return "($(join(ts, ", ")),)", n, slurp
end

function rhs(g, d, n, slurp)
    r = rand(g.rng)
    if r < 0.7
        m = slurp > 0 ? max(n - 1, 0) + rand(g.rng, 0:2) : n + (rare(g, 0.1) ? 1 : 0)
        ts = Any[rare(g, 0.15) ? tuple_(g, d-1) : rare(g, 0.2) ? pick(g, g.ints) : int(g, d-1) for _ in 1:m]
        if rare(g, 0.35)
            sp = pick(g, ("t...", "a...", "u...", "s...", "lg(t)...", "itr(1, 2, 3)...", "1:3...", "b..."))
            q = rare(g, 0.6) ? max(length(ts), 1) : rand(g.rng, 1:length(ts)+1)
            q <= length(ts) && rare(g, 0.7) ? (ts[q] = sp) : insert!(ts, q, sp)
        end
        rare(g, 0.03) && push!(ts, "((t,)...)...")
        return "($(join(ts, ", "))$(length(ts) == 1 ? "," : ""))"
    end
    r < 0.8 ? tvar(g) : r < 0.9 ? avar(g) : r < 0.92 ? "s" : r < 0.96 ? "arr($(int(g, d-1)), $(int(g, d-1)), 5)" :
    "identity($(tuple_(g, d-1)))"
end

function assign(g, d)
    r = rand(g.rng)
    if r < 0.5
        (l, n, s) = pattern(g, d)
        return "$l = $(rhs(g, d, n, s))"
    elseif r < 0.62
        return "$(target(g, d)) = $(assign(g, d))"
    elseif r < 0.70
        return "$(elem(g, d)) $(pick(g, ("+=", "*="))) $(int(g, d))"
    elseif r < 0.75
        return "$(ivar(g)) += $(int(g, d))"
    elseif r < 0.78
        return "$(pick(g, ("r.x", "lg(r).x"))) += $(int(g, d))"
    elseif r < 0.84
        l = pick(g, (avar(g), "$(avar(g))[$(index(g, 0)):end]", "lg($(avar(g)))[1:$(index(g, 0))]", "m", "$(avar(g))[$(index(g, 0))]"))
        return "$l $(pick(g, (".=", ".+=", ".*=", ".="))) $(dotted(g, d))"
    elseif r < 0.87
        return "$(ivar(g)) = z = $(rare(g, 0.3) ? "true" : int(g, d))"
    elseif r < 0.89
        return "(; q, p) = (p=$(int(g, d)), q=$(int(g, 0)))"
    end
    l = target(g, d)
    v = l in ("a", "b") ? array(g, d) : l in ("t", "u") ? tuple_(g, d) : int(g, d)
    return "$l = $v"
end

function loop(g, d)
    old = copy(g.ints)
    g.loops += 1
    specs = String[]; new = String[]
    for _ in 1:rand(g.rng, 1:3)
        outer = rare(g, 0.15)
        v = outer ? pick(g, ("i", "j", "k")) : rare(g, 0.6) ? fresh!(g) : pick(g, ("i", "j", "v0"))
        r = rand(g.rng)
        if !outer && rare(g, 0.12)
            w = fresh!(g)
            push!(specs, "($v, $w) in ((1, 2), t, a)")
            append!(new, (v, w))
        else
            it = r < 0.5 ? "1:$(rand(g.rng, 1:3))" : r < 0.7 ? tvar(g) : r < 0.8 ? "$(avar(g))" : r < 0.9 ? "itr(3, 4)" : "1:$(ivar(g))"
            push!(specs, "$(outer ? "outer " : "")$v in $it")
            push!(new, v)
        end
        append!(g.ints, new)
    end
    body = String[]
    for _ in 1:rand(g.rng, 1:2)
        push!(body, rare(g, 0.2) ? "$(cond(g, d-1)) && $(pick(g, ("break", "continue")))" : stmt(g, d-1))
    end
    push!(body, "lg($(ivar(g)))")
    g.ints = old
    return "for $(join(specs, ", "))\n$(join(body, "\n"))\nend"
end

function stmt(g, d)
    g.size -= 1
    (d <= 0 || g.size < 0) && return assign(g, 0)
    r = rand(g.rng)
    if r < 0.70
        return assign(g, d)
    elseif r < 0.82 && g.loops < 2
        return loop(g, d)
    elseif r < 0.92
        old = copy(g.ints)
        v = rare(g, 0.5) ? fresh!(g) : pick(g, ("i", "j"))
        b = rare(g, 0.6) ? "$v = $(int(g, d-1))" : rare(g, 0.3) ? "$v::Int = $(int(g, d-1))" :
            "($v, w$(rare(g, 0.3) ? "..." : "")) = $(tuple_(g, d-1))"
        push!(g.ints, v)
        s = "let $b\n$(stmt(g, d-1))\nlg($v)\nend"
        g.ints = old
        return s
    elseif r < 0.96
        return "if $(cond(g, d-1))\n$(stmt(g, d-1))\nelse\n$(stmt(g, d-1))\nend"
    end
    r < 0.98 && return "let\nlocal v$(g.names += 1)::Int = $(int(g, d-1))\n(v$(g.names), i) = $(tvar(g))\nlg(v$(g.names))\nend"
    return "lg($(value(g, d-1)))"
end

"""Array syntax, which only the tree comparison uses."""
function concat(g, d)
    x() = (r = rand(g.rng); r < 0.15 ? "t..." : r < 0.25 && d > 0 ? concat(g, d - 1) : int(g, 0))
    nx() = rare(g, 0.03) ? "t..." : int(g, 0)
    T = rare(g, 0.3) ? "Any" : ""
    r = rand(g.rng)
    if r < 0.2
        return "$T[$(join([x() for _ in 1:rand(g.rng, 1:3)], " "))]"
    elseif r < 0.4
        return "$T[$(join([join([x() for _ in 1:rand(g.rng, 1:3)], " ") for _ in 1:rand(g.rng, 2:3)], "; "))]"
    end
    row = rare(g, 0.5)
    function part(k)
        k == 0 && return nx()
        n = rare(g, 0.6) ? 2 : rand(g.rng, 1:3)
        sep = k == 1 ? (row ? " " : "; ") : k == 2 ? (row ? "; " : ";; ") : k == 3 ? ";;; " : ";;;; "
        return join([part(rare(g, 0.1) && k > 1 ? k - 2 : k - 1) for _ in 1:n], sep)
    end
    return "$T[$(part(rand(g.rng, 1:4)))]"
end

function program(rng)
    g = Gen(rng, 10, rand(rng, 6:30), 0, 0, ["i", "j", "k", "z", "i", "j", "k"])
    d = rand(rng, 1:3)
    body = [stmt(g, d) for _ in 1:rand(rng, 1:3)]
    e = rare(g, 0.5) ? "begin; $(assign(g, d)); end" : rare(g, 0.06) ? concat(g, 1) : value(g, d)
    return """let i = $(rand(rng, 1:2)), j = $(rand(rng, 1:3)), k = 3, a = arr(1, 2, 3), b = a, m = mat(1, 2, 3, 4), t = (1, 2), u = (7, 8, 9), r = box(1), s = itr(4, 5, 6), p = 0, q = 0, o
    local z::Int = 5
    $(rare(g, 0.7) ? "b = arr(4, 5, 6)" : "0")
    $(join(body, "\n    "))
    o = $e
    (o, i, j, k, z, a, b, m, t, u, r, s, p, q)
    end"""
end

## Serialize syntax trees

const USER = Dict("x" => 0, "_" => 1)
usernum(s) = s == "begin" ? -1 : s == "end" ? -2 : get!(() -> length(USER), USER, s)
const IDENTS = Dict("lg" => "lg", "arr" => "arr", "+" => "add", "*" => "mul", "<" => "lt", "==" => "eq",
    "=>" => "pairArrow", ":" => "colon", "Int" => "tyInt", "Any" => "tyAny", "kf" => "kf", "mat" => "mat",
    "box" => "box", "itr" => "itr", "identity" => "identity")
const TOPS = Dict("setindex!" => "setindex", "getindex" => "getindex", "firstindex" => "firstindex",
    "lastindex" => "lastindex", "length" => "length", "+" => "add", "indexed_iterate" => "indexedIterate",
    "rest" => "rest", "split_rest" => "splitRest", "iterate" => "iterate", "getproperty" => "getproperty",
    "setproperty!" => "setproperty", "broadcasted" => "broadcasted",
    "broadcasted_kwsyntax" => "broadcastedKwsyntax", "andand" => "andand", "oror" => "oror",
    "dotview" => "dotview", "dotgetproperty" => "dotgetproperty", "identity" => "identity",
    "materialize" => "materialize", "materialize!" => "materializeB", "&" => "band", "first" => "first",
    "LinearIndices" => "linearIndices", "add_int" => "addInt", "IteratorSize" => "iteratorSize",
    "SizeUnknown" => "sizeUnknown", "_array_for" => "arrayFor", "push!" => "push", "product" => "product",
    "Filter" => "filter", "Generator" => "generator", "Flatten" => "flatten", "collect" => "collect",
    "not_int" => "notInt", "vect" => "vect", "hcat" => "hcat", "typed_hcat" => "typedHcat",
    "vcat" => "vcat", "typed_vcat" => "typedVcat", "hvcat" => "hvcat", "typed_hvcat" => "typedHvcat",
    "hvcat_rows" => "hvcatRows", "typed_hvcat_rows" => "typedHvcatRows", "hvncat" => "hvncat",
    "typed_hvncat" => "typedHvncat", "merge" => "merge", "isempty" => "isempty", "string" => "string",
    "convert" => "convert", "BroadcastFunction" => "broadcastFunction")
const CORES = Dict("getfield" => "getfield", "tuple" => "tuple", "_apply_iterate" => "applyIterate",
    "kwcall" => "kwcall", "NamedTuple" => "namedTuple", "typeassert" => "typeassert", "isa" => "isa",
    "===" => "egal", "apply_type" => "applyType", "Any" => "tyAny", "Int" => "tyInt")

# New names and SSA values get the numbers of the order in which they are in the tree.
struct Enc
    ssa::Dict{Any,Int}
    new::Dict{Any,Int}
end
Enc() = Enc(Dict(), Dict())
num(d, k) = get!(() -> length(d), d, k)

function enc(e::Enc, st)
    k = JL.head(st)
    one(h, x) = "[\"$h\",$x]"
    kids(cs) = map(c -> enc(e, c), cs)
    if k === :identifier
        s = st.value::String
        st.context.internal && return one("new", num(e.new, JL.NameKey(st)))
        haskey(IDENTS, s) && return one("ident", "\"$(IDENTS[s])\"")
        return one("x", usernum(s))
    end
    k === :bindingid && return one("ssa", num(e.ssa, st.value))
    if k === :value
        v = st.value
        v isa Bool && return one("bool", v)
        v isa Int && return one("int", v)
        v === Int && return one("ident", "\"tyInt\"")
        error("value $v")
    end
    k === :symbol && return st.value == "require_existing_locals" ? "[\"require_existing_locals\"]" : one("symbol", usernum(st.value))
    k === :top && return one("top", "\"$(TOPS[st.value])\"")
    k === :core && return st.value == "nothing" ? "[\"nothing\"]" : one("core", "\"$(CORES[st.value])\"")
    cs = JL.is_leaf(st) ? JL.SyntaxTree[] : JL.children(st)
    if k in (:symbolicblock, :break) && !isempty(cs) && JL.head(cs[1]) === :symboliclabel
        return ja(vcat(["\"$k $(cs[1].value)\""], kids(cs[2:end])))
    end
    h = k === :. && length(cs) == 1 ? "dotop" : k === :elseif || k === :? ? "if" : string(k)
    return ja(vcat(["\"$h\""], kids(cs)))
end

## Lowering

const ERRORS = ["invalid assignment location in let" => "letLocation", "invalid assignment location" => "invalidLocation",
    "multiple `...` in destructuring" => "multipleSlurp",
    "more variables on left hand side" => "tooFewValues", "property destructuring must" => "propertySemicolon",
    "misplaced assignment" => "misplacedAssignment", "unexpected semicolon in array" => "semicolonInArray",
    "unexpected semicolon in tuple" => "semicolonInTuple", "invalid multiple assignment" => "multipleLocation",
    "repeated " => "repeatedName", "badly nested rows" => "nestedRows", "unsupported dimension" => "badDimension",
    "invalid named tuple element" => "invalidElement", "invalid keyword argument" => "invalidElement",
    "invalid named tuple field name" => "fieldName", "cannot be mixed" => "mixedRows", "splatting ... in an `ncat`" => "ncatSplat"]
errname(e) = e isa JL.LoweringError ?
    (i = findfirst(p -> occursin(p[1], e.msg), ERRORS); i === nothing ? "? $(e.msg)" : ERRORS[i][2]) : "? $e"

function newmod()
    m = Module()
    Base.set_syntax_version(m, v"1.15")
    for f in (:lg, :arr, :mat, :box, :itr, :kf)
        Core.eval(m, :(const $f = $(getfield(Env, f))))
    end
    return m
end

# `->` belongs to the model of function definitions, so the tree comparison keeps it, with an
# expanded body. The world that runs programs is older than this method and does not see it.
function keep_arrows()
    JL.activate!(true)
    Core.eval(JL, quote
        function expand_function_def(ctx::DesugaringContext, src, raw_args, wheres, body, rett)
            @ast ctx src [:-> [:tuple raw_args[2:end]...] expand_forms_2(ctx, body)]
        end
    end)
end

function run_julia(m, src)
    empty!(Env.LOG)
    out = try
        "val " * Base.invokelatest(Env.text, include_string(m, src))
    catch e
        e isa InterruptException && rethrow()
        e isa LoadError && (e = e.error)
        e isa JL.LoweringError ? "lowering: $(e.msg)" : "throw"
    end
    return out, "[$(join(Env.LOG, ","))]"
end

mutable struct Case
    src::String
    tree::String
    err::String
end

function main(args)
    opts = Dict("cases" => "2000", "seed" => "1", "run" => "1", "show" => "3", "file" => "",
                "exe" => joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff"))
    for i in 1:2:length(args)
        opts[args[i][3:end]] = args[i+1]
    end
    rng = Xoshiro(parse(Int, opts["seed"]))
    every = parse(Int, opts["run"]); show = parse(Int, opts["show"])
    keep_arrows()
    cases = Dict{Int,Case}(); tally = Dict{String,Int}(); shown = Dict{String,Vector{String}}()
    note(k) = (tally[k] = get(tally, k, 0) + 1)
    function report(k, c, more)   # keep the shortest programs
        note(k)
        l = push!(get!(shown, k, String[]), "$(c.src)\n$more\n")
        length(l) > show && pop!(sort!(l, by=length))
    end
    lower = newmod()
    file, io = mktemp(); id = 0; n = parse(Int, opts["cases"])
    given = isempty(opts["file"]) ? nothing : split(read(opts["file"], String), "\n\n")
    given === nothing || (n = length(given))
    while id < n
        src = given === nothing ? program(rng) : String(given[id + 1])
        w = Base.get_world_counter()
        local dst, st1
        try
            st = JS.parsestmt(JL.SyntaxTree, src; version=v"1.15")
            st1 = JL.expand_forms_1(JL.rebase_layers(st, lower), w, true)
            JL.validation_ok(JL.valid_st1(st1)) || (note("invalid"); given === nothing || (id += 1); continue)
            dst = Base.invokelatest(JL.est_to_dst, st1)
        catch e
            e isa InterruptException && rethrow()
            given === nothing || println("PARSE ", src, "\n", first(sprint(showerror, e), 600))
            note("parse error"); given === nothing || (id += 1); continue
        end
        id += 1
        c = cases[id] = Case(src, "", "")
        println(io, jo("id" => id, "da" => enc(Enc(), dst)))
        haskey(ENV, "DBG") && println(src, "\n", enc(Enc(), dst))
        try
            # `expand_forms_2(st1, w)` without its last check, which does not know `->`
            ctx = JL.DesugaringContext(JL.base_layer(st1.context), JL.Bindings(), Dict{Int,Any}(), w)
            c.tree = enc(Enc(), Base.invokelatest(JL.expand_forms_2, ctx, dst))
        catch e
            e isa InterruptException && rethrow()
            e isa JL.LoweringError || rethrow()
            c.err = errname(e)
        end
    end
    close(io)
    answered = 0; runs = 0
    for line in eachline(pipeline(`$(split(opts["exe"]))`; stdin=file))
        m = match(r"^\{\"id\":(\d+),\"r\":\{(.*)\}\}$", line)
        m === nothing && (println("BAD ANSWER ", first(line, 500)); note("bad answer"); continue)
        answered += 1
        c = pop!(cases, parse(Int, m[1])); r = m[2]
        e = match(r"^\"err\":\"(\w*)\"", r)
        if e !== nothing
            e[1] == c.err ? note("TREE ok (error)") : report("TREE", c, "Julia: $(c.err)\nLean:  $(e[1])")
            continue
        end
        p = match(r"^\"fixed\":\[\"(.*?)\",(\[[-\d,]*\])\],\"out\":\[\"(.*?)\",(\[[-\d,]*\])\],\"src\":\[\"(.*?)\",(\[[-\d,]*\])\],\"tree\":\"?(.*?)\"?$", r)
        p === nothing && (println("BAD ANSWER ", first(line, 500)); note("bad answer"); continue)
        tree = replace(p[7], "\\\"" => "\"")
        if tree != c.tree
            report("TREE", c, "Julia: $(c.tree) $(c.err)\nLean:  $tree")
            continue
        end
        note("TREE ok")
        fixed, fixedlog, out, outlog, spec, speclog = p[1], p[2], p[3], p[4], p[5], p[6]
        sorted(l) = sort(split(l[2:end-1], ","))
        # 2: the same, 1: only the order of the log differs, 0: different
        same(o, l) = o != spec ? 0 : l == speclog ? 2 : o == "throw" || sorted(l) == sorted(speclog) ? 1 : 0
        if "fuel" in (out, spec, fixed) || spec == "stuck"
            spec == "stuck" ? (haskey(ENV, "STUCK") ? report("STUCK", c, "") : note("MODEL source stuck")) : note("MODEL fuel")
        elseif out == "stuck" && fixed == "stuck"
            note("MODEL stuck")
        else
            q = same(out, outlog); qf = same(fixed, fixedlog)
            more = "before $spec $speclog\nafter  $out $outlog\nfixed  $fixed $fixedlog"
            q == 2 ? note("MODEL ok") : q == 1 ? report("ORDER", c, more) :
            fixed == "stuck" ? note("MODEL fix stuck") : qf > 0 ? report("MODEL known (gone with the fixes)", c, more) :
            occursin("()...", c.src) && occursin("end", c.src) ? report("MODEL known (empty splat)", c, more) :
            occursin(r"(\.\.\.|\bend\b|\bbegin\b)[^\[\]=\n]*\] = ", c.src) ? report("ORDER (value)", c, more) : report("MODEL", c, more)
            qf == 0 && q > 0 && fixed != "stuck" && report("FIXES", c, more)
        end
        (out == "fuel" || out == "stuck") && given === nothing && continue
        if parse(Int, m[1]) % every == 0
            runs += 1
            got, log = run_julia(newmod(), c.src)
            if any(x -> occursin("?", x) || occursin("...", x), (got, out))
                note("RUN no text")
            else
                got == out && log == outlog ? note("RUN ok") :
                    startswith(got, "lowering: unrecognized form out") && occursin("...)...", c.src) ? report("RUN known (nested splat)", c, got) : report("RUN", c, "Lean  $out $outlog\nJulia $got $log")
            end
        end
    end
    rm(file)
    for (k, l) in sort!(collect(shown), by=first), x in l
        println("== $k\n$x")
    end
    foreach(k -> println(rpad(k, 28), tally[k]), sort!(collect(keys(tally))))
    println("SEED $(opts["seed"]) ANSWERED $answered of $id, runs in Julia $runs")
    bad = ("TREE", "RUN", "MODEL", "FIXES", "bad answer", "invalid")
    return answered == id > 0 && !any(k -> haskey(tally, k), bad) ? 0 : 1
end

exit(main(ARGS))
