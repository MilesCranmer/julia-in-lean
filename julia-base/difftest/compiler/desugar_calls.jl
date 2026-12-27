# Differential test of the model of calls with keywords and of ccall
# (JuliaLean/JuliaLowering/src/desugaring/calls.lean) against Julia.
#
#     julia --compile=min -O0 difftest/compiler/desugar_calls.jl [--cases N] [--seed S]
#
# Each case is a random call in a function with three local variables, defined with Julia's own
# lowering. Arguments are literals, variables, assignments to a variable, and logged calls. Three
# quarters of the cases call a function with keywords, before and after the `;`, as `x = e`, `:x => e`
# and splats of named tuples. The others are a ccall of a `@cfunction`, with arguments of the types Any
# and Int. Compared: the values that the callee gets, the keywords in their order, the variables after the
# call, and the log.
#
# Runs at 66a914b83c: 30000 calls each with seeds 1, 2 and 3, all agree.

using Random
const ROOT = normpath(joinpath(@__DIR__, "..", ".."))
const EXE = joinpath(ROOT, ".lake", "build", "bin", "compilerdiff")
opt(name, default) = (i = findfirst(==(name), ARGS); i === nothing ? default : ARGS[i+1])
const CASES = parse(Int, opt("--cases", "50000"))
const RNG = Xoshiro(parse(Int, opt("--seed", "1")))

js(x::Union{Bool,Integer}) = string(x)
js(x::AbstractString) = string('"', x, '"')
js(::Nothing) = "null"
js(xs::Union{AbstractVector,Tuple}) = string("[", join(map(js, xs), ","), "]")

const LOG = Int[]
lg(n, x) = (push!(LOG, n); x)
callee(a...; k...) = (collect(Any[(parse(Int, string(x)[2:end]), v) for (x, v) in k]), collect(Any, a))
ccallee(a...) = (Any[], collect(Any, a))
sigs(n) = n == 0 ? [Symbol[]] : [[s; t] for s in sigs(n - 1) for t in (:Any, :Int)]
const PTR = Dict(s => Core.eval(@__MODULE__, :(@cfunction(ccallee, Any, ($(s...),)))) for n in 1:4 for s in sigs(n))

chance(p) = rand(RNG) < p
pick(xs) = rand(RNG, xs)
const N = Ref(0)
function ex(depth=2)
    r = rand(RNG)
    r < 0.2 ? pick(5:9) : r < 0.55 || depth == 0 ? ("var", pick(0:2)) :
        r < 0.8 ? ("set", pick(0:2), ex(depth - 1)) : ("log", N[] += 1, ex(depth - 1))
end
some_names(n) = shuffle(RNG, 0:3)[1:n]
v(x) = Symbol(:x, x)
jl(e) = e isa Int ? e : e[1] == "var" ? v(e[2]) : e[1] == "set" ? Expr(:(=), v(e[2]), jl(e[3])) : :($lg($(e[2]), $(jl(e[3]))))
kw(x, e) = Expr(:kw, Symbol(:k, x), jl(e))

function case()
    N[] = 0
    if chance(0.25)
        args = [(chance(0.5), ex()) for _ in 1:pick(1:4)]
        sig = Symbol[a ? :Any : :Int for (a, _) in args]
        call = Expr(:call, :ccall, PTR[sig], :Any, Expr(:tuple, sig...), [jl(e) for (_, e) in args]...)
        return "c", args, [], call
    end
    names = some_names(pick(0:4)); k = pick(0:length(names))
    args = Any[[(nothing, ex()) for _ in 1:pick(0:3)]; [(x, ex()) for x in names[1:k]]]
    shuffle!(RNG, args)
    params = Any[("kw", x, ex()) for x in names[k+1:end]]
    for _ in 1:pick((0, 0, 1, 2))
        insert!(params, pick(1:length(params)+1), chance(0.4) ? ("pair", pick(0:3), ex()) :
            ("splat", N[] += 1, [(x, ex(1)) for x in some_names(pick(0:3))]))
    end
    ps = map(params) do p
        p[1] == "kw" ? kw(p[2], p[3]) : p[1] == "pair" ? :($(QuoteNode(Symbol(:k, p[2]))) => $(jl(p[3]))) :
            Expr(:..., :($lg($(p[2]), $(Expr(:tuple, Expr(:parameters, [kw(x, e) for (x, e) in p[3]]...))))))
    end
    call = Expr(:call, callee, Expr(:parameters, ps...), [x === nothing ? jl(e) : kw(x, e) for (x, e) in args]...)
    "kw", args, params, call
end

function main()
    proc = open(`$EXE`, "r+")
    srcs = Expr[]; agree = bad = failed = 0
    reader = @async for (i, line) in enumerate(eachline(proc))
        if occursin("\"agree\":true", line)
            agree += 1
        elseif occursin("\"error\"", line)
            failed += 1; failed < 4 && println("MODEL ERROR ", line)
        else
            bad += 1; bad < 6 && println("MISMATCH ", line, "\n  ", srcs[i])
        end
    end
    for id in 1:CASES
        kind, args, params, call = case()
        f = Core.eval(@__MODULE__, Expr(:->, Expr(:tuple), quote
            x0 = 1; x1 = 2; x2 = 3
            r = $call
            (r, Any[x0, x1, x2])
        end))
        empty!(LOG)
        ((nt, vs), env) = Base.invokelatest(f)
        push!(srcs, call)
        println(proc, "{\"id\":", id, ",\"cl\":", js(kind), ",\"args\":", js(args), ",\"params\":", js(params),
            ",\"exp\":", js((nt, vs, env, LOG)), "}")
    end
    close(proc.in); wait(reader)
    println("seed $(opt("--seed", "1")): $CASES calls; $agree agree, $bad differ, $failed not answered")
    exit(agree == CASES && CASES > 0 ? 0 : 1)
end
main()
