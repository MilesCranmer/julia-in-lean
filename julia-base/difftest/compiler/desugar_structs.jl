# Differential test of the model of `new` in inner constructors
# (JuliaLean/JuliaLowering/src/desugaring/structs.lean) against Julia.
#
#     julia --compile=min -O0 difftest/compiler/desugar_structs.jl [--cases N] [--seed S]
#
# Each definition is a random struct with 0 to 4 fields of the types Any, Int and Float64, and a
# constructor that chooses one of 1 to 8 `new` calls. Their arguments are logged values and splats of
# tuples, with too few or too many of them in some calls, and sometimes a `;` at the end. A case is one
# call. Compared: `Base.datatype_min_ninitialized`, and for each call the fields that are set, or the
# error, and the log. An unset field of the type Int or Float64 has some value in Julia, which is not
# compared.
#
# Runs at 66a914b83c: 10000 calls each with seeds 1 to 6, all agree.

using Random
const ROOT = normpath(joinpath(@__DIR__, "..", ".."))
const EXE = joinpath(ROOT, ".lake", "build", "bin", "compilerdiff")
opt(name, default) = (i = findfirst(==(name), ARGS); i === nothing ? default : ARGS[i+1])
const CASES = parse(Int, opt("--cases", "50000"))
const RNG = Xoshiro(parse(Int, opt("--seed", "1")))

js(x::Union{Bool,Integer}) = string(x)
js(x::AbstractString) = string('"', x, '"')
js(p::Pair) = string("{\"", p[1], "\":", p[2], "}")
js(xs::Union{AbstractVector,Tuple}) = string("[", join(map(js, xs), ","), "]")

const LOG = Int[]
lg(n, x) = (push!(LOG, n); x)
chance(p) = rand(RNG) < p
pick(xs) = rand(RNG, xs)

val() = (r = rand(RNG); r < 0.5 ? :i => pick(-2:3) : r < 0.95 ? :h => pick(-3:4) : :s => pick(1:3))
# Mostly values that the field can hold
fitting(t) = chance(0.1) ? val() : t == "int" ? (chance(0.7) ? :i => pick(0:3) : :h => 2pick(-1:2)) : chance(0.9) ? val() : :i => 1
jl(v) = v[1] == :i ? v[2] : v[1] == :h ? v[2] / 2 : string("s", v[2])
enc(x::Int) = :i => x
enc(x::Float64) = :h => Int(2x)
enc(x::String) = :s => parse(Int, x[2:end])

function new(fields)
    n = 0
    vals = [fitting(i <= length(fields) ? fields[i] : "any") for i in 1:max(0, length(fields) + pick((0, 0, 0, 0, -1, -1, -2, 1)))]
    args = Any[]; i = 1
    while i <= length(vals)
        if chance(0.12)
            k = pick(i-1:length(vals)); push!(args, (n += 1, vals[i:k])); i = k + 1
        else
            push!(args, (n += 1, vals[i])); i += 1
        end
    end
    (chance(0.08), args)
end
function newex((semi, args))
    as = [v isa Vector ? Expr(:..., :($lg($n, $(Expr(:tuple, map(jl, v)...))))) : :($lg($n, $(jl(v)))) for (n, v) in args]
    Expr(:call, :new, (semi ? (Expr(:parameters),) : ())..., as...)
end
function errname(e)
    msg = sprint(showerror, e)
    e isa InexactError ? "inexact" : e isa MethodError ? "method" : occursin("too many", msg) ? "many" :
        occursin("too few", msg) ? "few" : occursin("invalid struct allocation", msg) ? "alloc" : msg
end
function outcome(X, i, given, fields)
    empty!(LOG)
    r = try
        x = X(i)
        [enc(getfield(x, j)) for j in 1:fieldcount(X) if isdefined(x, j) && (j <= given || fields[j] == "any")]
    catch e
        errname(e)
    end
    (r, copy(LOG))
end

function main()
    proc = open(`$EXE`, "r+")
    srcs = Expr[]; agree = bad = failed = calls = 0; kinds = Dict{String,Int}()
    reader = @async for (i, line) in enumerate(eachline(proc))
        if occursin("\"agree\":true", line)
            agree += 1
        elseif occursin("\"error\"", line)
            failed += 1; failed < 4 && println("MODEL ERROR ", line)
        else
            bad += 1; bad < 6 && println("MISMATCH ", line, "\n  ", srcs[i])
        end
    end
    while calls < CASES
        fields = [pick(("any", "any", "int", "float")) for _ in 1:pick(0:4)]
        news = [new(fields) for _ in 1:pick(1:8)]
        fs = [f == "any" ? Symbol(:f, i) : :($(Symbol(:f, i))::$(f == "int" ? :Int : :Float64)) for (i, f) in enumerate(fields)]
        body = foldr((i, r) -> :(i == $i ? $(newex(news[i])) : $r), 1:length(news); init=nothing)
        def = Expr(:struct, false, :X, Expr(:block, fs..., :(X(i) = $body)))
        m = Module(:M)
        Core.eval(m, def)
        X = Base.invokelatest(getglobal, m, :X)
        rs = [Base.invokelatest(outcome, X, i, sum(v -> v[2] isa Vector ? length(v[2]) : 1, news[i][2]; init=0), fields) for i in eachindex(news)]
        for (r, _) in rs; k = r isa String ? r : length(r) < length(fields) ? "partial" : "full"; kinds[k] = get(kinds, k, 0) + 1; end
        push!(srcs, def); calls += length(news)
        println(proc, "{\"id\":", length(srcs), ",\"sn\":", js(fields), ",\"news\":", js(news),
            ",\"exp\":", js((Base.datatype_min_ninitialized(X), rs)), "}")
    end
    close(proc.in); wait(reader)
    println("outcomes: ", join(("$k $v" for (k, v) in sort!(collect(kinds))), ", "))
    println("seed $(opt("--seed", "1")): $(length(srcs)) structs, $calls calls; $agree structs agree, $bad differ, $failed not answered")
    exit(agree == length(srcs) > 0 ? 0 : 1)
end
main()
