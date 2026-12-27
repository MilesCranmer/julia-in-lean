# Differential test of the scope analysis model (JuliaLean/JuliaLowering/src/scope_analysis.lean and
# binding_analysis.lean) against JuliaLowering itself.
#
#     julia difftest/compiler/scope_analysis.jl [--cases N] [--seed S] [--mode M]
#
# Each case desugars a program with JuliaLowering, sends the desugared tree to `compilerdiff`, runs
# `resolve_scopes` on it, and compares everything the pass leaves behind: every field of every
# binding, every scope, the captures of every lambda, the closure table and the output tree. When
# the pass throws, the message is compared.
#
# With `--op rules` it checks instead that every name belongs to the scope that the rules of the
# manual give (JuliaLean/JuliaLowering/src/scope_analysis/Rules.lean).
# With `--op wf` it checks instead that the output satisfies `Input.wf`
# (JuliaLean/JuliaLowering/src/scope_analysis/WellFormed.lean), which the proofs assume.
#
# Modes: `fn` (random function bodies), `top` (random top-level code, soft and hard scope, with
# macros that mix hygienic and escaped names), `real` (every top-level expression of Base, the
# compiler, JuliaLowering, its tests and the standard libraries).
#
# Runs, Julia 1.15.0-DEV.1496 (66a914b83c):
#   resolve  fn    seed 1 33391 agree, 0 differ; seed 2 33326 agree, 0 differ
#            top   seed 1 39065 agree, 0 differ; seed 2 39073 agree, 0 differ
#            real  42487 agree, 0 differ (57268 expressions of 1278 files)
#   rules    fn    seed 3 33363 agree, 0 differ
#            top   seed 4 58631 agree, 0 differ
#            real  42487 agree, 0 differ
#   wf       fn    seed 5 33209 agree, 0 differ
#            real  42486 agree, 1 differs: `writeexp` in base/ryu/exp.jl has a `while` loop whose
#            condition is a block, which `shape` leaves out

const JL = Base.JuliaLowering
using Random

const ROOT = normpath(joinpath(@__DIR__, "..", ".."))
const EXE = joinpath(ROOT, ".lake", "build", "bin", "compilerdiff")
opt(name, default) = (i = findfirst(==(name), ARGS); i === nothing ? default : ARGS[i+1])
const CASES = parse(Int, opt("--cases", "20000"))
const SEED = parse(Int, opt("--seed", "1"))
const MODE = opt("--mode", "fn")
const OP = opt("--op", "resolve")

# JSON
js(x::AbstractString) = (io = IOBuffer(); print(io, '"');
    for c in x
        c in ('"', '\\') ? print(io, '\\', c) : c < ' ' ? print(io, "\\u", string(UInt16(c); base=16, pad=4)) : print(io, c)
    end; print(io, '"'); String(take!(io)))
js(x::Bool) = x ? "true" : "false"
js(x::Integer) = string(x)
js(::Nothing) = "null"
js(xs::Union{AbstractVector,Tuple}) = string("[", join(map(js, xs), ","), "]")
struct Raw; s::String; end
js(r::Raw) = r.s

struct Ids
    layers::IdDict{Any,Int}
    order::Vector{Any}
    mods::IdDict{Any,Int}
    names::Set{Tuple{Module,String}}
end
Ids() = Ids(IdDict(), [], IdDict(), Set())
function layer!(I, l)
    get!(I.layers, l) do
        push!(I.order, l); length(I.order) - 1
    end
end
modid!(I, m) = get!(() -> length(I.mods), I.mods, m)

const FLAGS = (:is_destructured_arg => 'd', :is_called => 'c', :nospecialize => 'n',
    :specialize => 's', :is_kwcall_self => 'k', :thisfunction_original => 't')
# What the model keeps of a leaf: closure_conversion.jl adds methods
leafstr(v) = ""
leafstr(v::Union{String,Bool}) = string(v)
leafmod(e, v) = e.mod
# [head, string value, id, [layer, mod, flags], children]
function tree(I, e)
    v = e.value
    str = leafstr(v)
    mod = leafmod(e, v)
    id = JL.head(e) === :bindingid ? v : JL.head(e) === :lambdabindings ? v.scope_id : 0
    self = JL.head(e) === :lambdabindings ? v.self : 0
    fl = String(Char[c for (k, c) in FLAGS if JL.getmeta(e, k, false) === true])
    (e.context.internal || JL.getmeta(e, :is_internal, false) === true) && (fl *= "i")
    l = e.context.layer
    l isa Base.ScopeLayer && JL.head(e) === :identifier && push!(I.names, (l.mod, v))
    cs = e.children === nothing ? nothing : Raw[tree(I, c) for c in e.children]
    Raw(js((string(JL.head(e)), str, id, self, l === nothing ? -1 : layer!(I, l),
        mod === nothing ? nothing : modid!(I, mod), fl, cs)))
end
# The output tree, without the attributes that no later comparison needs
function outtree(e)
    h = JL.head(e); v = e.value
    h === :lambdabindings && return Raw(js((string(h), v.scope_id, v.self)))
    h === :bindingid && return Raw(js((string(h), v)))
    e.children === nothing && return Raw(js((string(h), leafstr(v))))
    Raw(js((string(h), Raw[outtree(c) for c in e.children])))
end
const BFLAGS = (:is_const, :is_ssa, :is_internal, :is_ambiguous_local, :unboxed, :is_nospecialize,
    :is_specialize, :is_read, :is_called, :is_assigned, :is_assigned_once, :is_captured, :is_always_defined)
binding(I, b) = Raw(js((b.name, string(b.kind), b.mod === nothing ? nothing : modid!(I, b.mod), b.lambda_id,
    join(getfield(b, f) ? '1' : '0' for f in BFLAGS), b.type === nothing ? nothing : outtree(b.type))))

const ERRS = ["conflicts with an existing" => "name-conflict", "name not unique" => "name-not-unique",
    "cannot use GlobalRef" => "globalref-local", "cannot overwrite a static" => "assign-sparam",
    "type declarations for global" => "global-type-decl", "multiple type declarations" => "multiple-type-decls",
    "`outer` annotations" => "outer", "is only allowed in global scope" => "global-scope-only",
    "only allowed in top level code" => "toplevel-only", "cannot add method to a function argument" => "method-on-argument",
    "global method definition needs" => "global-method-in-function", "unsupported `const` inside function" => "const-in-function",
    "unsupported `const` declaration on local" => "const-local", "cannot reference local variable" => "static-eval-local",
    "unimplemented capture in sparam" => "sparam-bounds-capture"]
function errcode(e)
    e isa JL.LoweringError || return "other:" * string(nameof(typeof(e)))
    e.internal && return "internal"
    startswith(e.msg, "unhygienic global name") && return "unhygienic-global"
    for (p, c) in ERRS
        occursin(p, e.msg) && return c
    end
    return "?" * e.msg
end

const STATS = Dict{String,Int}()
bump(k) = STATS[k] = get(STATS, k, 0) + 1

# `st1` is macro expanded. Returns the case, or `nothing` when desugaring rejects the program.
function case(id, st1, soft; op="resolve", extra="")
    w = Base.get_world_counter()
    ctx2, st2 = try
        JL.expand_forms_2(st1, w)
    catch
        bump("desugaring error"); return nothing
    end
    I = Ids()
    ctxl = layer!(I, ctx2.layer)
    T = tree(I, st2)
    inits = Raw[binding(I, b) for b in ctx2.bindings.info]
    defined = [(modid!(I, m), n) for (m, n) in I.names if JL.is_defined_and_owned_global(m, Symbol(n), w)]
    nl = length(I.order)
    layers = [(modid!(I, l.mod), l.escaped !== nothing) for l in I.order]
    ex = try
        c3, s3 = JL.resolve_scopes(ctx2, st2, false, soft)
        ly(l) = (i = get(I.layers, l, nl); i >= nl ? -1 : i)
        scopes = [(s.parent_id, s.lambda_id, s.is_permeable, s.is_lifted,
                   sort!([(k.name, ly(k.layer), v) for (k, v) in s.vars]),
                   s.locals_capt === nothing ? nothing : sort!([(k, v) for (k, v) in s.locals_capt]))
                  for s in c3.scopes]
        clos = sort!([(k.binding, k.lam, v.name_stack, [l.scope_id for l in v.lambdas], sort!(collect(v.capt_sp)))
                      for (k, v) in c3.closure_bindings]; by=x -> (x[1], x[2]))
        any(b -> b.is_captured, c3.bindings.info) && bump("with captures")
        any(b -> b.is_captured && b.unboxed, c3.bindings.info) && bump("with unboxed captures")
        any(b -> JL.is_boxed(b), c3.bindings.info) && bump("with boxes")
        op in ("wf", "rules") ? "true" : js((Raw[binding(I, b) for b in c3.bindings.info], scopes, clos, outtree(s3)))
    catch e
        e isa InterruptException && rethrow()
        c = errcode(e); bump("error " * c); js(("err", c))
    end
    return string("{\"id\":", id, ",\"sc\":\"", op, "\",", extra, "\"soft\":", js(soft), ",\"ctx\":", ctxl,
        ",\"layers\":", js(layers), ",\"defined\":", js(defined), ",\"init\":", js(inits),
        ",\"tree\":", T.s, ",\"exp\":", ex, "}")
end

expand(m, ex) = JL.expand_forms_1(JL.rebase_layers(ex isa Expr ? JL.expr_to_est(ex, LineNumberNode(1, :x)) : ex, m),
                                  Base.get_world_counter(), true)

include("scope_analysis_gen.jl")

function difftest(case=(i, st1, soft) -> Main.case(i, st1, soft; op=OP), programs=programs)
    Random.seed!(SEED)
    out = tempname(joinpath(ROOT, ".lake"))
    n = 0; bad = 0; unanswered = 0
    proc = open(`$EXE`, "r+")
    srcs = Dict{Int,Any}()
    reader = @async for line in eachline(proc)
        if occursin("\"agree\":true", line)
            n += 1
        elseif occursin("\"error\":", line)
            unanswered += 1
            unanswered <= 3 && println("NO ANSWER ", first(line, 300))
        else
            bad += 1
            bad <= 3 && println("MISMATCH ", first(line, 6000))
            m = match(r"\"id\":(\d+)", line)
            bad <= 3 && m !== nothing && println("  source: ", first(string(get(srcs, parse(Int, m[1]), "?")), 3000))
        end
    end
    for (i, (m, ex, soft)) in enumerate(programs())
        st1 = try expand(m, ex) catch; bump("expansion error"); continue end
        c = case(i, st1, soft)
        c === nothing && continue
        srcs[i] = ex; delete!(srcs, i - 5000)
        println(proc, c)
    end
    close(proc.in); wait(reader)
    for (k, v) in sort!(collect(STATS)); println("  ", k, ": ", v); end
    println("mode $MODE seed $SEED: $n agree, $bad differ, $unanswered not answered")
    exit(n > 0 && bad == 0 && unanswered == 0 ? 0 : 1)
end
abspath(PROGRAM_FILE) == @__FILE__() && difftest()
