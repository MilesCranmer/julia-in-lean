# What programs with closures do when they run, with JuliaLowering and with the flisp lowering.
#
#     julia --compile=min -O0 difftest/compiler/closure_run.jl [--cases N] [--seed S]
#
# The programs are those of closure_gen.jl. Each one runs with JuliaLowering, with JuliaLowering
# after `unboxed` and `is_always_defined` are cleared (so every captured variable that is assigned
# has a box), and with flisp, for five series of random choices.
#
# Runs with 6000 programs, seed 7: JuliaLowering does the same with and without the extra boxes on
# `next` (6666d920c5). On master (66a914b83c) a few programs differ (known: lowering-box-loop-capture).

include("scope_analysis.jl")
include("closure_gen.jl")
using .ClosureGen: observe

function lower(ex, boxed)
    c2, s2 = JL.expand_forms_2(expand(ClosureGen, ex), Base.get_world_counter())
    c3, s3 = JL.resolve_scopes(c2, s2, false, false)
    boxed && for b in c3.bindings.info
        b.kind in (:local, :argument) && !b.is_ssa && !b.is_internal || continue
        b.unboxed = false; b.is_always_defined = b.kind === :argument
    end
    c4, s4 = JL.convert_closures(c3, s3)
    c5, s5 = JL.linearize_ir(c4, s4)
    Core.eval(ClosureGen, JL.to_lowered_expr(s5))
end
function flisp(ex)
    JL.activate!(false)
    try Core.eval(ClosureGen, ex) finally JL.activate!(true; freeze_world_age=false) end
end
try_(f) = try f() catch e; e isa InterruptException && rethrow(); string("ERROR ", first(replace(sprint(showerror, e), r"\s+" => " "), 150)) end
# Top-level code runs while it is evaluated, so its log comes first.
function runs(f)
    ClosureGen.reset!(UInt(1)); f = try_(f)
    top = copy(ClosureGen.LOG)
    f isa String ? isempty(top) ? f : string(f, " after ", top) : [(top, nothing); [observe(f, UInt(s)) for s in 1:5]]
end

kind(x, a) = x isa String ? first(replace(x, r"[#\w]*\d+\w*" => "N"), 46) : isequal(x, a) ? "same" : "differs"
function outcome(ex)
    rs = map(runs, (() -> lower(ex, false), () -> lower(ex, true), () -> flisp(ex)))
    rs, map(x -> kind(x, rs[1]), rs)
end

"Programs that are a little smaller than `ex`."
function smaller(ex)
    out = Any[]
    # The calls of `tick` end the loops
    (ex isa Expr && !(ex.head === :&& && occursin("tick()", string(ex)))) || return out
    ex.head in (:block, :tuple, :call, :parameters) && for i in (ex.head === :call ? 2 : 1):length(ex.args)
        push!(out, Expr(ex.head, deleteat!(copy(ex.args), i)...))
    end
    for (i, x) in enumerate(ex.args)
        x isa Expr || continue
        lhs = i == 1 && ex.head in (:function, :->, :(=), :kw, :(::), :where, :local, :for, :let)
        lhs || for y in x.args
            y isa LineNumberNode || y isa QuoteNode || (z = copy(ex.args); z[i] = y; push!(out, Expr(ex.head, z...)))
        end
        for y in smaller(x)
            z = copy(ex.args); z[i] = y; push!(out, Expr(ex.head, z...))
        end
    end
    out
end
function shrink(ex, k)
    while true
        found = false
        for y in smaller(ex)
            try last(outcome(y)) == k catch; false end || continue
            ex = y; found = true; break
        end
        found || return ex
    end
end

const SKIP = r"`[ST]` not defined|raw symbol" # flisp has no such bounds
function main()
    Random.seed!(SEED)
    tally = Dict{Any,Int}(); shown = Dict{Any,Int}()
    maxshown = parse(Int, opt("--show", "2"))
    for i in 1:CASES
        ex = ClosureGen.program()
        rs, k = outcome(ex)
        tally[k] = get(tally, k, 0) + 1
        (allequal(k) || k == ("same", "same", "same") || occursin(SKIP, k[3])) && continue
        (shown[k] = get(shown, k, 0) + 1) > maxshown && continue
        ex = Base.remove_linenums!(shrink(Base.remove_linenums!(ex), k)); rs, _ = outcome(ex)
        println("==== case $i: ", k, "\n", replace(string(ex), r"#= .*? =# ?" => ""))
        for s in 1:6
            x = [r isa String ? r : r[s] for r in rs]
            allequal(x) || (println(" salt $(s - 1)\n  JuliaLowering ", x[1], "\n  boxed         ", x[2], "\n  flisp         ", x[3]); break)
        end
        flush(stdout)
    end
    for (k, v) in sort!(collect(tally); by=last, rev=true); println(v, "  ", k); end
end
abspath(PROGRAM_FILE) == @__FILE__() && main()
