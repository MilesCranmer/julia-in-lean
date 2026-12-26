# What the box analysis of JuliaLowering does to running programs, and whether the paths of
# JuliaLean/JuliaLowering/src/scope_analysis/Paths.lean explain it.
#
#     julia --compile=min -O0 difftest/compiler/scope_paths.jl [--cases N] [--seed S] [--features f,g]
#
# Random programs that always terminate are lowered and run three times: with JuliaLowering, with
# JuliaLowering after `unboxed` and `is_always_defined` are cleared (so every captured local has a
# box and every read is checked; this is the documented behaviour), and with flisp. The programs
# log what they read.
#
# Checked: when the first two differ, `exec` lists a path on which the pass is wrong about a
# variable. The other direction does not have to hold, since a wrong claim can stay invisible.
#
# Runs, Julia 1.15.0-DEV.1496 (66a914b83c). "boxed" counts the programs that behave differently with
# all boxes; `exec` explains all of them. Default features unless noted.
#   seed 11  2283 ran, boxed 1, flisp 0
#   seed 12  2261 ran, boxed 2, flisp 0
#   seed 13  2172 ran, boxed 2, flisp 1 (with assign,breakvalue)
# With an older `exec`, which did not know the value of `a && b` as a `while` condition:
#   seed 1   9556 ran, boxed 0, flisp 0 (nested,local,try,ret,assign)
#   seed 2   9012 ran, boxed 8, flisp 3
#   seed 3   8896 ran, boxed 1, flisp 0 (nested,local,block,breakvalue,ret)
# Two of the flisp differences look like bugs/lowering-flisp-loop-label.yaml. In the other two, both
# lowerings throw UndefVarError but name different variables; the cause was not looked into.
#
# Some programs without jumps have a wrong path too. These come from the :always_defined that a
# `let` claims, when local functions of the same name share a closure. The proofs leave that out.

include("scope_analysis.jl")
const FE = Symbol.(split(opt("--features", "nested,local,loop,try,ret,block,goto"), ","))
const SHOW = "--show" in ARGS
const LOG = Any[]; const BUDGET = Ref(0); const COUNT = Ref(0); const SALT = Ref(UInt(0))
const CLS = Any[]; const FL = Any[]
tick() = (BUDGET[] -= 1; BUDGET[] > 0)
lg(x) = (push!(LOG, x isa Function ? :fn : x); nothing)
rnd() = (BUDGET[] -= 1; isodd(hash(BUDGET[], SALT[])))
fresh() = (COUNT[] += 1)
mt() = rnd() && rnd() && error()
callall() = tick() && for c in copy(CLS); Base.invokelatest(c); end

const VARS = [:a, :b, :c]
body(d, lp, lbl) = Expr(:block, Any[pstmt(d, lp, lbl) for _ in 1:rand(1:3)]...)
function pstmt(d, lp, lbl)
    x = rand(VARS)
    o = Any[() -> :($x = fresh()), () -> :($x = fresh()), () -> :($x = fresh()), () -> :(lg($x)),
        () -> :(@isdefined($x) ? lg($x) : lg(:undef)), () -> :(push!(CLS, () -> lg($x))),
        () -> :(push!(CLS, () -> lg($x))), () -> :(callall())]
    :local in FE && push!(o, () -> Expr(:local, x))
    :nested in FE && push!(o, () -> :(push!(CLS, () -> $(body(max(d - 1, 0), false, Symbol[])))),
        () -> :(function $(rand((:f, :g)))(); $(body(max(d - 1, 0), false, Symbol[])); nothing; end),
        () -> :(push!(CLS, $(rand((:f, :g))))))
    :assign in FE && push!(o, () -> :(push!(CLS, () -> ($x = fresh(); nothing))))
    if d > 0
        push!(o, () -> Expr(:if, rand(Bool) ? :(rnd()) : :($x = fresh(); rnd()), body(d - 1, lp, lbl),
                            (rand(Bool) ? [body(d - 1, lp, lbl)] : [])...),
            () -> Expr(rand((:&&, :||)), :(rnd()), body(d - 1, lp, lbl)),
            () -> Expr(:let, rand(Bool) ? Expr(:block) : :($x = fresh()), body(d - 1, lp, lbl)))
        :loop in FE && push!(o, () -> Expr(:while, :(tick() && rnd()), body(d - 1, true, lbl)),
            () -> Expr(:while, :(tick() && rnd()), body(d - 1, true, lbl)),
            () -> Expr(:for, :($x = 1:2), body(d - 1, true, lbl)))
        :try in FE && push!(o, () -> Expr(:try, Expr(:block, body(d - 1, lp, lbl), :(mt()), body(d - 1, lp, lbl)), false, body(d - 1, lp, lbl)),
            () -> Expr(:try, body(d - 1, lp, lbl), false, false, body(d - 1, false, Symbol[])))
        :ret in FE && push!(o, () -> :(rnd() && return nothing))
        :block in FE && push!(o, () -> (l = Symbol(:B, LBL[] += 1); :(@label $l $(body(d - 1, lp, [lbl; l])))))
        :goto in FE && push!(o,
            () -> (l = Symbol(:L, LBL[] += 1); Expr(:block, :(rnd() && @goto $l), body(d - 1, lp, lbl).args...,
                                                    :(@label $l), body(d - 1, lp, lbl).args...)),
            () -> (l = Symbol(:L, LBL[] += 1); Expr(:block, :(@label $l), body(d - 1, lp, lbl).args..., :(tick() && rnd() && @goto $l))))
    end
    lp && push!(o, () -> :(rnd() && break), () -> :(rnd() && continue))
    if !isempty(lbl)
        push!(o, () -> :(rnd() && break $(rand(lbl))))
        :breakvalue in FE && push!(o, () -> :(rnd() && break $(rand(lbl)) (() -> lg($x))))
    end
    rand(o)()
end
function program()
    hd = rand(Bool) ? Expr(:local, :a, :b, :c) : Expr(:local, :b, :c)
    arg = hd.args[1] === :a ? Expr(:tuple) : Expr(:tuple, Expr(:kw, :a, 0))
    Expr(:->, arg, Expr(:block, hd, :(local f, g), body(2, false, Symbol[]).args..., body(2, false, Symbol[]).args..., nothing))
end

function observe(f, salt)
    empty!(LOG); empty!(CLS); BUDGET[] = 40; COUNT[] = 0; SALT[] = salt
    r = try
        Base.invokelatest(f); callall(); :ok
    catch e
        Symbol(nameof(typeof(e)), e isa UndefVarError ? replace(string(e.var), r"^#\d+#" => "") : "")
    end
    (copy(LOG), r)
end
function lower(st1, boxed)
    c2, s2 = JL.expand_forms_2(st1, Base.get_world_counter())
    c3, s3 = JL.resolve_scopes(c2, s2, false, false)
    boxed && for b in c3.bindings.info
        b.kind in (:local, :argument) && !b.is_ssa && !b.is_internal || continue
        b.unboxed = false; b.is_always_defined = b.kind === :argument
    end
    c4, s4 = JL.convert_closures(c3, s3)
    c5, s5 = JL.linearize_ir(c4, s4)
    Core.eval(Main, JL.to_lowered_expr(s5))
end
function flisp(ex)
    JL.activate!(false)
    try Core.eval(Main, ex) finally JL.activate!(true; freeze_world_age=false) end
end

function paths()
    Random.seed!(SEED)
    proc = open(`$EXE`, "r+")
    differs = Dict{Int,Bool}(); progs = Dict{Int,Any}(); tally = Dict{Any,Int}(); cases = Dict{Int,String}()
    unexplained = Int[]
    reader = @async for line in eachline(proc)
        m = match(r"\"id\":(\d+)", line); id = parse(Int, m[1])
        occursin("\"error\"", line) && (println(first(line, 300)); continue)
        viol = occursin("\"agree\":true", line) == differs[id]
        k = (differs = differs[id], wrong_path = viol)
        tally[k] = get(tally, k, 0) + 1
        differs[id] && !viol && push!(unexplained, id)
        SHOW && !differs[id] && viol && println("INVISIBLE ", Base.remove_linenums!(progs[id][1]), "\n",
            read(pipeline(IOBuffer(replace(cases[id], "\"paths\"" => "\"names\"") * "\n"), `$EXE`), String))
    end
    fl = 0; ran = 0
    for i in 1:CASES
        ex = program()
        st1 = try expand(Main, ex) catch; continue end
        fs = try
            (lower(st1, false), lower(expand(Main, ex), true), flisp(ex))
        catch
            bump("rejected"); continue
        end
        d = false; dfl = false; seen = nothing
        for s in UInt(1):UInt(5)
            r = map(f -> observe(f, s), fs)
            isequal(r[1], r[2]) || (d = true; seen = (s, r...))
            isequal(r[1], r[3]) || (dfl || push!(FL, (i, ex, r[1], r[3])); dfl = true)
        end
        ran += 1; fl += dfl
        ran % 1000 == 0 && (println("$ran: $fl differ from flisp, $(sum(values(differs))) from boxed"); flush(stdout))
        differs[i] = d; (d || SHOW) && (progs[i] = (ex, seen))
        c = replace(case(i, expand(Main, ex), false; op="paths", extra="\"tries\":$(d ? 4000 : 200),"),
                    r"\"exp\":.*$"s => "\"exp\":$(js(d))}")
        (d || SHOW) && (cases[i] = c)
        println(proc, c)
    end
    close(proc.in); wait(reader)
    # A wrong path can be rare: search longer
    filter!(unexplained) do id
        c = replace(cases[id], "\"tries\":4000," => "\"tries\":1000000,")
        !occursin("\"agree\":true", read(pipeline(IOBuffer(c * "\n"), `$EXE`), String))
    end
    println("ran $ran programs; JuliaLowering and flisp differ on $fl")
    for (i, ex, a, b) in FL
        println("JuliaLowering and flisp differ ($i):\n", Base.remove_linenums!(ex), "\n", a, "\n", b)
    end
    for (k, v) in tally; println("  ", k, ": ", v); end
    for id in first(unexplained, 3)
        println("NOT EXPLAINED ", Base.remove_linenums!(progs[id][1]), "\n", progs[id][2])
    end
    println("features $(join(FE, ",")) seed $SEED: $(length(unexplained)) differences without a wrong path")
end
paths()
