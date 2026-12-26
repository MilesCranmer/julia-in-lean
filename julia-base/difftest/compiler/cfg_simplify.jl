# Differential test of the Lean model of `cfg_simplify!` (Compiler/src/ssair/passes.jl) against the
# pinned Julia (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/cfg_simplify.jl --cases 30000 --seed 1 [--version fixed --source passes.jl]
#
# The whole result is compared: the new statements and blocks, or the type of the exception. A loop
# of `cfg_simplify!` that takes too many turns counts as a hang, which the model must answer with
# `outOfBudget`. `--version fixed` compares the fixed version of the model, and `--source` must then
# be a `passes.jl` with that fix.
#
# The IR comes from the generator of `cfg_simplify_props.jl`: in the order of `domsort_ssa!` with
# folded branches, or in random order. Then some statements are replaced (`mix!`): upsilon and PhiC
# nodes, `:leave`, literals, arguments, `nothing`, plain values and values that are not assigned. Some
# blocks and edges are broken on purpose. That IR need not be valid.
#
# Runs (seed, cases, agreement):
#   Julia 1.15.0-DEV.1496 (66a914b83c):
#   pinned  seed 1  39999 of 39999 agree, 1 skipped (a block comes out twice); 21564 valid IR return, 2776 hang
#   pinned  seed 2  39999 of 39999 agree, 1 skipped; 21616 valid IR return, 2796 hang
#   fixed   seed 1  39999 of 39999 agree, 1 skipped; 24322 valid IR return, 0 hang
#   fixed   seed 2  39999 of 39999 agree, 1 skipped; 24387 valid IR return, 0 hang
#   both    seed 3  20000 of 20000 agree each (cases come in batches of 10000)

include("cfg_simplify_props.jl")

const VERSION_ = get(OPTS, "version", "pinned")

## Serialization

ja(xs) = "[" * join(xs, ",") * "]"
eop(@nospecialize(x)) = x isa Core.SSAValue ? string(x.id) : x === nothing ? "[\"n\"]" :
    x isa Bool ? "[\"b\",$x]" : x isa Int ? "[\"l\",$x]" : x isa Core.Argument ? "[\"a\",$(x.n)]" :
    error("operand $x")
eopts(xs) = ja([isassigned(xs, i) ? eop(xs[i]) : "null" for i in eachindex(xs)])
function estmt(@nospecialize(s))
    s isa Core.GotoNode && return "[\"g\",$(s.label)]"
    s isa Core.GotoIfNot && return "[\"i\",$(eop(s.cond)),$(s.dest)]"
    s isa Core.ReturnNode && return "[\"r\",$(isdefined(s, :val) ? eop(s.val) : "null")]"
    s isa Core.EnterNode && return "[\"e\",$(s.catch_dest)]"
    s isa Core.PhiNode && return "[\"p\",$(ja(s.edges)),$(eopts(s.values))]"
    s isa Core.PhiCNode && return "[\"c\",$(eopts(s.values))]"
    s isa Core.UpsilonNode && return "[\"u\",$(isdefined(s, :val) ? eop(s.val) : "null")]"
    Meta.isexpr(s, :call) && return "[\"x\",$(s.args[1] === :ask ? 1 : 2),$(ja(map(eop, s.args[2:end])))]"
    Meta.isexpr(s, :leave) && return "[\"l\",$(ja(map(eop, s.args)))]"
    return "[\"v\",$(eop(s))]"
end
eblocks(ir) = ja([ja([first(b.stmts), last(b.stmts), ja(b.preds), ja(b.succs)]) for b in ir.cfg.blocks])
estmts(ir) = ja([estmt(ir.stmts.stmt[i]) for i in 1:length(ir.stmts)])

## Cases

function mix!(rng, ir)
    n = length(ir.stmts); ids = Core.SSAValue.(1:n)
    operand() = (r = rand(rng); r < 0.6 ? rand(rng, ids) : r < 0.7 ? nothing : r < 0.8 ? rand(rng, Bool) :
        r < 0.9 ? rand(rng, 1:9) : Core.Argument(rand(rng, 1:3)))
    # The values of φ nodes can be `#undef`, and can refer to any statement
    for i in 1:n
        stmt = ir.stmts.stmt[i]; r = rand(rng)
        if stmt isa Core.PhiNode && r < 0.5
            vals = Vector{Any}(undef, length(stmt.edges))
            for k in eachindex(vals)
                rand(rng) < 0.15 || (vals[k] = operand())
            end
            ir.stmts.stmt[i] = Core.PhiNode(stmt.edges, vals)
        elseif Meta.isexpr(stmt, :call) && stmt.args[1] === :obs && r < 0.45
            ir.stmts.stmt[i] = r < 0.08 ? Core.UpsilonNode(operand()) : r < 0.1 ? Core.UpsilonNode() :
                r < 0.2 ? Core.PhiCNode(Any[rand(rng, ids) for _ in 1:rand(rng, 0:3)]) :
                r < 0.3 ? operand() : r < 0.35 ? Expr(:leave, Any[rand(rng, (nothing, rand(rng, ids))) for _ in 1:rand(rng, 0:2)]...) :
                Expr(:call, :obs, Any[operand() for _ in 1:rand(rng, 0:3)]...)
        end
    end
    return ir
end

# Break the CFG: an edge or a predecessor list that does not match the terminators
function break!(rng, ir)
    b = rand(rng, ir.cfg.blocks); n = length(ir.cfg.blocks)
    r = rand(rng)
    if r < 0.3 && !isempty(b.preds)
        deleteat!(b.preds, rand(rng, eachindex(b.preds)))
    elseif r < 0.6
        push!(b.preds, rand(rng, 0:n))
    elseif r < 0.8 && !isempty(b.succs)
        b.succs[rand(rng, eachindex(b.succs))] = rand(rng, 1:n)
    else
        CC.cfg_insert_edge!(ir.cfg, rand(rng, 1:n), rand(rng, 1:n))
    end
    return ir
end

function next_ir(rng)
    while true
        ir = random_ir(rng, rand(rng, Bool))
        if rand(rng, Bool)
            ir = CC.compact!(CC.domsort_ssa!(ir, CC.construct_domtree(ir)))
            verify_error(ir) === nothing || continue
            rand(rng) < FOLD && fold_branches!(rng, ir) && (ir = fold_ir(ir))
            ir === nothing && continue
        end
        rand(rng) < 0.7 && mix!(rng, ir)
        rand(rng) < 0.08 && break!(rng, ir)
        # `simple_dce!` must not erase anything
        fill!(ir.stmts.flag, 0)
        return ir
    end
end

function run_pass(ir, kinds, valid)
    GAS[] = 0
    key, exp = try
        out = PASS(ir)
        # With a broken CFG a block can come out twice. Its `Expr`s are then renamed in place twice,
        # which a model with values can't show.
        allunique(objectid(s) for s in out.stmts.stmt if s isa Expr) || return nothing
        "returns", "{\"b\":$(eblocks(out)),\"s\":$(estmts(out))}"
    catch e
        e isa InterruptException && rethrow()
        # The fixed version has a recursion where the pinned one has loops
        e isa StackOverflowError || startswith(sprint(showerror, e), "HANG") ? ("hangs", "{\"fail\":\"outOfBudget\"}") :
            (string(typeof(e)), "{\"err\":\"$(typeof(e))\"}")
    end
    valid || (key *= "(invalid IR)")
    kinds[key] = get(kinds, key, 0) + 1
    return exp
end

function difftest()
    rng = Xoshiro(SEED); kinds = Dict{String,Int}()
    exe = get(OPTS, "exe", joinpath(@__DIR__, "..", "..", ".lake", "build", "bin", "compilerdiff"))
    file = joinpath(mktempdir(), "cases.jsonl"); bases = String[]
    agree = 0; bad = String[]; repeated = 0
    for _ in 1:cld(CASES, 10_000)
        open(file, "w") do io
            for _ in 1:min(10_000, CASES)
                ir = next_ir(rng); valid = verify_error(ir) === nothing
                bottoms = ja([i for i in 1:length(ir.stmts) if ir.stmts.type[i] === Union{}])
                case = "\"ps\":\"cfg\",\"v\":\"$VERSION_\",\"s\":$(estmts(ir)),\"t\":$bottoms,\"b\":$(eblocks(ir))"
                exp = run_pass(ir, kinds, valid)
                exp === nothing && (repeated += 1; valid && error("a block of valid IR came out twice"); continue)
                println(io, "{\"id\":\"", replace(case, "\"" => "'"), "\",", case, ",\"exp\":", exp, "}")
            end
        end
        for line in eachline(pipeline(`$exe`; stdin=file))
            occursin("\"agree\":true", line) ? (agree += 1) : push!(bad, line)
        end
    end
    rm(file)
    foreach(l -> println("DISAGREE ", first(l, 3000)), first(sort!(bad; by=length), 3))
    println("KINDS ", join(("$k=$v" for (k, v) in sort!(collect(kinds))), " "))
    println("VERSION $VERSION_ SEED $SEED AGREE $agree/", agree + length(bad), " of ", sum(values(kinds)), ", $repeated skipped with a repeated block")
    exit(isempty(bad) && agree == sum(values(kinds)) ? 0 : 1)
end
difftest()
