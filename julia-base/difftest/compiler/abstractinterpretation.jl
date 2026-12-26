# Differential test of the Lean model of Compiler/src/abstractinterpretation.jl
# (JuliaLean/Compiler/src/abstractinterpretation.lean) against the pinned Julia
# (66a914b83c971861d1ff169732955a965a517586).
#
# Run from julia-base, after `lake build compilerdiff`:
#     $JULIA difftest/compiler/abstractinterpretation.jl --cases 50000 --seed 1
#
# Operations (all call the real internal function):
#   ai.propagate, ai.canPropagate, ai.argtypeTail
#   ai.condArgtype          conditional_argtype, also with a `Vararg` tail
#   ai.fromInter            from_interconditional, with a signature or computed refinements
#   ai.fromAlias            from_intermustalias
#   ai.isaCond, ai.egalCond isa_condition and egal_condition, with and without `rt`
#   ai.aliasCond            form_mustalias_conditional
#   ai.builtin              abstract_call_builtin for `isa`, `===` and `not_int`
#   ai.widenStale           widen_stale_slotwrapper
#   ai.condChange, ai.condObject, ai.applyRefinement, ai.propagateAliased
#   ai.updateBbstate        update_bbstate! on a real frame
#   ai.boolRt, ai.widenreturn
#   ai.clearAliases, ai.intersectAliases, ai.updateAliases
#   ai.slots                slot_ssadef_before, foreach_slot_source, holds_slot_value,
#                           ssa_def_slot and find_constrained_arg on random code
#   ai.recursed             is_constprop_edge_recursed, is_constprop_method_recursed,
#                           is_constprop_recursed and matches_sv on a stack of real frames
#   ai.rettypeHeuristic, ai.collectLimitations
#
# The random code has slots, SSA values, `NewvarNode`s, branches and unreached blocks, and is run
# in a real `InferenceState`. Two more checks look at the values themselves (`SOUND` lines): for a
# sampled value `v` of `x`, the branch of `isa_condition` or `egal_condition` that `v` takes must
# contain `v`.
#
# Runs (seed, cases, agreement):
#   2026-12-26, Julia 1.15.0-DEV.1496 66a914b83c:
#   seed 1, 30000 cases: AGREE 29956/29956, 44 unmodelled
#   seed 2, 30000 cases: AGREE 29965/29965, 35 unmodelled
#   seed 3, 30000 cases: AGREE 29948/29948, 52 unmodelled
#   Most unmodelled cases are `widenreturn` of a `PartialStruct`. The rest compare a `Const` of a
#   mutable object, or take `fieldcount` of a `Union` or a `TypeEgal`.
#   33545 values checked against their branch of `isa_condition` or `egal_condition`, no violation.

include(joinpath(@__DIR__, "common.jl"))
using .LatticeSer
using Random

const SRCDIR = @__DIR__
# The generators and side-table writers of the tfuncs driver, without its `main` call.
let code = read(joinpath(SRCDIR, "tfuncs.jl"), String)
    code = replace(code, r"^include\(joinpath.*$"m => "", r"^using .*$"m => "", r"^exit\(main\(\)\)$"m => "")
    include_string(Main, replace(code, "function main(" => "function tfuncs_main("), joinpath(SRCDIR, "tfuncs.jl"))
end

const LI = CC.typeinf_lattice(CC.NativeInterpreter())
const BOOLS = Any[Bool, Core.Const(true), Core.Const(false)]
const NSLOTS = 5
const DEFS = Any[0, 0, 1, 3, -1]
const INTERP = CC.NativeInterpreter()

jb(b::Bool) = b ? "true" : "false"
ja(xs) = "[" * join(xs, ",") * "]"
jn(@nospecialize x) = x === nothing ? "null" : string(x)

# --- frames ----------------------------------------------------------------------------------

template(a, b, c) = (x = a; y = b; x === y)
template2(a) = a
template3(a, b) = (a, b)

const TEMPLATE_SRC = let src = copy(only(code_lowered(template, (Any, Any, Any))))
    src.slotnames = [:self, :a, :b, :c, :d]
    src.slotflags = zeros(UInt8, NSLOTS)
    src
end
const TEMPLATE_MI = Base.method_instance(template, (Any, Any, Any))

function make_frame(code::Vector{Any})
    src = copy(TEMPLATE_SRC)
    n = length(code)
    src.code = code
    src.ssavaluetypes = n
    src.ssaflags = zeros(UInt32, n)
    return CC.InferenceState(CC.InferenceResult(TEMPLATE_MI), src, :no, INTERP)::CC.InferenceState
end

const PLAIN = make_frame(Any[Core.ReturnNode(nothing)])
const RECFRAMES = Any[]

# --- lattice elements ------------------------------------------------------------------------

simple(g) = simple_elt(g, 1)
nonlim(g) = (x = rand_elt(g, 1); x isa CC.LimitedAccuracy ? x.typ : x)
narrower(g, @nospecialize(t)) = begin
    # something below `t`, so that refinements are often accepted
    w = try CC.widenconst(CC.ignorelimited(t)) catch; Any end
    r = rand(g.rng)
    r < 0.15 && return Union{}
    w isa Union && r < 0.55 && return rand(g.rng, Any[w.a, w.b])
    vs = [v for v in TF_VALUES if v isa w && !(v isa TypeVar)]
    !isempty(vs) && r < 0.75 && return Core.Const(rand(g.rng, vs))
    r < 0.85 && return w
    return simple(g)
end
const SLOT_TYPES = Any[Any, Union{Int,Nothing}, Union{Int,Symbol,Nothing}, Bool, Integer,
    Union{Bool,Nothing}, Some{Union{Int,Nothing}}, Tuple{Any,Any}, Pair{Any,Any}, Type, HalfInit,
    Tuple{Int,Symbol}, Int, Some{Any}]

slottype(g) = (r = rand(g.rng); r < 0.55 ? rand(g.rng, SLOT_TYPES) : r < 0.75 ? simple(g) : r < 0.9 ? nonlim(g) : rand_elt(g, 1))
rdef(g) = rand(g.rng, DEFS)
rslot(g) = rand(g.rng, 1:NSLOTS)
function vartable(g)
    vt = CC.VarState[]
    for i in 1:NSLOTS
        push!(vt, CC.VarState(slottype(g), rdef(g), rand(g.rng) < 0.25))
    end
    vt
end
function conditional(g, vt=nothing)
    slot = rslot(g)
    t = vt === nothing ? Any : vt[slot].typ
    def = vt !== nothing && rand(g.rng) < 0.75 ? vt[slot].ssadef : rdef(g)
    for _ in 1:5
        try
            c = CC.Conditional(slot, def, narrower(g, t), narrower(g, t); isdefined=rand(g.rng) < 0.15)
            return c
        catch
        end
    end
    CC.Conditional(slot, def, Int, Any)
end
function mustalias(g, vt=nothing)
    slot = rslot(g)
    def = vt !== nothing && rand(g.rng) < 0.75 ? vt[slot].ssadef : rdef(g)
    v, i = rand(g.rng, Any[(Some{Union{Int,Nothing}}, 1), (Pair{Any,Any}, 1), (Pair{Any,Any}, 2),
        (Tuple{Any,Int}, 1), (HalfInit, 2), (Pt{Any}, 1), (MC, 1)])
    if rand(g.rng) < 0.3
        p = partial_struct(g, 1); v = p; i = rand(g.rng, 1:2)
    end
    f = rand(g.rng) < 0.6 ? rand(g.rng, SLOT_TYPES) : simple(g)
    try
        a = CC.MustAlias(slot, def, v, i, f)
        a isa CC.MustAlias && return a
    catch
    end
    CC.MustAlias(slot, def, Some{Union{Int,Nothing}}, 1, Union{Int,Nothing})
end
intercond(g, n=NSLOTS) = begin
    r = rand(g.rng)
    b() = rand(g.rng, Any[Core.Const(true), Core.Const(false), Union{}])
    slot = rand(g.rng, 1:n)
    r < 0.25 ? Core.InterConditional(slot, b(), b()) :
    Core.InterConditional(slot, narrower(g, rand(g.rng, SLOT_TYPES)), narrower(g, rand(g.rng, SLOT_TYPES)))
end
callrt(g, n) = (r = rand(g.rng); r < 0.5 ? intercond(g, n) : r < 0.9 ? rand(g.rng, BOOLS) : simple(g))
function argtype(g, vt)
    r = rand(g.rng)
    r < 0.45 ? slottype(g) : r < 0.6 ? conditional(g, vt) : r < 0.75 ? mustalias(g, vt) : rand(g.rng, SLOT_TYPES)
end
argtypes_for(g, n, vt) = Any[argtype(g, vt) for _ in 1:n]
function fargs_for(g, n)
    Any[rand(g.rng) < 0.7 ? Core.SlotNumber(rslot(g)) : 1 for _ in 1:n]
end

# --- encoding --------------------------------------------------------------------------------

encvs(s, v) = ja([selt(s, v.typ), string(v.ssadef), jb(v.undef)])
encvt(s, vt) = ja([encvs(s, v) for v in vt])
encelts(s, xs) = ja([selt(s, x) for x in xs])
encslots(fargs) = ja([a isa Core.SlotNumber ? string(a.id) : "null" for a in fargs])
olist(xs) = "{\"list\":" * ja(xs) * "}"
oelt(s, @nospecialize x) = "{\"elt\":" * selt(s, x) * "}"
oval(s, x::Int) = "{\"val\":" * sval(s, x) * "}"
obool(b::Bool) = "{\"bool\":" * jb(b) * "}"
const NOTHING_OUT = "{\"nothing\":true}"
oints(s, xs) = olist([oval(s, Int(x)) for x in xs])
ovt(s, vt) = olist([olist([oelt(s, v.typ), oval(s, v.ssadef), obool(v.undef)]) for v in vt])
function result(f, enc)
    r = try f() catch e
        e isa InterruptException && rethrow()
        return "{\"err\":\"$(nameof(typeof(e)))\"}"
    end
    return enc(r)
end

# --- random code -----------------------------------------------------------------------------

function rand_code(rng)
    n = rand(rng, 3:12)
    code = Any[]
    opnd(i) = (r = rand(rng); r < 0.45 && i > 1 ? Core.SSAValue(rand(rng, 1:i-1)) :
               r < 0.8 ? Core.SlotNumber(rand(rng, 1:NSLOTS)) : r < 0.9 ? Core.Argument(rand(rng, 1:4)) : 7)
    for i in 1:n-1
        r = rand(rng)
        push!(code, r < 0.35 ? Expr(:(=), Core.SlotNumber(rand(rng, 1:NSLOTS)), opnd(i)) :
              r < 0.45 ? Expr(:(=), Core.SlotNumber(rand(rng, 1:NSLOTS)), Expr(:call, :f, opnd(i))) :
              r < 0.7 ? opnd(i) :
              r < 0.77 ? Core.NewvarNode(Core.SlotNumber(rand(rng, 1:NSLOTS))) :
              r < 0.85 ? Core.GotoIfNot(Core.SlotNumber(2), rand(rng, 1:n)) :
              r < 0.88 ? Core.GotoNode(rand(rng, 1:n)) :
              Expr(:call, :g, opnd(i), opnd(i)))
    end
    push!(code, Core.ReturnNode(opnd(n)))
    return code
end
encop(@nospecialize a) = a isa Core.SlotNumber ? "[\"s\",$(a.id)]" : a isa Core.SSAValue ? "[\"v\",$(a.id)]" :
    a isa Core.Argument ? "[\"a\",$(a.n)]" : "null"
encstmt(@nospecialize e) = Meta.isexpr(e, :(=)) ? "[\"=\",$(e.args[1].id),$(encop(e.args[2]))]" :
    e isa Core.NewvarNode ? "[\"new\",$(e.slot.id)]" :
    (e isa Core.SlotNumber || e isa Core.SSAValue || e isa Core.Argument) ? "[\"e\",$(encop(e))]" : "null"

function code_frame(rng)
    frame = make_frame(rand_code(rng))
    n = length(frame.src.code)
    for bb in 1:length(frame.cfg.blocks)
        frame.bb_states[bb] = rand(rng) < 0.15 && bb > 1 ? nothing :
            CC.BBEntryState(CC.VarState[CC.VarState(Any, rand(rng, -n:n), false) for _ in 1:NSLOTS], zeros(Int, NSLOTS))
    end
    frame.currpc = rand(rng, 1:n)
    return frame
end

# --- cases -----------------------------------------------------------------------------------

const SOUND = Dict{String,Int}()
const UNSOUND = String[]
function sound!(g, name, x, t, cndt, test)
    cndt === nothing && return
    vs = samples(g, x)
    vs === nothing && return
    for v in vs
        member(v, x) === true || continue
        b = try test(v) catch; continue end
        m = member(v, b ? cndt.thentype : cndt.elsetype)
        m === UNKNOWN && continue
        SOUND[name] = get(SOUND, name, 0) + 1
        m || push!(UNSOUND, "$name x::$x arg=$t v=$(repr(v)) test=$b then=$(cndt.thentype) else=$(cndt.elsetype)")
    end
end

function gen_case(g::Gen, s::Ser, ex::Extra)
    rng = g.rng
    r = rand(rng)
    if r < 0.03
        rt = intercond(g); c = conditional(g)
        return "ai.propagate", Any[rt, c], () -> [selt(s, rt), selt(s, c)],
            () -> result(() -> CC.propagate_conditional(rt, c), x -> oelt(s, x))
    elseif r < 0.05
        rt = callrt(g, 6); a = argtypes_for(g, rand(rng, 1:5), nothing)
        rand(rng) < 0.4 && (a[end] = Vararg{Any})
        return "ai.canPropagate", Any[rt; a], () -> [selt(s, rt), encelts(s, a)],
            () -> result(() -> CC.can_propagate_conditional(rt, a), obool)
    elseif r < 0.06
        a = argtypes_for(g, rand(rng, 1:4), nothing)
        rand(rng) < 0.4 && (a[end] = Vararg{rand(rng, SLOT_TYPES)})
        i = rand(rng, 1:6)
        return "ai.argtypeTail", a, () -> [encelts(s, a), string(i)],
            () -> result(() -> CC.argtype_tail(a, i), xs -> olist([oelt(s, x) for x in xs]))
    elseif r < 0.12
        n = rand(rng, 1:4)
        a = argtypes_for(g, n, nothing); rt = callrt(g, n)
        ps = Any[rand(rng, SLOT_TYPES) for _ in 1:n]
        if rand(rng) < 0.25
            a[end] = Vararg{rand(rng, SLOT_TYPES)}
            rand(rng) < 0.5 && (ps[end] = Vararg{ps[end]})
        end
        sig = Tuple{ps...}
        i = rand(rng, 1:n)
        return "ai.condArgtype", Any[rt; a; sig], () -> [selt(s, rt), sval(s, sig), encelts(s, a), string(i)],
            () -> result(() -> CC.conditional_argtype(LI, rt, sig, a, i), x -> oelt(s, x))
    elseif r < 0.27
        n = rand(rng, 1:4); vt = vartable(g)
        a = argtypes_for(g, n, vt); fa = rand(rng) < 0.05 ? nothing : fargs_for(g, n)
        # repeated arguments refine the same slot
        if fa !== nothing && n > 1 && rand(rng) < 0.4
            fa[n] = fa[1]; rand(rng) < 0.7 && (a[n] = a[1])
        end
        if fa !== nothing
            for i in 1:n # an argument read from a slot mostly has the type of that slot
                fa[i] isa Core.SlotNumber && rand(rng) < 0.6 && (a[i] = CC.ignorelimited(vt[fa[i].id].typ))
            end
        end
        rt = callrt(g, n)
        if rand(rng) < 0.5
            sig = Tuple{Any[rand(rng) < 0.5 ? Any : rand(rng, SLOT_TYPES) for _ in 1:n]...}
            info = sig; types = Any[sig]
            encinfo = () -> [sval(s, sig), encvt(s, vt)]
        else
            ts = Any[narrower(g, a[i]) for i in 1:n]; es = Any[narrower(g, a[i]) for i in 1:n]
            info = (ts, es); types = Any[ts; es]
            encinfo = () -> ["null", encvt(s, vt), encelts(s, ts), encelts(s, es)]
        end
        ai = CC.ArgInfo(fa, a)
        return "ai.fromInter", Any[rt; a; types; [v.typ for v in vt]],
            () -> [selt(s, rt), fa === nothing ? "null" : encslots(fa), encelts(s, a), encinfo()...],
            () -> result(() -> CC.from_interconditional(LI, rt, PLAIN, ai, info, vt), x -> oelt(s, x))
    elseif r < 0.30
        n = rand(rng, 1:3); vt = vartable(g)
        a = argtypes_for(g, n, vt); fa = rand(rng) < 0.1 ? nothing : fargs_for(g, n)
        m = mustalias(g)
        rt = Core.InterMustAlias(rand(rng, 1:n+1), m.vartyp, m.fldidx, m.fldtyp)
        1 <= rt.slot <= n && rand(rng) < 0.6 && (a[rt.slot] = CC.widenconst(m.vartyp))
        ai = CC.ArgInfo(fa, a)
        return "ai.fromAlias", Any[rt; a; [v.typ for v in vt]],
            () -> [selt(s, rt), fa === nothing ? "null" : encslots(fa), encelts(s, a), encvt(s, vt)],
            () -> result(() -> CC.from_intermustalias(LI, rt, ai, vt, PLAIN), x -> oelt(s, x))
    elseif r < 0.38
        x = rand(rng) < 0.5 ? rand(rng, SLOT_TYPES) : rand(rng) < 0.5 ? randtype(rng) : nonlim(g)
        t = rand(rng) < 0.7 ? Core.Const(randtype(rng)) : rand(rng) < 0.5 ? randtype(rng) : simple(g)
        m = rand(rng, (4, 4, 1, 2))
        rt = rand(rng) < 0.6 ? nothing : rand(rng, BOOLS)
        f = rt === nothing ? (() -> CC.isa_condition(x, t, m)) : (() -> CC.isa_condition(x, t, m, rt))
        if rt === nothing && t isa Core.Const && t.val isa Type && !Base.has_free_typevars(t.val)
            sound!(g, "isa_condition", x, t, (try f() catch; nothing end), v -> isa(v, t.val))
        end
        return "ai.isaCond", Any[x, t], () -> [selt(s, x), selt(s, t), string(m), rt === nothing ? "null" : selt(s, rt)],
            () -> result(f, c -> c === nothing ? NOTHING_OUT : olist([oelt(s, c.thentype), oelt(s, c.elsetype)]))
    elseif r < 0.44
        x = rand(rng) < 0.6 ? rand(rng, SLOT_TYPES) : nonlim(g)
        c = Core.Const(rand(rng, TF_VALUES)); m = rand(rng, (4, 4, 1, 2))
        rt = rand(rng) < 0.6 ? nothing : rand(rng, BOOLS)
        f = rt === nothing ? (() -> CC.egal_condition(c, x, m)) : (() -> CC.egal_condition(c, x, m, rt))
        rt === nothing && sound!(g, "egal_condition", x, c, (try f() catch; nothing end), v -> v === c.val)
        return "ai.egalCond", Any[x, c], () -> [sval(s, c.val), selt(s, x), string(m), rt === nothing ? "null" : selt(s, rt)],
            () -> result(f, c -> olist([oelt(s, c.thentype), oelt(s, c.elsetype)]))
    elseif r < 0.48
        a = mustalias(g); t = narrower(g, a.fldtyp); e = narrower(g, a.fldtyp)
        return "ai.aliasCond", Any[a, t, e], () -> [selt(s, a), selt(s, t), selt(s, e)],
            () -> result(() -> CC.form_mustalias_conditional(a, t, e), x -> oelt(s, x))
    elseif r < 0.62
        vt = vartable(g)
        name, f = rand(rng, Any[("isa", isa), ("===", ===), ("===", ===), ("not_int", Core.Intrinsics.not_int)])
        na = name == "not_int" ? 1 : 2
        a = argtypes_for(g, na, vt); fa = fargs_for(g, na)
        for i in 1:na
            fa[i] isa Core.SlotNumber && rand(rng) < 0.6 && (a[i] = CC.ignorelimited(vt[fa[i].id].typ))
        end
        if name == "isa"
            a[2] = rand(rng) < 0.7 ? Core.Const(randtype(rng)) : randtype(rng)
        elseif name == "===" && rand(rng) < 0.5
            a[rand(rng, 1:2)] = Core.Const(rand(rng, TF_VALUES))
        elseif name == "not_int" && rand(rng) < 0.85
            a[1] = conditional(g, vt)
        end
        rt = try CC.builtin_tfunction(INTERP, f, copy(a), PLAIN) catch; return nothing end
        rt isa CC.LimitedAccuracy && return nothing
        f isa Core.Builtin || return nothing
        m = CC.InferenceParams(INTERP).max_union_splitting
        ai = CC.ArgInfo(Any[nothing; fa], Any[Core.Const(f); a])
        return "ai.builtin:" * name, Any[rt; a; [v.typ for v in vt]],
            () -> [jstr(name), selt(s, rt), encelts(s, a), encslots(fa), encvt(s, vt), string(m)],
            () -> result(() -> CC.abstract_call_builtin(INTERP, f, ai, vt, PLAIN), x -> oelt(s, x))
    elseif r < 0.65
        vt = vartable(g); t = rand(rng) < 0.4 ? conditional(g, vt) : rand(rng) < 0.7 ? mustalias(g, vt) : nonlim(g)
        none = rand(rng) < 0.05
        return "ai.widenStale", Any[t; [v.typ for v in vt]], () -> [selt(s, t), none ? "null" : encvt(s, vt)],
            () -> result(() -> CC.widen_stale_slotwrapper(t, none ? nothing : vt), x -> oelt(s, x))
    elseif r < 0.72
        vt = vartable(g); c = conditional(g, vt); b = rand(rng, Bool)
        enc = x -> x === nothing ? NOTHING_OUT : olist([oval(s, x.slot), oelt(s, x.newtyp), obool(x.undef)])
        if rand(rng) < 0.7
            return "ai.condChange", Any[c; [v.typ for v in vt]], () -> [encvt(s, vt), selt(s, c), jb(b)],
                () -> result(() -> CC.conditional_change(LI, vt, c, b ? :then : :else), enc)
        else
            k = rslot(g)
            return "ai.condObject", Any[c; [v.typ for v in vt]], () -> [encvt(s, vt), selt(s, c), string(k), jb(b)],
                () -> result(() -> CC.condition_object_change(vt, c, Core.SlotNumber(k), b ? :then : :else), enc)
        end
    elseif r < 0.80
        vt = vartable(g)
        al = Int[rand(rng, (0, 0, 1, 2, 3)) for _ in 1:NSLOTS]
        for i in 1:NSLOTS # an alias mostly has a similar type
            al[i] != 0 && rand(rng) < 0.6 && (vt[i] = CC.VarState(vt[al[i]].typ, vt[i].ssadef, vt[i].undef))
        end
        if rand(rng) < 0.5
            k = rslot(g); t = narrower(g, vt[k].typ); ch = rand(rng) < 0.15 ? rslot(g) : nothing
            chg = ch === nothing ? nothing : CC.StateUpdate(Core.SlotNumber(ch), vt[ch])
            f = () -> (v = copy(vt); CC.apply_refinement!(LI, Core.SlotNumber(k), t, v, chg, al); v)
            return "ai.applyRefinement", Any[t; [v.typ for v in vt]],
                () -> [string(k), selt(s, t), encvt(s, vt), jn(ch), ja(al)], () -> result(f, v -> ovt(s, v))
        else
            c = conditional(g, vt); b = rand(rng, Bool)
            f = () -> (v = copy(vt); CC.propagate_aliased_condition!(LI, v, c, b ? :then : :else, al); v)
            return "ai.propagateAliased", Any[c; [v.typ for v in vt]],
                () -> [encvt(s, vt), selt(s, c), jb(b), ja(al)], () -> result(f, v -> ovt(s, v))
        end
    elseif r < 0.85
        frame = PLAIN
        vt = vartable(g); vt2 = rand(rng) < 0.3 ? copy(vt) : vartable(g)
        for i in 1:NSLOTS
            rand(rng) < 0.4 && (vt2[i] = vt[i])
        end
        al = Int[rand(rng, (0, 0, 1, 2)) for _ in 1:NSLOTS]
        al2 = rand(rng) < 0.5 ? copy(al) : Int[rand(rng, (0, 0, 1, 2)) for _ in 1:NSLOTS]
        s1 = rand(rng, Bool); s2 = rand(rng, Bool)
        none = rand(rng) < 0.1
        f = () -> begin
            frame.bb_states[1] = none ? nothing : CC.BBEntryState(copy(vt), copy(al))
            frame.bb_saw_latestworld[1] = s1
            c = CC.update_bbstate!(LI, vt2, al2, 1, s2, frame)
            st = frame.bb_states[1]
            (c, frame.bb_saw_latestworld[1], st.vartable, st.aliases)
        end
        return "ai.updateBbstate", Any[[v.typ for v in vt]; [v.typ for v in vt2]],
            () -> [none ? "null" : encvt(s, vt), ja(al), jb(s1), encvt(s, vt2), ja(al2), jb(s2), "1"],
            () -> result(f, x -> olist([obool(x[1]), obool(x[2]), olist([ovt(s, x[3]), oints(s, x[4])])]))
    elseif r < 0.91
        vt = vartable(g)
        st = Any[rand(rng, SLOT_TYPES) for _ in 1:NSLOTS]
        for i in 1:NSLOTS
            st[i] === Bool && rand(rng) < 0.5 && (st[i] = CC.Conditional(i, 0, Core.Const(true), Core.Const(false)))
            rand(rng) < 0.6 && (vt[i] = CC.VarState(narrower(g, st[i] isa Type ? st[i] : Bool), 0, false))
        end
        nargs = rand(rng, 1:4)
        bg = rand(rng) < 0.5 ? Union{} : rand(rng) < 0.6 ? intercond(g, nargs) : rand(rng, Any[Bool, Core.Const(true), Core.Const(false), Any])
        info = CC.BestguessInfo(INTERP, bg, nargs, st, vt)
        encinfo = () -> ja([selt(s, bg), string(nargs), encelts(s, st), encvt(s, vt)])
        if rand(rng) < 0.4
            rt = rand(rng, BOOLS)
            return "ai.boolRt", Any[rt; bg; st; [v.typ for v in vt]], () -> [selt(s, rt), encinfo()],
                () -> result(() -> CC.bool_rt_to_conditional(rt, info), x -> oelt(s, x))
        end
        rt = rand(rng) < 0.5 ? conditional(g, vt) : rand(rng) < 0.4 ? mustalias(g, vt) : rand(rng) < 0.5 ? rand(rng, BOOLS) : nonlim(g)
        rt isa CC.LimitedAccuracy && return nothing
        return "ai.widenreturn", Any[rt; bg; st; [v.typ for v in vt]], () -> [selt(s, rt), encinfo()],
            () -> result(() -> CC.widenreturn(rt, info), x -> oelt(s, x))
    elseif r < 0.93
        al = Int[rand(rng, 0:3) for _ in 1:NSLOTS]
        if rand(rng) < 0.5
            k = rslot(g)
            return "ai.clearAliases", Any[], () -> [ja(al), string(k)],
                () -> result(() -> CC.clear_slot_aliases!(copy(al), k), v -> oints(s, v))
        end
        al2 = Int[rand(rng) < 0.6 ? x : rand(rng, 0:3) for x in al]
        f = () -> (d = copy(al); c = CC.intersect_alias_tables!(d, al2); (d, c))
        return "ai.intersectAliases", Any[], () -> [ja(al), ja(al2)],
            () -> result(f, x -> olist([oints(s, x[1]), obool(x[2])]))
    elseif r < 0.98
        frame = code_frame(rng)
        code = frame.src.code; n = length(code)
        blocks = ja([ja([first(b.stmts), last(b.stmts),
            (st = frame.bb_states[i]; st === nothing ? "null" : ja([v.ssadef for v in st.vartable]))])
            for (i, b) in enumerate(frame.cfg.blocks)])
        uses = ja([ja(collect(Int, frame.ssavalue_uses[i])) for i in 1:n])
        base = [ja(map(encstmt, code)), uses, blocks, string(frame.currpc)]
        arg() = rand(rng) < 0.75 ? Core.SSAValue(rand(rng, 1:n)) : rand(rng, Any[Core.SlotNumber(rslot(g)), Core.Argument(2), 7])
        q = rand(rng, 1:6)
        if q == 6
            pcs = [i for i in 1:n if Meta.isexpr(code[i], :(=)) || code[i] isa Core.NewvarNode]
            isempty(pcs) && return nothing
            pc = rand(rng, pcs)
            al = Int[rand(rng, (0, 0, 1, 2, 3)) for _ in 1:NSLOTS]
            bb = CC.block_for_inst(frame.cfg, pc); bbstart = first(frame.cfg.blocks[bb].stmts)
            vt = CC.VarState[CC.VarState(Any, rand(rng, -n:n), false) for _ in 1:NSLOTS]
            f = () -> (d = copy(al); CC.update_alias_table!(d, code[pc], code, vt, bbstart, pc); d)
            return "ai.updateAliases", Any[],
                () -> [ja(al), ja(map(encstmt, code)), ja([v.ssadef for v in vt]), string(bbstart), string(pc)],
                () -> result(f, v -> oints(s, v))
        end
        if q == 1
            k = rslot(g); pc = rand(rng, 1:n)
            query = "[\"before\",$k,$pc]"
            f = () -> CC.slot_ssadef_before(frame, Core.SlotNumber(k), pc); enc = x -> oval(s, x)
        elseif q == 2
            a = arg(); query = "[\"sources\",$(encop(a))]"
            f = () -> begin
                out = Any[]
                CC.foreach_slot_source(a, frame) do sl, d
                    push!(out, (sl.id, d)); nothing
                end
                out
            end
            enc = xs -> olist([olist([oval(s, x[1]), x[2] === nothing ? NOTHING_OUT : oval(s, x[2])]) for x in xs])
        elseif q == 3
            a = arg(); k = rslot(g); d = rand(rng, -n:n)
            if rand(rng) < 0.6 # ask for a real source, sometimes with another definition
                CC.foreach_slot_source(a, frame) do sl, def
                    k = sl.id; def isa Int && rand(rng) < 0.8 && (d = def); nothing
                end
            end
            query = "[\"holds\",$(encop(a)),$k,$d]"
            f = () -> CC.holds_slot_value(a, k, d, frame); enc = obool
        elseif q == 4
            a = arg()
            vt = rand(rng) < 0.5 ? nothing : CC.VarState[CC.VarState(Any, rand(rng) < 0.5 ?
                CC.slot_ssadef_before(frame, Core.SlotNumber(i), frame.currpc) : rand(rng, -n:n), false) for i in 1:NSLOTS]
            query = "[\"def\",$(encop(a)),$(vt === nothing ? "null" : ja([v.ssadef for v in vt]))]"
            f = () -> CC.ssa_def_slot(a, vt, frame); enc = x -> x === nothing ? NOTHING_OUT : oval(s, x.id)
        else
            fa = Any[arg() for _ in 1:rand(rng, 1:4)]
            k = rslot(g); d = rand(rng) < 0.5 ? CC.slot_ssadef_before(frame, Core.SlotNumber(k), frame.currpc) : rand(rng, -n:n)
            d == typemin(Int) && (d = 0)
            c = CC.Conditional(k, d, Int, Any)
            query = "[\"constrained\",$k,$d,$(ja(map(encop, fa)))]"
            f = () -> CC.find_constrained_arg(c, fa, frame); enc = x -> x === nothing ? NOTHING_OUT : oval(s, x)
        end
        return "ai.slots:" * split(query, '"')[2], Any[], () -> [base; query], () -> result(f, enc)
    elseif r < 0.985
        frames, enc = rand_stack(rng)
        mi, m = rand(rng, MIS); ec = rand(rng, Bool); el = rand(rng, Bool)
        mid = findfirst(x -> x[1] === mi, MIS); meth = findfirst(==(m), METHODS)
        caller = frames[1]
        res = CC.MethodCallResult(Any, Any, CC.Effects(), nothing, ec, el)
        f = () -> olist([obool(CC.is_constprop_edge_recursed(mi, caller)),
            obool(CC.is_constprop_method_recursed(m, caller)), obool(CC.is_constprop_recursed(res, mi, caller)),
            olist([obool(CC.matches_sv(frames[i], frames[i+1])) for i in 1:length(frames)-1])])
        return "ai.recursed", Any[], () -> [enc, string(mid), string(meth), jb(ec), jb(el)], () -> result(f, identity)
    elseif r < 0.995
        rt = rand(rng) < 0.5 ? rand_elt(g, 1) : intercond(g)
        ec = rand(rng, Bool); used = rand(rng, Bool); nt = rand(rng, Bool); force = rand(rng, Bool)
        eff = CC.Effects(CC.Effects(); nothrow=nt)
        res = CC.MethodCallResult(rt, Any, eff, nothing, ec, false)
        f = () -> CC.const_prop_rettype_heuristic(INTERP, res, CC.StmtInfo(used, false), PLAIN, force)
        return "ai.rettypeHeuristic", Any[rt], () -> [selt(s, rt), jb(ec), jb(!used), jb(nt), jb(force)],
            () -> result(f, obool)
    else
        t = rand_elt(g, 1); lim = Base.IdSet{Any}(x for x in g.states if rand(rng, Bool))
        ids = c -> sort!(Int[LatticeSer.objid!(s, x) for x in c])
        f = () -> begin
            empty!(PLAIN.pclimitations); union!(PLAIN.pclimitations, lim)
            r = CC.collect_limitations!(t, PLAIN)
            o = copy(PLAIN.pclimitations); empty!(PLAIN.pclimitations)
            (r, o)
        end
        return "ai.collectLimitations", Any[t], () -> [selt(s, t), ja(ids(lim))],
            () -> result(f, x -> olist([oelt(s, x[1]), oints(s, ids(x[2]))]))
    end
end

const METHODS = Any[only(methods(f)) for f in (template, template2, template3)]
const MIS = Any[(Base.method_instance(f, t), only(methods(f))) for (f, t) in
    ((template, (Any, Any, Any)), (template, (Int, Int, Any)), (template2, (Int,)), (template2, (Any,)),
     (template3, (Int, Any)))]
function rand_stack(rng)
    n = rand(rng, 1:5)
    frames = CC.InferenceState[]
    rows = String[]
    for i in 1:n
        k = rand(rng, eachindex(MIS)); mi, m = MIS[k]; cp = rand(rng) < 0.4
        res = CC.InferenceResult(mi)
        cp && (res = CC.InferenceResult(mi, copy(res.argtypes), falses(length(res.argtypes))))
        fr = CC.InferenceState(res, :no, INTERP)::CC.InferenceState
        isempty(frames) ? (push!(fr.callstack, fr); fr.frameid = fr.cycleid = 1) : CC.assign_parentchild!(fr, frames[end])
        push!(frames, fr)
        push!(rows, "[$(findfirst(x -> x[1] === mi, MIS)),$(findfirst(==(m), METHODS)),$(jb(cp))]")
    end
    return frames, ja(rows)
end

function main(args=ARGS)
    opts = parse_args(args)
    n = parse(Int, opts["cases"]); seed = parse(Int, opts["seed"])
    rng = Random.Xoshiro(seed)
    g = Gen(rng); s = Ser(); ex = Extra()
    dir = mktempdir()
    casefile = joinpath(dir, "cases.jsonl")
    ops = Dict{Int,String}()
    open(casefile, "w") do io
        id = 0
        while id < n
            c = gen_case(g, s, ex)
            c === nothing && continue
            op, elts, encargs, run = c
            a = encargs(); exp = run()
            write_extras(io, s, ex, elts)
            id += 1; ops[id] = op
            write_case(io, s, id, String(split(op, ':')[1]), "typeinf", convert(Vector{String}, a), exp)
        end
    end
    haskey(opts, "dump") && cp(casefile, opts["dump"]; force=true)
    out = read(pipeline(`$(opts["exe"])`, stdin=casefile), String)
    agree = 0; unmodelled = 0; bad = String[]; seen = 0
    perop = Dict{String,Vector{Int}}()
    for line in split(out, '\n'; keepempty=false)
        m = match(r"\"id\":(\d+)", line)
        m === nothing && (push!(bad, line); continue)
        id = parse(Int, m[1]); seen += 1
        st = get!(perop, ops[id], [0, 0, 0])
        if occursin("\"agree\":true", line)
            agree += 1; st[1] += 1
        elseif occursin("\"unmodelled\":true", line)
            unmodelled += 1; st[2] += 1
            haskey(opts, "unm") && println("UNM ", ops[id], " ", match(r"unmodelled: [^\"]*", line).match)
        else
            push!(bad, ops[id] * " " * line); st[3] += 1
        end
    end
    for (op, st) in sort(collect(perop))
        println(rpad(op, 28), " agree=", st[1], " unmodelled=", st[2], " disagree=", st[3])
    end
    for line in first(bad, parse(Int, opts["show"]))
        println("DISAGREE ", first(line, 1500))
    end
    println("SOUND ", join(["$k checked=$v" for (k, v) in sort(collect(SOUND))], " "), " violations=", length(UNSOUND))
    foreach(l -> println("UNSOUND ", l), first(unique(UNSOUND), parse(Int, opts["show"])))
    println("SEED $seed CASES $n ANSWERED $seen UNMODELLED $unmodelled")
    println("AGREE $agree/$(seen - unmodelled)")
    rm(dir; recursive=true)
    return isempty(bad) && seen == n ? 0 : 1
end

exit(main())
