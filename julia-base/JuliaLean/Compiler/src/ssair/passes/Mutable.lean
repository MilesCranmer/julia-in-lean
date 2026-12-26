import JuliaLean.Compiler.src.ssair.passes

/-!
Model of the part of SROA that works on mutable objects (`Compiler/src/ssair/passes.jl`) at
66a914b83c971861d1ff169732955a965a517586: how it forwards the stored values to the loads of a field,
and how it decides where to inline a finalizer.

`Stmt.expr f args` has the head and the callee in `f`. This file gives a meaning to these:

* `fNew`: `%new(T, args...)`, without the type,
* `fSetfield`: `setfield!(obj, field, val)`, `fGetfield`: `getfield(obj, field)`,
  `fIsdefined`: `isdefined(obj, field)`,
* `fFinalizer`: `finalizer(f, obj)`, and `fCall`: the call `f(obj)` that replaces it.

What the model leaves out:

* `sroa_pass!`, which finds the uses, and escape analysis, which finds more uses for a finalizer. The
  uses are an input, and `sroaMutables` starts after the check that no use is missing.
* `:preserve` uses, which need `isbitstype`: `throw "unmodelled"`.
* The types: those of the inserted φ nodes, and the `PiNode` that keeps a narrower type of a load.
* The body of the finalizer (`try_inline_finalizer!`), which goes to the place that is found here, and
  `assume_fatal_throw = true`, which skips the check for exceptions.
* Fields by name, and `const` fields.
-/

namespace JuliaLean.Compiler.ssair.passes.Mutable

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.Optimize

def fNew : Int := 10
def fSetfield : Int := 11
def fGetfield : Int := 12
def fIsdefined : Int := 13
def fFinalizer : Int := 14
def fCall : Int := 15

/-- The field `kind` of an `SSAUse`, without `:nopreserve`. -/
inductive UseKind where
  | getfield
  | isdefined
  | preserve
  | finalizer
  | liveness
  deriving Repr, DecidableEq

/-- `struct SSADefUse` -/
structure DefUse where
  uses : List (UseKind × Int)
  defs : List Int
  deriving Inhabited

/-- `x[i]` for the arguments of a statement. -/
def argAt (args : List Opnd) (i : Int) : JM Opnd := aget args.toArray i

/-! ## The value of a field -/

/-- `try_compute_field(ir, field)` for a field with a number.

Julia source: Compiler/src/ssair/passes.jl:56-71 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function try_compute_field(ir::Union{IncrementalCompact,IRCode}, @nospecialize(field))
    # fields are usually literals, handle them manually
    if isa(field, QuoteNode)
        field = field.value
    elseif isa(field, Int) || isa(field, Symbol)
    else
        # try to resolve other constants, e.g. global reference
        field = argextype(field, ir)
        if isa(field, Const)
            field = field.val
        else
            return nothing
        end
    end
    return isa(field, Union{Int, Symbol}) ? field : nothing
end
```
-/
def tryComputeField (ir : IRCode) : Opnd → JM (Option Int)
  | .lit (.int n) => return some n
  | v => do
    match ← ir.argextype v with
    | .const (.int n) => return some n
    | _ => return none

/-- `try_compute_fieldidx_stmt(ir, stmt, typ)` for a type with `nfields` fields.

Julia source: Compiler/src/ssair/passes.jl:73-77 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# assume `stmt` is a call of `getfield`/`setfield!`/`isdefined`
function try_compute_fieldidx_stmt(ir::Union{IncrementalCompact,IRCode}, stmt::Expr, @nospecialize(typ))
    field = try_compute_field(ir, stmt.args[3])
    return try_compute_fieldidx(typ, field)
end
```
-/
def tryComputeFieldidxStmt (ir : IRCode) (nfields : Nat) (args : List Opnd) : JM (Option Int) := do
  match ← tryComputeField ir (← argAt args 2) with
  | some n => return if 1 ≤ n ∧ n ≤ nfields then some n else none
  | none => return none

/-- The loop of `find_curblock`. -/
def findCurblockLoop (idoms : Array Int) (allblocks : List Int) : Nat → Int → JM Int
  | 0, _ => outOfBudget
  | fuel + 1, b => do
    if !allblocks.contains b && b != 0 then findCurblockLoop idoms allblocks fuel (← aget idoms b)
    else return b

/-- `find_curblock(domtree, allblocks, curblock)`

Julia source: Compiler/src/ssair/passes.jl:79-86 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function find_curblock(domtree::DomTree, allblocks::BitSet, curblock::Int)
    # TODO: This can be much faster by looking at current level and only
    # searching for those blocks in a sorted order
    while curblock ∉ allblocks && curblock ≠ 0
        curblock = domtree.idoms_bb[curblock]
    end
    return curblock
end
```
-/
def findCurblock (domtree : GenericDomTree) (allblocks : List Int) (b : Int) : JM Int :=
  findCurblockLoop domtree.idomsBB allblocks (domtree.idomsBB.size + 2) b

/-- `val_for_def_expr(ir, def, fidx)`

Julia source: Compiler/src/ssair/passes.jl:88-96 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function val_for_def_expr(ir::IRCode, def::Int, fidx::Int)
    ex = ir[SSAValue(def)][:stmt]
    if isexpr(ex, :new)
        return ex.args[1+fidx]
    else
        @assert is_known_call(ex, setfield!, ir)
        return ex.args[4]
    end
end
```
-/
def valForDefExpr (ir : IRCode) (d fidx : Int) : JM Opnd := do
  match (← ir.get d).stmt with
  | .expr f args =>
    if f == fNew then argAt args fidx
    else do
      jassert (f == fSetfield)
      argAt args 3
  | _ => throw "julia:AssertionError"

/-- `phinodes[b]` -/
def phinodeAt (phinodes : List (Int × Int)) (b : Int) : JM Opnd :=
  match phinodes.lookup b with
  | some id => pure (.ssa id)
  | none => throw "julia:KeyError"

/-- `compute_value_for_block(ir, domtree, allblocks, du, phinodes, fidx, curblock)`

Julia source: Compiler/src/ssair/passes.jl:98-107 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function compute_value_for_block(ir::IRCode, domtree::DomTree, allblocks::BitSet, du::SSADefUse, phinodes::IdDict{Int, SSAValue}, fidx::Int, curblock::Int)
    curblock = find_curblock(domtree, allblocks, curblock)
    def = 0
    for stmt in du.defs
        if block_for_inst(ir.cfg, stmt) == curblock
            def = max(def, stmt)
        end
    end
    def == 0 ? phinodes[curblock] : val_for_def_expr(ir, def, fidx)
end
```
-/
def computeValueForBlock (ir : IRCode) (domtree : GenericDomTree) (allblocks : List Int)
    (defs : List Int) (phinodes : List (Int × Int)) (fidx b : Int) : JM Opnd := do
  let b ← findCurblock domtree allblocks b
  let d ← defs.foldlM (init := (0 : Int)) fun d stmt => do
    return if (← blockForInst ir.cfg stmt) == b then max d stmt else d
  if d == 0 then phinodeAt phinodes b else valForDefExpr ir d fidx

/-- `find_def_for_use(ir, domtree, allblocks, du, use, inclusive)`. Returns `def`, `useblock` and
`curblock`.

Julia source: Compiler/src/ssair/passes.jl:161-183 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# find the first dominating def for the given use
function find_def_for_use(
    ir::IRCode, domtree::DomTree, allblocks::BitSet, du::SSADefUse, use::Int, inclusive::Bool=false)
    useblock = block_for_inst(ir.cfg, use)
    curblock = find_curblock(domtree, allblocks, useblock)
    local def = 0
    for idx in du.defs
        if block_for_inst(ir.cfg, idx) == curblock
            if curblock != useblock
                # Find the last def in this block
                def = max(def, idx)
            else
                # Find the last def before our use
                if inclusive
                    def = max(def, idx ≤ use ? idx : 0)
                else
                    def = max(def, idx < use ? idx : 0)
                end
            end
        end
    end
    return def, useblock, curblock
end
```
-/
def findDefForUse (ir : IRCode) (domtree : GenericDomTree) (allblocks : List Int) (defs : List Int)
    (use : Int) (inclusive : Bool := false) : JM (Int × Int × Int) := do
  let useblock ← blockForInst ir.cfg use
  let curblock ← findCurblock domtree allblocks useblock
  let d ← defs.foldlM (init := (0 : Int)) fun d idx => do
    if (← blockForInst ir.cfg idx) != curblock then return d
    if curblock != useblock then return max d idx
    if inclusive then return max d (if idx ≤ use then idx else 0)
    return max d (if idx < use then idx else 0)
  return (d, useblock, curblock)

/-- `compute_value_for_use(ir, domtree, allblocks, du, phinodes, fidx, use)`

Julia source: Compiler/src/ssair/passes.jl:109-123 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function compute_value_for_use(ir::IRCode, domtree::DomTree, allblocks::BitSet,
    du::SSADefUse, phinodes::IdDict{Int, SSAValue}, fidx::Int, use::Int)
    def, useblock, curblock = find_def_for_use(ir, domtree, allblocks, du, use)
    if def == 0
        if !haskey(phinodes, curblock)
            # If this happens, we need to search the predecessors for defs. Which
            # one doesn't matter - if it did, we'd have had a phinode
            return compute_value_for_block(ir, domtree, allblocks, du, phinodes, fidx, first(ir.cfg.blocks[useblock].preds))
        end
        # The use is the phinode
        return phinodes[curblock]
    else
        return val_for_def_expr(ir, def, fidx)
    end
end
```
-/
def computeValueForUse (ir : IRCode) (domtree : GenericDomTree) (allblocks : List Int)
    (defs : List Int) (phinodes : List (Int × Int)) (fidx use : Int) : JM Opnd := do
  let (d, useblock, curblock) ← findDefForUse ir domtree allblocks defs use
  if d == 0 then
    if (phinodes.lookup curblock).isNone then
      computeValueForBlock ir domtree allblocks defs phinodes fidx
        (← aget (← aget ir.cfg.blocks useblock).preds 1)
    else phinodeAt phinodes curblock
  else valForDefExpr ir d fidx

/-- The loop of `has_safe_def`. The `BitSet`s are sorted lists. -/
def hasSafeDefLoop (ir : IRCode) (domtree : GenericDomTree) (allblocks : List Int)
    (defs : List Int) (newidx : Int) : Nat → List Int → List Int → JM Bool
  | 0, _, _ => outOfBudget
  | fuel + 1, seen, worklist => do
    match worklist.getLast? with
    | none => return true
    | some pred =>
      let worklist := worklist.dropLast
      if seen.contains pred then return false
      let idx := (← aget ir.cfg.blocks pred).last
      let (d, _, _) ← findDefForUse ir domtree allblocks defs idx true
      if d == newidx then return false
      let seen := bsInsert pred seen
      if d != 0 then hasSafeDefLoop ir domtree allblocks defs newidx fuel seen worklist
      else
        hasSafeDefLoop ir domtree allblocks defs newidx fuel seen
          ((← aget ir.cfg.blocks pred).preds.foldl (fun w p => bsInsert p w) worklist)

/-- `has_safe_def(ir, domtree, allblocks, du, newidx, idx)`

Julia source: Compiler/src/ssair/passes.jl:125-159 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# even when the allocation contains an uninitialized field, we try an extra effort to check
# if this load at `idx` have any "safe" `setfield!` calls that define the field
function has_safe_def(
    ir::IRCode, domtree::DomTree, allblocks::BitSet, du::SSADefUse,
    newidx::Int, idx::Int)
    def, _, _ = find_def_for_use(ir, domtree, allblocks, du, idx)
    # will throw since we already checked this `:new` site doesn't define this field
    def == newidx && return false
    # found a "safe" definition
    def ≠ 0 && return true
    # we may still be able to replace this load with `PhiNode`
    # examine if all predecessors of `block` have any "safe" definition
    block = block_for_inst(ir, idx)
    seen = BitSet(block)
    worklist = BitSet(ir.cfg.blocks[block].preds)
    isempty(worklist) && return false
    while !isempty(worklist)
        pred = pop!(worklist)
        # if this block has already been examined, bail out to avoid infinite cycles
        pred in seen && return false
        idx = last(ir.cfg.blocks[pred].stmts)
        # NOTE `idx` isn't a load, thus we can use inclusive condition within the `find_def_for_use`
        def, _, _ = find_def_for_use(ir, domtree, allblocks, du, idx, true)
        # will throw since we already checked this `:new` site doesn't define this field
        def == newidx && return false
        push!(seen, pred)
        # found a "safe" definition for this predecessor
        def ≠ 0 && continue
        # check for the predecessors of this predecessor
        for newpred in ir.cfg.blocks[pred].preds
            push!(worklist, newpred)
        end
    end
    return true
end
```
-/
def hasSafeDef (ir : IRCode) (domtree : GenericDomTree) (allblocks : List Int) (defs : List Int)
    (newidx idx : Int) : JM Bool := do
  let (d, _, _) ← findDefForUse ir domtree allblocks defs idx
  if d == newidx then return false
  if d != 0 then return true
  let block ← ir.blockForInst idx
  let worklist := (← aget ir.cfg.blocks block).preds.foldl (fun w p => bsInsert p w) []
  if worklist.isEmpty then return false
  hasSafeDefLoop ir domtree allblocks defs newidx (ir.cfg.blocks.size + 2) [block] worklist

/-! ## `sroa_mutables!` -/

/-- The result of the loops that can `@goto skip`. -/
inductive Outcome (α : Type) where
  | skip
  | next (a : α)

/-- `# Partition defuses by field`: the uses and stores of each field. The result is `none`
for `@goto skip`.

Julia source: Compiler/src/ssair/passes.jl:1903-1931 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        # Partition defuses by field
        fielddefuse = SSADefUse[SSADefUse() for _ = 1:fieldcount(typ)]
        for use in defuse.uses
            if use.kind === :preserve
                for du in fielddefuse
                    push!(du.uses, use)
                end
                continue
            end
            stmt = ir[SSAValue(use.idx)][:stmt] # == `getfield`/`isdefined` call
            # We may have discovered above that this use is dead
            # after the getfield elim of immutables. In that case,
            # it would have been deleted. That's fine, just ignore
            # the use in that case.
            if stmt === nothing
                all_forwarded = false
                continue
            end
            field = try_compute_fieldidx_stmt(ir, stmt::Expr, typ)
            field === nothing && @goto skip
            push!(fielddefuse[field].uses, use)
        end
        for def in defuse.defs
            stmt = ir[SSAValue(def)][:stmt]::Expr # == `setfield!` call
            field = try_compute_fieldidx_stmt(ir, stmt, typ)
            field === nothing && @goto skip
            isconst(typ, field) && @goto skip # we discovered an attempt to mutate a const field, which must error
            push!(fielddefuse[field].defs, def)
        end
```
-/
def partitionUses (ir : IRCode) (nfields : Nat) (du : DefUse) : JM (Option (Array DefUse)) := do
  let some fields ← du.uses.foldlM (init := some (Array.replicate nfields ⟨[], []⟩)) fun
      | none, _ => return none
      | some fields, (kind, idx) => do
        if kind == .preserve then throw "unmodelled"
        match (← ir.get idx).stmt with
        | .val (.lit .nothing) => return some fields
        | .expr _ args =>
          match ← tryComputeFieldidxStmt ir nfields args with
          | none => return none
          | some f =>
            let d ← aget fields f
            return some (← aset fields f { d with uses := d.uses ++ [(kind, idx)] })
        | _ => throw "julia:TypeError"
    | return none
  du.defs.foldlM (init := some fields) fun
    | none, _ => return none
    | some fields, idx => do
      match (← ir.get idx).stmt with
      | .expr _ args =>
        match ← tryComputeFieldidxStmt ir nfields args with
        | none => return none
        | some f =>
          let d ← aget fields f
          return some (← aset fields f { d with defs := d.defs ++ [idx] })
      | _ => throw "julia:TypeError"

/-- `sort!` on the statement numbers. -/
def sortInts (l : List Int) : List Int := l.mergeSort (· ≤ ·)

/-- What the first loop over the fields finds for one of them. -/
structure FieldInfo where
  defs : List Int
  phiblocks : List Int
  allblocks : List Int

/-- `for i = 1:length(du.uses)` when the allocation does not define the field. `none` is
`@goto skip`. -/
def checkUses (domtree : GenericDomTree) (allblocks : List Int) (defs : List Int) (defidx : Int) :
    List (UseKind × Int) → IRCode → Bool → JM (IRCode × Option Bool)
  | [], ir, allEliminated => return (ir, some allEliminated)
  | (kind, idx) :: uses, ir, allEliminated => do
    let safe ← hasSafeDef ir domtree allblocks defs defidx idx
    if kind == .isdefined then
      if safe then
        checkUses domtree allblocks defs defidx uses
          (← ir.modify idx ({ · with stmt := .val (.lit (.bool true)) })) allEliminated
      else checkUses domtree allblocks defs defidx uses ir false
    else if safe then checkUses domtree allblocks defs defidx uses ir allEliminated
    else return (ir, none)

/-- One turn of the first `for fidx in 1:ndefuse`. The second result is `none` for `@goto skip`, and
otherwise the new `all_eliminated` and what is known about the field.

Julia source: Compiler/src/ssair/passes.jl:1936-1976 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        ndefuse = length(fielddefuse)
        blocks = Vector{Tuple{#=phiblocks=#Vector{Int},#=allblocks=#BitSet}}(undef, ndefuse)
        for fidx in 1:ndefuse
            du = fielddefuse[fidx]
            isempty(du.uses) && continue
            push!(du.defs, defidx)
            ldu = compute_live_ins(ir.cfg, du)
            if isempty(ldu.live_in_bbs)
                phiblocks = Int[]
            else
                phiblocks = iterated_dominance_frontier(ir.cfg, ldu, get!(lazydomtree))
            end
            allblocks = union!(BitSet(phiblocks), ldu.def_bbs)
            blocks[fidx] = phiblocks, allblocks
            if fidx + 1 > length(defexpr.args)
                for i = 1:length(du.uses)
                    use = du.uses[i]
                    if use.kind === :isdefined
                        if has_safe_def(ir, get!(lazydomtree), allblocks, du, defidx, use.idx)
                            ir[SSAValue(use.idx)][:stmt] = true
                        else
                            all_eliminated = false
                        end
                        continue
                    elseif use.kind === :preserve
                        if length(du.defs) == 1 # allocation with this field uninitialized
                            # there is nothing to preserve, just ignore this use
                            du.uses[i] = NoPreserve()
                            continue
                        end
                    end
                    has_safe_def(ir, get!(lazydomtree), allblocks, du, defidx, use.idx) || @goto skip
                end
            else # always have some definition at the allocation site
                for i = 1:length(du.uses)
                    use = du.uses[i]
                    if use.kind === :isdefined
                        ir[SSAValue(use.idx)][:stmt] = true
                    end
                end
            end
```
-/
def analyzeField (ir : IRCode) (domtree : GenericDomTree) (defidx fidx : Int) (du : DefUse)
    (allEliminated : Bool) : JM (IRCode × Option (Bool × FieldInfo)) := do
  if du.uses.isEmpty then return (ir, some (allEliminated, ⟨du.defs, [], []⟩))
  -- `compute_live_ins` sorts `du.defs`
  let defs := sortInts (du.defs ++ [defidx])
  let uses := (du.uses.filter (·.1 != .isdefined)).map (·.2)
  let ldu ← computeLiveIns ir.cfg defs.toArray uses.toArray
  let liveIn := ldu.liveInBBs.getD #[]
  let phiblocks ← if liveIn.isEmpty then pure #[]
    else iteratedDominanceFrontier ir.cfg ldu domtree
  let allblocks := (phiblocks ++ ldu.defBBs).foldl (fun s b => bsInsert b s) []
  let info : FieldInfo := ⟨defs, phiblocks.toList, allblocks⟩
  let nargs : Int := match (← ir.get defidx).stmt with
    | .expr _ args => args.length
    | _ => 0
  if fidx > nargs then
    let (ir, r) ← checkUses domtree allblocks defs defidx du.uses ir allEliminated
    return (ir, r.map (·, info))
  let ir ← du.uses.foldlM (init := ir) fun ir (kind, idx) =>
    if kind == .isdefined then ir.modify idx ({ · with stmt := .val (.lit (.bool true)) })
    else pure ir
  return (ir, some (allEliminated, info))

/-- One turn of the second `for fidx in 1:ndefuse`.

Julia source: Compiler/src/ssair/passes.jl:1984-2060 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        for fidx in 1:ndefuse
            du = fielddefuse[fidx]
            ftyp = fieldtype(typ, fidx)
            if !isempty(du.uses)
                phiblocks, allblocks = blocks[fidx]
                phinodes = IdDict{Int, SSAValue}()
                for b in phiblocks
                    phinodes[b] = insert_node!(ir, first(ir.cfg.blocks[b].stmts),
                        NewInstruction(PhiNode(), ftyp))
                end
                # Now go through all uses and rewrite them
                for use in du.uses
                    if use.kind === :getfield
                        inst = ir[SSAValue(use.idx)]
                        inst[:stmt] = compute_value_for_use(ir, domtree, allblocks,
                            du, phinodes, fidx, use.idx)
                        add_flag!(inst, IR_FLAG_REFINED)
                    elseif use.kind === :isdefined
                        continue # already rewritten if possible
                    elseif use.kind === :nopreserve
                        continue # nothing to preserve (may happen when there are uninitialized fields)
                    elseif use.kind === :preserve
                        newval = compute_value_for_use(ir, domtree, allblocks,
                            du, phinodes, fidx, use.idx)
                        if !isbitstype(argextype_widened(newval, ir))
                            if preserve_uses === nothing
                                preserve_uses = IdDict{Int, Vector{Any}}()
                            end
                            push!(get!(Vector{Any}, preserve_uses, use.idx), newval)
                        end
                    else
                        @assert false "sroa_mutables!: unexpected use"
                    end
                end
                for b in phiblocks
                    n = ir[phinodes[b]][:stmt]::PhiNode
                    result_t = Bottom
                    for p in ir.cfg.blocks[b].preds
                        push!(n.edges, p)
                        v = compute_value_for_block(ir, domtree, allblocks, du, phinodes, fidx, p)
                        push!(n.values, v)
                        result_t = tmerge(𝕃ₒ, result_t, argextype(v, ir))
                    end
                    ir[phinodes[b]][:type] = result_t
                end
                # keep the types inference narrowed the reads to, which we can check
                # only now that the types of the inserted phis are known
                for use in du.uses
                    use.kind === :getfield || continue
                    inst = ir[SSAValue(use.idx)]
                    val = inst[:stmt]
                    narrowed = narrow_forwarded_value(val, argextype(val, ir), inst[:type])
                    narrowed === nothing && continue
                    inst[:stmt], inst[:type] = narrowed
                end
            end
            all_eliminated || continue
            # all "usages" (i.e. `getfield` and `isdefined` calls) are eliminated,
            # now eliminate "definitions" (i.e. `setfield!`) calls
            # (NOTE the allocation itself will be eliminated by DCE pass later)
            for didx in du.defs
                didx == defidx && continue # this is allocation
                # verify this statement won't throw, otherwise it can't be eliminated safely
                setfield_ssa = SSAValue(didx)
                if is_nothrow(ir, setfield_ssa)
                    # `setfield!` returns the stored value, which may still be used
                    ir[setfield_ssa][:stmt] = val_for_def_expr(ir, didx, fidx)
                else
                    # We can't eliminate this statement, because it might still
                    # throw an error, but we can mark it as effect-free since we
                    # know we have removed all uses of the mutable allocation.
                    # As a result, if we ever do prove nothrow, we can delete
                    # this statement then.
                    add_flag!(ir[setfield_ssa], IR_FLAG_EFFECT_FREE)
                end
            end
        end
```
-/
def rewriteField (ir : IRCode) (domtree : GenericDomTree) (defidx fidx : Int) (uses : List (UseKind × Int))
    (info : FieldInfo) (allEliminated : Bool) : JM IRCode := do
  let mut ir := ir
  if !uses.isEmpty then
    let mut phinodes : List (Int × Int) := []
    for b in info.phiblocks do
      let (ir', id) ← ir.insertNode (← aget ir.cfg.blocks b).first
        { stmt := .phi [] [], ty := .any, flag := IR_FLAG_NULL }
      ir := ir'
      phinodes := (b, id) :: phinodes
    for (kind, idx) in uses do
      match kind with
      | .getfield =>
        let v ← computeValueForUse ir domtree info.allblocks info.defs phinodes fidx idx
        ir ← ir.modify idx ({ · with stmt := .val v })
      | .isdefined => pure ()
      | _ => throw "julia:AssertionError"
    for b in info.phiblocks do
      let preds := (← aget ir.cfg.blocks b).preds.toList
      let values ← preds.mapM fun p =>
        some <$> computeValueForBlock ir domtree info.allblocks info.defs phinodes fidx p
      match ← phinodeAt phinodes b with
      | .ssa id => ir ← ir.modify id ({ · with stmt := .phi preds values })
      | _ => throw "unreachable"
  if allEliminated then
    for d in info.defs do
      if d != defidx && (← ir.get d).flag &&& IR_FLAG_NOTHROW != 0 then
        let v ← valForDefExpr ir d fidx
        ir ← ir.modify d ({ · with stmt := .val v })
  return ir

/-- `sroa_mutables!` for one allocation `defidx` of a type with `nfields` fields, after the check
that `du` has every use. -/
def sroaMutables (ir : IRCode) (nfields : Nat) (defidx : Int) (du : DefUse) : JM IRCode := do
  let some fields ← partitionUses ir nfields du | return ir
  let domtree ← constructDomtree ir.cfg.domBlocks
  let mut ir := ir
  let mut allEliminated := true
  let mut infos : List (Int × DefUse × FieldInfo) := []
  for fidx in irange 1 nfields do
    let f ← aget fields fidx
    match ← analyzeField ir domtree defidx fidx f allEliminated with
    | (ir', none) => return ir'
    | (ir', some (e, info)) =>
      ir := ir'
      allEliminated := e
      infos := infos ++ [(fidx, f, info)]
  for (fidx, f, info) in infos do
    ir ← rewriteField ir domtree defidx fidx f.uses info allEliminated
  return ir

/-! ## Where a finalizer goes -/

/-- The loop of `reachable_blocks`. -/
def reachableLoop (blocks : Array SBlock) : Nat → List Int → List Int → JM (List Int)
  | 0, _, _ => outOfBudget
  | fuel + 1, visited, worklist =>
    match worklist.getLast? with
    | none => pure visited
    | some b => do
      let (visited, worklist) := (← aget blocks b).succs.foldl (init := (visited, worklist.dropLast))
        fun (visited, worklist) s =>
          if visited.contains s then (visited, worklist) else (bsInsert s visited, worklist ++ [s])
      reachableLoop blocks fuel visited worklist

/-- `reachable_blocks(cfg, from_bb, to_bb)`

Julia source: Compiler/src/ssair/passes.jl:1707-1725 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function reachable_blocks(cfg::CFG, from_bb::Int, to_bb::Int)
    worklist = Int[from_bb]
    visited = BitSet(from_bb)
    if to_bb == from_bb
        return visited
    else
        push!(visited, to_bb)
    end
    function visit!(bb::Int)
        if bb ∉ visited
            push!(visited, bb)
            push!(worklist, bb)
        end
    end
    while !isempty(worklist)
        foreach(visit!, cfg.blocks[pop!(worklist)].succs)
    end
    return visited
end
```
-/
def reachableBlocks (blocks : Array SBlock) (frm to : Int) : JM (List Int) :=
  if to == frm then pure [frm]
  else reachableLoop blocks (blocks.size + 2) (bsInsert to [frm]) [frm]

/-- `_update_finalizer_insert!(ir, lazypostdomtree, finalizer_idx, insert_bb, insert_idx, x)`

Julia source: Compiler/src/ssair/passes.jl:1727-1744 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _update_finalizer_insert!(ir::IRCode, lazypostdomtree::LazyPostDomtree,
                                   finalizer_idx::Int, insert_bb::Int,
                                   insert_idx::Union{Int,Nothing}, x::Union{Int,SSAUse})
    defuse_idx = x isa SSAUse ? x.idx : x
    defuse_idx == finalizer_idx && return insert_bb, insert_idx
    defuse_bb = block_for_inst(ir, defuse_idx)
    new_insert_bb = nearest_common_dominator(get!(lazypostdomtree),
        insert_bb, defuse_bb)
    if new_insert_bb == insert_bb && insert_idx !== nothing
        insert_idx = max(insert_idx::Int, defuse_idx)
    elseif new_insert_bb == defuse_bb
        insert_idx = defuse_idx
    else
        insert_idx = nothing
    end
    insert_bb = new_insert_bb
    return insert_bb, insert_idx
end
```
-/
def updateFinalizerInsert (ir : IRCode) (postdomtree : GenericDomTree) (finalizerIdx : Int)
    (insert : Int × Option Int) (idx : Int) : JM (Int × Option Int) := do
  let (insertBB, insertIdx) := insert
  if idx == finalizerIdx then return insert
  let bb ← ir.blockForInst idx
  let newBB ← nearestCommonDominator postdomtree insertBB bb
  match insertIdx with
  | some i => if newBB == insertBB then return (newBB, some (max i idx))
  | none => pure ()
  return (newBB, if newBB == bb then some idx else none)

/-- `check_range_nothrow(s, e)` -/
def checkRangeNothrow (ir : IRCode) (allocIdx finalizerIdx s e : Int) : JM Bool :=
  (irange s e).allM fun i => do
    if i == finalizerIdx || i == allocIdx then return true
    return (← ir.get i).flag &&& IR_FLAG_NOTHROW != 0

/-- The checks of `try_resolve_finalizer!`. The result is the statement and `attach_after`, or
`none` when the finalizer stays.

Julia source: Compiler/src/ssair/passes.jl:1746-1804 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function try_resolve_finalizer!(ir::IRCode, alloc_idx::Int, finalizer_idx::Int, defuse::SSADefUse,
        inlining::InliningState, lazydomtree::LazyDomtree,
        lazypostdomtree::LazyPostDomtree, @nospecialize(info::CallInfo))
    # For now, require that:
    # 1. The allocation dominates the finalizer registration
    # 2. The insertion block for the finalizer is the post-dominator of all
    #    uses (including the finalizer registration).
    # 3. The path from the finalizer registration to the finalizer inlining
    #    location is nothrow
    #
    # TODO: We could relax the check 2, by inlining the finalizer multiple times.

    # Check #1: The allocation dominates the finalizer registration
    domtree = get!(lazydomtree)
    finalizer_bb = block_for_inst(ir, finalizer_idx)
    alloc_bb = block_for_inst(ir, alloc_idx)
    dominates(domtree, alloc_bb, finalizer_bb) || return nothing

    # Check #2: The insertion block for the finalizer is the post-dominator of all uses
    insert_bb::Int = finalizer_bb
    insert_idx::Union{Int,Nothing} = finalizer_idx
    for x in defuse.uses
        insert_bb, insert_idx = _update_finalizer_insert!(ir, lazypostdomtree, finalizer_idx, insert_bb, insert_idx, x)
    end
    for x in defuse.defs
        insert_bb, insert_idx = _update_finalizer_insert!(ir, lazypostdomtree, finalizer_idx, insert_bb, insert_idx, x)
    end
    insert_bb != 0 || return nothing # verify post-dominator of all uses exists

    if !OptimizationParams(inlining.interp).assume_fatal_throw
        # Collect all reachable blocks between the finalizer registration and the
        # insertion point
        blocks = reachable_blocks(ir.cfg, finalizer_bb, insert_bb)

        # Check #3
        function check_range_nothrow(s::Int, e::Int)
            return all(s:e) do sidx::Int
                sidx == finalizer_idx && return true
                sidx == alloc_idx && return true
                return is_nothrow(ir, SSAValue(sidx))
            end
        end
        for bb in blocks
            range = ir.cfg.blocks[bb].stmts
            s, e = first(range), last(range)
            if bb == insert_bb
                insert_idx === nothing && continue
                e = insert_idx
            end
            if bb == finalizer_bb
                s = finalizer_idx
            end
            check_range_nothrow(s, e) || return nothing
        end
    end

    # Ok, legality check complete. Figure out the exact statement where we're
    # going to inline the finalizer.
    loc = insert_idx === nothing ? first(ir.cfg.blocks[insert_bb].stmts) : insert_idx::Int
```
-/
def finalizerPlace (ir : IRCode) (allocIdx finalizerIdx : Int) (du : DefUse) :
    JM (Option (Int × Bool)) := do
  let domtree ← constructDomtree ir.cfg.domBlocks
  let finalizerBB ← ir.blockForInst finalizerIdx
  let allocBB ← ir.blockForInst allocIdx
  unless ← dominates domtree allocBB finalizerBB do return none
  let all := du.uses.map (·.2) ++ du.defs
  let postdomtree ← constructPostdomtree ir.cfg.domBlocks
  let (insertBB, insertIdx) ← all.foldlM (updateFinalizerInsert ir postdomtree finalizerIdx)
    (finalizerBB, some finalizerIdx)
  if insertBB == 0 then return none
  let nothrow ← (← reachableBlocks ir.cfg.blocks finalizerBB insertBB).allM fun bb => do
    let b ← aget ir.cfg.blocks bb
    let s := if bb == finalizerBB then finalizerIdx else b.first
    if bb == insertBB then
      match insertIdx with
      | none => return true
      | some e => checkRangeNothrow ir allocIdx finalizerIdx s e
    else checkRangeNothrow ir allocIdx finalizerIdx s b.last
  unless nothrow do return none
  match insertIdx with
  | some i => return some (i, true)
  | none => return some ((← aget ir.cfg.blocks insertBB).first, false)

/-- `try_resolve_finalizer!` for a call `finalizer(f, obj)` without inlined code.

Julia source: Compiler/src/ssair/passes.jl:1806-1829 @ 66a914b83c971861d1ff169732955a965a517586
```julia

    finalizer_stmt = ir[SSAValue(finalizer_idx)][:stmt]::Expr
    argexprs = Any[finalizer_stmt.args[2], finalizer_stmt.args[3]]
    flag = isa(info, FinalizerInfo) ? flags_for_effects(info.effects) : IR_FLAG_NULL
    if length(finalizer_stmt.args) >= 4
        inline = finalizer_stmt.args[4]
        if inline === nothing
            # No code in the function - Nothing to do
        else
            ci = finalizer_stmt.args[5]::CodeInstance
            if inline::Bool && try_inline_finalizer!(ir, argexprs, loc, ci, info, inlining, attach_after)
                # the finalizer body has been inlined
            else
                newinst = add_flag(NewInstruction(Expr(:invoke, ci, argexprs...), Any), flag)
                insert_node!(ir, loc, newinst, attach_after)
            end
        end
    else
        newinst = add_flag(NewInstruction(Expr(:call, argexprs...), Nothing), flag)
        insert_node!(ir, loc, newinst, attach_after)
    end
    # Erase the call to `finalizer`
    ir[SSAValue(finalizer_idx)][:stmt] = nothing
    return nothing
```
-/
def tryResolveFinalizer (ir : IRCode) (allocIdx finalizerIdx : Int) (du : DefUse) : JM IRCode := do
  let some (loc, after) ← finalizerPlace ir allocIdx finalizerIdx du | return ir
  match (← ir.get finalizerIdx).stmt with
  | .expr _ args =>
    let args := [← argAt args 1, ← argAt args 2]
    let (ir, _) ← ir.insertNode loc { stmt := .expr fCall args, ty := .nothing, flag := IR_FLAG_NULL } after
    ir.modify finalizerIdx ({ · with stmt := .nothing })
  | _ => throw "julia:TypeError"

end JuliaLean.Compiler.ssair.passes.Mutable
