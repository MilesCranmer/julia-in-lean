import JuliaLean.Compiler.src.ssair.passes.Immutable

/-!
Model of `adce_pass!` (`Compiler/src/ssair/passes.jl`) at 66a914b83c971861d1ff169732955a965a517586: the
removal of `typeassert`s that can not fail, the narrower types for φ-nodes that only π-nodes use, and
the removal of unused statements and of cycles of unused φ-nodes.

The numbers of `Stmt.expr` and what the types leave out are in `Immutable.lean`.
-/

namespace JuliaLean.Compiler.ssair.passes.Adce

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR
open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair.passes.Immutable

/-- What `adce_pass!` keeps next to `compact`. `unionphis` is sorted by the first number. -/
structure AdceState where
  phiUses : Array Int
  allPhis : List Int := []
  unionphis : List (Int × Ty) := []
  madeChanges : Bool := false
  deriving Inhabited

/-- State transformers of `adce_pass!`. -/
abbrev AM := StateT AdceState CM

/-- `is_union_phi(compact, idx)`

Julia source: Compiler/src/ssair/passes.jl:2150-2154 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_union_phi(compact::IncrementalCompact, idx::Int)
    inst = compact.result[idx]
    isa(inst[:stmt], PhiNode) || return false
    return is_some_union(inst[:type])
end
```
-/
def isUnionPhi (idx : Int) : CM Bool := do
  let i ← (← get).res idx
  return i.stmt.isPhi && i.ty.isUnion

/-- `unionphis[i] = (phi, tmerge(t, unionphis[i][2]))`, if the φ-node is in the list. -/
def mergeUnionPhi (phi : Int) (t : Ty) (l : List (Int × Ty)) : List (Int × Ty) :=
  l.map fun e => if e.1 == phi then (phi, e.2.merge t) else e

/-- The first loop of `adce_pass!`, for one statement.

Julia source: Compiler/src/ssair/passes.jl:2206-2245 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    for ((old_idx, idx), stmt) in compact
        if isa(stmt, PhiNode)
            if reprocess_phi_node!(𝕃ₒ, compact, stmt, old_idx)
                # Phi node has a single predecessor and was deleted
                made_changes = true
                continue
            end
            push!(all_phis, idx)
            if is_some_union(compact.result[idx][:type])
                push!(unionphis, Pair{Int,Any}(idx, Union{}))
            end
        elseif isa(stmt, PiNode)
            val = stmt.val
            if isa(val, SSAValue) && is_union_phi(compact, val.id)
                r = searchsorted(unionphis, val.id; by = first)
                if !isempty(r)
                    unionphi = unionphis[first(r)]
                    t = tmerge(𝕃ₒ, unionphi[2], stmt.typ)
                    unionphis[first(r)] = Pair{Int,Any}(unionphi[1], t)
                end
            end
        else
            if is_known_call(stmt, typeassert, compact) && length(stmt.args) == 3
                # nullify safe `typeassert` calls
                ty, isexact = instanceof_tfunc(argextype(stmt.args[3], compact), true)
                if isexact && ⊑(𝕃ₒ, argextype(stmt.args[2], compact), ty)
                    delete_inst_here!(compact)
                    continue
                end
            end
            for ur in userefs(stmt)
                use = ur[]
                if isa(use, SSAValue) && is_union_phi(compact, use.id)
                    r = searchsorted(unionphis, use.id; by = first)
                    if !isempty(r)
                        deleteat!(unionphis, first(r))
                    end
                end
            end
        end
```
-/
def adceStmt (oldIdx idx : Int) : AM Unit := do
  let i ← (← getThe Compact).res idx
  match i.stmt with
  | .phi _ values =>
    if ← reprocessPhiNode Ty.le values oldIdx then
      modify fun s => { s with madeChanges := true }
      return
    modify fun s => { s with allPhis := s.allPhis ++ [idx] }
    if (← (← getThe Compact).res idx).ty.isUnion then
      modify fun s => { s with unionphis := s.unionphis ++ [(idx, .bottom)] }
  | .pi v t =>
    if let .ssa id := v then
      if ← isUnionPhi id then
        modify fun s => { s with unionphis := mergeUnionPhi id t s.unionphis }
  | stmt =>
    if let .expr f [v] := stmt then
      if fTypeassert ≤ f && f ≤ fTypeassert + 63 then
        if ((← (← getThe Compact).argextype v)).le (Ty.ofBits (f - fTypeassert).toNat) then
          deleteInstHere
          return
    for v in stmt.ops do
      if let .ssa id := v then
        if ← isUnionPhi id then
          modify fun s => { s with unionphis := s.unionphis.filter (·.1 != id) }

/-- `for ((old_idx, idx), stmt) in compact ... end` -/
def adceLoop : Nat → AM Unit
  | 0 => throw "outOfBudget"
  | fuel + 1 => do
    match ← next with
    | none => pure ()
    | some (oldIdx, idx) => adceStmt oldIdx idx; adceLoop fuel

def bumpPhiUse (id d : Int) : AM Unit := do
  let s ← get
  set { s with phiUses := ← bump s.phiUses id d }

/-- The loop over `all_phis` that counts the uses by φ-nodes.

Julia source: Compiler/src/ssair/passes.jl:2248-2266 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    for phi in all_phis
        inst = compact.result[phi]
        for ur in userefs(inst[:stmt]::PhiNode)
            use = ur[]
            if isa(use, SSAValue)
                phi_uses[use.id] += 1
                stmt = compact.result[use.id][:stmt]
                if isa(stmt, PhiNode)
                    r = searchsorted(unionphis, use.id; by=first)
                    if !isempty(r)
                        unionphi = unionphis[first(r)]
                        unionphis[first(r)] = Pair{Int,Any}(unionphi[1],
                            tmerge(𝕃ₒ, unionphi[2], inst[:type]))
                    end
                end
            end
        end
    end
    # Narrow any union phi nodes that have unused branches
```
-/
def countPhiUses (phi : Int) : AM Unit := do
  let i ← (← getThe Compact).res phi
  let .phi .. := i.stmt | throw "julia:TypeError"
  for v in i.stmt.ops do
    if let .ssa id := v then
      bumpPhiUse id 1
      if (← (← getThe Compact).res id).stmt.isPhi then
        modify fun s => { s with unionphis := mergeUnionPhi id i.ty s.unionphis }

/-- `deleteat!(l, to_drop)` -/
def dropped (l : List α) (drop : List Bool) : List α := ((l.zip drop).filter (!·.2)).map (·.1)

/-- `kill_phi!(compact, phi_uses, to_drop, ssa, phi, delete_inst)`. `drop` says which entries go.

Julia source: Compiler/src/ssair/passes.jl:2156-2179 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function kill_phi!(compact::IncrementalCompact, phi_uses::Vector{Int},
                    to_drop::Union{Vector{Int}, UnitRange{Int}},
                    ssa::SSAValue, phi::PhiNode, delete_inst::Bool = false)
    for d in to_drop
        if isassigned(phi.values, d)
            val = phi.values[d]
            if !delete_inst
                # Deleting the inst will update compact's use count, so
                # don't do it here.
                kill_current_use!(compact, val)
            end
            if isa(val, SSAValue)
                phi_uses[val.id] -= 1
            end
        end
    end
    if delete_inst
        compact[ssa] = nothing
    elseif !isempty(to_drop)
        deleteat!(phi.values, to_drop)
        deleteat!(phi.edges, to_drop)
    end
end

```
-/
def killPhi (phi : Int) (edges : List Int) (values : List (Option Opnd)) (drop : List Bool)
    (deleteInst : Bool) : AM Unit := do
  for (v?, d) in values.zip drop do
    if d then
      if let some v := v? then
        if !deleteInst then killCurrentUse v
        if let .ssa id := v then bumpPhiUse id (-1)
  if deleteInst then setSSA (.ssa phi) .nothing
  else if drop.any id then
    setResStmt phi (.phi (dropped edges drop) (dropped values drop))

/-- Narrows one φ-node that only π-nodes and φ-nodes use.

Julia source: Compiler/src/ssair/passes.jl:2267-2298 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    for i = 1:length(unionphis)
        unionphi = unionphis[i]
        phi = unionphi[1]
        t = unionphi[2]
        inst = compact.result[phi]
        if t === Union{}
            stmt = inst[:stmt]::PhiNode
            kill_phi!(compact, phi_uses, 1:length(stmt.values), SSAValue(phi), stmt, true)
            made_changes = true
            continue
        elseif t === Any
            continue
        end
        ⊏ = strictpartialorder(𝕃ₒ)
        t ⊏ inst[:type] || continue
        to_drop = Int[]
        stmt = inst[:stmt]
        stmt === nothing && continue
        stmt = stmt::PhiNode
        for i = 1:length(stmt.values)
            if !isassigned(stmt.values, i)
                # Should be impossible to have something used only by PiNodes that's undef
                push!(to_drop, i)
            elseif !hasintersect(argextype_widened(stmt.values[i], compact),
                                 widenconst(t))
                push!(to_drop, i)
            end
        end
        inst[:type] = t
        add_flag!(inst, IR_FLAG_REFINED) # t ⊏ inst[:type]
        kill_phi!(compact, phi_uses, to_drop, SSAValue(phi), stmt, false)
        made_changes = true
```
-/
def narrowPhi (phi : Int) (t : Ty) : AM Unit := do
  let i ← (← getThe Compact).res phi
  if t == .bottom then
    let .phi edges values := i.stmt | throw "julia:TypeError"
    killPhi phi edges values (values.map fun _ => true) true
    modify fun s => { s with madeChanges := true }
    return
  if t == .any then return
  if !(t.le i.ty && !i.ty.le t) then return
  if i.stmt.isNothing then return
  let .phi edges values := i.stmt | throw "julia:TypeError"
  let drop ← values.mapM fun (v? : Option Opnd) => match v? with
    | none => pure true
    | some v => do return !(← (← getThe Compact).argextype v).widen.meets t.widen
  modRes phi fun i => { i with ty := t, flag := i.flag ||| IR_FLAG_REFINED }
  killPhi phi edges values drop false
  modify fun s => { s with madeChanges := true }

/-- `adce_erase!(phi_uses, extra_worklist, compact, idx, in_worklist)`. The worklist has its last entry
first.

Julia source: Compiler/src/ssair/passes.jl:2119-2128 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function adce_erase!(phi_uses::Vector{Int}, extra_worklist::Vector{Int}, compact::IncrementalCompact, idx::Int, in_worklist::Bool)
    # return whether this made a change
    if isa(compact.result[idx][:stmt], PhiNode)
        return maybe_erase_unused!(compact, idx, in_worklist, extra_worklist) do val::SSAValue
            phi_uses[val.id] -= 1
        end
    else
        return maybe_erase_unused!(compact, idx, in_worklist, extra_worklist)
    end
end
```
-/
def adceErase (idx : Int) (inWorklist : Bool) (worklist : List Int) : AM (Bool × List Int) := do
  let s := (← (← getThe Compact).res idx).stmt
  let (erased, worklist) ← maybeEraseUnused idx inWorklist worklist
  if erased && s.isPhi then
    for v in s.ops do
      if let .ssa id := v then bumpPhiUse id (-1)
  if erased then modify fun s => { s with madeChanges := true }
  return (erased, worklist)

/-- `while !isempty(extra_worklist) ... end`. Returns whether something was erased. -/
def adceWorklist : Nat → List Int → Bool → AM Bool
  | _, [], changed => pure changed
  | 0, _, _ => throw "outOfBudget"
  | fuel + 1, idx :: worklist, changed => do
    let (erased, worklist) ← adceErase idx true worklist
    adceWorklist fuel worklist (changed || erased)

/-- The loop of `mark_phi_cycles!`. The worklist has its last entry first. -/
def markPhiCyclesLoop (c : Compact) : Nat → List Int → List Int → JM (List Int)
  | _, safe, [] => pure safe
  | 0, _, _ => outOfBudget
  | fuel + 1, safe, phi :: worklist => do
    let safe := if safe.contains phi then safe else phi :: safe
    let worklist ← (← c.res phi).stmt.ops.foldlM (init := worklist) fun worklist v => do
      let .ssa id := v | return worklist
      return if (← c.get v).stmt.isPhi && !safe.contains id then id :: worklist else worklist
    markPhiCyclesLoop c fuel safe worklist

/-- The number of all operands, which bounds the length of a worklist. -/
def opCount (c : Compact) : Nat :=
  (c.result.toList.filterMap id).foldl (fun n i => n + i.stmt.ops.length) 0

/-- `mark_phi_cycles!(compact, safe_phis, phi)`

Julia source: Compiler/src/ssair/passes.jl:2130-2144 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function mark_phi_cycles!(compact::IncrementalCompact, safe_phis::SPCSet, phi::Int)
    worklist = Int[]
    push!(worklist, phi)
    while !isempty(worklist)
        phi = pop!(worklist)
        push!(safe_phis, phi)
        for ur in userefs(compact.result[phi][:stmt])
            val = ur[]
            isa(val, SSAValue) || continue
            isa(compact[val][:stmt], PhiNode) || continue
            (val.id in safe_phis) && continue
            push!(worklist, val.id)
        end
    end
end
```
-/
def markPhiCycles (c : Compact) (safe : List Int) (phi : Int) : JM (List Int) :=
  let n := opCount c + 2
  markPhiCyclesLoop c (n * n) safe [phi]

/-- `while changed ... end` at the end of `adce_pass!`.

Julia source: Compiler/src/ssair/passes.jl:2310-2332 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    # Go back and erase any phi cycles
    changed = true
    while changed
        changed = false
        safe_phis = SPCSet()
        for phi in all_phis
            # Save any phi cycles that have non-phi uses
            if compact.used_ssas[phi] - phi_uses[phi] != 0
                mark_phi_cycles!(compact, safe_phis, phi)
            end
        end
        for phi in all_phis
            if !(phi in safe_phis)
                push!(extra_worklist, phi)
            end
        end
        while !isempty(extra_worklist)
            if adce_erase!(phi_uses, extra_worklist, compact, pop!(extra_worklist), true)
                changed = true
                made_changes = true
            end
        end
    end
```
-/
def phiCycles : Nat → AM Unit
  | 0 => throw "outOfBudget"
  | fuel + 1 => do
    let c ← getThe Compact
    let s ← get
    let safe ← s.allPhis.foldlM (init := []) fun safe phi => do
      if (← aget c.usedSsas phi) - (← aget s.phiUses phi) != 0 then markPhiCycles c safe phi
      else return safe
    let unsafePhis := s.allPhis.filter (!safe.contains ·)
    let changed ← adceWorklist (opCount c + unsafePhis.length + 1) unsafePhis.reverse false
    if changed then phiCycles fuel

/-- `adce_pass!` between the `IncrementalCompact` and `complete`. -/
def adceBody : AM Unit := do
  adceLoop (← getThe Compact).iterFuel
  nonDceFinish
  (← get).allPhis.forM countPhiUses
  (← get).unionphis.forM fun (phi, t) => narrowPhi phi t
  let c ← getThe Compact
  let worklist ← (irange 1 (c.resultIdx - 1)).foldlM (init := []) fun worklist idx => do
    if (← aget (← getThe Compact).usedSsas idx) == 0 then return (← adceErase idx false worklist).2
    else return worklist
  let _ ← adceWorklist (opCount c + 1) worklist false
  phiCycles ((← get).allPhis.length + 2)

/-- `adce_pass!(ir)`. Returns the new IR and whether it made changes.

Julia source: Compiler/src/ssair/passes.jl:2199-2335 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function adce_pass!(ir::IRCode, inlining::Union{Nothing,InliningState}=nothing)
    𝕃ₒ = inlining === nothing ? SimpleInferenceLattice.instance : optimizer_lattice(inlining.interp)
    phi_uses = fill(0, length(ir.stmts) + length(ir.new_nodes))
    all_phis = Int[]
    unionphis = Pair{Int,Any}[] # sorted
    compact = IncrementalCompact(ir, true)
    made_changes = false
    for ((old_idx, idx), stmt) in compact
        if isa(stmt, PhiNode)
            if reprocess_phi_node!(𝕃ₒ, compact, stmt, old_idx)
                # Phi node has a single predecessor and was deleted
                made_changes = true
                continue
            end
            push!(all_phis, idx)
            if is_some_union(compact.result[idx][:type])
                push!(unionphis, Pair{Int,Any}(idx, Union{}))
            end
        elseif isa(stmt, PiNode)
            val = stmt.val
            if isa(val, SSAValue) && is_union_phi(compact, val.id)
                r = searchsorted(unionphis, val.id; by = first)
                if !isempty(r)
                    unionphi = unionphis[first(r)]
                    t = tmerge(𝕃ₒ, unionphi[2], stmt.typ)
                    unionphis[first(r)] = Pair{Int,Any}(unionphi[1], t)
                end
            end
        else
            if is_known_call(stmt, typeassert, compact) && length(stmt.args) == 3
                # nullify safe `typeassert` calls
                ty, isexact = instanceof_tfunc(argextype(stmt.args[3], compact), true)
                if isexact && ⊑(𝕃ₒ, argextype(stmt.args[2], compact), ty)
                    delete_inst_here!(compact)
                    continue
                end
            end
            for ur in userefs(stmt)
                use = ur[]
                if isa(use, SSAValue) && is_union_phi(compact, use.id)
                    r = searchsorted(unionphis, use.id; by = first)
                    if !isempty(r)
                        deleteat!(unionphis, first(r))
                    end
                end
            end
        end
    end
    non_dce_finish!(compact)
    for phi in all_phis
        inst = compact.result[phi]
        for ur in userefs(inst[:stmt]::PhiNode)
            use = ur[]
            if isa(use, SSAValue)
                phi_uses[use.id] += 1
                stmt = compact.result[use.id][:stmt]
                if isa(stmt, PhiNode)
                    r = searchsorted(unionphis, use.id; by=first)
                    if !isempty(r)
                        unionphi = unionphis[first(r)]
                        unionphis[first(r)] = Pair{Int,Any}(unionphi[1],
                            tmerge(𝕃ₒ, unionphi[2], inst[:type]))
                    end
                end
            end
        end
    end
    # Narrow any union phi nodes that have unused branches
    for i = 1:length(unionphis)
        unionphi = unionphis[i]
        phi = unionphi[1]
        t = unionphi[2]
        inst = compact.result[phi]
        if t === Union{}
            stmt = inst[:stmt]::PhiNode
            kill_phi!(compact, phi_uses, 1:length(stmt.values), SSAValue(phi), stmt, true)
            made_changes = true
            continue
        elseif t === Any
            continue
        end
        ⊏ = strictpartialorder(𝕃ₒ)
        t ⊏ inst[:type] || continue
        to_drop = Int[]
        stmt = inst[:stmt]
        stmt === nothing && continue
        stmt = stmt::PhiNode
        for i = 1:length(stmt.values)
            if !isassigned(stmt.values, i)
                # Should be impossible to have something used only by PiNodes that's undef
                push!(to_drop, i)
            elseif !hasintersect(argextype_widened(stmt.values[i], compact),
                                 widenconst(t))
                push!(to_drop, i)
            end
        end
        inst[:type] = t
        add_flag!(inst, IR_FLAG_REFINED) # t ⊏ inst[:type]
        kill_phi!(compact, phi_uses, to_drop, SSAValue(phi), stmt, false)
        made_changes = true
    end
    # Perform simple DCE for unused values
    extra_worklist = Int[]
    for (idx, nused) in Iterators.enumerate(compact.used_ssas)
        idx >= compact.result_idx && break
        nused == 0 || continue
        made_changes |= adce_erase!(phi_uses, extra_worklist, compact, idx, false)
    end
    while !isempty(extra_worklist)
        made_changes |= adce_erase!(phi_uses, extra_worklist, compact, pop!(extra_worklist), true)
    end
    # Go back and erase any phi cycles
    changed = true
    while changed
        changed = false
        safe_phis = SPCSet()
        for phi in all_phis
            # Save any phi cycles that have non-phi uses
            if compact.used_ssas[phi] - phi_uses[phi] != 0
                mark_phi_cycles!(compact, safe_phis, phi)
            end
        end
        for phi in all_phis
            if !(phi in safe_phis)
                push!(extra_worklist, phi)
            end
        end
        while !isempty(extra_worklist)
            if adce_erase!(phi_uses, extra_worklist, compact, pop!(extra_worklist), true)
                changed = true
                made_changes = true
            end
        end
    end

    return Pair{IRCode, Bool}(complete(compact), made_changes)
end
```
-/
def adcePass (ir : IRCode) : JM (IRCode × Bool) := do
  let c ← Compact.new ir true
  let state : AdceState := { phiUses := Array.replicate (ir.stmts.size + ir.newNodes.size) 0 }
  let ((ir, s), _) ← ((do adceBody; (← getThe Compact).complete : AM IRCode).run state).run c
  return (ir, s.madeChanges)

end JuliaLean.Compiler.ssair.passes.Adce
