import JuliaLean.Compiler.src.ssair.IncrementalCompact
import JuliaLean.Compiler.src.ssair.passes.Mutable

/-!
Model of the part of SROA that works on immutable values while it compacts the IR
(`Compiler/src/ssair/passes.jl`) at 66a914b83c971861d1ff169732955a965a517586: the walk from a use to
the values that reach it (`simple_walk`, `walk_to_defs`), the fields of these values (`lift_leaves`),
the φ-nodes for them (`perform_lifting!`, `finish_phi_nest!`), comparisons (`lift_comparison!`), and
the loop of `sroa_pass!` that uses all this.

Meaning of `Stmt.expr f args`, in addition to the numbers in `Mutable.lean`:

* `fNew`: `%new(Pr, args...)`, where `Pr` is an immutable struct with two fields of type `Any`. The
  second field can be missing,
* `fTuple`: `tuple(args...)`, `fEgal`: `===`, `fIfelse`: `Core.ifelse(cond, a, b)`,
* `fIsa + m`: `isa(x, T)` and `fTypeassert + m`: `typeassert(x, T)`, where `T` is the union that the
  bits of `m` name.

What the model leaves out:

* New nodes in the input. `sroa_pass!` only gets compacted IR.
* Mutable structs, `setfield!`, finalizers and `:foreigncall`: see `Mutable.lean`. The uses that
  `sroa_pass!` collects for `sroa_mutables!` are not modelled.
* `:new_opaque_closure`, `KeyValue.get`, `_svec_ref`, `_apply_iterate` and `current_scope`.
* Struct types other than `Pr` and `Tuple{Any,Any}`, and `PartialStruct`. Where Julia makes a
  `PartialStruct` from two different constants of type `Pr`, the model says `Pr`.
* Names of fields.
-/

namespace JuliaLean.Compiler.ssair.IR

/-! ## Types -/

/-- The bits of a type without `Const`. `Any` has one more bit than the union of all others. -/
def Ty.bits : Ty → Nat
  | .bottom => 0
  | .nothing => 1
  | .bool => 2
  | .int => 4
  | .big => 8
  | .tup => 16
  | .str => 32
  | .any => 127
  | .union m => m
  | .intBool => 6
  | .const v => match v.typeof with
    | .nothing => 1 | .bool => 2 | .int => 4 | .big => 8 | _ => 32

def Ty.ofBits (m : Nat) : Ty :=
  if m ≥ 64 then .any else
  match m with
  | 0 => .bottom | 1 => .nothing | 2 => .bool | 4 => .int | 8 => .big | 16 => .tup | 32 => .str
  | m => .union m

/-- `widenconst_split(t)` -/
def Ty.widen : Ty → Ty
  | .const v => v.typeof
  | t => t

/-- `a <: b`, for types without `Const`. -/
def Ty.sub (a b : Ty) : Bool := a.bits &&& b.bits == a.bits

/-- `hasintersect(a, b)` -/
def Ty.meets (a b : Ty) : Bool := a.bits &&& b.bits != 0

/-- `typeintersect(a, b)` -/
def Ty.inter (a b : Ty) : Ty := Ty.ofBits (a.bits &&& b.bits)

/-- `⊑(𝕃ₒ, a, b)` -/
def Ty.le (a b : Ty) : Bool := match a, b with
  | .const v, .const w => v == w
  | a, .const .nothing => a == .nothing || a == .bottom
  | a, .const _ => a == .bottom
  | a, b => a.sub b

/-- `tmerge(𝕃ₒ, a, b)` -/
def Ty.merge (a b : Ty) : Ty :=
  if a.le b then b else if b.le a then a else Ty.ofBits (a.bits ||| b.bits)

/-- `isa(t, Union)` -/
def Ty.isUnion : Ty → Bool
  | .union _ | .intBool => true
  | _ => false

/-- `Const(v) → v` for a `Bool`. -/
def constBool (b : Bool) : Ty := .const (.bool b)

/-- `egal_tfunc(𝕃ₒ, a, b)`

Julia source: Compiler/src/tfuncs.jl:392-404 @ 66a914b83c971861d1ff169732955a965a517586
```julia
@nospecs function egal_tfunc(𝕃::ConstsLattice, x, y)
    if isa(x, Const) && isa(y, Const)
        return Const(x.val === y.val)
    elseif (isa(x, Const) && y === typeof(x.val) && issingletontype(y)) ||
           (isa(y, Const) && x === typeof(y.val) && issingletontype(x))
        return Const(true)
    end
    return egal_tfunc(widenlattice(𝕃), x, y)
end
@nospecs function egal_tfunc(::JLTypeLattice, x, y)
    hasintersect(widenconst_split(x), widenconst_split(y)) || return Const(false)
    return Bool
end
```
-/
def egalTfunc (a b : Ty) : Ty :=
  match a, b with
  | .const v, .const w => constBool (v == w)
  | .const .nothing, .nothing | .nothing, .const .nothing => constBool true
  | a, b => if a.widen.meets b.widen then .bool else constBool false

/-- `isa_tfunc(𝕃ₒ, v, Const(T))`. A type with one bit is concrete, except `Tuple{Any,Any}`. No value
of the model has a type below that, so it is no exception here. -/
def isaTfunc (v t : Ty) : Ty :=
  if v.le t then constBool true
  else match v with
    | .const _ => constBool false
    | v => if v.meets t then .bool else constBool false

/-- `isdefined(v, i)` for a value. -/
def Lit.isdefined (v : Lit) (i : Int) : Bool := match v with
  | .pr .. => i == 1 || i == 2
  | .pr1 _ => i == 1
  | .big _ => 1 ≤ i && i ≤ 64
  | _ => false

/-- `getfield(v, i)` -/
def Lit.getfield (v : Lit) (i : Int) : Option Lit := match v with
  | .pr a b => if i == 1 then some a else if i == 2 then some b else none
  | .pr1 a => if i == 1 then some a else none
  | .big n => if 1 ≤ i && i ≤ 64 then some (.int n) else none
  | _ => none

/-- `isdefined_tfunc(𝕃ₒ, t, Const(i))` -/
def isdefinedTfunc (t : Ty) (i : Int) : Ty :=
  match t with
  | .const v => constBool (Lit.isdefined v i)
  | .any => .bool
  | t =>
    let one := fun (bit : Nat) => match bit with
      | 32 => if i == 1 then constBool true else if i == 2 then .bool else constBool false
      | 16 => constBool (i == 1 || i == 2)
      | 8 => constBool (1 ≤ i && i ≤ 64)
      | _ => constBool false
    ([1, 2, 4, 8, 16, 32].filter fun b => t.bits &&& b != 0).foldl
      (fun r b => Ty.merge r (one b)) .bottom

end JuliaLean.Compiler.ssair.IR

namespace JuliaLean.Compiler.ssair.passes.Immutable

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR
open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair.passes.Mutable (fNew fGetfield fIsdefined argAt)

def fTuple : Int := 20
def fEgal : Int := 21
def fIfelse : Int := 22
def fIsa : Int := 100
def fTypeassert : Int := 200

/-! ## Walks from a use to a definition -/

def isAnySSA : Opnd → Bool
  | .ssa _ | .old _ | .new _ => true
  | _ => false

/-- `already_inserted(compact, OldSSAValue(id))`

Julia source: Compiler/src/ssair/passes.jl:358-360 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function already_inserted(compact::IncrementalCompact, old::OldSSAValue)
    already_inserted_ssa(compact, compact.idx-1)(0, old)
end
```
-/
def inserted (c : Compact) (id : Int) : JM Bool := c.alreadyInserted (c.idx - 1) id

/-- `is_pending(compact, OldSSAValue(id))`

Julia source: Compiler/src/ssair/passes.jl:383-385 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_pending(compact::IncrementalCompact, old::OldSSAValue)
    return old.id > length(compact.ir.stmts) + length(compact.ir.new_nodes)
end
```
-/
def isPending (c : Compact) (id : Int) : Bool := id > c.ir.stmts.size + c.ir.newNodes.size

/-- `is_old(compact, v)`

Julia source: Compiler/src/ssair/passes.jl:692-697 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_old(compact, @nospecialize(old_node_ssa))
    isa(old_node_ssa, OldSSAValue) || return false
    is_pending(compact, old_node_ssa) && return false
    already_inserted(compact, old_node_ssa) && return false
    return true
end
```
-/
def isOld (c : Compact) (v : Opnd) : JM Bool := match v with
  | .old id => if isPending c id then pure false else return !(← inserted c id)
  | _ => pure false

/-- The value `v` that a statement `ssa` uses: `is_old(compact, ssa) && (v = OldSSAValue(v.id))`. -/
def usedBy (c : Compact) (ssa v : Opnd) : JM Opnd := match v with
  | .ssa id => return if ← isOld c ssa then .old id else v
  | _ => pure v

/-- A `WalkerCallback`: `LiftedValue(v)` or `nothing`. -/
abbrev Walker := Stmt → Opnd → Option Opnd

/-- `TrivialWalker` -/
def trivialWalker : Walker := fun _ _ => none

/-- `PiWalker`

Julia source: Compiler/src/ssair/passes.jl:198-204 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct PiWalker <: WalkerCallback end
function (::PiWalker)(@nospecialize(def), @nospecialize(_defssa::AnySSAValue))
    if isa(def, PiNode)
        return LiftedValue(def.val)
    end
    return nothing
end
```
-/
def piWalker : Walker
  | .pi v _, _ => some v
  | _, _ => none

/-- `simple_walk(compact, defssa, walker_callback)`. The call of the callback for a statement that is
an SSA value has no effect for the callbacks here.

Julia source: Compiler/src/ssair/passes.jl:206-245 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function simple_walk(compact::IncrementalCompact, @nospecialize(defssa::AnySSAValue),
                     walker_callback::WalkerCallback=TrivialWalker())
    while true
        if isa(defssa, OldSSAValue)
            if already_inserted(compact, defssa)
                rename = compact.ssa_rename[defssa.id]
                if isa(rename, Refined)
                    rename = rename.val
                end
                if isa(rename, AnySSAValue)
                    defssa = rename
                    continue
                end
                return rename
            end
        end
        def = compact[defssa][:stmt]
        if isa(def, AnySSAValue)
            walker_callback(def, defssa)
            if isa(def, SSAValue)
                is_old(compact, defssa) && (def = OldSSAValue(def.id))
            end
            defssa = def
        elseif isa(def, Union{PhiNode, PhiCNode, GlobalRef, Core.BindingPartition})
            return defssa
        else
            new_def = walker_callback(def, defssa)
            if new_def === nothing
                return defssa
            end
            new_def = new_def.val
            if !isa(new_def, AnySSAValue)
                return new_def
            elseif isa(new_def, SSAValue)
                is_old(compact, defssa) && (new_def = OldSSAValue(new_def.id))
            end
            defssa = new_def
        end
    end
end
```
-/
def simpleWalk (c : Compact) (walker : Walker) : Nat → Opnd → JM Opnd
  | 0, _ => outOfBudget
  | fuel + 1, defssa => do
    if let .old id := defssa then
      if ← inserted c id then
        let rename := (← aget c.ssaRename id).val
        if isAnySSA rename then return ← simpleWalk c walker fuel rename
        else return rename
    let stmt := (← c.get defssa).stmt
    let step := fun (v : Opnd) => do
      if isAnySSA v then simpleWalk c walker fuel (← usedBy c defssa v) else return v
    match stmt with
    | .phi .. | .phic _ => return defssa
    | .val (.ssa id) => step (.ssa id)
    | .val (.old id) => step (.old id)
    | .val (.new id) => step (.new id)
    | stmt => match walker stmt defssa with
      | none => return defssa
      | some v => step v

/-- Enough steps: a walk that does not end in a cycle sees every statement at most twice, once by its
old name. -/
def walkFuel (c : Compact) : Nat :=
  2 * (c.ir.stmts.size + c.ir.newNodes.size + c.newNewNodes.size + c.pendingNodes.size + c.result.size) + 4

def walk (c : Compact) (walker : Walker) (v : Opnd) : JM Opnd := simpleWalk c walker (walkFuel c) v

/-- `simple_walk_constraint(compact, val, typeconstraint)`. The walker narrows its own copy of the
constraint, but the function returns the one that it got.

Julia source: Compiler/src/ssair/passes.jl:247-268 @ 66a914b83c971861d1ff169732955a965a517586
```julia
mutable struct TypeConstrainingWalker <: WalkerCallback
    typeconstraint::Any
    TypeConstrainingWalker(@nospecialize(typeconstraint::Any)) = new(typeconstraint)
end
function (walker_callback::TypeConstrainingWalker)(@nospecialize(def), @nospecialize(_defssa::AnySSAValue))
    if isa(def, PiNode)
        walker_callback.typeconstraint =
            typeintersect(walker_callback.typeconstraint, widenconst(def.typ))
        return LiftedValue(def.val)
    end
    return nothing
end
function simple_walk_constraint(compact::IncrementalCompact, @nospecialize(val::AnySSAValue),
                                @nospecialize(typeconstraint))
    def = simple_walk(compact, val, TypeConstrainingWalker(typeconstraint))
    return Pair{Any, Any}(def, typeconstraint)
end

"""
    walk_to_defs(compact, val, typeconstraint, predecessors)

Starting at `val` walk use-def chains to get all the leaves feeding into this `val`
```
-/
def simpleWalkConstraint (c : Compact) (v : Opnd) (constraint : Ty) : JM (Opnd × Ty) := do
  return (← walk c piWalker v, constraint)

/-- `phi_or_ifelse_predecessors(def, compact)`. An empty slot is one that is not assigned.

Julia source: Compiler/src/ssair/passes.jl:607-611 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function phi_or_ifelse_predecessors(@nospecialize(def), compact::IncrementalCompact)
    isa(def, PhiNode) && return def.values
    is_known_call(def, Core.ifelse, compact) && return def.args[3:4]
    return nothing
end
```
-/
def phiOrIfelse : Stmt → Option (List (Option Opnd))
  | .phi _ values => some values
  | .expr f args => if f == fIfelse then some ((args.drop 1).take 2 |>.map some) else none
  | _ => none

/-- `d[k] = v` for an `IdDict`. -/
def assocSet (d : List (Opnd × α)) (k : Opnd) (v : α) : List (Opnd × α) :=
  if d.any (·.1 == k) then d.map fun e => if e.1 == k then (k, v) else e else d ++ [(k, v)]

/-- The loop of `walk_to_defs`. The worklist has its last entry first. -/
def walkToDefsLoop (c : Compact) : Nat → List (Opnd × Ty) → List (Opnd × Ty) → List Opnd → List Opnd →
    JM (List Opnd × List Opnd)
  | _, [], _, leaves, philikes => pure (leaves, philikes)
  | 0, _, _, _, _ => outOfBudget
  | fuel + 1, (defssa, constraint) :: worklist, visited, leaves, philikes => do
    let visited := assocSet visited defssa constraint
    match phiOrIfelse (← c.get defssa).stmt with
    | none => walkToDefsLoop c fuel worklist visited (leaves ++ [defssa]) philikes
    | some values =>
      -- An `ifelse` always has two values.
      let philikes := philikes ++ [defssa]
      let vals ← (values.filterMap id).filterMapM fun v => do
        let v ← usedBy c defssa v
        return if (← c.argextype v).widen.meets constraint then some v else none
      let (worklist, leaves) ← vals.foldlM (init := (worklist, leaves)) fun (worklist, leaves) v => do
        if isAnySSA v then
          let (d, constraint) ← simpleWalkConstraint c v constraint
          if isAnySSA d then
            match visited.lookup d with
            | none => return ((d, constraint) :: worklist, leaves)
            | some old =>
              if constraint.sub old then return (worklist, leaves)
              else return ((d, constraint.merge old) :: worklist, leaves)
          else return (worklist, leaves ++ [d])
        else return (worklist, leaves ++ [v])
      walkToDefsLoop c fuel worklist visited leaves philikes

/-- `walk_to_defs(compact, defssa, typeconstraint, phi_or_ifelse_predecessors, 𝕃ₒ)`. Returns the leaves
and the visited φ-nodes and `ifelse`s. The check `def === val` can not be true here, because a value
that is no SSA value is never a φ-node.

Julia source: Compiler/src/ssair/passes.jl:274-346 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function walk_to_defs(compact::IncrementalCompact, @nospecialize(defssa), @nospecialize(typeconstraint), predecessors::Pre, 𝕃ₒ::AbstractLattice) where {Pre}
    visited_philikes = AnySSAValue[]
    isa(defssa, AnySSAValue) || return Any[defssa], visited_philikes
    def = compact[defssa][:stmt]
    if predecessors(def, compact) === nothing
        return Any[defssa], visited_philikes
    end
    visited_constraints = IdDict{AnySSAValue, Any}()
    worklist_defs = AnySSAValue[]
    worklist_constraints = Any[]
    leaves = Any[]
    push!(worklist_defs, defssa)
    push!(worklist_constraints, typeconstraint)
    while !isempty(worklist_defs)
        defssa = pop!(worklist_defs)
        typeconstraint = pop!(worklist_constraints)
        visited_constraints[defssa] = typeconstraint
        def = compact[defssa][:stmt]
        values = predecessors(def, compact)
        if values !== nothing
            if isa(def, PhiNode) || length(values) > 1
                push!(visited_philikes, defssa)
            end
            possible_predecessors = Int[]

            for n in 1:length(values)
                isassigned(values, n) || continue
                val = values[n]
                if is_old(compact, defssa) && isa(val, SSAValue)
                    val = OldSSAValue(val.id)
                end
                edge_typ = argextype_widened(val, compact)
                hasintersect(edge_typ, typeconstraint) || continue
                push!(possible_predecessors, n)
            end
            for n in possible_predecessors
                val = values[n]
                if is_old(compact, defssa) && isa(val, SSAValue)
                    val = OldSSAValue(val.id)
                end
                if isa(val, AnySSAValue)
                    new_def, new_constraint = simple_walk_constraint(compact, val, typeconstraint)
                    if isa(new_def, AnySSAValue)
                        if !haskey(visited_constraints, new_def)
                            push!(worklist_defs, new_def)
                            push!(worklist_constraints, new_constraint)
                        elseif !(new_constraint <: visited_constraints[new_def])
                            # We have reached the same definition via a different
                            # path, with a different type constraint. We may have
                            # to redo some work here with the wider typeconstraint
                            push!(worklist_defs, new_def)
                            push!(worklist_constraints, tmerge(𝕃ₒ, new_constraint, visited_constraints[new_def]))
                        end
                        continue
                    end
                    val = new_def
                end
                if def === val
                    # This shouldn't really ever happen, but
                    # patterns like this can occur in dead code,
                    # so bail out.
                    break
                else
                    push!(leaves, val)
                end
                continue
            end
        else
            push!(leaves, defssa)
        end
    end
    return leaves, visited_philikes
end
```
-/
def walkToDefs (c : Compact) (defssa : Opnd) (constraint : Ty) : JM (List Opnd × List Opnd) := do
  if !isAnySSA defssa then return ([defssa], [])
  if (phiOrIfelse (← c.get defssa).stmt).isNone then return ([defssa], [])
  -- A value can be on the worklist once for each use of it.
  let n := walkFuel c
  walkToDefsLoop c (n * n) [(defssa, constraint)] [] [] []

/-- `collect_leaves(compact, val, typeconstraint, 𝕃ₒ, phi_or_ifelse_predecessors)`

Julia source: Compiler/src/ssair/passes.jl:185-191 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function collect_leaves(compact::IncrementalCompact, @nospecialize(val), @nospecialize(typeconstraint), 𝕃ₒ::AbstractLattice,
                        predecessors::Pre = ((@nospecialize(def), _compact::IncrementalCompact) -> isa(def, PhiNode) ? def.values : nothing)) where {Pre}
    if isa(val, Union{OldSSAValue, SSAValue})
        val, typeconstraint = simple_walk_constraint(compact, val, typeconstraint)
    end
    return walk_to_defs(compact, val, typeconstraint, predecessors, 𝕃ₒ)
end
```
-/
def collectLeaves (c : Compact) (v : Opnd) (constraint : Ty) : JM (List Opnd × List Opnd) := do
  let (v, constraint) ← match v with
    | .old _ | .ssa _ => simpleWalkConstraint c v constraint
    | _ => pure (v, constraint)
  walkToDefs c v constraint

/-- `walk_to_def(compact, leaf)`. The statement is `none` if the leaf turns out to be no SSA value.

Julia source: Compiler/src/ssair/passes.jl:523-543 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function walk_to_def(compact::IncrementalCompact, @nospecialize(leaf))
    if isa(leaf, OldSSAValue) && already_inserted(compact, leaf)
        leaf = compact.ssa_rename[leaf.id]
        if isa(leaf, Refined)
            leaf = leaf.val
        end
        if isa(leaf, AnySSAValue)
            leaf = simple_walk(compact, leaf)
        end
        if isa(leaf, AnySSAValue)
            def = compact[leaf][:stmt]
        else
            def = leaf
        end
    elseif isa(leaf, AnySSAValue)
        def = compact[leaf][:stmt]
    else
        def = leaf
    end
    return Pair{Any, Any}(def, leaf)
end
```
-/
def walkToDef (c : Compact) (leaf : Opnd) : JM (Option Stmt × Opnd) := do
  let leaf ← match leaf with
    | .old id =>
      if ← inserted c id then
        let v := (← aget c.ssaRename id).val
        if isAnySSA v then walk c trivialWalker v else pure v
      else pure leaf
    | _ => pure leaf
  if isAnySSA leaf then return (some (← c.get leaf).stmt, leaf) else return (none, leaf)

/-! ## The fields of the leaves -/

/-- `LiftedLeaves` or `LiftedDefs`. The value `none` is Julia's `nothing`: the field is not defined.
A `LiftedDefs` has the values `true` and `false`. -/
structure Lifted where
  leaves : List (Opnd × Option Opnd)
  isDefs : Bool := false
  deriving Repr, Inhabited

/-- The value that `lift_arg!` puts into `lifted_leaves`.

Julia source: Compiler/src/ssair/passes.jl:501-521 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function lift_arg!(
    compact::IncrementalCompact, @nospecialize(leaf), @nospecialize(cache_key),
    stmt::Expr, argidx::Int, lifted_leaves::LiftedLeaves)
    lifted = stmt.args[argidx]
    if is_old(compact, leaf) && isa(lifted, SSAValue)
        lifted = OldSSAValue(lifted.id)
        if already_inserted(compact, lifted)
            new_lifted = compact.ssa_rename[lifted.id]
            if isa(new_lifted, Refined)
                new_lifted = new_lifted.val
            end
            # Special case: If lifted happens to be the statement we're currently processing,
            # leave it as old SSAValue in case we decide to handle this in the renamer
            if !isa(new_lifted, SSAValue) || new_lifted != SSAValue(compact.result_idx-1)
                lifted = new_lifted
            end
        end
    end
    lifted_leaves[cache_key] = LiftedValue(lifted)
    return nothing
end
```
-/
def liftArg (c : Compact) (leaf lifted : Opnd) : JM Opnd := do
  match lifted with
  | .ssa id =>
    if !(← isOld c leaf) then return lifted
    if ← inserted c id then
      let new := (← aget c.ssaRename id).val
      if new != .ssa (c.resultIdx - 1) then return new
    return .old id
  | _ => return lifted

/-- `lift_leaves(compact, field, leaves, 𝕃ₒ)`. Returns the lifted leaves and `maybe_undef`.

Julia source: Compiler/src/ssair/passes.jl:405-499 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# try to compute lifted values that can replace `getfield(x, field)` call
# where `x` is an immutable struct that are defined at any of `leaves`
function lift_leaves(compact::IncrementalCompact, field::Int,
                     leaves::Vector{Any}, 𝕃ₒ::AbstractLattice)
    # For every leaf, the lifted value
    lifted_leaves = LiftedLeaves()
    maybe_undef = false
    for i = 1:length(leaves)
        leaf = leaves[i]
        cache_key = leaf
        if isa(leaf, AnySSAValue)
            (def, leaf) = walk_to_def(compact, leaf)
            if is_known_call(def, tuple, compact) && 1 ≤ field < length(def.args)
                lift_arg!(compact, leaf, cache_key, def, 1+field, lifted_leaves)
                continue
            elseif isexpr(def, :new)
                typ = unwrap_unionall(widenconst_split(types(compact)[leaf]))
                (isa(typ, DataType) && !isabstracttype(typ)) || return nothing
                if ismutabletype(typ)
                    isconst(typ, field) || return nothing
                end
                if length(def.args) < 1+field
                    if field > fieldcount(typ)
                        return nothing
                    end
                    ftyp = fieldtype(typ, field)
                    if !isbitstype(ftyp)
                        # On this branch, this will be a guaranteed UndefRefError.
                        # We use the regular undef mechanic to lift this to a boolean slot
                        maybe_undef = true
                        lifted_leaves[cache_key] = nothing
                        continue
                    end
                    return nothing
                end
                lift_arg!(compact, leaf, cache_key, def, 1+field, lifted_leaves)
                continue
            # NOTE we can enable this, but most `:splatnew` expressions are transformed into
            #      `:new` expressions by the inliner
            # elseif isexpr(def, :splatnew) && length(def.args) == 2 && isa(def.args[2], AnySSAValue)
            #     tplssa = def.args[2]::AnySSAValue
            #     tplexpr = compact[tplssa][:stmt]
            #     if is_known_call(tplexpr, tuple, compact) && 1 ≤ field < length(tplexpr.args)
            #         lift_arg!(compact, tplssa, cache_key, tplexpr, 1+field, lifted_leaves)
            #         continue
            #     end
            #     return nothing
            elseif is_getfield_captures(def, compact, 𝕃ₒ)
                # Walk to new_opaque_closure
                ocleaf = def.args[2]
                if isa(ocleaf, AnySSAValue)
                    ocleaf = simple_walk(compact, ocleaf)
                end
                ocdef, _ = walk_to_def(compact, ocleaf)
                if isexpr(ocdef, :new_opaque_closure) && isa(field, Int) && 1 ≤ field ≤ length(ocdef.args)-5
                    lift_arg!(compact, leaf, cache_key, ocdef, 5+field, lifted_leaves)
                    continue
                end
                return nothing
            else
                typ = argextype(leaf, compact)
                if !isa(typ, Const)
                    # TODO: (disabled since #27126)
                    # If the leaf is an old ssa value, insert a getfield here
                    # We will revisit this getfield later when compaction gets
                    # to the appropriate point.
                    # N.B.: This can be a bit dangerous because it can lead to
                    # infinite loops if we accidentally insert a node just ahead
                    # of where we are
                    return nothing
                end
                leaf = typ.val
                # Fall through to below
            end
        elseif isa(leaf, QuoteNode)
            leaf = leaf.value
        elseif isa(leaf, GlobalRef) || isa(leaf, Core.BindingPartition)
            typ = argextype(leaf, compact)
            if isa(typ, Const)
                leaf = typ.val
            else
                return nothing
            end
        elseif isa(leaf, Argument) || isa(leaf, Expr)
            return nothing
        end
        ismutable(leaf) && return nothing
        is_relocatable_ptr_field(Const(leaf), Const(field)) && return nothing
        isdefined(leaf, field) || return nothing
        val = getfield(leaf, field)
        is_inlineable_constant(val) || return nothing
        lifted_leaves[cache_key] = LiftedValue(quoted(val))
    end
    return lifted_leaves, maybe_undef
end
```
-/
def liftLeaves (c : Compact) (field : Int) (leaves : List Opnd) :
    JM (Option (List (Opnd × Option Opnd) × Bool)) := do
  let fromLit := fun (acc : List (Opnd × Option Opnd) × Bool) (key : Opnd) (v : Lit) =>
    match Lit.getfield v field with
    | some x => if x.inlineable then some (assocSet acc.1 key (some (.lit x)), acc.2) else none
    | none => none
  leaves.foldlM (init := some ([], false)) fun acc? key => do
    let some acc := acc? | return none
    match key with
    | .arg _ => return none
    | .lit v => return fromLit acc key v
    | _ =>
      let (stmt, leaf) ← walkToDef c key
      let other := do
        match ← c.argextype leaf with
        | .const v => return fromLit acc key v
        | _ => return none
      match stmt with
      | some (.expr f args) =>
        if f == fTuple && 1 ≤ field && field ≤ args.length then
          return some (assocSet acc.1 key (some (← liftArg c leaf (← argAt args field))), acc.2)
        else if f == fNew then
          if (← c.argextype leaf).widen != .str then throw "unmodelled"
          if args.length < field then
            if field > 2 then return none
            return some (assocSet acc.1 key none, true)
          return some (assocSet acc.1 key (some (← liftArg c leaf (← argAt args field))), acc.2)
        else other
      | _ => other

/-! ## Lifting through φ-nodes -/

/-- `struct LiftedPhilike`, without the node. It is the statement of `ssa`.

Julia source: Compiler/src/ssair/passes.jl:652-658 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# An intermediate data structure used for lifting expressions through a
# "phi-like" instruction (either a PhiNode or a call to Core.ifelse)
struct LiftedPhilike
    ssa::AnySSAValue
    node::Union{PhiNode,IfElseCall}
    need_argupdate::Bool
end
```
-/
structure LiftedPhilike where
  ssa : Opnd
  needArgupdate : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `struct PhiNest`. The `reverse_mapping` is `reverseIndex visited`.

Julia source: Compiler/src/ssair/passes.jl:699-705 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct PhiNest{C<:WalkerCallback}
    visited_philikes::Vector{AnySSAValue}
    lifted_philikes::Vector{LiftedPhilike}
    lifted_leaves::Union{LiftedLeaves, LiftedDefs}
    reverse_mapping::IdDict{AnySSAValue, Int}
    walker_callback::C
end
```
-/
structure PhiNest where
  visited : List Opnd
  philikes : List LiftedPhilike
  lifted : Lifted
  walker : Walker

/-- `reverse_mapping[v]`. `walk_to_defs` can list a φ-node more than once: a statement that uses it
twice puts it on the worklist twice. The last place counts. -/
def reverseIndex (visited : List Opnd) (v : Opnd) : Option Int :=
  (visited.foldl (fun (i, r) x => (i + 1, if x == v then some i else r)) ((1 : Int), none)).2

/-- What `lifted_value` returns: `SKIP_TOKEN`, `UNDEF_TOKEN` or a value. -/
inductive Token where
  | skip
  | undef
  | val (v : Opnd)
  deriving Repr, DecidableEq, Inhabited

/-- `LiftedLeaveWalker(lifted_leaves, reverse_mapping, inner_walker_callback)`

Julia source: Compiler/src/ssair/passes.jl:769-786 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct LiftedLeaveWalker{C<:WalkerCallback} <: WalkerCallback
    lifted_leaves::Union{LiftedLeaves, LiftedDefs}
    reverse_mapping::IdDict{AnySSAValue, Int}
    inner_walker_callback::C
    function LiftedLeaveWalker(@nospecialize(lifted_leaves::Union{LiftedLeaves, LiftedDefs}),
                               @nospecialize(reverse_mapping::IdDict{AnySSAValue, Int}),
                               inner_walker_callback::C) where C<:WalkerCallback
        return new{C}(lifted_leaves, reverse_mapping, inner_walker_callback)
    end
end
function (walker_callback::LiftedLeaveWalker)(@nospecialize(def), @nospecialize(defssa::AnySSAValue))
    (; lifted_leaves, reverse_mapping, inner_walker_callback) = walker_callback
    if defssa in keys(lifted_leaves) || defssa in keys(reverse_mapping)
        return nothing
    end
    isa(def, PiNode) && return LiftedValue(def.val)
    return inner_walker_callback(def, defssa)
end
```
-/
def liftedLeaveWalker (lifted : Lifted) (visited : List Opnd) (inner : Walker) : Walker :=
  fun stmt defssa =>
    if lifted.leaves.any (·.1 == defssa) || visited.contains defssa then none
    else match stmt with
      | .pi v _ => some v
      | stmt => inner stmt defssa

/-- `lifted_value(compact, old_node_ssa, old_value, lifted_philikes, lifted_leaves, reverse_mapping,
walker_callback)`

Julia source: Compiler/src/ssair/passes.jl:662-690 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function lifted_value(compact::IncrementalCompact, @nospecialize(old_node_ssa::AnySSAValue),
                      @nospecialize(old_value), lifted_philikes::Vector{LiftedPhilike},
                      lifted_leaves::Union{LiftedLeaves, LiftedDefs},
                      reverse_mapping::IdDict{AnySSAValue, Int},
                      walker_callback::WalkerCallback)
    val = old_value
    if is_old(compact, old_node_ssa) && isa(val, SSAValue)
        val = OldSSAValue(val.id)
    end
    if isa(val, AnySSAValue)
        val = simple_walk(compact, val, LiftedLeaveWalker(lifted_leaves, reverse_mapping, walker_callback))
    end
    if val in keys(lifted_leaves)
        lifted_val = lifted_leaves[val]
        if isa(lifted_leaves, LiftedDefs)
            return lifted_val
        end
        lifted_val === nothing && return UNDEF_TOKEN
        val = lifted_val.val
        if isa(val, AnySSAValue)
            val = simple_walk(compact, val, PiWalker())
        end
        return val
    elseif isa(val, AnySSAValue) && val in keys(reverse_mapping)
        return lifted_philikes[reverse_mapping[val]].ssa
    else
        return SKIP_TOKEN # Probably ignored by path condition, skip this
    end
end
```
-/
def liftedValue (c : Compact) (nest : PhiNest) (oldNode oldValue : Opnd) : JM Token := do
  let v ← usedBy c oldNode oldValue
  let v ← if isAnySSA v then
      walk c (liftedLeaveWalker nest.lifted nest.visited nest.walker) v
    else pure v
  match nest.lifted.leaves.lookup v with
  | some none => return .undef
  | some (some x) =>
    if !nest.lifted.isDefs && isAnySSA x then return .val (← walk c piWalker x)
    else return .val x
  | none =>
    if isAnySSA v then
      if let some i := reverseIndex nest.visited v then
        return .val (← aget nest.philikes.toArray i).ssa
    return .skip

/-- Changes the statement of a new node in place, without the use counts. -/
def mutateNode (ssa : Opnd) (s : Stmt) : CM Unit := do
  let c ← get
  match ssa with
  | .new id =>
    let n ← aget c.newNewNodes (-id)
    set { c with newNewNodes := ← aset c.newNewNodes (-id) { n with inst := { n.inst with stmt := s } } }
  | .old id =>
    let k := id - c.ir.stmts.size - c.ir.newNodes.size
    let n ← aget c.pendingNodes k
    set { c with pendingNodes := ← aset c.pendingNodes k { n with inst := { n.inst with stmt := s } } }
  | _ => throw "unmodelled"

/-- `finish_phi_nest!(compact, nest)`. If one value of an `ifelse` is left out and the other
one is left out or undefined, Julia stores a token as the statement.

Julia source: Compiler/src/ssair/passes.jl:707-767 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function finish_phi_nest!(compact::IncrementalCompact, nest::PhiNest)
    (;visited_philikes, lifted_philikes, lifted_leaves, reverse_mapping, walker_callback) = nest
    nphilikes = length(lifted_philikes)
    # Fix up arguments
    for i = 1:nphilikes
        (old_node_ssa, lf) = visited_philikes[i], lifted_philikes[i]
        lf.need_argupdate || continue
        should_count = !isa(lf.ssa, OldSSAValue) || already_inserted(compact, lf.ssa)

        lfnode = lf.node
        if isa(lfnode, PhiNode)
            old_node = compact[old_node_ssa][:stmt]::PhiNode
            new_node = lfnode
            for i = 1:length(old_node.values)
                isassigned(old_node.values, i) || continue
                val = lifted_value(compact, old_node_ssa, old_node.values[i],
                                   lifted_philikes, lifted_leaves, reverse_mapping, walker_callback)
                val !== SKIP_TOKEN && push!(new_node.edges, old_node.edges[i])
                if val === UNDEF_TOKEN
                    resize!(new_node.values, length(new_node.values)+1)
                elseif val !== SKIP_TOKEN
                    should_count && _count_added_node!(compact, val)
                    push!(new_node.values, val)
                end
            end
        elseif isa(lfnode, IfElseCall)
            old_node = compact[old_node_ssa][:stmt]::Expr
            then_result, else_result = old_node.args[3], old_node.args[4]

            then_result = lifted_value(compact, old_node_ssa, then_result,
                                       lifted_philikes, lifted_leaves, reverse_mapping, walker_callback)
            else_result = lifted_value(compact, old_node_ssa, else_result,
                                       lifted_philikes, lifted_leaves, reverse_mapping, walker_callback)

            # In cases where the Core.ifelse condition is statically-known, e.g., thanks
            # to a PiNode from a guarding conditional, replace with the remaining branch.
            if then_result === SKIP_TOKEN || else_result === SKIP_TOKEN
                only_result = (then_result === SKIP_TOKEN) ? else_result : then_result

                # Replace Core.ifelse(%cond, %a, %b) with %a
                compact[lf.ssa] = only_result

                # Note: Core.ifelse(%cond, %a, %b) has observable effects (!nothrow), but since
                # we have not deleted the preceding statement that this was derived from, this
                # replacement is safe, i.e. it will not affect the effects observed.
                continue
            end

            @assert then_result !== SKIP_TOKEN && then_result !== UNDEF_TOKEN
            @assert else_result !== SKIP_TOKEN && else_result !== UNDEF_TOKEN

            if should_count
                _count_added_node!(compact, then_result)
                _count_added_node!(compact, else_result)
            end

            push!(lfnode.call.args, then_result)
            push!(lfnode.call.args, else_result)
        end
    end
end
```
-/
def finishPhiNest (nest : PhiNest) : CM Unit := do
  (nest.visited.zip nest.philikes).forM fun (oldSSA, lf) => do
    if !lf.needArgupdate then return
    let shouldCount ← match lf.ssa with
      | .old id => inserted (← get) id
      | _ => pure true
    let count := fun (v : Opnd) => do if shouldCount then let _ ← countAddedVal v
    match (← (← get).get oldSSA).stmt with
    | .phi edges values =>
      let new ← (edges.zip values).filterMapM fun (e, v?) => do
        let some v := v? | return none
        match ← liftedValue (← get) nest oldSSA v with
        | .skip => return none
        | .undef => return some (e, none)
        | .val v => count v; return some (e, some v)
      mutateNode lf.ssa (.phi (new.map (·.1)) (new.map (·.2)))
    | .expr _ args =>
      let a ← liftedValue (← get) nest oldSSA (← argAt args 2)
      let b ← liftedValue (← get) nest oldSSA (← argAt args 3)
      if a == .skip || b == .skip then
        let v := match if a == .skip then b else a with
          | .val v => v
          | .undef => .lit (.token true)
          | .skip => .lit (.token false)
        match lf.ssa with
        | .old id => setOld id (.val v)
        | ssa => setSSA ssa (.val v)
      else
        let .val a := a | throw "julia:AssertionError"
        let .val b := b | throw "julia:AssertionError"
        count a
        count b
        let .expr f args := (← (← get).get lf.ssa).stmt | throw "unmodelled"
        mutateNode lf.ssa (.expr f (args ++ [a, b]))
    | _ => throw "julia:TypeError"

/-- `lifting_cache`: the key is the old φ-node, the field and `stmt_val`. -/
abbrev LiftingCache := List ((Opnd × Int × Opnd) × Opnd)

/-- `resolve_lifted_stmt_val(stmt_val, lifted_leaves, reverse_mapping, lifted_philikes)`

Julia source: Compiler/src/ssair/passes.jl:908-926 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function resolve_lifted_stmt_val(@nospecialize(stmt_val), lifted_leaves::LiftedLeaves,
                                 reverse_mapping::IdDict{AnySSAValue, Int},
                                 lifted_philikes::Vector{LiftedPhilike})
    if haskey(lifted_leaves, stmt_val)
        return lifted_leaves[stmt_val]
    elseif isa(stmt_val, AnySSAValue) && haskey(reverse_mapping, stmt_val)
        return LiftedValue(lifted_philikes[reverse_mapping[stmt_val]].ssa)
    end
    error("failed to resolve lifted statement value")
end
function resolve_lifted_stmt_val(@nospecialize(stmt_val), lifted_defs::LiftedDefs,
                                 reverse_mapping::IdDict{AnySSAValue, Int},
                                 lifted_philikes::Vector{LiftedPhilike})
    @assert !haskey(lifted_defs, stmt_val) "definition lifting should only resolve through a lifted phi-like value"
    if isa(stmt_val, AnySSAValue) && haskey(reverse_mapping, stmt_val)
        return LiftedValue(lifted_philikes[reverse_mapping[stmt_val]].ssa)
    end
    error("failed to resolve lifted definition value")
end
```
-/
def resolveStmtVal (v : Opnd) (nest : PhiNest) : JM (Option Opnd) := do
  match nest.lifted.leaves.lookup v with
  | some x => if nest.lifted.isDefs then throw "julia:AssertionError" else return x
  | none =>
    if isAnySSA v then
      if let some i := reverseIndex nest.visited v then
        return some (← aget nest.philikes.toArray i).ssa
    throw "julia:ErrorException"

/-- `perform_lifting!(compact, visited_philikes, cache_key, lifting_cache, result_t, lifted_leaves,
stmt_val, lazydomtree, walker_callback)`. Without a domtree, `domtree` is `none`. Without a cache,
`cache` is `none`. Returns the lifted value and the cache too.

Julia source: Compiler/src/ssair/passes.jl:788-906 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function perform_lifting!(compact::IncrementalCompact,
        visited_philikes::Vector{AnySSAValue}, @nospecialize(cache_key),
        lifting_cache::Union{IdDict{Pair{AnySSAValue,Pair{Any,Any}}, AnySSAValue}, Nothing},
        @nospecialize(result_t), lifted_leaves::Union{LiftedLeaves, LiftedDefs}, @nospecialize(stmt_val),
        lazydomtree::Union{LazyDomtree,Nothing}, walker_callback::WalkerCallback = TrivialWalker())
    reverse_mapping = IdDict{AnySSAValue, Int}()
    for id in 1:length(visited_philikes)
        reverse_mapping[visited_philikes[id]] = id
    end
    @assert !isempty(lifted_leaves) "perform_lifting! requires at least one lifted leaf"

    # Check if all the lifted leaves are the same
    local the_leaf
    all_same = true
    for (_, val) in lifted_leaves
        if !@isdefined(the_leaf)
            the_leaf = val
            continue
        end
        if val !== the_leaf
            all_same = false
        end
    end

    @assert @isdefined(the_leaf)
    if all_same && isa(the_leaf, LiftedValue)
        dominates_all = true
        the_leaf_val = the_leaf.val
        if isa(the_leaf_val, AnySSAValue)
            if lazydomtree === nothing
                # Must conservatively assume this
                dominates_all = false
            else
                # This code guards against the possibility of accidentally forwarding a value from a
                # previous iteration. Consider for example:
                #
                # %p = phi(%arg, %t)
                # %b = <...>
                # %c = getfield(%p, 1)
                # %t = tuple(%b)
                #
                # It would be incorrect to replace `%c` by `%b`, because that would read the value of
                # `%b` in the *current* iteration, while the value of `%b` that comes in via `%p` is
                # that of the previous iteration.
                domtree = get!(lazydomtree)
                for item in visited_philikes
                    if !dominates_ssa(compact, domtree, the_leaf_val, item)
                        dominates_all = false
                        break
                    end
                end
            end
        end
        if dominates_all
            if isa(the_leaf_val, OldSSAValue)
                the_leaf = LiftedValue(simple_walk(compact, the_leaf_val))
            end
            return Pair{Union{LiftedValue,Nothing}, PhiNest}(the_leaf, PhiNest(visited_philikes, Vector{LiftedPhilike}(undef, 0), lifted_leaves, reverse_mapping, walker_callback))
        end
    end

    # Insert PhiNodes
    nphilikes = length(visited_philikes)
    lifted_philikes = Vector{LiftedPhilike}(undef, nphilikes)
    # The cache key includes stmt_val to distinguish liftings through the same phi
    # node with different type constraints (e.g. direct access vs through a PiNode).
    # stmt_val has not been walked yet at this point, so it reflects the original
    # getfield argument and thus the type constraint used by collect_leaves.
    local cache_key_with_val = nothing
    if lifting_cache !== nothing
        cache_key_with_val = Pair{Any,Any}(cache_key, stmt_val)
    end
    for i = 1:nphilikes
        old_ssa = visited_philikes[i]
        old_inst = compact[old_ssa]
        old_node = old_inst[:stmt]::Union{PhiNode,Expr}
        if lifting_cache !== nothing && cache_key_with_val !== nothing
            ckey = Pair{AnySSAValue,Pair{Any,Any}}(old_ssa, cache_key_with_val)
            if ckey in keys(lifting_cache)
                ssa = lifting_cache[ckey]
                if isa(old_node, PhiNode)
                    lifted_philikes[i] = LiftedPhilike(ssa, old_node, false)
                else
                    lifted_philikes[i] = LiftedPhilike(ssa, IfElseCall(old_node), false)
                end
                continue
            end
        end
        if isa(old_node, PhiNode)
            new_node = PhiNode()
            ssa = insert_node!(compact, old_ssa, removable_if_unused(NewInstruction(new_node, result_t)))
            lifted_philikes[i] = LiftedPhilike(ssa, new_node, true)
        else
            @assert is_known_call(old_node, Core.ifelse, compact)
            ifelse_func, condition = old_node.args
            if is_old(compact, old_ssa) && isa(condition, SSAValue)
                condition = OldSSAValue(condition.id)
            end

            new_node = Expr(:call, ifelse_func, condition) # Renamed then_result, else_result added below
            new_inst = NewInstruction(new_node, result_t, NoCallInfo(), old_inst[:line], old_inst[:flag])

            ssa = insert_node!(compact, old_ssa, new_inst, #= attach_after =# true)
            lifted_philikes[i] = LiftedPhilike(ssa, IfElseCall(new_node), true)
        end
        if lifting_cache !== nothing && cache_key_with_val !== nothing
            ckey = Pair{AnySSAValue,Pair{Any,Any}}(old_ssa, cache_key_with_val)
            lifting_cache[ckey] = ssa
        end
    end

    # Fixup the stmt itself
    if isa(stmt_val, Union{SSAValue, OldSSAValue})
        stmt_val = simple_walk(compact, stmt_val, LiftedLeaveWalker(lifted_leaves, reverse_mapping, walker_callback))
    end
    stmt_val = resolve_lifted_stmt_val(stmt_val, lifted_leaves, reverse_mapping, lifted_philikes)

    return Pair{Union{LiftedValue,Nothing}, PhiNest}(stmt_val, PhiNest(visited_philikes, lifted_philikes, lifted_leaves, reverse_mapping, walker_callback))
end
```
-/
def performLifting (visited : List Opnd) (key : Int) (cache : Option LiftingCache) (resultT : Ty)
    (lifted : Lifted) (stmtVal : Opnd) (domtree : Option GenericDomTree)
    (walker : Walker := trivialWalker) : CM (Option Opnd × PhiNest × Option LiftingCache) := do
  jassert !lifted.leaves.isEmpty
  let vals := lifted.leaves.map (·.2)
  let theLeaf := vals.head?.join
  if let some leaf := theLeaf then
    if !lifted.isDefs && vals.all (· == some leaf) then
      let c ← get
      let dominatesAll ← if !isAnySSA leaf then pure true else match domtree with
        | none => pure false
        | some dt => visited.allM fun item => c.dominatesSSA dt leaf item
      if dominatesAll then
        let leaf ← match leaf with
          | .old _ => walk c trivialWalker leaf
          | _ => pure leaf
        return (some leaf, ⟨visited, [], lifted, walker⟩, cache)
  let (philikes, cache) ← visited.foldlM (init := (([] : List LiftedPhilike), cache))
    fun (philikes, cache) oldSSA => do
      let old ← (← get).get oldSSA
      let ckey := (oldSSA, key, stmtVal)
      if let some ssa := cache.bind (·.lookup ckey) then
        return (philikes ++ [⟨ssa, false⟩], cache)
      let ssa ← match old.stmt with
        | .phi .. =>
          insertNode oldSSA { stmt := .phi [] [], ty := resultT, flag := IR_FLAGS_REMOVABLE }
        | .expr f args => do
          jassert (f == fIfelse)
          let cond ← usedBy (← get) oldSSA (← argAt args 1)
          insertNode oldSSA
            { stmt := .expr fIfelse [cond], ty := resultT, line := some old.line, flag := old.flag } true
        | _ => throw "julia:TypeError"
      return (philikes ++ [⟨ssa, true⟩], cache.map ((ckey, ssa) :: ·))
  let nest : PhiNest := ⟨visited, philikes, lifted, walker⟩
  let v ← match stmtVal with
    | .ssa _ | .old _ => walk (← get) (liftedLeaveWalker lifted visited walker) stmtVal
    | v => pure v
  return (← resolveStmtVal v nest, nest, cache)

/-! ## Comparisons -/

/-- `lift_comparison_leaves!(tfunc, compact, val, cmp, idx, 𝕃ₒ)`. `tfunc` gets the type of a leaf.
With `finishFirst`, `finish_phi_nest!` runs before `compact[idx]` changes. This is not what the pin
does.

Julia source: Compiler/src/ssair/passes.jl:613-646 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function lift_comparison_leaves!(@specialize(tfunc),
    compact::IncrementalCompact, @nospecialize(val), @nospecialize(cmp),
    idx::Int, 𝕃ₒ::AbstractLattice)
    typeconstraint = argextype_widened(val, compact)
    if isa(val, Union{OldSSAValue, SSAValue})
        val, typeconstraint = simple_walk_constraint(compact, val, typeconstraint)
    end
    isa(typeconstraint, Union) || return # bail out if there won't be a good chance for lifting

    leaves, visited_philikes = collect_leaves(compact, val, typeconstraint, 𝕃ₒ, phi_or_ifelse_predecessors)
    length(leaves) ≤ 1 && return # bail out if we don't have multiple leaves

    # check if we can evaluate the comparison for each one of the leaves
    lifted_leaves = nothing
    for i = 1:length(leaves)
        leaf = leaves[i]
        result = tfunc(𝕃ₒ, argextype(leaf, compact), cmp)
        if isa(result, Const)
            if lifted_leaves === nothing
                lifted_leaves = LiftedLeaves()
            end
            lifted_leaves[leaf] = LiftedValue(result.val)
        else
            return # TODO In some cases it might be profitable to hoist the comparison here
        end
    end

    (lifted_val, nest) = perform_lifting!(compact,
        visited_philikes, cmp, nothing, Bool, lifted_leaves::LiftedLeaves, val, nothing)

    compact[idx] = (lifted_val::LiftedValue).val

    finish_phi_nest!(compact, nest)
end
```
-/
def liftComparisonLeaves (finishFirst : Bool) (tfunc : Ty → Ty) (v : Opnd) (idx : Int) : CM Unit := do
  let c ← get
  let constraint := (← c.argextype v).widen
  let (v, constraint) ← match v with
    | .old _ | .ssa _ => simpleWalkConstraint c v constraint
    | _ => pure (v, constraint)
  if !constraint.isUnion then return
  let (leaves, visited) ← collectLeaves c v constraint
  if leaves.length ≤ 1 then return
  let lifted? ← leaves.foldlM (init := some []) fun acc? leaf => do
    let some acc := acc? | return none
    match tfunc (← c.argextype leaf) with
    | .const r => return some (assocSet acc leaf (some (.lit r)))
    | _ => return none
  let some lifted := lifted? | return
  let (v, nest, _) ← performLifting visited 0 none .bool ⟨lifted, false⟩ v none
  let some v := v | throw "julia:TypeError"
  if finishFirst then finishPhiNest nest
  setIdx idx (.val v)
  if !finishFirst then finishPhiNest nest

/-- `lift_comparison!(===, compact, idx, stmt, 𝕃ₒ)`

Julia source: Compiler/src/ssair/passes.jl:560-585 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function lift_comparison!(::typeof(===), compact::IncrementalCompact,
    idx::Int, stmt::Expr, 𝕃ₒ::AbstractLattice)
    args = stmt.args
    length(args) == 3 || return
    lhs, rhs = args[2], args[3]
    vl = argextype(lhs, compact)
    vr = argextype(rhs, compact)
    result = egal_tfunc(𝕃ₒ, vl, vr)
    if isa(result, Const)
        compact[idx] = result.val
        compact[SSAValue(idx)][:type] = result
        add_flag!(compact[SSAValue(idx)], IR_FLAG_REFINED)
        return
    end
    if isa(vl, Const)
        isa(vr, Const) && return
        val = rhs
        cmp = vl
    elseif isa(vr, Const)
        val = lhs
        cmp = vr
    else
        return
    end
    lift_comparison_leaves!(egal_tfunc, compact, val, cmp, idx, 𝕃ₒ)
end
```
-/
def liftEgal (finishFirst : Bool) (idx : Int) (args : List Opnd) : CM Unit := do
  let [lhs, rhs] := args | return
  let vl ← (← get).argextype lhs
  let vr ← (← get).argextype rhs
  if let .const r := egalTfunc vl vr then
    setIdx idx (.val (.lit r))
    modRes idx fun i => { i with ty := .const r, flag := i.flag ||| IR_FLAG_REFINED }
    return
  match vl, vr with
  | .const _, .const _ => return
  | .const _, _ => liftComparisonLeaves finishFirst (egalTfunc · vl) rhs idx
  | _, .const _ => liftComparisonLeaves finishFirst (egalTfunc · vr) lhs idx
  | _, _ => return

/-- `lift_comparison!(isa, compact, idx, stmt, 𝕃ₒ)` for a constant type.

Julia source: Compiler/src/ssair/passes.jl:587-595 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function lift_comparison!(::typeof(isa), compact::IncrementalCompact,
    idx::Int, stmt::Expr, 𝕃ₒ::AbstractLattice)
    args = stmt.args
    length(args) == 3 || return
    cmp = argextype(args[3], compact)
    val = args[2]
    isa_nothrow(𝕃ₒ, argextype(val, compact), cmp) || return # the call must stay to throw
    lift_comparison_leaves!(isa_tfunc, compact, val, cmp, idx, 𝕃ₒ)
end
```
-/
def liftIsa (finishFirst : Bool) (idx : Int) (t : Ty) (args : List Opnd) : CM Unit := do
  let [v] := args | return
  liftComparisonLeaves finishFirst (isaTfunc · t) v idx

/-- `lift_comparison!(isdefined, compact, idx, stmt, 𝕃ₒ)`

Julia source: Compiler/src/ssair/passes.jl:597-605 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function lift_comparison!(::typeof(isdefined), compact::IncrementalCompact,
    idx::Int, stmt::Expr, 𝕃ₒ::AbstractLattice)
    args = stmt.args
    length(args) == 3 || return
    cmp = argextype(args[3], compact)
    isa(cmp, Const) || return # `isdefined_tfunc` won't return Const
    val = args[2]
    lift_comparison_leaves!(isdefined_tfunc, compact, val, cmp, idx, 𝕃ₒ)
end
```
-/
def liftIsdefined (finishFirst : Bool) (idx : Int) (args : List Opnd) : CM Unit := do
  let [v, field] := args | return
  let .const (.int i) ← (← get).argextype field | return
  liftComparisonLeaves finishFirst (isdefinedTfunc · i) v idx

/-! ## The pass -/

/-- `narrow_forwarded_value(val, val_t, read_t)`

Julia source: Compiler/src/ssair/passes.jl:1294-1302 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function narrow_forwarded_value(@nospecialize(val), @nospecialize(val_t), @nospecialize(read_t))
    val_wt, read_wt = widenconst_split(val_t), widenconst_split(read_t)
    val_wt <: read_wt && return nothing
    read_wt <: val_wt && return Pair{PiNode,Any}(PiNode(val, read_t), read_t)
    # Neither type contains the other: keep what both say.
    meet_t = typeintersect(val_wt, read_wt)
    meet_t === Union{} && return nothing # the read is unreachable
    return Pair{PiNode,Any}(PiNode(val, meet_t), meet_t)
end
```
-/
def narrowForwardedValue (v : Opnd) (valT readT : Ty) : Option (Stmt × Ty) :=
  let vw := valT.widen
  let rw := readT.widen
  if vw.sub rw then none
  else if rw.sub vw then some (.pi v readT, readT)
  else
    let meet := vw.inter rw
    if meet == .bottom then none else some (.pi v meet, meet)

/-- `fold_ifelse!(compact, idx, stmt, 𝕃ₒ)`

Julia source: Compiler/src/ssair/passes.jl:1238-1255 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function fold_ifelse!(compact::IncrementalCompact, idx::Int, stmt::Expr, 𝕃ₒ::AbstractLattice)
    length(stmt.args) == 4 || return false
    condarg = stmt.args[2]
    condtyp = argextype(condarg, compact)
    if isa(condtyp, Const)
        if condtyp.val === true
            compact[idx] = stmt.args[3]
            return true
        elseif condtyp.val === false
            compact[idx] = stmt.args[4]
            return true
        end
    elseif ⊑(𝕃ₒ, condtyp, Bool) && stmt.args[3] === stmt.args[4]
        compact[idx] = stmt.args[3]
        return true
    end
    return false
end
```
-/
def foldIfelse (idx : Int) (args : List Opnd) : CM Unit := do
  let [cond, a, b] := args | return
  match ← (← get).argextype cond with
  | .const (.bool true) => setIdx idx (.val a)
  | .const (.bool false) => setIdx idx (.val b)
  | t => if t.le .bool && a == b then setIdx idx (.val a)

/-- `canonicalize_typeassert!(compact, idx, stmt)`

Julia source: Compiler/src/ssair/passes.jl:2109-2117 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function canonicalize_typeassert!(compact::IncrementalCompact, idx::Int, stmt::Expr)
    length(stmt.args) == 3 || return
    pi = insert_node_here!(compact,
        NewInstruction(
            PiNode(stmt.args[2], compact.result[idx][:type]),
            compact.result[idx][:type],
            compact.result[idx][:line]), #=reverse_affinity=#true)
    compact.ssa_rename[compact.idx-1] = pi
end
```
-/
def canonicalizeTypeassert (idx : Int) (args : List Opnd) : CM Unit := do
  let [v] := args | return
  let i ← (← get).res idx
  let pi ← insertNodeHere { stmt := .pi v i.ty, ty := i.ty, line := some i.line,
                            flag := IR_FLAG_NOUB ||| IR_FLAGS_REMOVABLE ||| IR_FLAG_CONSISTENT } true
  setRename ((← get).idx - 1) { val := .ssa pi }

/-- The two lifting caches of `sroa_pass!`. -/
structure Caches where
  lifting : LiftingCache := []
  defLifting : LiftingCache := []
  deriving Inhabited

/-- `getfield` of an immutable value in the loop of `sroa_pass!`. With `finishFirst`,
`finish_phi_nest!` runs before `compact[idx]` changes, which is not what the pin does.

Julia source: Compiler/src/ssair/passes.jl:1547-1625 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        # perform SROA on immutable structs here on
        field = try_compute_fieldidx_stmt(compact, stmt, struct_typ)
        field === nothing && continue

        leaves, visited_philikes = collect_leaves(compact, val, struct_typ, 𝕃ₒ, phi_or_ifelse_predecessors)
        isempty(leaves) && continue

        lifted_result = lift_leaves(compact, field, leaves, 𝕃ₒ)
        lifted_result === nothing && continue
        lifted_leaves, any_undef = lifted_result

        result_t = Union{}
        for v in values(lifted_leaves)
            v === nothing && continue
            result_t = tmerge(𝕃ₒ, result_t, argextype(v.val, compact))
        end

        (lifted_val, nest) = perform_lifting!(compact,
            visited_philikes, field, lifting_cache, result_t, lifted_leaves, val, lazydomtree)

        should_delete_node = false
        line = compact[SSAValue(idx)][:line]
        stmt_t = compact[SSAValue(idx)][:type]
        narrowed = lifted_val === nothing ? nothing :
            narrow_forwarded_value(lifted_val.val, result_t, stmt_t)
        if narrowed !== nothing
            new_stmt, new_t = narrowed
            compact[idx] = new_stmt
            if new_t !== stmt_t # typed with the meet of both types
                compact[SSAValue(idx)][:type] = new_t
                add_flag!(compact[SSAValue(idx)], IR_FLAG_REFINED)
            end
        elseif lifted_val !== nothing && !⊑(𝕃ₒ, stmt_t, result_t)
            compact[idx] = lifted_val.val
            compact[SSAValue(idx)][:type] = result_t
            add_flag!(compact[SSAValue(idx)], IR_FLAG_REFINED)
        elseif lifted_val === nothing || isa(lifted_val.val, AnySSAValue)
            # Save some work in a later compaction, by inserting this into the renamer now,
            # but only do this if we didn't set the REFINED flag, to save work for irinterp
            # in revisiting only the renamings that came through *this* idx.
            compact.ssa_rename[old_idx] = lifted_val === nothing ? nothing : lifted_val.val::AnySSAValue
            should_delete_node = true
        else
            compact[idx] = lifted_val.val
        end

        finish_phi_nest!(compact, nest)

        # Insert the undef check if necessary
        if any_undef
            if lifted_val === nothing
                def_val = false
            else
                lifted_leaves_def = LiftedDefs()
                for (k, v) in pairs(lifted_leaves)
                    lifted_leaves_def[k] = v === nothing ? false : true
                end
                (def_val, nest) = perform_lifting!(compact,
                    visited_philikes, field, def_lifting_cache, Bool, lifted_leaves_def, val, lazydomtree)
                def_val = (def_val::LiftedValue).val
                finish_phi_nest!(compact, nest)
            end
            throw_expr = Expr(:throw_undef_if_not, Symbol("##getfield##"), def_val)
            if should_delete_node
                # Replace the node we already have rather than deleting/re-inserting.
                # This way it is easier to handle BB boundary corner cases.
                compact[SSAValue(idx)] = throw_expr
                compact[SSAValue(idx)][:type] = Nothing
                compact[SSAValue(idx)][:flag] = IR_FLAG_EFFECT_FREE | IR_FLAG_CONSISTENT | IR_FLAG_NOUB
                should_delete_node = false
            else
                ni = NewInstruction(throw_expr, Nothing, line)
                insert_node!(compact, SSAValue(idx), ni)
            end
        else
            # val must be defined
            @assert lifted_val !== nothing
        end

```
-/
def sroaGetfield (domtree : GenericDomTree) (caches : Caches) (oldIdx idx : Int) (v fieldArg : Opnd) :
    CM Caches := do
  let c ← get
  let structT := (← c.argextype v).widen
  let nfields : Int := match structT with | .tup | .str => 2 | .big => 64 | _ => 0
  let .const (.int field) ← c.argextype fieldArg | return caches
  if !(1 ≤ field ∧ field ≤ nfields) then return caches
  let (leaves, visited) ← collectLeaves c v structT
  if leaves.isEmpty then return caches
  let some (lifted, anyUndef) ← liftLeaves c field leaves | return caches
  let resultT ← lifted.foldlM (init := Ty.bottom) fun t (_, x) => match x with
    | none => pure t
    | some x => return t.merge (← c.argextype x)
  let (liftedVal, nest, cache) ←
    performLifting visited field (some caches.lifting) resultT ⟨lifted, false⟩ v (some domtree)
  let caches := { caches with lifting := cache.getD [] }
  let i ← (← get).res idx
  let line := i.line
  let setType := fun (t : Ty) => modRes idx fun i => { i with ty := t, flag := i.flag ||| IR_FLAG_REFINED }
  let mut shouldDelete := false
  match liftedVal with
  | none =>
    setRename oldIdx { val := .lit .nothing }
    shouldDelete := true
  | some x =>
    match narrowForwardedValue x resultT i.ty with
    | some (s, t) =>
      setIdx idx s
      if t != i.ty then setType t
    | none =>
      if !i.ty.le resultT then
        setIdx idx (.val x)
        setType resultT
      else if isAnySSA x then
        setRename oldIdx { val := x }
        shouldDelete := true
      else setIdx idx (.val x)
  finishPhiNest nest
  if anyUndef then
    let (defVal, defCache) ← match liftedVal with
      | none => pure (Opnd.lit (.bool false), caches.defLifting)
      | some _ => do
        let defs := lifted.map fun (k, x) => (k, some (Opnd.lit (.bool x.isSome)))
        let (d, nest, cache) ←
          performLifting visited field (some caches.defLifting) .bool ⟨defs, true⟩ v (some domtree)
        let some d := d | throw "julia:TypeError"
        finishPhiNest nest
        pure (d, cache.getD [])
    let caches := { caches with defLifting := defCache }
    if shouldDelete then
      setSSA (.ssa idx) (.throwUndefIfNot defVal)
      modRes idx fun i =>
        { i with ty := .nothing, flag := IR_FLAG_EFFECT_FREE ||| IR_FLAG_CONSISTENT ||| IR_FLAG_NOUB }
    else
      let _ ← insertNode (.ssa idx)
        { stmt := .throwUndefIfNot defVal, ty := .nothing, line := some line, flag := IR_FLAG_NOUB }
    return caches
  jassert liftedVal.isSome
  if shouldDelete then deleteInstHere
  return caches

/-- One step of the loop of `sroa_pass!` for the statement `idx` of the result.

Julia source: Compiler/src/ssair/passes.jl:1503-1545 @ 66a914b83c971861d1ff169732955a965a517586
```julia
        struct_typ = argextype_widened(val, compact)
        struct_typ_name = argument_datatypename(struct_typ)
        if struct_typ_name === nothing
            if isa(struct_typ, Union) && is_isdefined
                lift_comparison!(isdefined, compact, idx, stmt, 𝕃ₒ)
            end
            continue
        end

        struct_typ_name.atomicfields == C_NULL || continue # TODO: handle more
        if !((field_ordering === :unspecified) ||
             (field_ordering isa Const && field_ordering.val === :not_atomic))
            continue
        end

        # analyze this mutable struct here for the later pass
        if ismutabletypename(struct_typ_name)
            isa(val, SSAValue) || continue
            let intermediaries = SPCSet()
                def = simple_walk(compact, val, IntermediaryCollector(intermediaries))
                # Mutable stuff here
                isa(def, SSAValue) || continue
                if defuses === nothing
                    defuses = IdDict{Int, Tuple{SPCSet, SSADefUse}}()
                end
                mid, defuse = get!(()->(SPCSet(),SSADefUse()), defuses, def.id)
                if is_setfield
                    push!(defuse.defs, idx)
                elseif is_isdefined
                    push!(defuse.uses, IsdefinedUse(idx))
                elseif is_finalizer
                    push!(defuse.uses, FinalizerUse(idx))
                else
                    push!(defuse.uses, GetfieldUse(idx))
                end
                union!(mid, intermediaries)
            end
            continue
        elseif is_setfield || is_finalizer
            continue # invalid `setfield!` or `Core.finalizer` call, but just ignore here
        elseif is_isdefined
            continue # TODO?
        end
```
-/
def sroaStmt (finishFirst : Bool) (domtree : GenericDomTree) (caches : Caches) (oldIdx idx : Int) :
    CM Caches := do
  let c ← get
  match (← c.res idx).stmt with
  | .enter _ (some _) => throw "unmodelled"
  | .expr f args =>
    if f == fGetfield then
      let [v, field] := args | throw "unmodelled"
      return ← sroaGetfield domtree caches oldIdx idx v field
    if f == fIsdefined then
      if (← c.argextype (← argAt args 1)).widen.isUnion then liftIsdefined finishFirst idx args
    else if f == fEgal then liftEgal finishFirst idx args
    else if f == fIfelse then foldIfelse idx args
    else if f == fNew then
      -- `refine_new_effects!` has nothing to do for an allocation that can be removed.
      if !hasFlag (← c.res idx).flag IR_FLAGS_REMOVABLE then throw "unmodelled"
    else if fTypeassert ≤ f && f ≤ fTypeassert + 63 then canonicalizeTypeassert idx args
    else if fIsa ≤ f && f ≤ fIsa + 63 then
      liftIsa finishFirst idx (Ty.ofBits (f - fIsa).toNat) args
    return caches
  | _ => return caches

/-- `for ((old_idx, idx), stmt) in compact ... end` -/
def sroaLoop (finishFirst : Bool) (domtree : GenericDomTree) : Nat → Caches → CM Unit
  | 0, _ => throw "outOfBudget"
  | fuel + 1, caches => do
    match ← next with
    | none => pure ()
    | some (oldIdx, idx) =>
      sroaLoop finishFirst domtree fuel (← sroaStmt finishFirst domtree caches oldIdx idx)

/-- `sroa_pass!(ir)` for IR without new nodes and without mutable structs. Each statement adds at most
three nodes for each φ-node ahead of it, which bounds the number of steps.

Julia source: Compiler/src/ssair/passes.jl:1322-1331 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function sroa_pass!(ir::IRCode, inlining::Union{Nothing,InliningState}=nothing)
    𝕃ₒ = inlining === nothing ? SimpleInferenceLattice.instance : optimizer_lattice(inlining.interp)
    compact = IncrementalCompact(ir)
    defuses = nothing # will be initialized once we encounter mutability in order to reduce dynamic allocations
    # initialization of domtree is delayed to avoid the expensive computation in many cases
    lazydomtree = LazyDomtree(ir)
    lifting_cache = IdDict{Pair{AnySSAValue,Pair{Any,Any}}, AnySSAValue}()
    def_lifting_cache = IdDict{Pair{AnySSAValue,Pair{Any,Any}}, AnySSAValue}()
    scope_mapping::Union{Vector{SSAValue}, Nothing} = nothing
    for ((old_idx, idx), stmt) in compact
```
-/
def sroaPass (ir : IRCode) (finishFirst : Bool := false) : JM IRCode := do
  if !ir.newNodes.isEmpty then throw "unmodelled"
  let c ← Compact.new ir
  let domtree ← constructDomtree (SCFG.domBlocks ir.cfg)
  let n := ir.stmts.size + 1
  (do sroaLoop finishFirst domtree (4 * n * n) {}; finish : CM IRCode).run' c

end JuliaLean.Compiler.ssair.passes.Immutable
