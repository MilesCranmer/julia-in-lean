import JuliaLean.src.module_c.Resolve

/-!
What the runtime calls when a binding changes: `invalidate_code_for_globalref!` of
`Compiler/src/bindinginvalidations.jl`, and the queries of `Compiler/src/abstractinterpretation.jl`
that it and inference use to read a binding.

`JuliaLean/Compiler/src/bindinginvalidations.lean` has a model of the same function in which the
runtime queries are an oracle that answers the same at all times. Here they run on the state of
`src/module.c`, because the function resolves imports again while it walks over them. Left out are
package images (`scan_pending_images!`) and the logging.
-/

namespace JuliaLean.C.Module

/-- `is_leaf_partition(partition)`

Julia source: Compiler/src/abstractinterpretation.jl:4125-4126 @ 66a914b83c971861d1ff169732955a965a517586
```julia
@inline is_leaf_partition(partition::Core.BindingPartition) =
    !is_some_binding_imported(binding_kind(partition))
```
-/
def isLeafPartition (p : Part) : Bool := !p.kind.isBindingImport

/-- `struct LeafAccess`

Julia source: Compiler/src/abstractinterpretation.jl:4108-4114 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# The leaf a global access resolves to: the binding and partition that carry
# the access's behavior, and whether `getglobal` would deprecation-warn for it.
struct LeafAccess
    binding::Core.Binding
    partition::Core.BindingPartition
    depwarn::Bool
end
```
-/
structure LeafAccess where
  binding : BId
  part : Part
  depwarn : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The loop of `walk_binding_partition`. The `@assert` is the one of `intersect(::WorldRange, ::WorldRange)`
(`Compiler/src/cicache.jl:16-20`). -/
def walkBindingPartitionLoop (b : BId) (p : Part) (world minW maxW : Nat) (passed depwarn : Bool) :
    Nat → M ((Nat × Nat) × LeafAccess)
  | 0 => throw .outOfBudget
  | fuel + 1 =>
    if isLeafPartition p then return ((minW, maxW), ⟨b, p, depwarn⟩)
    else match p.restr with
      | .binding b' => do
        let passed := passed || p.kind.isExplicitImport
        let p' ← getPartition (fuel + 1) b' world
        jlAssert (max minW p'.minW ≤ min maxW p'.maxW) "ret.min_world <= ret.max_world"
        walkBindingPartitionLoop b' p' world (max minW p'.minW) (min maxW p'.maxW) passed
          (depwarn || (!passed && p'.flags.depwarn)) fuel
      | _ => throw (.badAccess "restriction")

/-- `walk_binding_partition(b, partition, world, write)`. `intersect` throws an `AssertionError` if the
worlds have no common part.

Julia source: Compiler/src/abstractinterpretation.jl:4193-4207 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function walk_binding_partition(b::Core.Binding, partition::Core.BindingPartition, world::UInt, write::Bool)
    valid_worlds = WorldRange(partition.min_world, partition.max_world)
    depwarn = (partition.kind & PARTITION_FLAG_DEPWARN) != 0
    if !write
        passed_explicit = false
        while !is_leaf_partition(partition)
            is_some_explicit_imported(binding_kind(partition)) && (passed_explicit = true)
            b = partition_restriction(partition)::Core.Binding
            partition = lookup_binding_partition(world, b)
            valid_worlds = intersect(valid_worlds, WorldRange(partition.min_world, partition.max_world))
            passed_explicit || (depwarn |= (partition.kind & PARTITION_FLAG_DEPWARN) != 0)
        end
    end
    return Pair{WorldRange, LeafAccess}(valid_worlds, LeafAccess(b, partition, depwarn))
end
```
-/
def walkBindingPartition (fuel : Nat) (b : BId) (p : Part) (world : Nat) (write : Bool) :
    M ((Nat × Nat) × LeafAccess) :=
  if write then return ((p.minW, p.maxW), ⟨b, p, p.flags.depwarn⟩)
  else walkBindingPartitionLoop b p world p.minW p.maxW false p.flags.depwarn fuel

/-- What inference knows about a load. A guard, a backdated constant and a constant without a value
all give `Any` and may throw. The flag tells whether the load is `effect_free`, which it is not if it
warns and for a weakly declared global. A global of type `Any` (`.type 0`) also gives `Any`, so a deprecated
one has the same load as a weakly declared one.

Julia source: Compiler/src/abstractinterpretation.jl:4228-4277 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function abstract_eval_partition_load(binding::Core.Binding, partition::Core.BindingPartition, assume_bindings_static::Bool,
                                      isdepwarn::Bool = (partition.kind & PARTITION_FLAG_DEPWARN) != 0)
    kind = binding_kind(partition)
    local_getglobal_effects = Effects(generic_getglobal_effects, effect_free=isdepwarn ? ALWAYS_FALSE : ALWAYS_TRUE)
    if !is_leaf_partition(partition)
        return RTEffects(Any, UndefVarError, local_getglobal_effects)
    end
    if is_some_guard(kind)
        if assume_bindings_static
            return RTEffects(Union{}, UndefVarError, EFFECTS_THROWS)
        else
            # We do not currently assume an invalidation for guard -> defined transitions
            # return RTEffects(Union{}, UndefVarError, EFFECTS_THROWS)
            return RTEffects(Any, UndefVarError, local_getglobal_effects)
        end
    end

    if is_defined_const_binding(kind)
        if kind == PARTITION_KIND_BACKDATED_CONST
            # Infer this as guard. We do not want a later const definition to retroactively improve
            # inference results in an earlier world.
            return RTEffects(Any, UndefVarError, local_getglobal_effects)
        end
        rt = Const(partition_restriction(partition))
        return RTEffects(rt, Union{}, Effects(constant_effects(rt);
            effect_free=isdepwarn ? ALWAYS_FALSE : ALWAYS_TRUE))
    end

    if kind == PARTITION_KIND_DECLARED
        # Could be replaced by a backdated const which has an effect, so we can't assume it won't.
        # Besides, we would prefer not to merge the world range for this into the world range for
        # _GLOBAL, because that would pessimize codegen.
        effects = Effects(local_getglobal_effects, effect_free=ALWAYS_FALSE)
        rt = Any
    else
        rt = partition_restriction(partition)
        effects = local_getglobal_effects
    end
    if (assume_bindings_static &&
        is_some_global(kind) &&
        isdefined(binding, :value))
        exct = Union{}
        effects = Effects(generic_getglobal_effects; nothrow=true)
    else
        # We do not assume in general that assigned global bindings remain assigned.
        # The existence of pkgimages allows them to revert in practice.
        exct = UndefVarError
    end
    return RTEffects(rt, exct, effects)
end
```
-/
inductive Load where
  | unknown (effectFree : Bool)
  | const (v : Restr) (effectFree : Bool)
  | global (type : Restr) (effectFree : Bool)
  deriving DecidableEq, Repr, Inhabited

@[inherit_doc Load]
def partitionLoad (leaf : LeafAccess) : Load :=
  match leaf.part.kind with
  | .failed | .guard | .undefConst | .cyclicExplicit | .cyclicImported | .backdatedConst =>
    .unknown (!leaf.depwarn)
  | .implicitGlobal | .explicit | .imported => .unknown (!leaf.depwarn)
  | .const | .constImport | .implicitConst => .const leaf.part.restr (!leaf.depwarn)
  | .declared => .unknown false
  | .global => if leaf.part.restr = .type 0 then .unknown (!leaf.depwarn)
    else .global leaf.part.restr (!leaf.depwarn)

/-- `binding_access_key(leaf)`

Julia source: Compiler/src/abstractinterpretation.jl:4295-4299 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function binding_access_key(leaf::LeafAccess)
    kind = binding_kind(leaf.partition)
    slot = is_some_global(kind) ? leaf.binding : nothing
    return Pair{RTEffects,Union{Core.Binding,Nothing}}(abstract_eval_partition_load(leaf, false), slot)
end
```
-/
def bindingAccessKey (leaf : LeafAccess) : Load × Option BId :=
  (partitionLoad leaf, if leaf.part.kind.isGlobal then some leaf.binding else none)

/-- The state of `binding_access_range`. -/
structure RangeSt where
  minW : Nat
  maxW : Nat
  leaf : LeafAccess
  part : Part
  deriving DecidableEq, Repr, Inhabited

/-- The current state of the partition `p` of `b`: a lookup can move its first world. -/
def live (b : BId) (p : Part) : M Part := do
  return ((← getBinding b).parts.find? (·.id = p.id)).getD p

/-- The two `while` loops of `binding_access_range`. -/
def bindingAccessRangeLoop (b : BId) (wwrMin this : Nat) (write : Bool) :
    Nat → RangeSt → M RangeSt
  | 0, _ => throw .outOfBudget
  | fuel + 1, s => do
    if s.minW ≤ wwrMin then return s
    let lookup := s.minW - 1
    let part ← live b s.part
    let part ← if lookup < part.minW then getPartitionWithHint (fuel + 1) b part lookup
      else pure part
    let ((lo, hi), leaf) ← walkBindingPartition (fuel + 1) b part lookup write
    jlAssert (lo ≤ lookup ∧ lookup ≤ hi) "lookup_world in this_partition_validity"
    if bindingAccessKey leaf = bindingAccessKey s.leaf then
      bindingAccessRangeLoop b wwrMin this write fuel
        { s with minW := min s.minW lo, maxW := max s.maxW hi, part }
    else if s.minW ≤ this then return { s with part }
    else bindingAccessRangeLoop b wwrMin this write fuel { minW := lo, maxW := hi, leaf, part }

/-- `binding_access_range(binding, wwr, write)`: the worlds around `this` in which an access behaves the
same, looking back at most to `wwrMin`. The assertion in `union(::WorldRange, ::WorldRange)`, that the two
ranges touch, is not modelled.

Julia source: Compiler/src/abstractinterpretation.jl:4306-4349 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function binding_access_range(binding::Core.Binding, wwr::WorldWithRange, write::Bool)
    lookup_world = max_world(wwr.valid_worlds)
    wwr_min = min_world(wwr.valid_worlds)
    binding_partition = lookup_binding_partition(lookup_world, binding)
    partition_validity, leaf = walk_binding_partition(binding, binding_partition, lookup_world, write)
    @assert lookup_world in partition_validity
    total_validity = partition_validity
    total_min = min_world(total_validity)
    # The partition found in the lookup world already covers everything asked for, so no
    # earlier partition can widen the answer. Returning here rather than falling into the
    # scan below is what keeps the query cheap: `binding_access_key` allocates, and this is
    # the common case (the binding was last repartitioned before `wwr_min`), so
    # materializing a key that is never compared would dominate the cost of the query.
    total_min <= wwr_min && return total_validity, leaf
    key = binding_access_key(leaf)
    lookup_world = total_min - 1

    # Scan backwards to find the largest sub-range of valid_worlds that
    # gives a consistent key and contains wwr.this.
    while total_min > wwr_min
        if lookup_world < binding_partition.min_world
            binding_partition = lookup_binding_partition(lookup_world, binding, binding_partition)
        end
        while lookup_world >= binding_partition.min_world && total_min > wwr_min
            this_partition_validity, this_leaf = walk_binding_partition(binding, binding_partition, lookup_world, write)
            @assert lookup_world in this_partition_validity
            this_key = binding_access_key(this_leaf)
            if this_key === key
                total_validity = union(total_validity, this_partition_validity)
            else
                # Key changed: if we already cover wwr.this, return current range
                total_min <= wwr.this && @goto out
                # Otherwise the old key wasn't for our world, start fresh
                total_validity = this_partition_validity
                leaf = this_leaf
                key = this_key
            end
            total_min = min_world(total_validity)
            lookup_world = total_min - 1
        end
    end
@label out
    return total_validity, leaf
end
```
-/
def bindingAccessRange (fuel : Nat) (b : BId) (this wwrMin wwrMax : Nat) (write : Bool) :
    M ((Nat × Nat) × LeafAccess) := do
  let p ← getPartition fuel b wwrMax
  let ((lo, hi), leaf) ← walkBindingPartition fuel b p wwrMax write
  jlAssert (lo ≤ wwrMax ∧ wwrMax ≤ hi) "lookup_world in partition_validity"
  if lo ≤ wwrMin then return ((lo, hi), leaf)
  let s ← bindingAccessRangeLoop b wwrMin this write fuel { minW := lo, maxW := hi, leaf, part := p }
  return ((s.minW, s.maxW), s.leaf)

/-- `invalidate_method_for_globalref!`, for methods that read one binding. The code of a method reads
`b` through its source or its edges exactly if that binding is `b`.

Julia source: Compiler/src/bindinginvalidations.jl:57-84 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function invalidate_method_for_globalref!(gr::GlobalRef, method::Method, invalidated_bpart::Core.BindingPartition, new_max_world::UInt)
    invalidate_all = false
    binding = convert(Core.Binding, gr)
    if isdefined(method, :source) && isa(method.source, MaybeCompressed)
        src = _uncompressed_ir(method)
        invalidate_all = should_invalidate_code_for_globalref(gr, src)
    end
    if invalidate_all && !generating_output()
        @atomic method.did_scan_source |= 0x4
    end
    invalidated_any = false
    for mi in specializations(method)
        isdefined(mi, :cache) || continue
        ci = mi.cache
        invalidated = false
        while true
            if ci.max_world > new_max_world && (invalidate_all || scan_edge_list(ci, binding))
                ccall(:jl_invalidate_code_instance, Cvoid, (Any, UInt), ci, new_max_world)
                invalidated = true
            end
            isdefined(ci, :next) || break
            ci = ci.next
        end
        invalidated && ccall(:jl_maybe_log_binding_invalidation, Cvoid, (Any,), mi)
        invalidated_any |= invalidated
    end
    return invalidated_any
end
```
-/
def invalidateMethod (b : BId) (m : Nat) : M Unit :=
  modify fun s => { s with methods := s.methods.modify m fun x =>
    if x.ref = b then { x with valid := false } else x }

/-- `export_affecting_partition_flags(bpart, leaf)`. `is_some_guard` in Julia, unlike in C, also holds
for constants without a value and for cyclic imports.

Julia source: Compiler/src/bindinginvalidations.jl:86-92 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# What matters to the resolution of this name in modules that are `using` this one. They ignore it if it is
# undefined, but if it is ambiguous here, it is also ambiguous there. `leaf` is what `bpart` resolves to.
export_affecting_partition_flags(bpart::Core.BindingPartition, leaf::LeafAccess) =
    (binding_kind(leaf.partition) == PARTITION_KIND_FAILED,
     is_some_guard(binding_kind(leaf.partition)),
     (bpart.kind & PARTITION_FLAG_EXPORTED) != 0,
     (bpart.kind & PARTITION_FLAG_DEPRECATED) != 0)
```
-/
def exportAffectingFlags (p : Part) (leaf : LeafAccess) : Bool × Bool × Bool × Bool :=
  (leaf.part.kind = .failed,
   leaf.part.kind.isGuard || leaf.part.kind = .undefConst || leaf.part.kind.isCyclicImport,
   p.flags.exported, p.flags.deprecated)

/-- Whether `b`, with partition `p`, is `target` or gets imported from it.

Julia source: src/module.c:1525-1536 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// Whether `b`, with partition `bpart` in `world`, is `target` or gets imported from it, directly
// or through other imports.
static int jl_is_imported_from(jl_binding_t *b, jl_binding_partition_t *bpart, jl_binding_t *target, size_t world) JL_CANSAFEPOINT
{
    while (b != target) {
        if (!jl_bkind_is_some_binding_import(jl_binding_kind(bpart)))
            return 0;
        b = (jl_binding_t*)bpart->restriction;
        bpart = jl_get_binding_partition(b, world);
    }
    return 1;
}
```
-/
def isImportedFrom (b : BId) (p : Part) (target : BId) (world : Nat) : Nat → M Bool
  | 0 => throw .outOfBudget
  | fuel + 1 =>
    if b = target then return true
    else if !p.kind.isBindingImport then return false
    else match p.restr with
      | .binding b' => do isImportedFrom b' (← getPartition (fuel + 1) b' world) target world fuel
      | _ => throw (.badAccess "restriction")

/-- `jl_push_binding_partition(b, old_bpart, new_bpart, new_world)`. The flag
`export_set_changed_since_require_world`, which package images use, is left out.

Julia source: src/module.c:2062-2074 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// End `old_bpart`, the latest partition of `b`, and put `new_bpart` in front of it.
static void jl_push_binding_partition(jl_binding_t *b, jl_binding_partition_t *old_bpart,
    jl_binding_partition_t *new_bpart, size_t new_world) JL_CANSAFEPOINT
{
    jl_atomic_store_release(&old_bpart->max_world, new_world-1);
    jl_gc_write_atomic(new_bpart, new_bpart->next, jl_binding_partition_t, old_bpart, relaxed);

    if ((jl_bpart_is_exported(old_bpart->kind) || jl_bpart_is_exported(new_bpart->kind)) && jl_require_world != ~(size_t)0) {
        jl_atomic_store_release(&b->globalref->mod->export_set_changed_since_require_world, 1);
    }

    jl_gc_write_atomic(b, b->partitions, jl_binding_partition_t, new_bpart, release);
}
```
-/
def pushPartition (b : BId) (old new : Part) (newWorld : Nat) : M Unit :=
  modifyBinding b fun v =>
    { v with parts := new :: match v.parts.dropWhile (·.id ≠ old.id) with
      | q :: rest => { q with maxW := newWorld - 1 } :: rest
      | [] => [] }

/-- `jl_resolve_import_cycle(b, new_max_world)`

Julia source: src/module.c:2076-2097 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// Called during invalidation for an import from `b->partitions->restriction` that was cyclic, after
// one of the imports it leads to was replaced in `new_max_world+1`. If they no longer lead back to
// `b`, make it a regular import. Returns the latest partition.
JL_DLLEXPORT jl_binding_partition_t *jl_resolve_import_cycle(jl_binding_t *b, size_t new_max_world) JL_CANSAFEPOINT
{
    size_t new_world = new_max_world + 1;
    jl_binding_partition_t *old_bpart = jl_atomic_load_relaxed(&b->partitions);
    enum jl_partition_kind kind = jl_binding_kind(old_bpart);
    assert(jl_bkind_is_some_cyclic_import(kind));
    jl_binding_t *source = (jl_binding_t*)old_bpart->restriction;
    if (jl_is_imported_from(source, jl_get_binding_partition(source, new_world), b, new_world))
        return old_bpart;
    kind = kind == PARTITION_KIND_CYCLIC_IMPORTED ? PARTITION_KIND_IMPORTED : PARTITION_KIND_EXPLICIT;
    jl_binding_partition_t *new_bpart = new_binding_partition(b);
    JL_GC_PUSH1(&new_bpart);
    jl_atomic_store_relaxed(&new_bpart->min_world, new_world);
    new_bpart->kind = (size_t)kind | jl_carried_binding_flags(old_bpart);
    jl_gc_write_fresh(new_bpart, new_bpart->restriction, jl_value_t, (jl_value_t*)source);
    jl_push_binding_partition(b, old_bpart, new_bpart, new_world);
    JL_GC_POP();
    return new_bpart;
}
```
-/
def resolveImportCycle (fuel : Nat) (b : BId) (newMax : Nat) : M Part := do
  let old :: _ := (← getBinding b).parts | throw (.badAccess "partition")
  let .binding source := old.restr | throw (.badAccess "restriction")
  if ← isImportedFrom source (← getPartition fuel source (newMax + 1)) b (newMax + 1) fuel then
    return old
  let new : Part :=
    { id := ← freshId, kind := if old.kind = .cyclicImported then .imported else .explicit,
      flags := carriedFlags old.flags, restr := .binding source, minW := newMax + 1,
      maxW := typemaxWorld }
  pushPartition b old new (newMax + 1)
  return new

/-- Find where the explicit imports of `b` lead. -/
def importSource (b : BId) (p : Part) (world : Nat) : Nat → M (BId × Part)
  | 0 => throw .outOfBudget
  | fuel + 1 =>
    if !p.kind.isExplicitImport then return (b, p)
    else match p.restr with
      | .binding b' => do importSource b' (← getPartition (fuel + 1) b' world) world fuel
      | _ => throw (.badAccess "restriction")

/-- A binding that was replaced, with its old and its new partition. -/
abbrev Change := BId × Part × Part

/-- The latest partition of `b`, if it is valid from now on. -/
def latest? (b : BId) : M (Option Part) := do
  if !(← hasBinding b) then return none
  match (← getBinding b).parts with
  | p :: _ => return if p.maxW = typemaxWorld then some p else none
  | [] => return none

/-- One iteration of the loop over the backedges. -/
def visitBackedge (fuel : Nat) (b : BId) (newMax : Nat) (needCode : Bool) (edge : Edge) :
    M (List Change) := do
  match edge with
  | .binding e => do
    let some p := ← latest? e | return []
    if !(p.kind.isExplicitImport || p.kind.isCyclicImport) then return []
    if p.restr ≠ .binding b then return []
    if p.minW > newMax then return []
    if p.kind.isCyclicImport then
      let q ← resolveImportCycle fuel e newMax
      return if q.id = p.id then [] else [(e, p, q)]
    return [(e, p, p)]
  | .method m | .code _ m =>
    if needCode then invalidateMethod b m
    return []

/-- One iteration of the loop over the modules that are `using` this one. -/
def visitUser (fuel : Nat) (b : BId) (newMax : Nat) (needCode : Bool) (user : Nat) :
    M (List Change) := do
  let u : BId := ⟨user, b.name⟩
  let some p := ← latest? u | return []
  if !p.kind.isImplicit then return []
  let q ← maybeReresolve u newMax fuel
  let old? ← if p.minW > newMax then
      if q.id = p.id then pure none else some <$> getPartition fuel u newMax
    else pure (some p)
  match old? with
  | none => return []
  | some old => return if needCode || q.id ≠ old.id then [(u, old, q)] else []

/-- Collect the results of `f` over a list. -/
def collect {α β : Type} (f : α → M (List β)) : List α → M (List β)
  | [] => return []
  | a :: as => do
    let x ← f a
    return x ++ (← collect f as)

/-- The part of `invalidate_code_for_globalref!` before the recursive calls: it gives the changes to
visit next.

Julia source: Compiler/src/bindinginvalidations.jl:94-203 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function invalidate_code_for_globalref!(b::Core.Binding, invalidated_bpart::Core.BindingPartition, new_bpart::Core.BindingPartition, new_max_world::UInt,
                                         visited::Union{Nothing, IdSet{Core.BindingPartition}}=nothing)
    gr = b.globalref
    queued_bindings = Tuple{Core.Binding, Core.BindingPartition, Core.BindingPartition}[]    # defer handling these to keep the logging coherent

    if new_bpart !== invalidated_bpart && is_some_explicit_imported(binding_kind(new_bpart))
        # The source of a new import may itself have been found in `b` through `using`. Neither
        # provides a value for the other, so resolve the source again before checking what `b` is now.
        source_binding, source = b, new_bpart
        while is_some_explicit_imported(binding_kind(source))
            source_binding = partition_restriction(source)::Core.Binding
            source = lookup_binding_partition(new_max_world+1, source_binding)
        end
        if is_some_implicit(binding_kind(source)) && source.min_world <= new_max_world
            new_source = ccall(:jl_maybe_reresolve_implicit, Any, (Any, Csize_t), source_binding, new_max_world)::Core.BindingPartition
            new_source === source || push!(queued_bindings, (source_binding, source, new_source))
        end
    end

    (_, ileaf) = walk_binding_partition(b, invalidated_bpart, new_max_world, false)
    (_, nleaf) = walk_binding_partition(b, new_bpart, new_max_world+1, false)

    # `binding_access_key` captures everything inference/codegen accesses about a binding partition.
    # If this information does not change, we do not need to invalidate any code that inference created
    # because we know that the result will not change.
    need_to_invalidate_code = binding_access_key(ileaf) !== binding_access_key(nleaf)

    # If `b` was part of a cycle of imports, or imported from one, and now leads somewhere else, then the
    # import that is marked as cyclic (see `PARTITION_KIND_CYCLIC_IMPORTED`) might not be anymore. It is
    # among those that get visited below, also if `b` remains undefined.
    if is_some_cyclic_imported(binding_kind(ileaf.partition)) && ileaf.binding !== nleaf.binding
        need_to_invalidate_code = true
    end

    need_to_invalidate_export = export_affecting_partition_flags(invalidated_bpart, ileaf) !==
                                export_affecting_partition_flags(new_bpart, nleaf)

    invalidated_any = false
    if need_to_invalidate_code
        scan_pending_images!(b)
        if (b.flags & BINDING_FLAG_ANY_IMPLICIT_EDGES) != 0
            nmethods = ccall(:jl_module_scanned_methods_length, Csize_t, (Any,), gr.mod)
            for i = 1:nmethods
                method = ccall(:jl_module_scanned_methods_getindex, Any, (Any, Csize_t), gr.mod, i)::Method
                invalidated_any |= invalidate_method_for_globalref!(gr, method, invalidated_bpart, new_max_world)
            end
        end
    end

    if need_to_invalidate_code || need_to_invalidate_export
        nbackedges = ccall(:jl_binding_backedges_length, Csize_t, (Any,), b)
        for i = 1:nbackedges
            edge = ccall(:jl_binding_backedges_getindex, Any, (Any, Csize_t), b, i)
            if isa(edge, Core.Binding)
                # Modules that are `using` the importing module can be affected even if code is not
                isdefined(edge, :partitions) || continue
                latest_bpart = edge.partitions
                latest_bpart.max_world == typemax(UInt) || continue
                # Backedges of imports that were replaced since are still there
                kind = binding_kind(latest_bpart)
                (is_some_explicit_imported(kind) || is_some_cyclic_imported(kind)) || continue
                partition_restriction(latest_bpart) === b || continue
                # If this partition was created during this invalidation, it has been handled already (see
                # below). `edge` can be the binding that was replaced in the first place, or a cyclic import
                # that got resolved, which may have more than one backedge.
                latest_bpart.min_world > new_max_world && continue
                new_bpart = latest_bpart
                if is_some_cyclic_imported(kind)
                    new_bpart = ccall(:jl_resolve_import_cycle, Any, (Any, Csize_t), edge, new_max_world)::Core.BindingPartition
                    new_bpart === latest_bpart && continue # still undefined
                end
                push!(queued_bindings, (edge, latest_bpart, new_bpart))
            elseif !need_to_invalidate_code
                continue
            elseif isa(edge, CodeInstance)
                ccall(:jl_invalidate_code_instance, Cvoid, (Any, UInt), edge, new_max_world)
                invalidated_any = true
            else
                invalidated_any |= invalidate_method_for_globalref!(gr, edge::Method, invalidated_bpart, new_max_world)
            end
        end

        # This binding was exported - we need to check all modules that `using` us to see if they
        # have a binding that is affected by this change.
        usings_backedges = ccall(:jl_get_module_usings_backedges, Any, (Any,), gr.mod)
        if usings_backedges !== nothing
            for user::Module in usings_backedges::Vector{Any}
                user_binding = ccall(:jl_get_module_binding_or_nothing, Any, (Any, Any), user, gr.name)::Union{Core.Binding, Nothing}
                user_binding === nothing && continue
                isdefined(user_binding, :partitions) || continue
                latest_bpart = user_binding.partitions
                latest_bpart.max_world == typemax(UInt) || continue
                is_some_implicit(binding_kind(latest_bpart)) || continue
                new_bpart = ccall(:jl_maybe_reresolve_implicit, Any, (Any, Csize_t), user_binding, new_max_world)
                if latest_bpart.min_world > new_max_world
                    # Either this binding was already re-resolved in this world and queued then, because it
                    # reaches `b` through more than one `using` or because of another change in the same
                    # world, or a resolution materialized it just now and nothing compiled depends on it yet.
                    # Unless this change affects it as well, there is nothing left to do here.
                    new_bpart === latest_bpart && continue
                    latest_bpart = lookup_binding_partition(new_max_world, user_binding)
                end
                if need_to_invalidate_code || new_bpart !== latest_bpart
                    push!(queued_bindings, (convert(Core.Binding, user_binding), latest_bpart, new_bpart))
                end
            end
        end
    end
    invalidated_any && ccall(:jl_maybe_log_binding_invalidation, Cvoid, (Any,), invalidated_bpart)
    isempty(queued_bindings) && return nothing
```
-/
def invalidateStep (fuel : Nat) (b : BId) (old new : Part) (newMax : Nat) : M (List Change) := do
  -- in Julia these are mutable objects, whose worlds can have changed since
  let old ← live b old
  let new ← live b new
  let queued ←
    if new.id ≠ old.id ∧ new.kind.isExplicitImport then do
      let (sb, sp) ← importSource b new (newMax + 1) fuel
      if sp.kind.isImplicit ∧ sp.minW ≤ newMax then
        let q ← maybeReresolve sb newMax fuel
        pure (if q.id = sp.id then [] else [(sb, sp, q)])
      else pure []
    else pure []
  let (_, ileaf) ← walkBindingPartition fuel b old newMax false
  let (_, nleaf) ← walkBindingPartition fuel b new (newMax + 1) false
  let needCode := decide (bindingAccessKey ileaf ≠ bindingAccessKey nleaf) ||
    (ileaf.part.kind.isCyclicImport && ileaf.binding ≠ nleaf.binding)
  let needExport := decide (exportAffectingFlags old ileaf ≠ exportAffectingFlags new nleaf)
  if needCode && (← getBinding b).implicitEdges then
    for m in (← getMod b.mod).scannedMethods do invalidateMethod b m
  if needCode || needExport then
    let q1 ← collect (visitBackedge fuel b newMax needCode) (← getBinding b).backedges
    let q2 ← collect (visitUser fuel b newMax needCode) (← getMod b.mod).usingsBackedges
    return queued ++ q1 ++ q2
  return queued

/-- The loop over the queued changes. `rec` is the recursive call. `visited` holds the ids of the new
partitions that were handled, and the result is what it holds at the end. -/
def invalidateQueued (rec : BId → Part → Part → List Nat → M (List Nat)) :
    List Change → List Nat → M (List Nat)
  | [], visited => return visited
  | (b, old, new) :: rest, visited => do
    if visited.contains new.id then invalidateQueued rec rest visited
    else invalidateQueued rec rest (← rec b old new (new.id :: visited))

/-- `invalidate_code_for_globalref!(b, invalidated_bpart, new_bpart, new_max_world, visited)`

Julia source: Compiler/src/bindinginvalidations.jl:204-212 @ 66a914b83c971861d1ff169732955a965a517586
```julia
    # The graph of imports can have cycles, so handle each of them only once
    visited === nothing && (visited = IdSet{Core.BindingPartition}())
    for (edge, invalidated_bpart, new_bpart) in queued_bindings
        new_bpart in visited && continue
        push!(visited, new_bpart)
        invalidate_code_for_globalref!(edge, invalidated_bpart, new_bpart, new_max_world, visited)
    end
    return nothing
end
```
-/
def invalidateCode (fuel : Nat) (b : BId) (old new : Part) (newMax : Nat) (visited : List Nat) :
    M (List Nat) :=
  match fuel with
  | 0 => throw .outOfBudget
  | n + 1 => do
    let queued ← invalidateStep (n + 1) b old new newMax
    invalidateQueued (fun b old new visited => invalidateCode n b old new newMax visited) queued visited

end JuliaLean.C.Module
