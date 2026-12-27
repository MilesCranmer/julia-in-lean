import JuliaLean.Compiler.src.reinfer.Bindings

/-!
Model of `Compiler/src/bindinginvalidations.jl`. The two binding queries of
`Compiler/src/reinfer.jl` that its source scan calls are in `reinfer/Bindings.lean`.

A method's lowered source is represented by what these functions read from it: for each
statement, whether it is a `GlobalRef` and the values its `userefs` yield (`MethodR.source`,
`Stmt`). A `GlobalRef` is named by its binding: `convert(Core.Binding, gr)` is one binding per
`(gr.mod, gr.name)`, and `isgr` compares exactly that pair, so comparing bindings is comparing
`GlobalRef`s the way `should_invalidate_code_for_globalref` does.
-/

namespace JuliaLean.Compiler.Reinfer

open JuliaLean.C JuliaLean.Compiler.CICache

variable {W : Type}

/-- `foreachgr(visit, src)`: the `GlobalRef`s visited, in order.

Julia source: Compiler/src/bindinginvalidations.jl:10-20 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function foreachgr(visit, src::CodeInfo)
    stmts = src.code
    for i = 1:length(stmts)
        stmt = stmts[i]
        isa(stmt, GlobalRef) && visit(stmt)
        for ur in userefs(stmt)
            arg = ur[]
            isa(arg, GlobalRef) && visit(arg)
        end
    end
end
```
The two loops are mirrored as recursion over the statements and over their `userefs` values.
-/
def foreachgr {m : Type → Type} [Monad m] (visit : Nat → m Unit) : List Stmt → m Unit
  | [] => pure ()
  | stmt :: rest => do
    if let some g := stmt.gr then visit g
    foreachUse visit stmt.uses
    foreachgr visit rest
where
  foreachUse (visit : Nat → m Unit) : List (Option Nat) → m Unit
    | [] => pure ()
    | arg :: args => do
      if let some g := arg then visit g
      foreachUse visit args

/-- `anygr(visit, src)`

Julia source: Compiler/src/bindinginvalidations.jl:22-36 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function anygr(visit, src::CodeInfo)
    stmts = src.code
    for i = 1:length(stmts)
        stmt = stmts[i]
        if isa(stmt, GlobalRef)
            visit(stmt) && return true
            continue
        end
        for ur in userefs(stmt)
            arg = ur[]
            isa(arg, GlobalRef) && visit(arg) && return true
        end
    end
    return false
end
```
A `GlobalRef` statement skips its `userefs` (`continue`); the loops stop at the first `true`.
-/
def anygr (visit : Nat → Bool) : List Stmt → Bool
  | [] => false
  | stmt :: rest =>
    match stmt.gr with
    | some g => if visit g then true else anygr visit rest
    | none => if anyUse stmt.uses then true else anygr visit rest
where
  anyUse : List (Option Nat) → Bool
    | [] => false
    | arg :: args => match arg with
      | some g => if visit g then true else anyUse args
      | none => anyUse args

/-- `should_invalidate_code_for_globalref(gr, src)`

Julia source: Compiler/src/bindinginvalidations.jl:38-42 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function should_invalidate_code_for_globalref(gr::GlobalRef, src::CodeInfo)
    isgr(g::GlobalRef) = gr.mod == g.mod && gr.name === g.name
    isgr(g) = false
    return anygr(isgr, src)
end
```
-/
def shouldInvalidateCodeForGlobalref (gr : Nat) (src : List Stmt) : Bool :=
  anygr (fun g => g == gr) src

/-- `scan_edge_list(ci, binding)`

Julia source: Compiler/src/bindinginvalidations.jl:44-55 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function scan_edge_list(ci::Core.CodeInstance, binding::Core.Binding)
    isdefined(ci, :edges) || return false
    edges = ci.edges
    i = 1
    while i <= length(edges)
        if isassigned(edges, i) && edges[i] === binding
            return true
        end
        i += 1
    end
    return false
end
```
-/
def scanEdgeList (ci : CIR) (binding : Nat) : Bool :=
  match ci.edges with
  | none => false
  | some es => es.any fun | .binding b => b == binding | _ => false

/-- `jl_invalidate_code_instance(ci, max_world)` (`src/gf.c:2305-2340`): when `ci.max_world`
is `typemax(UInt)`, it becomes `max_world` and the backedges of `ci`'s method instance are
invalidated too (recorded as the event, not followed); otherwise nothing changes. -/
def jlInvalidateCodeInstance (ci : Nat) (maxWorld : Nat) : RM W Unit := do
  let c ← liftE ((← getHeap).ciR ci)
  if c.maxWorld == typemaxUInt then
    modifyHeap (·.setCI { c with maxWorld := maxWorld })
  emit (.invalidateCI ci maxWorld)

/-- `invalidate_method_for_globalref!(gr, method, invalidated_bpart, new_max_world)`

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
`gr` is named by its binding. -/
def invalidateMethodForGlobalref (gr : Nat) (method : Nat) (newMaxWorld : Nat) : RM W Bool := do
  let H ← getHeap
  let m ← liftE (H.method method)
  let binding := gr
  let mut invalidateAll := false
  if let some src := m.source then
    invalidateAll := shouldInvalidateCodeForGlobalref gr src
  if invalidateAll && !H.generatingOutput then
    modifyHeap (·.setMethod { m with didScanSource := m.didScanSource ||| 0x4 })
  let mut invalidatedAny := false
  for miId in m.specializations do
    let mi ← liftE ((← getHeap).miR miId)
    if mi.cache.isEmpty then continue
    let mut invalidated := false
    for ciId in mi.cache do
      let ci ← liftE ((← getHeap).ciR ciId)
      if ci.maxWorld > newMaxWorld && (invalidateAll || scanEdgeList ci binding) then
        jlInvalidateCodeInstance ciId newMaxWorld
        invalidated := true
    if invalidated then emit .logBindingInvalidation
    invalidatedAny := invalidatedAny || invalidated
  return invalidatedAny

/-- `export_affecting_partition_flags(bpart)`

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
`leafKind` is `leaf.partition.kind`.
-/
def exportAffectingPartitionFlags (p : Partition) (leafKind : Nat) : Bool × Bool × Bool × Bool :=
  (bindingKind leafKind == partitionKindFailed,
   isSomeGuard (bindingKind leafKind),
   (p.kind &&& partitionFlagExported) != 0,
   (p.kind &&& partitionFlagDeprecated) != 0)

/-- `maybe_add_binding_backedge!(b, edge)` (`Compiler/src/typeinfer.jl:985-989`) with
`jl_maybe_add_binding_backedge(b, edge, meth)` (`src/module.c:2029-2044`), where `meth` is the
method of `edge`: when `b` belongs to `meth`'s module, no backedge is stored; `b` gets
`BINDING_FLAG_ANY_IMPLICIT_EDGES` and `meth` gets `did_scan_source` bit `0x2` (and is added to
the module's scanned-methods list, an event here). Otherwise the backedge is stored on `b`
(an event). -/
def maybeAddBindingBackedge (b method : Nat) : RM W Unit := do
  let H ← getHeap
  let br ← liftE (H.bindingR b)
  let m ← liftE (H.method method)
  if br.module_ == m.module_ then
    modifyHeap fun H => { H with bindings := H.bindings.map fun d =>
      if d.id == b then { d with flags := d.flags ||| bindingFlagAnyImplicitEdges } else d }
    modifyHeap (·.setMethod { m with didScanSource := m.didScanSource ||| 0x2 })
  else
    emit (.bindingBackedge b method)

/-- `_scan_method_source!(method, world, image_backedges_only)`. The model needs the statements of
the source, so a method without a compressed source is a model failure here: every caller has
checked for one.

Julia source: Compiler/src/bindinginvalidations.jl:342-355 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function _scan_method_source!(method::Method, world::UInt, image_backedges_only::Bool)
    src = _uncompressed_ir(method)
    foreachgr(src) do gr::GlobalRef
        b = convert(Core.Binding, gr)
        if binding_changed_since_require_world(b, world)
            # TODO: We could turn this into an additional if condition. For now, use it as a reasonably cheap
            # additional consistency check
            @assert !image_backedges_only
            @atomic method.did_scan_source |= 0x4
        end
        maybe_add_binding_backedge!(b, method)
    end
    @atomic method.did_scan_source |= 0x1
end
```
-/
def scanMethodSource (O : Oracle) (method : Nat) (world : Nat) (imageBackedgesOnly : Bool) :
    RM W Unit := do
  let m ← liftE ((← getHeap).method method)
  let some src := m.source | throw "model: _scan_method_source! without a source"
  foreachgr (fun b => do
    if ← bindingChangedSinceRequireWorld O b world then
      if imageBackedgesOnly then jlThrow "AssertionError" "!image_backedges_only"
      let m ← liftE ((← getHeap).method method)
      modifyHeap (·.setMethod { m with didScanSource := m.didScanSource ||| 0x4 })
    maybeAddBindingBackedge b method) src
  let m ← liftE ((← getHeap).method method)
  modifyHeap (·.setMethod { m with didScanSource := m.didScanSource ||| 0x1 })

/-- `image_depends_on(image, blob)`

Julia source: Compiler/src/bindinginvalidations.jl:244-245 @ 66a914b83c971861d1ff169732955a965a517586
```julia
image_depends_on(image::UInt, blob::UInt) =
    ccall(:jl_linkage_blob_dep_world, Csize_t, (Csize_t, Csize_t), image, blob) != 0
```
-/
def imageDependsOn (O : Oracle) (image blob : Nat) : Except String Bool := do
  return (← O.linkageBlobDepWorld image blob) != 0

/-- `push_pending_image_scan!(pending)`: no other thread pushes in the model, so the
compare-and-swap succeeds at once.

Julia source: Compiler/src/bindinginvalidations.jl:300-308 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function push_pending_image_scan!(pending::PendingImageScan)
    old = @atomic PENDING_IMAGE_SCANS.head
    while true
        pending.next = old
        old, ok = @atomicreplace PENDING_IMAGE_SCANS.head old => pending
        ok && break
    end
    nothing
end
```
-/
def pushPendingImageScan (pending : PendingImageScan) : RM W Unit :=
  modifyHeap fun H => { H with pendingScans := pending :: H.pendingScans }

/-- `scan_pending_images!(b)`

Julia source: Compiler/src/bindinginvalidations.jl:310-340 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Install backedges for images that depend on the image containing `b`.
# Called only by `invalidate_code_for_globalref!` under `world_counter_lock`.
# Concurrent loads may enqueue scans after the drain; these remain pending until
# the next invalidation.
function scan_pending_images!(b::Core.Binding)
    (@atomic PENDING_IMAGE_SCANS.head) === nothing && return
    mod = b.globalref.mod
    mod === Core.Main && return
    blob = external_blob_index(mod)
    blob == typemax(UInt) && return # no image was built against this module
    pending = @atomicswap PENDING_IMAGE_SCANS.head = nothing
    unrelated = nothing
    while pending !== nothing
        next = pending.next
        if image_depends_on(pending.image, blob)
            for method in pending.methods
                _scan_method_source!(method, pending.world, true)
            end
        else
            pending.next = unrelated
            unrelated = pending
        end
        pending = next
    end
    while unrelated !== nothing
        next = unrelated.next
        push_pending_image_scan!(unrelated)
        unrelated = next
    end
    nothing
end
```
-/
def scanPendingImages (O : Oracle) (b : Nat) : RM W Unit := do
  let H ← getHeap
  if H.pendingScans.isEmpty then return
  let br ← liftE (H.bindingR b)
  if br.moduleIsMain then return
  let blob := br.moduleBlob
  if blob == typemaxUInt then return
  let pending := H.pendingScans
  modifyHeap fun H => { H with pendingScans := [] }
  let mut unrelated : List PendingImageScan := []
  for p in pending do
    if ← liftE (imageDependsOn O p.image blob) then
      for method in p.methods do
        scanMethodSource O method p.world true
    else
      unrelated := p :: unrelated
  for p in unrelated do
    pushPendingImageScan p

/-- `lookup_binding_partition(world, b)` (`base/runtime_internals.jl:290-292`) on the partitions of
`b`. The C function adds a partition when none covers `world`; the model fails there. -/
def lookupBindingPartition (world : Nat) (partitions : List Partition) : Except String Partition :=
  match partitions.find? fun p => p.minWorld ≤ world && world ≤ p.maxWorld with
  | some p => pure p
  | none => throw s!"model: no partition in world {world}"

/-- An entry of `b.backedges` (`jl_binding_backedges_getindex`). -/
inductive BindingBackedge where
  | ci (id : Nat)
  | binding (id : Nat)
  | method (uid : Nat)
  deriving Inhabited, BEq, Repr

/-- The runtime queries `invalidate_code_for_globalref!` makes besides the heap: the leaf
partitions and their access keys (`walk_binding_partition` and `binding_access_key`,
`Compiler/src/abstractinterpretation.jl:4193-4299`), the binding and module backedge lists,
and implicit re-resolution. -/
structure BindingInvalidationOracle where
  /-- `leaf.partition.kind` for `(_, leaf) = walk_binding_partition(b, bpart, world, false)`. -/
  leafKind : (b : Nat) → (bpart : Partition) → (world : Nat) → Except String Nat
  /-- The binding of `leaf.binding` for the same call. -/
  leafBinding : (b : Nat) → (bpart : Partition) → (world : Nat) → Except String Nat
  /-- `binding_access_key(ileaf) !== binding_access_key(nleaf)` for
  `walk_binding_partition(b, invalidated_bpart, new_max_world, false)` and
  `walk_binding_partition(b, new_bpart, new_max_world+1, false)`. -/
  accessKeyChanged : (b : Nat) → (invalidated new : Partition) → (newMaxWorld : Nat) → Except String Bool
  /-- `jl_module_scanned_methods_getindex(gr.mod, i)` for `i = 1:nmethods`, for the module of
  binding `b`. -/
  moduleScannedMethods : Nat → Except String (List Nat)
  /-- `jl_binding_backedges_getindex(b, i)` for `i = 1:nbackedges`. -/
  bindingBackedges : Nat → Except String (List BindingBackedge)
  /-- For each module of `jl_get_module_usings_backedges(gr.mod)` (`none` is `nothing`), the
  result of `jl_get_module_binding_or_nothing(user, gr.name)`. -/
  usingsBackedges : Nat → Except String (Option (List (Option Nat)))
  /-- `jl_maybe_reresolve_implicit(user_binding, new_max_world)`. Its effect on the user
  binding's partitions is part of the answer: the new partition list. -/
  reresolveImplicit : (b : Nat) → (newMaxWorld : Nat) → Except String (Partition × List Partition)
  /-- `jl_resolve_import_cycle(edge, new_max_world)` (`src/module.c:2079-2097`): the latest
  partition of the binding and, as above, its new partition list. -/
  resolveImportCycle : (b : Nat) → (newMaxWorld : Nat) → Except String (Partition × List Partition)

/-- Store the partition list that a runtime call left on binding `b`. -/
def setPartitions (b : Nat) (partitions : List Partition) : RM W Unit :=
  modifyHeap fun H => { H with bindings := H.bindings.map fun d =>
    if d.id == b then { d with partitions } else d }

/-- The `while` loop at the start of `invalidate_code_for_globalref!`: follow explicit imports from
`(source_binding, source)` in world `new_max_world+1`. The runtime marks cyclic imports with another
kind, so the loop ends; the model bounds it with fuel. -/
def importSource (newMaxWorld : Nat) : Nat → Nat → Partition → RM W (Nat × Partition)
  | 0, _, _ => throw "model: out of fuel in invalidate_code_for_globalref!"
  | fuel + 1, sourceBinding, source => do
    if !isSomeExplicitImported (bindingKind source.kind) then return (sourceBinding, source)
    let some next := source.restriction | jlThrow "TypeError" "partition_restriction(source)"
    let br ← liftE ((← getHeap).bindingR next)
    importSource newMaxWorld fuel next (← liftE (lookupBindingPartition (newMaxWorld + 1) br.partitions))

/-- `invalidate_code_for_globalref!(b, invalidated_bpart, new_bpart, new_max_world)`

Julia source: Compiler/src/bindinginvalidations.jl:94-212 @ 66a914b83c971861d1ff169732955a965a517586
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
The recursion over `queued_bindings` follows binding backedges and `using` chains. The `visited`
set stops it on a cycle; the model bounds it with `fuel` as well and fails (not a Julia outcome)
when it runs out. `visited` holds partition ids, `none` is `nothing`. Julia mutates the caller's
set, so the model returns the set as the call leaves it; the Julia function returns `nothing`.
-/
def invalidateCodeForGlobalref (O : Oracle) (BO : BindingInvalidationOracle) :
    Nat → Nat → Partition → Partition → Nat → Option (List Nat) → RM W (Option (List Nat))
  | 0, _, _, _, _, _ => throw "model: out of fuel in invalidate_code_for_globalref!"
  | fuel + 1, b, invalidatedBpart, newBpart, newMaxWorld, visited => do
    let gr := b
    let mut queued : Array (Nat × Partition × Partition) := #[]
    if newBpart.pid != invalidatedBpart.pid && isSomeExplicitImported (bindingKind newBpart.kind) then
      let (sourceBinding, source) ← importSource newMaxWorld (fuel + 1) b newBpart
      if isSomeImplicit (bindingKind source.kind) && source.minWorld ≤ newMaxWorld then
        let (newSource, parts) ← liftE (BO.reresolveImplicit sourceBinding newMaxWorld)
        setPartitions sourceBinding parts
        if newSource.pid != source.pid then
          queued := queued.push (sourceBinding, source, newSource)
    let ileafKind ← liftE (BO.leafKind b invalidatedBpart newMaxWorld)
    let nleafKind ← liftE (BO.leafKind b newBpart (newMaxWorld + 1))
    let accessKeyChanged ← liftE (BO.accessKeyChanged b invalidatedBpart newBpart newMaxWorld)
    let needToInvalidateCode ←
      if isSomeCyclicImported (bindingKind ileafKind) then
        let ileafBinding ← liftE (BO.leafBinding b invalidatedBpart newMaxWorld)
        let nleafBinding ← liftE (BO.leafBinding b newBpart (newMaxWorld + 1))
        pure (accessKeyChanged || ileafBinding != nleafBinding)
      else pure accessKeyChanged
    let needToInvalidateExport := exportAffectingPartitionFlags invalidatedBpart ileafKind !=
      exportAffectingPartitionFlags newBpart nleafKind
    let mut invalidatedAny := false
    if needToInvalidateCode then
      scanPendingImages O b
      let br ← liftE ((← getHeap).bindingR b)
      if (br.flags &&& bindingFlagAnyImplicitEdges) != 0 then
        for method in ← liftE (BO.moduleScannedMethods b) do
          let r ← invalidateMethodForGlobalref gr method newMaxWorld
          invalidatedAny := invalidatedAny || r
    if needToInvalidateCode || needToInvalidateExport then
      for edge in ← liftE (BO.bindingBackedges b) do
        if let .binding e := edge then
          let eb ← liftE ((← getHeap).bindingR e)
          let some latest := eb.partitions.head? | continue
          if latest.maxWorld != typemaxUInt then continue
          let kind := bindingKind latest.kind
          if !(isSomeExplicitImported kind || isSomeCyclicImported kind) then continue
          if latest.restriction != some b then continue
          if latest.minWorld > newMaxWorld then continue
          let mut newB := latest
          if isSomeCyclicImported kind then
            let (r, parts) ← liftE (BO.resolveImportCycle e newMaxWorld)
            setPartitions e parts
            newB := r
            if newB.pid == latest.pid then continue
          queued := queued.push (e, latest, newB)
        else if !needToInvalidateCode then
          continue
        else if let .ci c := edge then
          jlInvalidateCodeInstance c newMaxWorld
          invalidatedAny := true
        else if let .method m := edge then
          let r ← invalidateMethodForGlobalref gr m newMaxWorld
          invalidatedAny := invalidatedAny || r
      if let some users ← liftE (BO.usingsBackedges b) then
        for user in users do
          let some ub := user | continue
          let ubr ← liftE ((← getHeap).bindingR ub)
          let some latest := ubr.partitions.head? | continue
          if latest.maxWorld != typemaxUInt then continue
          if !isSomeImplicit (bindingKind latest.kind) then continue
          let (newB, parts) ← liftE (BO.reresolveImplicit ub newMaxWorld)
          setPartitions ub parts
          let mut latest := latest
          if latest.minWorld > newMaxWorld then
            if newB.pid == latest.pid then continue
            latest ← liftE (lookupBindingPartition newMaxWorld parts)
          if needToInvalidateCode || newB.pid != latest.pid then
            queued := queued.push (ub, latest, newB)
    if invalidatedAny then emit .logBindingInvalidation
    if queued.isEmpty then return visited
    let mut seen := visited.getD []
    for (edge, ib, nb) in queued do
      if seen.contains nb.pid then continue
      seen := nb.pid :: seen
      seen := (← invalidateCodeForGlobalref O BO fuel edge ib nb newMaxWorld (some seen)).getD seen
    return some seen

/-- A `GlobalRef`: its module and name (object ids) and its `binding` field, if set. -/
structure GlobalRefR where
  mod : Nat
  name : Nat
  binding : Option Nat := none
  deriving Inhabited, BEq, Repr

/-- `convert(Core.Binding, gr)` is `gr.binding` (`base/runtime_internals.jl:300`). -/
def convertBinding (gr : GlobalRefR) : Except String Nat :=
  match gr.binding with
  | some b => pure b
  | none => jlThrow "UndefRefError"

/-- `invalidate_code_for_globalref!(gr::GlobalRef, invalidated_bpart, new_bpart, new_max_world)`

Julia source: Compiler/src/bindinginvalidations.jl:213-214 @ 66a914b83c971861d1ff169732955a965a517586
```julia
invalidate_code_for_globalref!(gr::GlobalRef, invalidated_bpart::Core.BindingPartition, new_bpart::Core.BindingPartition, new_max_world::UInt) =
    invalidate_code_for_globalref!(convert(Core.Binding, gr), invalidated_bpart, new_bpart, new_max_world)
```
-/
def invalidateCodeForGlobalrefGR (O : Oracle) (BO : BindingInvalidationOracle) (fuel : Nat)
    (gr : GlobalRefR) (invalidatedBpart newBpart : Partition) (newMaxWorld : Nat) :
    RM W (Option (List Nat)) := do
  let b ← liftE (convertBinding gr)
  invalidateCodeForGlobalref O BO fuel b invalidatedBpart newBpart newMaxWorld none

/-- `scan_new_method!(method, world, image_backedges_only)`

Julia source: Compiler/src/bindinginvalidations.jl:216-228 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Reconstruct, for a method whose source this process has not scanned yet, the invalidation
# that a binding change would have triggered had this code been present when it happened.
# Not every access records an edge (one inference left on the runtime path does not), so this
# source scan is what covers them, and it must ask the same question the edge check asks:
# `binding_changed_since_require_world`, not just "was this binding repartitioned".
function scan_new_method!(method::Method, world::UInt, image_backedges_only::Bool)
    isdefined(method, :source) || return
    isa(method.source, MaybeCompressed) || return
    if image_backedges_only && !has_image_globalref(method)
        return
    end
    _scan_method_source!(method, world, image_backedges_only)
end
```
-/
def scanNewMethod (O : Oracle) (method : Nat) (world : Nat) (imageBackedgesOnly : Bool) :
    RM W Unit := do
  let m ← liftE ((← getHeap).method method)
  if m.source.isNone then return
  if imageBackedgesOnly && !m.hasImageGlobalref then return
  scanMethodSource O method world imageBackedgesOnly

/-- An entry of the `internal_methods` vector handed to `insert_backedges`. -/
inductive InternalItem where
  | method (uid : Nat)
  | ci (id : Nat)
  | other
  deriving Inhabited, BEq, Repr

/-- `scan_new_methods!(internal_methods, world, image_backedges_only)`

Julia source: Compiler/src/bindinginvalidations.jl:357-367 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function scan_new_methods!(internal_methods::Vector{Any}, world::UInt, image_backedges_only::Bool)
    if image_backedges_only && generating_output(true)
        # Replacing image bindings is forbidden during incremental precompilation - skip backedge insertion
        return
    end
    for method in internal_methods
        if isa(method, Method)
            scan_new_method!(method, world, image_backedges_only)
        end
    end
end
```
-/
def scanNewMethods (O : Oracle) (internal : List InternalItem) (world : Nat)
    (imageBackedgesOnly : Bool) : RM W Unit := do
  if imageBackedgesOnly && (← getHeap).generatingOutputIncremental then return
  scanEach internal
where
  /-- The loop over `internal_methods`, keeping the `Method` items. -/
  scanEach : List InternalItem → RM W Unit
    | [] => pure ()
    | .method m :: rest => do
      scanNewMethod O m world imageBackedgesOnly
      scanEach rest
    | _ :: rest => scanEach rest

/-- `names_main(method)`

Julia source: Compiler/src/bindinginvalidations.jl:247-250 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# All images depend on `Main`. Scan methods that reference it at load time,
# since changes to its bindings do not trigger image scans.
names_main(method::Method) = method.module === Core.Main || !isa(method.source, String) ||
    ccall(:jl_method_has_root, Cint, (Any, Any), method, Core.Main) != 0
```
-/
def namesMain (m : MethodR) : Bool := m.moduleIsMain || !m.sourceIsString || m.hasMainRoot

/-- `defers_image_scan(method, world)`

Julia source: Compiler/src/bindinginvalidations.jl:252-260 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Return whether the scan can be deferred, scanning methods that reference `Main` now.
function defers_image_scan(method::Method, world::UInt)
    isdefined(method, :source) || return false
    isa(method.source, MaybeCompressed) || return false
    has_image_globalref(method) || return false
    names_main(method) || return true
    _scan_method_source!(method, world, true)
    return false
end
```
-/
def defersImageScan (O : Oracle) (method : Nat) (world : Nat) : RM W Bool := do
  let m ← liftE ((← getHeap).method method)
  if m.source.isNone then return false
  if !m.hasImageGlobalref then return false
  if !namesMain m then return true
  scanMethodSource O method world true
  return false

/-- `defer_image_scans!(internal_methods, image, world)`. The world counter does not move between
the two reads in the model (no other thread runs).

Julia source: Compiler/src/bindinginvalidations.jl:262-298 @ 66a914b83c971861d1ff169732955a965a517586
```julia
# Defer scans for this image's methods and methods from earlier images with code in this image.
# Publish the pending scans before validating code or marking methods as scanned,
# so binding replacement finds them. Recheck for replacements after publishing;
# if a replacement already occurred, scan in full.
function defer_image_scans!(internal_methods::Vector{Any}, image::UInt, world::UInt)
    deferred = Method[]
    for item in internal_methods
        if item isa Method && defers_image_scan(item, world)
            push!(deferred, item)
        end
    end
    earlier = nothing
    for item in internal_methods
        item isa CodeInstance || continue
        method = get_ci_mi(item).def
        method isa Method || continue
        (method.did_scan_source & 0x1) == 0x0 || continue
        external_blob_index(method) == image && continue
        defers_image_scan(method, world) || continue
        earlier === nothing && (earlier = IdSet{Method}())
        method in earlier && continue
        push!(earlier, method)
        push!(deferred, method)
    end
    isempty(deferred) && return
    push_pending_image_scan!(PendingImageScan(image, world, deferred, nothing))
    for method in deferred
        @atomic method.did_scan_source |= 0x1
    end
    ccall(:jl_linkage_blob_deps_replaced_locked, Cint, (Csize_t,), image) == 0 && return
    world = get_world_counter()
    for method in deferred
        _scan_method_source!(method, world, false)
    end
    scan_new_methods!(internal_methods, world, false)
    nothing
end
```
-/
def deferImageScans (O : Oracle) (internal : List InternalItem) (image world : Nat) :
    RM W Unit := do
  let mut deferred : Array Nat := #[]
  for item in internal do
    if let .method m := item then
      if ← defersImageScan O m world then deferred := deferred.push m
  let mut earlier : List Nat := []
  for item in internal do
    let .ci c := item | continue
    let H ← getHeap
    let method := (← liftE (H.miR (← liftE (H.ciR c)).mi)).def_
    let m ← liftE (H.method method)
    if m.didScanSource &&& 0x1 != 0 then continue
    if m.blob == image then continue
    if !(← defersImageScan O method world) then continue
    if earlier.contains method then continue
    earlier := method :: earlier
    deferred := deferred.push method
  if deferred.isEmpty then return
  pushPendingImageScan ⟨image, world, deferred.toList⟩
  for method in deferred do
    let m ← liftE ((← getHeap).method method)
    modifyHeap (·.setMethod { m with didScanSource := m.didScanSource ||| 0x1 })
  if !(← liftE (O.linkageBlobDepsReplaced image)) then return
  let world := (← getHeap).worldCounter
  for method in deferred do
    scanMethodSource O method world false
  scanNewMethods O internal world false

end JuliaLean.Compiler.Reinfer
