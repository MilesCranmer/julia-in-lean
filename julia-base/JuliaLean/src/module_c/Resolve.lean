import JuliaLean.src.module_c.State

/-!
Lookup of a binding partition, and implicit resolution through `using` (`src/module.c`).
-/

namespace JuliaLean.C.Module

/-- Where a new partition goes. `pos` is the number of partitions in front of it, so `pos = 0` means
that `parent` is the binding. `replace` is the partition behind it.

Julia source: src/module.c:50-58 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct implicit_search_gap {
    _Atomic(jl_binding_partition_t *) *insert;
    jl_binding_partition_t *replace;
    jl_value_t *parent;

    size_t min_world;
    size_t max_world;
    size_t inherited_flags;
};
```
-/
structure Gap where
  pos : Nat
  replace : Option Part
  minW : Nat
  maxW : Nat
  inherited : Flags
  deriving DecidableEq, Repr, Inhabited

/-- The search over the chain. When it finds a partition, only `pos`, `replace` and `maxW` of the gap
were updated.

Julia source: src/module.c:60-84 @ 66a914b83c971861d1ff169732955a965a517586
```julia
STATIC_INLINE jl_binding_partition_t *jl_get_binding_partition__(jl_binding_t *b JL_PROPAGATES_ROOT, size_t world, struct implicit_search_gap *gap) JL_GLOBALLY_ROOTED
{
    // Iterate through the list of binding partitions, keeping track of where to insert a new one for an implicit
    // resolution if necessary.
    while (is_some_partition(gap->replace)) {
        size_t replace_min_world = jl_atomic_load_relaxed(&gap->replace->min_world);
        if (world >= replace_min_world)
            break;
        gap->insert = &gap->replace->next;
        gap->max_world = replace_min_world - 1;
        gap->parent = (jl_value_t*)gap->replace;
        // The last partition's `next` is the owning-binding backreference, so
        // `gap->replace` becomes that binding (not a partition) at end-of-chain.
        gap->replace = jl_atomic_load_relaxed(gap->insert);
    }
    if (is_some_partition(gap->replace) && world <= jl_atomic_load_relaxed(&gap->replace->max_world)) {
        return gap->replace;
    }
    gap->min_world = is_some_partition(gap->replace) ? jl_atomic_load_relaxed(&gap->replace->max_world) + 1 : 0;
    if (is_some_partition(gap->replace))
        gap->inherited_flags = gap->replace->kind & PARTITION_MASK_FLAG;
    else
        gap->inherited_flags = 0;
    return NULL;
}
```
-/
def getPartitionAux (world : Nat) : List Part → Gap → Option Part × Gap
  | [], gap => (none, { gap with replace := none, minW := 0, inherited := {} })
  | p :: rest, gap =>
    if world ≥ p.minW then
      if world ≤ p.maxW then (some p, { gap with replace := some p })
      else (none, { gap with replace := some p, minW := p.maxW + 1, inherited := p.flags })
    else getPartitionAux world rest { gap with pos := gap.pos + 1, maxW := p.minW - 1 }

/-- `jl_get_binding_partition_if_present(b, world, gap)`

Julia source: src/module.c:86-95 @ 66a914b83c971861d1ff169732955a965a517586
```julia
STATIC_INLINE jl_binding_partition_t *jl_get_binding_partition_if_present(jl_binding_t *b JL_PROPAGATES_ROOT, size_t world, struct implicit_search_gap *gap)
{
    gap->parent = (jl_value_t*)b;
    gap->insert = &b->partitions;
    gap->replace = jl_atomic_load_relaxed(gap->insert);
    gap->min_world = 0;
    gap->max_world = ~(size_t)0;
    gap->inherited_flags = 0;
    return jl_get_binding_partition__(b, world, gap);
}
```
-/
def getPartitionIfPresent (parts : List Part) (world : Nat) : Option Part × Gap :=
  getPartitionAux world parts
    { pos := 0, replace := none, minW := 0, maxW := typemaxWorld, inherited := {} }

/-- `struct implicit_search_resolution`. `cycle` stands for the kind `PARTITION_FAKE_KIND_CYCLE`. The
module in `debug_only_import_from` is only used in messages and is left out.

Julia source: src/module.c:97-119 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct implicit_search_resolution {
    enum jl_partition_kind ultimate_kind;
    jl_value_t *binding_or_const;
    size_t min_world;
    size_t max_world;
    int saw_cycle;
    int should_be_reexported;  // Set if resolved through a using with JL_MODULE_USING_REEXPORT
    //// Not semantic, but used for reflection.
    // If non-null, the unique module from which this binding was imported
    jl_module_t *debug_only_import_from;
    // If non-null, the unique binding imported. For PARTITION_KIND_IMPLICIT_GLOBAL, always matches binding_or_const.
    // Must have trust_cache = 0.
    jl_binding_t *debug_only_ultimate_binding;
    // Deprecation flags (PARTITION_FLAG_DEPRECATED / _DEPWARN, together with
    // _IMPLICITLY_DEPRECATED to mark their provenance) to set on the resolved
    // partition. A deprecated constant imported through `using` resolves to IMPLICIT_CONST
    // (its value), so -- unlike a deprecated global, whose flag lives on the leaf the depwarn
    // walk reaches -- there is no leaf to carry the deprecation. Recording it here and OR-ing
    // it onto the importer's partition lets the walk (and `isdeprecated`)
    // find it directly on the resolved partition, so access through `using` warns consistently
    // for constants and globals. It is OR-ed together when constants unify.
    size_t deprecation_flags;
};
```
-/
structure Resolution where
  cycle : Bool := false
  kind : Kind := .guard
  restr : Restr := .null
  minW : Nat := 0
  maxW : Nat := typemaxWorld
  sawCycle : Bool := false
  reexported : Bool := false
  /-- `debug_only_ultimate_binding` -/
  ultimate : Option BId := none
  /-- `deprecation_flags` -/
  dep : Flags := {}
  deriving DecidableEq, Repr, Inhabited

/-- `jl_carried_binding_flags(bpart)`

Julia source: src/module.c:123-132 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// Flags to carry over when replacing a partition. Deprecation set by implicit resolution
// belongs to the imported binding, so it does not survive replacement; explicitly set
// deprecation does.
size_t jl_carried_binding_flags(jl_binding_partition_t *bpart) JL_NOTSAFEPOINT
{
    size_t flags = bpart->kind & PARTITION_MASK_FLAG;
    if (flags & PARTITION_FLAG_IMPLICITLY_DEPRECATED)
        flags &= ~DEPWARN_FLAGS;
    return flags;
}
```
-/
def carriedFlags (f : Flags) : Flags := if f.implDeprecated then f.clearDep else f

/-- `update_implicit_resolution(to_update, resolution)`

Julia source: src/module.c:137-190 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void update_implicit_resolution(struct implicit_search_resolution *to_update, struct implicit_search_resolution resolution)
{
    to_update->min_world = WORLDMAX(to_update->min_world, resolution.min_world);
    to_update->max_world = WORLDMIN(to_update->max_world, resolution.max_world);
    to_update->saw_cycle |= resolution.saw_cycle;
    to_update->should_be_reexported |= resolution.should_be_reexported;
    if (resolution.ultimate_kind == PARTITION_FAKE_KIND_CYCLE) {
        // Cycles get ignored. This causes the resolution to only be partial, so we can't
        // cache it. This gets tracked in saw_cycle;
        to_update->saw_cycle = 1;
        return;
    }
    if (resolution.ultimate_kind == PARTITION_KIND_GUARD) {
        // Ignore guard imports
        return;
    }
    if (to_update->ultimate_kind == PARTITION_KIND_GUARD) {
        to_update->ultimate_kind = resolution.ultimate_kind;
        to_update->binding_or_const = resolution.binding_or_const;
        to_update->deprecation_flags = resolution.deprecation_flags;
        to_update->debug_only_import_from = resolution.debug_only_import_from;
        to_update->debug_only_ultimate_binding = resolution.debug_only_ultimate_binding;
        return;
    }
    int same;
    if (resolution.ultimate_kind != to_update->ultimate_kind) {
        same = 0;
    }
    else if (resolution.ultimate_kind == PARTITION_KIND_IMPLICIT_CONST) {
        // Unify constants by `egal`
        same = jl_egal(resolution.binding_or_const, to_update->binding_or_const);
    }
    else {
        same = resolution.binding_or_const == to_update->binding_or_const;
    }
    if (same) {
        // Deprecation is weak: unified constants are deprecated only if every contributing
        // import was (`impstate`/`depimpstate` keep deprecated and non-deprecated resolutions
        // apart, so this only OR-s together same-strength imports).
        to_update->deprecation_flags |= resolution.deprecation_flags;
        if (resolution.debug_only_import_from != to_update->debug_only_import_from) {
            to_update->debug_only_import_from = NULL;
        }
        if (resolution.debug_only_ultimate_binding != to_update->debug_only_ultimate_binding) {
            to_update->debug_only_ultimate_binding = NULL;
        }
        return;
    }
    to_update->ultimate_kind = PARTITION_KIND_FAILED;
    to_update->binding_or_const = NULL;
    to_update->deprecation_flags = 0;
    to_update->debug_only_import_from = NULL;
    to_update->debug_only_ultimate_binding = NULL;
}
```
-/
def updateResolution (t r : Resolution) : Resolution :=
  let t := { t with
    minW := max t.minW r.minW, maxW := min t.maxW r.maxW, sawCycle := t.sawCycle || r.sawCycle,
    reexported := t.reexported || r.reexported }
  if r.cycle then { t with sawCycle := true }
  else if r.kind = .guard then t
  else if t.kind = .guard then
    { t with kind := r.kind, restr := r.restr, dep := r.dep, ultimate := r.ultimate }
  else if r.kind = t.kind ∧ r.restr = t.restr then
    { t with dep := t.dep.or r.dep, ultimate := if r.ultimate = t.ultimate then t.ultimate else none }
  else { t with kind := .failed, restr := .null, dep := {}, ultimate := none }

/-- Set the `min_world` of the partition at position `i` and drop the `drop` partitions after it. -/
def extendAt (parts : List Part) (i : Nat) (minW drop : Nat) : List Part :=
  match parts[i]? with
  | some p => parts.take i ++ { p with minW } :: parts.drop (i + 1 + drop)
  | none => parts

/-- `jl_implicit_import_resolved(b, gap, resolution)`: put the resolution in the gap, or extend a
neighbour that says the same. The model has one thread, so the partition in front of the gap always
starts right behind it. The compare-and-swap at the end only fails when the chain changed since the
gap was computed.

Julia source: src/module.c:192-275 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static jl_binding_partition_t *jl_implicit_import_resolved(jl_binding_t *b, struct implicit_search_gap gap, struct implicit_search_resolution resolution) JL_CANSAFEPOINT
{
    // The deprecation flags come from the resolution (the imported binding), not from the
    // importer's own inherited flags, so a stale deprecation from a prior resolution of this
    // binding does not persist across a re-resolution (e.g. after the source is un-deprecated).
    size_t new_kind = resolution.ultimate_kind | (gap.inherited_flags & ~DEPWARN_FLAGS) | resolution.deprecation_flags;
    // If the resolution indicates this should be reexported, add the implicit export flag
    if (resolution.should_be_reexported) {
        new_kind |= PARTITION_FLAG_IMPLICITLY_EXPORTED;
    }
    size_t new_max_world = gap.max_world < resolution.max_world ? gap.max_world : resolution.max_world;
    size_t new_min_world = gap.min_world > resolution.min_world ? gap.min_world : resolution.min_world;
    jl_binding_partition_t *next = gap.replace;
    if (jl_is_binding_partition(gap.parent)) {
        // Check if we can merge this into the previous binding partition
        jl_binding_partition_t *prev = (jl_binding_partition_t *)gap.parent;
        assert(new_max_world != ~(size_t)0); // It is inconsistent to have a gap with `gap.parent` set, but max_world == ~(size_t)0
        size_t expected_prev_min_world = new_max_world + 1;
        if (prev->restriction == resolution.binding_or_const && prev->kind == new_kind) {
retry:
            if (!jl_atomic_cmpswap(&prev->min_world, &expected_prev_min_world, new_min_world)) {
                if (expected_prev_min_world <= new_min_world) {
                    return prev;
                }
                else if (expected_prev_min_world <= new_max_world) {
                    // Concurrent modification of the partition. However, our lookup is still valid,
                    // so we should still be able to extend the partition.
                    goto retry;
                }
                // There remains a gap - proceed
            } else {
                if (is_some_partition(next)) {
                    size_t next_min_world = jl_atomic_load_relaxed(&next->min_world);
                    expected_prev_min_world = new_min_world;
                    for (;;) {
                        // We've updated the previous partition - check if we've closed a gap
                        size_t next_max_world = jl_atomic_load_relaxed(&next->max_world);
                        if (next_max_world >= expected_prev_min_world-1 && next->kind == new_kind && next->restriction == resolution.binding_or_const) {
                            if (jl_atomic_cmpswap(&prev->min_world, &expected_prev_min_world, next_min_world)) {
                                jl_binding_partition_t *nextnext = jl_atomic_load_relaxed(&next->next);
                                jl_gc_wb(prev, (void*)&prev->next, nextnext);
                                if (!jl_atomic_cmpswap(&prev->next, &next, nextnext)) {
                                    // `next` may have been merged into its subsequent partition - we need to retry
                                    assert(is_some_partition(next));
                                    continue;
                                }
                                // N.B.: This can lose modifications to next->{min_world, next}.
                                // However, those modifications could only have been for another implicit
                                // partition, so we are ok to lose them and recompute them later if necessary.
                            }
                            assert(expected_prev_min_world <= new_min_world);
                        }
                        break;
                    }
                }
                return prev;
            }
        }
    }
    jl_binding_partition_t *new_bpart = new_binding_partition(b);
    jl_atomic_store_relaxed(&new_bpart->max_world, new_max_world);
    new_bpart->kind = new_kind;
    jl_gc_write_fresh(new_bpart, new_bpart->restriction, jl_value_t, resolution.binding_or_const);

    if (is_some_partition(next)) {
        // See if we can merge the next partition into this one
        size_t next_max_world = jl_atomic_load_relaxed(&next->max_world);
        if (next_max_world == new_min_world - 1 && next->kind == new_kind && next->restriction == resolution.binding_or_const) {
            // See above for potentially losing modifications to next.
            new_min_world = jl_atomic_load_acquire(&next->min_world);
            next = jl_atomic_load_relaxed(&next->next);
        }
    }

    jl_atomic_store_relaxed(&new_bpart->min_world, new_min_world);
    if (is_some_partition(next))
        jl_atomic_store_relaxed(&new_bpart->next, next);
    // else `new_bpart` is the last in the chain, so leave its `next` as the
    // owning-binding backreference set by `new_binding_partition`.
    jl_gc_wb(gap.parent, (void*)gap.insert, new_bpart);
    if (!jl_atomic_cmpswap(gap.insert, &gap.replace, new_bpart))
        return NULL;
    return new_bpart;
}
```
-/
def implicitImportResolved (b : BId) (gap : Gap) (r : Resolution) : M (Option Part) := do
  let flags := (gap.inherited.clearDep.or r.dep).or { implExported := r.reexported }
  let newMax := min gap.maxW r.maxW
  let newMin := max gap.minW r.minW
  let parts := (← getBinding b).parts
  let next := gap.replace
  let same (p : Part) : Bool := p.restr = r.restr ∧ p.kind = r.kind ∧ p.flags = flags
  let prev := if gap.pos = 0 then none else parts[gap.pos - 1]?
  if let some prev := prev then
    cAssert (newMax ≠ typemaxWorld) "new_max_world != ~(size_t)0"
    if same prev then
      if prev.minW ≤ newMax + 1 then
        if prev.minW ≠ newMax + 1 ∧ prev.minW ≤ newMin then return some prev
        -- the previous partition now starts at `newMin`. Check if that closes a gap
        match next with
        | some n =>
          if n.maxW ≥ newMin - 1 ∧ same n then
            modifyBinding b fun v => { v with parts := extendAt v.parts (gap.pos - 1) n.minW 1 }
            return some { prev with minW := n.minW }
        | none => pure ()
        modifyBinding b fun v => { v with parts := extendAt v.parts (gap.pos - 1) newMin 0 }
        return some { prev with minW := newMin }
  let id ← freshId
  let (minW, drop) := match next with
    | some n => if n.maxW = newMin - 1 ∧ same n then (n.minW, 1) else (newMin, 0)
    | none => (newMin, 0)
  let p : Part := { id, kind := r.kind, flags, restr := r.restr, minW, maxW := newMax }
  if parts[gap.pos]?.map (·.id) ≠ gap.replace.map (·.id) then return none
  modifyBinding b fun v => { v with parts := v.parts.take gap.pos ++ p :: v.parts.drop (gap.pos + drop) }
  return some p

/-- What the loop over the `using`s carries. -/
structure LoopSt where
  imp : Resolution := {}
  dep : Resolution := {}
  minW : Nat := 0
  maxW : Nat := typemaxWorld
  deriving DecidableEq, Repr, Inhabited

/-- Where following the explicit imports of a used module ends. -/
structure Chase where
  isDeleted : Bool
  b : BId
  part : Option Part
  gap : Gap
  minW : Nat
  maxW : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The `while` loop over explicit imports in `jl_resolve_implicit_import`. -/
def chase (top : List BId) (world : Nat) : Nat → BId → Option Part → Gap → Nat → Nat → M Chase
  | 0, _, _, _, _, _ => throw .outOfBudget
  | fuel + 1, b, part, gap, minW, maxW =>
    match part with
    | none => return { isDeleted := false, b, part, gap, minW, maxW }
    | some p =>
      if p.kind.isImplicit then return { isDeleted := false, b, part, gap, minW, maxW }
      else if top.contains b then return { isDeleted := true, b, part, gap, minW, maxW }
      else if !p.kind.isExplicitImport then return { isDeleted := false, b, part, gap, minW, maxW }
      else
        match p.restr with
        | .binding b' => do
          let (part', gap') := getPartitionIfPresent (← getBinding b').parts world
          chase top world fuel b' part' gap' (max minW p.minW) (min maxW p.maxW)
        | _ => throw (.badAccess "restriction")

/-- What a used binding with the partition `p` provides. `flags` are the flags of the
binding that the search started from. -/
def resolutionOfPartition (p : Part) (tempb : BId) (flags : Flags) (minW maxW : Nat) : Resolution :=
  let dep := flags.dep
  let dep := if dep = {} then dep else { dep with implDeprecated := true }
  let r : Resolution := { minW, maxW, dep }
  match p.kind with
  | .implicitGlobal =>
    { r with kind := .implicitGlobal, restr := p.restr,
             ultimate := match p.restr with | .binding b => some b | _ => none }
  | .global | .declared | .backdatedConst =>
    { r with kind := .implicitGlobal, restr := .binding tempb, ultimate := some tempb }
  | .const | .constImport | .implicitConst =>
    { r with kind := .implicitConst, restr := p.restr, ultimate := some tempb }
  | .failed => { r with kind := .failed, restr := .null, ultimate := some tempb }
  | _ => r

/-- `tempbpart_flags` -/
def flagsAt (part : Option Part) (gap : Gap) : Flags :=
  match part with
  | some p => p.flags
  | none => gap.inherited

/-- The partition, unless it is a cached resolution and the cache is not trusted (`tempbpart_valid`). -/
def usablePartition (trustCache : Bool) (part : Option Part) : Option Part :=
  match part with
  | some p => if trustCache || !p.kind.isImplicit then some p else none
  | none => none

/-- `tembppart_max_world` -/
def lastWorld (valid? : Option Part) (gap : Gap) : Nat :=
  match valid? with
  | some p => p.maxW
  | none => gap.maxW

/-- `tembppart_min_world` -/
def firstWorld (part : Option Part) (gap : Gap) : Nat :=
  match part with
  | some p => max p.minW gap.minW
  | none => gap.minW

/-- What the binding `c.b` of the used module provides. `rec` is the recursive call, `top` the stack of
bindings that are being resolved. `valid?` is its partition, if that can be used without a resolution. -/
def sourceResolution (rec : BId → List BId → M Resolution) (top : List BId) (flags : Flags)
    (valid? : Option Part) (c : Chase) (minW maxW : Nat) : M (Option Resolution) :=
  match valid? with
  | none => do
    let r ← rec c.b top
    if !flags.exported && !r.reexported then return none
    else return some { r with reexported := false }
  | some p => return some (resolutionOfPartition p c.b flags minW maxW)

/-- The end of an iteration of the loop: combine the results, and cache `r` for the used binding. -/
def addSource (useDep : Bool) (c : Chase) (r : Resolution) (ls : LoopSt) : M LoopSt := do
  let ls := if useDep then { ls with dep := updateResolution ls.dep r }
    else { ls with imp := updateResolution ls.imp r }
  if c.part.isNone && !r.sawCycle then
    let _ ← implicitImportResolved c.b c.gap r
  return ls

/-- The part of an iteration of the loop after the explicit imports were followed to `c`. -/
def resolveSource (rec : BId → List BId → M Resolution) (top : List BId)
    (trustCache hasReexports : Bool) (flags : Flags) (reexport : Bool) (c : Chase) (ls : LoopSt) :
    M LoopSt := do
  let valid? := usablePartition trustCache c.part
  let ls := { ls with
    minW := max ls.minW (firstWorld c.part c.gap), maxW := min ls.maxW (lastWorld valid? c.gap) }
  if !flags.isExported && (valid?.isSome || !hasReexports) then return ls
  if ls.imp.kind ≠ .guard ∧ flags.deprecated then return ls
  let useDep : Bool := ls.imp.kind = .guard ∧ flags.deprecated
  if useDep && ls.dep.kind = .failed then return ls
  match ← sourceResolution rec top flags valid? c ls.minW ls.maxW with
  | none => return ls
  | some r => addSource useDep c (if reexport then { r with reexported := true } else r) ls

/-- One iteration of the loop over the `using`s in `jl_resolve_implicit_import`. -/
def resolveUsing (rec : BId → List BId → M Resolution) (fuel : Nat) (name : Nat) (top : List BId)
    (world : Nat) (trustCache : Bool) (u : Using) (ls : LoopSt) : M LoopSt := do
  if u.minW > world then return { ls with maxW := min ls.maxW (u.minW - 1) }
  if u.maxW < world then return { ls with minW := max ls.minW (u.maxW + 1) }
  let ls := { ls with minW := max ls.minW u.minW, maxW := min ls.maxW u.maxW }
  let hasReexports := (← getMod u.mod).hasReexports
  let tempb : BId := ⟨u.mod, name⟩
  if !(← hasBinding tempb) then
    if !hasReexports then return ls
    allocBinding tempb
  let (part, gap) := getPartitionIfPresent (← getBinding tempb).parts world
  let c ← chase top world fuel tempb part gap ls.minW ls.maxW
  let ls := { ls with minW := c.minW, maxW := c.maxW }
  if c.isDeleted then
    return { ls with imp := { ls.imp with sawCycle := true }, dep := { ls.dep with sawCycle := true } }
  resolveSource rec top trustCache hasReexports (flagsAt part gap) u.reexport c ls

/-- The loop over the `using`s, which ends early once the name is ambiguous. -/
def resolveUsings (rec : BId → List BId → M Resolution) (fuel : Nat) (name : Nat) (top : List BId)
    (world : Nat) (trustCache : Bool) : List Using → LoopSt → M LoopSt
  | [], ls => return ls
  | u :: us, ls =>
    if ls.imp.kind = .failed then return ls
    else do
      let ls ← resolveUsing rec fuel name top world trustCache u ls
      resolveUsings rec fuel name top world trustCache us ls

/-- The result of the loop. -/
def LoopSt.finish (ls : LoopSt) : Resolution :=
  let r := if ls.imp.kind = .guard ∧ ls.dep.kind ≠ .guard then ls.dep else ls.imp
  { r with minW := max r.minW ls.minW, maxW := min r.maxW ls.maxW }

/-- `jl_resolve_implicit_import(b, st, world, trust_cache)`

Julia source: src/module.c:286-446 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// find a binding from a module's `usings` list
static struct implicit_search_resolution jl_resolve_implicit_import(jl_binding_t *b, modstack_t *st, size_t world, int trust_cache) JL_CANSAFEPOINT
{
    // First check if we've hit a cycle in this resolution
    if (in_modstack(st, b))
        return (struct implicit_search_resolution){ PARTITION_FAKE_KIND_CYCLE, NULL, 0, ~(size_t)0, 1, 0, NULL, NULL, 0 };

    jl_module_t *m = b->globalref->mod;
    jl_sym_t *var = b->globalref->name;

    modstack_t top = { b, st };
    struct implicit_search_resolution impstate;
    struct implicit_search_resolution depimpstate;
    size_t min_world = 0;
    size_t max_world = ~(size_t)0;
    impstate = depimpstate = (struct implicit_search_resolution){ PARTITION_KIND_GUARD, NULL, min_world, max_world, 0, 0, NULL, NULL, 0 };

    JL_LOCK(&m->lock);
    int i = (int)module_usings_length(m) - 1;
    JL_UNLOCK(&m->lock);
    for (; i >= 0 && impstate.ultimate_kind != PARTITION_KIND_FAILED; --i) {
        JL_LOCK(&m->lock);
        struct _jl_module_using data = *module_usings_getidx(m, i);
        JL_UNLOCK(&m->lock);
        if (data.min_world > world) {
            max_world = WORLDMIN(max_world, data.min_world - 1);
            continue;
        }
        if (data.max_world < world) {
            min_world = WORLDMAX(min_world, data.max_world + 1);
            continue;
        }

        min_world = WORLDMAX(min_world, data.min_world);
        max_world = WORLDMIN(max_world, data.max_world);

        jl_module_t *imp = data.mod;
        uint8_t has_reexports = jl_atomic_load_relaxed(&imp->has_reexports);
        JL_GC_PROMISE_ROOTED(imp);
        jl_binding_t *tempb = jl_get_module_binding(imp, var, 0);
        if (!tempb) {
            // If the binding has never been allocated, it could not have been marked exported, so
            // it is irrelevant for our resolution. We can move on.
            // Exception: if this module has reexports, the binding might be reexported from another module,
            // so we need to create the binding to trigger implicit resolution
            if (!has_reexports)
                continue;
            tempb = jl_get_module_binding(imp, var, 1);  // Create the binding
        }

        struct implicit_search_gap gap;
        jl_binding_partition_t *tempbpart;
        tempbpart = jl_get_binding_partition_if_present(tempb, world, &gap);
        size_t tempbpart_flags = tempbpart ? (tempbpart->kind & PARTITION_MASK_FLAG) : gap.inherited_flags;

        int is_deleted = 0;
        while (tempbpart && !jl_bkind_is_some_implicit(jl_binding_kind(tempbpart))) {
            // If we got back to a binding that is being resolved, this is the definition that
            // `jl_disable_binding` is about to delete.
            is_deleted = in_modstack(&top, tempb);
            if (is_deleted || !jl_bkind_is_some_explicit_import(jl_binding_kind(tempbpart)))
                break;
            max_world = WORLDMIN(max_world, jl_atomic_load_relaxed(&tempbpart->max_world));
            min_world = WORLDMAX(min_world, jl_atomic_load_relaxed(&tempbpart->min_world));

            tempb = (jl_binding_t*)tempbpart->restriction;
            tempbpart = jl_get_binding_partition_if_present(tempb, world, &gap);
        }

        if (is_deleted) {
            // Ignored like any other cycle
            impstate.saw_cycle = depimpstate.saw_cycle = 1;
            continue;
        }

        int tempbpart_valid = tempbpart && (trust_cache || !jl_bkind_is_some_implicit(jl_binding_kind(tempbpart)));
        size_t tembppart_max_world = tempbpart_valid ? jl_atomic_load_relaxed(&tempbpart->max_world) : gap.max_world;
        size_t tembppart_min_world = tempbpart ? WORLDMAX(jl_atomic_load_relaxed(&tempbpart->min_world), gap.min_world) : gap.min_world;

        max_world = WORLDMIN(max_world, tembppart_max_world);
        min_world = WORLDMAX(min_world, tembppart_min_world);

        uint8_t is_any_exported = jl_bpart_is_exported(tempbpart_flags);
        if (!is_any_exported && (tempbpart_valid || !has_reexports)) {
            // Partition not exported - skip.
            continue;
        }

        struct implicit_search_resolution *comparison = &impstate;
        if (impstate.ultimate_kind != PARTITION_KIND_GUARD) {
            if (tempbpart_flags & PARTITION_FLAG_DEPRECATED) {
                // Deprecated, but we already have a non-deprecated binding for this - skip.
                continue;
            }
        } else if (tempbpart_flags & PARTITION_FLAG_DEPRECATED) {
            if (depimpstate.ultimate_kind == PARTITION_KIND_FAILED) {
                // We've already decided that the deprecated bindings are ambiguous, so skip this, but
                // keep going to look for non-deprecated bindings.
                continue;
            }
            comparison = &depimpstate;
        }

        struct implicit_search_resolution imp_resolution = { PARTITION_KIND_GUARD, NULL, min_world, max_world, 0, 0, NULL, NULL, 0 };
        if (!tempbpart_valid) {
            imp_resolution = jl_resolve_implicit_import(tempb, &top, world, trust_cache);
            // imp_resolution is the resolution for import into tempb (which may have been cached for tempb
            // if we're not in a cycle). `imp_resolution.should_be_reexported` indicates whether the binding
            // should be reexported from `imp`, not `m`, so check here.
            if (!(tempbpart_flags & PARTITION_FLAG_EXPORTED) && !imp_resolution.should_be_reexported)
                continue;
            imp_resolution.should_be_reexported = 0;
        } else {
            enum jl_partition_kind kind = jl_binding_kind(tempbpart);
            // Copy the imported binding's deprecation onto the importer's partition,
            // marked implicit so it is dropped again if the partition is replaced.
            imp_resolution.deprecation_flags = tempbpart_flags & DEPWARN_FLAGS;
            if (imp_resolution.deprecation_flags)
                imp_resolution.deprecation_flags |= PARTITION_FLAG_IMPLICITLY_DEPRECATED;
            if (kind == PARTITION_KIND_IMPLICIT_GLOBAL) {
                imp_resolution.binding_or_const = tempbpart->restriction;
                imp_resolution.debug_only_ultimate_binding = (jl_binding_t*)tempbpart->restriction;
                imp_resolution.ultimate_kind = PARTITION_KIND_IMPLICIT_GLOBAL;
            } else if (kind == PARTITION_KIND_GLOBAL || kind == PARTITION_KIND_DECLARED || kind == PARTITION_KIND_BACKDATED_CONST) {
                imp_resolution.binding_or_const = (jl_value_t *)tempb;
                imp_resolution.debug_only_ultimate_binding = tempb;
                imp_resolution.ultimate_kind = PARTITION_KIND_IMPLICIT_GLOBAL;
            } else if (jl_bkind_is_defined_constant(kind)) {
                assert(tempbpart->restriction);
                imp_resolution.binding_or_const = tempbpart->restriction;
                imp_resolution.ultimate_kind = PARTITION_KIND_IMPLICIT_CONST;
                imp_resolution.debug_only_ultimate_binding = tempb;
            } else if (kind == PARTITION_KIND_FAILED) {
                imp_resolution.binding_or_const = NULL;
                imp_resolution.debug_only_ultimate_binding = tempb;
                imp_resolution.ultimate_kind = PARTITION_KIND_FAILED;
            }
        }
        // If this using has the reexport flag, mark that the binding should be reexported
        if (data.flags & JL_MODULE_USING_REEXPORT) {
            imp_resolution.should_be_reexported = 1;
        }
        imp_resolution.debug_only_import_from = imp;
        update_implicit_resolution(comparison, imp_resolution);

        if (!tempbpart && !imp_resolution.saw_cycle) {
            // Independent of whether or not we trust the cache, we have independently computed the implicit resolution
            // for this import, so we can put it in the cache.
            jl_implicit_import_resolved(tempb, gap, imp_resolution);
        }
    }

    if (impstate.ultimate_kind == PARTITION_KIND_GUARD && depimpstate.ultimate_kind != PARTITION_KIND_GUARD) {
        depimpstate.min_world = WORLDMAX(depimpstate.min_world, min_world);
        depimpstate.max_world = WORLDMIN(depimpstate.max_world, max_world);
        return depimpstate;
    }
    impstate.min_world = WORLDMAX(impstate.min_world, min_world);
    impstate.max_world = WORLDMIN(impstate.max_world, max_world);
    return impstate;
}
```
-/
def resolveImplicit (fuel : Nat) (b : BId) (st : List BId) (world : Nat) (trustCache : Bool) :
    M Resolution :=
  match fuel with
  | 0 => throw .outOfBudget
  | n + 1 => do
    if st.contains b then return { cycle := true, sawCycle := true }
    let us := (← getMod b.mod).usings
    let ls ← resolveUsings (fun b' st' => resolveImplicit n b' st' world trustCache) (n + 1) b.name
      (b :: st) world trustCache us.reverse {}
    return ls.finish

/-- `jl_get_binding_partition_(b, parent, insert, world, max_world, st)`, for a search that starts after
`pos` partitions.

Julia source: src/module.c:545-564 @ 66a914b83c971861d1ff169732955a965a517586
```julia
STATIC_INLINE jl_binding_partition_t *jl_get_binding_partition_(jl_binding_t *b JL_PROPAGATES_ROOT, jl_value_t *parent, _Atomic(jl_binding_partition_t *)*insert, size_t world, size_t max_world, modstack_t *st) JL_CANSAFEPOINT JL_GLOBALLY_ROOTED
{
    assert(jl_is_binding(b));
    struct implicit_search_gap gap;
    gap.parent = parent;
    gap.insert = insert;
    gap.inherited_flags = 0;
    gap.min_world = 0;
    gap.max_world = max_world;
    while (1) {
        gap.replace = jl_atomic_load_relaxed(gap.insert);
        jl_binding_partition_t *bpart = jl_get_binding_partition__(b, world, &gap);
        if (bpart)
            return bpart;
        struct implicit_search_resolution resolution = jl_resolve_implicit_import(b, NULL, world, 1);
        jl_binding_partition_t *new_bpart = jl_implicit_import_resolved(b, gap, resolution);
        if (new_bpart)
            return new_bpart;
    }
}
```
-/
def getPartitionFrom (b : BId) (pos : Nat) (world maxW : Nat) : Nat → M Part
  | 0 => throw .outOfBudget
  | fuel + 1 => do
    let (part, gap) := getPartitionAux world ((← getBinding b).parts.drop pos)
      { pos, replace := none, minW := 0, maxW, inherited := {} }
    match part with
    | some p => return p
    | none =>
      let r ← resolveImplicit (fuel + 1) b [] world true
      match ← implicitImportResolved b gap r with
      | some p => return p
      | none => getPartitionFrom b pos world maxW fuel

/-- `jl_get_binding_partition(b, world)`. The shortcut for the newest partition gives the same as the
search.

Julia source: src/module.c:572-578 @ 66a914b83c971861d1ff169732955a965a517586
```julia
jl_binding_partition_t *jl_get_binding_partition(jl_binding_t *b, size_t world) {
    if (!b)
        return NULL;
    // without the frame of the search when the newest partition holds `world`
    jl_binding_partition_t *bpart = jl_get_binding_partition_if_newest(b, world);
    return bpart ? bpart : jl_get_binding_partition_slow(b, world);
}
```
-/
def getPartition (fuel : Nat) (b : BId) (world : Nat) : M Part :=
  getPartitionFrom b 0 world typemaxWorld fuel

/-- `jl_get_binding_partition_with_hint(b, prev, world)`

Julia source: src/module.c:580-585 @ 66a914b83c971861d1ff169732955a965a517586
```julia
jl_binding_partition_t *jl_get_binding_partition_with_hint(jl_binding_t *b, jl_binding_partition_t *prev, size_t world) JL_GLOBALLY_ROOTED {
    // Helper for getting a binding partition for an older world after we've already looked up the partition for a newer world
    assert(b);
    size_t prev_min_world = jl_atomic_load_relaxed(&prev->min_world);
    return jl_get_binding_partition_(b, (jl_value_t*)prev, &prev->next, world, prev_min_world-1, NULL);
}
```
-/
def getPartitionWithHint (fuel : Nat) (b : BId) (prev : Part) (world : Nat) : M Part := do
  let parts := (← getBinding b).parts
  let i := parts.findIdx (·.id = prev.id)
  match parts[i]? with
  | some prev => getPartitionFrom b (i + 1) world (prev.minW - 1) fuel
  | none => throw (.badAccess "hint")

/-- `jl_maybe_reresolve_implicit(b, new_max_world)`

Julia source: src/module.c:448-476 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT jl_binding_partition_t *jl_maybe_reresolve_implicit(jl_binding_t *b, size_t new_max_world) JL_CANSAFEPOINT
{
    struct implicit_search_gap gap;
    while (1) {
        jl_binding_partition_t *bpart = jl_get_binding_partition_if_present(b, new_max_world+1, &gap);
        assert(bpart == jl_atomic_load_relaxed(&b->partitions));
        assert(bpart);
        struct implicit_search_resolution resolution = jl_resolve_implicit_import(b, NULL, new_max_world+1, 0);
        int resolution_unchanged = bpart->restriction == resolution.binding_or_const && jl_binding_kind(bpart) == resolution.ultimate_kind &&
                                   (bpart->kind & DEPWARN_FLAGS) == resolution.deprecation_flags;
        if (resolution_unchanged || resolution.min_world < jl_atomic_load_relaxed(&bpart->min_world)) {
            // If the resolution is unchanged, or nothing that it depends on changed since the bpart was created, we
            // can still keep the bpart. It starts later than the resolution if it replaced a definition that was deleted.
            return bpart;
        }
        assert(resolution.min_world == new_max_world+1 && "Missed an invalidation or bad resolution bounds");
        // Another change in the same world can already have replaced the partition, for example if one `export` has
        // several names. That was not visible yet, so this leaves `bpart` without any worlds.
        size_t expected_max_world = ~(size_t)0;
        if (jl_atomic_cmpswap(&bpart->max_world, &expected_max_world, new_max_world))
        {
            gap.min_world = new_max_world+1;
            gap.inherited_flags = bpart->kind & PARTITION_MASK_FLAG;
            jl_binding_partition_t *new_bpart = jl_implicit_import_resolved(b, gap, resolution);
            if (new_bpart)
                return new_bpart;
        }
    }
}
```
-/
def maybeReresolve (b : BId) (newMax : Nat) : Nat → M Part
  | 0 => throw .outOfBudget
  | fuel + 1 => do
    let (part, gap) := getPartitionIfPresent (← getBinding b).parts (newMax + 1)
    let some p := part | throw (.badAccess "partition")
    cAssert (gap.pos = 0) "bpart == jl_atomic_load_relaxed(&b->partitions)"
    let r ← resolveImplicit (fuel + 1) b [] (newMax + 1) false
    if (p.restr = r.restr ∧ p.kind = r.kind ∧ p.flags.dep = r.dep) ∨ r.minW < p.minW then
      return p
    cAssert (r.minW = newMax + 1) "Missed an invalidation or bad resolution bounds"
    if p.maxW = typemaxWorld then
      let ended := { p with maxW := newMax }
      modifyBinding b fun v => { v with parts := v.parts.set gap.pos ended }
      let gap := { gap with replace := some ended, minW := newMax + 1, inherited := p.flags }
      if let some q ← implicitImportResolved b gap r then return q
    maybeReresolve b newMax fuel

/-- `jl_walk_binding_inplace(bnd, pbpart, world)`

Julia source: src/module.c:487-499 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void jl_walk_binding_inplace(jl_binding_t **bnd, jl_binding_partition_t **pbpart, size_t world) JL_CANSAFEPOINT
{
    jl_binding_partition_t *bpart = *pbpart;
    while (1) {
        enum jl_partition_kind kind = jl_binding_kind(bpart);
        if (!jl_bkind_is_some_binding_import(kind))
            break;
        assert(jl_is_binding(bpart->restriction));
        *bnd = (jl_binding_t*)bpart->restriction;
        bpart = jl_get_binding_partition(*bnd, world);
    }
    *pbpart = bpart;
}
```
-/
def walk (b : BId) (p : Part) (world : Nat) : Nat → M (BId × Part)
  | 0 => throw .outOfBudget
  | fuel + 1 =>
    if !p.kind.isBindingImport then return (b, p)
    else match p.restr with
      | .binding b' => do walk b' (← getPartition (fuel + 1) b' world) world fuel
      | _ => throw (.badAccess "restriction")

/-- `jl_walk_binding_inplace_depwarn`, for the flag `PARTITION_FLAG_DEPWARN`. `found` starts as `false`.

Julia source: src/module.c:501-526 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// Walk imports to the leaf while reporting whether any partition along the way carries a
// deprecation `flag` (`PARTITION_FLAG_DEPWARN` for the access warning, or
// `PARTITION_FLAG_DEPRECATED` for `isdeprecated`), suppressed once an explicit import is
// passed (the `import`/`using: x` site is what should be fixed).
// `skip_initial` leaves `*pbpart` itself out of that report, for a caller that was handed the
// partition and so owns its deprecation: only what the walk reaches from there is reported.
static void jl_walk_binding_inplace_depwarn(jl_binding_t **bnd, jl_binding_partition_t **pbpart, size_t world, size_t flag, int *found, int skip_initial) JL_CANSAFEPOINT
{
    int passed_explicit = 0;
    int skip = skip_initial;
    jl_binding_partition_t *bpart = *pbpart;
    while (1) {
        enum jl_partition_kind kind = jl_binding_kind(bpart);
        if (!passed_explicit && !skip && found)
            *found |= bpart->kind & flag;
        skip = 0;
        if (!jl_bkind_is_some_binding_import(kind))
            break;
        if (kind != PARTITION_KIND_IMPLICIT_GLOBAL)
            passed_explicit = 1;
        assert(jl_is_binding(bpart->restriction)); // as in `jl_walk_binding_inplace`
        *bnd = (jl_binding_t*)bpart->restriction;
        bpart = jl_get_binding_partition(*bnd, world);
    }
    *pbpart = bpart;
}
```
-/
def walkDepwarn (b : BId) (p : Part) (world : Nat) (passedExplicit skip found : Bool) :
    Nat → M (BId × Part × Bool)
  | 0 => throw .outOfBudget
  | fuel + 1 => do
    let found := if !passedExplicit && !skip then found || p.flags.depwarn else found
    if !p.kind.isBindingImport then return (b, p, found)
    else match p.restr with
      | .binding b' =>
        walkDepwarn b' (← getPartition (fuel + 1) b' world) world
          (passedExplicit || p.kind ≠ .implicitGlobal) false found fuel
      | _ => throw (.badAccess "restriction")

end JuliaLean.C.Module
