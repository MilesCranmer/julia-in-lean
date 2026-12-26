import JuliaLean.src.module_c.Invalidate

/-!
Model of the binding partitions of `src/module.c`: how Julia resolves a global name in a module in
each world age, and how a definition, an import, `using`, `export` and a deprecation change that.

The state is in `module_c/State.lean`, lookup and implicit resolution in `module_c/Resolve.lean`, and
the invalidation in `module_c/Invalidate.lean`. This file has the operations that change a binding,
and `Op`, a script language over them for the differential test `difftest/compiler/module.jl`.

Left out: package images and precompilation (`check_safe_newbinding`, `jl_image_binding_replaced`,
`jl_update_loaded_bpart`), the printed warnings, the protection of the builtins of `Core`,
`jl_clear_implicit_imports`, and threads.
-/

namespace JuliaLean.C.Module

/-- `jl_replace_binding_locked2(b, old_bpart, restriction_val, kind, new_world)` for a real kind. In a
running system `jl_typeinf_world` is not 1, so the invalidation always runs.

Julia source: src/module.c:2107-2173 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT jl_binding_partition_t *jl_replace_binding_locked2(jl_binding_t *b,
    jl_binding_partition_t *old_bpart, jl_value_t *restriction_val, size_t kind, size_t new_world)
{
    check_safe_newbinding(b->globalref->mod, b->globalref->name);

    // A primordial constant (a builtin, intrinsic, or core type: a constant binding of `Core`
    // or `Core.Intrinsics` covering world age 1) is assumed immutable by the compiler, which
    // embeds its value directly with no invalidation edge (`world1_const` in the optimizer,
    // `binding_const_world1` in codegen). Flag-only repartitioning (e.g. `export`, depwarn)
    // keeps the kind and value and is permitted; any replacement or deletion that changes
    // them must error here rather than let stale values be embedded.
    // n.b. an implicit import that is resolved again is never primordial.
    if (!jl_bkind_is_some_implicit(jl_binding_kind(old_bpart)) &&
        (((kind ^ old_bpart->kind) & PARTITION_MASK_KIND) != 0 ||
         restriction_val != old_bpart->restriction)) {
        if (jl_binding_primordial_const(b))
            jl_errorf("invalid binding replacement for `%s.%s`: a builtin constant is immutable and cannot be replaced or deleted",
                      jl_symbol_name(b->globalref->mod->name), jl_symbol_name(b->globalref->name));
    }

    // Record binding replacements in system and package images so dependent images
    // use full validation. Exclude `Main`, which check_safe_import_from handles separately.
    if (b->globalref->mod != jl_main_module && jl_image_binding_replaced(b->globalref->mod, new_world)) {
        // During incremental compilation replacement of image bindings is forbidden;
        // We use this to avoid inserting backedges while loading pkgimages.
        // This also follows from check_safe_newbinding's check on `b->globalref->mod`.
        assert(!(jl_options.incremental && jl_generating_output()));
    }

    assert(jl_atomic_load_relaxed(&b->partitions) == old_bpart);
    jl_binding_partition_t *new_bpart = new_binding_partition(b);
    JL_GC_PUSH1(&new_bpart);
    jl_atomic_store_relaxed(&new_bpart->min_world, new_world);
    if ((kind & PARTITION_MASK_KIND) == PARTITION_FAKE_KIND_IMPLICIT_RECOMPUTE) {
        assert(!restriction_val);
        struct implicit_search_resolution resolution = jl_resolve_implicit_import(b, NULL, new_world, 0);
        // Deprecation comes fresh from the resolution (see `jl_implicit_import_resolved`), so
        // mask any prior deprecation out of the carried flags before OR-ing the new one in.
        new_bpart->kind = resolution.ultimate_kind | ((kind & PARTITION_MASK_FLAG) & ~DEPWARN_FLAGS) | resolution.deprecation_flags;
        // If the resolution indicates this should be reexported, add the implicit export flag
        if (resolution.should_be_reexported) {
            new_bpart->kind |= PARTITION_FLAG_IMPLICITLY_EXPORTED;
        }
        jl_gc_write(new_bpart, new_bpart->restriction, jl_value_t, resolution.binding_or_const);
        assert(resolution.min_world <= new_world && resolution.max_world == ~(size_t)0);
        if (new_bpart->kind == old_bpart->kind && new_bpart->restriction == old_bpart->restriction) {
            JL_GC_POP();
            return old_bpart;
        }
    }
    else {
        new_bpart->kind = kind;
        jl_gc_write_fresh(new_bpart, new_bpart->restriction, jl_value_t, restriction_val);
    }
    jl_push_binding_partition(b, old_bpart, new_bpart, new_world);
    JL_GC_POP();

    if (jl_typeinf_world != 1) {
        jl_task_t *ct = jl_current_task;
        size_t last_world = ct->world_age;
        ct->world_age = jl_typeinf_world;
        jl_invalidate_binding_refs(b->globalref, old_bpart, new_bpart, new_world-1);
        ct->world_age = last_world;
    }

    return new_bpart;
}
```
-/
def replaceBinding2 (fuel : Nat) (b : BId) (old : Part) (restr : Restr) (kind : Kind) (flags : Flags)
    (newWorld : Nat) : M Part := do
  cAssert ((← getBinding b).parts.head?.map (·.id) = some old.id) "b->partitions == old_bpart"
  let new : Part :=
    { id := ← freshId, kind, flags, restr, minW := newWorld, maxW := typemaxWorld }
  pushPartition b old new newWorld
  let _ ← invalidateCode fuel b old new (newWorld - 1) []
  return new

/-- `jl_replace_binding_locked(b, old_bpart, restriction_val, kind, new_world)`

Julia source: src/module.c:2099-2105 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT jl_binding_partition_t *jl_replace_binding_locked(jl_binding_t *b,
    jl_binding_partition_t *old_bpart, jl_value_t *restriction_val, enum jl_partition_kind kind, size_t new_world)
{
    // Copy flags from old bpart
    return jl_replace_binding_locked2(b, old_bpart, restriction_val, (size_t)kind | jl_carried_binding_flags(old_bpart),
        new_world);
}
```
-/
def replaceBinding (fuel : Nat) (b : BId) (old : Part) (restr : Restr) (kind : Kind) (newWorld : Nat) :
    M Part :=
  replaceBinding2 fuel b old restr kind (carriedFlags old.flags) newWorld

/-- `jl_replace_binding_locked` with the kind `PARTITION_FAKE_KIND_IMPLICIT_RECOMPUTE` (the first branch
in the source of `replaceBinding2`). -/
def recomputeBinding (fuel : Nat) (b : BId) (old : Part) (newWorld : Nat) : M Part := do
  cAssert ((← getBinding b).parts.head?.map (·.id) = some old.id) "b->partitions == old_bpart"
  let id ← freshId
  let r ← resolveImplicit fuel b [] newWorld false
  cAssert (r.minW ≤ newWorld ∧ r.maxW = typemaxWorld)
    "resolution.min_world <= new_world && resolution.max_world == ~(size_t)0"
  let flags := ((carriedFlags old.flags).clearDep.or r.dep).or { implExported := r.reexported }
  if r.kind = old.kind ∧ flags = old.flags ∧ r.restr = old.restr then return old
  let new : Part := { id, kind := r.kind, flags, restr := r.restr, minW := newWorld, maxW := typemaxWorld }
  pushPartition b old new newWorld
  let _ ← invalidateCode fuel b old new (newWorld - 1) []
  return new

def updatePart (b : BId) (id : Nat) (f : Part → Part) : M Unit :=
  modifyBinding b fun v => { v with parts := v.parts.map fun q => if q.id = id then f q else q }

/-- Whether a new constant is also given to the older worlds: not if the name was ever defined or
imported. -/
def needBackdate (b : BId) (p : Part) : Nat → M Bool
  | 0 => throw .outOfBudget
  | fuel + 1 => do
    if p.kind.isConstant || p.kind = .global || p.kind.isSomeImport then return false
    if p.minW = 0 then return true
    needBackdate b (← getPartition (fuel + 1) b (p.minW - 1)) fuel

/-- Replace the partitions behind the new one by backdated constants. The mask `0xf0`
keeps all flags but `PARTITION_FLAG_IMPLICITLY_DEPRECATED`. -/
def backdate (b : BId) (val : Restr) : M Unit := do
  let s ← get
  let parts := (← getBinding b).parts
  let olds := (parts.drop 1).mapIdx fun i p =>
    { p with id := s.nextId + i, kind := Kind.backdatedConst, restr := val,
             flags := { p.flags with implDeprecated := false } }
  modify fun s => { s with nextId := s.nextId + olds.length }
  modifyBinding b fun v => { v with parts := v.parts.take 1 ++ olds }

/-- `jl_declare_constant_val3(b, mod, var, val, constant_kind, new_world)`. `val` is `null` for a constant
without a value.

Julia source: src/module.c:689-778 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// Precondition: world_counter_lock is held
JL_DLLEXPORT jl_binding_partition_t *jl_declare_constant_val3(
    jl_binding_t *b, jl_module_t *mod, jl_sym_t *var, jl_value_t *val,
    enum jl_partition_kind constant_kind, size_t new_world)
{
    jl_binding_partition_t *new_prev_bpart = NULL;
    JL_GC_PUSH2(&val, &new_prev_bpart);
    if (!b) {
        b = jl_get_module_binding(mod, var, 1);
    }
    jl_binding_partition_t *new_bpart = NULL;
    jl_binding_partition_t *bpart = jl_get_binding_partition(b, new_world);
    while (!new_bpart) {
        enum jl_partition_kind kind = jl_binding_kind(bpart);
        if (jl_bkind_is_some_constant(kind) && !jl_bkind_is_some_implicit(kind)) {
            if (!val) {
                new_bpart = bpart;
                break;
            }
            jl_value_t *old = bpart->restriction;
            JL_GC_PROMISE_ROOTED(old);
            if (val == old || (val && old && jl_egal(val, old))) {
                new_bpart = bpart;
                break;
            }
            // Giving a value to `const x` (declared without one) is not a redefinition
            if (kind != PARTITION_KIND_UNDEF_CONST) {
                // Report the semantic restriction (on closed modules) before the policy one
                check_safe_newbinding(b->globalref->mod, b->globalref->name);
                check_precompile_const_redefinition(b);
            }
        } else if (jl_bkind_is_some_explicit_import(kind) || jl_bkind_is_some_cyclic_import(kind)) {
            jl_errorf("cannot declare %s.%s constant; it was already declared as an import",
                      jl_symbol_name(mod->name), jl_symbol_name(var));
        } else if (kind == PARTITION_KIND_GLOBAL) {
            jl_errorf("cannot declare %s.%s constant; it was already declared global",
                      jl_symbol_name(mod->name), jl_symbol_name(var));
        }
        if (jl_atomic_load_relaxed(&bpart->min_world) == new_world) {
            bpart->kind = constant_kind | jl_carried_binding_flags(bpart);
            jl_gc_write(bpart, bpart->restriction, jl_value_t, val);
            new_bpart = bpart;
        } else {
            new_bpart = jl_replace_binding_locked(b, bpart, val, constant_kind, new_world);
        }
        int need_backdate = new_world && val;
        if (need_backdate) {
            // We will backdate as long as this partition was never explicitly
            // declared const, global, or imported.
            jl_binding_partition_t *prev_bpart = bpart;
            for (;;) {
                enum jl_partition_kind prev_kind = jl_binding_kind(prev_bpart);
                if (jl_bkind_is_some_constant(prev_kind) || prev_kind == PARTITION_KIND_GLOBAL ||
                    jl_bkind_is_some_import(prev_kind)) {
                    need_backdate = 0;
                    break;
                }
                size_t prev_bpart_min_world = jl_atomic_load_relaxed(&prev_bpart->min_world);
                if (prev_bpart_min_world == 0)
                    break;
                prev_bpart = jl_get_binding_partition(b, prev_bpart_min_world - 1);
            }
        }
        // If backdate is required, replace each existing partition by a new one.
        // We can't use one binding to cover the entire range, because we need to
        // keep the flags partitioned.
        if (need_backdate) {
            jl_binding_partition_t *prev_bpart = bpart;
            jl_binding_partition_t *backdate_bpart = new_binding_partition(b);
            new_prev_bpart = backdate_bpart;
            while (1) {
                backdate_bpart->kind = (size_t)PARTITION_KIND_BACKDATED_CONST | (prev_bpart->kind & 0xf0);
                jl_gc_write_fresh(backdate_bpart, backdate_bpart->restriction, jl_value_t, val);
                jl_atomic_store_relaxed(&backdate_bpart->min_world,
                    jl_atomic_load_relaxed(&prev_bpart->min_world));
                jl_atomic_store_relaxed(&backdate_bpart->max_world,
                    jl_atomic_load_relaxed(&prev_bpart->max_world));
                prev_bpart = jl_atomic_load_relaxed(&prev_bpart->next);
                if (!is_some_partition(prev_bpart))
                    break;
                jl_binding_partition_t *next_prev_bpart = new_binding_partition(b);
                jl_gc_write_atomic(backdate_bpart, backdate_bpart->next, jl_binding_partition_t, next_prev_bpart, relaxed);
                backdate_bpart = next_prev_bpart;
            }
            jl_gc_write_atomic(new_bpart, new_bpart->next, jl_binding_partition_t, new_prev_bpart, release);
        }
    }
    JL_GC_POP();
    return new_bpart;
}
```
-/
def declareConstant3 (fuel : Nat) (b : BId) (val : Restr) (kind : Kind) (newWorld : Nat) : M Part := do
  allocBinding b
  let p ← getPartition fuel b newWorld
  if p.kind.isConstant && !p.kind.isImplicit then
    if val = .null then return p
    if val = p.restr then return p
  else if p.kind.isExplicitImport || p.kind.isCyclicImport then
    throw (.jl "cannot declare constant; it was already declared as an import")
  else if p.kind = .global then
    throw (.jl "cannot declare constant; it was already declared global")
  let new ← if p.minW = newWorld then do
      let f (q : Part) : Part := { q with kind, flags := carriedFlags q.flags, restr := val }
      updatePart b p.id f
      pure (f p)
    else replaceBinding fuel b p val kind newWorld
  if newWorld ≠ 0 ∧ val ≠ .null then
    -- the old partition has the new kind already if it was changed in place
    let old := if p.minW = newWorld then new else p
    if ← needBackdate b old fuel then backdate b val
  return new

/-- `jl_declare_constant_val2(b, mod, var, val, constant_kind)`

Julia source: src/toplevel.c:576-589 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT jl_binding_partition_t *jl_declare_constant_val2(
    jl_binding_t *b, jl_module_t *mod, jl_sym_t *var, jl_value_t *val,
    enum jl_partition_kind constant_kind)
{
    JL_GC_PUSH1(&val);
    JL_LOCK(&world_counter_lock);
    size_t new_world = jl_atomic_load_relaxed(&jl_world_counter) + 1;
    jl_binding_partition_t *bpart = jl_declare_constant_val3(b, mod, var, val, constant_kind, new_world);
    if (jl_atomic_load_relaxed(&bpart->min_world) == new_world)
        jl_atomic_store_release(&jl_world_counter, new_world);
    JL_UNLOCK(&world_counter_lock);
    JL_GC_POP();
    return bpart;
}
```
-/
def declareConstant2 (fuel : Nat) (b : BId) (val : Restr) (kind : Kind) : M Part := do
  let newWorld := (← get).world + 1
  let p ← declareConstant3 fuel b val kind newWorld
  if p.minW = newWorld then modify fun s => { s with world := newWorld }
  return p

/-- `jl_declare_constant_val(b, mod, var, val)`

Julia source: src/toplevel.c:591-594 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT jl_binding_partition_t *jl_declare_constant_val(jl_binding_t *b, jl_module_t *mod, jl_sym_t *var, jl_value_t *val)
{
    return jl_declare_constant_val2(b, mod, var, val, val ? PARTITION_KIND_CONST : PARTITION_KIND_UNDEF_CONST);
}
```
-/
def declareConstant (fuel : Nat) (b : BId) (val : Restr) : M Part :=
  declareConstant2 fuel b val (if val = .null then .undefConst else .const)

/-- `jl_declare_global(m, arg, set_type, strong)`. Type `0` is `Any`, and the model compares types with
`=`.

Julia source: src/toplevel.c:292-362 @ 66a914b83c971861d1ff169732955a965a517586
```julia
void jl_declare_global(jl_module_t *m, jl_value_t *arg, jl_value_t *set_type, int strong) {
    // create uninitialized mutable binding for "global x" decl sometimes or probably
    jl_module_t *gm;
    jl_sym_t *gs;
    assert(!jl_is_expr(arg)); // Should have been resolved before this
    if (jl_is_globalref(arg)) {
        gm = jl_globalref_mod(arg);
        gs = jl_globalref_name(arg);
    }
    else {
        assert(jl_is_symbol(arg));
        gm = m;
        gs = (jl_sym_t*)arg;
    }
    JL_LOCK(&world_counter_lock);
    size_t new_world = jl_atomic_load_relaxed(&jl_world_counter) + 1;
    jl_binding_t *b = jl_get_module_binding(gm, gs, 1);
    jl_binding_partition_t *bpart = NULL;
    if (!strong && set_type)
        jl_error("Weak global definitions cannot have types");
    enum jl_partition_kind new_kind = strong ? PARTITION_KIND_GLOBAL : PARTITION_KIND_DECLARED;
    jl_value_t *global_type = set_type;
    if (strong && !global_type)
        global_type = (jl_value_t*)jl_any_type;
    int replaced = 0; // whether a new partition was installed (so the world must be bumped)
    int update_partition = 0;
    int update_in_place = 0;
    bpart = jl_get_binding_partition(b, new_world);
    enum jl_partition_kind kind = jl_binding_kind(bpart);
    if (kind != PARTITION_KIND_GLOBAL) {
        if (jl_bkind_is_some_implicit(kind) || kind == PARTITION_KIND_DECLARED) {
            if (kind != new_kind) {
                check_safe_newbinding(gm, gs);
                update_partition = 1;
                update_in_place = jl_atomic_load_relaxed(&bpart->min_world) == new_world;
            }
        }
        else if (set_type) {
            if (jl_bkind_is_some_constant(kind)) {
                jl_errorf("cannot set type for constant %s.%s.",
                        jl_symbol_name(gm->name), jl_symbol_name(gs));
            }
            else {
                jl_errorf("cannot set type for imported binding %s.%s.",
                        jl_symbol_name(gm->name), jl_symbol_name(gs));
            }
        }
    }
    else if (set_type) {
        jl_value_t *old_ty = bpart->restriction;
        JL_GC_PROMISE_ROOTED(old_ty);
        if (!jl_types_equal(set_type, old_ty)) {
            jl_errorf("cannot set type for global %s.%s. It already has a value or is already set to a different type.",
                    jl_symbol_name(gm->name), jl_symbol_name(gs));
        }
    }

    if (update_partition) {
        if (update_in_place) {
            bpart->kind = new_kind | jl_carried_binding_flags(bpart);
            jl_gc_write(bpart, bpart->restriction, jl_value_t, global_type);
        }
        else {
            jl_replace_binding_locked(b, bpart, global_type, new_kind, new_world);
            replaced = 1;
        }
    }
    if (replaced)
        jl_atomic_store_release(&jl_world_counter, new_world);
    JL_UNLOCK(&world_counter_lock);
}
```
-/
def declareGlobal (fuel : Nat) (b : BId) (setType : Option Nat) (strong : Bool) : M Unit := do
  let newWorld := (← get).world + 1
  allocBinding b
  if !strong && setType.isSome then throw (.jl "Weak global definitions cannot have types")
  let newKind := if strong then Kind.global else .declared
  let type := match setType with
    | some t => Restr.type t
    | none => if strong then .type 0 else .null
  let p ← getPartition fuel b newWorld
  if p.kind ≠ .global then
    if p.kind.isImplicit || p.kind = .declared then
      if p.kind ≠ newKind then
        if p.minW = newWorld then
          updatePart b p.id fun q => { q with kind := newKind, flags := carriedFlags q.flags, restr := type }
        else
          let _ ← replaceBinding fuel b p type newKind newWorld
          modify fun s => { s with world := newWorld }
    else if setType.isSome then
      if p.kind.isConstant then throw (.jl "cannot set type for constant")
      else throw (.jl "cannot set type for imported binding")
  else if setType.isSome ∧ p.restr ≠ type then throw (.jl "cannot set type for global")

/-- `binding_leaf_value(b, bpart, seqcst)`, without the warnings

Julia source: src/module.c:1043-1061 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// What a read of a resolved access means: `bpart` is the leaf it resolved to and `b` the
// binding that owns `bpart`, or NULL to look it up only if needed. `seqcst` selects the
// ordering of the mutable-binding load.
static jl_value_t *binding_leaf_value(jl_binding_t *b, jl_binding_partition_t *bpart, int seqcst) JL_CANSAFEPOINT
{
    enum jl_partition_kind kind = jl_binding_kind(bpart);
    assert(!jl_bkind_is_some_binding_import(kind));
    if (jl_bkind_is_some_guard(kind) || jl_bkind_is_some_cyclic_import(kind))
        return NULL;
    if (jl_bkind_is_some_constant(kind)) {
        if (__unlikely(kind == PARTITION_KIND_BACKDATED_CONST))
            check_backdated_binding(b ? b : jl_binding_partition_owner(bpart), kind);
        return bpart->restriction;
    }
    assert(!jl_bkind_is_some_import(kind));
    if (b == NULL)
        b = jl_binding_partition_owner(bpart);
    return seqcst ? jl_atomic_load(&b->value) : jl_atomic_load_relaxed(&b->value);
}
```
-/
def leafValue (b : BId) (p : Part) : M (Option Restr) := do
  if p.kind.isGuard || p.kind.isCyclicImport then return none
  if p.kind.isConstant then return if p.restr = .null then none else some p.restr
  return (← getBinding b).value.map .val

/-- `jl_get_binding_value_in_world(b, world)`

Julia source: src/module.c:1089-1094 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static NOINLINE jl_value_t *jl_get_binding_value_in_world_slow(jl_binding_t *b, size_t world) JL_CANSAFEPOINT
{
    jl_binding_partition_t *bpart = jl_get_binding_partition(b, world);
    jl_walk_binding_inplace(&b, &bpart, world);
    return binding_leaf_value(b, bpart, 0);
}
```
-/
def bindingValue (fuel : Nat) (b : BId) (world : Nat) : M (Option Restr) := do
  let (b', p) ← walk b (← getPartition fuel b world) world fuel
  leafValue b' p

/-- `eq_bindings(owner, alias, world)`. `ownerb` is any binding: only partitions are compared.

Julia source: src/module.c:1472-1486 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static int eq_bindings(jl_binding_partition_t *owner, jl_binding_t *alias, size_t world) JL_CANSAFEPOINT
{
    jl_binding_t *ownerb = NULL;
    jl_binding_partition_t *alias_bpart = jl_get_binding_partition(alias, world);
    if (owner == alias_bpart)
        return 1;
    jl_walk_binding_inplace(&ownerb, &owner, world);
    jl_walk_binding_inplace(&alias, &alias_bpart, world);
    if (jl_bkind_is_some_constant(jl_binding_kind(owner)) &&
        jl_bkind_is_some_constant(jl_binding_kind(alias_bpart)) &&
        owner->restriction &&
        alias_bpart->restriction == owner->restriction)
        return 1;
    return owner == alias_bpart;
}
```
-/
def eqBindings (fuel : Nat) (ownerb : BId) (owner : Part) (alias : BId) (world : Nat) : M Bool := do
  let ap ← getPartition fuel alias world
  if owner.id = ap.id then return true
  let (_, o) ← walk ownerb owner world fuel
  let (_, a) ← walk alias ap world fuel
  if o.kind.isConstant && a.kind.isConstant && o.restr ≠ .null && a.restr = o.restr then return true
  return o.id = a.id

/-- `jl_is_in_import_cycle(b, bpart, world)`

Julia source: src/module.c:1538-1548 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// Whether `b`, with partition `bpart` in `world`, is part of a cycle of imports.
static int jl_is_in_import_cycle(jl_binding_t *b, jl_binding_partition_t *bpart, size_t world) JL_CANSAFEPOINT
{
    jl_binding_t *leaf = b;
    jl_walk_binding_inplace(&leaf, &bpart, world);
    if (!jl_bkind_is_some_cyclic_import(jl_binding_kind(bpart)))
        return 0;
    // `b` may also just be imported from a binding that is part of a cycle
    jl_binding_t *source = (jl_binding_t*)bpart->restriction;
    return jl_is_imported_from(source, jl_get_binding_partition(source, world), b, world);
}
```
-/
def isInImportCycle (fuel : Nat) (b : BId) (p : Part) (world : Nat) : M Bool := do
  let (_, leaf) ← walk b p world fuel
  if !leaf.kind.isCyclicImport then return false
  let .binding source := leaf.restr | throw (.badAccess "restriction")
  isImportedFrom source (← getPartition fuel source world) b world fuel

/-- `jl_import_skipped(b, bpart, world)`: a deprecated binding with the value `nothing`

Julia source: src/module.c:1488-1492 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// Deprecated bindings assigned to `nothing` are silently not imported (to allow later mutation)
static int jl_import_skipped(jl_binding_t *b, jl_binding_partition_t *bpart, size_t world) JL_CANSAFEPOINT
{
    return (bpart->kind & PARTITION_FLAG_DEPRECATED) && jl_get_binding_value_in_world(b, world) == jl_nothing;
}
```
-/
def importSkipped (fuel : Nat) (b : BId) (p : Part) (world : Nat) : M Bool := do
  if !p.flags.deprecated then return false
  return (← bindingValue fuel b world) = some (.val 0)

/-- `jl_add_binding_backedge(b, edge)`

Julia source: src/module.c:2011-2025 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT void jl_add_binding_backedge(jl_binding_t *b, jl_value_t *edge)
{
    JL_LOCK(&b->globalref->mod->lock);
    if (!b->backedges) {
        jl_gc_write(b, b->backedges, jl_array_t, jl_alloc_vec_any(0));
    } else if (jl_array_len(b->backedges) > 0 &&
               jl_array_ptr_ref(b->backedges, jl_array_len(b->backedges)-1) == edge) {
        // Optimization: Deduplicate repeated insertion of the same edge (e.g. during
        // definition of a method that contains many references to the same global)
        JL_UNLOCK(&b->globalref->mod->lock);
        return;
    }
    jl_array_ptr_1d_push(b->backedges, edge);
    JL_UNLOCK(&b->globalref->mod->lock);
}
```
-/
def addBackedge (b : BId) (edge : Edge) : M Unit :=
  modifyBinding b fun v =>
    if v.backedges.getLast? = some edge then v else { v with backedges := v.backedges ++ [edge] }

/-- `jl_module_import(to, from, asname, s, explici, flags)`. `jl_import_warnings` also walks to the leaf
of the import, which can add partitions.

Julia source: src/module.c:1550-1626 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// NOTE: we use explici since explicit is a C++ keyword
JL_DLLEXPORT void jl_module_import(jl_module_t *to, jl_module_t *from, jl_sym_t *asname, jl_sym_t *s, int explici, size_t flags)
{
    check_safe_import_from(from);
    jl_binding_t *b = jl_get_binding(from, s);
    // Like `using`, this acts on the latest world rather than the caller's world age, which
    // may predate `b` (e.g. if the import statement had to `require` `from` first).
    size_t world = jl_atomic_load_acquire(&jl_world_counter);
    jl_binding_partition_t *bpart = jl_get_binding_partition(b, world);
    if (jl_import_skipped(b, bpart, world))
        return;
    jl_binding_t *bto = jl_get_module_binding(to, asname, 1);
    if (bto == b) {
        // importing a binding on top of itself. harmless.
        jl_import_warnings(to, from, asname, s, b, bpart, world);
        return;
    }

    JL_LOCK(&world_counter_lock);
    size_t new_world = jl_atomic_load_acquire(&jl_world_counter)+1;
    // The world may have changed since the check above
    bpart = jl_get_binding_partition(b, new_world);
    if (jl_import_skipped(b, bpart, new_world)) {
        JL_UNLOCK(&world_counter_lock);
        return;
    }
    jl_import_warnings(to, from, asname, s, b, bpart, new_world);

    jl_binding_partition_t *btopart = jl_get_binding_partition(bto, new_world);
    enum jl_partition_kind btokind = jl_binding_kind(btopart);
    if (jl_bkind_is_some_implicit(btokind) ||
        ((jl_bkind_is_some_explicit_import(btokind) || jl_bkind_is_some_cyclic_import(btokind)) &&
         (eq_bindings(bpart, bto, new_world) || jl_is_in_import_cycle(bto, btopart, new_world)))) {
        // If this is already imported explicitly, the latest import determines the source. It can
        // turn _EXPLICIT into _IMPORTED, but not the other way around.
        int imported = explici != 0 || btokind == PARTITION_KIND_IMPORTED || btokind == PARTITION_KIND_CYCLIC_IMPORTED;
        enum jl_partition_kind new_kind = imported ? PARTITION_KIND_IMPORTED : PARTITION_KIND_EXPLICIT;
        int leads_back = jl_is_imported_from(b, bpart, bto, new_world);
        if (leads_back && !(flags & JL_MODULE_IMPORT_ALLOW_CYCLE) && jl_bkind_is_some_explicit_import(btokind) &&
            !jl_is_in_import_cycle(bto, btopart, new_world)) {
            // `from` got it from here, for example because it is a submodule that adds methods to it. So this
            // refers to what is already imported. Keep the source of that, since `b` would not have one otherwise.
            b = (jl_binding_t*)btopart->restriction;
        }
        else if (leads_back) {
            new_kind = imported ? PARTITION_KIND_CYCLIC_IMPORTED : PARTITION_KIND_CYCLIC_EXPLICIT;
            jl_printf(JL_STDERR,
                      "WARNING: import of %s.%s into %s forms a cycle, since it is itself imported from %s.%s, which is now undefined.\n",
                      jl_symbol_name(from->name), jl_symbol_name(s),
                      jl_symbol_name(to->name),
                      jl_symbol_name(to->name), jl_symbol_name(asname));
        }
        if (new_kind != btokind || (jl_value_t*)b != btopart->restriction) {
            jl_binding_partition_t *new_bpart = jl_replace_binding_locked(bto, btopart, (jl_value_t*)b, new_kind, new_world);
            if (jl_atomic_load_relaxed(&new_bpart->max_world) == ~(size_t)0)
                jl_add_binding_backedge(b, (jl_value_t*)bto);
            jl_atomic_store_release(&jl_world_counter, new_world);
        }
    }
    else if (!eq_bindings(bpart, bto, new_world)) {
        if (jl_bkind_is_some_import(btokind)) {
            // already imported from somewhere else
            jl_printf(JL_STDERR,
                        "WARNING: ignoring conflicting import of %s.%s into %s\n",
                        jl_symbol_name(from->name), jl_symbol_name(s),
                        jl_symbol_name(to->name));
        }
        else {
            // conflict with name owned by destination module
            jl_printf(JL_STDERR,
                        "WARNING: import of %s.%s into %s conflicts with an existing identifier; ignored.\n",
                        jl_symbol_name(from->name), jl_symbol_name(s),
                        jl_symbol_name(to->name));
        }
    }
    JL_UNLOCK(&world_counter_lock);
}
```
-/
def moduleImport (fuel : Nat) (to «from» asname s : Nat) (explici allowCycle : Bool) : M Unit := do
  let b : BId := ⟨«from», s⟩
  allocBinding b
  let world := (← get).world
  let p ← getPartition fuel b world
  if ← importSkipped fuel b p world then return
  let bto : BId := ⟨to, asname⟩
  allocBinding bto
  if bto = b then
    let _ ← walk b p world fuel
    return
  let newWorld := (← get).world + 1
  let p ← getPartition fuel b newWorld
  if ← importSkipped fuel b p newWorld then return
  let _ ← walk b p newWorld fuel
  let tp ← getPartition fuel bto newWorld
  let again ← if tp.kind.isImplicit then pure true
    else if tp.kind.isExplicitImport || tp.kind.isCyclicImport then
      if ← eqBindings fuel b p bto newWorld then pure true
      else isInImportCycle fuel bto tp newWorld
    else pure false
  if again then
    let imported := explici || tp.kind = .imported || tp.kind = .cyclicImported
    let kind := if imported then Kind.imported else .explicit
    let leadsBack ← isImportedFrom b p bto newWorld fuel
    let keep ← if leadsBack && !allowCycle && tp.kind.isExplicitImport then
        not <$> isInImportCycle fuel bto tp newWorld
      else pure false
    let source := if keep then tp.restr else .binding b
    let kind := if !keep && leadsBack then
        if imported then Kind.cyclicImported else .cyclicExplicit
      else kind
    if kind ≠ tp.kind ∨ source ≠ tp.restr then
      let q ← replaceBinding fuel bto tp source kind newWorld
      -- `max_world` is read after the invalidation, which can have replaced the partition again
      let q ← live bto q
      if q.maxW = typemaxWorld then
        if let .binding sb := source then addBackedge sb (.binding bto)
      modify fun st => { st with world := newWorld }

/-- `jl_import_module(ct, m, import, asname)`: `import A`

Julia source: src/module.c:1628-1649 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT void jl_import_module(jl_task_t *ct, jl_module_t *JL_NONNULL m, jl_module_t *import, jl_sym_t *asname)
{
    assert(m);
    jl_sym_t *name = asname ? asname : import->name;
    // TODO: this is a bit race-y with what error message we might print
    jl_binding_t *b = jl_get_module_binding(m, name, 1);
    size_t world = jl_atomic_load_acquire(&jl_world_counter);
    jl_binding_partition_t *bpart = jl_get_binding_partition(b, world);
    enum jl_partition_kind kind = jl_binding_kind(bpart);
    if (!jl_bkind_is_some_implicit(kind) && kind != PARTITION_KIND_DECLARED) {
        // Unlike regular constant declaration, we allow this as long as we eventually end up at a constant.
        jl_walk_binding_inplace(&b, &bpart, world);
        if (jl_bkind_is_some_constant(jl_binding_kind(bpart))) {
            // Already declared (e.g. on another thread) or imported.
            if (bpart->restriction == (jl_value_t*)import)
                return;
        }
        jl_errorf("importing %s into %s conflicts with an existing global",
                    jl_symbol_name(name), jl_symbol_name(m->name));
    }
    jl_declare_constant_val2(b, m, name, (jl_value_t*)import, PARTITION_KIND_CONST_IMPORT);
}
```
-/
def importModule (fuel : Nat) (b : BId) (val : Restr) : M Unit := do
  allocBinding b
  let world := (← get).world
  let p ← getPartition fuel b world
  if !p.kind.isImplicit ∧ p.kind ≠ .declared then
    let (_, leaf) ← walk b p world fuel
    if leaf.kind.isConstant ∧ leaf.restr = val then return
    throw (.jl "importing conflicts with an existing global")
  let _ ← declareConstant2 fuel b val .constImport

/-- The loop over the bindings of the used module in `jl_module_using`. The table is
read again in each iteration, because resolution can add bindings to it. -/
def usingLoop (to «from» newWorld : Nat) (i : Nat) : Nat → M Unit
  | 0 => throw .outOfBudget
  | fuel + 1 => do
    match ((← get).table «from»)[i]? with
    | none => return
    | some b =>
      let p ← getPartition (fuel + 1) b newWorld
      if p.flags.isExported then
        let tob : BId := ⟨to, b.name⟩
        if ← hasBinding tob then
          if let tp :: _ := (← getBinding tob).parts then
            if tp.kind.isImplicit then
              let _ ← recomputeBinding (fuel + 1) tob tp newWorld
      usingLoop to «from» newWorld (i + 1) fuel

/-- `jl_module_using(to, from, flags)`

Julia source: src/module.c:1675-1757 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT void jl_module_using(jl_module_t *to, jl_module_t *from, size_t flags)
{
    if (to == from)
        return;
    check_safe_import_from(from);
    JL_LOCK(&world_counter_lock);
    JL_LOCK(&to->lock);

    // Check if this module is already in the usings list
    size_t existing_idx = (size_t)-1;
    for (size_t i = 0; i < module_usings_length(to); i++) {
        if (from == module_usings_getmod(to, i)) {
            existing_idx = i;
            break;
        }
    }

    size_t new_world = jl_atomic_load_acquire(&jl_world_counter)+1;

    if (existing_idx == (size_t)-1) {
        // Add new using entry
        struct _jl_module_using new_item = {
            .mod = from,
            .min_world = new_world,
            .max_world = ~(size_t)0,
            .flags = flags
        };
        jl_gc_wb_module_usings(to, from);
        arraylist_grow(&to->usings, sizeof(struct _jl_module_using)/sizeof(void*));
        memcpy(&to->usings.items[to->usings.len-4], &new_item, sizeof(struct _jl_module_using));
    } else {
        // Update existing entry to add new flags
        struct _jl_module_using *existing = module_usings_getidx(to, existing_idx);
        // Early out if reexport is already set (strongest form), or if all requested flags are already set
        if ((existing->flags & JL_MODULE_USING_REEXPORT) || (existing->flags & flags) == flags) {
            JL_UNLOCK(&to->lock);
            JL_UNLOCK(&world_counter_lock);
            return;
        }
        existing->flags |= flags;
    }

    // Set has_reexports flag if this is a reexport using
    if (flags & JL_MODULE_USING_REEXPORT) {
        jl_atomic_store_relaxed(&to->has_reexports, 1);
    }

    // Adding a using can change name resolution without replacing an existing binding.
    if (to != jl_main_module)
        jl_image_binding_replaced(to, new_world);

    JL_UNLOCK(&to->lock);

    // Go through all exported bindings. If we have a binding for this in the
    // importing module and it is some import or guard, we need to recompute
    // it.
    jl_svec_t *table = jl_atomic_load_relaxed(&from->bindings);
    for (size_t i = 0; i < jl_svec_len(table); i++) {
        jl_binding_t *b = (jl_binding_t*)jl_svecref(table, i);
        if ((void*)b == jl_nothing)
            break;
        jl_binding_partition_t *frombpart = jl_get_binding_partition(b, new_world);
        if (jl_bpart_is_exported(frombpart->kind)) {
            jl_sym_t *var = b->globalref->name;
            jl_binding_t *tob = jl_get_module_binding(to, var, 0);
            if (tob) {
                jl_binding_partition_t *tobpart = jl_atomic_load_relaxed(&tob->partitions);
                if (tobpart) {
                    enum jl_partition_kind kind = jl_binding_kind(tobpart);
                    if (jl_bkind_is_some_implicit(kind)) {
                        jl_replace_binding_locked(tob, tobpart, NULL, PARTITION_FAKE_KIND_IMPLICIT_RECOMPUTE, new_world);
                    }
                }
            }
        }
        table = jl_atomic_load_relaxed(&from->bindings);
    }

    jl_add_usings_backedge(from, to);

    jl_atomic_store_release(&jl_world_counter, new_world);
    JL_UNLOCK(&world_counter_lock);
}
```
-/
def moduleUsing (fuel : Nat) (to «from» : Nat) (reexport : Bool) : M Unit := do
  if to = «from» then return
  let newWorld := (← get).world + 1
  let m ← getMod to
  match m.usings.findIdx? (·.mod = «from») with
  | none =>
    modifyMod to fun m => { m with usings := m.usings ++
      [{ mod := «from», minW := newWorld, maxW := typemaxWorld, reexport }] }
  | some i =>
    match m.usings[i]? with
    | none => throw (.badAccess "using")
    | some u =>
      if u.reexport || !reexport then return
      modifyMod to fun m => { m with usings := m.usings.modify i fun u => { u with reexport := true } }
  if reexport then modifyMod to fun m => { m with hasReexports := true }
  usingLoop to «from» newWorld 0 fuel
  modifyMod «from» fun m => { m with usingsBackedges := m.usingsBackedges ++ [to] }
  modify fun s => { s with world := newWorld }

/-- `jl_module_public_(from, s, exported, new_world)`

Julia source: src/module.c:1793-1814 @ 66a914b83c971861d1ff169732955a965a517586
```julia
int jl_module_public_(jl_module_t *from, jl_sym_t *s, int exported, size_t new_world)
{
    // caller must hold world_counter_lock
    jl_binding_t *b = jl_get_module_binding(from, s, 1);
    jl_binding_partition_t *bpart = jl_get_binding_partition(b, new_world);
    int was_exported = (bpart->kind & PARTITION_FLAG_EXPORTED) != 0;
    if (jl_atomic_load_relaxed(&b->flags) & BINDING_FLAG_PUBLICP) {
        // check for conflicting declarations
        if (was_exported && !exported)
            jl_errorf("cannot declare %s.%s public; it is already declared exported",
                      jl_symbol_name(from->name), jl_symbol_name(s));
        if (!was_exported && exported)
            jl_errorf("cannot declare %s.%s exported; it is already declared public",
                      jl_symbol_name(from->name), jl_symbol_name(s));
    }
    jl_atomic_fetch_or_relaxed(&b->flags, BINDING_FLAG_PUBLICP);
    if (was_exported != exported) {
        jl_replace_binding_locked2(b, bpart, bpart->restriction, bpart->kind | PARTITION_FLAG_EXPORTED, new_world);
        return 1;
    }
    return 0;
}
```
-/
def modulePublic1 (fuel : Nat) (b : BId) (exported : Bool) (newWorld : Nat) : M Bool := do
  allocBinding b
  let p ← getPartition fuel b newWorld
  let was := p.flags.exported
  if (← getBinding b).publicp then
    if was && !exported then throw (.jl "cannot declare public; it is already declared exported")
    if !was && exported then throw (.jl "cannot declare exported; it is already declared public")
  modifyBinding b fun v => { v with publicp := true }
  if was ≠ exported then
    let _ ← replaceBinding2 fuel b p p.restr p.kind { p.flags with exported := true } newWorld
    return true
  return false

/-- `jl_module_public(from, symbols, nsymbols, exported)`: `export` and `public`. The world also advances
if an error comes after a name that was changed.

Julia source: src/module.c:1816-1839 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// Declare `symbols` in module `from` public or public+exported
JL_DLLEXPORT void jl_module_public(jl_module_t *from, jl_value_t **symbols, size_t nsymbols, int exported)
{
    volatile int any_new = 0;
    JL_LOCK(&world_counter_lock);
    size_t new_world = jl_atomic_load_acquire(&jl_world_counter)+1;
    JL_TRY {
        for (size_t i = 0; i < nsymbols; i++) {
            jl_sym_t *name = (jl_sym_t*)symbols[i];
            JL_TYPECHK(jl_module_public, symbol, (jl_value_t*)name);
            if (jl_module_public_(from, name, exported, new_world))
                any_new = 1;
        }
    }
    JL_CATCH {
        if (any_new)
            jl_atomic_store_release(&jl_world_counter, new_world);
        JL_UNLOCK(&world_counter_lock);
        jl_rethrow();
    }
    if (any_new)
        jl_atomic_store_release(&jl_world_counter, new_world);
    JL_UNLOCK(&world_counter_lock);
}
```
-/
def modulePublic (fuel : Nat) (m : Nat) (names : List Nat) (exported : Bool) : M Unit := do
  let newWorld := (← get).world + 1
  go newWorld names false
where
  bump (newWorld : Nat) (anyNew : Bool) : M Unit :=
    if anyNew then modify fun s => { s with world := newWorld } else pure ()
  go (newWorld : Nat) : List Nat → Bool → M Unit
    | [], anyNew => bump newWorld anyNew
    | s :: rest, anyNew => do
      let new ← tryCatch (modulePublic1 fuel ⟨m, s⟩ exported newWorld)
        fun e => do bump newWorld anyNew; throw e
      go newWorld rest (anyNew || new)

/-- `jl_module_set_visibility(m, var, state)`: `Base.set_binding_visibility!`

Julia source: src/module.c:2254-2282 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// Select the declared visibility of a binding:
//   0=none (neither), 1=public, 2=export
// The exported flag is world-versioned (it lives in the binding partition and
// gates implicit resolution through `using`), so clearing it creates a new
// partition and invalidates dependent code. The public flag is world-agnostic
// (it lives on the binding). Unlike the `export`/`public` keyword path
// (jl_module_public_), this both raises and lowers the state, so it does not
// enforce the public-vs-exported conflict.
JL_DLLEXPORT void jl_module_set_visibility(jl_module_t *m, jl_sym_t *var, int state)
{
    int want_exported = state == 2;
    int want_public = state >= 1;
    jl_binding_t *b = jl_get_module_binding(m, var, 1);
    JL_LOCK(&world_counter_lock);
    size_t new_world = jl_atomic_load_acquire(&jl_world_counter)+1;
    jl_binding_partition_t *old_bpart = jl_get_binding_partition(b, new_world);
    int was_exported = (old_bpart->kind & PARTITION_FLAG_EXPORTED) != 0;
    if (was_exported != want_exported) {
        size_t new_kind = want_exported ? (old_bpart->kind | PARTITION_FLAG_EXPORTED) :
                                          (old_bpart->kind & ~(size_t)PARTITION_FLAG_EXPORTED);
        jl_replace_binding_locked2(b, old_bpart, old_bpart->restriction, new_kind, new_world);
        jl_atomic_store_release(&jl_world_counter, new_world);
    }
    JL_UNLOCK(&world_counter_lock);
    if (want_public)
        jl_atomic_fetch_or_relaxed(&b->flags, BINDING_FLAG_PUBLICP);
    else
        jl_atomic_fetch_and_relaxed(&b->flags, (uint8_t)~BINDING_FLAG_PUBLICP);
}
```
-/
def setVisibility (fuel : Nat) (b : BId) (state : Nat) : M Unit := do
  allocBinding b
  let newWorld := (← get).world + 1
  let p ← getPartition fuel b newWorld
  let want : Bool := state = 2
  if p.flags.exported ≠ want then
    let _ ← replaceBinding2 fuel b p p.restr p.kind { p.flags with exported := want } newWorld
    modify fun s => { s with world := newWorld }
  modifyBinding b fun v => { v with publicp := state ≥ 1 }

/-- `jl_deprecate_binding(m, var, flag)`

Julia source: src/module.c:2233-2252 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// set the deprecated flag for a binding:
//   0=not deprecated, 1=renamed, 2=moved to another package
JL_DLLEXPORT void jl_deprecate_binding(jl_module_t *m, jl_sym_t *var, int flag) JL_CANSAFEPOINT
{
    jl_binding_t *b = jl_get_binding(m, var);
    size_t new_flags = flag == 1 ? PARTITION_FLAG_DEPRECATED | PARTITION_FLAG_DEPWARN :
                       flag == 2 ? PARTITION_FLAG_DEPRECATED :
                                   0;
    JL_LOCK(&world_counter_lock);
    size_t new_world = jl_atomic_load_acquire(&jl_world_counter)+1;
    jl_binding_partition_t *old_bpart = jl_get_binding_partition(b, new_world);
    if ((old_bpart->kind & DEPWARN_FLAGS) == new_flags) {
        JL_UNLOCK(&world_counter_lock);
        return;
    }
    jl_replace_binding_locked2(b, old_bpart, old_bpart->restriction,
        (old_bpart->kind & ~DEPWARN_FLAGS) | new_flags, new_world);
    jl_atomic_store_release(&jl_world_counter, new_world);
    JL_UNLOCK(&world_counter_lock);
}
```
-/
def deprecateBinding (fuel : Nat) (b : BId) (flag : Nat) : M Unit := do
  allocBinding b
  let new : Flags := { deprecated := flag = 1 ∨ flag = 2, depwarn := flag = 1 }
  let newWorld := (← get).world + 1
  let p ← getPartition fuel b newWorld
  if p.flags.dep = new then return
  let _ ← replaceBinding2 fuel b p p.restr p.kind (p.flags.clearDep.or new) newWorld
  modify fun s => { s with world := newWorld }

/-- `jl_disable_binding(gr)`: `Base.delete_binding`

Julia source: src/module.c:2203-2222 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT void jl_disable_binding(jl_globalref_t *gr) JL_CANSAFEPOINT
{
    jl_binding_t *b = gr->binding;
    assert(b);

    JL_LOCK(&world_counter_lock);
    size_t new_world = jl_atomic_load_relaxed(&jl_world_counter) + 1;
    jl_binding_partition_t *bpart = jl_get_binding_partition(b, new_world);

    if (jl_bkind_is_some_implicit(jl_binding_kind(bpart))) {
        // Nothing to delete: the module neither defines nor explicitly imports this name
        JL_UNLOCK(&world_counter_lock);
        return;
    }

    // Without the definition, the name is again whatever the module's `using`s provide
    jl_replace_binding_locked(b, bpart, NULL, PARTITION_FAKE_KIND_IMPLICIT_RECOMPUTE, new_world);
    jl_atomic_store_release(&jl_world_counter, new_world);
    JL_UNLOCK(&world_counter_lock);
}
```
-/
def disableBinding (fuel : Nat) (b : BId) : M Unit := do
  allocBinding b
  let newWorld := (← get).world + 1
  let p ← getPartition fuel b newWorld
  if p.kind.isImplicit then return
  let _ ← recomputeBinding fuel b p newWorld
  modify fun s => { s with world := newWorld }

/-- `jl_boundp(m, var, allow_import)` in the world `world`

Julia source: src/module.c:1841-1856 @ 66a914b83c971861d1ff169732955a965a517586
```julia
JL_DLLEXPORT int jl_boundp(jl_module_t *m, jl_sym_t *var, int allow_import) // unlike most queries here, this is currently seq_cst
{
    jl_binding_t *b = jl_get_module_binding(m, var, allow_import);
    if (!b)
        return 0;
    jl_binding_partition_t *bpart = jl_get_binding_partition(b, jl_current_task->world_age);
    if (!bpart)
        return 0;
    if (!allow_import) {
        if (!bpart || jl_bkind_is_some_import(jl_binding_kind(bpart)))
            return 0;
    } else {
        jl_walk_binding_inplace(&b, &bpart, jl_current_task->world_age);
    }
    return binding_leaf_boundp(b, bpart);
}
```
-/
def boundp (fuel : Nat) (b : BId) (allowImport : Bool) (world : Nat) : M Bool := do
  if allowImport then allocBinding b
  if !(← hasBinding b) then return false
  let p ← getPartition fuel b world
  if !allowImport ∧ p.kind.isSomeImport then return false
  let (b, p) ← if allowImport then walk b p world fuel else pure (b, p)
  if p.kind.isGlobal then return (← getBinding b).value.isSome
  return p.kind.isDefinedConstant

/-- `jl_get_module_of_binding(m, var)`

Julia source: src/module.c:1003-1017 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// return module of binding
JL_DLLEXPORT jl_module_t *jl_get_module_of_binding(jl_module_t *m, jl_sym_t *var) JL_CANSAFEPOINT
{
    size_t world = jl_current_task->world_age;
    jl_binding_t *b = jl_get_module_binding(m, var, 1);
    jl_binding_partition_t *bpart = jl_get_binding_partition(b, world);
    jl_walk_binding_inplace(&b, &bpart, world);
    if (jl_binding_kind(bpart) == PARTITION_KIND_IMPLICIT_CONST) {
        struct implicit_search_resolution resolution = jl_resolve_implicit_import(b, NULL, world, 0);
        if (!resolution.debug_only_ultimate_binding)
            jl_error("Constant binding was imported from multiple modules");
        b = resolution.debug_only_ultimate_binding;
    }
    return b ? b->globalref->mod : m;
}
```
-/
def moduleOfBinding (fuel : Nat) (b : BId) (world : Nat) : M Nat := do
  allocBinding b
  let (b, p) ← walk b (← getPartition fuel b world) world fuel
  if p.kind = .implicitConst then
    let r ← resolveImplicit fuel b [] world false
    match r.ultimate with
    | some u => return u.mod
    | none => throw (.jl "Constant binding was imported from multiple modules")
  return b.mod

/-- `jl_checked_assignment` of a value to a global that is declared in the newest world, after
`jl_check_binding_currently_writable`. The model only assigns values that fit the type. -/
def assignGlobal (fuel : Nat) (b : BId) (val : Nat) : M Unit := do
  allocBinding b
  let p ← getPartition fuel b (← get).world
  if !p.kind.isGlobal then throw (.jl "not writable")
  modifyBinding b fun v => { v with value := some val }

/-- `jl_maybe_add_binding_backedge(b, edge, for_method)`

Julia source: src/module.c:2027-2045 @ 66a914b83c971861d1ff169732955a965a517586
```julia
// Called for all GlobalRefs found in lowered code. Adds backedges for cross-module
// GlobalRefs.
JL_DLLEXPORT int jl_maybe_add_binding_backedge(jl_binding_t *b, jl_value_t *edge, jl_method_t *for_method)
{
    if (!edge)
        return 0;
    jl_module_t *defining_module = for_method->module;
    // N.B.: The logic for evaluating whether a backedge is required must
    // match the invalidation logic.
    if (b->globalref->mod == defining_module) {
        // No backedge required - invalidation will forward scan
        jl_atomic_fetch_or(&b->flags, BINDING_FLAG_ANY_IMPLICIT_EDGES);
        if (!(jl_atomic_fetch_or(&for_method->did_scan_source, 0x2) & 0x2))
            jl_add_scanned_method(for_method->module, for_method);
        return 1;
    }
    jl_add_binding_backedge(b, (jl_value_t*)edge);
    return 0;
}
```
-/
def maybeAddBackedge (b : BId) (edge : Edge) (m modOfMethod : Nat) : M Unit := do
  if b.mod = modOfMethod then
    modifyBinding b fun v => { v with implicitEdges := true }
    modifyMod modOfMethod fun x =>
      if x.scannedMethods.contains m then x else { x with scannedMethods := x.scannedMethods ++ [m] }
  else addBackedge b edge

/-- Define a method in module `m` that reads `b`. This advances the world. -/
def defineMethod (m : Nat) (b : BId) : M Unit := do
  allocBinding b
  let i := (← get).methods.length
  maybeAddBackedge b (.method i) i m
  modify fun s =>
    { s with methods := s.methods ++ [{ mod := m, ref := b, valid := false }], world := s.world + 1 }

/-- Call method `i` in the newest world. If it has no valid code, `abstract_eval_globalref` looks up the
binding and the worlds in which the access stays the same. The new code only gets a
backedge if the optimizer replaces the read (`resolve_read` in `Compiler/src/optimize.jl`), which it does
not for a method that returns a constant. The backedge of the method covers the other cases.

Julia source: Compiler/src/abstractinterpretation.jl:4351-4362 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function abstract_eval_globalref(interp::AbstractInterpreter, g::GlobalRef, saw_latestworld::Bool, sv::AbsIntState{I}) where {I<:AbstractInterpreter}
    if saw_latestworld
        return RTEffects(Any, Any, generic_getglobal_effects)
    end
    # For inference purposes, we don't particularly care which global partition we end up loading, we
    # only care about its type, but we still narrow `valid_worlds` to the binding's access range.
    # The optimizer would have to narrow to that anyways in order to be valid to optimize this load to a single pointer.
    world = get_inference_world(interp::I)
    valid_worlds, leaf = binding_access_range(g, binding_world_hints(world, sv), false)
    update_valid_age!(sv, world, valid_worlds)
    return abstract_eval_partition_load(interp, leaf)
end
```
-/
def callMethod (fuel : Nat) (i : Nat) : M Unit := do
  let s ← get
  let some m := s.methods[i]? | throw (.badAccess "method")
  if m.valid then return
  let (_, leaf) ← bindingAccessRange fuel m.ref s.world 1 s.world false
  if leaf.part.kind = .global ∨ (leaf.part.kind.isRealConstant ∧ leaf.depwarn) then
    maybeAddBackedge m.ref (.code (← freshId) i) i m.mod
  modify fun s => { s with methods := s.methods.modify i fun x => { x with valid := true } }

/-- One step of a script. -/
inductive Op where
  | addUsing (to «from» : Nat) (reexport : Bool)
  | importName (to «from» asname s : Nat) (explici allowCycle : Bool)
  | importMod (b : BId) (val : Nat)
  | constant (b : BId) (val : Option Nat)
  | declGlobal (b : BId) (type : Option Nat) (strong : Bool)
  | assign (b : BId) (val : Nat)
  | declPublic (m : Nat) (names : List Nat) (exported : Bool)
  | visibility (b : BId) (state : Nat)
  | deprecate (b : BId) (flag : Nat)
  | delete (b : BId)
  /-- Look a name up `back` worlds before the newest one. -/
  | lookupName (b : BId) (back : Nat)
  /-- `jl_boundp`, the same way. -/
  | isdefined (b : BId) (allowImport : Bool) (back : Nat)
  | moduleOf (b : BId)
  | method (m : Nat) (b : BId)
  | call (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Run one step. The number is the answer of a query. -/
def Op.run (fuel : Nat) : Op → M Nat
  | .addUsing to f r => do moduleUsing fuel to f r; return 0
  | .importName to f a s e c => do moduleImport fuel to f a s e c; return 0
  | .importMod b v => do importModule fuel b (.val v); return 0
  | .constant b v => do
    let _ ← declareConstant fuel b (match v with | some v => .val v | none => .null)
    return 0
  | .declGlobal b t s => do declareGlobal fuel b t s; return 0
  | .assign b v => do assignGlobal fuel b v; return 0
  | .declPublic m ns e => do modulePublic fuel m ns e; return 0
  | .visibility b s => do setVisibility fuel b s; return 0
  | .deprecate b f => do deprecateBinding fuel b f; return 0
  | .delete b => do disableBinding fuel b; return 0
  | .lookupName b back => do
    allocBinding b
    let _ ← getPartition fuel b ((← get).world - back)
    return 0
  | .isdefined b i back => do return (← boundp fuel b i ((← get).world - back)).toNat
  | .moduleOf b => do return ← moduleOfBinding fuel b (← get).world
  | .method m b => do defineMethod m b; return 0
  | .call i => do callMethod fuel i; return 0

/-- `n` new modules without any `using`, in the world `world`. -/
def St.init (n world : Nat) : St := { mods := List.replicate n {}, world }

/-- Run a script. An error ends its step, and the script goes on, as at the REPL. -/
def runScript (fuel : Nat) : List Op → St → St
  | [], s => s
  | op :: ops, s =>
    match op.run fuel s with
    | .ok _ s | .error _ s => runScript fuel ops s

end JuliaLean.C.Module
