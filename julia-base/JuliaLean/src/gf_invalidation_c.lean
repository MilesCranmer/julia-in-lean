import JuliaLean.src.gf_c

/-!
Invalidation of compiled code by method insertion and deletion (`src/gf.c`). `gf_c.lean` has the
method table itself; this file adds the part that `jlMethodTableActivateWithRecord` and
`jlMethodTableDisable` there leave out: which `CodeInstance`s lose their open world range, and
which `MethodInstance`s lose `METHOD_SIG_LATEST_ONLY`.

A `MethodInstance` or `CodeInstance` is an index into an array of `InvState`. The backedge arrays
are lists without the deleted slots that C leaves in place until it compacts them.

Left out: the dispatch caches (`mt->cache`, with its guard signatures), except that a lookup
sets `METHOD_SIG_LATEST_ONLY` when it adds to them, binding backedges, the
invalidation log, `unspecialized`, the image records (`replaying`, `deferred`), and locks. Missing
backedges are one list: C keys them by the top type name of the signature, only to skip entries
that cannot intersect.
-/

namespace JuliaLean.C

/-- An element of `ci->edges`, as `Compiler/src/stmtinfo.jl` writes it. -/
inductive CallEdge where
  /-- `Core.PossiblyAmbiguous()`, for the lookup that follows it. -/
  | possiblyAmbiguous
  /-- The number of matches of a lookup, negative if they do not cover the call. -/
  | count (n : Int)
  /-- The signature of a lookup, or of an `invoke`. -/
  | sig (t : Val)
  /-- `Core.methodtable`, after the signature of a missing backedge. -/
  | table
  | mi (i : Nat)
  | ci (i : Nat)
  deriving Repr, BEq, Inhabited

/-- `jl_code_instance_t`, keeping what invalidation reads. -/
structure CodeInst where
  mi : Nat
  maxWorld : Nat := worldMax
  edges : List CallEdge := []
  deriving Repr, Inhabited

/-- `jl_method_instance_t`. A backedge is `(invokesig, caller)`. -/
structure MethInst where
  /-- Position of `def.method` in `MethodTable.methods`, or `none` for a method of another table. -/
  method : Option Nat
  /-- `def.method->sig` -/
  defSig : Val
  specTypes : Val
  dispatchStatus : Nat := 0
  backedges : List (Option Val × Nat) := []
  deriving Repr, Inhabited

/-- The compiled code that depends on a method table. -/
structure InvState where
  mis : Array MethInst := #[]
  cis : Array CodeInst := #[]
  /-- `jl_method_table->backedges`: signatures with a missing method, and their callers. -/
  missing : List (Val × List Nat) := []
  deriving Repr, Inhabited

/-- `_invalidate_backedges` with `replaced_ci`, and `invalidate_code_instance`: end the world range
of `ci` and of every caller that has an edge to it.

Julia source: src/gf.c:2305-2335 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void invalidate_code_instance(jl_code_instance_t *replaced, size_t max_world, int depth) JL_CANSAFEPOINT
{
    jl_timing_counter_inc(JL_TIMING_COUNTER_Invalidations, 1);
    if (_jl_debug_method_invalidation) {
        jl_value_t *boxeddepth = NULL;
        JL_GC_PUSH1(&boxeddepth);
        jl_array_ptr_1d_push(_jl_debug_method_invalidation, (jl_value_t*)replaced->def);
        boxeddepth = jl_box_int32(depth);
        jl_array_ptr_1d_push(_jl_debug_method_invalidation, boxeddepth);
        JL_GC_POP();
    }
    //jl_static_show(JL_STDERR, (jl_value_t*)replaced->def);
    jl_method_instance_t *replaced_mi = jl_get_ci_mi(replaced);
    if (!jl_is_method(replaced_mi->def.method))
        return; // shouldn't happen, but better to be safe
    JL_LOCK(&replaced_mi->def.method->writelock);
    size_t replacedmaxworld = jl_atomic_load_relaxed(&replaced->max_world);
    if (replacedmaxworld == ~(size_t)0) {
        assert(jl_atomic_load_relaxed(&replaced->min_world) - 1 <= max_world && "attempting to set illogical world constraints (probable race condition)");
        jl_atomic_store_release(&replaced->max_world, max_world);
        // it will not be compiled for the worlds it was kept for
        jl_drop_deferred_source(replaced);
        // recurse to all backedges to update their valid range also
        _invalidate_backedges(replaced_mi, replaced, max_world, depth + 1);
        // TODO: should we visit all forward edges now and delete ourself from all of those lists too?
    }
    else {
        assert(jl_atomic_load_relaxed(&replaced->max_world) <= max_world);
    }
    JL_UNLOCK(&replaced_mi->def.method->writelock);
}
```

Julia source: src/gf.c:2355-2405 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void _invalidate_backedges(jl_method_instance_t *replaced_mi, jl_code_instance_t *replaced_ci, size_t max_world, int depth) {
    uint8_t recursion_flags = 0;
    jl_array_t *backedges = jl_mi_get_backedges_mutate(replaced_mi, &recursion_flags);
    if (!backedges)
        return;
    // invalidate callers (if any)
    if (!replaced_ci) {
        // We know all backedges are deleted - clear them eagerly
        // Clears both array and flags
        jl_gc_write(replaced_mi, replaced_mi->backedges, jl_array_t, NULL);
        jl_atomic_fetch_and_relaxed(&replaced_mi->flags, ~MI_FLAG_BACKEDGES_ALL);
    }
    JL_GC_PUSH1(&backedges);
    size_t i = 0, l = jl_array_nrows(backedges);
    size_t ins = 0;
    jl_code_instance_t *replaced;
    while (i < l) {
        jl_value_t *invokesig = NULL;
        i = get_next_edge(backedges, i, &invokesig, &replaced);
        if (!replaced) {
            ins = i;
            continue;
        }
        if (replaced_ci) {
            // If we're invalidating a particular codeinstance, only invalidate
            // this backedge it actually has an edge for our codeinstance.
            jl_svec_t *edges = jl_atomic_load_relaxed(&replaced->edges);
            for (size_t j = 0; j < jl_svec_len(edges); ++j) {
                jl_value_t *edge = jl_svecref(edges, j);
                if (edge == (jl_value_t*)replaced_mi || edge == (jl_value_t*)replaced_ci)
                    goto found;
            }
            ins = set_next_edge(backedges, ins, invokesig, replaced);
            continue;
        found:;
            ins = clear_next_edge(backedges, ins, invokesig, replaced);
            jl_atomic_fetch_or(&replaced_mi->flags, MI_FLAG_BACKEDGES_DIRTY);
            /* fallthrough */
        }
        invalidate_code_instance(replaced, max_world, depth);
        if (replaced_ci && !replaced_mi->backedges) {
            // Fast-path early out. If `invalidate_code_instance` invalidated
            // the entire mi via a recursive edge, there's no point to keep
            // iterating - they'll already have been invalidated.
            break;
        }
    }
    if (replaced_ci)
        jl_mi_done_backedges(replaced_mi, recursion_flags);
    JL_GC_POP();
}
```
-/
def invalidateCodeInstance : Nat → InvState → Nat → Nat → CM InvState
  | 0, _, _, _ => outOfBudget
  | n + 1, st, replaced, maxWorld => do
    let ci := st.cis[replaced]!
    if ci.maxWorld != worldMax then return st
    let st := { st with cis := st.cis.set! replaced { ci with maxWorld := maxWorld } }
    let mi := st.mis[ci.mi]!
    let hasEdge := fun (be : Option Val × Nat) =>
      let es := st.cis[be.2]!.edges
      es.contains (.mi ci.mi) || es.contains (.ci replaced)
    let (gone, kept) := mi.backedges.partition hasEdge
    let st := { st with mis := st.mis.set! ci.mi { mi with backedges := kept } }
    gone.foldlM (fun st be => invalidateCodeInstance n st be.2 maxWorld) st

/-- `invalidate_backedges`: every caller of `mi`.

Julia source: src/gf.c:2544-2558 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void invalidate_backedges(jl_method_instance_t *replaced_mi, size_t max_world, const char *why) JL_CANSAFEPOINT
{
    // Reset dispatch_status when method instance is replaced
    JL_LOCK(&replaced_mi->def.method->writelock);
    _invalidate_backedges(replaced_mi, NULL, max_world, 1);
    JL_UNLOCK(&replaced_mi->def.method->writelock);
    if (why && _jl_debug_method_invalidation) {
        jl_array_ptr_1d_push(_jl_debug_method_invalidation, (jl_value_t*)replaced_mi);
        jl_value_t *loctag = jl_cstr_to_string(why);
        JL_GC_PUSH1(&loctag);
        jl_array_ptr_1d_push(_jl_debug_method_invalidation, loctag);
        JL_GC_POP();
    }
    jl_atomic_store_relaxed(&replaced_mi->dispatch_status, 0);
}
```
-/
def invalidateBackedges (n : Nat) (st : InvState) (mi : Nat) (maxWorld : Nat) : CM InvState := do
  let m := st.mis[mi]!
  let st := { st with mis := st.mis.set! mi { m with backedges := [], dispatchStatus := 0 } }
  m.backedges.foldlM (fun st be => invalidateCodeInstance n st be.2 maxWorld) st

/-- The scan of `caller->edges` in `_invalidate_dispatch_backedges` (`src/gf.c:2489-2520`): is there
an edge to `mi`, and is every lookup that led to one marked as possibly ambiguous? `n` bounds the
number of elements left. -/
def allEdgesAmbiguous (st : InvState) (mi : Nat) : Nat → List CallEdge → Bool → Bool → Bool
  | 0, _, _, found => found
  | _, [], _, found => found
  | n + 1, .possiblyAmbiguous :: es, _, found => allEdgesAmbiguous st mi n es true found
  | n + 1, e :: es, ambig, found =>
    let (callees, rest) := match e with
      | .count k => ((es.drop 1).take k.natAbs, (es.drop 1).drop k.natAbs)
      | e => ([e], es)
    let hit := callees.any fun
      | .mi i => i == mi
      | .ci i => st.cis[i]!.mi == mi
      | _ => false
    if hit && !ambig then false
    else allEdgesAmbiguous st mi n rest false (found || hit)

/-- `_invalidate_dispatch_backedges`: the callers of `mi` whose call changes.

Julia source: src/gf.c:2459-2541 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static int _invalidate_dispatch_backedges(jl_method_instance_t *mi, jl_value_t *type, jl_method_t *m,
        jl_method_t *const *d, size_t n, int replaced_dispatch, int ambig,
        size_t max_world, char *morespec) JL_CANSAFEPOINT
{
    uint8_t backedge_recursion_flags = 0;
    jl_array_t *backedges = jl_mi_get_backedges_mutate(mi, &backedge_recursion_flags);
    if (!backedges)
        return 0;
    size_t ib = 0, insb = 0, nb = jl_array_nrows(backedges);
    jl_value_t *invokeTypes = NULL;
    jl_code_instance_t *caller = NULL;
    JL_GC_PUSH2(&caller, &invokeTypes);
    int invalidated_any = 0;
    while (mi->backedges && ib < nb) {
        ib = get_next_edge(backedges, ib, &invokeTypes, &caller);
        if (!caller) {
            insb = ib;
            continue;
        }
        int replaced_edge;
        if (invokeTypes) {
            // n.b. normally we must have mi.specTypes <: invokeTypes <: m.sig (though it might not strictly hold), so we only need to check the other subtypes
            if (jl_egal(invokeTypes, jl_get_ci_mi(caller)->def.method->sig))
                replaced_edge = 0; // if invokeTypes == m.sig, then the only way to change this invoke is to replace the method itself
            else
                replaced_edge = jl_subtype(invokeTypes, type) && is_replacing(ambig, type, m, d, n, invokeTypes, NULL, morespec);
        }
        else {
            replaced_edge = replaced_dispatch;
        }
        if (replaced_edge && invokeTypes == NULL && ambig) {
            // the new method only makes calls to `mi` ambiguous: avoid the invalidation
            // if every edge from `caller` to `mi` is marked as possibly ambiguous
            jl_svec_t *edges = jl_atomic_load_relaxed(&caller->edges);
            size_t nedges = jl_svec_len(edges);
            int found_ambig = 0;
            int edge_ambig = 0;
            for (size_t j = 0; j < nedges; ) {
                jl_value_t *edge = jl_svecref(edges, j);
                if (jl_typetagis(edge, jl_possibly_ambiguous_type)) {
                    edge_ambig = 1;
                    j += 1;
                    continue;
                }
                size_t first = j, n = 1;
                if (jl_is_long(edge)) {
                    ssize_t nmatches = jl_unbox_long(edge);
                    first = j + 2;
                    n = nmatches < 0 ? -nmatches : nmatches;
                }
                for (size_t k = first; k < first + n && k < nedges; k++) {
                    jl_value_t *callee = jl_svecref(edges, k);
                    if (jl_is_code_instance(callee))
                        callee = (jl_value_t*)jl_get_ci_mi((jl_code_instance_t*)callee);
                    if (callee == (jl_value_t*)mi) {
                        if (!edge_ambig)
                            goto must_invalidate;
                        found_ambig = 1;
                    }
                }
                j = first + n;
                edge_ambig = 0;
            }
            if (found_ambig) {
                insb = set_next_edge(backedges, insb, invokeTypes, caller);
                continue;
            }
        must_invalidate:;
        }
        if (replaced_edge) {
            invalidate_code_instance(caller, max_world, 1);
            insb = clear_next_edge(backedges, insb, invokeTypes, caller);
            jl_atomic_fetch_or(&mi->flags, MI_FLAG_BACKEDGES_DIRTY);
            invalidated_any = 1;
        }
        else {
            insb = set_next_edge(backedges, insb, invokeTypes, caller);
        }
    }
    JL_GC_POP();
    jl_mi_done_backedges(mi, backedge_recursion_flags);
    return invalidated_any;
}
```
-/
def invalidateDispatchBackedges (n : Nat) (ops : GfOps) (st : InvState) (mi : Nat) (type : Val)
    (m : Method) (d : Array Method) (replacedDispatch ambig : Bool) (maxWorld : Nat)
    (morespec : Array Bool) : CM InvState := do
  let mut st := st
  let mut kept : List (Option Val × Nat) := []
  for be in st.mis[mi]!.backedges do
    let (invokeTypes, caller) := be
    let replacedEdge ← match invokeTypes with
      | some it =>
        -- if invokeTypes == m.sig, then the only way to change this invoke is to replace the method itself
        if it == st.mis[st.cis[caller]!.mi]!.defSig then pure false
        else if ← ops.subtype it type then isReplacing ops ambig m d it none morespec
        else pure false
      | none => pure replacedDispatch
    let edges := st.cis[caller]!.edges
    if replacedEdge && invokeTypes.isNone && ambig && allEdgesAmbiguous st mi edges.length edges false false then
      -- the new method only makes calls to `mi` ambiguous, which the caller allows for
      kept := kept ++ [be]
    else if replacedEdge then
      st ← invalidateCodeInstance n st caller maxWorld
    else
      kept := kept ++ [be]
  -- The recursion above may have removed further backedges of `mi`.
  let now := st.mis[mi]!
  return { st with mis := st.mis.set! mi { now with backedges := kept.filter now.backedges.contains } }

/-- `invalidate_method_dispatch` with `invalidate_specialization`: the specializations of `m` whose
dispatch the new or deleted method `type` changes.

Julia source: src/gf.c:3518-3538 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void invalidate_specialization(struct activate_env *env, jl_method_instance_t *mi, jl_value_t *type, jl_method_t *m,
                                      jl_method_t *const *d, size_t n, int replaced_dispatch, char ambig, char *morespec,
                                      jl_array_t *oldmi) JL_CANSAFEPOINT
{
    // call invalidate_backedges(mi, max_world, "jl_method_table_insert"), but ignore invoke-type edges
    int invalidatedmi = _invalidate_dispatch_backedges(mi, type, m, d, n, replaced_dispatch, ambig, env->max_world, morespec);
    if (replaced_dispatch) {
        // found that this specialization's dispatch got replaced by the new method
        jl_atomic_store_relaxed(&mi->dispatch_status, 0);
        if (oldmi)
            jl_array_ptr_1d_push(oldmi, (jl_value_t*)mi);
    }
    if (_jl_debug_method_invalidation && invalidatedmi) {
        jl_array_ptr_1d_push(_jl_debug_method_invalidation, (jl_value_t*)mi);
        jl_value_t *loctag = jl_cstr_to_string(env->why);
        JL_GC_PUSH1(&loctag);
        jl_array_ptr_1d_push(_jl_debug_method_invalidation, loctag);
        JL_GC_POP();
    }
    env->invalidated |= invalidatedmi;
}
```

Julia source: src/gf.c:3543-3586 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void invalidate_method_dispatch(struct activate_env *env, jl_method_t *m, jl_value_t *type,
                                       jl_method_t *const *d, size_t n, char ambig, char *morespec,
                                       jl_array_t *oldmi) JL_CANSAFEPOINT
{
    jl_value_t *specs = NULL;
    jl_value_t *isect = NULL;
    jl_value_t *isect2 = NULL;
    JL_GC_PUSH3(&specs, &isect, &isect2);
    _Atomic(jl_method_instance_t*) *data;
    size_t l = method_specializations(m, &specs, &data);
    for (size_t i = 0; i < l; i++) {
        jl_method_instance_t *mi = jl_atomic_load_relaxed(&data[i]);
        if ((jl_value_t*)mi == jl_nothing)
            continue;
        if (jl_type_intersection2(type, mi->specTypes, &isect, &isect2)) {
            // Replacing a method--see if this really was the selected method previously
            // over the intersection (not ambiguous) and the new method will be selected now (morespec).
            // TODO: this only checks pair-wise for ambiguities, but the ambiguities could arise from the interaction of multiple methods
            // and thus might miss a case where we introduce an ambiguity between`.u two existing methods
            // We could instead work to sort this into 3 groups `morespecific .. ambiguous .. lesspecific`, with `type` in ambiguous,
            // such that everything in `morespecific` dominates everything in `ambiguous`, and everything in `ambiguous` dominates everything in `lessspecific`
            // And then compute where each isect falls, and whether it changed group--necessitating invalidation--or not.
            int replaced_dispatch = is_replacing(ambig, type, m, d, n, isect, isect2, morespec);
            invalidate_specialization(env, mi, type, m, d, n, replaced_dispatch, ambig, morespec, oldmi);
        }
        // TODO: do we have any interesting cases left where isect3 is useful
        //jl_value_t *isect3 = NULL;
        //jl_value_t *isect4 = NULL;
        //jl_value_t *isect5 = NULL;
        //JL_GC_PUSH3(&isec3, &isect4, &isect5);
        //isect3 = jl_type_intersection(m->sig, (jl_value_t*)mi->specTypes);
        //jl_type_intersection2(type, isect3, &isect4, &isect5);
        //if (!jl_types_equal(isect, isect4) && (!isect2 || !jl_types_equal(isect2, isect4)) &&
        //    (!isect5 || (!jl_types_equal(isect, isect5) && (!isect2 || !jl_types_equal(isect2, isect5))))) {
        //    jl_(type);
        //    jl_(mi->specTypes);
        //    jl_(m->sig);
        //}
        //JL_GC_POP();
        isect = NULL;
        isect2 = NULL;
    }
    JL_GC_POP();
}
```
-/
def invalidateMethodDispatch (n : Nat) (T : Types) (ops : GfOps) (st : InvState) (m : Method)
    (type : Val) (d : Array Method) (ambig : Bool) (morespec : Array Bool) (maxWorld : Nat) :
    CM InvState := do
  let mut st := st
  for i in [0:st.mis.size] do
    let mi := st.mis[i]!
    if mi.method == some m.uid then
      let (nonempty, isect, isect2) ← jlTypeIntersection2 n T ops type mi.specTypes
      if nonempty then
        let replacedDispatch ← isReplacing ops ambig m d isect isect2 morespec
        st ← invalidateDispatchBackedges n ops st i type m d replacedDispatch ambig maxWorld morespec
        if replacedDispatch then
          st := { st with mis := st.mis.modify i fun mi => { mi with dispatchStatus := 0 } }
  return st

/-- `invalidate_missing_backedges` with `_typename_invalidate_backedges`: the callers for which a
method was missing and now may not be.

Julia source: src/gf.c:2808-2875 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void _typename_invalidate_backedges(jl_typename_t *tn, int explct, void *env0) JL_CANSAFEPOINT
{
    struct _typename_invalidate_backedge *env = (struct _typename_invalidate_backedge*)env0;
    JL_GC_PROMISE_ROOTED(env->type);
    JL_GC_PROMISE_ROOTED(env->isect); // isJuliaType considers jl_value_t** to be a julia object too
    JL_GC_PROMISE_ROOTED(env->isect2); // isJuliaType considers jl_value_t** to be a julia object too
    jl_genericmemory_t *table = (jl_genericmemory_t*)jl_eqtable_get(jl_method_table->backedges, (jl_value_t*)tn, NULL);
    if (table == NULL)
        return;
    _Atomic(jl_value_t*) *tab = (_Atomic(jl_value_t*)*)table->ptr;
    size_t i, na = table->length;
    size_t alive = 0;
    for (i = 0; i < na; i += 2) {
        jl_value_t *backedgetyp = jl_atomic_load_relaxed(&tab[i]);
        jl_value_t *callers = jl_atomic_load_relaxed(&tab[i + 1]);
        if (callers == NULL)
            continue; // empty or deleted slot
        JL_GC_PROMISE_ROOTED(backedgetyp);
        JL_GC_PROMISE_ROOTED(callers);
        int missing = 0;
        if (jl_type_intersection2(backedgetyp, (jl_value_t*)env->type, env->isect, env->isect2)) {
            // See if the intersection was actually already fully
            // covered, but that the new method is ambiguous.
            //  -> no previous method: now there is one, need to update the missing edge
            //  -> one+ previously matching method(s):
            //    -> more specific then all of them: need to update the missing edge
            //      -> some may have been ambiguous: now there is a replacement
            //      -> some may have been called: now there is a replacement (also will be detected in the loop later)
            //    -> less specific or ambiguous with any one of them: can ignore the missing edge (not missing)
            //      -> some may have been ambiguous: still are
            //      -> some may have been called: they may be partly replaced (will be detected in the loop later)
            // c.f. `is_replacing`, which is a similar query, but with an existing method match to compare against
            missing = 1;
            for (size_t j = 0; j < env->n; j++) {
                jl_method_t *m = env->d[j];
                JL_GC_PROMISE_ROOTED(m);
                if (jl_subtype(*env->isect, m->sig) || (*env->isect2 && jl_subtype(*env->isect2, m->sig))) {
                    // We now know that there actually was a previous
                    // method for this part of the type intersection.
                    if (!jl_type_morespecific(env->type, m->sig)) {
                        missing = 0;
                        break;
                    }
                }
            }
        }
        *env->isect = *env->isect2 = NULL;
        if (missing) {
            size_t j, l = jl_array_nrows(callers);
            for (j = 0; j < l; j++) {
                jl_code_instance_t *backedge = (jl_code_instance_t*)jl_array_ptr_ref(callers, j);
                JL_GC_PROMISE_ROOTED(backedge);
                invalidate_code_instance(backedge, env->max_world, 0);
                env->invalidated = 1;
                if (_jl_debug_method_invalidation)
                    jl_array_ptr_1d_push(_jl_debug_method_invalidation, (jl_value_t*)backedgetyp);
            }
            // remove this entry (cf. `jl_eqtable_pop`)
            jl_gc_write_atomic(table, tab[i], jl_value_t, jl_nothing, relaxed); // clear the key
            jl_gc_write_atomic(table, tab[i + 1], jl_value_t, NULL, relaxed); // and the value
        }
        else {
            alive++;
        }
    }
    if (alive == 0)
        jl_eqtable_pop(jl_method_table->backedges, (jl_value_t*)tn, NULL, NULL);
}
```
-/
def invalidateMissingBackedges (n : Nat) (T : Types) (ops : GfOps) (st : InvState) (type : Val)
    (d : Array Method) (maxWorld : Nat) : CM InvState := do
  let mut st := st
  let mut alive : List (Val × List Nat) := []
  for (backedgetyp, callers) in st.missing do
    let (nonempty, isect, isect2) ← jlTypeIntersection2 n T ops backedgetyp type
    let mut missing := nonempty
    if nonempty then
      for m in d do
        let covers ←
          if ← ops.subtype isect m.sig then pure true
          else match isect2 with
            | some i2 => ops.subtype i2 m.sig
            | none => pure false
        if covers then
          -- We now know that there actually was a previous
          -- method for this part of the type intersection.
          if !(← ops.typeMorespecific type m.sig) then
            missing := false
            break
    if missing then
      for c in callers do
        st ← invalidateCodeInstance n st c maxWorld
    else
      alive := alive ++ [(backedgetyp, callers)]
  return { st with missing := alive }

/-- `collect_intersect_visitor`

Julia source: src/gf.c:3673-3682 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static int collect_intersect_visitor(jl_typemap_entry_t *oldentry, struct typemap_intersection_env *closure0) JL_CANSAFEPOINT
{
    struct matches_env *closure = container_of(closure0, struct matches_env, match);
    if (oldentry->func.method != closure->newentry->func.method) {
        if (closure->shadowed == NULL)
            closure->shadowed = (jl_value_t*)jl_alloc_vec_any(0);
        jl_array_ptr_1d_push((jl_array_t*)closure->shadowed, (jl_value_t*)oldentry->func.method);
    }
    return 1;
}
```
-/
def collectIntersectVisitor (mt : MethodTable) (oldentry : TypemapEntry)
    (closure0 : TypemapIntersectionEnv) (env : MatchesEnv) :
    CM (Bool × TypemapIntersectionEnv × MatchesEnv) := do
  let _ := mt
  if oldentry.func != env.newentry.func then
    return (true, closure0, { env with shadowed := env.shadowed ++ [oldentry.func] })
  return (true, closure0, env)

/-- `invalidate_deleted_dispatch`

Julia source: src/gf.c:3686-3703 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static int invalidate_deleted_dispatch(jl_typemap_entry_t *deleted, size_t max_world) JL_CANSAFEPOINT
{
    jl_method_t *method = deleted->func.method;
    jl_value_t *type = method->sig;
    jl_array_t *shadowed = (jl_array_t*)intersect_matches(jl_atomic_load_relaxed(&jl_method_get_table(method)->defs),
            collect_intersect_visitor, deleted, NULL, max_world, (size_t)-1, NULL);
    if (shadowed == NULL)
        return 0;
    struct activate_env env = {max_world, 0, 0, /* .invalidated = */ 0, /* .why = */ "jl_method_table_disable"};
    JL_GC_PUSH1(&shadowed);
    for (size_t j = 0, n = jl_array_nrows(shadowed); j < n; j++) {
        jl_method_t *m = (jl_method_t*)jl_array_ptr_ref(shadowed, j);
        if (!jl_type_morespecific(m->sig, type)) // otherwise m wins wherever both match
            invalidate_method_dispatch(&env, m, type, NULL, 0, 0, NULL, NULL);
    }
    JL_GC_POP();
    return env.invalidated;
}
```
-/
def invalidateDeletedDispatch (n : Nat) (T : Types) (ops : GfOps) (mt : MethodTable)
    (st : InvState) (deleted : TypemapEntry) (maxWorld : Nat) : CM InvState := do
  let type := deleted.sig
  let matchEnv : TypemapIntersectionEnv := {
    type := type, va := sigVarargType type, searchBottom := 0, minValid := maxWorld,
    maxValid := maxWorld, ti := .bottom, env := none, issubty := false, emptinessOnly := true }
  let (_, _, out) ← jlTypemapIntersectionVisitor n T ops mt.defs 0 matchEnv
    { newentry := deleted } (collectIntersectVisitor mt) none
  let mut st := st
  for j in out.shadowed do
    let m := mt.methods[j]!
    if !(← ops.typeMorespecific m.sig type) then -- otherwise m wins wherever both match
      st ← invalidateMethodDispatch n T ops st m type #[] false #[] maxWorld
  return st

/-- `jl_method_table_invalidate`: everything compiled against `replaced`. `deleted` is its method
table entry when it is removed outright.

Julia source: src/gf.c:3026-3070 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void jl_method_table_invalidate(jl_method_t *replaced, size_t max_world, jl_typemap_entry_t *deleted) JL_CANSAFEPOINT
{
    assert(!replaced->is_for_opaque_closure);
    assert(jl_atomic_load_relaxed(&jl_world_counter) == max_world);
    // Invalidate the backedges
    int invalidated = 0;
    jl_value_t *specializations = jl_atomic_load_relaxed(&replaced->specializations);
    JL_GC_PUSH1(&specializations);
    if (!jl_is_svec(specializations))
        specializations = (jl_value_t*)jl_svec1(specializations);
    size_t i, l = jl_svec_len(specializations);
    for (i = 0; i < l; i++) {
        jl_method_instance_t *mi = (jl_method_instance_t*)jl_svecref(specializations, i);
        if ((jl_value_t*)mi != jl_nothing) {
            invalidated = 1;
            invalidate_backedges(mi, max_world, "jl_method_table_disable");
        }
    }

    jl_methtable_t *mt = jl_method_get_table(replaced);
    struct disable_mt_env mt_cache_env;
    mt_cache_env.max_world = max_world;
    mt_cache_env.replaced = replaced;
    _method_table_invalidate(mt->cache, &mt_cache_env);
    if (deleted) {  // xref #63224; ambiguous callees may not leave backedges, so scan the signature edges too
        jl_value_t *isect = NULL, *isect2 = NULL;
        JL_GC_PUSH2(&isect, &isect2);
        jl_methcache_t *mc = jl_method_table->cache;
        JL_LOCK(&mc->writelock);
        struct _typename_invalidate_backedge typename_env = {(jl_value_t*)replaced->sig, &isect, &isect2, NULL, 0, max_world, 0};
        invalidate_missing_backedges(&typename_env);
        JL_UNLOCK(&mc->writelock);
        JL_GC_POP();
        invalidated |= typename_env.invalidated;
        invalidated |= invalidate_deleted_dispatch(deleted, max_world);
    }
    JL_GC_POP();
    if (invalidated && _jl_debug_method_invalidation) {
        jl_array_ptr_1d_push(_jl_debug_method_invalidation, (jl_value_t*)replaced);
        jl_value_t *loctag = jl_cstr_to_string("jl_method_table_disable");
        JL_GC_PUSH1(&loctag);
        jl_array_ptr_1d_push(_jl_debug_method_invalidation, loctag);
        JL_GC_POP();
    }
}
```
-/
def jlMethodTableInvalidate (n : Nat) (T : Types) (ops : GfOps) (mt : MethodTable) (st : InvState)
    (replaced : Method) (maxWorld : Nat) (deleted : Option TypemapEntry) : CM InvState := do
  let mut st := st
  for i in [0:st.mis.size] do
    if st.mis[i]!.method == some replaced.uid then
      st ← invalidateBackedges n st i maxWorld
  match deleted with
  | none => return st
  | some e =>
    st ← invalidateMissingBackedges n T ops st replaced.sig #[] maxWorld
    invalidateDeletedDispatch n T ops mt st e maxWorld

/-- `jl_method_table_insert`, with the invalidations of `jl_method_table_activate_with_record`
(`src/gf.c:3817-3896`) and `activate_against_methods` (`src/gf.c:3597-3671`). -/
def insertInvalidating (n : Nat) (T : Types) (ops : GfOps) (mt : MethodTable) (st : InvState)
    (method : Method) : CM (MethodTable × InvState) := do
  let mt' ← jlMethodTableInsert n T ops mt method
  let method := mt'.methods.back!
  let type := method.sig
  let maxWorld := method.primaryWorld - 1
  let newentry ← jlTypemapAlloc T type [] method.uid method.primaryWorld worldMax
  let (dList, replaced?) ← getIntersectMatches n T ops mt newentry maxWorld []
  let d := (dList.map (mt.methods[·]!)).toArray
  match replaced? with
  | some rep =>
    let st ← jlMethodTableInvalidate n T ops mt st mt.methods[rep.func]! maxWorld none
    return (mt', ← invalidateMissingBackedges n T ops st type #[] maxWorld)
  | none =>
    let mut morespec : Array Bool := #[]
    for m in d do
      morespec := morespec.push (← ops.typeMorespecific m.sig type)
    let mut st := st
    for j in [0:d.size] do
      let m := d[j]!
      if !morespec[j]! then
        let ambig := !(← ops.typeMorespecific type m.sig)
        st ← invalidateMethodDispatch n T ops st m type d ambig morespec maxWorld
    return (mt', ← invalidateMissingBackedges n T ops st type d maxWorld)

/-- `jl_method_table_disable`, with its invalidations. -/
def disableInvalidating (n : Nat) (T : Types) (ops : GfOps) (mt : MethodTable) (st : InvState)
    (method : Method) : CM (MethodTable × InvState) := do
  let entry ← doTypemapSearch n mt method
  let mt' ← jlMethodTableDisable n mt method
  let st ← jlMethodTableInvalidate n T ops mt' st method mt.worldCounter (some entry)
  return (mt', st)

/-- The part of `cache_insert` that sets `METHOD_SIG_LATEST_ONLY`: a lookup of the dispatch tuple
`cachett` in some world found only `definition`, valid from `minValid`, and its result goes into the
dispatch cache for `newmeth`. `guards` is the number of guard signatures. No world is added
meanwhile.

Julia source: src/gf.c:1706-1753 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static void cache_insert(
        jl_methcache_t *mc, _Atomic(jl_typemap_t*) *cache, jl_value_t *parent JL_PROPAGATES_ROOT,
        jl_method_t *definition,
        size_t min_valid, size_t max_valid, size_t current_world,
        jl_tupletype_t *cachett,
        jl_svec_t *guardsigs,
        jl_method_instance_t *newmeth,
        int offs) JL_CANSAFEPOINT
{
    // exact-dispatch lookups (`jl_typemap_entry_assoc_exact`) require datatype sigs
    assert(jl_is_datatype(cachett));
    int unconstrained_max = max_valid == ~(size_t)0;
    if (max_valid > current_world)
        max_valid = current_world;
    jl_typemap_entry_t *newentry = NULL;
    JL_GC_PUSH1(&newentry);
    newentry = jl_typemap_alloc(cachett, guardsigs, (jl_value_t*)newmeth, min_valid, max_valid);
    jl_typemap_insert(cache, parent, newentry, offs);
    if (mc) {
        jl_method_cache_inserted();
        JL_UNLOCK(&mc->writelock); // before acquiring world_counter_lock

        // Only set METHOD_SIG_LATEST_ONLY on method instance if the method-level fact
        // (an empty interference set) does not already cover it, no guards are required,
        // and min_valid == primary_world
        int should_set_dispatch_status = jl_atomic_load_relaxed(&definition->interferences)->length != 0 &&
            (jl_value_t*)cachett == newmeth->specTypes && jl_svec_len(guardsigs) == 0 &&
            min_valid == jl_atomic_load_relaxed(&definition->primary_world) &&
            !(jl_atomic_load_relaxed(&newmeth->dispatch_status) & METHOD_SIG_LATEST_ONLY);

        // Combined trylock for both dispatch_status setting and max_world restoration
        if ((should_set_dispatch_status || unconstrained_max) &&
            jl_atomic_load_relaxed(&jl_world_counter) == current_world) {
            JL_LOCK(&world_counter_lock);
            if (jl_atomic_load_relaxed(&jl_world_counter) == current_world) {
                if (should_set_dispatch_status) {
                    jl_atomic_store_relaxed(&newmeth->dispatch_status, METHOD_SIG_LATEST_ONLY);
                }
                if (unconstrained_max) {
                    jl_atomic_store_relaxed(&newentry->max_world, ~(size_t)0);
                }
            }
            JL_UNLOCK(&world_counter_lock);
        }
    }

    JL_GC_POP();
}
```
-/
def cacheInsertStatus (definition : Method) (newmeth : MethInst) (cachett : Val) (minValid : Nat)
    (guards : Nat := 0) : MethInst :=
  let shouldSetDispatchStatus := !definition.interferences.isEmpty &&
    cachett == newmeth.specTypes && guards == 0 &&
    minValid == definition.primaryWorld &&
    newmeth.dispatchStatus &&& methodSigLatestOnly == 0
  if shouldSetDispatchStatus then { newmeth with dispatchStatus := methodSigLatestOnly } else newmeth

/-- `jl_matching_methods` with the cache insertion at the end of `ml_matches` (`src/gf.c:6231-6246`):
when the call type is a dispatch tuple with one match and no ambiguity, the MethodInstance `mi` of
that match goes through `cache_insert`. The dispatch cache is empty before. With `lim = 0` C can
add to the cache and then return no list, which is left out here. -/
def matchingMethodsCaching (n : Nat) (T : Types) (ops : GfOps) (mt : MethodTable) (st : InvState)
    (types : Val) (lim : Int) (includeAmbiguous : Bool) (world : Nat) (isdispatchtuple : Bool) :
    CM ((Option (List MethodMatch) × Nat × Nat × Bool) × InvState) := do
  let r ← jlMatchingMethods n T ops types mt lim includeAmbiguous world 0 worldMax
  match r with
  | (some [m], lo, _, false) =>
    if isdispatchtuple then
      let mis := st.mis.map fun mi =>
        if mi.method == some m.method.uid && mi.specTypes == types then
          cacheInsertStatus m.method mi types lo
        else mi
      return (r, { st with mis := mis })
    return (r, st)
  | _ => return (r, st)

/-- Add the backedges of a new caller, as `store_backedges` (`Compiler/src/typeinfer.jl`) does with
`ForwardToBackedgeIterator` (`Compiler/src/typeinfer.jl:930-982`). -/
def storeBackedges (st : InvState) (caller : Nat) : List CallEdge → InvState
  | [] => st
  | .count _ :: .sig _ :: es => storeBackedges st caller es
  | .sig t :: .table :: es =>
    storeBackedges { st with missing := addMissing st.missing t } caller es
  | .sig t :: .mi i :: es => storeBackedges (add st (some t) i) caller es
  | .sig t :: .ci i :: es => storeBackedges (add st (some t) st.cis[i]!.mi) caller es
  | .mi i :: es => storeBackedges (add st none i) caller es
  | .ci i :: es => storeBackedges (add st none st.cis[i]!.mi) caller es
  | _ :: es => storeBackedges st caller es
where
  add (st : InvState) (sig : Option Val) (i : Nat) : InvState :=
    { st with mis := st.mis.modify i fun mi => { mi with backedges := mi.backedges ++ [(sig, caller)] } }
  addMissing : List (Val × List Nat) → Val → List (Val × List Nat)
    | [], t => [(t, [caller])]
    | (u, cs) :: rest, t => if u == t then (u, cs ++ [caller]) :: rest else (u, cs) :: addMissing rest t

end JuliaLean.C
