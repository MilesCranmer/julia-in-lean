import JuliaLean.Registry.Types
import JuliaLean.Proofs.src.module_c.Refuted
import JuliaLean.Proofs.src.module_c.Steps
import JuliaLean.Proofs.src.module_c.Termination
import JuliaLean.Proofs.src.module_c.Walk

/-!
Properties of the binding partitions of `src/module.c`. The statements about scripts quantify over all
sequences of the operations `Op`, over the number of modules and over the first world.
-/

namespace JuliaLean.Proofs.src.module_c

open JuliaLean.C.Module JuliaLean.Registry

/-- An `export` or `public` with several names changes a chain more than once in one world. -/
def hasOneName : Op → Bool
  | .declPublic _ names _ => names.length ≤ 1
  | _ => true

/-- Steps without `@reexport`, without `Base.deprecate`, and with one name for each `export`. The known
failures need one of these. -/
def isPlain : Op → Bool
  | .addUsing _ _ reexport => !reexport
  | .deprecate .. => false
  | op => hasOneName op

/-- `LookupOrderIrrelevant` for plain steps. -/
def PlainLookupOrderIrrelevant : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (s s' : St) (b : BId) (x y : Answer),
    ops.all isPlain = true → w + ops.length < typemaxWorld →
    runClean fuel ops (St.init n w) = some s →
    runClean fuel (ops.filter (!isQuery ·)) (St.init n w) = some s' →
    answer fuel s b s.world = some x → answer fuel s' b s'.world = some y → x = y

/-- `NoStaleImport` for plain steps. -/
def PlainNoStaleImport : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (s s' : St) (b : BId) (v : Binding) (p : Part)
    (rest : List Part) (r : Resolution),
    ops.all isPlain = true → w + ops.length < typemaxWorld →
    runClean fuel ops (St.init n w) = some s →
    s.find? b = some v → v.parts = p :: rest → p.maxW = typemaxWorld → p.kind.isImplicit = true →
    resolveImplicit fuel b [] s.world false s = .ok r s' →
    p.kind = r.kind ∧ p.restr = r.restr

/-- `ReadersInvalidated` if each `export` has one name. -/
def PlainReadersInvalidated : Prop :=
  ∀ (fuel n w i : Nat) (ops ops' : List Op) (s s' : St) (m m' : Method') (x y : Load × Option BId),
    (ops ++ ops').all hasOneName = true →
    w + ops.length + ops'.length + 1 < typemaxWorld → .call i ∉ ops' →
    runClean fuel (ops ++ [.call i]) (St.init n w) = some s → runClean fuel ops' s = some s' →
    s.methods[i]? = some m → s'.methods[i]? = some m' → m'.valid = true →
    access fuel s m.ref = some x → access fuel s' m.ref = some y → x = y

/-- In the newest world, an explicit import leads back to itself exactly if it has a cyclic kind. So the
walks over imports end. -/
def ImportCyclesMarked : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (s s' : St) (b src : BId) (v : Binding) (p : Part)
    (rest : List Part) (back : Bool),
    w + ops.length < typemaxWorld → runClean fuel ops (St.init n w) = some s →
    s.find? b = some v → v.parts = p :: rest → p.maxW = typemaxWorld →
    (p.kind.isExplicitImport || p.kind.isCyclicImport) = true → p.restr = .binding src →
    (do isImportedFrom src (← getPartition fuel src s.world) b s.world fuel : M Bool) s = .ok back s' →
    back = p.kind.isCyclicImport

/-- Registry entries of `src/module.c`. -/
def entries : List Entry := [
  { id := "module-partitions-disjoint", juliaFile := "src/module.c",
    juliaFns := ["jl_implicit_import_resolved", "jl_get_binding_partition", "jl_replace_binding_locked",
      "jl_maybe_reresolve_implicit", "jl_declare_constant_val3"],
    statement := "After any script of definitions, imports, usings, exports, deprecations, deletions and lookups, the partitions of a binding do not overlap and are sorted by world.",
    source := "invariant (each world age has one partition of a binding)",
    status := .proven, prop := ``PartitionsDisjoint, thm := some ``partitionsDisjoint_proven },
  { id := "module-lookup-covers-world", juliaFile := "src/module.c",
    juliaFns := ["jl_get_binding_partition", "jl_get_binding_partition_all"],
    statement := "After any script, a lookup in any world up to the next one gives a partition of the binding that contains the world.",
    source := "invariant (the chain has no gap that a lookup does not fill)",
    status := .proven, prop := ``LookupCoversWorld, thm := some ``lookupCoversWorld_proven },
  { id := "module-walks-agree", juliaFile := "src/module.c",
    juliaFns := ["jl_walk_binding_inplace", "jl_walk_binding_inplace_depwarn", "walk_binding_partition"],
    statement := "The C walks over imports and walk_binding_partition of the compiler end at the same binding and partition, and agree on the deprecation warning.",
    source := "invariant (the runtime and inference resolve a global in the same way)",
    status := .refuted, prop := ``WalksAgree, thm := some ``walksAgree_refuted,
    issue := "none found (see module-export-several-names-throws)",
    notes := "The compiler also asserts that the worlds of the partitions have an intersection, so the walks differ if they start at a partition that is not valid in the world. invalidate_code_for_globalref! does this." },
  { id := "module-walks-agree-in-world", juliaFile := "src/module.c",
    juliaFns := ["jl_walk_binding_inplace", "jl_walk_binding_inplace_depwarn", "walk_binding_partition"],
    statement := "After any script, the C walks and walk_binding_partition of the compiler end at the same binding and partition, and agree on the deprecation warning, if they start at a partition that is valid in the world.",
    source := "invariant (the runtime and inference resolve a global in the same way)",
    status := .proven, prop := ``WalksAgreeInWorld, thm := some ``walksAgreeInWorld_proven },
  { id := "module-source-order", juliaFile := "src/module.c",
    juliaFns := ["update_implicit_resolution"],
    statement := "The order in which the sources of a name are combined does not change the kind, the restriction or the worlds of the result.",
    source := "invariant (a name that several modules export is ambiguous in any order of `using`)",
    status := .proven, prop := ``SourceOrderIrrelevant, thm := some ``sourceOrderIrrelevant_proven },
  { id := "module-resolution-terminates", juliaFile := "src/module.c",
    juliaFns := ["jl_resolve_implicit_import"],
    statement := "Implicit resolution ends for any graph of usings, also with cycles, if the explicit imports of the world form no cycle.",
    source := "invariant (cyclic `using`s are allowed)",
    status := .proven, prop := ``Termination.ResolutionTerminates,
    thm := some ``Termination.resolutionTerminates_proven },
  { id := "module-reexport-lookup-order", juliaFile := "src/module.c",
    juliaFns := ["jl_resolve_implicit_import", "jl_implicit_import_resolved"],
    statement := "What a name means does not depend on the names that were looked up before.",
    source := "doc/src/manual/worldage.md:238 (binding resolution is a stateless function of the import and using definitions)",
    status := .refuted, prop := ``LookupOrderIrrelevant, thm := some ``lookupOrderIrrelevant_refuted,
    issue := "JuliaLang/julia#65962 (open PR)",
    notes := "A reexported name is only visible in the first module that reads it." },
  { id := "module-using-misses-reexported-names", juliaFile := "src/module.c",
    juliaFns := ["jl_module_using"],
    statement := "Every implicit partition that is valid in the newest world agrees with a resolution without cached answers.",
    source := "doc/src/manual/worldage.md:238 (binding resolution is a stateless function of the import and using definitions)",
    status := .refuted, prop := ``NoStaleImport, thm := some ``noStaleImport_refuted,
    issue := "JuliaLang/julia#65962 (open PR)",
    notes := "A using of a module that reexports a name does not resolve the name again if it was looked up before." },
  { id := "module-using-rewrites-older-worlds", juliaFile := "src/module.c",
    juliaFns := ["jl_module_using", "jl_replace_binding_locked"],
    statement := "using does not change what a name means in the worlds before it.",
    source := "doc/src/manual/worldage.md:238 (binding resolution is a stateless function of the import and using definitions visible in the world)",
    status := .refuted, prop := ``UsingKeepsOldWorlds, thm := some ``usingKeepsOldWorlds_refuted,
    issue := "none found (queries: using ends partition older world, jl_module_using partitions max_world, UndefVarError older world using); JuliaLang/julia#65962 (open PR) also fixes it",
    notes := "jl_module_using extends a partition that ended in an older world up to the new world." },
  { id := "module-deprecation-lost-on-reresolve", juliaFile := "src/module.c",
    juliaFns := ["jl_deprecate_binding", "jl_implicit_import_resolved", "jl_replace_binding_locked"],
    statement := "A deprecated name stays deprecated when its module gets another using.",
    source := "src/module.c:123 (explicitly set deprecation survives the replacement of a partition)",
    status := .refuted, prop := ``UsingKeepsDeprecation, thm := some ``usingKeepsDeprecation_refuted,
    issue := "JuliaLang/julia#65962 (open PR)" },
  { id := "module-asserts-hold", juliaFile := "src/module.c",
    juliaFns := ["jl_maybe_reresolve_implicit", "jl_implicit_import_resolved", "jl_replace_binding_locked"],
    statement := "The asserts of src/module.c about partitions and resolution bounds hold.",
    source := "src/module.c:463 (assert \"Missed an invalidation or bad resolution bounds\")",
    status := .refuted, prop := ``AssertsHold, thm := some ``assertsHold_refuted,
    issue := "JuliaLang/julia#65962 (open PR)",
    notes := "Same cause as module-deprecation-lost-on-reresolve, whose reproducer shows the effect in a release build." },
  { id := "module-export-several-names-stale-import", juliaFile := "Compiler/src/bindinginvalidations.jl",
    juliaFns := ["invalidate_code_for_globalref!", "jl_module_public"],
    statement := "Compiled code that reads a name is only valid while a read of the name does the same as when it was compiled.",
    source := "invariant (no stale code)",
    status := .refuted, prop := ``ReadersInvalidated, thm := some ``readersInvalidated_refuted,
    issue := "none found (queries: export several names same world import invalidation, invalidate_code_for_globalref min_world new_max_world, export two names stale import binding); JuliaLang/julia#65992 (merged) fixed the same for `using`",
    notes := "One export statement changes two names. The import that starts in the new world because of the first name is skipped for the second." },
  { id := "module-export-several-names-throws", juliaFile := "Compiler/src/bindinginvalidations.jl",
    juliaFns := ["invalidate_code_for_globalref!", "walk_binding_partition", "jl_module_public"],
    statement := "No operation on modules fails with an AssertionError of the compiler.",
    source := "Compiler/src/cicache.jl:18 (`@assert ret.min_world <= ret.max_world`)",
    status := .refuted, prop := ``NoAssertionError, thm := some ``noAssertionError_refuted,
    issue := "none found (queries: ret.min_world <= ret.max_world, AssertionError export WorldRange intersect, export AssertionError invalidate_code_for_globalref, walk_binding_partition AssertionError); a build of JuliaLang/julia#65962 (open PR) also fails",
    notes := "One export statement changes two names. The partition that the first name made is replaced in the same world, and the invalidation then walks an empty partition." },
  { id := "module-lookup-order-plain", juliaFile := "src/module.c",
    juliaFns := ["jl_resolve_implicit_import", "jl_get_binding_partition"],
    statement := "Without @reexport and Base.deprecate, and with one name for each export, what a name means does not depend on the names that were looked up before.",
    source := "doc/src/manual/worldage.md:238 (binding resolution is a stateless function of the import and using definitions)",
    status := .todo, prop := ``PlainLookupOrderIrrelevant,
    notes := "Not proven. No counterexample in 1000000 random scripts on the model." },
  { id := "module-no-stale-import-plain", juliaFile := "src/module.c",
    juliaFns := ["jl_module_using", "jl_module_public", "jl_maybe_reresolve_implicit"],
    statement := "Without @reexport and Base.deprecate, and with one name for each export, every implicit partition that is valid in the newest world agrees with a resolution without cached answers.",
    source := "doc/src/manual/worldage.md:238 (binding resolution is a stateless function of the import and using definitions)",
    status := .todo, prop := ``PlainNoStaleImport,
    notes := "Not proven. No counterexample in 1000000 random scripts on the model." },
  { id := "module-readers-plain", juliaFile := "src/module.c",
    juliaFns := ["invalidate_code_for_globalref!", "jl_maybe_add_binding_backedge", "binding_access_range"],
    statement := "With one name for each export, compiled code that reads a name is only valid while a read of the name does the same as when it was compiled.",
    source := "invariant (no stale code)",
    status := .todo, prop := ``PlainReadersInvalidated,
    notes := "Not proven. No counterexample in 1000000 random scripts on the model, with all features." },
  { id := "module-import-cycles-marked", juliaFile := "src/module.c",
    juliaFns := ["jl_module_import", "jl_resolve_import_cycle", "jl_is_imported_from"],
    statement := "In the newest world, an explicit import leads back to itself exactly if its partition has a cyclic kind.",
    source := "src/julia.h:896 (a cyclic import leads back to its binding; each cycle has one)",
    status := .todo, prop := ``ImportCyclesMarked,
    notes := "Not proven. No counterexample in 300000 random scripts on the model. It gives the hypothesis of module-resolution-terminates." }]

end JuliaLean.Proofs.src.module_c
