import JuliaLean.base.precompilation
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.EnvironmentContracts

open JuliaLean.base.precompilation JuliaLean.Registry JuliaLean.Reasonable
open JuliaLean JuliaLean.base

private def allocatedIdentities {SHA1 : Type} (env : ExplicitEnv EnvDictRef SHA1) : List Nat :=
  [env.project_deps.identity, env.project_weakdeps.identity, env.project_extras.identity,
    env.project_extensions.identity, env.workspace_deps.identity, env.deps.identity,
    env.weakdeps.identity, env.extensions.identity, env.names.identity, env.lookup_strategy.identity]

private def EmptyEnvAllocation (SHA1 : Type) (path : Bytes) (before : EmptyEnvAlloc) : Prop :=
  let (env, after) := (empty_explicit_env_native (SHA1 := SHA1) path).run before
  env.path = path ∧ after.next = before.next + 10 ∧
    allocatedIdentities env = (List.range 10).map (before.next + ·) ∧
    env.project_deps.initial.count = 0 ∧ env.project_weakdeps.initial.count = 0 ∧
    env.project_extras.initial.count = 0 ∧ env.project_extensions.initial.count = 0 ∧
    env.workspace_deps.initial.count = 0 ∧ env.deps.initial.count = 0 ∧
    env.weakdeps.initial.count = 0 ∧ env.extensions.initial.count = 0 ∧
    env.names.initial.count = 0 ∧ env.lookup_strategy.initial.count = 0

def EmptyEnvironmentOwnsFreshTables : Prop := ∀ SHA1 path before, EmptyEnvAllocation SHA1 path before

def EmptyEnvironmentOwnsFreshTablesReasonable : Prop :=
  ∀ SHA1 path before, ReasonableShape [(path.length : Int)] → EmptyEnvAllocation SHA1 path before

theorem freshEmptyEnv_weaken :
    EmptyEnvironmentOwnsFreshTables → EmptyEnvironmentOwnsFreshTablesReasonable :=
  fun h SHA1 path before _ => h SHA1 path before

theorem freshEmptyEnv_proven : EmptyEnvironmentOwnsFreshTables := by
  intro SHA1 path before
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem freshEmptyEnv_reasonable_proven : EmptyEnvironmentOwnsFreshTablesReasonable :=
  freshEmptyEnv_weaken freshEmptyEnv_proven

def WorkspacePathFailurePreservesTables : Prop :=
  ∀ X Y E D CI CF V (o : loading.LOps X Y E D CI CF V)
    seenOps tablesz path before (tables : WorkspaceTables) err after,
    (loading.abspath o path).run.run before = some (.error err, after) →
    collect_workspace_deps_bang_native o seenOps tablesz path (tables, before) =
      some (.error (.inl err, (tables, after)))

theorem workspacePathFailure_proven : WorkspacePathFailurePreservesTables := by
  intro X Y E D CI CF V o seenOps tablesz path before tables err after failed
  unfold collect_workspace_deps_bang_native
  rw [locks_mt.loop.eq_def]
  simp [Bind.bind, locks_mt.instMonadM, workspaceLoading, failed]

def WorkspaceBaseFailurePreservesError : Prop :=
  ∀ X Y E D CI CF V (o : loading.LOps X Y E D CI CF V)
    seenOps tablesz path before err after,
    (loading.base_project o path).run.run before = some (.error err, after) →
    collect_workspace_deps_native o seenOps tablesz path before =
      some (.error (.inl err, after))

theorem workspaceBaseFailure_proven : WorkspaceBaseFailurePreservesError := by
  intro X Y E D CI CF V o seenOps tablesz path before err after failed
  simp only [collect_workspace_deps_native, Bind.bind, locks_mt.instMonadM]
  rw [locks_mt.loop.eq_def]
  simp [failed]

def StdlibReadFailurePreservesEnvironment : Prop :=
  ∀ X Y E D CI CF V SHA1 (o : loading.LOps X Y E D CI CF V)
    (ops : EnvNativeOps (ExplicitEnv dict.DictState SHA1) X Y E D CI CF V o) env world err,
    o.fs.readdir o.STDLIB = .error err →
    fixup_stdlib_deps_native ops (env, world) = some (.error (ops.loadingError err, (env, world)))

theorem stdlibReadFailure_proven : StdlibReadFailurePreservesEnvironment := by
  intro X Y E D CI CF V SHA1 o ops env world err failed
  simp only [fixup_stdlib_deps_native, Bind.bind, locks_mt.instMonadM, runEnvLoading, failed, loading.liftL]
  rfl

def StdlibReadFailurePreservesEnvironmentReasonable : Prop :=
  ∀ X Y E D CI CF V SHA1 (o : loading.LOps X Y E D CI CF V)
    (ops : EnvNativeOps (ExplicitEnv dict.DictState SHA1) X Y E D CI CF V o)
    (env : ExplicitEnv dict.DictState SHA1) world err,
    ReasonableShape [(env.lookup_strategy.size : Int)] →
    o.fs.readdir o.STDLIB = .error err →
    fixup_stdlib_deps_native ops (env, world) = some (.error (ops.loadingError err, (env, world)))

theorem stdlibReadFailure_weaken :
    StdlibReadFailurePreservesEnvironment → StdlibReadFailurePreservesEnvironmentReasonable :=
  fun h X Y E D CI CF V SHA1 o ops env world err _ => h X Y E D CI CF V SHA1 o ops env world err

theorem stdlibReadFailure_reasonable_proven : StdlibReadFailurePreservesEnvironmentReasonable :=
  stdlibReadFailure_weaken stdlibReadFailure_proven

private def MissingProjectConstructsEmpty {X Y E D CI CF V : Type} {o : loading.LOps X Y E D CI CF V}
    (ops : EnvNativeOps NativeExplicitEnv X Y E D CI CF V o) (path : Bytes) : Prop :=
  ∀ before checked normalized absolute,
    (loading.isfile o path).run.run before.2 = some (.ok false, checked) →
    (loading.abspath o path).run.run checked = some (.ok absolute, normalized) →
    explicit_env_string_native ops path before =
      some (.ok (emptyExplicitTables absolute, (before.1, normalized)))

def ExplicitEnvMissingFile : Prop :=
  ∀ X Y E D CI CF V (o : loading.LOps X Y E D CI CF V)
    (ops : EnvNativeOps NativeExplicitEnv X Y E D CI CF V o) path, MissingProjectConstructsEmpty ops path

def ExplicitEnvMissingFileReasonable : Prop :=
  ∀ X Y E D CI CF V (o : loading.LOps X Y E D CI CF V)
    (ops : EnvNativeOps NativeExplicitEnv X Y E D CI CF V o) (path : Bytes),
    ReasonableShape [(path.length : Int)] → MissingProjectConstructsEmpty ops path

theorem explicitEnvMissingFile_weaken : ExplicitEnvMissingFile → ExplicitEnvMissingFileReasonable :=
  fun h X Y E D CI CF V o ops path _ => h X Y E D CI CF V o ops path

theorem explicitEnvMissingFile_proven : ExplicitEnvMissingFile := by
  intro X Y E D CI CF V o ops path before checked normalized absolute hfile habs
  simp [explicit_env_string_native, Bind.bind, Pure.pure, locks_mt.instMonadM, runEnvLoading, hfile, habs]

theorem explicitEnvMissingFile_reasonable_proven : ExplicitEnvMissingFileReasonable :=
  explicitEnvMissingFile_weaken explicitEnvMissingFile_proven

def NoActiveProjectUsesEmptyEnvironment : Prop :=
  ∀ X Y E D CI CF V (o : loading.LOps X Y E D CI CF V) (PV C : Type)
    (ops : EnvNativeOps NativeExplicitEnv X Y E D CI CF V o)
    (paths : initdefs.PathOps (NativeExplicitEnv × loading.World X D CI CF) Bytes)
    (vec : initdefs.VectorOps (NativeExplicitEnv × loading.World X D CI CF) PV Bytes)
    (proj : initdefs.ProjectOps (NativeExplicitEnv × loading.World X D CI CF) Bytes PV C)
    (liftIO : {A : Type} → io.M (NativeExplicitEnv × loading.World X D CI CF) A →
      locks_mt.M PError (NativeExplicitEnv × loading.World X D CI CF) A) before after,
    liftIO (initdefs.activeProject paths vec proj) before = some (.ok (none, after)) →
    explicit_env_active_native ops paths vec proj liftIO before = some (.ok (emptyExplicitTables [], after))

theorem noActiveProject_proven : NoActiveProjectUsesEmptyEnvironment := by
  intro X Y E D CI CF V o PV C ops paths vec proj liftIO before after absent
  simp [explicit_env_active_native, Bind.bind, Pure.pure, locks_mt.instMonadM, absent]

def entries : List Entry := [
  { id := "precompilation-missing-project-file-uses-empty-environment", juliaFile := "base/precompilation.jl"
    juliaFns := ["ExplicitEnv(envpath::String)"]
    statement := "A missing project file returns empty tables at the absolute path without reading a manifest."
    source := "base/precompilation.jl:581-810", status := .proven
    prop := ``ExplicitEnvMissingFile, thm := some ``explicitEnvMissingFile_proven
    rprop := some ``ExplicitEnvMissingFileReasonable, rweaken := some ``explicitEnvMissingFile_weaken
    rstatus := .proven, rthm := some ``explicitEnvMissingFile_reasonable_proven },
  { id := "precompilation-no-active-project-uses-empty-environment", juliaFile := "base/precompilation.jl"
    juliaFns := ["ExplicitEnv()"]
    statement := "With no active project the constructor returns an environment with empty tables and no path."
    source := "base/precompilation.jl:567", status := .proven
    prop := ``NoActiveProjectUsesEmptyEnvironment, thm := some ``noActiveProject_proven },
  { id := "precompilation-stdlib-read-error-preserves-environment", juliaFile := "base/precompilation.jl"
    juliaFns := ["fixup_stdlib_deps!"]
    statement := "An error reading the stdlib directory leaves all five dependency tables unchanged."
    source := "base/precompilation.jl:859-911", status := .proven
    prop := ``StdlibReadFailurePreservesEnvironment, thm := some ``stdlibReadFailure_proven
    rprop := some ``StdlibReadFailurePreservesEnvironmentReasonable, rweaken := some ``stdlibReadFailure_weaken
    rstatus := .proven, rthm := some ``stdlibReadFailure_reasonable_proven },
  { id := "precompilation-workspace-path-error-preserves-tables", juliaFile := "base/precompilation.jl"
    juliaFns := ["collect_workspace_deps!"]
    statement := "Failure to make a project path absolute preserves the caller's seen set and workspace dependency table."
    source := "base/precompilation.jl:824-850", status := .proven
    prop := ``WorkspacePathFailurePreservesTables, thm := some ``workspacePathFailure_proven },
  { id := "precompilation-workspace-base-error-propagates", juliaFile := "base/precompilation.jl"
    juliaFns := ["collect_workspace_deps"]
    statement := "A base-project lookup error propagates before workspace traversal."
    source := "base/precompilation.jl:812-822", status := .proven
    prop := ``WorkspaceBaseFailurePreservesError, thm := some ``workspaceBaseFailure_proven },
  { id := "precompilation-empty-env-fresh-dictionaries", juliaFile := "base/precompilation.jl"
    juliaFns := ["ExplicitEnv(::Nothing, envpath::String)"]
    statement := "An empty environment keeps the supplied path and allocates ten distinct empty dictionaries."
    source := "base/precompilation.jl:568-580", status := .proven
    prop := ``EmptyEnvironmentOwnsFreshTables, thm := some ``freshEmptyEnv_proven
    rprop := some ``EmptyEnvironmentOwnsFreshTablesReasonable, rweaken := some ``freshEmptyEnv_weaken
    rstatus := .proven, rthm := some ``freshEmptyEnv_reasonable_proven }
]

end JuliaLean.Proofs.base.precompilation.EnvironmentContracts
