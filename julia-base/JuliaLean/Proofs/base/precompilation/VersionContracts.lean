import JuliaLean.base.precompilation
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.VersionContracts

open JuliaLean JuliaLean.base JuliaLean.base.precompilation JuliaLean.Registry JuliaLean.Reasonable
open JuliaLean.base.pkgid (PkgId)

section

variable {X Y E D CI CF V Mod : Type} (o : loading.LOps X Y E D CI CF V)
variable (r : LoadedVersionRuntime o Mod) (pkg : PkgId)

private def MissingModuleSkipsVersion : Prop :=
  loading.withLock o (r.lookup pkg) = pure none → loaded_version_differs_native o r pkg = pure false

private def LoadedModuleWins : Prop :=
  ∀ md, loading.withLock o (r.lookup pkg) = pure (some md) →
    resolved_version_native o r pkg =
      loading.pkgversion o r.moduleroot r.uuid r.name r.origins r.fixupStdlibPath md

end

def UnloadedPackageCannotDiffer : Prop :=
  ∀ X Y E D CI CF V Mod (o : loading.LOps X Y E D CI CF V) (r : LoadedVersionRuntime o Mod) pkg,
    MissingModuleSkipsVersion o r pkg

def UnloadedPackageCannotDifferReasonable : Prop :=
  ∀ X Y E D CI CF V Mod (o : loading.LOps X Y E D CI CF V) (r : LoadedVersionRuntime o Mod) pkg,
    ReasonableShape [(pkg.name.length : Int)] → MissingModuleSkipsVersion o r pkg

theorem unloadedPackage_weaken : UnloadedPackageCannotDiffer → UnloadedPackageCannotDifferReasonable :=
  fun h X Y E D CI CF V Mod o r pkg _ => h X Y E D CI CF V Mod o r pkg

theorem unloadedPackage_proven : UnloadedPackageCannotDiffer := by
  intro X Y E D CI CF V Mod o r pkg missing
  simp [loaded_version_differs_native, missing]

theorem unloadedPackage_reasonable_proven : UnloadedPackageCannotDifferReasonable :=
  unloadedPackage_weaken unloadedPackage_proven

def ResolvedVersionPrefersLoadedModule : Prop :=
  ∀ X Y E D CI CF V Mod (o : loading.LOps X Y E D CI CF V) (r : LoadedVersionRuntime o Mod) pkg,
    LoadedModuleWins o r pkg

def ResolvedVersionPrefersLoadedModuleReasonable : Prop :=
  ∀ X Y E D CI CF V Mod (o : loading.LOps X Y E D CI CF V) (r : LoadedVersionRuntime o Mod) pkg,
    ReasonableShape [(pkg.name.length : Int)] → LoadedModuleWins o r pkg

theorem resolvedVersion_weaken : ResolvedVersionPrefersLoadedModule → ResolvedVersionPrefersLoadedModuleReasonable :=
  fun h X Y E D CI CF V Mod o r pkg _ => h X Y E D CI CF V Mod o r pkg

theorem resolvedVersion_proven : ResolvedVersionPrefersLoadedModule := by
  intro X Y E D CI CF V Mod o r pkg md found
  simp [resolved_version_native, found] <;> rfl

theorem resolvedVersion_reasonable_proven : ResolvedVersionPrefersLoadedModuleReasonable :=
  resolvedVersion_weaken resolvedVersion_proven

def SingleConfigProjectDescription : Prop :=
  ∀ X Y E D CI CF V (o : loading.LOps X Y E D CI CF V)
    (liftDict : {A : Type} → dict.DictResult A → loading.LM o A) hash colorHash colors parents
    pkg color flags cacheFlags defaultFlags,
    describe_pkg_native o liftDict hash colorHash colors parents pkg true false color 1 flags cacheFlags defaultFlags =
      liftDict (full_name_native hash parents pkg)

theorem singleConfigDescription_proven : SingleConfigProjectDescription := by
  intro X Y E D CI CF V o ld hash colorHash colors parents pkg color flags cacheFlags defaultFlags
  simp [describe_pkg_native]

def NoRequestedPackagesMeansNoLoadedConflicts : Prop :=
  ∀ X Y E D CI CF V W Mod (o : loading.LOps X Y E D CI CF V) (ver : LoadedVersionRuntime o Mod)
    (liftLoading : {A : Type} → loading.LM o A → locks_mt.M PError W A)
    (g : GraphDictionaryOps W) direct parents loaded before,
    graphAllRows g (JuliaLean.base.set.emptySet : JuliaLean.base.set.SetModel PkgId).dict before =
      some (.ok ([], before)) →
    loaded_version_conflicts_native o ver liftLoading g direct parents loaded [] before =
      some (.ok ([], before))

theorem noRequestedLoadedConflicts_proven : NoRequestedPackagesMeansNoLoadedConflicts := by
  intro X Y E D CI CF V W Mod o ver liftLoading g direct parents loaded before empty
  simp [loaded_version_conflicts_native, List.forIn_nil, Bind.bind, Pure.pure, locks_mt.instMonadM, empty]

def NoRequestedPackagesMeansNoStackedConflicts : Prop :=
  ∀ X Y E D CI CF Mod (o : loading.LOps X Y E D CI CF version.VersionNumber)
    (runtime : EnvNativeOps NativeExplicitEnv X Y E D CI CF version.VersionNumber o)
    (ver : LoadedVersionRuntime o Mod) inSysimage serial before,
    runtime.dictResult (.ok ([] : List (Bytes ×
      (JuliaLean.base.set.SetModel Bytes × JuliaLean.base.set.SetModel Bytes)))) before =
      some (.ok ([], before)) →
    stacked_version_conflicts_native runtime ver inSysimage serial [] before = some (.ok ([], before))

theorem noRequestedStackedConflicts_proven : NoRequestedPackagesMeansNoStackedConflicts := by
  intro X Y E D CI CF Mod o runtime ver inSysimage serial before empty
  simp [stacked_version_conflicts_native, List.forIn_nil, Bind.bind, Pure.pure, locks_mt.instMonadM,
    envRows, dict.dictEmpty, graphRows, empty]

def entries : List Entry := [
  { id := "precompilation-empty-request-no-loaded-conflicts", juliaFile := "base/precompilation.jl"
    juliaFns := ["loaded_version_conflicts"]
    statement := "An empty package request has no loaded-version conflicts and needs no loaded module lookup."
    source := "base/precompilation.jl:2273-2280", status := .proven
    prop := ``NoRequestedPackagesMeansNoLoadedConflicts, thm := some ``noRequestedLoadedConflicts_proven },
  { id := "precompilation-empty-request-no-stacked-conflicts", juliaFile := "base/precompilation.jl"
    juliaFns := ["stacked_version_conflicts"]
    statement := "An empty package request has no stacked conflicts and needs no load-path lookup."
    source := "base/precompilation.jl:2295-2322", status := .proven
    prop := ``NoRequestedPackagesMeansNoStackedConflicts, thm := some ``noRequestedStackedConflicts_proven },
  { id := "precompilation-single-config-description-is-package-name", juliaFile := "base/precompilation.jl"
    juliaFns := ["describe_pkg"]
    statement := "For a nonserial project dependency in a single-config session, the description contains only the package name."
    source := "base/precompilation.jl:2202-2217", status := .proven
    prop := ``SingleConfigProjectDescription, thm := some ``singleConfigDescription_proven },
  { id := "precompilation-unloaded-package-cannot-differ", juliaFile := "base/precompilation.jl"
    juliaFns := ["loaded_version_differs"]
    statement := "A package absent from the loaded module table cannot report a version conflict."
    source := "base/precompilation.jl:2260-2268", status := .proven
    prop := ``UnloadedPackageCannotDiffer, thm := some ``unloadedPackage_proven
    rprop := some ``UnloadedPackageCannotDifferReasonable, rweaken := some ``unloadedPackage_weaken
    rstatus := .proven, rthm := some ``unloadedPackage_reasonable_proven },
  { id := "precompilation-resolved-version-prefers-loaded-module", juliaFile := "base/precompilation.jl"
    juliaFns := ["resolved_version"]
    statement := "The loaded module supplies the resolved version even if that module has no version."
    source := "base/precompilation.jl:2284-2289", status := .proven
    prop := ``ResolvedVersionPrefersLoadedModule, thm := some ``resolvedVersion_proven
    rprop := some ``ResolvedVersionPrefersLoadedModuleReasonable, rweaken := some ``resolvedVersion_weaken
    rstatus := .proven, rthm := some ``resolvedVersion_reasonable_proven }
]

end JuliaLean.Proofs.base.precompilation.VersionContracts
