import JuliaLean.base.precompilation
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.GraphContracts

open JuliaLean JuliaLean.base JuliaLean.base.precompilation JuliaLean.Reasonable JuliaLean.Registry
open JuliaLean.base.pkgid (PkgId)
open JuliaLean.base.uuid (UUID)

abbrev PkgHash := PkgId → JInt .u64
abbrev WhyHash := Bytes → JInt .u64

def UnqualifiedName : Prop :=
  ∀ (hash : PkgHash) table pkg,
    dict.haskey hash pkgid.eq table pkg = .ok false →
    full_name_native hash table pkg = .ok pkg.name

theorem unqualifiedName_proven : UnqualifiedName := by
  intro hash table pkg h
  simp [full_name_native, h, bind, Except.bind, pure, Except.pure]

def KnownDependencyAvailable : Prop :=
  ∀ (hash : UUID → JInt .u64) reach loaded names inSysimage uuid,
    dict.haskey hash (· == ·) reach uuid = .ok true →
    loading_available_native hash reach loaded names inSysimage uuid = .ok true

theorem knownDependency_proven : KnownDependencyAvailable := by
  intro hash reach loaded names inSysimage uuid h
  simp [loading_available_native, h, bind, Except.bind, pure, Except.pure]

def PlainLoadingLabel : Prop :=
  ∀ (X Y E D CI CF V : Type) (o : loading.LOps X Y E D CI CF V) (log : loading.PkgLogOps o)
    (hash : PkgHash) (parents : dict.DictState PkgId PkgId)
    (liftDict : {A : Type} → dict.DictResult A → loading.LM o A) pkg,
    liftDict (dict.haskey hash pkgid.eq parents pkg) = pure false →
    loading_label_native o log hash parents liftDict pkg = loading.pkg_log_name o log pkg

theorem plainLoadingLabel_proven : PlainLoadingLabel := by
  intro X Y E D CI CF V o log hash parents liftDict pkg noParent
  simpa only [loading_label_native, noParent, pure_bind, Bool.false_eq_true, ↓reduceIte]

def MissingFlagMismatch : Prop :=
  ∀ (hash : WhyHash) reasons,
    dict.haskey hash (· == ·) reasons (lit "flags_mismatch") = .ok false →
    only_flags_mismatch_native hash reasons = .ok false

def MissingFlagMismatchReasonable : Prop :=
  ∀ (hash : WhyHash) reasons, ReasonableShape [(reasons.size : Int)] →
    dict.haskey hash (· == ·) reasons (lit "flags_mismatch") = .ok false →
    only_flags_mismatch_native hash reasons = .ok false

theorem missingFlagMismatch_weaken : MissingFlagMismatch → MissingFlagMismatchReasonable :=
  fun h hash reasons _ => h hash reasons

theorem missingFlagMismatch_proven : MissingFlagMismatch := by
  intro hash reasons h
  simp [only_flags_mismatch_native, h, bind, Except.bind, pure, Except.pure]

theorem missingFlagMismatch_reasonable_proven : MissingFlagMismatchReasonable :=
  missingFlagMismatch_weaken missingFlagMismatch_proven

def UnknownDependencyPreservesSet : Prop :=
  ∀ (ops : JuliaLean.base.set.DictRuntime PkgId) deps root out world err,
    dict.getindex ops.hash ops.equal deps root = .error err →
    collect_all_deps_native ops deps root out world = some (.error (.dictionary err, world))

def UnknownDependencyPreservesSetReasonable : Prop :=
  ∀ (ops : JuliaLean.base.set.DictRuntime PkgId) deps root out world err,
    ReasonableShape [(deps.size : Int)] →
    dict.getindex ops.hash ops.equal deps root = .error err →
    collect_all_deps_native ops deps root out world = some (.error (.dictionary err, world))

theorem unknownDependency_weaken :
    UnknownDependencyPreservesSet → UnknownDependencyPreservesSetReasonable :=
  fun h ops deps root out world err _ => h ops deps root out world err

theorem unknownDependency_proven : UnknownDependencyPreservesSet := by
  intro ops deps root out world err failed
  unfold collect_all_deps_native
  simp [dependencyLookup, Bind.bind, JuliaLean.base.locks_mt.instMonadM, failed]

theorem unknownDependency_reasonable_proven : UnknownDependencyPreservesSetReasonable :=
  unknownDependency_weaken unknownDependency_proven

def EmptyDependencyListDoesNotLookUpJobs : Prop :=
  ∀ (W Buf Cmd Flags Lock Task Queue Spin Entry Slot Src Tok LS Val : Type)
    (r : lock.Runtime PError W Lock Task Queue Spin Entry Slot Src Tok LS Val)
    printLock jobs parents hashConfig eqConfig hashPkg liftDict (config : Cmd × Flags) world,
    failed_dependency_native (Buf := Buf) r printLock jobs parents hashConfig eqConfig
      hashPkg liftDict [] config world = some (.ok (none, world))

theorem emptyDependencies_proven : EmptyDependencyListDoesNotLookUpJobs := by
  intro W Buf Cmd Flags Lock Task Queue Spin Entry Slot Src Tok LS Val r printLock
    jobs parents hashConfig eqConfig hashPkg liftDict config world
  rfl

def CachedCycleMarkSkipsTraversal : Prop :=
  ∀ hash tablesz dmap root state mark,
    dict.haskey hash pkgid.eq state.marks root = .ok true →
    dict.getindex hash pkgid.eq state.marks root = .ok mark →
    scan_pkg_native hash tablesz dmap root state = some (.ok (mark, state))

def CachedCycleMarkSkipsTraversalReasonable : Prop :=
  ∀ hash tablesz dmap root state mark, ReasonableShape [(state.stack.length : Int)] →
    dict.haskey hash pkgid.eq state.marks root = .ok true →
    dict.getindex hash pkgid.eq state.marks root = .ok mark →
    scan_pkg_native hash tablesz dmap root state = some (.ok (mark, state))

theorem cachedCycleMark_weaken :
    CachedCycleMarkSkipsTraversal → CachedCycleMarkSkipsTraversalReasonable :=
  fun h hash tablesz dmap root state mark _ => h hash tablesz dmap root state mark

theorem cachedCycleMark_proven : CachedCycleMarkSkipsTraversal := by
  intro hash tablesz dmap root state mark present found
  unfold scan_pkg_native JuliaLean.base.locks_mt.loop
  simp only [cycleScanStep, present, found]
  unfold JuliaLean.base.locks_mt.loop
  rfl

theorem cachedCycleMark_reasonable_proven : CachedCycleMarkSkipsTraversalReasonable :=
  cachedCycleMark_weaken cachedCycleMark_proven

def CycleLookupFailureKeepsStackPush : Prop :=
  ∀ hash tablesz dmap root state err,
    dict.getindex hash pkgid.eq dmap root = .error err →
    scan_deps_native hash tablesz dmap root state =
      some (.error (err, { state with stack := state.stack ++ [root] }))

def CycleLookupFailureKeepsStackPushReasonable : Prop :=
  ∀ hash tablesz dmap root state err, ReasonableShape [(state.stack.length : Int)] →
    dict.getindex hash pkgid.eq dmap root = .error err →
    scan_deps_native hash tablesz dmap root state =
      some (.error (err, { state with stack := state.stack ++ [root] }))

theorem cycleLookupFailure_weaken :
    CycleLookupFailureKeepsStackPush → CycleLookupFailureKeepsStackPushReasonable :=
  fun h hash tablesz dmap root state err _ => h hash tablesz dmap root state err

theorem cycleLookupFailure_proven : CycleLookupFailureKeepsStackPush := by
  intro hash tablesz dmap root state err failure
  unfold scan_deps_native JuliaLean.base.locks_mt.loop
  simp only [cycleScanStep, failure]

theorem cycleLookupFailure_reasonable_proven : CycleLookupFailureKeepsStackPushReasonable :=
  cycleLookupFailure_weaken cycleLookupFailure_proven

def EmptyGraphRequestLeavesGraph : Prop :=
  ∀ ops unset parents requested direct,
    filter_dep_graph_native ops unset parents [] requested direct = some (.ok (false, direct))

def EmptyGraphRequestLeavesGraphReasonable : Prop :=
  ∀ ops unset parents requested direct, ReasonableShape [(requested.length : Int)] →
    filter_dep_graph_native ops unset parents [] requested direct = some (.ok (false, direct))

theorem emptyGraphRequest_weaken :
    EmptyGraphRequestLeavesGraph → EmptyGraphRequestLeavesGraphReasonable :=
  fun h ops unset parents requested direct _ => h ops unset parents requested direct

theorem emptyGraphRequest_proven : EmptyGraphRequestLeavesGraph := by
  intro ops unset parents requested direct
  rfl

theorem emptyGraphRequest_reasonable_proven : EmptyGraphRequestLeavesGraphReasonable :=
  emptyGraphRequest_weaken emptyGraphRequest_proven

def EmptyCycleExplanation : Prop :=
  ∀ pkgHash colorHash tables parents color,
    cycle_explanation_native pkgHash colorHash tables parents [] [] color =
      .ok (lit "Circular dependency detected.\nPrecompilation will be skipped for dependencies in " ++
        lit "this cycle:\n")

theorem emptyCycleExplanation_proven : EmptyCycleExplanation := by
  intro pkgHash colorHash tables parents color
  simp [cycle_explanation_native, List.forIn_nil, bind, Except.bind, pure, Except.pure]

private def DefaultAllocationOnMissingRoot (ops : JuliaLean.base.set.DictRuntime PkgId)
    (deps : dict.DictState PkgId (List PkgId)) (root : PkgId) (before : DependencySetHeap) : Prop :=
  ∀ err, dict.getindex ops.hash ops.equal deps root = .error err →
    collect_all_deps_with_default_native ops deps root none before =
      some (.error (.dictionary err,
        ⟨before.next + 1, fun i =>
          if i = before.next then JuliaLean.base.set.emptySet else before.sets i⟩))

def MissingRootStillAllocatesDefaultDependencySet : Prop :=
  ∀ ops deps root before, DefaultAllocationOnMissingRoot ops deps root before

def MissingRootStillAllocatesDefaultDependencySetReasonable : Prop :=
  ∀ ops (deps : dict.DictState PkgId (List PkgId)) root before,
    ReasonableShape [(deps.size : Int)] → DefaultAllocationOnMissingRoot ops deps root before

theorem defaultSetAllocation_weaken :
    MissingRootStillAllocatesDefaultDependencySet → MissingRootStillAllocatesDefaultDependencySetReasonable :=
  fun h ops deps root before _ => h ops deps root before

theorem defaultSetAllocation_proven : MissingRootStillAllocatesDefaultDependencySet := by
  intro ops deps root before err failed
  simp [collect_all_deps_with_default_native, collect_all_deps_native, dependencyLookup,
    Bind.bind, JuliaLean.base.locks_mt.instMonadM, failed]

theorem defaultSetAllocation_reasonable_proven : MissingRootStillAllocatesDefaultDependencySetReasonable :=
  defaultSetAllocation_weaken defaultSetAllocation_proven

def CycleDiagnosticRejectsNonBooleanColor : Prop :=
  ∀ (Io V Ty : Type) (any : show.AnyOps V Ty) (io : show.IOContext Io V) value
    pkgHash colorHash tables parents skipped cycles,
    show.get_IOContext show.symEq io "color" false = .inl value →
    any.asBool value = none →
    excluded_circular_deps_explanation_native any io pkgHash colorHash tables parents skipped cycles =
      .error (.inl .typeError)

theorem cycleColorType_proven : CycleDiagnosticRejectsNonBooleanColor := by
  intro Io V Ty any io value pkgHash colorHash tables parents skipped cycles got wrongType
  simp [excluded_circular_deps_explanation_native, show.assertBool, got, wrongType,
    Bind.bind, Except.bind, Except.mapError, show.throwShow]
  rfl

def CycleDiagnosticRejectsNonBooleanColorReasonable : Prop :=
  ∀ (Io V Ty : Type) (any : show.AnyOps V Ty) (io : show.IOContext Io V) value
    pkgHash colorHash tables parents skipped cycles,
    ReasonableShape [(skipped.length : Int)] → ReasonableShape [(cycles.length : Int)] →
    show.get_IOContext show.symEq io "color" false = .inl value →
    any.asBool value = none →
    excluded_circular_deps_explanation_native any io pkgHash colorHash tables parents skipped cycles =
      .error (.inl .typeError)

theorem cycleColorType_weaken :
    CycleDiagnosticRejectsNonBooleanColor → CycleDiagnosticRejectsNonBooleanColorReasonable :=
  fun h Io V Ty any io value pkgHash colorHash tables parents skipped cycles _ _ =>
    h Io V Ty any io value pkgHash colorHash tables parents skipped cycles

theorem cycleColorType_reasonable_proven : CycleDiagnosticRejectsNonBooleanColorReasonable :=
  cycleColorType_weaken cycleColorType_proven

def VisitedNodeSkipsIndirectTraversal : Prop :=
  ∀ ops deps visited out root world,
    JuliaLean.base.set.setInMethod ops root (world visited) = .ok true →
    visit_indirect_deps_native ops deps visited out root world = some (.ok ((), world))

def VisitedNodeSkipsIndirectTraversalReasonable : Prop :=
  ∀ ops (deps : dict.DictState PkgId (List PkgId)) visited out root world,
    ReasonableShape [(deps.size : Int)] →
    JuliaLean.base.set.setInMethod ops root (world visited) = .ok true →
    visit_indirect_deps_native ops deps visited out root world = some (.ok ((), world))

theorem visitedNode_weaken :
    VisitedNodeSkipsIndirectTraversal → VisitedNodeSkipsIndirectTraversalReasonable :=
  fun h ops deps visited out root world _ present => h ops deps visited out root world present

theorem visitedNode_proven : VisitedNodeSkipsIndirectTraversal := by
  intro ops deps visited out root world present
  unfold visit_indirect_deps_native JuliaLean.base.locks_mt.loop
  simp only [Bind.bind, Pure.pure, JuliaLean.base.locks_mt.instMonadM,
    JuliaLean.base.precompilation.dependencyMembership, present]
  unfold JuliaLean.base.locks_mt.loop
  rfl

theorem visitedNode_reasonable_proven : VisitedNodeSkipsIndirectTraversalReasonable :=
  visitedNode_weaken visitedNode_proven

def KnownUuidSkipsReachability : Prop :=
  ∀ ops deps ref root world,
    JuliaLean.base.set.setInMethod ops root (world ref) = .ok true →
    collect_reachable_native ops deps ref root world = some (.ok ((), world))

def KnownUuidSkipsReachabilityReasonable : Prop :=
  ∀ ops (deps : dict.DictState UUID (List UUID)) ref root world,
    ReasonableShape [(deps.size : Int)] →
    JuliaLean.base.set.setInMethod ops root (world ref) = .ok true →
    collect_reachable_native ops deps ref root world = some (.ok ((), world))

theorem knownUuid_weaken : KnownUuidSkipsReachability → KnownUuidSkipsReachabilityReasonable :=
  fun h ops deps ref root world _ present => h ops deps ref root world present

theorem knownUuid_proven : KnownUuidSkipsReachability := by
  intro ops deps ref root world present
  unfold collect_reachable_native JuliaLean.base.locks_mt.loop
  simp only [Bind.bind, Pure.pure, JuliaLean.base.locks_mt.instMonadM,
    JuliaLean.base.precompilation.dependencyMembership, present]
  unfold JuliaLean.base.locks_mt.loop
  unfold JuliaLean.base.locks_mt.loop
  rfl

theorem knownUuid_reasonable_proven : KnownUuidSkipsReachabilityReasonable :=
  knownUuid_weaken knownUuid_proven

def EmptyGraphSkipsCycleNotifications : Prop :=
  ∀ (W Cmd Flags Event Q L Tok Wake Io V Ty : Type) hash tablesz
    (liftDict : {A : Type} → dict.DictResult A → locks_mt.M PError W A)
    (events : lock.EventOps PError W Event Q L Tok Wake)
    (direct : dict.DictState PkgId (List PkgId)) serial
    (processed : dict.DictState (PkgId × (Cmd × Flags)) Event)
    (ctx : show.IOContext Io V) (any : show.AnyOps V Ty) parents colorHash colors
    (liftText : {A : Type} → Except (show.ShowError ⊕ dict.DictError) A → locks_mt.M PError W A)
    (lockIO : {A : Type} → show.IOContext Io V → locks_mt.M PError W A → locks_mt.M PError W A)
    styled print warning before,
    liftDict (dict.iteratePart direct .keys direct.idxfloor) before = some (.ok (none, before)) →
    detect_circular_deps_native hash tablesz liftDict events direct serial processed ctx any parents
      colorHash colors liftText lockIO styled print warning before = some (.ok ([], before))

theorem emptyGraphSkipsCycles_proven : EmptyGraphSkipsCycleNotifications := by
  intro W Cmd Flags Event Q L Tok Wake Io V Ty hash tablesz ld events direct serial
    processed ctx any parents colorHash colors lt li styled print warning before empty
  simp only [detect_circular_deps_native, Bind.bind, locks_mt.instMonadM]
  rw [locks_mt.loop.eq_def]
  simp [Bind.bind, Pure.pure, locks_mt.instMonadM, empty]

def GraphRootReadErrorSkipsTraversal : Prop :=
  ∀ W X Y E D CI CF V SHA1 (g : GraphDictionaryOps W) (o : loading.LOps X Y E D CI CF V)
    sysimage debug (env : ExplicitEnv dict.DictState SHA1) fromLoading requested before err after,
    graphAllRows g env.workspace_deps before = some (.error (err, after)) →
    build_dep_graph_native g o sysimage debug env true fromLoading requested before = some (.error (err, after))

theorem graphRootReadError_proven : GraphRootReadErrorSkipsTraversal := by
  intro W X Y E D CI CF V SHA1 g o sysimage debug env fromLoading requested before err after failed
  simp [build_dep_graph_native, Bind.bind, locks_mt.instMonadM, failed]

def GraphRootReadErrorSkipsTraversalReasonable : Prop :=
  ∀ W X Y E D CI CF V SHA1 (g : GraphDictionaryOps W) (o : loading.LOps X Y E D CI CF V)
    sysimage debug (env : ExplicitEnv dict.DictState SHA1) fromLoading requested before err after,
    ReasonableShape [(env.workspace_deps.size : Int)] → ReasonableShape [(requested.length : Int)] →
    graphAllRows g env.workspace_deps before = some (.error (err, after)) →
    build_dep_graph_native g o sysimage debug env true fromLoading requested before = some (.error (err, after))

theorem graphRootReadError_weaken :
    GraphRootReadErrorSkipsTraversal → GraphRootReadErrorSkipsTraversalReasonable :=
  fun h W X Y E D CI CF V SHA1 g o sysimage debug env fromLoading requested before err after _ _ =>
    h W X Y E D CI CF V SHA1 g o sysimage debug env fromLoading requested before err after

theorem graphRootReadError_reasonable_proven : GraphRootReadErrorSkipsTraversalReasonable :=
  graphRootReadError_weaken graphRootReadError_proven

def entries : List Entry := [
  { id := "precompilation-graph-root-error-skips-traversal", juliaFile := "base/precompilation.jl"
    juliaFns := ["build_dep_graph"]
    statement := "In manifest mode, failure to read workspace roots stops graph building before package traversal."
    source := "base/precompilation.jl:1022-1141", status := .proven
    prop := ``GraphRootReadErrorSkipsTraversal, thm := some ``graphRootReadError_proven
    rprop := some ``GraphRootReadErrorSkipsTraversalReasonable, rweaken := some ``graphRootReadError_weaken
    rstatus := .proven, rthm := some ``graphRootReadError_reasonable_proven },
  { id := "precompilation-empty-graph-skips-cycle-notifications", juliaFile := "base/precompilation.jl"
    juliaFns := ["detect_circular_deps!"]
    statement := "An empty dependency graph returns no circular packages without notifying events or printing a warning."
    source := "base/precompilation.jl:1145-1164", status := .proven
    prop := ``EmptyGraphSkipsCycleNotifications, thm := some ``emptyGraphSkipsCycles_proven },
  { id := "precompilation-full-name-without-parent", juliaFile := "base/precompilation.jl"
    juliaFns := ["full_name"]
    statement := "Without an extension parent, the package name is returned without qualification."
    source := "base/precompilation.jl:916-922", status := .proven
    prop := ``UnqualifiedName, thm := some ``unqualifiedName_proven },
  { id := "precompilation-reachable-uuid-available", juliaFile := "base/precompilation.jl"
    juliaFns := ["available"]
    statement := "A reachable UUID is available without consulting the loaded set, name table, or sysimage."
    source := "base/precompilation.jl:1417-1418", status := .proven
    prop := ``KnownDependencyAvailable, thm := some ``knownDependency_proven },
  { id := "precompilation-loading-label-without-parent", juliaFile := "base/precompilation.jl"
    juliaFns := ["label"]
    statement := "A package without an extension parent uses the ordinary loading log label."
    source := "base/precompilation.jl:1449", status := .proven
    prop := ``PlainLoadingLabel, thm := some ``plainLoadingLabel_proven },
  { id := "precompilation-flags-reason-required", juliaFile := "base/precompilation.jl"
    juliaFns := ["only_flags_mismatch"]
    statement := "A rejection cannot be attributed solely to flags unless the flags reason is present."
    source := "base/precompilation.jl:2346-2349", status := .proven
    prop := ``MissingFlagMismatch, thm := some ``missingFlagMismatch_proven
    rprop := some ``MissingFlagMismatchReasonable, rweaken := some ``missingFlagMismatch_weaken
    rstatus := .proven, rthm := some ``missingFlagMismatch_reasonable_proven },
  { id := "precompilation-dependency-root-error-leaves-set", juliaFile := "base/precompilation.jl"
    juliaFns := ["collect_all_deps"]
    statement := "If reading the root's dependency row fails, the caller's set and all other sets are unchanged."
    source := "base/precompilation.jl:995-1003", status := .proven
    prop := ``UnknownDependencyPreservesSet, thm := some ``unknownDependency_proven
    rprop := some ``UnknownDependencyPreservesSetReasonable, rweaken := some ``unknownDependency_weaken
    rstatus := .proven, rthm := some ``unknownDependency_reasonable_proven },
  { id := "precompilation-no-dependencies-no-job-lookup", juliaFile := "base/precompilation.jl"
    juliaFns := ["failed_dependency"]
    statement := "An empty dependency vector produces no failure without locking or inspecting the job tables."
    source := "base/precompilation.jl:2665-2673", status := .proven
    prop := ``EmptyDependencyListDoesNotLookUpJobs, thm := some ``emptyDependencies_proven },
  { id := "precompilation-cycle-mark-cache-hit", juliaFile := "base/precompilation.jl"
    juliaFns := ["scan_pkg!"]
    statement := "A memoized cycle status returns immediately without traversing dependencies or mutating the scan state."
    source := "base/precompilation.jl:960-966", status := .proven
    prop := ``CachedCycleMarkSkipsTraversal, thm := some ``cachedCycleMark_proven
    rprop := some ``CachedCycleMarkSkipsTraversalReasonable, rweaken := some ``cachedCycleMark_weaken
    rstatus := .proven, rthm := some ``cachedCycleMark_reasonable_proven },
  { id := "precompilation-cycle-lookup-error-keeps-stack", juliaFile := "base/precompilation.jl"
    juliaFns := ["scan_deps!"]
    statement := "A failed dependency lookup preserves the stack push already performed by the scan."
    source := "base/precompilation.jl:967-992", status := .proven
    prop := ``CycleLookupFailureKeepsStackPush, thm := some ``cycleLookupFailure_proven
    rprop := some ``CycleLookupFailureKeepsStackPushReasonable, rweaken := some ``cycleLookupFailure_weaken
    rstatus := .proven, rthm := some ``cycleLookupFailure_reasonable_proven },
  { id := "precompilation-no-graph-filter-without-requests", juliaFile := "base/precompilation.jl"
    juliaFns := ["filter_dep_graph!"]
    statement := "Without requested names, graph filtration reports false and keeps the original graph."
    source := "base/precompilation.jl:1168-1190", status := .proven
    prop := ``EmptyGraphRequestLeavesGraph, thm := some ``emptyGraphRequest_proven
    rprop := some ``EmptyGraphRequestLeavesGraphReasonable, rweaken := some ``emptyGraphRequest_weaken
    rstatus := .proven, rthm := some ``emptyGraphRequest_reasonable_proven },
  { id := "precompilation-already-visited-dependency-skips-traversal", juliaFile := "base/precompilation.jl"
    juliaFns := ["visit_indirect_deps!"]
    statement := "A visited node leaves both input sets unchanged and does not read the dependency dictionary."
    source := "base/precompilation.jl:1005-1018", status := .proven
    prop := ``VisitedNodeSkipsIndirectTraversal, thm := some ``visitedNode_proven
    rprop := some ``VisitedNodeSkipsIndirectTraversalReasonable, rweaken := some ``visitedNode_weaken
    rstatus := .proven, rthm := some ``visitedNode_reasonable_proven },
  { id := "precompilation-known-uuid-skips-reachability", juliaFile := "base/precompilation.jl"
    juliaFns := ["_collect_reachable!"]
    statement := "A UUID already in the reachable set leaves the set unchanged without reading its dependencies."
    source := "base/precompilation.jl:1965-1971", status := .proven
    prop := ``KnownUuidSkipsReachability, thm := some ``knownUuid_proven
    rprop := some ``KnownUuidSkipsReachabilityReasonable, rweaken := some ``knownUuid_weaken
    rstatus := .proven, rthm := some ``knownUuid_reasonable_proven },
  { id := "precompilation-dependency-default-set-before-root-lookup", juliaFile := "base/precompilation.jl"
    juliaFns := ["collect_all_deps"]
    statement := "The default set is allocated before the root lookup and is still fresh and empty if that lookup fails."
    source := "base/precompilation.jl:995-1003", status := .proven
    prop := ``MissingRootStillAllocatesDefaultDependencySet, thm := some ``defaultSetAllocation_proven
    rprop := some ``MissingRootStillAllocatesDefaultDependencySetReasonable, rweaken := some ``defaultSetAllocation_weaken
    rstatus := .proven, rthm := some ``defaultSetAllocation_reasonable_proven },
  { id := "precompilation-cycle-diagnostic-requires-boolean-color", juliaFile := "base/precompilation.jl"
    juliaFns := ["excluded_circular_deps_explanation"]
    statement := "A non-Boolean color property raises a type error before the cycle diagnostic formats any package."
    source := "base/precompilation.jl:924-957", status := .proven
    prop := ``CycleDiagnosticRejectsNonBooleanColor, thm := some ``cycleColorType_proven
    rprop := some ``CycleDiagnosticRejectsNonBooleanColorReasonable, rweaken := some ``cycleColorType_weaken
    rstatus := .proven, rthm := some ``cycleColorType_reasonable_proven },
  { id := "precompilation-empty-cycle-explanation", juliaFile := "base/precompilation.jl"
    juliaFns := ["excluded_circular_deps_explanation"]
    statement := "With no cycle list or skipped packages, the diagnostic has no package rows or dependent section."
    source := "base/precompilation.jl:924-957", status := .proven
    prop := ``EmptyCycleExplanation, thm := some ``emptyCycleExplanation_proven }
]

end JuliaLean.Proofs.base.precompilation.GraphContracts
