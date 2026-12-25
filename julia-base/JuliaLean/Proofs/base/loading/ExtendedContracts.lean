import JuliaLean.base.loading
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.toml.parser
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.loading.ExtendedContracts

open JuliaLean JuliaLean.base.loading JuliaLean.Registry

private abbrev run {State Error Value : Type}
    (action : ExceptT Error (StateT State Option) Value) (state : State) :=
  action.run state

private theorem run_bind {State Error A B : Type}
    (first : ExceptT Error (StateT State Option) A)
    (next : A → ExceptT Error (StateT State Option) B) (state : State) :
    run (first >>= next) state =
      match run first state with
      | none => none
      | some (.error error, after) => some (.error error, after)
      | some (.ok value, after) => run (next value) after := by
  simp only [run, ExceptT.run, StateT.run, Bind.bind, ExceptT.bind, ExceptT.mk,
    ExceptT.bindCont, StateT.bind, Option.bind]
  cases first state with
  | none => rfl
  | some result => obtain ⟨reply, _⟩ := result; cases reply <;> rfl

section

variable {X Y E D CI CF V : Type}

private theorem run_lock (o : LOps X Y E D CI CF V) {A : Type}
    (body : LM o A) (state : World X D CI CF) :
    run (withLock o body) state =
      (run body { state with require_lock := state.require_lock + 1 }).map
        fun (reply, after) => (reply, { after with require_lock := after.require_lock - 1 }) := by
  simp only [run, withLock, ExceptT.run, ExceptT.mk, StateT.run, Bind.bind, StateT.bind,
    Option.bind, Pure.pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet]
  cases body { state with require_lock := state.require_lock + 1 } <;> rfl

private theorem projectLocked (o : LOps X Y E D CI CF V) {A B : Type}
    (select : A → B) (action : LM o A) (state : World X D CI CF) :
    run (withLock o (do return select (← action))) state =
      (run action { state with require_lock := state.require_lock + 1 }).map
        fun (reply, after) =>
          (reply.map select, { after with require_lock := after.require_lock - 1 }) := by
  rw [run_lock, run_bind]
  cases run action { state with require_lock := state.require_lock + 1 } with
  | none => rfl
  | some pair => obtain ⟨reply, _⟩ := pair; cases reply <;> rfl

/-- Looking up a package by its own name returns its identity without consulting
the environment stack or modifying the loading cache. -/
theorem identifyOwnName (o : LOps X Y E D CI CF V)
    (pkg : JuliaLean.base.pkgid.PkgId) (state : World X D CI CF) :
    run (identify_package_env_PkgId o pkg pkg.name) state =
      some (.ok (some (pkg, none)), state) := by
  unfold identify_package_env_PkgId
  simp only [beq_self_eq_true, ↓reduceIte] <;> rfl

/-- All identify_package overloads retain the environment lookup's outcome
and state, excluding the environment label from a successful result. -/
theorem identifyByName (o : LOps X Y E D CI CF V) (name : Bytes) (state : World X D CI CF) :
    run (identify_package_String o name) state =
      (run (identify_package_env_String o name)
        { state with require_lock := state.require_lock + 1 }).map
        fun (reply, after) =>
          (reply.map (Option.map Prod.fst), { after with require_lock := after.require_lock - 1 }) :=
  projectLocked o _ (identify_package_env_String o name) state

theorem identifyByPkgId (o : LOps X Y E D CI CF V) (pkg : JuliaLean.base.pkgid.PkgId)
    (name : Bytes) (state : World X D CI CF) :
    run (identify_package_PkgId o pkg name) state =
      (run (identify_package_env_PkgId o pkg name)
        { state with require_lock := state.require_lock + 1 }).map
        fun (reply, after) =>
          (reply.map (Option.map Prod.fst), { after with require_lock := after.require_lock - 1 }) :=
  projectLocked o _ (identify_package_env_PkgId o pkg name) state

theorem identifyByModule {Mod : Type} (o : LOps X Y E D CI CF V)
    (uuid : Mod → JInt .u64 × JInt .u64) (rootName : Mod → Bytes)
    (mod : Mod) (name : Bytes) (state : World X D CI CF) :
    run (identify_package_Module o uuid rootName mod name) state =
      (run (identify_package_env_Module o uuid rootName mod name)
        { state with require_lock := state.require_lock + 1 }).map
        fun (reply, after) =>
          (reply.map (Option.map Prod.fst), { after with require_lock := after.require_lock - 1 }) :=
  projectLocked o _ (identify_package_env_Module o uuid rootName mod name) state

private theorem run_getWorld (o : LOps X Y E D CI CF V) (state : World X D CI CF) :
    run (getW o) state = some (.ok state, state) := rfl

/-- Package location exposes the path in the selected load specification;
both wrappers preserve lookup exceptions, state changes, and divergence.
Without a stop environment, `locate_package_load_spec` first consults the
packages resolved by the parent precompile driver, so that table must be absent. -/
theorem locatePathProjection (o : LOps X Y E D CI CF V) (pkg : JuliaLean.base.pkgid.PkgId)
    (stop : Option Bytes) (state : World X D CI CF)
    (unresolved : (if stop.isNone then preresolved_table state else none) = none) :
    run (locate_package o pkg stop) state =
      (run (locate_package_load_spec o pkg stop) state).map
        fun (reply, after) => (reply.map (Option.map PkgLoadSpec.path), after) := by
  have table : (if stop.isNone then
      preresolved_table { state with require_lock := state.require_lock + 1 } else none) = none :=
    unresolved
  unfold locate_package locate_package_load_spec
  simp only [run_lock, run_bind, run_getWorld, table]
  cases run (locate_package_env o pkg stop) { state with require_lock := state.require_lock + 1 } with
  | none => rfl
  | some pair =>
      obtain ⟨reply, _⟩ := pair
      cases reply with
      | error => rfl
      | ok value => cases value <;> rfl

/-- Conversion failure keeps its actual state, while success installs the
converted dictionary and retains the exact parser reference. -/
theorem tomlCacheConversion {S Input : Type}
    (o : LOps X Y E D CI CF V)
    (convert : Input → TCM o S (TOMLField S (AMap Bytes (TOMLField S CachedTOMLDict))))
    (parser : TOMLField S (JuliaLean.base.toml.parser.Parser X D CI CF))
    (input : Input) (state : S) :
    run (TOMLCache_fromDict o convert parser input) state =
      (run (convert input) state).map fun (reply, after) =>
        (reply.map fun dictionary : TOMLField S (AMap Bytes (TOMLField S CachedTOMLDict)) =>
          (⟨parser, dictionary⟩ : TOMLCacheRef S X D CI CF), after) := by
  unfold TOMLCache_fromDict
  rw [run_bind]
  cases run (convert input) state with
  | none => rfl
  | some pair => obtain ⟨reply, _⟩ := pair; cases reply <;> rfl

private theorem run_lift (o : LOps X Y E D CI CF V) {A : Type}
    (result : Except (LErr E) A) (state : World X D CI CF) :
    run (liftL o result) state = some (result, state) := by
  cases result <;> rfl

/-- Reusing the published metadata bypasses reading and reparsing the file. -/
theorem refreshReturnsCachedOnEqualStat (o : LOps X Y E D CI CF V)
    (entry : CachedTOMLDict) (stat : StatStruct) (state : World X D CI CF)
    (hstat : o.fs.stat entry.path = .ok stat)
    (hequal : (stat.inode != entry.inode ||
      !JuliaLean.base.float.eq_float stat.mtime entry.mtime || entry.size != stat.size) = false) :
    run (get_updated_dict o entry.path entry) state = some (.ok entry.d, state) := by
  unfold get_updated_dict
  simp only [run_bind, run_lift, hstat, hequal, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Constructing the lazy candidate iterator leaves each depot unopened.
Its initial state contains only the package and the chosen depot order. -/
theorem lazyCandidatesStartEmpty (o : LOps X Y E D CI CF V) (ops : CacheCandidateOps o)
    (pkg : JuliaLean.base.pkgid.PkgId) (source : Bytes) (depots : Option (List Bytes))
    (before after : World X D CI CF) (order : List Bytes)
    (h : run (cache_search_depots o ops source depots) before = some (.ok order, after)) :
    run (lazy_cachefile_candidates o ops pkg source depots) before =
      some (.ok ⟨id, ⟨pkg, order, []⟩⟩, after) := by
  unfold lazy_cachefile_candidates
  rw [run_bind, h]
  rfl

private theorem cacheCandidatesInOrder (o : LOps X Y E D CI CF V) (ops : CacheCandidateOps o)
    (pkg : JuliaLean.base.pkgid.PkgId) (depots : List Bytes) (reversed : CacheCandidates) :
    cacheCandidatesAllDepotsLoop o ops pkg depots reversed =
      (do
        let groups ← depots.mapM (cachefile_candidates_in_depot o ops pkg)
        pure (reversed.reverse ++ groups.flatten)) := by
  induction depots generalizing reversed with
  | nil => simp [cacheCandidatesAllDepotsLoop]
  | cons depot rest ih =>
      simp only [cacheCandidatesAllDepotsLoop, List.mapM_cons, bind_assoc, pure_bind,
        ih, List.flatten_cons, List.reverse_append, List.reverse_reverse, List.append_assoc]

/-- The eager search sorts globally after enumerating each depot in order.
The result retains failures or divergence from any reached depot operation. -/
theorem eagerCandidatesGlobalSort (o : LOps X Y E D CI CF V) (ops : CacheCandidateOps o)
    (pkg : JuliaLean.base.pkgid.PkgId) (depots : List Bytes) :
    find_all_in_cache_path o ops pkg (some depots) =
      (do
        let groups ← depots.mapM (cachefile_candidates_in_depot o ops pkg)
        sort_cachefile_candidates! o ops groups.flatten) := by
  simp only [find_all_in_cache_path, pure_bind, cacheCandidatesInOrder, List.reverse_nil,
    List.nil_append, bind_assoc]

/-- If the root module has no source path, package-directory lookup returns
the absence without inspecting any supplied path components. -/
theorem packageDirWithoutOrigin {Mod : Type} (o : LOps X Y E D CI CF V)
    (root : Mod → Mod) (origin : Mod → LM o (Option Bytes)) (mod : Mod)
    (parts : List Bytes) (before after : World X D CI CF)
    (h : run (origin (root mod)) before = some (.ok none, after)) :
    run (pkgdir o root origin mod parts) before = some (.ok none, after) := by
  unfold pkgdir
  rw [run_bind, h]
  rfl

/-- A UUID lookup starts after parsing succeeds. The parse error and its
state are returned unchanged if parsing fails. -/
theorem uuidNameAfterParse (o : LOps X Y E D CI CF V) (file : Bytes)
    (uuid : JuliaLean.base.uuid.UUID) (state : World X D CI CF) :
    run (get_uuid_name_String o file uuid) state =
      match run (parsed_toml o file) state with
      | none => none
      | some (.error error, after) => some (.error error, after)
      | some (.ok dictionary, after) => run (get_uuid_name_Dict o dictionary uuid) after := by
  unfold get_uuid_name_String
  rw [run_bind]
  cases run (parsed_toml o file) state with
  | none => rfl
  | some result => obtain ⟨reply, _⟩ := result; cases reply <;> rfl

/-- With ordinary successful path operations, relocation substitutes only
the first matching depot, and leaves a nonmatching path unchanged. -/
theorem replaceDepotFirstMatch (o : LOps X Y E D CI CF V) (path : Bytes)
    (platform : JuliaLean.base.path.Platform) (prefixMatch : Bytes → Bool) (depots : List Bytes)
    (hplatform : pathPlatform o = pure platform)
    (hprefix : ∀ depot, startswith o path (depot ++ [JuliaLean.base.path.pathsep platform]) =
      pure (prefixMatch depot)) :
    replace_depot_path o path (some depots) =
      pure ((depots.find? fun depot => prefixMatch depot || path == depot).elim path
        fun depot => lit "@depot" ++ path.drop depot.length) := by
  unfold replace_depot_path
  simp only [pure_bind]
  induction depots with
  | nil => rfl
  | cons depot rest ih =>
      have head : startswith o path (depot ++ [JuliaLean.base.path.pathsep platform]) =
          pure (prefixMatch depot) := hprefix depot
      simp only [replaceDepotLoop, hplatform, pure_bind, head, List.find?_cons]
      cases prefixMatch depot <;> cases path == depot <;> simp [ih]

private theorem run_bind_ok {S Err A B : Type}
    (first : ExceptT Err (StateT S Option) A)
    (next : A → ExceptT Err (StateT S Option) B)
    (initial after : S) (value : A) (ran : run first initial = some (.ok value, after)) :
    run (first >>= next) initial = run (next value) after := by
  rw [run_bind, ran]

private theorem run_bind_error {S Err A B : Type}
    (first : ExceptT Err (StateT S Option) A)
    (next : A → ExceptT Err (StateT S Option) B)
    (initial after : S) (error : Err) (ran : run first initial = some (.error error, after)) :
    run (first >>= next) initial = some (.error error, after) := by
  rw [run_bind, ran]

private theorem run_lift_ok (o : LOps X Y E D CI CF V) {A B : Type}
    (input : Except (LErr E) A) (next : A → LM o B)
    (state : World X D CI CF) (value : A) (result : input = .ok value) :
    run (liftL o input >>= next) state = run (next value) state :=
  run_bind_ok _ _ _ _ _ ((run_lift o input state).trans
    (congrArg (fun reply => some (reply, state)) result))

private theorem run_modified (o : LOps X Y E D CI CF V) {A : Type}
    (f : World X D CI CF → World X D CI CF) (next : LM o A) (state : World X D CI CF) :
    run (modifyW o f >>= fun _ => next) state = run next (f state) :=
  run_bind_ok _ _ _ _ () rfl

private theorem run_branch {S Err A : Type} (test : Bool) (passed failed : ExceptT Err (StateT S Option) A)
    (state : S) (h : test = true) :
    run (if test then passed else failed) state = run passed state :=
  congrArg (fun action => run action state) (if_pos h)

set_option maxRecDepth 16384 in
private theorem refreshedFingerprint (o : LOps X Y E D CI CF V)
    (entry : CachedTOMLDict) (stat : StatStruct) (bytes : Bytes) (hash : JInt .u32)
    (initial : World X D CI CF)
    (hstat : o.fs.stat entry.path = .ok stat)
    (hchanged : (stat.inode != entry.inode ||
      !JuliaLean.base.float.eq_float stat.mtime entry.mtime || entry.size != stat.size) = true)
    (hread : o.fs.read entry.path = .ok bytes)
    (hhash : loadingCrc32cBytes o bytes = .ok hash) (hdifferent : (hash != entry.hash) = true) :
    let published : CachedTOMLDict := ⟨entry.path, stat.inode, stat.mtime, stat.size, hash, entry.d⟩
    run (get_updated_dict o entry.path entry) initial =
      run (do
        let d ← tomlParse o bytes entry.path
        let refreshed := { published with d }
        modifyW o fun w => { w with toml_cache := w.toml_cache.set entry.path refreshed }
        pure d) { initial with toml_cache := initial.toml_cache.set entry.path published } := by
  dsimp only
  unfold get_updated_dict
  rw [run_lift_ok o _ _ initial stat hstat]
  rw [run_branch _ _ _ initial hchanged]
  rw [run_lift_ok o _ _ initial bytes hread]
  rw [run_lift_ok o _ _ initial hash hhash]
  rw [run_branch _ _ _ initial hdifferent]
  rw [run_modified]

private theorem run_setWorld (o : LOps X Y E D CI CF V)
    (state : World X D CI CF) (f : World X D CI CF → World X D CI CF) :
    run (modifyW o f) state = some (.ok (), f state) := rfl

private theorem runTomlSuccessful (o : LOps X Y E D CI CF V) {A : Type}
    (action : JuliaLean.base.toml.parser.PM o.toml A) (state : World X D CI CF)
    (value : A) (parser : JuliaLean.base.toml.parser.Parser X D CI CF)
    (parsed : JuliaLean.base.toml.parser.runP o.toml action state.toml_parser =
      some (.ok (.ok value, parser))) :
    run (runToml o action) state = some (.ok value, { state with toml_parser := parser }) := by
  unfold runToml
  simp only [run_bind, run_getWorld, parsed, run_setWorld] <;> rfl

private theorem runTomlParserError (o : LOps X Y E D CI CF V) {A : Type}
    (action : JuliaLean.base.toml.parser.PM o.toml A) (state : World X D CI CF)
    (error : JuliaLean.base.toml.parser.ParserError)
    (parsed : JuliaLean.base.toml.parser.runP o.toml action state.toml_parser =
      some (.error (.parserError error))) :
    run (runToml o action) state = some (.error (.toml (.parserError error)), state) := by
  unfold runToml
  simp only [run_bind, run_getWorld, parsed] <;> rfl

private theorem run_then {S Err A B : Type}
    (first : ExceptT Err (StateT S Option) A)
    (next : ExceptT Err (StateT S Option) B)
    (initial middle final : S) (value : A) (result : Except Err B)
    (ranFirst : run first initial = some (.ok value, middle))
    (ranNext : run next middle = some (result, final)) :
    run (first >>= fun _ => next) initial = some (result, final) := by
  rw [run_bind, ranFirst]
  exact ranNext

/-- Parser reinitialization commits before the syntax error is returned. -/
theorem tomlParseSyntaxError (o : LOps X Y E D CI CF V)
    (bytes file : Bytes) (state : World X D CI CF)
    (parser : JuliaLean.base.toml.parser.Parser X D CI CF)
    (error : JuliaLean.base.toml.parser.ParserError)
    (reinit : JuliaLean.base.toml.parser.runP o.toml
      (JuliaLean.base.toml.parser.reinit o.toml bytes (some file)) state.toml_parser =
        some (.ok (.ok (), parser)))
    (reject : JuliaLean.base.toml.parser.runP o.toml
      (JuliaLean.base.toml.parser.parse o.toml) parser = some (.error (.parserError error))) :
    run (tomlParse o bytes file) state =
      some (.error (.toml (.parserError error)), { state with toml_parser := parser }) :=
  run_then _ _ state _ _ () _
    (runTomlSuccessful _ _ _ _ _ reinit) (runTomlParserError _ _ _ _ reject)

/-- A failed parse leaves the replacement fingerprint paired with the old reference. -/
theorem refreshFailedFingerprint (o : LOps X Y E D CI CF V)
    (entry : CachedTOMLDict) (stat : StatStruct) (bytes : Bytes) (hash : JInt .u32)
    (initial after : World X D CI CF) (error : LErr E)
    (hstat : o.fs.stat entry.path = .ok stat)
    (hchanged : (stat.inode != entry.inode ||
      !JuliaLean.base.float.eq_float stat.mtime entry.mtime || entry.size != stat.size) = true)
    (hread : o.fs.read entry.path = .ok bytes)
    (hhash : loadingCrc32cBytes o bytes = .ok hash) (hdifferent : (hash != entry.hash) = true) :
    let published : CachedTOMLDict := ⟨entry.path, stat.inode, stat.mtime, stat.size, hash, entry.d⟩
    run (tomlParse o bytes entry.path)
        { initial with toml_cache := initial.toml_cache.set entry.path published } =
      some (.error error, after) →
    run (get_updated_dict o entry.path entry) initial = some (.error error, after) := by
  dsimp only
  intro parsed
  exact (refreshedFingerprint o entry stat bytes hash initial hstat hchanged hread hhash hdifferent).trans
    (run_bind_error _ _ _ after error parsed)

private theorem lookupSet {A : Type} (cache : AMap Bytes A) (key : Bytes) (value : A) :
    (cache.set key value).get key = some value := by
  have updated : (cache.map fun (k, a) => if k == key then (k, value) else (k, a)).lookup key =
      (cache.lookup key).map (fun _ => value) := by
    induction cache with
    | nil => rfl
    | cons head tail ih =>
        obtain ⟨k, a⟩ := head
        by_cases same : k = key
        · subst k; simp [List.lookup]
        · have opposite : (key == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
          have forward : (k == key) = false := beq_eq_false_iff_ne.mpr same
          simpa only [List.map_cons, List.lookup, forward, opposite, Bool.false_eq_true,
            ↓reduceIte] using ih
  unfold AMap.set AMap.get
  cases existing : cache.lookup key with
  | none => simp [existing, List.lookup_append]
  | some old =>
      simp only [existing, Option.isSome_some, ↓reduceIte]
      exact updated.trans (congrArg (Option.map fun _ => value) existing)

/-- On a syntax error, retrying unchanged metadata admits the old dictionary. -/
theorem refreshSyntaxErrorReusesCache (o : LOps X Y E D CI CF V)
    (entry : CachedTOMLDict) (stat : StatStruct) (bytes : Bytes) (hash : JInt .u32)
    (initial : World X D CI CF) (parser : JuliaLean.base.toml.parser.Parser X D CI CF)
    (error : JuliaLean.base.toml.parser.ParserError)
    (hstat : o.fs.stat entry.path = .ok stat)
    (hchanged : (stat.inode != entry.inode ||
      !JuliaLean.base.float.eq_float stat.mtime entry.mtime || entry.size != stat.size) = true)
    (hread : o.fs.read entry.path = .ok bytes)
    (hhash : loadingCrc32cBytes o bytes = .ok hash) (hdifferent : (hash != entry.hash) = true)
    (hmtime : JuliaLean.base.float.eq_float stat.mtime stat.mtime = true)
    (reinit : JuliaLean.base.toml.parser.runP o.toml
      (JuliaLean.base.toml.parser.reinit o.toml bytes (some entry.path)) initial.toml_parser =
        some (.ok (.ok (), parser)))
    (reject : JuliaLean.base.toml.parser.runP o.toml
      (JuliaLean.base.toml.parser.parse o.toml) parser = some (.error (.parserError error))) :
    ∃ after cached,
      run (get_updated_dict o entry.path entry) initial =
        some (.error (.toml (.parserError error)), after) ∧
      after.toml_cache.get entry.path = some cached ∧
      run (get_updated_dict o entry.path cached) after = some (.ok entry.d, after) := by
  let cached : CachedTOMLDict := ⟨entry.path, stat.inode, stat.mtime, stat.size, hash, entry.d⟩
  let published := { initial with toml_cache := initial.toml_cache.set entry.path cached }
  let after := { published with toml_parser := parser }
  refine ⟨after, cached, ?_, lookupSet initial.toml_cache entry.path cached, ?_⟩
  · apply refreshFailedFingerprint o entry stat bytes hash initial after _ hstat hchanged
      hread hhash hdifferent
    exact tomlParseSyntaxError o bytes entry.path published parser error reinit reject
  · apply refreshReturnsCachedOnEqualStat o cached stat after hstat
    simp [cached, hmtime]

/-- If the default cache-path lookup fails, source lookup and locking are skipped. -/
theorem freshestPathCacheLookupError {Stream Mod Reason PrefValue : Type}
    (o : LOps X Y E D CI CF V) (ops : CacheFreshestOps o Stream Mod Reason PrefValue)
    (pkg : JuliaLean.base.pkgid.PkgId) (before after : World X D CI CF) (error : LErr E)
    (lookup : run (ops.cachePathsGet pkg) before = some (.error error, after)) :
    run (compilecacheFreshestPathSource o ops pkg) before = some (.error error, after) := by
  unfold compilecacheFreshestPathSource
  simp only [cachepaths_to_try, run_bind, lookup]

/-- The timestamp test applies to each include, independently of which
filenames the cache stores in its source text section. -/
theorem rawRelocatableConditions (header : ParsedCacheHeader) :
    cacheHeaderRelocatable header = true ↔
      ∀ inc ∈ header.includes,
        (lit "@depot").isPrefixOf inc.filename = true ∧
        JuliaLean.base.float.eq_float inc.mtime
          (JuliaLean.base.float.floatOfInt .f64 (i64 (-1))) = true := by
  simp only [cacheHeaderRelocatable, List.all_eq_true, Bool.and_eq_true]

/-- Vectors of different lengths are unequal before any element is compared. -/
theorem tomlArrayRejectsDifferentLengths {A B Elem : Type} (o : LOps X Y E D CI CF V)
    (elemsLeft : A → List Elem) (elemsRight : B → List Elem) (egal : Elem → Elem → LM o Bool)
    (a : A) (b : B) (state : World X D CI CF)
    (different : (elemsLeft a).length ≠ (elemsRight b).length) :
    run (toml_egal_array o elemsLeft elemsRight egal a b) state = some (.ok false, state) := by
  unfold toml_egal_array
  simp only [bne_iff_ne, ne_eq, different, not_false_eq_true, ↓reduceIte] <;> rfl

/-- A pinned require world bypasses the live counter and preserves the
invocation's result, effects, and divergence. -/
theorem requirePkgIdPinnedWorld {Mod : Type} (o : LOps X Y E D CI CF V)
    (readWorld counter : LM o (JInt .u64))
    (invoke : JInt .u64 → JuliaLean.base.pkgid.PkgId → LM o Mod)
    (pkg : JuliaLean.base.pkgid.PkgId) (before after : World X D CI CF) (age : JInt .u64)
    (read : run readWorld before = some (.ok age, after))
    (pinned : (age.val == IntTy.max .u64) = false) :
    run (requirePkgIdSource o readWorld counter invoke pkg) before = run (invoke age pkg) after := by
  unfold requirePkgIdSource
  rw [run_bind_ok _ _ _ _ _ read]
  simp only [pinned, Bool.false_eq_true, ↓reduceIte, pure_bind]

/-- Failure to allocate the copied module order keeps the allocator's state
and releases the lock. -/
theorem loadedModulesArrayAllocationError {Array Ref Mem : Type} (o : LOps X Y E D CI CF V)
    (loaded : LM o Array) (ref : Array → LM o Ref) (length : Array → LM o JInt64)
    (allocateMemory : Ref → JInt64 → LM o Mem) (memoryref : Mem → LM o Ref)
    (copySlots : Ref → Ref → JInt64 → LM o Unit)
    (size : Array → LM o (JInt64 × Unit)) (newArray : Ref → (JInt64 × Unit) → LM o Array)
    (initial read getRef getLength final : World X D CI CF)
    (array : Array) (source : Ref) (n : JInt64) (error : LErr E)
    (readLoaded : run loaded {initial with require_lock := initial.require_lock + 1} =
      some (.ok array, read))
    (readRef : run (ref array) read = some (.ok source, getRef))
    (readLength : run (length array) getRef = some (.ok n, getLength))
    (failed : run (allocateMemory source n) getLength = some (.error error, final)) :
    run (loadedModulesArraySource o loaded ref length allocateMemory memoryref copySlots size newArray)
        initial = some (.error error, {final with require_lock := final.require_lock - 1}) := by
  unfold loadedModulesArraySource
  rw [run_lock, run_bind_ok _ _ _ _ _ readLoaded]
  unfold JuliaLean.base.abstractarray.ArrayCallees.copyArray
  rw [run_bind_ok _ _ _ _ _ readRef, run_bind_ok _ _ _ _ _ readLength]
  rw [run_bind_error _ _ _ _ _ failed] <;> rfl

open JuliaLean.base.toml.parser (TOMLDictRef Val) in
/-- A selected empty dependency entry renders its name and project file in
source order and stops before any later dependency is read. -/
theorem expandDepsEmptyEntry (o : LOps X Y E D CI CF V)
    (reprString : Bytes → LM o Bytes) (project name : Bytes)
    (deps : List Bytes) (out : TOMLDictRef) (value : Val X) (rest : List (Bytes × Val X))
    (initial checked named final : World X D CI CF) (shownName shownProject : Bytes)
    (selected : deps.contains name = true)
    (empty : run (asVectorAny o value) initial = some (.ok [], checked))
    (dep : run (reprString name) checked = some (.ok shownName, named))
    (file : run (reprString project) named = some (.ok shownProject, final)) :
    run (expandDepsSourceLoop o reprString project deps out ((name, value) :: rest)) initial =
      some (.error (.errorExceptionBytes (lit "expected a single entry for " ++ shownName ++
        lit " in " ++ shownProject)), final) := by
  simp only [expandDepsSourceLoop, selected, ↓reduceIte]
  rw [run_bind_ok _ _ _ _ _ empty, run_bind_ok _ _ _ _ _ dep,
    run_bind_ok _ _ _ _ _ file]
  rfl

/-- The constructor retains the freshly allocated module-path vector. -/
theorem cacheHeaderIncludeKeepsVector {Mod Vector : Type} (o : LOps X Y E D CI CF V)
    (modules : ModuleRegistryOps o Mod) (allocate : JInt64 → LM o Vector)
    (m : Mod) (filename : Bytes) (fsize : CacheU64) (hash : CacheU32)
    (mtime : JuliaLean.base.float.FV .f64) (before after : World X D CI CF) (path : Vector)
    (allocated : run (allocate (i64 0)) before = some (.ok path, after)) :
    run (cacheHeaderIncludeSource o modules allocate m filename fsize hash mtime) before =
      some (.ok ⟨root_module_key modules m, filename, fsize, hash, mtime, path, none⟩, after) := by
  unfold cacheHeaderIncludeSource
  rw [run_bind_ok _ _ _ _ _ allocated]
  rfl

/-- If the timed require throws, the timing block is stopped in the world
left by the invocation before the exception is returned. -/
theorem requireModuleSymbolStopsTiming {Mod Block : Type} (o : LOps X Y E D CI CF V)
    (readWorld counter : LM o (JInt .u64)) (invoke : JInt .u64 → Mod → Bytes → LM o Mod)
    (start : Bytes → LM o Block) (stop : Block → LM o Unit) (into : Mod) (name : Bytes)
    (initial read started failed final : World X D CI CF)
    (age : JInt .u64) (block : Block) (error : LErr E)
    (world : run readWorld initial = some (.ok age, read))
    (pinned : (age.val == IntTy.max .u64) = false)
    (opened : run (start (lit "LOAD_Require")) read = some (.ok block, started))
    (thrown : run (invoke age into name) started = some (.error error, failed))
    (closed : run (stop block) failed = some (.ok (), final)) :
    run (requireModuleSymbolSource o readWorld counter invoke (some (start, stop)) into name) initial =
      some (.error error, final) := by
  unfold requireModuleSymbolSource
  rw [run_bind_ok _ _ _ _ _ world]
  simp only [pinned, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [run_bind_ok _ _ _ _ _ opened]
  change invoke age into name started = some (.error error, failed) at thrown
  change stop block failed = some (.ok (), final) at closed
  simp only [tryFinallyL, run, ExceptT.mk, ExceptT.run, Bind.bind,
    StateT.bind, Option.bind, Pure.pure, StateT.pure, thrown, closed]

/-- Missing the first pidfile hook runs the callback in the observed state
without inspecting the later hooks or computing the pidfile path. -/
theorem cachefileLockMissingFirstHook {Result Pid : Type} (o : LOps X Y E D CI CF V)
    (ops : CachePidFileLockSourceOps o Result Pid) (f : LM o Result)
    (pkg : JuliaLean.base.pkgid.PkgId) (sourcePath : Bytes) (staleAge : Option JInt64)
    (initial after : World X D CI CF)
    (missing : run ops.mkpidlockDefined initial = some (.ok false, after)) :
    run (maybeCachefileLockSource o ops f pkg sourcePath staleAge) initial = run f after := by
  unfold maybeCachefileLockSource
  rw [run_bind_ok _ _ _ _ _ missing]
  simp only [Bool.not_false, ↓reduceIte]

/-- A failed load-path lookup prevents all of the cache's allocations. -/
theorem loadingCachePathFailure {Paths : Type} {Dict : Type → Type → Type}
    (o : LOps X Y E D CI CF V) (paths : LM o Paths)
    (allocate : ∀ {K V : Type}, JuliaLean.base.dict.DictState K V → LM o (Dict K V))
    (initial final : World X D CI CF) (error : LErr E)
    (failed : run paths initial = some (.error error, final)) :
    run (loadingCacheSource o paths allocate) initial = some (.error error, final) := by
  unfold loadingCacheSource
  exact run_bind_error _ _ _ _ _ failed

/-- An init-list failure leaves the root module registry and vector untouched
by the remainder of the compiler-stub method. -/
theorem prepareCompilerStubInitFailure {Mod Vector : Type}
    (o : LOps X Y JuliaLean.base.io.Error D CI CF V) [ForIn (LM o) Vector Mod]
    (registry : ModuleRegistryOps o Mod)
    (generating : JuliaLean.base.io.M (World X D CI CF) (JInt .i32))
    (incremental : JuliaLean.base.io.M (World X D CI CF) Bool)
    (compiler : Mod) (addInit : Mod → LM o Unit) (loaded : LM o Vector)
    (setIndex : Vector → Mod → JInt64 → LM o Unit) (length : Vector → LM o JInt64)
    (resize sizehint : Vector → JInt64 → LM o Unit)
    (initial final : World X D CI CF) (error : LErr JuliaLean.base.io.Error)
    (failed : run (addInit compiler) initial = some (.error error, final)) :
    run (prepareCompilerStubImageSource o registry generating incremental compiler addInit
      loaded setIndex length resize sizehint) initial = some (.error error, final) := by
  unfold prepareCompilerStubImageSource
  exact run_bind_error _ _ _ _ _ failed

/-- When require inherits an existing cache, a failed load releases the
lock without replacing or clearing the inherited cache. -/
theorem requirePackageIdKeepsInheritedCache {Paths Mod Task Condition Callback : Type}
    {Dict : Type → Type → Type} (o : LOps X Y E D CI CF V)
    (readCache : LM o (Option (LoadingCacheRefs Paths Dict)))
    (writeCache : Option (LoadingCacheRefs Paths Dict) → LM o Unit)
    (paths : LM o Paths)
    (allocate : ∀ {K V : Type}, JuliaLean.base.dict.DictState K V → LM o (Dict K V))
    (ops : RequireLoadingOps o Mod Task Condition Callback)
    (body : JuliaLean.base.pkgid.PkgId → Option Bytes → LM o Mod)
    (pkg : JuliaLean.base.pkgid.PkgId) (cache : LoadingCacheRefs Paths Dict)
    (initial held final : World X D CI CF) (error : LErr E)
    (found : run readCache {initial with require_lock := initial.require_lock + 1} =
      some (.ok (some cache), held))
    (failed : run (require_prelocked o ops body pkg) held = some (.error error, final)) :
    run (requirePackageIdSource o readCache writeCache paths allocate ops body pkg) initial =
      some (.error error, {final with require_lock := final.require_lock - 1}) := by
  unfold requirePackageIdSource
  rw [run_lock, run_bind_ok _ _ _ _ _ found]
  change (require_prelocked o ops body pkg) held = some (.error error, final) at failed
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, pure_bind,
    tryFinallyL, run, ExceptT.mk, ExceptT.run, Bind.bind, StateT.bind, Option.bind,
    Pure.pure, StateT.pure, failed, Option.map_some] <;> rfl

/-- A failed environment lookup leaves its effects and prevents both the
manifest scan and the recursive stdlib lookup. -/
theorem extensionTriggerEnvLookupFailure (o : LOps X Y E D CI CF V)
    (reprString : Bytes → LM o Bytes) (env : Bytes) (pkg : JuliaLean.base.pkgid.PkgId)
    (initial final : World X D CI CF) (error : LErr E)
    (failed : run (env_project_file o env) initial = some (.error error, final)) :
    run (insertExtensionTriggersSource o reprString env pkg) initial = some (.error error, final) := by
  have stopped : run (insertExtensionTriggersStepSource o reprString env pkg) initial =
      some (.error error, final) := by
    unfold insertExtensionTriggersStepSource
    exact run_bind_error _ _ _ _ _ failed
  rw [insertExtensionTriggersSource.eq_def]
  exact run_bind_error _ _ _ _ _ stopped

/-- A parser exception wins before any default cache flag is queried. -/
theorem cacheFlagsParserFailure {Leaf : Type} (o : LOps X Y E D CI CF V)
    (ops : CacheFlagParseOps o Leaf)
    (args : JuliaLean.base.expr.Value Leaf → LM o (List (JuliaLean.base.expr.Value Leaf)))
    (key : JuliaLean.base.expr.Value Leaf → LM o Bytes)
    (runtime : CacheFlagsRuntimeOps o) (coverage : CoverageOps o) (source : Bytes)
    (initial final : World X D CI CF) (error : LErr E)
    (failed : run (ops.metaParse source) initial = some (.error error, final)) :
    run (parseCacheFlagsSource o ops args key runtime coverage source) initial =
      some (.error error, final) := by
  unfold parseCacheFlagsSource
  exact run_bind_error _ _ _ _ _ failed

/-- The one-argument standard-library loader rejects incremental output
generation before touching the require lock. `invoked` states that the world-age
call reaches `__require_stdlib`. -/
theorem requireStdlibDefaultRejectsIncremental
    {Mod WorldAge Task Condition Callback Stream Reason PrefValue Attempt SV Reports IO Color InternalMethod Exception : Type}
    (o : LOps X Y E D CI CF V) (worlds : RequireWorldOps o Mod WorldAge)
    (ops : RequireStdlibOps o Mod Task Condition Callback Stream Reason PrefValue Attempt SV Reports IO Color InternalMethod Exception)
    (base : Mod) (pkg : JuliaLean.base.pkgid.PkgId) (age : WorldAge)
    (initial read final : World X D CI CF)
    (world : run worlds.requireWorldAge initial = some (.ok age, read))
    (pinned : worlds.isDefaultWorldAge age = false)
    (invoked : worlds.invokeRequireStdlib age pkg none base = __require_stdlib o ops pkg none base)
    (generated : run (ops.registry.generatingOutput true) read = some (.ok true, final)) :
    run (require_stdlib_default o worlds base pkg) initial = some (.error (.errorExceptionBytes
      (lit "This interactive function requires a stdlib to be loaded, and package code should instead use it directly from that stdlib.")), final) := by
  unfold require_stdlib_default require_stdlib
  rw [run_bind_ok _ _ _ _ _ world]
  simp only [pinned, Bool.false_eq_true, ↓reduceIte, pure_bind, invoked]
  unfold __require_stdlib
  rw [run_bind_ok _ _ _ _ _ generated]
  rfl

open JuliaLean.base.toml.parser (TOMLDictRef Val) in
/-- With no recorded compile-time preferences, serialization returns the
empty string without calling an allocator or printer. -/
theorem preferencesBlobEmpty {KeySet Buffer : Type} (o : LOps X Y E D CI CF V)
    (createSet : LM o KeySet) (pushKey : KeySet → Bytes → LM o Unit)
    (sorted : KeySet → LM o (Val X)) (uuidText : JuliaLean.base.uuid.UUID → LM o Bytes)
    (newBuffer : LM o Buffer) (print : Buffer → TOMLDictRef → Bool → LM o Unit)
    (takeString : Buffer → LM o Bytes) (state : World X D CI CF)
    (empty : state.compiletime_preferences = []) :
    run (getPreferencesBlobSource o createSet pushKey sorted uuidText newBuffer print takeString)
      state = some (.ok [], state) := by
  unfold getPreferencesBlobSource
  rw [run_bind_ok _ _ _ _ _ (run_getWorld o state)]
  simp only [empty, List.isEmpty_nil, ↓reduceIte]
  rfl

/-- The prelocked loader preserves a failed lock assertion before querying
the dependency timing counters or trying to load a package. -/
theorem requirePrelockedLockFailure {Mod Other Task Condition Callback : Type}
    (o : LOps X Y E D CI CF V) (registry : ModuleRegistryOps o Mod)
    (loading : PackageLoadingOps o Mod Task Condition (Option (Sum Mod Other)))
    (callbacks : LoadingCallbacksOps o Callback) (timeNs : LM o (JInt .u64))
    (body : JuliaLean.base.pkgid.PkgId → Option Bytes → LM o (Option (Sum Mod Other)))
    (pkg : JuliaLean.base.pkgid.PkgId) (env : Option Bytes)
    (initial final : World X D CI CF) (error : LErr E)
    (failed : run (assert_havelock o) initial = some (.error error, final)) :
    run (requirePrelockedSource o registry loading callbacks timeNs body pkg env) initial =
      some (.error error, final) := by
  unfold requirePrelockedSource
  exact run_bind_error _ _ _ _ _ failed

private theorem run_origin_lock (o : LOps X Y E D CI CF V) {A : Type}
    (body : Models1Group10.OriginM o A) (state : Models1Group10.OriginState X D CI CF V) :
    run (withOriginLock o body) state =
      (run body {state with loading := {state.loading with require_lock := state.loading.require_lock + 1}}).map
        fun (reply, after) =>
          (reply, {after with loading := {after.loading with require_lock := after.loading.require_lock - 1}}) := by
  simp only [run, withOriginLock, ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind,
    Option.bind, Pure.pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet]
  cases body {state with loading := {state.loading with require_lock := state.loading.require_lock + 1}} <;> rfl

/-- If writing the origin fails after an earlier state update, direct
deserialization releases the lock and retains that update without opening the file. -/
theorem requireFromSerializedOriginFailure
    {Stream Mod Reason PrefValue Task Condition Callback Attempt SV Reports IO Color InternalMethod Exception : Type}
    (o : LOps X Y JuliaLean.base.io.Error D CI CF V)
    (ops : RequireFromSerializedOps o Stream Mod Reason PrefValue Task Condition Callback Attempt SV Reports IO Color InternalMethod Exception)
    (generating : JuliaLean.base.io.M (World X D CI CF) (JInt .i32))
    (incremental : JuliaLean.base.io.M (World X D CI CF) Bool) (reprString : Bytes → LM o Bytes)
    (pkg : JuliaLean.base.pkgid.PkgId) (path : Bytes) (ocachepath : Option Bytes) (source : Bytes)
    (initial after : Models1Group10.OriginState X D CI CF V) (error : LErr JuliaLean.base.io.Error)
    (failed : run (setPkgOriginVersionPathSource o generating incremental pkg source)
      {initial with loading := {initial.loading with require_lock := initial.loading.require_lock + 1}} =
      some (.error error, after)) :
    run (requireFromSerializedSource o ops generating incremental reprString pkg path ocachepath source) initial =
      some (.error error, {after with loading := {after.loading with require_lock := after.loading.require_lock - 1}}) := by
  unfold requireFromSerializedSource
  rw [run_origin_lock, run_bind_error _ _ _ _ _ failed]
  rfl

/-- Failed element-type rendering receives the module-clearing context and
short-circuits before collecting or joining any elements. -/
theorem pkgStringVectorTypeError {Vector Element ElementType Rendered Output : Type}
    (o : LOps X Y E D CI CF V) (eltype : Vector → LM o ElementType)
    (showType : ElementType → Bytes × Option Unit → LM o Bytes)
    (render : Element → LM o Rendered)
    (collect : Vector →
      JuliaLean.base.abstractarray.CompletionSectionC.GeneratorValue Vector (Element → LM o Rendered) Empty → LM o Output)
    (join : Output → Bytes → LM o Bytes) (vector : Vector)
    (initial typed final : World X D CI CF) (ty : ElementType) (error : LErr E)
    (typeRead : run (eltype vector) initial = some (.ok ty, typed))
    (failed : run (showType ty (lit "module", none)) typed = some (.error error, final)) :
    run (pkgStringVectorSource o eltype showType render collect join vector) initial =
      some (.error error, final) := by
  unfold pkgStringVectorSource
  rw [run_bind_ok _ _ _ _ _ typeRead]
  exact run_bind_error _ _ _ _ _ failed

/-- Matching coverage skips both current-process and plain-cache checks.
The native flag result still decides whether to reject the cache. -/
theorem staleCacheMatchingCoverage {Stream Mod Reason PrefValue : Type}
    (o : LOps X Y E D CI CF V) (ops : CacheStalenessOps o Stream Mod Reason PrefValue)
    (requested actual : CacheFlags) (initial matched packedRequested packedActual final : World X D CI CF)
    (reqBytes actBytes native : CacheU8)
    (coverage : run (match_cache_coverage o ops.coverage requested actual) initial =
      some (.ok true, matched))
    (request : run (_cacheflag_to_uint8 o ops.coverage requested) matched =
      some (.ok reqBytes, packedRequested))
    (cached : run (_cacheflag_to_uint8 o ops.coverage actual) packedRequested =
      some (.ok actBytes, packedActual))
    (compared : run (ops.jlMatchCacheFlags reqBytes actBytes) packedActual =
      some (.ok native, final)) :
    run (staleCacheFlagDecisionSource o ops requested actual) initial =
      some (.ok ⟨false, false, native.val == 0⟩, final) := by
  unfold staleCacheFlagDecisionSource
  rw [run_bind_ok _ _ _ _ _ coverage]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [run_bind_ok _ _ _ _ _ request, run_bind_ok _ _ _ _ _ cached,
    run_bind_ok _ _ _ _ _ compared]
  cases outcome : native.val == 0 <;> simp only [outcome, Bool.false_eq_true, ↓reduceIte, pure_bind] <;> rfl

end

/-- The generated vector constructors accept exactly their digest widths. -/
theorem shaVectorLength {E : Type} (kind : Models1Group9.SHAHash.Kind) (bytes : Bytes) :
    (∃ digest, shaFromNativeVector (E := E) kind bytes = .ok digest) ↔
      bytes.length = kind.width := by
  by_cases h : bytes.length = kind.width <;> simp [shaFromNativeVector, h]

theorem shaVectorBytes {E : Type} (kind : Models1Group9.SHAHash.Kind) (bytes : Bytes)
    (digest : SHA kind.width) (built : shaFromNativeVector (E := E) kind bytes = .ok digest) :
    digest.bytes = bytes := by
  unfold shaFromNativeVector at built
  split at built
  · cases built; rfl
  · cases built

namespace InvalidReplacement

open JuliaLean.base.toml.parser
open JuliaLean.Proofs.base.toml.parser.JuliaLean.Derived.Topic2.Group1
open JuliaLean.Reasonable

private abbrev toml := el_exampleOps
private abbrev path := JuliaLean.base.loading.lit "Project.toml"
private abbrev invalid := JuliaLean.base.toml.parser.lit "@\n"

private def resetParser : Parser Unit Unit Unit Unit :=
  { el_inputParser toml with
    filepath := some path
    root := 1
    active_table := 1
    tables := [(), ()] }

private theorem reinitialized :
    runP toml (reinit toml invalid (some path)) (ib_eofParser toml []) =
      some (.ok (.ok (), resetParser)) := by
  have notNewline : (jc '@' == jc '\n') = false := by rw [cc_jc_at, cc_jc_lf]; decide
  simp only [reinit, allocTable, startup, eat_char, next_char, el_bind_run, el_get_run,
    el_modify_run, el_pure_run, ib_eofParser, ib_initialParser, el_iterate_first,
    notNewline, cc_eof_ne_bom, Bool.false_eq_true, ↓reduceIte, Option.map_none] <;> rfl

private theorem rejected : ∃ error, runP toml (parse toml) resetParser =
    some (.error (.parserError error)) := by
  obtain ⟨after, error, evaluated, _⟩ :=
    JuliaLean.Derived.Topic3.Group4.TomlInvalidInitialError toml resetParser
      rfl el_at_not_eof el_at_not_whitespace el_at_not_newline
      (by change (jc '@' == jc '#') = false; rw [cc_jc_at, cc_jc_hash]; decide)
      (by change (jc '@' == jc '[') = false; rw [cc_jc_at, cc_jc_bracket]; decide)
      (by change (jc '@' == jc '=') = false; rw [cc_jc_at, cc_jc_equals]; decide)
      (by change (jc '@' == jc '"') = false; rw [cc_jc_at, cc_jc_doublequote]; decide)
      (by change (jc '@' == jc '\'') = false; rw [cc_jc_at, cc_jc_singlequote]; decide)
      el_at_not_barekey
  exact ⟨error, el_parse_error_of_tryparse toml resetParser after error evaluated⟩

private def old : CachedTOMLDict :=
  ⟨path, JInt.lit .u64 1, JuliaLean.base.float.zero_float .f64,
    JuliaLean.base.loading.i64 0, JInt.lit .u32 0, 0⟩

private def stat : StatStruct := ⟨old.inode, old.mtime, JuliaLean.base.loading.i64 2⟩
private def crc : JInt .u32 := JInt.lit .u32 1704237550

private def unusedOps : LOps Unit Unit Unit Unit Unit Unit Unit := by
  repeat' (first | exact Unit | exact (JInt.lit _ 0) | exact default | intro _ | constructor)
  all_goals exact ()

private def ops : LOps Unit Unit Unit Unit Unit Unit Unit :=
  { unusedOps with
    toml := toml
    fs := { unusedOps.fs with stat := fun _ => .ok stat, read := fun _ => .ok invalid }
    crc32c_bytes := fun _ _ => crc }

private def emptyWorld : World Unit Unit Unit Unit := by
  repeat' (first | exact Unit | exact (JInt.lit _ 0) | exact default | intro _ | constructor)

private def initial : World Unit Unit Unit Unit :=
  { emptyWorld with toml_parser := ib_eofParser toml [], toml_cache := [(path, old)] }

/-- Retrying a cached file without any further change should not return a
dictionary after rejecting the file with a TOML syntax error. -/
def FailedRefreshRejected : Prop :=
  ∀ (X Y E D CI CF V : Type) (o : LOps X Y E D CI CF V) (file : CachedTOMLDict)
    (before after : World X D CI CF) (error : ParserError),
    run (get_updated_dict o file.path file) before = some (.error (.toml (.parserError error)), after) →
    ∀ cached, after.toml_cache.get file.path = some cached →
      ∀ value final, run (get_updated_dict o file.path cached) after ≠ some (.ok value, final)

def FailedRefreshRejectedReasonable : Prop :=
  ∀ (X Y E D CI CF V : Type) (o : LOps X Y E D CI CF V) (file : CachedTOMLDict)
    (before after : World X D CI CF) (error : ParserError),
    ReasonableInt file.path.length → ReasonableJInt file.inode → ReasonableJInt file.size →
    ReasonableJInt file.hash →
    run (get_updated_dict o file.path file) before = some (.error (.toml (.parserError error)), after) →
    ∀ cached, after.toml_cache.get file.path = some cached →
      ∀ value final, run (get_updated_dict o file.path cached) after ≠ some (.ok value, final)

theorem FailedRefreshRejectedReasonable_weaken :
    FailedRefreshRejected → FailedRefreshRejectedReasonable :=
  fun full X Y E D CI CF V o file before after error _ _ _ _ => full X Y E D CI CF V o file before after error

theorem FailedRefreshRejectedReasonable_refuted : ¬ FailedRefreshRejectedReasonable := by
  intro claim
  obtain ⟨error, reject⟩ := rejected
  obtain ⟨after, cached, failed, lookup, retry⟩ :=
    refreshSyntaxErrorReusesCache ops old stat invalid crc initial resetParser error
      rfl (by decide) rfl rfl (by decide) (by decide) reinitialized reject
  exact claim Unit Unit Unit Unit Unit Unit Unit ops old initial after error
    (by
      change ReasonableInt (Int.ofNat (JuliaLean.base.toml.parser.lit "Project.toml").length)
      rw [JuliaLean.Derived.Topic3.Group4.TomlLitLength]
      decide) (by decide) (by decide) (by decide) failed cached lookup _ _ retry

theorem FailedRefreshRejected_refuted : ¬ FailedRefreshRejected :=
  fun full => FailedRefreshRejectedReasonable_refuted (FailedRefreshRejectedReasonable_weaken full)

end InvalidReplacement

end JuliaLean.Proofs.base.loading.ExtendedContracts
