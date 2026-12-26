import JuliaLean.Proofs.base.loading.cachebugs

/-!
Concrete caches on which the hypotheses of the `stale_cachefile` theorems hold together, so those
theorems are not vacuous. `cs3` answers every callee for a cache of `/a/x` with one preference. Its
arguments change the file checksum, the content of the source or the preferences.
-/

set_option linter.unusedVariables false
namespace JuliaLean.Proofs.base.loading.Cachefile.Counterexample
open JuliaLean JuliaLean.base.loading JuliaLean.Proofs.base.loading.Cachefile

set_option maxRecDepth 100000

theorem pwd0 (s : W) : JuliaLean.base.file.pwd files0.ops s = some (.ok ("/", s)) := by
  have h : ∀ step : Unit → JuliaLean.base.io.M W (Sum String Unit), step () s = some (.ok (.inl "/", s)) →
      JuliaLean.base.io.whileLoop step () s = some (.ok ("/", s)) := by
    intro step h; rw [JuliaLean.base.io.whileLoop, h]
  unfold JuliaLean.base.file.pwd
  exact h _ rfl

/-- `abspath` with `pwd() == "/"`. -/
def ab (p : Bytes) : Bytes :=
  (base.path.normpath .unix ops0.str (if base.path.isabspath .unix ⟨p⟩ then ⟨p⟩
    else base.path.joinStep .unix ops0.str ⟨[47]⟩ ⟨p⟩)).bytes

theorem abs_total (p : Bytes) (s : W) : (ExceptT.run (abspath ops0 p)).run s = some (.ok (ab p), s) := by
  have hb : ∀ {A B : Type} (m : base.path.M W A) (k : A → base.path.M W B) (a : A),
      m s = some (.ok a, s) → (m >>= k) s = k a s := by
    intro A B m k a h; simp [bind, base.iterators.bind, h]
  have h : JuliaLean.base.path.abspath files0.ops .unix ops0.str ⟨p⟩ s = some (.ok ⟨ab p⟩, s) := by
    unfold JuliaLean.base.path.abspath ab
    cases JuliaLean.base.path.isabspath .unix ⟨p⟩
    · have h1 : (base.path.liftFile (base.file.pwd files0.ops) : base.path.M W String) s = some (.ok "/", s) := by
        simp [base.path.liftFile, pwd0]
      have hs : "/".toUTF8.toList = [47] := by decide +kernel
      dsimp only
      rw [ite_eq_left (by decide)]
      refine (hb _ _ "/" h1).trans ?_
      rw [hs]
      rfl
    · rfl
  refine (run_ok (a := base.path.Platform.unix) (s1 := s) rfl).trans ?_
  have h2 : (ExceptT.run (liftPathAction ops0 (base.path.abspath ops0.pathFiles.ops .unix ops0.str (P p)))).run s =
      some (.ok ⟨ab p⟩, s) := by
    show (do let (r, w) ← base.path.abspath files0.ops .unix ops0.str ⟨p⟩ s; return (r.mapError LErr.path, w) : Option _) = _
    rw [h]; rfl
  exact (run_ok h2).trans rfl

/-! A cache of the source `/a/x` with one preference. No path in it depends on `DEPOT_PATH`. -/

abbrev pathA : Bytes := [47, 97, 47, 120]
def ints3 (n : Nat) : Int := if n = 0 ∨ n = 5 then 1 else if n = 2 ∨ n = 7 then 4 else 0
def stat3 : CacheFileStat := { stat0 with size := i64 49 }
/-- `crc` is the checksum of the file; the recorded one is 0. -/
def io3 (crc : base.loading.U32) : CacheIOOps ops0 Unit :=
  { io ints3 49 (fun n => if n = 0 then [] else if n = 4 then pathA else [80]) 0 8 (fun _ => stat3) with
    crc32cStream := fun _ _ _ => pure crc, crc32cPath := fun _ _ => pure crc }
abbrev pkgR : base.pkgid.PkgId × CacheU128 :=
  (base.pkgid.PkgId_UUID (fun v => v) (base.uuid.uuidFromTuple2 (JInt.wrap .u64 49, JInt.wrap .u64 49)) [80],
   base.int.bor (base.int.shl_Int (JInt.wrap .u128 0) (i64 64)) (JInt.wrap .u128 49))
def inc3 : CacheHeaderIncludes :=
  { id := base.pkgid.PkgId_1 (fun v => v) [], filename := pathA, fsize := JInt.wrap .u64 49
    hash := JInt.wrap .u32 0, mtime := Promotion.Fl.ofBits 0xBFF0000000000000, modpath := [] }
def hdr3 : ParsedCacheHeader :=
  { modules := [pkgR], includes := [inc3], includesSrcFiles := [], srcfiles := [pathA], requiredPackages := []
    requiredModules := [], sourceTextPosition := i64 0, preferencesBlob := [80], cloneTargets := []
    flags := CacheFlags_fromUInt8 (JInt.lit .u8 0) (i64 0), syntaxVersion := JInt.lit .u8 0 }

theorem list3 (c) (s : W) : (ExceptT.run (readModuleListLoop ops0 (io3 c) () false [])).run (at' s 0) =
    some (.ok [pkgR], at' s 2) := by
  have h2 : (ExceptT.run (readModuleListLoop ops0 (io3 c) () false [pkgR])).run (at' s 1) =
      some (.ok [pkgR], at' s 2) := by
    rw [readModuleListLoop]; rfl
  rw [readModuleListLoop]
  exact h2
theorem deps3 (c) (s : W) (ms) :
    (ExceptT.run (readCacheDependenciesLoop ops0 (io3 c) () ms (i64 41) [] [])).run (at' s 2) =
    some (.ok ([inc3], [], i64 5), at' s 5) := by
  have h : (ExceptT.run (readCacheDependenciesLoop ops0 (io3 c) () ms (i64 9) [inc3] [])).run (at' s 4) =
      some (.ok ([inc3], [], i64 5), at' s 5) := by
    rw [readCacheDependenciesLoop]; rfl
  rw [readCacheDependenciesLoop]
  refine (run_ok (a := JInt.wrap .i32 4) (s1 := at' s 3) rfl).trans ?_
  dsimp only
  rw [ite_eq_right (by decide)]
  refine (run_ok (a := pathA) (s1 := at' s 3) rfl).trans ?_
  refine (run_ok (s1 := at' s 3) rfl).trans ?_
  refine (run_ok (s1 := at' s 3) rfl).trans ?_
  refine (run_ok (s1 := at' s 3) rfl).trans ?_
  refine (run_ok (a := JInt.wrap .i32 0) (s1 := at' s 4) rfl).trans ?_
  refine (run_ok (s1 := at' s 4) rfl).trans ?_
  refine (run_ok (s1 := at' s 4) rfl).trans ?_
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  exact h
theorem req3 (c) (s : W) : (ExceptT.run (readModuleListLoop ops0 (io3 c) () true [])).run (at' s 6) =
    some (.ok [], at' s 7) := by
  rw [readModuleListLoop]; rfl
theorem src3 (c) (s : W) : (ExceptT.run (sourceTextFilesLoop ops0 (io3 c) () [])).run (at' s 7) =
    some (.ok [pathA], at' s 8) := by
  have h : (ExceptT.run (sourceTextFilesLoop ops0 (io3 c) () [pathA])).run (at' s 8) =
      some (.ok [pathA], at' s 8) := by
    rw [sourceTextFilesLoop]; rfl
  rw [sourceTextFilesLoop]
  exact h

theorem parse3 (c) (s : W) (cf : Bytes) : (ExceptT.run (_parse_cache_header ops0 (io3 c) () cf)).run s =
    some (.ok hdr3, at' s 8) := by
  unfold _parse_cache_header read_module_list srctext_files
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (list3 c s)).trans ?_
  refine (run_ok (s1 := at' s 2) rfl).trans ?_
  refine (run_ok (s1 := at' s 2) rfl).trans ?_
  refine (run_ok (deps3 c s _)).trans ?_
  refine (run_ok (s1 := at' s 6) rfl).trans ?_
  refine (run_ok (s1 := at' s 6) rfl).trans ?_
  dsimp only
  rw [ite_eq_right (by rw [show pc (at' s 5) = 5 from rfl]; decide)]
  refine (run_ok (req3 c s)).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (a := [pathA]) (s1 := at' s 8) ?_).trans ?_
  · exact (run_ok (s1 := at' s 7) rfl).trans (src3 c s)
  rfl

abbrev hdr3' : ParsedCacheHeader := { hdr3 with includesSrcFiles := [inc3] }
theorem full3 (c) (s : W) (cf : Bytes) : (ExceptT.run (parse_cache_header ops0 (io3 c) () cf)).run s =
    some (.ok hdr3', at' s 8) := by
  unfold parse_cache_header
  refine (run_ok (parse3 c s cf)).trans ?_
  refine (run_ok (s1 := at' s 8) (a := .unix) rfl).trans ?_
  have hsw : (ExceptT.run (startswith ops0 pathA (lit "@depot" ++ [base.path.pathsep .unix]))).run (at' s 8) =
      some (.ok false, at' s 8) := by
    rw [show lit "@depot" ++ [base.path.pathsep .unix] = [64, 100, 101, 112, 111, 116, 47] by decide +kernel]
    rfl
  refine (run_ok (s1 := at' s 8) (a := ([], true)) ?_).trans ?_
  · exact (run_ok (s1 := at' s 8) (a := ([], false)) rfl).trans ((run_ok hsw).trans rfl)
  dsimp only
  have part3 : partitionCacheIncludes hdr3.srcfiles 0 hdr3.includes = ([(0, inc3)], []) := by
    unfold partitionCacheIncludes; rfl
  rw [part3]
  refine (run_ok (s1 := at' s 8) (a := (none, false, false)) rfl).trans ?_
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  refine (run_ok (s1 := at' s 8) (a := ()) rfl).trans ?_
  rfl

/-! ## The operations -/

/-- The callees of a run on the cache `io3 crc`. `file` is the current hash of the source, and
`same` says whether the preferences are unchanged. -/
def cs3 (crc file : base.loading.U32) (same : Bool) : CacheStalenessOps ops0 Unit Unit Unit Unit :=
  { cs (io3 crc) (fun _ => pure none) with
    coverage := { (cs (io3 crc) (fun _ => pure none)).coverage with
      codeCoverage := pure (i64 0), mallocLog := pure (i64 0), trackedPath := pure []
      imageCoverageConfig := pure (JInt.lit .u8 0), sysimageCoverageConfig := pure (JInt.lit .u8 0)
      acceptPlainCoverageCache := fun _ _ => pure (), plainCoverageCacheAccepted := fun _ _ => pure false
      pathIsTrackedBy := fun _ _ => pure false, sysimageSources := pure none }
    includes := { io := io3 crc, fixupStdlibPath := pure, directoryHash := fun _ => pure file, fileHash := fun _ => pure file }
    preferences :=
      { parseBlob := fun _ => pure ([([], [([], ())])], none), uuidFromString := fun _ => pure (base.uuid.uuidFromTuple2 (JInt.wrap .u64 0, JInt.wrap .u64 0))
        preferences := fun _ => pure [([], ())], tomlEqual := fun _ _ => pure same }
    registry := { cs0.registry with
      moduleBuildIdWords := fun _ => pure (JInt.lit .u64 0, JInt.lit .u64 0)
      loadedModule := fun _ => pure none, loadedPrecompiles := fun _ => pure none }
    inSysimage := fun _ => pure false, locatePackageLoadSpec := fun _ => pure none
    identifyPackage := fun _ _ => pure none, runtimeFlags := ⟨pure (JInt.lit .u8 0)⟩ }

abbrev z32 : base.loading.U32 := JInt.wrap .u32 0
abbrev fh3 : JIHeader := ⟨JInt.lit .u32 1, JInt.lit .u32 7, JInt.lit .u64 0, JInt.lit .u64 0⟩
/-- The build id of the cache. -/
abbrev bid3 : CacheU128 := JInt.wrap .u128 (fh3.checksum.val * 2 ^ 64 + pkgR.2.val % 2 ^ 64)
/-- A state without pinned builds. -/
def s3 : W := { world0 with preresolved := none }

theorem fresh3 (r : Option (AMap Bytes base.loading.JInt64)) (s : W) :
    (ExceptT.run (any_includes_stale ops0 (cs3 z32 z32 true).includes [inc3] [99] r)).run s = some (.ok (false, r), s) := by
  have hd : List.isPrefixOf (lit "@depot" ++ [47]) pathA = false := by decide +kernel
  unfold any_includes_stale
  refine (run_ok (a := (none, r)) (s1 := s) ?_).trans rfl
  simp only [List.forIn_cons, List.forIn_nil]
  refine (run_ok (a := .yield (none, r)) (s1 := s) ?_).trans rfl
  rw [show (cs3 z32 z32 true).includes.io.pathsep = [47] from rfl, show inc3.filename = pathA from rfl, hd]
  rw [ite_eq_right (by decide)]
  refine (run_ok (a := stat3) (s1 := s) rfl).trans ?_
  rw [ite_eq_right (by decide), ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
    show (cs3 z32 z32 true).includes.io.fileMode stat3 = JInt.wrap .u64 0o222 from rfl, ite_eq_right (by decide +kernel)]
  rfl

theorem cov3 (c f e) (b n : CacheU8) (s : W) :
    (ExceptT.run (match_cache_coverage ops0 (cs3 c f e).coverage rf0 (CacheFlags_fromUInt8 b (i64 n.val)))).run s =
      some (.ok true, s) := cov0 (io3 c) (fun _ => pure none) b n s

theorem flag3 (c f e) (s : W) :
    (ExceptT.run (_cacheflag_to_uint8 ops0 (cs3 c f e).coverage rf0)).run s = some (.ok (JInt.wrap .u8 0), s) :=
  flag0 (io3 c) (fun _ => pure none) s

/-! ## The acceptance theorems -/

/-- The hypotheses of `StaleCachefileAccepts` hold together on this cache, for its real build id and
with every option on, and `stale_cachefile` returns a fresh verdict. -/
theorem staleCachefileAccepts_witness : ∃ d s',
    (ExceptT.run (stale_cachefile ops0 (cs3 z32 z32 true) pkgR.1 bid3 spec0 [99] false rf0 none
      true true true true)).run s3 = some (.ok d, s') ∧ d.stale = false := by
  obtain ⟨d, s', h, hd, -⟩ := staleCachefileAccepts_proven U U U U U U U U U U U ops0 (cs3 z32 z32 true) pkgR.1
    bid3 spec0 [99] false rf0 none true true true true fh3 hdr3' pkgR.1 pkgR.2 [] inc3 []
    (fun _ => none) (fun _ => JInt.wrap .u128 0) (fun _ => false) (fun _ => none) ab (fun _ _ => none) .boundsError
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩)
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, _, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, at' s 0, rfl, trivial, hs⟩)
    (fun _ _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ => rfl) (by decide) (by decide) (by decide)
    (fun _ c s hs => ⟨true, s, cov3 _ _ _ _ c s, rfl, hs⟩) (fun _ _ s hs => ⟨_, s, rfl, by decide, hs⟩)
    (fun _ s hs => ⟨_, _, full3 _ s [99], rfl, hs⟩) rfl (Or.inl rfl) (fun _ => rfl)
    (fun _ => by decide +kernel) (fun s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, s, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩)
    (fun _ _ s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ h => by cases h) rfl
    (fun p s hs => ⟨_, s, abs_total p s, rfl, hs⟩) (fun _ => rfl)
    (fun _ _ s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ h => by cases h)
    (fun r s hs => ⟨_, s, fresh3 r s, rfl, hs⟩)
    (fun _ oc r s hs => ⟨(false, r), s, by cases oc <;> rfl, rfl, hs⟩)
    (fun s hs => ⟨_, s, rfl, rfl, hs⟩) s3 rfl
  exact ⟨d, s', h, hd⟩

/-- The same for `StaleCachefileModspecAccepts`, with the flags of the running process. -/
theorem staleCachefileModspecAccepts_witness : ∃ d s',
    (ExceptT.run (stale_cachefile_modspec ops0 (cs3 z32 z32 true) spec0 [99] false none none true)).run s3 =
      some (.ok d, s') ∧ d.stale = false := by
  obtain ⟨d, s', h, hd, -⟩ := staleCachefileModspecAccepts_proven U U U U U U U U U U U ops0 (cs3 z32 z32 true)
    spec0 [99] false none rf0 none true fh3 hdr3' pkgR.1 pkgR.2 [] inc3 []
    (fun _ => none) (fun _ => JInt.wrap .u128 0) (fun _ => false) (fun _ => none) ab (fun _ _ => none) .boundsError
    (fun _ h => by cases h) (fun _ s hs => ⟨rf0, s, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩)
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, _, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, at' s 0, rfl, trivial, hs⟩)
    (fun _ _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ => rfl) (by decide) (by decide) (by decide)
    (fun _ c s hs => ⟨true, s, cov3 _ _ _ _ c s, rfl, hs⟩) (fun _ _ s hs => ⟨_, s, rfl, by decide, hs⟩)
    (fun _ s hs => ⟨_, _, full3 _ s [99], rfl, hs⟩) rfl (by decide +kernel)
    (fun s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, s, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩)
    (fun _ _ s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ h => by cases h) rfl
    (fun p s hs => ⟨_, s, abs_total p s, rfl, hs⟩) rfl
    (fun _ _ s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ h => by cases h)
    (fun r s hs => ⟨_, s, fresh3 r s, rfl, hs⟩)
    (fun _ oc r s hs => ⟨(false, r), s, by cases oc <;> rfl, rfl, hs⟩)
    (fun s hs => ⟨_, s, rfl, rfl, hs⟩) s3 rfl
  exact ⟨d, s', h, hd⟩

/-! ## The include checks -/

theorem pure3 (f : base.loading.U32) (e : Bool) :
    PureIncludeFs ops0 (cs3 z32 f e).includes (fun _ => stat3) id (fun _ => true) (fun _ => f) (fun _ => f) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A state whose only depot is `/b`. -/
def sB : W := { s3 with depot_path := [[47, 98]] }
theorem ok_false {x : Except base.path.PathError Bool} (h : (x.toOption == some false) = true) : x = .ok false := by
  rcases x with _ | _ | _
  · cases h
  · rfl
  · cases h
theorem starts_false (b : Bytes) (hb : ops0.str.startswith ⟨pathA⟩ ⟨b⟩ = .ok false) (s : W) :
    (ExceptT.run (startswith ops0 pathA b)).run s = some (.ok false, s) := by
  unfold startswith P
  rw [hb]; rfl
theorem stdlib_run (s : W) : ∃ r, (ExceptT.run (in_stdlib ops0 pathA)).run s = some (.ok r, s) := by
  unfold in_stdlib
  exact ⟨_, (run_ok (a := []) (s1 := s) rfl).trans rfl⟩
theorem store_run (s : W) (h : s.depot_path = [[47, 98]]) :
    (ExceptT.run (in_package_store ops0 pathA)).run s = some (.ok false, s) := by
  have hl : lit "packages" = [112, 97, 99, 107, 97, 103, 101, 115] := by decide +kernel
  unfold in_package_store
  refine (run_ok (a := s) (s1 := s) rfl).trans ?_
  rw [h, hl]
  refine (run_ok (a := (none, ())) (s1 := s) ?_).trans rfl
  simp only [List.forIn_cons, List.forIn_nil]
  refine (run_ok (a := .yield (none, ())) (s1 := s) ?_).trans rfl
  refine (run_ok (a := [47, 98, 47, 112, 97, 99, 107, 97, 103, 101, 115, 47]) (s1 := s) rfl).trans ?_
  exact (run_ok (starts_false _ (ok_false (by decide +kernel)) s)).trans rfl

/-- An unchanged source. -/
theorem anyIncludesStalePrecise_witness : ∃ d s',
    (ExceptT.run (any_includes_stale ops0 (cs3 z32 z32 true).includes [inc3] [99] none)).run sB = some (.ok d, s') ∧
      d.1 = false := by
  have hinc : ∀ inc ∈ [inc3], inc = inc3 := fun _ h => List.mem_singleton.mp h
  obtain ⟨d, s', h, hd, -⟩ := anyIncludesStalePrecise_proven U U U U U U U U ops0 (cs3 z32 z32 true).includes _ _ _ _ _
    (pure3 z32 true) (·.depot_path = [[47, 98]]) [inc3]
    (fun inc hi s hs => by rw [hinc inc hi]; exact ⟨_, s, store_run s hs, trivial, hs⟩)
    (fun inc hi s hs => by
      rw [hinc inc hi]
      obtain ⟨r, hr⟩ := stdlib_run s
      exact ⟨r, s, hr, trivial, hs⟩)
    [99] none (fun inc hi => by
      rw [hinc inc hi]
      exact ⟨by decide +kernel, rfl, by decide +kernel, fun _ => ⟨fun _ => rfl, rfl⟩⟩) sB rfl
  exact ⟨d, s', h, hd⟩

/-! ## The rejection rows

Each row gets a cache that satisfies its hypotheses and on which `stale_cachefile` returns. The
verdict then follows from the row. -/

abbrev o32 : base.loading.U32 := JInt.wrap .u32 1
/-- `/b/x`. -/
def specB : PkgLoadSpec := ⟨[47, 98, 47, 120], (i64 0, i64 0)⟩

/-- The run returns. -/
def returns {α : Type} : Option (Except (LErr U) α × W) → Bool
  | some (.ok _, _) => true
  | _ => false
theorem of_returns {α : Type} {r : Option (Except (LErr U) α × W)} (h : returns r = true) :
    ∃ a s, r = some (.ok a, s) := by
  rcases r with _ | ⟨_ | a, s⟩
  · cases h
  · cases h
  · exact ⟨a, s, rfl⟩
theorem ret_bind {α β : Type} {m : LM ops0 α} {k : α → LM ops0 β} {a : α} {s s1 : W}
    (h : (ExceptT.run m).run s = some (.ok a, s1)) (hk : returns ((ExceptT.run (k a)).run s1) = true) :
    returns ((ExceptT.run (m >>= k)).run s) = true := by
  rw [run_ok h]; exact hk
theorem ret_finally {α : Type} {b : LM ops0 α} {c : LM ops0 Unit} {s : W}
    (h : returns ((ExceptT.run b).run s) = true) (hc : ∀ s, (ExceptT.run c).run s = some (.ok (), s)) :
    returns ((ExceptT.run (tryFinallyL ops0 b c)).run s) = true := by
  obtain ⟨a, s1, h⟩ := of_returns h
  rw [finally_ok h (hc s1)]; rfl

/-- `stale_cachefile` returns on this cache. The parser loops are not computable, so the run is
followed up to the header, and the rest is evaluated. -/
macro "run_cache" : tactic => `(tactic| (
  unfold stale_cachefile
  refine ret_bind (a := some ()) (s1 := s3) rfl ?_
  refine ret_bind (a := ()) (s1 := s3) rfl ?_
  refine ret_finally ?_ (fun _ => rfl)
  refine ret_bind (s1 := s3) rfl ?_
  try dsimp only
  refine ret_bind (s1 := s3) rfl ?_
  refine ret_bind (s1 := at' s3 0) rfl ?_
  refine ret_bind (s1 := at' s3 0) rfl ?_
  try dsimp only
  refine ret_bind (a := true) (s1 := at' s3 0) (cov3 _ _ _ _ _ _) ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine ret_bind (a := false) (s1 := at' s3 0) rfl ?_
  refine ret_bind (s1 := at' s3 0) (flag3 _ _ _ _) ?_
  refine ret_bind (s1 := at' s3 0) (flag3 _ _ _ _) ?_
  refine ret_bind (a := JInt.lit .u8 1) (s1 := at' s3 0) rfl ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine ret_bind (a := true) (s1 := at' s3 0) rfl ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine ret_bind (s1 := at' s3 0) rfl ?_
  try dsimp only
  rw [ite_eq_left (by decide)]
  refine ret_bind (full3 _ (at' s3 0) [99]) ?_
  decide +kernel))

theorem keep_run {α : Type} {x : LM ops0 α}
    (h : ∀ s : W, NoPins s → ∃ r s', (ExceptT.run x).run s = some (r, s') ∧ NoPins s') : Keeps NoPins ops0 x := by
  intro s r s' hs hr
  obtain ⟨r1, s1, h1, h2⟩ := h s hs
  rw [h1] at hr; cases hr
  exact ⟨h2, fun _ _ => trivial⟩
theorem allOk_run {α : Type} {x : LM ops0 α} {Q : α → Prop}
    (h : ∀ s : W, ∃ a s', (ExceptT.run x).run s = some (.ok a, s') ∧ Q a) : AllOk ops0 x Q := by
  intro s a s' hr
  obtain ⟨a1, s1, h1, h2⟩ := h s
  rw [h1] at hr; cases hr
  exact h2

theorem keep_conv (c f e) (x) : Keeps NoPins ops0 ((cs3 c f e).coverage.convertUInt8 x) := by
  show Keeps NoPins ops0 (if 0 ≤ x.val ∧ x.val < 256 then pure (JInt.wrap .u8 x.val) else throwL ops0 .boundsError)
  split
  · exact allOkIn_pure _ trivial
  · exact allOkIn_throwL _

theorem keep_forIn {σ β : Type} (xs : List σ) (init : β) (g : σ → β → LM ops0 (ForInStep β))
    (hg : ∀ x b, Keeps NoPins ops0 (g x b)) : Keeps NoPins ops0 (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact allOkIn_pure _ trivial
  | cons x rest ih =>
    simp only [List.forIn_cons]
    refine allOkIn_bind _ (hg x init) fun r _ => ?_
    cases r with
    | done b => exact allOkIn_pure _ trivial
    | yield b => exact ih b

theorem keep_starts (a b : Bytes) : Keeps NoPins ops0 (startswith ops0 a b) := by
  unfold startswith
  cases ops0.str.startswith (P a) (P b)
  · exact allOkIn_throwL _
  · exact allOkIn_pure _ trivial
theorem keep_stdlib (p : Bytes) : Keeps NoPins ops0 (in_stdlib ops0 p) := by
  unfold in_stdlib
  exact allOkIn_bind _ (P := fun _ => True) (keep_run fun s hs => ⟨_, s, rfl, hs⟩) fun _ _ => keep_starts _ _
theorem keep_join (a b c : Bytes) : Keeps NoPins ops0 (joinpath ops0 [a, b, c]) :=
  keep_run fun s hs => ⟨_, s, rfl, hs⟩
theorem keep_store (p : Bytes) : Keeps NoPins ops0 (in_package_store ops0 p) := by
  unfold in_package_store
  refine allOkIn_bind _ (P := fun _ => True) (keep_run fun s hs => ⟨_, s, rfl, hs⟩) fun w _ => ?_
  refine allOkIn_bind _ (P := fun _ => True) (keep_forIn _ _ _ fun d _ => ?_) fun r _ => ?_
  · refine allOkIn_bind _ (keep_join _ _ _) fun _ _ => allOkIn_bind _ (keep_starts _ _) fun _ _ => ?_
    split <;> exact allOkIn_pure _ trivial
  · obtain ⟨_ | _, _⟩ := r <;> exact allOkIn_pure _ trivial

theorem keep_includes (c f e) (incs : List CacheHeaderIncludes) (p : Bytes) (r) :
    Keeps NoPins ops0 (any_includes_stale ops0 (cs3 c f e).includes incs p r) := by
  unfold any_includes_stale
  refine allOkIn_bind _ (P := fun _ => True) (keep_forIn _ _ _ fun inc b => ?_) fun r _ => ?_
  · repeat' first
      | with_reducible intro _
      | with_reducible_and_instances exact allOkIn_pure _ trivial
      | jp_step inline
      | with_reducible_and_instances exact keep_starts _ _
      | with_reducible_and_instances exact keep_stdlib _
      | with_reducible_and_instances exact keep_store _
      | with_reducible_and_instances apply allOkIn_ite
      | with_reducible_and_instances refine allOkIn_bind (P := fun _ => True) _ ?_ ?_
      | match_step
      | exact keep_run fun s hs => ⟨_, s, rfl, hs⟩
  · obtain ⟨_ | _, _⟩ := r <;> exact allOkIn_pure _ trivial

theorem calleesKeep3 (f e) : CalleesKeep NoPins ops0 (cs3 z32 f e) where
  openRead _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  close _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  log _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  header _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  position _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  readU8 _ := keep_run fun s hs => ⟨_, at' s 0, rfl, hs⟩
  seek _ _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  coverage a b := allOkIn_bind _ (keep_conv z32 f e _) fun _ _ => allOkIn_bind _ (keep_conv z32 f e _) fun _ _ =>
    keep_run fun s hs => ⟨_, s, rfl, hs⟩
  currentRequest a := by
    unfold is_current_coverage_request
    cases a.coverage_path <;> exact keep_run fun s hs => ⟨_, s, rfl, hs⟩
  flagByte _ := keep_conv z32 f e _
  matchFlags _ _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  plainCoverage a b := by
    unfold can_use_plain_coverage_cache
    split
    · exact allOkIn_pure _ trivial
    · cases a.coverage_path <;> exact keep_run fun s hs => ⟨_, s, rfl, hs⟩
  parse _ p := keep_run fun s hs => ⟨_, _, full3 z32 s p, hs⟩
  parseRaw _ p := keep_run fun s hs => ⟨_, _, parse3 z32 s p, hs⟩
  tracked _ _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  usePkgimages := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  cloneTargets _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  objectPath _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  isFile _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  loadedPrecompile _ _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  rootModule _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  moduleBuildId _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  inSysimage _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  locate _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  plainAccepted _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  abspath p := keep_run fun s hs => ⟨_, s, abs_total p s, hs⟩
  fixup _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  identify _ _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩
  includes := keep_includes z32 f e
  checksums _ _ oc _ spl := by
    cases spl <;> cases oc <;> exact keep_run fun s hs => ⟨_, s, rfl, hs⟩
  prefs b := by cases b <;> cases e <;> exact keep_run fun s hs => ⟨_, s, rfl, hs⟩
  acceptPlain _ := keep_run fun s hs => ⟨_, s, rfl, hs⟩

/-- The verdict of a run on a cache, with every option on. -/
abbrev runOn (ops : CacheStalenessOps ops0 Unit Unit Unit Unit) (spec : PkgLoadSpec) :=
  (ExceptT.run (stale_cachefile ops0 ops pkgR.1 bid3 spec [99] false rf0 none
    true true true true)).run s3
abbrev rows (ops : CacheStalenessOps ops0 Unit Unit Unit Unit) (spec : PkgLoadSpec) :=
  staleCachefileRejects_proven U U U U U U U U U U U ops0 ops pkgR.1 bid3 spec [99] false rf0 none
    true true true true

/-- A changed preference. -/
theorem staleCachefileRejects_prefs_witness :
    ∃ d s', runOn (cs3 z32 z32 false) spec0 = some (.ok d, s') ∧ d.stale = true := by
  have hr : returns (runOn (cs3 z32 z32 false) spec0) = true := by unfold runOn; run_cache
  obtain ⟨d, s', h⟩ := of_returns hr
  refine ⟨d, s', h, (rows (cs3 z32 z32 false) spec0).2.2.1 rfl ?_ ?_ ?_ s3 d s' h⟩
  · intro b hb
    cases b with
    | nil => exact absurd rfl hb
    | cons => exact allOk_run fun s => ⟨_, s, rfl, rfl⟩
  · exact fun _ p => allOk_run fun s => ⟨_, _, full3 _ s p, by decide⟩
  · exact fun _ p => allOk_run fun s => ⟨_, _, parse3 _ s p, by decide⟩

/-- A file whose checksum is not the recorded one. -/
theorem staleCachefileRejects_checksum_witness :
    ∃ d s', runOn (cs3 o32 z32 true) spec0 = some (.ok d, s') ∧ d.stale = true := by
  have hr : returns (runOn (cs3 o32 z32 true) spec0) = true := by unfold runOn; run_cache
  obtain ⟨d, s', h⟩ := of_returns hr
  refine ⟨d, s', h, (rows (cs3 o32 z32 true) spec0).2.2.2.1 rfl rfl ?_ s3 d s' h⟩
  intro _ _ oc r
  exact allOk_run fun s => ⟨(true, _), s, by cases oc <;> rfl, rfl⟩

theorem changed3 (p : Bytes) (r : Option (AMap Bytes base.loading.JInt64)) (s : W) :
    (ExceptT.run (any_includes_stale ops0 (cs3 z32 o32 true).includes [inc3] p r)).run s =
      some (.ok (true, recordReasonMaybe r (lit "content_changed")), s) := by
  have hd : List.isPrefixOf (lit "@depot" ++ [47]) pathA = false := by decide +kernel
  unfold any_includes_stale
  refine (run_ok (a := (some (true, recordReasonMaybe r (lit "content_changed")), recordReasonMaybe r (lit "content_changed"))) (s1 := s) ?_).trans rfl
  simp only [List.forIn_cons, List.forIn_nil]
  refine (run_ok (a := .done (some (true, recordReasonMaybe r (lit "content_changed")), recordReasonMaybe r (lit "content_changed"))) (s1 := s) ?_).trans rfl
  rw [show (cs3 z32 o32 true).includes.io.pathsep = [47] from rfl, show inc3.filename = pathA from rfl, hd]
  rw [ite_eq_right (by decide)]
  refine (run_ok (a := stat3) (s1 := s) rfl).trans ?_
  rw [ite_eq_right (by decide), ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
    show (cs3 z32 o32 true).includes.io.fileMode stat3 = JInt.wrap .u64 0o222 from rfl, ite_eq_right (by decide +kernel)]
  rfl

/-- A source with another content hash. -/
theorem staleCachefileRejects_includes_witness :
    ∃ d s', runOn (cs3 z32 o32 true) spec0 = some (.ok d, s') ∧ d.stale = true := by
  have hr : returns (runOn (cs3 z32 o32 true) spec0) = true := by unfold runOn; run_cache
  obtain ⟨d, s', h⟩ := of_returns hr
  refine ⟨d, s', h, ((rows (cs3 z32 o32 true) spec0).2.2.2.2.1 rfl (calleesKeep3 _ _) ?_ s3 _ s' rfl h).2 d rfl⟩
  exact fun _ p => allOk_run fun s => ⟨_, _, full3 _ s p, fun p r => allOk_run fun s => ⟨_, s, changed3 p r s, rfl⟩⟩

/-- The environment locates the package at `/b/x`, not at the recorded `/a/x`. -/
theorem staleCachefileRejects_sourcePath_witness :
    ∃ d s', runOn (cs3 z32 z32 true) specB = some (.ok d, s') ∧ d.stale = true := by
  have hr : returns (runOn (cs3 z32 z32 true) specB) = true := by unfold runOn; run_cache
  obtain ⟨d, s', h⟩ := of_returns hr
  refine ⟨d, s', h, ((rows (cs3 z32 z32 true) specB).2.2.2.2.2.1 rfl (calleesKeep3 _ _) ab id
    ?_ ?_ ?_ s3 _ s' rfl h).2 d rfl⟩
  · exact fun p => allOk_run fun s => ⟨_, s, abs_total p s, rfl⟩
  · exact fun p => allOk_run fun s => ⟨_, s, rfl, rfl⟩
  · have hne : ab pathA ≠ ab specB.path := by decide +kernel
    refine fun _ p => allOk_run fun s => ⟨_, _, full3 _ s p, fun inc hi => ?_⟩
    cases hi
    exact ⟨hne, hne⟩

/-- A file without a valid header. -/
def csHeader : CacheStalenessOps ops0 Unit Unit Unit Unit :=
  { cs3 z32 z32 true with io := { io3 z32 with readVerifyIncrementalHeader := fun _ => pure none } }
theorem staleCachefileRejects_header_witness :
    ∃ d s', runOn csHeader spec0 = some (.ok d, s') ∧ d.stale = true := by
  obtain ⟨d, s', h⟩ := of_returns (r := runOn csHeader spec0) (by decide +kernel)
  exact ⟨d, s', h, (rows csHeader spec0).1 (fun _ => allOk_run fun s => ⟨_, s, rfl, rfl⟩) s3 d s' h⟩
theorem staleCachefileRejects_modspecHeader_witness :
    ∃ d s', (ExceptT.run (stale_cachefile_modspec ops0 csHeader spec0 [99] false none none true)).run s3 =
      some (.ok d, s') ∧ d.stale = true := by
  obtain ⟨d, s', h⟩ := of_returns
    (r := (ExceptT.run (stale_cachefile_modspec ops0 csHeader spec0 [99] false none none true)).run s3)
    (by decide +kernel)
  exact ⟨d, s', h, (rows csHeader spec0).2.2.2.2.2.2.1 (fun _ => allOk_run fun s => ⟨_, s, rfl, rfl⟩)
    none true s3 d s' h⟩

/-- `jl_match_cache_flags` answers 0. -/
def csFlags : CacheStalenessOps ops0 Unit Unit Unit Unit :=
  { cs3 z32 z32 true with jlMatchCacheFlags := fun _ _ => pure (JInt.lit .u8 0) }
theorem staleCachefileRejects_flags_witness :
    ∃ d s', runOn csFlags spec0 = some (.ok d, s') ∧ d.stale = true := by
  obtain ⟨d, s', h⟩ := of_returns (r := runOn csFlags spec0) (by decide +kernel)
  exact ⟨d, s', h, (rows csFlags spec0).2.1 (fun _ _ => allOk_run fun s => ⟨_, s, rfl, rfl⟩) s3 d s' h⟩

/-- The source of `spec0`, wanted in edition 1.14. -/
def specE : PkgLoadSpec := ⟨pathA, (i64 1, i64 14)⟩
theorem staleCachefileRejects_syntaxVersion_witness :
    ∃ d s', runOn (cs3 z32 z32 true) specE = some (.ok d, s') ∧ d.stale = true := by
  have hr : returns (runOn (cs3 z32 z32 true) specE) = true := by unfold runOn; run_cache
  obtain ⟨d, s', h⟩ := of_returns hr
  exact ⟨d, s', h, (rows (cs3 z32 z32 true) specE).2.2.2.2.2.2.2 rfl
    (fun _ p => allOk_run fun s => ⟨_, _, full3 _ s p, by decide +kernel⟩) s3 d s' h⟩

/-- `/a/x` is a directory whose size changed and whose listing did not. -/
def statD : CacheFileStat := { stat3 with isDirectory := true, size := i64 4096 }
def incOpsD : IncludeStalenessOps ops0 Unit :=
  { (cs3 z32 z32 true).includes with io := { io3 z32 with statPath := fun _ => pure statD } }
theorem directoryIncludeContentOnly_witness : ∃ d s',
    (ExceptT.run (any_includes_stale ops0 incOpsD [inc3] [99] none)).run s3 = some (.ok d, s') ∧ d.1 = false := by
  obtain ⟨d, s', h⟩ := of_returns
    (r := (ExceptT.run (any_includes_stale ops0 incOpsD [inc3] [99] none)).run s3) (by decide +kernel)
  refine ⟨d, s', h, directoryIncludeContentOnly_proven U U U U U U U U ops0 incOpsD (fun _ => statD) id
    (fun _ => true) (fun _ => z32) (fun _ => z32)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ inc3 [99] none
    (by decide +kernel) rfl rfl (fun _ h => by cases h) (by decide +kernel) rfl s3 d s' h⟩

end JuliaLean.Proofs.base.loading.Cachefile.Counterexample
