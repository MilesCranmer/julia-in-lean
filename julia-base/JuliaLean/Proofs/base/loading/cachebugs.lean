import JuliaLean.Proofs.base.loading.accept

/-!
Two open bugs of the cache-file checks in `base/loading.jl` (master fde6b21ac586), as refuted
properties of the model. Each property fixes what every callee returns, so that only the reported
behaviour can break it. Each counterexample evaluates `stale_cachefile` on one concrete cache.

* `StaleCachefileRejectsDamagedCloneTargets`: JuliaLang/julia#65150.
* `RelocatedCacheStaysFresh`: JuliaLang/julia#65332.
-/

set_option linter.unusedVariables false
namespace JuliaLean.Proofs.base.loading.Cachefile
open JuliaLean JuliaLean.base.loading

/-- With `verify_checksums`, a cache file whose checksum is invalid is rejected, also when the
damage is in its clone targets. `Written` holds for the clone targets a Julia process writes.
`jl_check_pkgimage_clones` is only known to return for those, because it reads the bytes without a
length. Every other callee returns, and the header passes the checks before the clone targets. -/
def StaleCachefileRejectsDamagedCloneTargets : Prop :=
  ∀ (X Y E D CI CF V Stream Mod Reason PrefValue : Type) (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) (modkey : base.pkgid.PkgId) (wanted : CacheU128)
    (modspec : PkgLoadSpec) (cachefile : Bytes) (ig : Bool) (rf : CacheFlags)
    (reasons : Option (AMap Bytes base.loading.JInt64)) (sc cp : Bool)
    (fh : JIHeader) (hdr : ParsedCacheHeader) (Written : Bytes → Prop) (err : LErr E),
    (∀ p, OkRunIn NoPins o (ops.io.openRead p) (fun _ => True)) →
    (∀ st, OkRunIn NoPins o (ops.io.close st) (fun _ => True)) →
    (∀ m, OkRunIn NoPins o (ops.io.logDebug m) (fun _ => True)) →
    (∀ st, OkRunIn NoPins o (ops.io.readVerifyIncrementalHeader st) (· = some fh)) →
    (∀ st, OkRunIn NoPins o (ops.io.position st) (fun _ => True)) →
    (∀ st, OkRunIn NoPins o (ops.io.readU8 st) (fun _ => True)) →
    (∀ st n, OkRunIn NoPins o (ops.io.seek st n) (fun _ => True)) →
    (∀ x, ops.coverage.convertUInt8 x = conv8 o err x) →
    (0 ≤ rf.debug_level.val ∧ rf.debug_level.val < 4) → (0 ≤ rf.check_bounds.val ∧ rf.check_bounds.val < 4) →
    (0 ≤ rf.opt_level.val ∧ rf.opt_level.val < 4) →
    (∀ b (c : CacheU8), OkRunIn NoPins o
      (match_cache_coverage o ops.coverage rf (CacheFlags_fromUInt8 b (i64 c.val))) (· = true)) →
    (∀ a b, OkRunIn NoPins o (ops.jlMatchCacheFlags a b) (fun r => r.val ≠ 0)) →
    (∀ st, OkRunIn NoPins o (if sc = true then parse_cache_header o ops.io st cachefile
      else _parse_cache_header o ops.io st cachefile) (· = hdr)) →
    hdr.requiredModules = [] → hdr.requiredPackages = [] →
    OkRunIn NoPins o ops.usePkgimages (fun _ => True) →
    (∀ p, OkRunIn NoPins o (ops.validation.objectCachePath p) (fun _ => True)) →
    (∀ p, OkRunIn NoPins o (ops.io.isFile p) (fun _ => True)) →
    (sc = true → hdr.includes ≠ [] ∧ (∀ p, OkRunIn NoPins o (abspath o p) (fun _ => True)) ∧
      (∀ p, OkRunIn NoPins o (ops.fixupStdlibPath p) (fun _ => True)) ∧
      ∀ r, OkRunIn NoPins o (any_includes_stale o ops.includes hdr.includes cachefile r) (fun _ => True)) →
    OkRunIn NoPins o (stale_prefs o ops.preferences hdr.preferencesBlob) (fun _ => True) →
    (∀ t, Written t → OkRunIn NoPins o (check_clone_targets o ops.cloneTargets t) (fun _ => True)) →
    ¬ Written hdr.cloneTargets →
    (∀ st oc r, OkRunIn NoPins o (checksums_invalid_io o ops.io st cachefile oc r true) (·.1 = true)) →
    OkRunIn NoPins o (stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc true true cp)
      (·.stale = true)

/-- A relocatable cache of the source file `depot/rel` that the environment locates is fresh, for
every order of the depots that hold a copy of `rel`. The header is the parsed one, with the source
recorded as `@depot/rel`. The cache has no dependencies, clone targets or preferences. Each depot
has the unchanged file, and every other check passes. -/
def RelocatedCacheStaysFresh : Prop :=
  ∀ (X Y E D CI CF V Stream Mod Reason PrefValue : Type) (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) (pkg : base.pkgid.PkgId) (low : CacheU128)
    (modspec : PkgLoadSpec) (cachefile : Bytes) (ig : Bool) (rf : CacheFlags)
    (reasons : Option (AMap Bytes base.loading.JInt64)) (vc : Bool)
    (fh : JIHeader) (hdr : ParsedCacheHeader) (inc0 : CacheHeaderIncludes) (rel : Bytes)
    (depots : List Bytes) (depot : Bytes) (statOf : Bytes → CacheFileStat) (err : LErr E),
    let I : World X D CI CF → Prop := fun s => NoPins s ∧ s.depot_path = depots
    let source : Bytes → Bytes := fun d => d ++ lit "/" ++ rel
    o.pathKernel = "Linux" →
    (∀ p, OkRunIn I o (ops.io.openRead p) (fun _ => True)) →
    (∀ st, OkRunIn I o (ops.io.close st) (fun _ => True)) →
    (∀ m, OkRunIn I o (ops.io.logDebug m) (fun _ => True)) →
    (∀ st, OkRunIn I o (ops.io.readVerifyIncrementalHeader st) (· = some fh)) →
    (∀ st, OkRunIn I o (ops.io.position st) (fun _ => True)) →
    (∀ st, OkRunIn I o (ops.io.readU8 st) (fun _ => True)) →
    (∀ st n, OkRunIn I o (ops.io.seek st n) (fun _ => True)) →
    (∀ x, ops.coverage.convertUInt8 x = conv8 o err x) →
    (0 ≤ rf.debug_level.val ∧ rf.debug_level.val < 4) → (0 ≤ rf.check_bounds.val ∧ rf.check_bounds.val < 4) →
    (0 ≤ rf.opt_level.val ∧ rf.opt_level.val < 4) →
    (∀ b (c : CacheU8), OkRunIn I o
      (match_cache_coverage o ops.coverage rf (CacheFlags_fromUInt8 b (i64 c.val))) (· = true)) →
    (∀ a b, OkRunIn I o (ops.jlMatchCacheFlags a b) (fun r => r.val ≠ 0)) →
    (∀ st, OkRunIn I o (_parse_cache_header o ops.io st cachefile) (· = hdr)) →
    hdr.modules = [(pkg, low)] → hdr.requiredModules = [] → hdr.requiredPackages = [] →
    hdr.cloneTargets = [] → hdr.preferencesBlob = [] →
    hdr.syntaxVersion = cache_edition modspec.julia_edition →
    hdr.includes = [inc0] → hdr.srcfiles = [inc0.filename] → inc0.filename = lit "@depot/" ++ rel →
    depot ∈ depots → modspec.path = source depot →
    (∀ d ∈ depots, OkRunIn I o (abspath o (source d)) (· = source d)) →
    (∀ d ∈ depots, OkRunIn I o (ops.io.statPath (source d)) (· = statOf d) ∧ (statOf d).isPath = true) →
    (∀ p, OkRunIn I o (ops.fixupStdlibPath p) (· = p)) →
    (∀ d ∈ depots, ∀ r, OkRunIn I o (any_includes_stale o ops.includes
      [{ inc0 with filename := source d, stat := some (statOf d) }] cachefile r) (·.1 = false)) →
    OkRunIn I o ops.usePkgimages (· = true) →
    (∀ p, OkRunIn I o (ops.validation.objectCachePath p) (fun _ => True)) →
    (∀ p, OkRunIn I o (ops.io.isFile p) (· = true)) →
    (∀ st oc r, OkRunIn I o (checksums_invalid_io o ops.io st cachefile oc r true) (·.1 = false)) →
    OkRunIn I o (stale_cachefile o ops pkg (JInt.wrap .u128 0) modspec cachefile ig rf reasons true vc true true)
      (·.stale = false)

/-! ## The counterexamples -/

namespace Counterexample
abbrev U := Unit
abbrev W := World U U U U

set_option maxHeartbeats 2000000 in
def files1 : base.path.FileBindings W :=
  { Handle := Unit, CString := Unit, StatMemory := Unit, IOBuf := Unit, User := Unit,
    Group := Unit, Req := Unit, StrBuf := Unit, SizeRef := Unit, Dirent := Unit, Stream := Unit,
    WString := Unit, Chan := Unit, Cmd := Unit, Pipe := Unit, IterObj := Unit, DirPtr := Unit,
    DiskBuf := Unit, DiskStatRaw := Unit, PathVal := Unit
    ops := by repeat (first | exact default | intro _ | constructor) }

/-- `pwd()` returns `/`. -/
def files0 : base.path.FileBindings W :=
  { files1 with ops := { files1.ops with
      newStringVector := fun _ => pure (), stringVectorLength := fun _ => pure (JInt.lit .i64 1)
      newSizeRef := fun _ => pure (), uvCwd := fun _ _ => pure (JInt.lit .i32 0)
      getSizeRef := fun _ => pure (JInt.lit .u64 1), resizeStringVector := fun _ _ => pure ()
      stringVectorString := fun _ => pure "/" } }

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def ops1 : LOps U U U U U U U := by
  constructor
  case pathFiles => exact files0
  all_goals repeat (first | exact default | intro _ | constructor)

def ops0 : LOps U U U U U U U := { ops1 with pathKernel := "Linux" }

set_option maxHeartbeats 2000000 in
def world0 : W := by
  repeat (first | exact default | intro _ | exact Unit | constructor)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def io0 : CacheIOOps ops0 Unit := by
  constructor
  all_goals repeat (first | exact default | intro _ | exact throwL ops0 .boundsError | constructor)

theorem run_ok {α β : Type} {m : LM ops0 α} {k : α → LM ops0 β} {a : α} {s s1 : W}
    (h : (ExceptT.run m).run s = some (.ok a, s1)) :
    (ExceptT.run (m >>= k)).run s = (ExceptT.run (k a)).run s1 := by
  simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.run, StateT.bind, ExceptT.bindCont]
  have h' : m s = some (.ok a, s1) := h
  rw [h']; rfl

/-- The number of `readI32` calls since the header parser started. -/
def pc (s : W) : Nat := s.timing_imports.val.toNat
abbrev at' (s : W) (n : Int) : W := { s with timing_imports := i64 n }

/-- A cache file as the answers of its reads. `readU8` starts the header, `ints` are the `Int32`
fields in order, `total` is the recorded size of the dependency section, and a string is known by
its length. -/
def io (ints : Nat → Int) (total : Int) (text : Int → Bytes) (clone : Int) (endOfFile : Nat)
    (stat : Bytes → CacheFileStat) : CacheIOOps ops0 Unit :=
  { io0 with
    openRead := fun _ => pure (), close := fun _ => pure ()
    readU8 := fun _ => do modifyW ops0 (at' · 0); return JInt.lit .u8 0
    readI32 := fun _ => do
      let n := pc (← getW ops0)
      modifyW ops0 (at' · (n + 1))
      return JInt.wrap .i32 (ints n)
    readU32 := fun _ => pure (JInt.wrap .u32 clone)
    readU64 := fun _ => pure (JInt.wrap .u64 total)
    readF64 := fun _ => pure (Promotion.Fl.ofBits 0xBFF0000000000000)
    u64ToI64 := fun x => pure (i64 x.val)
    readBytes := fun _ n => pure (text n.val)
    seek := fun _ _ => pure (), seekStart := fun _ => pure (), position := fun _ => pure (i64 0)
    eof := fun _ => return pc (← getW ops0) ≥ endOfFile
    readVerifyIncrementalHeader := fun _ => pure (some ⟨JInt.lit .u32 1, JInt.lit .u32 7, JInt.lit .u64 0, JInt.lit .u64 0⟩)
    readHeader := fun _ => pure ⟨JInt.lit .u32 1, JInt.lit .u32 7, JInt.lit .u64 0, JInt.lit .u64 0⟩
    statPath := fun p => pure (stat p)
    isFile := fun _ => pure true, fileMode := fun _ => JInt.wrap .u64 0o222
    filesizeStream := fun _ => pure (i64 4), crc32cStream := fun _ _ _ => pure (JInt.wrap .u32 0)
    logDebug := fun _ => pure (), pathsep := [47] }

theorem abs_eq (c : UInt8) (s : W) (h : base.path.normpath .unix ops0.str ⟨[47, c, 47, 120]⟩ = ⟨[47, c, 47, 120]⟩) :
    (ExceptT.run (abspath ops0 [47, c, 47, 120])).run s = some (.ok [47, c, 47, 120], s) := by
  have h1 : (ExceptT.run (abspath ops0 [47, c, 47, 120])).run s =
    some (.ok (base.path.normpath .unix ops0.str ⟨[47, c, 47, 120]⟩).bytes, s) := rfl
  rw [h1, h]
theorem abs_a (s : W) : (ExceptT.run (abspath ops0 (lit "/a/x"))).run s = some (.ok (lit "/a/x"), s) := by
  have h : lit "/a/x" = [47, 97, 47, 120] := by decide +kernel
  rw [h]; exact abs_eq 97 s (by decide +kernel)

def stat0 : CacheFileStat :=
  { device := JInt.lit .u64 0, inode := JInt.lit .u64 0, mode := JInt.lit .u64 0, size := i64 52
    mtime := Promotion.Fl.ofBits 0, ctime := Promotion.Fl.ofBits 0
    isPath := true, isDirectory := false }

def ints1 (n : Nat) : Int := if n = 0 then 1 else 0
def io1 := io ints1 16 (fun n => if n = 0 then [] else [80]) 1 0 (fun _ => stat0)

abbrev pkgP : base.pkgid.PkgId × CacheU128 :=
  (base.pkgid.PkgId_UUID (fun v => v) (base.uuid.uuidFromTuple2 (JInt.wrap .u64 16, JInt.wrap .u64 16)) [80],
   base.int.bor (base.int.shl_Int (JInt.wrap .u128 0) (i64 64)) (JInt.wrap .u128 16))

set_option maxRecDepth 100000 in
theorem list1 (s : W) : (ExceptT.run (readModuleListLoop ops0 io1 () false [])).run (at' s 0) =
    some (.ok [pkgP], at' s 2) := by
  have h2 : (ExceptT.run (readModuleListLoop ops0 io1 () false [pkgP])).run (at' s 1) =
      some (.ok [pkgP], at' s 2) := by
    rw [readModuleListLoop]; rfl
  rw [readModuleListLoop]
  exact h2

theorem deps1 (s : W) (ms) : (ExceptT.run (readCacheDependenciesLoop ops0 io1 () ms (i64 8) [] [])).run (at' s 2) =
    some (.ok ([], [], i64 4), at' s 3) := by
  rw [readCacheDependenciesLoop]; rfl
theorem req1 (s : W) : (ExceptT.run (readModuleListLoop ops0 io1 () true [])).run (at' s 4) =
    some (.ok [], at' s 5) := by
  rw [readModuleListLoop]; rfl
theorem src1 (s : W) : (ExceptT.run (sourceTextFilesLoop ops0 io1 () [])).run (at' s 5) =
    some (.ok [], at' s 5) := by
  rw [sourceTextFilesLoop]; rfl

def hdr1 : ParsedCacheHeader :=
  { modules := [pkgP], includes := [], includesSrcFiles := [], srcfiles := [], requiredPackages := []
    requiredModules := [], sourceTextPosition := i64 0, preferencesBlob := [], cloneTargets := [80]
    flags := CacheFlags_fromUInt8 (JInt.lit .u8 0) (i64 0), syntaxVersion := JInt.lit .u8 0 }

set_option maxRecDepth 100000 in
theorem parse1 (s : W) (cf : Bytes) : (ExceptT.run (_parse_cache_header ops0 io1 () cf)).run s =
    some (.ok hdr1, at' s 5) := by
  unfold _parse_cache_header read_module_list srctext_files
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (list1 s)).trans ?_
  refine (run_ok (s1 := at' s 2) rfl).trans ?_
  refine (run_ok (s1 := at' s 2) rfl).trans ?_
  refine (run_ok (deps1 s _)).trans ?_
  refine (run_ok (s1 := at' s 4) rfl).trans ?_
  refine (run_ok (s1 := at' s 4) rfl).trans ?_
  dsimp only
  rw [ite_eq_right (by rw [show pc (at' s 3) = 3 from rfl]; decide)]
  refine (run_ok (req1 s)).trans ?_
  refine (run_ok (s1 := at' s 5) rfl).trans ?_
  refine (run_ok (s1 := at' s 5) rfl).trans ?_
  refine (run_ok (s1 := at' s 5) rfl).trans ?_
  refine (run_ok (s1 := at' s 5) rfl).trans ?_
  refine (run_ok (s1 := at' s 5) rfl).trans ?_
  refine (run_ok (s1 := at' s 5) rfl).trans ?_
  refine (run_ok (s1 := at' s 5) rfl).trans ?_
  refine (run_ok (a := []) (s1 := at' s 5) ?_).trans ?_
  · exact (run_ok (s1 := at' s 5) rfl).trans (src1 s)
  rfl

/-- `@depot/x`. -/
abbrev tagged : Bytes := [64, 100, 101, 112, 111, 116, 47, 120]
def ints2 (n : Nat) : Int := if n = 0 then 1 else if n = 2 ∨ n = 7 then 8 else 0
def io2 := io ints2 52 (fun n => if n = 0 then [] else if n = 8 then tagged else [80]) 0 8 (fun _ => stat0)
abbrev pkgQ : base.pkgid.PkgId × CacheU128 :=
  (base.pkgid.PkgId_UUID (fun v => v) (base.uuid.uuidFromTuple2 (JInt.wrap .u64 52, JInt.wrap .u64 52)) [80],
   base.int.bor (base.int.shl_Int (JInt.wrap .u128 0) (i64 64)) (JInt.wrap .u128 52))
def inc2 : CacheHeaderIncludes :=
  { id := base.pkgid.PkgId_1 (fun v => v) [], filename := tagged, fsize := JInt.wrap .u64 52
    hash := JInt.wrap .u32 0, mtime := Promotion.Fl.ofBits 0xBFF0000000000000, modpath := [] }
def hdr2 : ParsedCacheHeader :=
  { modules := [pkgQ], includes := [inc2], includesSrcFiles := [], srcfiles := [tagged], requiredPackages := []
    requiredModules := [], sourceTextPosition := i64 0, preferencesBlob := [], cloneTargets := []
    flags := CacheFlags_fromUInt8 (JInt.lit .u8 0) (i64 0), syntaxVersion := JInt.lit .u8 0 }

theorem list2 (s : W) : (ExceptT.run (readModuleListLoop ops0 io2 () false [])).run (at' s 0) =
    some (.ok [pkgQ], at' s 2) := by
  have h2 : (ExceptT.run (readModuleListLoop ops0 io2 () false [pkgQ])).run (at' s 1) =
      some (.ok [pkgQ], at' s 2) := by
    rw [readModuleListLoop]; rfl
  rw [readModuleListLoop]
  exact h2
set_option maxRecDepth 100000 in
theorem deps2 (s : W) (ms) : (ExceptT.run (readCacheDependenciesLoop ops0 io2 () ms (i64 44) [] [])).run (at' s 2) =
    some (.ok ([inc2], [], i64 4), at' s 5) := by
  have h : (ExceptT.run (readCacheDependenciesLoop ops0 io2 () ms (i64 8) [inc2] [])).run (at' s 4) =
      some (.ok ([inc2], [], i64 4), at' s 5) := by
    rw [readCacheDependenciesLoop]; rfl
  rw [readCacheDependenciesLoop]
  refine (run_ok (a := JInt.wrap .i32 8) (s1 := at' s 3) rfl).trans ?_
  dsimp only
  rw [ite_eq_right (by decide)]
  refine (run_ok (a := tagged) (s1 := at' s 3) rfl).trans ?_
  refine (run_ok (s1 := at' s 3) rfl).trans ?_
  refine (run_ok (s1 := at' s 3) rfl).trans ?_
  refine (run_ok (s1 := at' s 3) rfl).trans ?_
  refine (run_ok (a := JInt.wrap .i32 0) (s1 := at' s 4) rfl).trans ?_
  refine (run_ok (s1 := at' s 4) rfl).trans ?_
  refine (run_ok (s1 := at' s 4) rfl).trans ?_
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  exact h
theorem req2 (s : W) : (ExceptT.run (readModuleListLoop ops0 io2 () true [])).run (at' s 6) =
    some (.ok [], at' s 7) := by
  rw [readModuleListLoop]; rfl
theorem src2 (s : W) : (ExceptT.run (sourceTextFilesLoop ops0 io2 () [])).run (at' s 7) =
    some (.ok [tagged], at' s 8) := by
  have h : (ExceptT.run (sourceTextFilesLoop ops0 io2 () [tagged])).run (at' s 8) =
      some (.ok [tagged], at' s 8) := by
    rw [sourceTextFilesLoop]; rfl
  rw [sourceTextFilesLoop]
  exact h

set_option maxRecDepth 100000 in
theorem parse2 (s : W) (cf : Bytes) : (ExceptT.run (_parse_cache_header ops0 io2 () cf)).run s =
    some (.ok hdr2, at' s 8) := by
  unfold _parse_cache_header read_module_list srctext_files
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (list2 s)).trans ?_
  refine (run_ok (s1 := at' s 2) rfl).trans ?_
  refine (run_ok (s1 := at' s 2) rfl).trans ?_
  refine (run_ok (deps2 s _)).trans ?_
  refine (run_ok (s1 := at' s 6) rfl).trans ?_
  refine (run_ok (s1 := at' s 6) rfl).trans ?_
  dsimp only
  rw [ite_eq_right (by rw [show pc (at' s 5) = 5 from rfl]; decide)]
  refine (run_ok (req2 s)).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (s1 := at' s 7) rfl).trans ?_
  refine (run_ok (a := [tagged]) (s1 := at' s 8) ?_).trans ?_
  · exact (run_ok (s1 := at' s 7) rfl).trans (src2 s)
  rfl

/-- `/b/x`. -/
def shadowed : CacheHeaderIncludes := { inc2 with filename := [47, 98, 47, 120], stat := some stat0 }

theorem lit_depot : lit "@depot" = [64, 100, 101, 112, 111, 116] := by decide +kernel
theorem restore2 (s : W) : (ExceptT.run (restore_depot_path ops0 tagged [47, 98])).run s =
    some (.ok [47, 98, 47, 120], s) := by
  unfold restore_depot_path
  rw [lit_depot]
  exact (run_ok (a := true) (s1 := s) rfl).trans rfl
theorem exist2 (s : W) : (ExceptT.run (cacheSourcesExistInDepot ops0 io2 [47, 98] [] [tagged])).run s =
    some (.ok (some [(tagged, stat0)]), s) := by
  unfold cacheSourcesExistInDepot
  refine (run_ok (restore2 s)).trans ?_
  refine (run_ok (a := stat0) (s1 := s) rfl).trans ?_
  rfl
theorem part2 : partitionCacheIncludes hdr2.srcfiles 0 hdr2.includes = ([(0, inc2)], []) := by
  unfold partitionCacheIncludes; rfl

set_option maxRecDepth 100000 in
theorem full2 (s : W) (cf : Bytes) (h : s.depot_path = [[47, 98], [47, 97]]) :
    (ExceptT.run (parse_cache_header ops0 io2 () cf)).run s =
    some (.ok { hdr2 with includes := [shadowed], includesSrcFiles := [shadowed] }, at' s 8) := by
  unfold parse_cache_header
  refine (run_ok (parse2 s cf)).trans ?_
  refine (run_ok (s1 := at' s 8) (a := .unix) rfl).trans ?_
  have hsw : (ExceptT.run (startswith ops0 tagged (lit "@depot" ++ [base.path.pathsep .unix]))).run (at' s 8) =
      some (.ok true, at' s 8) := by
    rw [show lit "@depot" ++ [base.path.pathsep .unix] = [64, 100, 101, 112, 111, 116, 47] by decide +kernel]
    rfl
  refine (run_ok (s1 := at' s 8) (a := ([tagged], false)) ?_).trans ?_
  · exact (run_ok (s1 := at' s 8) (a := ([], false)) rfl).trans ((run_ok hsw).trans rfl)
  dsimp only
  rw [ite_eq_right (by decide)]
  refine (run_ok (s1 := at' s 8) rfl).trans ?_
  refine (run_ok (s1 := at' s 8) (a := some ([47, 98], [(tagged, stat0)])) ?_).trans ?_
  · rw [show (at' s 8).depot_path = [[47, 98], [47, 97]] from h]
    unfold findCacheSourceDepot
    exact (run_ok (exist2 _)).trans rfl
  dsimp only
  refine (run_ok (s1 := at' s 8) rfl).trans ?_
  dsimp only
  rw [part2]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine (run_ok (a := [(0, shadowed)]) (s1 := at' s 8) ?_).trans ?_
  · unfold restoreIndexedCacheIncludes
    exact (run_ok (restore2 _)).trans rfl
  rfl


set_option maxHeartbeats 2000000 in
def cs0 : CacheStalenessOps ops0 Unit Unit Unit Unit := by
  constructor
  case io => exact io0
  all_goals repeat (first | exact default | intro _ | exact throwL ops0 .boundsError | constructor)

/-- `ops.io` is `i`; the flags and the coverage of a file always match the request. -/
def cs (i : CacheIOOps ops0 Unit) (clones : Bytes → LM ops0 (Option Unit)) :
    CacheStalenessOps ops0 Unit Unit Unit Unit :=
  { cs0 with
    io := i
    coverage := { cs0.coverage with
      matchCacheCoverage := fun _ _ => pure true
      convertUInt8 := fun x => if 0 ≤ x.val ∧ x.val < 256 then pure (JInt.wrap .u8 x.val) else throwL ops0 .boundsError }
    includes := { cs0.includes with io := i, fileHash := fun _ => pure (JInt.wrap .u32 0) }
    cloneTargets := ⟨clones⟩
    jlMatchCacheFlags := fun _ _ => pure (JInt.lit .u8 1)
    usePkgimages := pure true
    validation := { cs0.validation with objectCachePath := pure }
    fixupStdlibPath := pure }

def rf0 : CacheFlags := CacheFlags_fromUInt8 (JInt.lit .u8 0) (i64 0)
def spec0 : PkgLoadSpec := ⟨[47, 97, 47, 120], (i64 0, i64 0)⟩

theorem finally_none {α : Type} {b : LM ops0 α} {c : LM ops0 Unit} {s : W}
    (h : (ExceptT.run b).run s = none) : (ExceptT.run (tryFinallyL ops0 b c)).run s = none := by
  unfold tryFinallyL
  simp only [ExceptT.run_mk]
  simp only [StateT.run] at h
  simp [bind, StateT.bind, h, StateT.run]

def crash : Bytes → LM ops0 (Option Unit) := fun b => if b = [80] then ExceptT.mk (fun _ => none) else pure none

theorem conv0 (i c) (x) : (cs i c).coverage.convertUInt8 x = conv8 ops0 .boundsError x := rfl

theorem flag0 (i c) (s : W) :
    (ExceptT.run (_cacheflag_to_uint8 ops0 (cs i c).coverage rf0)).run s = some (.ok (JInt.wrap .u8 0), s) := by
  rw [cacheflag_chain ops0 _ .boundsError (conv0 i c),
    show chain8 rf0 = some (JInt.wrap .u8 0) by decide +kernel]
  rfl

theorem cov0 (i c) (b : CacheU8) (n : CacheU8) (s : W) :
    (ExceptT.run (match_cache_coverage ops0 (cs i c).coverage rf0 (CacheFlags_fromUInt8 b (i64 n.val)))).run s =
      some (.ok true, s) := by
  have hr : 0 ≤ (i64 n.val).val ∧ (i64 n.val).val < 256 := by
    have h := n.property
    have hmin : IntTy.u8.min = 0 := by decide
    have hmax : IntTy.u8.max = 255 := by decide
    have h1 : 0 ≤ n.val := hmin ▸ h.1
    have h2 : n.val ≤ 255 := hmax ▸ h.2
    have h3 : (i64 n.val).val = n.val := by
      show wrapInt .i64 n.val = n.val
      exact wrapInt_of_inRange _ _ ⟨Int.le_trans (by decide) h1, Int.le_trans h2 (by decide)⟩
    omega
  unfold match_cache_coverage
  refine (run_ok (s1 := s) rfl).trans ?_
  refine (run_ok (a := JInt.wrap .u8 (i64 n.val).val) (s1 := s) ?_).trans rfl
  rw [conv0]
  unfold conv8
  rw [show (CacheFlags_fromUInt8 b (i64 n.val)).coverage = i64 n.val from rfl, ite_eq_left hr]
  rfl

set_option maxRecDepth 100000 in
theorem ev1 (s : W) : (ExceptT.run (stale_cachefile ops0 (cs io1 crash) pkgP.1 (JInt.wrap .u128 0) spec0 [99] false rf0 none
    false true true false)).run s = none := by
  unfold stale_cachefile
  refine (run_ok (a := some ()) (s1 := s) rfl).trans ?_
  refine (run_ok (a := ()) (s1 := s) rfl).trans ?_
  apply finally_none
  refine (run_ok (s1 := s) rfl).trans ?_
  try dsimp only
  refine (run_ok (s1 := s) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  try dsimp only
  refine (run_ok (a := true) (s1 := at' s 0) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine (run_ok (a := false) (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) (flag0 _ _ _)).trans ?_
  refine (run_ok (s1 := at' s 0) (flag0 _ _ _)).trans ?_
  refine (run_ok (a := JInt.lit .u8 1) (s1 := at' s 0) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine (run_ok (a := true) (s1 := at' s 0) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  have hp : (ExceptT.run (_parse_cache_header ops0 (cs io1 crash).io () [99])).run (at' s 0) = some (.ok hdr1, at' s 5) :=
    parse1 (at' s 0) [99]
  refine (run_ok hp).trans ?_
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  refine (run_ok (a := false) (s1 := at' s 5) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  rfl

theorem finally_ok {α : Type} {b : LM ops0 α} {c : LM ops0 Unit} {s s1 s2 : W} {a : α}
    (h : (ExceptT.run b).run s = some (.ok a, s1)) (hc : (ExceptT.run c).run s1 = some (.ok (), s2)) :
    (ExceptT.run (tryFinallyL ops0 b c)).run s = some (.ok a, s2) := by
  unfold tryFinallyL
  simp only [ExceptT.run_mk]
  simp only [StateT.run] at h hc
  simp [bind, StateT.bind, h, hc, StateT.run, pure, StateT.pure]

set_option maxRecDepth 100000 in
theorem ev2 (s : W) (h : s.depot_path = [[47, 98], [47, 97]]) (hpin : pinned_builds s = []) :
  (ExceptT.run (stale_cachefile ops0 (cs io2 (fun _ => pure none)) pkgQ.1 (JInt.wrap .u128 0) spec0 [99] false rf0 none
  true true true true)).run s = some (.ok (rejectedCacheDecision none), at' s 8) := by
  unfold stale_cachefile
  refine (run_ok (a := some ()) (s1 := s) rfl).trans ?_
  refine (run_ok (a := ()) (s1 := s) rfl).trans ?_
  refine finally_ok (s1 := at' s 8) ?_ rfl
  refine (run_ok (s1 := s) rfl).trans ?_
  try dsimp only
  refine (run_ok (s1 := s) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  try dsimp only
  refine (run_ok (a := true) (s1 := at' s 0) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine (run_ok (a := false) (s1 := at' s 0) rfl).trans ?_
  refine (run_ok (s1 := at' s 0) (flag0 _ _ _)).trans ?_
  refine (run_ok (s1 := at' s 0) (flag0 _ _ _)).trans ?_
  refine (run_ok (a := JInt.lit .u8 1) (s1 := at' s 0) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine (run_ok (a := true) (s1 := at' s 0) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine (run_ok (s1 := at' s 0) rfl).trans ?_
  try dsimp only
  rw [ite_eq_left (by decide)]
  have hp : (ExceptT.run (parse_cache_header ops0 (cs io2 (fun _ => pure none)).io () [99])).run (at' s 0) =
    some (.ok { hdr2 with includes := [shadowed], includesSrcFiles := [shadowed] }, at' s 8) := full2 (at' s 0) [99] h
  refine (run_ok hp).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  refine (run_ok (a := false) (s1 := at' s 8) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  refine (run_ok (a := none) (s1 := at' s 8) rfl).trans ?_
  refine (run_ok (a := pkgQ) (s1 := at' s 8) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
  refine (run_ok (a := (none, [])) (s1 := at' s 8) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine (run_ok (a := at' s 8) (s1 := at' s 8) rfl).trans ?_
  rw [show pinned_builds (at' s 8) = [] from hpin]
  refine (run_ok (a := (none, false)) (s1 := at' s 8) rfl).trans ?_
  try dsimp only
  rw [ite_eq_left (by decide)]
  refine (run_ok (a := shadowed) (s1 := at' s 8) rfl).trans ?_
  refine (run_ok (a := [47, 97, 47, 120]) (s1 := at' s 8) (abs_eq 97 _ (by decide +kernel))).trans ?_
  refine (run_ok (a := [47, 98, 47, 120]) (s1 := at' s 8) (abs_eq 98 _ (by decide +kernel))).trans ?_
  try dsimp only
  rw [ite_eq_left (by decide)]
  refine (run_ok (a := [47, 98, 47, 120]) (s1 := at' s 8) rfl).trans ?_
  refine (run_ok (a := [47, 98, 47, 120]) (s1 := at' s 8) (abs_eq 98 _ (by decide +kernel))).trans ?_
  try dsimp only
  rw [ite_eq_left (by decide)]
  rfl

set_option maxRecDepth 100000 in
theorem fresh2 (k : UInt8) (hk : k = 98 ∨ k = 97) (c) (r : Option (AMap Bytes base.loading.JInt64)) (s : W) :
    (ExceptT.run (any_includes_stale ops0 (cs io2 c).includes
      [{ inc2 with filename := [47, k, 47, 120], stat := some stat0 }] [99] r)).run s = some (.ok (false, r), s) := by
  have hd : List.isPrefixOf (lit "@depot" ++ [47]) [47, k, 47, 120] = false := by
    rcases hk with rfl | rfl <;> decide +kernel
  unfold any_includes_stale
  refine (run_ok (a := (none, r)) (s1 := s) ?_).trans rfl
  simp only [List.forIn_cons, List.forIn_nil]
  refine (run_ok (a := .yield (none, r)) (s1 := s) ?_).trans rfl
  rw [show (cs io2 c).includes.io.pathsep = [47] from rfl, hd]
  rw [ite_eq_right (by decide)]
  refine (run_ok (a := stat0) (s1 := s) rfl).trans ?_
  rw [ite_eq_right (by decide), ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
    show (cs io2 c).includes.io.fileMode stat0 = JInt.wrap .u64 0o222 from rfl, ite_eq_right (by decide +kernel)]
  rfl

end Counterexample

open Counterexample in
theorem staleCachefileRejectsDamagedCloneTargets_refuted : ¬ StaleCachefileRejectsDamagedCloneTargets := by
  intro h
  have h := h U U U U U U U U U U U ops0 (cs io1 crash) pkgP.1 (JInt.wrap .u128 0) spec0 [99] false rf0 none
    false false ⟨JInt.lit .u32 1, JInt.lit .u32 7, JInt.lit .u64 0, JInt.lit .u64 0⟩ hdr1 (· ≠ [80]) .boundsError
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩)
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, _, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, at' s 0, rfl, trivial, hs⟩)
    (fun _ _ s hs => ⟨_, _, rfl, trivial, hs⟩) (conv0 _ _) (by decide) (by decide) (by decide)
    (fun _ c s hs => ⟨true, s, cov0 _ _ _ c s, rfl, hs⟩) (fun _ _ s hs => ⟨_, s, rfl, by decide, hs⟩)
    (fun _ s hs => ⟨_, _, parse1 s [99], rfl, hs⟩) rfl rfl
    (fun s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩)
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (by simp) (fun s hs => ⟨false, s, rfl, trivial, hs⟩)
    (fun t ht s hs => ⟨none, s, by
      show (ExceptT.run (check_clone_targets ops0 ⟨crash⟩ t)).run s = _
      unfold check_clone_targets
      have : crash t = pure none := by unfold crash; rw [ite_eq_right ht]
      rw [show (CloneTargetOps.checkPkgimageClones ⟨crash⟩ t : LM ops0 (Option Unit)) = pure none from this]
      rfl, trivial, hs⟩) (by simp [hdr1])
    (fun _ oc r s hs => ⟨(true, recordReasonMaybe r (lit "checksum_invalid")), s, by cases oc <;> rfl, rfl, hs⟩)
  obtain ⟨_, _, h1, -⟩ := h { world0 with preresolved := none } rfl
  rw [ev1] at h1
  cases h1

open Counterexample in
theorem relocatedCacheStaysFresh_refuted : ¬ RelocatedCacheStaysFresh := by
  intro h
  have src : ∀ c : UInt8, ([47, c] : Bytes) ++ lit "/" ++ [120] = [47, c, 47, 120] := by
    intro c; rw [show lit "/" = [47] by decide +kernel]; rfl
  have both : ∀ d ∈ [([47, 98] : Bytes), [47, 97]], ∃ c : UInt8, d = [47, c] ∧
      base.path.normpath .unix ops0.str ⟨[47, c, 47, 120]⟩ = ⟨[47, c, 47, 120]⟩ ∧ (c = 98 ∨ c = 97) := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨98, rfl, by decide +kernel, Or.inl rfl⟩
    · exact ⟨97, rfl, by decide +kernel, Or.inr rfl⟩
  have h := h U U U U U U U U U U U ops0 (cs io2 (fun _ => pure none)) pkgQ.1 pkgQ.2 spec0 [99] false rf0 none true
    ⟨JInt.lit .u32 1, JInt.lit .u32 7, JInt.lit .u64 0, JInt.lit .u64 0⟩ hdr2 inc2 [120] [[47, 98], [47, 97]]
    [47, 97] (fun _ => stat0) .boundsError rfl
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩)
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, _, rfl, rfl, hs⟩)
    (fun _ s hs => ⟨_, _, rfl, trivial, hs⟩) (fun _ s hs => ⟨_, at' s 0, rfl, trivial, hs⟩)
    (fun _ _ s hs => ⟨_, _, rfl, trivial, hs⟩) (conv0 _ _) (by decide) (by decide) (by decide)
    (fun _ c s hs => ⟨true, s, cov0 _ _ _ c s, rfl, hs⟩) (fun _ _ s hs => ⟨_, s, rfl, by decide, hs⟩)
    (fun _ s hs => ⟨_, _, parse2 s [99], rfl, hs⟩) rfl rfl rfl rfl rfl (by decide +kernel) rfl rfl
    (by decide +kernel) (by decide) (src 97).symm
    (fun d hd s hs => by
      obtain ⟨c, rfl, hn, -⟩ := both d hd
      dsimp only
      rw [src]
      exact ⟨_, s, abs_eq c s hn, rfl, hs⟩)
    (fun d _ => ⟨fun s hs => ⟨_, s, rfl, rfl, hs⟩, rfl⟩)
    (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩)
    (fun d hd r s hs => by
      obtain ⟨c, rfl, -, hc⟩ := both d hd
      dsimp only
      rw [src]
      exact ⟨(false, r), s, fresh2 c hc _ r s, rfl, hs⟩)
    (fun s hs => ⟨_, s, rfl, rfl, hs⟩) (fun _ s hs => ⟨_, s, rfl, trivial, hs⟩)
    (fun _ s hs => ⟨_, s, rfl, rfl, hs⟩)
    (fun _ oc r s hs => ⟨(false, r), s, by cases oc <;> rfl, rfl, hs⟩)
  have h0 : (fun s : W => NoPins s ∧ s.depot_path = [[47, 98], [47, 97]])
      { world0 with preresolved := none, depot_path := [[47, 98], [47, 97]] } := ⟨rfl, rfl⟩
  obtain ⟨_, _, h1, h2, -⟩ := h _ h0
  rw [ev2 _ rfl rfl] at h1
  cases h1
  exact absurd h2 (by decide)

open JuliaLean.Registry

def bugEntries : List Entry := [
  { id := "compiler-loading-clone-targets-oob", juliaFile := "base/loading.jl"
    juliaFns := ["stale_cachefile(modkey::PkgId, build_id::UInt128, modspec::PkgLoadSpec, cachefile::String)",
      "check_clone_targets(clone_targets)"]
    statement := "With verify_checksums, stale_cachefile rejects a cache file with an invalid checksum whose clone targets no Julia process wrote, although jl_check_pkgimage_clones is only known to return for clone targets that one did write."
    source := "base/loading.jl:5270-5495 (\"this function does nearly all of the file validation\"); 5339 (check_clone_targets before checksums_invalid)"
    status := .refuted, prop := ``StaleCachefileRejectsDamagedCloneTargets
    thm := some ``staleCachefileRejectsDamagedCloneTargets_refuted
    issue := "JuliaLang/julia#65150 (open)"
    notes := "Counterexample: a cache with clone targets [80] for which the C check does not return. The model has no bytes behind the pointer, so the crash is a diverging callee. The Julia reproducer damages a length in a real file and segfaults." },
  { id := "compiler-loading-depot-shadow-recompile", juliaFile := "base/loading.jl"
    juliaFns := ["parse_cache_header(f::IO, cachefile::AbstractString)",
      "stale_cachefile(modkey::PkgId, build_id::UInt128, modspec::PkgLoadSpec, cachefile::String)"]
    statement := "A relocatable cache of the source the environment locates in one depot is fresh for every order of the depots that hold an unchanged copy of the file."
    source := "base/loading.jl:4597-4699, 5270-5495; relocatable caches (JuliaLang/julia#49866)"
    status := .refuted, prop := ``RelocatedCacheStaysFresh, thm := some ``relocatedCacheStaysFresh_refuted
    issue := "JuliaLang/julia#65332 (open)"
    notes := "Counterexample: DEPOT_PATH = [/b, /a], the source is /a/x and the header records @depot/x. parse_cache_header restores it to /b/x, and the source path check rejects the cache." }
]

end JuliaLean.Proofs.base.loading.Cachefile
