import JuliaLean.Proofs.base.loading.cachewalk1
import JuliaLean.Proofs.base.loading.cachewalk2
import JuliaLean.Proofs.base.loading.cachewalk3

/-!
Properties of the cache-file validation in `base/loading.jl` (master fde6b21ac586):
`stale_cachefile`, `any_includes_stale`, the `CacheFlags` byte encoding, and the small
helpers they call.

The model's callees are abstract operations in the `LM` monad. A property says what every
successful run returns (`AllOk`), under named hypotheses about what the callees return. The
`walk_step` tactic proves such a statement by following the function body: binds, `if`s,
`match`es, `for` loops (whose early returns are rejections) and the `__do_jp` join points the
`do` elaborator introduces.
-/

set_option linter.unusedSimpArgs false
namespace JuliaLean.Proofs.base.loading.Cachefile
open JuliaLean JuliaLean.base.loading
variable {X Y E D CI CF V : Type}

/-! ## Small helpers -/

theorem allOk_withLock (o : LOps X Y E D CI CF V) {α : Type} {body : LM o α} {Q : α → Prop}
    (h : AllOk o body Q) : AllOk o (withLock o body) Q := by
  intro s a s' hr
  unfold withLock at hr
  simp only [ExceptT.run_mk] at hr
  revert hr
  simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    StateT.pure, StateT.run, Option.bind]
  cases h1 : ExceptT.run body { s with require_lock := s.require_lock + 1 } with
  | none => simp
  | some p =>
    obtain ⟨r, s1⟩ := p
    simp only [Option.some.injEq, Prod.mk.injEq, and_imp]
    intro hra _
    subst hra
    exact h _ _ _ h1

theorem withLock_pure_run (o : LOps X Y E D CI CF V) {α : Type} (a : α) (s : World X D CI CF) :
    (ExceptT.run (withLock o (pure a : LM o α))).run s = some (.ok a, s) := by
  simp [withLock, ExceptT.run, ExceptT.mk, StateT.run, bind, StateT.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, ExceptT.pure, Option.bind]

/-- `maybe_loaded_precompile` returns a module of `loaded_precompiles[key]` whose build id is the
requested one, and it returns one whenever such a module exists (base/loading.jl:3308-3316). -/
theorem maybeLoaded_loop (o : LOps X Y E D CI CF V) {Mod : Type} (ops : ModuleRegistryOps o Mod)
    (w : Mod → JInt .u64 × JInt .u64) (hw : ∀ m, ops.moduleBuildIdWords m = pure (w m)) (buildid : JInt .u128) :
    ∀ mods : List Mod, maybeLoadedPrecompileLoop o ops buildid mods =
      pure (mods.find? (fun m => JInt.wrap .u128 ((w m).1.val * (2 ^ 64 : Int) + (w m).2.val) == buildid)) := by
  intro mods
  induction mods with
  | nil => rfl
  | cons m rest ih =>
    simp only [maybeLoadedPrecompileLoop, module_build_id, hw, pure_bind, List.find?_cons]
    cases hb : (JInt.wrap .u128 ((w m).1.val * (2 ^ 64 : Int) + (w m).2.val) == buildid) with
    | true => simp
    | false => simpa using ih


/-! ## `CacheFlags` byte encoding -/

/-- `UInt8(x)`: exact conversion, throwing `err` (an `InexactError`) outside `0:255`. -/
def conv8 (o : LOps X Y E D CI CF V) (err : LErr E) (x : base.loading.JInt64) : LM o (JInt .u8) :=
  if 0 ≤ x.val ∧ x.val < 256 then pure (JInt.wrap .u8 x.val) else throwL o err

def c8 (x : base.loading.JInt64) : Option (JInt .u8) :=
  if 0 ≤ x.val ∧ x.val < 256 then some (JInt.wrap .u8 x.val) else none

/-- The `Int` that `_cacheflag_to_uint8` computes before its one `UInt8` conversion. -/
def orChain (cf : CacheFlags) : base.loading.JInt64 :=
  base.int.or_int (base.int.or_int (base.int.or_int (base.int.or_int
    (base.int.or_int (JInt.wrap .i64 (JInt.wrap .u8 0 : JInt .u8).val)
      (base.int.shl_int (i64 (if cf.use_pkgimages then 1 else 0)) (i64 0)))
    (base.int.shl_int cf.debug_level (i64 1)))
    (base.int.shl_int cf.check_bounds (i64 3)))
    (base.int.shl_int (i64 (if cf.inline then 1 else 0)) (i64 5)))
    (base.int.shl_int cf.opt_level (i64 6))

/-- The byte `_cacheflag_to_uint8` returns, with `UInt8(x)` as a partial function. -/
def chain8 (cf : CacheFlags) : Option (JInt .u8) := c8 (orChain cf)

theorem cacheflag_chain (o : LOps X Y E D CI CF V) (cov : CoverageOps o) (err : LErr E) (hconv : ∀ x, cov.convertUInt8 x = conv8 o err x)
    (cf : CacheFlags) :
    _cacheflag_to_uint8 o cov cf = match chain8 cf with | some b => pure b | none => throwL o err := by
  have h : _cacheflag_to_uint8 o cov cf = conv8 o err (orChain cf) := by
    simp only [_cacheflag_to_uint8, hconv]; rfl
  rw [h]
  unfold conv8 chain8 c8
  split <;> rfl

abbrev flagsOf (b : Bool) (d c : Fin 4) (i : Bool) (p : Fin 4) : CacheFlags :=
  CacheFlags.mk b (JInt.wrap .i64 d.val) (JInt.wrap .i64 c.val) i (JInt.wrap .i64 p.val) (JInt.wrap .i64 0) none

/-- The byte layout `OOICCDDP` of the `CacheFlags` comment (base/loading.jl:2071), as arithmetic. -/
def layoutByte (b : Bool) (d c : Fin 4) (i : Bool) (p : Fin 4) : Int :=
  (if b then 1 else 0) + 2 * d.val + 8 * c.val + 32 * (if i then 1 else 0) + 64 * p.val

theorem layout_table : ∀ (b : Bool) (d c : Fin 4) (i : Bool) (p : Fin 4),
    chain8 (flagsOf b d c i p) = some (JInt.wrap .u8 (layoutByte b d c i p)) ∧
    CacheFlags_fromUInt8 (JInt.wrap .u8 (layoutByte b d c i p)) (JInt.wrap .i64 0) = flagsOf b d c i p := by
  decide +kernel

theorem roundtrip_table : ∀ (b : Bool) (d c : Fin 4) (i : Bool) (p : Fin 4),
    (chain8 (flagsOf b d c i p)).map (CacheFlags_fromUInt8 · (JInt.wrap .i64 0)) = some (flagsOf b d c i p) := by
  intro b d c i p
  rw [(layout_table b d c i p).1]
  exact congrArg some (layout_table b d c i p).2

theorem cacheflag_roundtrip (o : LOps X Y E D CI CF V) (cov : CoverageOps o) (err : LErr E)
    (hconv : ∀ x, cov.convertUInt8 x = conv8 o err x) (cf : CacheFlags)
    (hd : 0 ≤ cf.debug_level.val ∧ cf.debug_level.val < 4)
    (hc : 0 ≤ cf.check_bounds.val ∧ cf.check_bounds.val < 4)
    (hp : 0 ≤ cf.opt_level.val ∧ cf.opt_level.val < 4) (coverage : base.loading.JInt64) :
    ∃ byte, _cacheflag_to_uint8 o cov cf = pure byte ∧
      CacheFlags_fromUInt8 byte coverage = { cf with coverage := coverage, coverage_path := none } := by
  have wrapEq : ∀ (x : base.loading.JInt64), 0 ≤ x.val → x.val < 4 →
      ∃ k : Fin 4, x = JInt.wrap .i64 (k.val : Int) := by
    intro x h0 h4
    refine ⟨⟨x.val.toNat, by omega⟩, ?_⟩
    apply Subtype.ext
    simp only [JInt.wrap]
    rw [Int.toNat_of_nonneg h0]
    exact (wrapInt_of_inRange _ _ x.property).symm
  obtain ⟨b, dl, cb, il, ol, cv, cp⟩ := cf
  obtain ⟨d, rfl⟩ := wrapEq dl hd.1 hd.2
  obtain ⟨c, rfl⟩ := wrapEq cb hc.1 hc.2
  obtain ⟨p, rfl⟩ := wrapEq ol hp.1 hp.2
  have hcf : chain8 ⟨b, JInt.wrap .i64 d.val, JInt.wrap .i64 c.val, il, JInt.wrap .i64 p.val, cv, cp⟩ =
      chain8 (flagsOf b d c il p) := rfl
  have ht := roundtrip_table b d c il p
  rw [← hcf] at ht
  cases hch : chain8 ⟨b, JInt.wrap .i64 d.val, JInt.wrap .i64 c.val, il, JInt.wrap .i64 p.val, cv, cp⟩ with
  | none => rw [hch] at ht; cases ht
  | some byte =>
    refine ⟨byte, by rw [cacheflag_chain o cov err hconv, hch], ?_⟩
    rw [hch] at ht
    have ht' : CacheFlags_fromUInt8 byte (JInt.wrap .i64 0) = flagsOf b d c il p := Option.some.inj ht
    have := congrArg (fun f : CacheFlags => { f with coverage := coverage }) ht'
    exact this

end JuliaLean.Proofs.base.loading.Cachefile

namespace JuliaLean.Proofs.base.loading.Cachefile
open JuliaLean JuliaLean.base.loading

/-! ## Further helpers -/

section
variable {X Y E D CI CF V : Type}

theorem modspec_stale {Stream Mod Reason PrefValue : Type} (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) (modspec : PkgLoadSpec) (cachefile : Bytes)
    (ig : Bool) (rf : Option CacheFlags) (reasons : Option (AMap Bytes base.loading.JInt64)) (vc : Bool)
    (h : ∀ flags, AllOk o (stale_cachefile o ops ⟨none, lit ""⟩ (JInt.wrap .u128 0) modspec cachefile ig
      flags reasons true vc true) (fun d => d.stale = true)) :
    AllOk o (stale_cachefile_modspec o ops modspec cachefile ig rf reasons vc) (fun d => d.stale = true) := by
  unfold stale_cachefile_modspec
  cases rf with
  | some f => exact h f
  | none => exact allOk_bind o (allOk_any o _) fun flags _ => h flags

theorem object_build_id_spec {Object Module : Type} (o : LOps X Y E D CI CF V)
    (ops : ObjectBuildIdOps o Object Module) (top : Object → Option Module)
    (w : Module → JInt .u64 × JInt .u64)
    (htop : ∀ x, ops.objectTopModule x = pure (top x)) (hw : ∀ m, ops.registry.moduleBuildIdWords m = pure (w m))
    (x : Object) :
    object_build_id o ops x =
      pure ((top x).map fun m => JInt.wrap .u128 ((w m).1.val * (2 ^ 64 : Int) + (w m).2.val)) := by
  unfold object_build_id
  simp only [htop, pure_bind]
  cases top x <;> simp [module_build_id, hw]

end

/-! ## Statements -/

/-- `any_includes_stale` accepts an include only if its recorded inputs match: the path is not an
unresolved `@depot` path, and either it is a relocated stdlib file under `Sys.STDLIB`, or it exists
and its mtime is within the tolerance (mtime-tracked) or its size matches (unless it is a directory)
and its content hash matches or it is a read-only file in a depot's package store or bundled with
the stdlibs (content-tracked). The stat is the one the header parser stored, if any. The file-system
callees are pure functions of the path. `Pre a b` is whatever `startswith(a, b)` guarantees when it
answers true, and `InStore p` and `InStdlib p` whatever `in_package_store(p)` and `in_stdlib(p)`
guarantee. -/
def AnyIncludesStaleSound : Prop :=
  ∀ (X Y E D CI CF V Stream : Type) (o : LOps X Y E D CI CF V) (ops : IncludeStalenessOps o Stream)
    st fixup isFile fileHash dirHash, PureIncludeFs o ops st fixup isFile fileHash dirHash →
    ∀ (Pre : Bytes → Bytes → Prop) (InStore InStdlib : Bytes → Prop),
    (∀ a b, AllOk o (startswith o a b) (fun r => r = true → Pre a b)) →
    (∀ p, AllOk o (in_package_store o p) (fun r => r = true → InStore p)) →
    (∀ p, AllOk o (in_stdlib o p) (fun r => r = true → InStdlib p)) →
    ∀ includes cachefile reasons,
      AllOk o (any_includes_stale o ops includes cachefile reasons)
        (fun r => r.1 = false → ∀ inc ∈ includes,
          IncludeAccepted o ops.io st fixup isFile fileHash dirHash Pre InStore InStdlib inc)

/-- Each check of `stale_cachefile` is effective: when the callee behind it reports a mismatch
on every call that its input allows, every verdict is stale. The checks are the header
(`jl_read_verify_incremental_header`), the flags (`jl_match_cache_flags`), the preferences (with
`check_prefs` and a header that records some), the checksums (when verified and not skipped for a
combined checksum), the include dependencies and the source path (when
`stalecheck` is on, no build is pinned and no callee pins one), and the syntax version (with
`stalecheck`). The source path check compares absolute paths: `ab` and `fx` are the answers of
`abspath` and `fixup_stdlib_path`. -/
def StaleCachefileRejects : Prop :=
  ∀ (X Y E D CI CF V Stream Mod Reason PrefValue : Type) (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) modkey wanted modspec cachefile ig rf reasons sc vc spl cp,
    let run := stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp
    ((∀ st, AllOk o (ops.io.readVerifyIncrementalHeader st) (· = none)) → AllOk o run (·.stale = true)) ∧
    ((∀ a b, AllOk o (ops.jlMatchCacheFlags a b) (·.val = 0)) → AllOk o run (·.stale = true)) ∧
    (cp = true → (∀ blob, blob ≠ [] → AllOk o (stale_prefs o ops.preferences blob) (· = true)) →
      (∀ st cf, AllOk o (parse_cache_header o ops.io st cf) (·.preferencesBlob ≠ [])) →
      (∀ st cf, AllOk o (_parse_cache_header o ops.io st cf) (·.preferencesBlob ≠ [])) →
      AllOk o run (·.stale = true)) ∧
    (vc = true → spl = true → (∀ st cf oc r, AllOk o (checksums_invalid_io o ops.io st cf oc r true) (·.1 = true)) →
      AllOk o run (·.stale = true)) ∧
    (sc = true → CalleesKeep NoPins o ops →
      (∀ st cf, AllOk o (parse_cache_header o ops.io st cf) (fun h =>
        ∀ cf r, AllOk o (any_includes_stale o ops.includes h.includes cf r) (·.1 = true))) →
      AllOkIn NoPins o run (·.stale = true)) ∧
    (sc = true → CalleesKeep NoPins o ops → ∀ ab fx : Bytes → Bytes,
      (∀ p, AllOk o (abspath o p) (· = ab p)) → (∀ p, AllOk o (ops.fixupStdlibPath p) (· = fx p)) →
      (∀ st cf, AllOk o (parse_cache_header o ops.io st cf) (fun h => ∀ inc, h.includes.head? = some inc →
        ab inc.filename ≠ ab modspec.path ∧ ab (fx inc.filename) ≠ ab modspec.path)) →
      AllOkIn NoPins o run (·.stale = true)) ∧
    ((∀ st, AllOk o (ops.io.readVerifyIncrementalHeader st) (· = none)) →
      ∀ rf' vc', AllOk o (stale_cachefile_modspec o ops modspec cachefile ig rf' reasons vc') (·.stale = true)) ∧
    (sc = true → (∀ st cf, AllOk o (parse_cache_header o ops.io st cf)
      (·.syntaxVersion ≠ cache_edition modspec.julia_edition)) → AllOk o run (·.stale = true))

/-- A fresh verdict carries the requested build id whenever one was requested. -/
def StaleCachefileBuildId : Prop :=
  ∀ (X Y E D CI CF V Stream Mod Reason PrefValue : Type) (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) modkey wanted modspec cachefile ig rf reasons sc vc spl cp,
    AllOk o (stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp)
      (fun d => d.stale = false → wanted.val ≠ 0 → d.buildId = wanted)

/-- The flag byte written by `_cacheflag_to_uint8` is read back by `CacheFlags(::UInt8, coverage)`
as the same flags, for the field ranges Julia's options produce (`-g0`..`-g3` is not needed:
debug level, bounds checking and optimization level each fit two bits). `UInt8(x)` is the exact
conversion. -/
def CacheFlagsRoundTrip : Prop :=
  ∀ (X Y E D CI CF V : Type) (o : LOps X Y E D CI CF V) (cov : CoverageOps o) (err : LErr E),
    (∀ x, cov.convertUInt8 x = conv8 o err x) → ∀ cf : CacheFlags,
    (0 ≤ cf.debug_level.val ∧ cf.debug_level.val < 4) → (0 ≤ cf.check_bounds.val ∧ cf.check_bounds.val < 4) →
    (0 ≤ cf.opt_level.val ∧ cf.opt_level.val < 4) → ∀ coverage,
    ∃ byte, _cacheflag_to_uint8 o cov cf = pure byte ∧
      CacheFlags_fromUInt8 byte coverage = { cf with coverage := coverage, coverage_path := none }

/-- `maybe_loaded_precompile(key, buildid)` returns the first module of `loaded_precompiles[key]`
with that build id, and nothing when there is none. It always returns, and leaves the state (the
`require_lock` count included) as it found it. -/
def MaybeLoadedPrecompileSpec : Prop :=
  ∀ (X Y E D CI CF V Mod : Type) (o : LOps X Y E D CI CF V) (ops : ModuleRegistryOps o Mod)
    (w : Mod → JInt .u64 × JInt .u64), (∀ m, ops.moduleBuildIdWords m = pure (w m)) →
    ∀ key mods buildid, ops.loadedPrecompiles key = pure mods → ∀ s,
      (ExceptT.run (maybe_loaded_precompile o ops key buildid)).run s =
        some (.ok ((mods.getD []).find? fun m =>
          JInt.wrap .u128 ((w m).1.val * (2 ^ 64 : Int) + (w m).2.val) == buildid), s)

/-- `object_build_id(obj)` is `nothing` without a top module, and that module's build id
otherwise. -/
def ObjectBuildIdSpec : Prop :=
  ∀ (X Y E D CI CF V Object Module : Type) (o : LOps X Y E D CI CF V) (ops : ObjectBuildIdOps o Object Module)
    (top : Object → Option Module) (w : Module → JInt .u64 × JInt .u64),
    (∀ x, ops.objectTopModule x = pure (top x)) → (∀ m, ops.registry.moduleBuildIdWords m = pure (w m)) →
    ∀ x, object_build_id o ops x =
      pure ((top x).map fun m => JInt.wrap .u128 ((w m).1.val * (2 ^ 64 : Int) + (w m).2.val))

/-- A content-tracked directory include whose listing hash (`join(readdir(dir))`, the directory's
"content" per the `include_dependency` docstring) is unchanged is not stale. A stat stored by the
header parser is the directory's current one. -/
def DirectoryIncludeContentOnly : Prop :=
  ∀ (X Y E D CI CF V Stream : Type) (o : LOps X Y E D CI CF V) (ops : IncludeStalenessOps o Stream)
    st fixup isFile fileHash dirHash, PureIncludeFs o ops st fixup isFile fileHash dirHash →
    ∀ (inc : CacheHeaderIncludes) cachefile reasons,
      ¬ (lit "@depot" ++ ops.io.pathsep).isPrefixOf inc.filename = true →
      (st inc.filename).isPath = true → (st inc.filename).isDirectory = true →
      (∀ s, inc.stat = some s → s = st inc.filename) →
      include_mtime_recorded inc.mtime = false → dirHash inc.filename = inc.hash →
      AllOk o (any_includes_stale o ops [inc] cachefile reasons) (fun r => r.1 = false)

/-! ## Proofs -/

theorem anyIncludesStaleSound_proven : AnyIncludesStaleSound := by
  intro X Y E D CI CF V Stream o ops st fixup isFile fileHash dirHash hfs Pre InStore InStdlib hsw hstore hstdlib includes cachefile reasons
  exact sound o ops st fixup isFile fileHash dirHash hfs Pre InStore InStdlib hsw hstore hstdlib includes cachefile reasons

theorem staleCachefileRejects_proven : StaleCachefileRejects := by
  intro X Y E D CI CF V Stream Mod Reason PrefValue o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp
  refine ⟨fun h => t_header o ops _ _ _ _ _ _ _ _ _ _ _ h,
    fun h => t_flags o ops _ _ _ _ _ _ _ _ _ _ _ h,
    fun hcp h h2 h3 => t_prefs o ops _ _ _ _ _ _ _ _ _ _ _ hcp h h2 h3,
    fun hvc hspl h => t_checksums o ops _ _ _ _ _ _ _ _ _ _ _ hvc (hspl ▸ h),
    fun hsc hk h => t_includes o ops _ _ _ _ _ _ _ _ _ _ _ hsc hk
      (fun incs => ∀ cf r, AllOk o (any_includes_stale o ops.includes incs cf r) (·.1 = true))
      (fun _ _ _ hb => (hk.includes _ _ _).and (hb _ _)) fun st cf => (hk.parse st cf).and (h st cf),
    fun hsc hk ab fx h1 h2 h3 => t_srcpath o ops _ _ _ _ _ _ _ _ _ _ _ hsc hk ab fx
      (fun p => (hk.abspath p).and (h1 p)) (fun p => (hk.fixup p).and (h2 p)) fun st cf => (hk.parse st cf).and (h3 st cf),
    fun h rf' vc' => modspec_stale o ops modspec cachefile ig rf' reasons vc' (fun flags =>
      t_header o ops _ _ _ _ _ _ _ _ _ _ _ h),
    fun hsc h => t_syntax o ops _ _ _ _ _ _ _ _ _ _ _ hsc h⟩

theorem staleCachefileBuildId_proven : StaleCachefileBuildId := by
  intro X Y E D CI CF V Stream Mod Reason PrefValue o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp
  exact t_buildid o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp

theorem cacheFlagsRoundTrip_proven : CacheFlagsRoundTrip := by
  intro X Y E D CI CF V o cov err hconv cf hd hc hp coverage
  exact cacheflag_roundtrip o cov err hconv cf hd hc hp coverage

theorem maybeLoadedPrecompileSpec_proven : MaybeLoadedPrecompileSpec := by
  intro X Y E D CI CF V Mod o ops w hw key mods buildid hl s
  unfold maybe_loaded_precompile
  simp only [hl, pure_bind]
  cases mods with
  | none => exact withLock_pure_run o _ s
  | some ms =>
    simp only [maybeLoaded_loop o ops w hw buildid ms]
    exact withLock_pure_run o _ s

theorem objectBuildIdSpec_proven : ObjectBuildIdSpec := by
  intro X Y E D CI CF V Object Module o ops top w htop hw x
  exact object_build_id_spec o ops top w htop hw x

theorem directoryIncludeContentOnly_proven : DirectoryIncludeContentOnly := by
  intro X Y E D CI CF V Stream o ops st fixup isFile fileHash dirHash hfs inc cachefile reasons hdepot hpath hdir
    hstat hrec hhash
  have hs : incStat st inc = st inc.filename := by
    unfold incStat
    cases h : inc.stat with
    | none => rfl
    | some s => exact hstat s h
  refine precise o ops st fixup isFile fileHash dirHash hfs [inc] cachefile reasons fun i hi => ?_
  obtain rfl : i = inc := by simpa using hi
  refine ⟨hdepot, by rw [hs]; exact hpath, fun h => by simp [hrec] at h, fun _ => ⟨fun h => ?_, ?_⟩⟩
  · rw [hs, hdir] at h; cases h
  · rw [hs, hdir]; exact hhash

open JuliaLean.Registry

def entries : List Entry := [
  { id := "compiler-loading-any-includes-stale-sound", juliaFile := "base/loading.jl"
    juliaFns := ["any_includes_stale(includes::Vector{CacheHeaderIncludes}, cachefile::String, reasons)"]
    statement := "any_includes_stale reports a cache fresh only if every include dependency is resolved and either is a relocated stdlib file that startswith(Sys.STDLIB) accepted, or exists with an mtime within the tolerance (mtime-tracked), or has the recorded size (unless it is a directory) and either the recorded content hash or is read-only and accepted by in_package_store or in_stdlib (content-tracked)."
    source := "base/loading.jl:5145-5199 (never accept a stale cache)"
    status := .proven, prop := ``AnyIncludesStaleSound, thm := some ``anyIncludesStaleSound_proven
    notes := "File-system callees are pure functions of the path. startswith, in_package_store and in_stdlib are left to the model; the statement carries over whatever they guarantee when they answer true (Pre, InStore, InStdlib). The stdlib exemption accepts a relocated stdlib file without checking its content, as the code does." },
  { id := "compiler-loading-stale-cachefile-rejects", juliaFile := "base/loading.jl"
    juliaFns := ["stale_cachefile(modkey::PkgId, build_id::UInt128, modspec::PkgLoadSpec, cachefile::String)",
      "stale_cachefile(modspec::PkgLoadSpec, cachefile::String)", "isvalid_cache_header(f::IOStream)"]
    statement := "Every check of stale_cachefile is effective: when jl_read_verify_incremental_header, jl_match_cache_flags, stale_prefs (with check_prefs), checksums_invalid (with verify_checksums), any_includes_stale or the absolute source path (with stalecheck and no pinned build), or the header's syntax version (with stalecheck) reports a mismatch, the verdict is stale. The PkgLoadSpec method inherits the header check."
    source := "base/loading.jl:4354-4365, 5270-5495 (never accept a stale cache)"
    status := .proven, prop := ``StaleCachefileRejects, thm := some ``staleCachefileRejects_proven
    notes := "Each hypothesis says the callee reports a mismatch on every call that its input allows: no preferences, an empty include list and a skipped combined checksum never mismatch, so those rows ask for a header with preferences, for the parsed includes and for split checksums. cachewitness.lean has an instance of each row. The include and source-path rows also assume that no callee sets PRERESOLVED, because the pinned builds are now read from the state. Not stated: the checks inside loops (julia_version, dep_loaded_incompatible, dep_missing, dep_buildid_mismatch, dep_identity_changed, the coverage include and loaded-dependency checks), pkgid_mismatch, pkgimages_disabled, cpu_target and ocachefile_missing (walks for three of these did not finish within 3M heartbeats and were dropped); the AllOk loop lemma does not record that a particular element forced an early return. The acceptance direction is compiler-loading-stale-cachefile-accepts." },
  { id := "compiler-loading-stale-cachefile-buildid", juliaFile := "base/loading.jl"
    juliaFns := ["stale_cachefile(modkey::PkgId, build_id::UInt128, modspec::PkgLoadSpec, cachefile::String)"]
    statement := "A fresh verdict of stale_cachefile carries the requested build id whenever a nonzero build id was requested."
    source := "base/loading.jl:5421-5429"
    status := .proven, prop := ``StaleCachefileBuildId, thm := some ``staleCachefileBuildId_proven },
  { id := "compiler-loading-cacheflags-roundtrip", juliaFile := "base/loading.jl"
    juliaFns := ["_cacheflag_to_uint8(cf::CacheFlags)", "CacheFlags(f::UInt8, coverage::Integer)"]
    statement := "CacheFlags(_cacheflag_to_uint8(cf), coverage) recovers use_pkgimages, debug_level, check_bounds, inline and opt_level for fields in 0:3, so the flags the header parser reads are the ones the writer encoded."
    source := "base/loading.jl:2087-2094, 2012-2020 (header parsing inverts the writer)"
    status := .proven, prop := ``CacheFlagsRoundTrip, thm := some ``cacheFlagsRoundTrip_proven },
  { id := "compiler-loading-maybe-loaded-precompile", juliaFile := "base/loading.jl"
    juliaFns := ["maybe_loaded_precompile(key::PkgId, buildid::UInt128)"]
    statement := "maybe_loaded_precompile always returns, without changing the state, the first module of loaded_precompiles[key] whose build id is the requested one, and nothing when there is none."
    source := "base/loading.jl:3308-3316; the @assert at base/loading.jl:5440 relies on it"
    status := .proven, prop := ``MaybeLoadedPrecompileSpec, thm := some ``maybeLoadedPrecompileSpec_proven },
  { id := "compiler-loading-object-build-id", juliaFile := "base/loading.jl"
    juliaFns := ["object_build_id(obj)"]
    statement := "object_build_id returns nothing when the object has no top module and that module's build id otherwise."
    source := "base/loading.jl:4306-4312"
    status := .proven, prop := ``ObjectBuildIdSpec, thm := some ``objectBuildIdSpec_proven },
  { id := "compiler-loading-dir-include-size", juliaFile := "base/loading.jl"
    juliaFns := ["any_includes_stale(includes::Vector{CacheHeaderIncludes}, cachefile::String, reasons)",
      "_include_dependency!(dep_list, track_dependencies, mod, _path, track_content, path_may_be_dir)"]
    statement := "A content-tracked directory include whose content (join(readdir(dir))) is unchanged is not stale."
    source := "base/loading.jl:3021-3027 (include_dependency docstring: the content of a directory equals join(readdir(path)))"
    status := .proven, prop := ``DirectoryIncludeContentOnly, thm := some ``directoryIncludeContentOnly_proven
    issue := "https://github.com/JuliaLang/julia/pull/65328"
    notes := "Refuted at f755f49a9e41, where the directory's st_size was compared before the listing hash. JuliaLang/julia#65328 skips the size check for directories. The hypothesis on the stored stat is new: the header parser now passes its depot lookup stat on." }
]

end JuliaLean.Proofs.base.loading.Cachefile
