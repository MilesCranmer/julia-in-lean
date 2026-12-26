import JuliaLean.Proofs.base.loading.cachewalk

/-! Walks over `stale_cachefile`: flags, header, preferences, checksums. -/

set_option linter.unusedSimpArgs false
namespace JuliaLean.Proofs.base.loading.Cachefile
open JuliaLean JuliaLean.base.loading
variable {X Y E D CI CF V : Type}

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t_flags {Stream Mod Reason PrefValue : Type} (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) modkey wanted modspec cachefile ig rf reasons sc vc spl cp
    (hint1 : ∀ a b, AllOk o (ops.jlMatchCacheFlags a b) (fun r => r.val = 0)) :
    AllOk o (stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp) (fun d => d.stale = true) := by
  unfold stale_cachefile
  repeat' walk_step

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t_header {Stream Mod Reason PrefValue : Type} (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) modkey wanted modspec cachefile ig rf reasons sc vc spl cp
    (hint1 : ∀ st, AllOk o (read_cache_header o ops.io st) (· = none)) :
    AllOk o (stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp) (fun d => d.stale = true) := by
  unfold stale_cachefile
  repeat' walk_step

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t_prefs {Stream Mod Reason PrefValue : Type} (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) modkey wanted modspec cachefile ig rf reasons sc vc spl cp (hcp : cp = true)
    (h : ∀ blob, blob ≠ [] → AllOk o (stale_prefs o ops.preferences blob) (· = true))
    (hint2 : ∀ st cf, AllOk o (parse_cache_header o ops.io st cf) (·.preferencesBlob ≠ []))
    (hint3 : ∀ st cf, AllOk o (_parse_cache_header o ops.io st cf) (·.preferencesBlob ≠ [])) :
    AllOk o (stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp) (fun d => d.stale = true) := by
  have hint1 : ∀ blob, blob ≠ [] → AllOk o (if cp = true then stale_prefs o ops.preferences blob else pure false) (· = true) := by
    subst hcp; exact h
  unfold stale_cachefile
  repeat' walk_step

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t_checksums {Stream Mod Reason PrefValue : Type} (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) modkey wanted modspec cachefile ig rf reasons sc vc spl cp (hvc : vc = true)
    (hint1 : ∀ st cf oc r, AllOk o (checksums_invalid_io o ops.io st cf oc r spl) (·.1 = true)) :
    AllOk o (stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp) (fun d => d.stale = true) := by
  unfold stale_cachefile
  repeat' walk_step

end JuliaLean.Proofs.base.loading.Cachefile
