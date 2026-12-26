import JuliaLean.Proofs.base.loading.cachewalk

/-! Walks over `stale_cachefile`: syntax version and build id. -/

set_option linter.unusedSimpArgs false
namespace JuliaLean.Proofs.base.loading.Cachefile
open JuliaLean JuliaLean.base.loading
variable {X Y E D CI CF V : Type}

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t_syntax {Stream Mod Reason PrefValue : Type} (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) modkey wanted modspec cachefile ig rf reasons sc vc spl cp (hsc : sc = true)
    (hint1 : ∀ st cf, AllOk o (parse_cache_header o ops.io st cf) (·.syntaxVersion ≠ cache_edition modspec.julia_edition)) :
    AllOk o (stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp) (fun d => d.stale = true) := by
  unfold stale_cachefile
  repeat' walk_step

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem t_buildid {Stream Mod Reason PrefValue : Type} (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) modkey wanted modspec cachefile ig rf reasons sc vc spl cp :
    AllOk o (stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp)
      (fun d => d.stale = false → wanted.val ≠ 0 → d.buildId = wanted) := by
  unfold stale_cachefile
  repeat' walk_step

end JuliaLean.Proofs.base.loading.Cachefile
