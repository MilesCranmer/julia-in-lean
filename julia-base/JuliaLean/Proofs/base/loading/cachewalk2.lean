import JuliaLean.Proofs.base.loading.cachewalk

/-! Walks over `stale_cachefile`: include dependencies and the source path. -/

set_option linter.unusedSimpArgs false
namespace JuliaLean.Proofs.base.loading.Cachefile
open JuliaLean JuliaLean.base.loading
variable {X Y E D CI CF V : Type}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem t_includes {Stream Mod Reason PrefValue : Type} (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) modkey wanted modspec cachefile ig rf reasons sc vc spl cp (hsc : sc = true)
    (hk : CalleesKeep NoPins o ops)
    (Bad : List CacheHeaderIncludes → Prop)
    (hint1 : ∀ incs cf r, Bad incs → AllOkIn NoPins o (any_includes_stale o ops.includes incs cf r) (·.1 = true))
    (hint2 : ∀ st cf, AllOkIn NoPins o (parse_cache_header o ops.io st cf) (fun h => Bad h.includes)) :
    AllOkIn NoPins o (stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp) (fun d => d.stale = true) := by
  unfold stale_cachefile
  repeat' walk_in

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem t_srcpath {Stream Mod Reason PrefValue : Type} (o : LOps X Y E D CI CF V)
    (ops : CacheStalenessOps o Stream Mod Reason PrefValue) modkey wanted modspec cachefile ig rf reasons sc vc spl cp (hsc : sc = true)
    (hk : CalleesKeep NoPins o ops) (ab fx : Bytes → Bytes)
    (hint1 : ∀ p, AllOkIn NoPins o (abspath o p) (· = ab p))
    (hint2 : ∀ p, AllOkIn NoPins o (ops.fixupStdlibPath p) (· = fx p))
    (hint3 : ∀ st cf, AllOkIn NoPins o (parse_cache_header o ops.io st cf) (fun h => ∀ inc, h.includes.head? = some inc →
      ab inc.filename ≠ ab modspec.path ∧ ab (fx inc.filename) ≠ ab modspec.path)) :
    AllOkIn NoPins o (stale_cachefile o ops modkey wanted modspec cachefile ig rf reasons sc vc spl cp) (fun d => d.stale = true) := by
  unfold stale_cachefile
  repeat' walk_in

end JuliaLean.Proofs.base.loading.Cachefile
