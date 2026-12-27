import JuliaLean.Registry.Types
import JuliaLean.src.gf_cache_c
import JuliaLean.Proofs.src.typemap_c

/-!
Properties of the dispatch caches of `src/gf.c`.
-/

namespace JuliaLean.Proofs.src.gf_cache_c

open JuliaLean.C JuliaLean.C.GfCache JuliaLean.Registry JuliaLean.Proofs.src.typemap_c

/-! ### `call_cache` -/

/-- A hit in `call_cache` is one of the entries that were read. Its signature has exactly the types of the
function and of the arguments (`==` on types is `===`), and the world is in its range. -/
def CallCacheHit : Prop :=
  ∀ (slots : List (Option TypemapEntry)) (F : Val) (args : List Val) (world : Nat) (e : TypemapEntry),
    callCacheLookup slots F args world = some e →
    some e ∈ slots ∧ Live world e ∧ e.sig.nparams = args.length + 1 ∧
    (typeOf F == e.sig.params[0]!) = true ∧
    ∀ i < args.length, (typeOf args[i]! == e.sig.params[i + 1]!) = true

theorem callCacheHit_proven : CallCacheHit := by
  intro slots F args world e h
  obtain ⟨o, ho, h⟩ := List.exists_of_findSome?_eq_some h
  cases o with
  | none => cases h
  | some e' =>
    simp only [Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hn, hm⟩, h1⟩, h2⟩, rfl⟩ := h
    unfold sigMatchFast at hm
    split at hm
    · cases hm
    · rename_i h0
      refine ⟨ho, ⟨h1, h2⟩, hn.symm, by simpa only [bne, Bool.not_eq_true', Bool.not_eq_false] using h0, ?_⟩
      intro i hi
      have := List.all_eq_true.1 hm (i + 1) (List.mem_range'_1.2 (by omega))
      simpa only [Nat.add_sub_cancel] using this

/-! ### Guard signatures -/

/-- `m` does not need a guard: it is the cached method, or the cached method beats it. -/
def Beaten (definition : Method) (m : Method) : Prop :=
  m.uid = definition.uid ∨ methodMorespecificRecorded definition m = true

theorem guardLoop_covers (ops : GfOps) (d : Method) (ms : List MethodMatch) (gs : List Val) :
    Post (guardLoop ops d ms gs) fun r => ∀ gs', r = some gs' →
      (∀ g ∈ gs, g ∈ gs') ∧ ∀ m ∈ ms, Beaten d m.method ∨
        (m.fullyCovers = false ∧ ∃ g ∈ gs', g = m.specTypes ∨ g = m.method.sig) := by
  induction ms generalizing gs with
  | nil => exact post_pure (by rintro _ ⟨⟩; simp)
  | cons m ms ih =>
    unfold guardLoop
    refine post_ite (fun hb => ?_) fun _ => post_ite (fun _ => post_pure (by simp)) fun hc => ?_
    · refine (ih gs).mono fun r h gs' e => ⟨(h gs' e).1, fun m' hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inl (by simpa [Beaten] using hb)
      · exact (h gs' e).2 m' hm
    · refine post_bind' fun b => ?_
      dsimp only
      refine post_ite (fun _ => post_pure (by simp)) fun _ => (ih _).mono fun r h gs' e => ?_
      obtain ⟨h1, h2⟩ := h gs' e
      refine ⟨fun g hg => h1 g (List.mem_append_left _ hg), fun m' hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · refine .inr ⟨by simpa using hc, _, h1 _ (List.mem_append_right _ (.head _)), ?_⟩
        cases b <;> simp
      · exact h2 m' hm

/-- If `recache_method` caches the wide signature, every matching method `m` that the cached method does not
beat has a guard: a call that the cache entry serves is not in the intersection with `m`, or not in the
signature of `m`. The entry may be in any map that the lookup by argument values searches. -/
def GuardsCoverEveryCase : Prop :=
  ∀ (ops ops' : GfOps) (definition : Method) (matched : List MethodMatch) (guards : List Val) (s s' : Nat)
    (n : Nat) (T : Types) (cache : Typemap) (arg1 : Val) (args : List Val) (nargs offs world t t' : Nat)
    (e : TypemapEntry),
    (guardLoop ops definition matched []).run s = .ok (some guards, s') → e.guardsigs = guards →
    (jlTypemapAssocExact n T ops' cache arg1 args nargs offs world).run t = .ok (some e, t') →
    ∀ m ∈ matched, Beaten definition m.method ∨
      (m.fullyCovers = false ∧
        (Gives (ops'.tuple1Isa arg1 args nargs m.specTypes) false ∨
         Gives (ops'.tuple1Isa arg1 args nargs m.method.sig) false))

theorem guardsCoverEveryCase_proven : GuardsCoverEveryCase := by
  intro ops ops' d ms gs s s' n T cache arg1 args nargs offs world t t' e hg he hl m hm
  have hs := (lookupByValuesSound_proven n T ops' cache arg1 args nargs offs world t t' e hl).2.2.2
  refine ((guardLoop_covers ops d ms [] s _ s' hg gs rfl).2 m hm).imp id fun ⟨hc, g, hgs, hg⟩ => ⟨hc, ?_⟩
  have := hs g (he ▸ hgs)
  rcases hg with rfl | rfl
  · exact .inl this
  · exact .inr this

/-! ### World ranges -/

/-- `cache_insert` never makes an entry valid in a world where the match is not. The entry stays open only
if the match is, and if no world was added since `current_world`. -/
def CacheEntryWorldRange : Prop :=
  ∀ maxValid currentWorld later : Nat,
    cacheEntryMaxWorld maxValid currentWorld later ≤ maxValid ∧
    (currentWorld < cacheEntryMaxWorld maxValid currentWorld later →
      maxValid = worldMax ∧ later = currentWorld)

theorem cacheEntryWorldRange_proven : CacheEntryWorldRange := by
  intro m c l
  unfold cacheEntryMaxWorld
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨by omega, fun _ => h⟩
  · omega

/-! ### Static parameters -/

/-- If `need_copy_to_mi_cache` lets a MethodInstance serve calls of a wider signature, the MethodInstance has
a value for every static parameter. Without one, a call that determines the parameter gets the wrong code.
`jl_recache_method_by_type` asks for this as well, `promote_cache_method` does not. -/
def SharedCodeHasSparams : Prop :=
  ∀ (n : Nat) (T : Types) (sparams newSparams : List SParam) (s s' : Nat),
    (sharesSparams n T sparams newSparams).run s = .ok (true, s') → allDetermined newSparams = true

theorem sharedCodeHasSparams_refuted : ¬SharedCodeHasSparams := fun h =>
  absurd (h 0 default [.undetermined default] [.undetermined default] 0 0 rfl) (by decide)

/-- Registry entries of the dispatch caches of `src/gf.c`. -/
def entries : List Entry := [
  { id := "gf-call-cache-hit", juliaFile := "src/gf.c",
    juliaFns := ["jl_lookup_generic_", "sig_match_fast"],
    statement := "An entry that call_cache serves has exactly the types of the function and of all arguments as its signature, as many of them as the call, and is valid in the world of the call.",
    source := "invariant (call_cache is shared by all call sites and is indexed by a hash)",
    status := .proven, prop := ``CallCacheHit, thm := some ``callCacheHit_proven,
    notes := "== on types stands for the pointer comparison of C." },
  { id := "gf-cache-guards-cover", juliaFile := "src/gf.c",
    juliaFns := ["recache_method", "jl_typemap_assoc_exact"],
    statement := "If recache_method caches a wide signature with guards, then for every matching method that the cached method does not beat, a call that the entry serves is outside the intersection with this method, or outside its signature.",
    source := "invariant (src/gf.c, the comment on guardsigs in recache_method)",
    status := .proven, prop := ``GuardsCoverEveryCase, thm := some ``guardsCoverEveryCase_proven,
    notes := "Takes the list of ml_matches as given: that it has every overlapping method is not shown here." },
  { id := "gf-cache-entry-world-range", juliaFile := "src/gf.c",
    juliaFns := ["cache_insert"],
    statement := "A cache entry never gets a larger world than its match allows. It is valid beyond the current world only if the match is unlimited and no world was added in between.",
    source := "invariant (each cache entry is right in its whole world range)",
    status := .proven, prop := ``CacheEntryWorldRange, thm := some ``cacheEntryWorldRange_proven },
  { id := "gf-cache-shares-undetermined-sparam", juliaFile := "src/gf.c",
    juliaFns := ["promote_cache_method", "need_copy_to_mi_cache"],
    statement := "need_copy_to_mi_cache lets a MethodInstance serve the calls of a wider signature only if it has a value for every static parameter, since other calls of this signature can determine the parameter.",
    source := "invariant (static parameters depend on the arguments, not on earlier calls)",
    status := .refuted, prop := ``SharedCodeHasSparams, thm := some ``sharedCodeHasSparams_refuted,
    issue := "none found",
    notes := "g(x::Union{Type{T}, Type{Type{Type{Int}}}}) where {T<:Number}: after g(Type{Type{Int}}), T is undetermined in g(Int) too." }]

end JuliaLean.Proofs.src.gf_cache_c
