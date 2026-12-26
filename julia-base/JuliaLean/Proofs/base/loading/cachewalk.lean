import JuliaLean.base.loading
import JuliaLean.Registry.Types

/-!
Run predicates (`AllOk`, `OkRunIn`, `AllOkIn`) for the `LM` monad of `base/loading.jl`, the pure
facts about `any_includes_stale`, and the `walk_step` and `walk_in` tactics. `cachefile.lean`
states the properties. The walks over `stale_cachefile` are in `cachewalk1.lean`,
`cachewalk2.lean` and `cachewalk3.lean`, because one file with all of them needs over 10 GB.
-/

set_option linter.unusedSimpArgs false
namespace JuliaLean.Proofs.base.loading.Cachefile
open JuliaLean JuliaLean.base.loading

variable {X Y E D CI CF V : Type}

/-- Every successful run of `x` returns a value satisfying `Q`. -/
def AllOk (o : LOps X Y E D CI CF V) {α : Type} (x : LM o α) (Q : α → Prop) : Prop :=
  ∀ s a s', (ExceptT.run x).run s = some (.ok a, s') → Q a

theorem allOk_pure (o : LOps X Y E D CI CF V) {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    AllOk o (pure a) Q := by
  intro s b s' hr
  simp [ExceptT.run, pure, ExceptT.pure, ExceptT.mk, StateT.run, StateT.pure] at hr
  obtain ⟨rfl, -⟩ := hr
  exact h

theorem run_bind (o : LOps X Y E D CI CF V) {α β : Type} (m : LM o α) (k : α → LM o β) (s) :
    (ExceptT.run (m >>= k)).run s = ((ExceptT.run m).run s).bind fun p => match p.1 with
      | .ok a => (ExceptT.run (k a)).run p.2
      | .error e => some (.error e, p.2) := by
  simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.run, StateT.bind, ExceptT.bindCont]
  cases (m s) with
  | none => rfl
  | some p => obtain ⟨r, s1⟩ := p; cases r <;> rfl

theorem allOk_bind (o : LOps X Y E D CI CF V) {α β : Type} {m : LM o α} {k : α → LM o β}
    {P : α → Prop} {Q : β → Prop} (hm : AllOk o m P) (hk : ∀ a, P a → AllOk o (k a) Q) :
    AllOk o (m >>= k) Q := by
  intro s b s' hr
  rw [run_bind] at hr
  cases h1 : (ExceptT.run m).run s with
  | none => simp [h1] at hr
  | some p =>
    obtain ⟨r, s1⟩ := p
    cases r with
    | error e => simp [h1] at hr
    | ok a =>
      simp only [h1, Option.bind] at hr
      exact hk a (hm s a s1 h1) s1 b s' hr

theorem allOk_ite (o : LOps X Y E D CI CF V) {α : Type} {c : Prop} [Decidable c] {t e : LM o α}
    {Q : α → Prop} (ht : c → AllOk o t Q) (he : ¬c → AllOk o e Q) : AllOk o (if c then t else e) Q := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h

theorem allOk_throw (o : LOps X Y E D CI CF V) {α : Type} {e : LErr E} {Q : α → Prop} :
    AllOk o (throw e) Q := by
  intro s b s' hr
  simp [ExceptT.run, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, StateT.run, StateT.pure, pure] at hr

/-- Every run of `x` from a state satisfying `I` returns normally (no exception, no divergence)
with a value satisfying `Q`, in a state that satisfies `I` again. Unlike `AllOk`, a function that
throws or diverges does not satisfy it. -/
def OkRunIn (I : World X D CI CF → Prop) (o : LOps X Y E D CI CF V) {α : Type} (x : LM o α)
    (Q : α → Prop) : Prop :=
  ∀ s, I s → ∃ a s', (ExceptT.run x).run s = some (.ok a, s') ∧ Q a ∧ I s'

/-- `OkRunIn` from any state. -/
abbrev OkRun (o : LOps X Y E D CI CF V) {α : Type} (x : LM o α) (Q : α → Prop) : Prop :=
  OkRunIn (fun _ => True) o x Q

theorem okRun_iff (o : LOps X Y E D CI CF V) {α : Type} (x : LM o α) (Q : α → Prop) :
    OkRun o x Q ↔ ∀ s, ∃ a s', (ExceptT.run x).run s = some (.ok a, s') ∧ Q a :=
  ⟨fun h s => let ⟨a, s', h1, h2, _⟩ := h s trivial; ⟨a, s', h1, h2⟩,
   fun h s _ => let ⟨a, s', h1, h2⟩ := h s; ⟨a, s', h1, h2, trivial⟩⟩

section
variable {I : World X D CI CF → Prop}

theorem okRun_pure (o : LOps X Y E D CI CF V) {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    OkRunIn I o (pure a) Q := fun s hs => ⟨a, s, rfl, h, hs⟩

theorem okRun_bind (o : LOps X Y E D CI CF V) {α β : Type} {m : LM o α} {k : α → LM o β}
    {P : α → Prop} {Q : β → Prop} (hm : OkRunIn I o m P) (hk : ∀ a, P a → OkRunIn I o (k a) Q) :
    OkRunIn I o (m >>= k) Q := by
  intro s hs
  obtain ⟨a, s1, h1, hp, hs1⟩ := hm s hs
  obtain ⟨b, s2, h2, hq, hs2⟩ := hk a hp s1 hs1
  refine ⟨b, s2, ?_, hq, hs2⟩
  rw [run_bind, h1]
  exact h2

theorem okRun_bind' (o : LOps X Y E D CI CF V) {α β : Type} {m : LM o α} {k : α → LM o β}
    {Q : β → Prop} (hm : OkRunIn I o m (fun a => OkRunIn I o (k a) Q)) : OkRunIn I o (m >>= k) Q :=
  okRun_bind o hm fun _ h => h

theorem okRun_mono (o : LOps X Y E D CI CF V) {α : Type} {m : LM o α} {P Q : α → Prop}
    (h : OkRunIn I o m P) (hpq : ∀ a, P a → Q a) : OkRunIn I o m Q := by
  intro s hs
  obtain ⟨a, s', h1, hp, hs'⟩ := h s hs
  exact ⟨a, s', h1, hpq a hp, hs'⟩

theorem okRun_ite (o : LOps X Y E D CI CF V) {α : Type} {c : Prop} [Decidable c] {t e : LM o α}
    {Q : α → Prop} (ht : c → OkRunIn I o t Q) (he : ¬c → OkRunIn I o e Q) :
    OkRunIn I o (if c then t else e) Q := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h

theorem okRun_throw (o : LOps X Y E D CI CF V) {α : Type} {e : LErr E} {Q : α → Prop} (h : False) :
    OkRunIn I o (throw e) Q := h.elim

theorem okRun_throwL (o : LOps X Y E D CI CF V) {α : Type} {e : LErr E} {Q : α → Prop} (h : False) :
    OkRunIn I o (throwL o e) Q := h.elim

/-- The state read by `getW` satisfies `I`. -/
theorem okRun_getW (o : LOps X Y E D CI CF V) : OkRunIn I o (getW o) I :=
  fun s hs => ⟨s, s, rfl, hs, hs⟩

end

theorem okRun_allOk (o : LOps X Y E D CI CF V) {α : Type} {m : LM o α} {Q : α → Prop}
    (h : OkRun o m Q) : AllOk o m Q := by
  intro s a s' hr
  obtain ⟨b, s'', h1, hq, -⟩ := h s trivial
  rw [h1] at hr
  cases hr
  exact hq

end JuliaLean.Proofs.base.loading.Cachefile

namespace JuliaLean.Proofs.base.loading.Cachefile
open JuliaLean JuliaLean.base.loading
variable {X Y E D CI CF V : Type}

theorem allOk_forIn {σ β : Type} (o : LOps X Y E D CI CF V) (xs : List σ) (init : β)
    (f : σ → β → LM o (ForInStep β)) (Inv Done : β → Prop) (Good : σ → Prop)
    (h0 : Inv init)
    (hf : ∀ x ∈ xs, ∀ b, Inv b → AllOk o (f x b) (fun r => match r with
      | .done b' => Done b'
      | .yield b' => Good x ∧ Inv b')) :
    AllOk o (forIn xs init f) (fun r => Done r ∨ ((∀ x ∈ xs, Good x) ∧ Inv r)) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil]
    exact allOk_pure o (Or.inr ⟨by simp, h0⟩)
  | cons x rest ih =>
    simp only [List.forIn_cons]
    refine allOk_bind o (hf x (by simp) init h0) ?_
    intro r hr
    cases r with
    | done b' => exact allOk_pure o (Or.inl hr)
    | yield b' =>
      obtain ⟨hg, hi⟩ := hr
      intro s a s' hrun
      rcases ih b' hi (fun y hy => hf y (by simp [hy])) s a s' hrun with hd | ⟨hall, hinv⟩
      · exact Or.inl hd
      · refine Or.inr ⟨?_, hinv⟩
        intro y hy
        simp at hy
        rcases hy with rfl | hy
        · exact hg
        · exact hall y hy

structure PureIncludeFs (o : LOps X Y E D CI CF V) {Stream : Type} (ops : IncludeStalenessOps o Stream)
    (st : Bytes → CacheFileStat) (fixup : Bytes → Bytes) (isFile : Bytes → Bool)
    (fileHash dirHash : Bytes → CacheU32) : Prop where
  stat : ∀ p, ops.io.statPath p = pure (st p)
  fixup : ∀ p, ops.fixupStdlibPath p = pure (fixup p)
  isFile : ∀ p, ops.io.isFile p = pure (isFile p)
  fileHash : ∀ p, ops.fileHash p = pure (fileHash p)
  dirHash : ∀ p, ops.directoryHash p = pure (dirHash p)
  log : ∀ m, ops.io.logDebug m = pure ()

theorem allOk_any (o : LOps X Y E D CI CF V) {α : Type} (m : LM o α) : AllOk o m (fun _ => True) :=
  fun _ _ _ _ => trivial

theorem mtime_not_stale_self (x : JuliaLean.base.float.FV .f64) (h : include_mtime_recorded x = true) :
    include_mtime_is_stale x x = false := by
  have hn : x.isnan = false := by
    revert h
    simp only [include_mtime_recorded, JuliaLean.base.float.le_float, JuliaLean.C.jlLeFloat, JuliaLean.Promotion.Fl.le,
      JuliaLean.Promotion.Fl.lt, JuliaLean.Promotion.Fl.eq]
    cases x.isnan <;> simp
  simp [include_mtime_is_stale, JuliaLean.base.float.eq_float, JuliaLean.C.jlEqFloat, JuliaLean.Promotion.Fl.eq, hn]

/-- The stat `any_includes_stale` uses: the one of the depot lookup if the header has it, else
`stat(path)`. -/
def incStat (st : Bytes → CacheFileStat) (inc : CacheHeaderIncludes) : CacheFileStat :=
  inc.stat.getD (st inc.filename)

def IncludeUnchanged {Stream : Type} (o : LOps X Y E D CI CF V) (io : CacheIOOps o Stream)
    (st : Bytes → CacheFileStat) (fileHash dirHash : Bytes → CacheU32) (inc : CacheHeaderIncludes) : Prop :=
  ¬ (lit "@depot" ++ io.pathsep).isPrefixOf inc.filename = true ∧ (incStat st inc).isPath = true ∧
  (include_mtime_recorded inc.mtime = true → (incStat st inc).mtime = inc.mtime) ∧
  (include_mtime_recorded inc.mtime = false →
    ((incStat st inc).isDirectory = false → (incStat st inc).size.val = inc.fsize.val) ∧
    (if (incStat st inc).isDirectory then dirHash inc.filename else fileHash inc.filename) = inc.hash)

theorem precise (o : LOps X Y E D CI CF V) {Stream : Type} (ops : IncludeStalenessOps o Stream)
    st fixup isFile fileHash dirHash (hfs : PureIncludeFs o ops st fixup isFile fileHash dirHash)
    (includes : List CacheHeaderIncludes) (cachefile : Bytes) (reasons : Option (AMap Bytes base.loading.JInt64))
    (hun : ∀ inc ∈ includes, IncludeUnchanged o ops.io st fileHash dirHash inc) :
    AllOk o (any_includes_stale o ops includes cachefile reasons) (fun r => r.1 = false) := by
  unfold any_includes_stale
  refine allOk_bind o (allOk_forIn o includes _ _ (fun b => b.1 = none) (fun _ => False) (fun _ => True) rfl ?_) ?_
  · intro inc hmem b hb
    obtain ⟨hdepot, hpath, hmt, hsz⟩ := hun inc hmem
    refine allOk_ite o (fun h => absurd h hdepot) fun _ => ?_
    generalize hS : incStat st inc = S at hpath hmt hsz
    cases h : inc.stat
    all_goals
      simp only [incStat, h, Option.getD_some, Option.getD_none] at hS
      simp only [pure_bind, hfs.stat, hS]
      clear hS h
      simp only [hpath, Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases hr : include_mtime_recorded inc.mtime = true
      · have hm := hmt hr
        simp only [hr, hm, mtime_not_stale_self _ hr, ite_true, ite_false, Bool.false_eq_true]
        exact allOk_pure o ⟨trivial, rfl⟩
      · have hr' : include_mtime_recorded inc.mtime = false := by simpa using hr
        obtain ⟨hs, hh⟩ := hsz hr'
        cases hdir : S.isDirectory <;>
          simp only [hdir, ite_true, ite_false, Bool.false_eq_true] at hh ⊢
        · simp only [hr', hs hdir, bne_self_eq_false, ite_false, Bool.false_eq_true, Bool.not_false, Bool.true_and]
          refine allOk_ite o (fun _ => allOk_bind o (allOk_any o _) fun trusted _ => allOk_ite o
            (fun _ => allOk_pure o ⟨trivial, rfl⟩) fun _ => ?_) fun _ => ?_ <;>
          · simp only [hfs.fileHash, pure_bind, hh, bne_self_eq_false, ite_false, Bool.false_eq_true]
            exact allOk_pure o ⟨trivial, rfl⟩
        · simp only [hr', hfs.dirHash, pure_bind, hh, bne_self_eq_false, ite_false, Bool.false_eq_true, Bool.not_true,
            Bool.false_and]
          exact allOk_pure o ⟨trivial, rfl⟩
  · intro b hb
    rcases hb with hb | ⟨-, hb⟩
    · exact hb.elim
    · simp only [hb]
      exact allOk_pure o rfl

def IncludeAccepted {Stream : Type} (o : LOps X Y E D CI CF V) (io : CacheIOOps o Stream)
    (st : Bytes → CacheFileStat) (fixup : Bytes → Bytes) (isFile : Bytes → Bool)
    (fileHash dirHash : Bytes → CacheU32) (Pre : Bytes → Bytes → Prop) (InStore InStdlib : Bytes → Prop)
    (inc : CacheHeaderIncludes) : Prop :=
  ¬ (lit "@depot" ++ io.pathsep).isPrefixOf inc.filename = true ∧
  (((incStat st inc).isPath = false ∧ fixup inc.filename ≠ inc.filename ∧ isFile (fixup inc.filename) = true ∧
      Pre (fixup inc.filename) o.STDLIB) ∨
   ((incStat st inc).isPath = true ∧
    (include_mtime_recorded inc.mtime = true → include_mtime_is_stale (incStat st inc).mtime inc.mtime = false) ∧
    (include_mtime_recorded inc.mtime = false →
      ((incStat st inc).isDirectory = false → (incStat st inc).size.val = inc.fsize.val) ∧
      ((((incStat st inc).isDirectory = false ∧
          base.int.and_int (io.fileMode (incStat st inc)) (JInt.wrap .u64 0o222) = JInt.wrap .u64 0) ∧
          (InStore inc.filename ∨ InStdlib inc.filename)) ∨
        (if (incStat st inc).isDirectory then dirHash inc.filename else fileHash inc.filename) = inc.hash))))

theorem sound (o : LOps X Y E D CI CF V) {Stream : Type} (ops : IncludeStalenessOps o Stream)
    st fixup isFile fileHash dirHash (hfs : PureIncludeFs o ops st fixup isFile fileHash dirHash)
    (Pre : Bytes → Bytes → Prop) (InStore InStdlib : Bytes → Prop)
    (hsw : ∀ a b, AllOk o (startswith o a b) (fun r => r = true → Pre a b))
    (hstore : ∀ p, AllOk o (in_package_store o p) (fun r => r = true → InStore p))
    (hstdlib : ∀ p, AllOk o (in_stdlib o p) (fun r => r = true → InStdlib p))
    (includes : List CacheHeaderIncludes) (cachefile : Bytes) (reasons : Option (AMap Bytes base.loading.JInt64)) :
    AllOk o (any_includes_stale o ops includes cachefile reasons)
      (fun r => r.1 = false → ∀ inc ∈ includes,
        IncludeAccepted o ops.io st fixup isFile fileHash dirHash Pre InStore InStdlib inc) := by
  unfold any_includes_stale
  refine allOk_bind o (allOk_forIn o includes _ _ (fun b => b.1 = none) (fun b => ∃ r, b.1 = some r ∧ r.1 = true)
    (IncludeAccepted o ops.io st fixup isFile fileHash dirHash Pre InStore InStdlib) rfl ?_) ?_
  · intro inc _ b hb
    refine allOk_ite o (fun _ => ?_) fun hdepot => ?_
    · simp only [hfs.log, pure_bind]; exact allOk_pure o ⟨_, rfl, rfl⟩
    unfold IncludeAccepted
    generalize hS : incStat st inc = S
    cases h : inc.stat
    all_goals
      simp only [incStat, h, Option.getD_some, Option.getD_none] at hS
      simp only [hfs.log, hfs.fileHash, hfs.dirHash, hfs.fixup, hfs.isFile, hfs.stat, hS, pure_bind]
      clear hS h
      refine allOk_ite o (fun hnp => ?_) fun hp => ?_
      · have hnp' : S.isPath = false := by simpa using hnp
        refine allOk_ite o (fun hne => ?_) fun _ => allOk_ite o (fun h => by simp at h)
          fun _ => allOk_pure o ⟨_, rfl, rfl⟩
        refine allOk_bind o (P := fun std => std = true → isFile (fixup inc.filename) = true ∧
          Pre (fixup inc.filename) o.STDLIB) ?_ fun std hstdP => ?_
        · exact allOk_ite o (fun hc s r s' h hr => ⟨hc, hsw _ _ s r s' h hr⟩)
            fun _ => allOk_pure o (fun h => by simp at h)
        · refine allOk_ite o (fun hstd => ?_) fun _ => allOk_pure o ⟨_, rfl, rfl⟩
          have hstd := hstdP hstd
          exact allOk_pure o ⟨⟨hdepot, Or.inl ⟨hnp', by simpa using hne, hstd.1, hstd.2⟩⟩, rfl⟩
      · have hp' : S.isPath = true := by simpa using hp
        refine allOk_ite o (fun hr => ?_) fun hr => ?_
        · refine allOk_ite o (fun _ => allOk_pure o ⟨_, rfl, rfl⟩) fun hm => ?_
          exact allOk_pure o ⟨⟨hdepot, Or.inr ⟨hp', fun _ => by simpa using hm, fun h => by simp_all⟩⟩, rfl⟩
        · have hr' : include_mtime_recorded inc.mtime = false := by simpa using hr
          refine allOk_ite o (fun _ => allOk_pure o ⟨_, rfl, rfl⟩) fun hs => ?_
          have hs' : S.isDirectory = false → S.size.val = inc.fsize.val := by
            intro hd; simpa [hd] using hs
          refine allOk_ite o (fun hro => ?_) fun _ => allOk_ite o (fun h => by simp at h) fun _ => ?_
          · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hro
            refine allOk_bind o (P := fun t => t = true → InStore inc.filename ∨ InStdlib inc.filename)
              ?_ fun trusted htP => ?_
            · exact allOk_bind o (hstore _) fun t ht => allOk_ite o
                (fun hc => allOk_pure o fun _ => Or.inl (ht hc))
                fun _ s r s' h hr => Or.inr (hstdlib _ s r s' h hr)
            · refine allOk_ite o (fun ht => ?_) fun _ => ?_
              · exact allOk_pure o ⟨⟨hdepot, Or.inr ⟨hp', fun h => by simp_all, fun _ => ⟨hs', Or.inl ⟨hro, htP ht⟩⟩⟩⟩, rfl⟩
              · refine allOk_ite o (fun hd => ?_) fun hd => ?_
                all_goals
                  refine allOk_ite o (fun _ => allOk_pure o ⟨_, rfl, rfl⟩) fun hne => ?_
                  exact allOk_pure o ⟨⟨hdepot, Or.inr ⟨hp', fun h => by simp_all, fun _ => ⟨hs', Or.inr (by simpa [hd] using hne)⟩⟩⟩, rfl⟩
          · refine allOk_ite o (fun hd => ?_) fun hd => ?_
            all_goals
              refine allOk_ite o (fun _ => allOk_pure o ⟨_, rfl, rfl⟩) fun hne => ?_
              exact allOk_pure o ⟨⟨hdepot, Or.inr ⟨hp', fun h => by simp_all, fun _ => ⟨hs', Or.inr (by simpa [hd] using hne)⟩⟩⟩, rfl⟩
  · intro b hb
    rcases hb with ⟨r, hr, hr1⟩ | ⟨hall, hb⟩
    · simp only [hr]
      exact allOk_pure o (fun h => by simp_all)
    · simp only [hb]
      exact allOk_pure o (fun _ => hall)
end JuliaLean.Proofs.base.loading.Cachefile

namespace JuliaLean.Proofs.base.loading.Cachefile
open JuliaLean JuliaLean.base.loading
variable {X Y E D CI CF V : Type}

theorem allOk_tryFinally (o : LOps X Y E D CI CF V) {α : Type} {body : LM o α} {c : LM o Unit}
    {Q : α → Prop} (h : AllOk o body Q) : AllOk o (tryFinallyL o body c) Q := by
  intro s a s' hr
  unfold tryFinallyL at hr
  simp only [ExceptT.run_mk] at hr
  revert hr
  cases h1 : ExceptT.run body s with
  | none => simp [bind, StateT.bind, h1, StateT.run]
  | some p =>
    obtain ⟨r, s1⟩ := p
    cases h2 : ExceptT.run c s1 with
    | none => simp [bind, StateT.bind, h1, h2, StateT.run]
    | some q =>
      obtain ⟨rc, s2⟩ := q
      cases rc <;> cases r <;> simp [bind, StateT.bind, h1, h2, StateT.run, pure, StateT.pure]
      intro ha _
      subst ha
      exact h _ _ _ h1

theorem allOk_tryCatch (o : LOps X Y E D CI CF V) {α : Type} {body : LM o α} {handler : LErr E → LM o α}
    {Q : α → Prop} (h : AllOk o body Q) (hh : ∀ e, AllOk o (handler e) Q) :
    AllOk o (tryCatchL o body handler) Q := by
  intro s a s' hr
  unfold tryCatchL at hr
  simp only [ExceptT.run_mk] at hr
  revert hr
  cases h1 : ExceptT.run body s with
  | none => simp [bind, StateT.bind, h1, StateT.run]
  | some p =>
    obtain ⟨r, s1⟩ := p
    cases r with
    | ok v =>
      simp [bind, StateT.bind, h1, StateT.run, pure, StateT.pure]
      intro ha _
      subst ha
      exact h _ _ _ h1
    | error e =>
      simp [bind, StateT.bind, h1, StateT.run]
      exact hh e s1 a s'

theorem allOk_forIn_early {σ R S : Type} (o : LOps X Y E D CI CF V) (xs : List σ) (init : Option R × S)
    (f : σ → Option R × S → LM o (ForInStep (Option R × S))) (QR : R → Prop)
    (h0 : ∀ r, init.1 = some r → QR r)
    (hf : ∀ x ∈ xs, ∀ b : Option R × S, (∀ r, b.1 = some r → QR r) →
      AllOk o (f x b) (fun st => ∀ r, st.value.1 = some r → QR r)) :
    AllOk o (forIn xs init f) (fun b => (∀ r, b.1 = some r → QR r) ∧ (xs = [] → b = init)) := by
  intro s a s' hr
  refine ⟨?_, fun hxs => ?_⟩
  · have := allOk_forIn o xs init f (fun b => ∀ r, b.1 = some r → QR r) (fun b => ∀ r, b.1 = some r → QR r)
      (fun _ => True) h0 (fun x hx b hb => by
        intro s1 a1 s2 h1
        have := hf x hx b hb s1 a1 s2 h1
        cases a1 <;> simp_all [ForInStep.value]) s a s' hr
    rcases this with h | ⟨_, h⟩ <;> exact h
  · subst hxs
    simp [List.forIn_nil, pure, ExceptT.run, ExceptT.pure, ExceptT.mk, StateT.run, StateT.pure] at hr
    exact hr.1.symm

theorem allOk_bind_and (o : LOps X Y E D CI CF V) {α β : Type} {m : LM o α} {k : α → LM o β}
    {P1 P2 : α → Prop} {Q : β → Prop} (hm : AllOk o m (fun a => P1 a ∧ P2 a))
    (hk : ∀ a, P1 a → P2 a → AllOk o (k a) Q) : AllOk o (m >>= k) Q :=
  allOk_bind o hm fun a h => hk a h.1 h.2

/-- Runs of `x` from a state satisfying `I` end in a state satisfying `I`, also when they throw,
and a normal result satisfies `Q`. -/
def AllOkIn (I : World X D CI CF → Prop) (o : LOps X Y E D CI CF V) {α : Type} (x : LM o α)
    (Q : α → Prop) : Prop :=
  ∀ s r s', I s → (ExceptT.run x).run s = some (r, s') → I s' ∧ ∀ a, r = .ok a → Q a

/-- `x` keeps the state property `I`, whether it returns or throws. -/
abbrev Keeps (I : World X D CI CF → Prop) (o : LOps X Y E D CI CF V) {α : Type} (x : LM o α) : Prop :=
  AllOkIn I o x (fun _ => True)

theorem AllOkIn.and {I : World X D CI CF → Prop} {o : LOps X Y E D CI CF V} {α : Type} {x : LM o α}
    {Q : α → Prop} (hk : Keeps I o x) (h : AllOk o x Q) : AllOkIn I o x Q :=
  fun s r s' hs hr => ⟨(hk s r s' hs hr).1, fun a ha => by subst ha; exact h s a s' hr⟩

section
variable {I : World X D CI CF → Prop}

theorem allOkIn_pure (o : LOps X Y E D CI CF V) {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    AllOkIn I o (pure a) Q := by
  intro s r s' hs hr
  simp [ExceptT.run, pure, ExceptT.pure, ExceptT.mk, StateT.run, StateT.pure] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hs, fun b hb => by cases hb; exact h⟩

theorem allOkIn_bind (o : LOps X Y E D CI CF V) {α β : Type} {m : LM o α} {k : α → LM o β}
    {P : α → Prop} {Q : β → Prop} (hm : AllOkIn I o m P) (hk : ∀ a, P a → AllOkIn I o (k a) Q) :
    AllOkIn I o (m >>= k) Q := by
  intro s r s' hs hr
  rw [run_bind] at hr
  cases h1 : (ExceptT.run m).run s with
  | none => simp [h1] at hr
  | some p =>
    obtain ⟨r1, s1⟩ := p
    obtain ⟨hs1, hp⟩ := hm s r1 s1 hs h1
    cases r1 with
    | error e =>
      simp [h1] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hs1, fun a h => by cases h⟩
    | ok a =>
      simp only [h1, Option.bind] at hr
      exact hk a (hp a rfl) s1 r s' hs1 hr

theorem allOkIn_bind_and (o : LOps X Y E D CI CF V) {α β : Type} {m : LM o α} {k : α → LM o β}
    {P1 P2 : α → Prop} {Q : β → Prop} (hm : AllOkIn I o m (fun a => P1 a ∧ P2 a))
    (hk : ∀ a, P1 a → P2 a → AllOkIn I o (k a) Q) : AllOkIn I o (m >>= k) Q :=
  allOkIn_bind o hm fun a h => hk a h.1 h.2

theorem allOkIn_throw (o : LOps X Y E D CI CF V) {α : Type} {e : LErr E} {Q : α → Prop} :
    AllOkIn I o (throw e : LM o α) Q := by
  intro s r s' hs hr
  simp [ExceptT.run, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, StateT.run, StateT.pure, pure] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hs, fun a h => by cases h⟩

theorem allOkIn_throwL (o : LOps X Y E D CI CF V) {α : Type} {e : LErr E} {Q : α → Prop} :
    AllOkIn I o (throwL o e : LM o α) Q := allOkIn_throw o

theorem allOkIn_throwL_bind (o : LOps X Y E D CI CF V) {α β : Type} {e : LErr E} {k : α → LM o β}
    {Q : β → Prop} : AllOkIn I o (throwL o e >>= k) Q :=
  allOkIn_bind o (P := fun _ => False) (allOkIn_throwL o) fun _ h => h.elim

theorem allOkIn_pure_bind (o : LOps X Y E D CI CF V) {α β : Type} {a : α} {k : α → LM o β}
    {Q : β → Prop} (h : AllOkIn I o (k a) Q) : AllOkIn I o (pure a >>= k) Q := by
  rw [pure_bind]; exact h

theorem allOkIn_andM (o : LOps X Y E D CI CF V) {a : Bool} {y : LM o Bool} (h : Keeps I o y) :
    Keeps I o (pure a <&&> y) := by
  cases a
  · exact allOkIn_pure_bind o (allOkIn_pure o trivial)
  · exact allOkIn_pure_bind o h

theorem allOkIn_getW (o : LOps X Y E D CI CF V) : AllOkIn I o (getW o) I := by
  intro s r s' hs hr
  have hr' : (some (.ok s, s) : Option (Except (LErr E) (World X D CI CF) × World X D CI CF)) = some (r, s') := hr
  cases hr'
  exact ⟨hs, fun a h => by cases h; exact hs⟩

theorem allOkIn_ite (o : LOps X Y E D CI CF V) {α : Type} {c : Prop} [Decidable c] {t e : LM o α}
    {Q : α → Prop} (ht : c → AllOkIn I o t Q) (he : ¬c → AllOkIn I o e Q) :
    AllOkIn I o (if c then t else e) Q := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h

theorem allOkIn_tryFinally (o : LOps X Y E D CI CF V) {α : Type} {body : LM o α} {c : LM o Unit}
    {Q : α → Prop} (h : AllOkIn I o body Q) (hc : Keeps I o c) :
    AllOkIn I o (tryFinallyL o body c) Q := by
  intro s r s' hs hr
  unfold tryFinallyL at hr
  simp only [ExceptT.run_mk] at hr
  revert hr
  cases h1 : ExceptT.run body s with
  | none => simp [bind, StateT.bind, h1, StateT.run]
  | some p =>
    obtain ⟨r1, s1⟩ := p
    obtain ⟨hs1, hp⟩ := h s r1 s1 hs h1
    cases h2 : ExceptT.run c s1 with
    | none => simp [bind, StateT.bind, h1, h2, StateT.run]
    | some q =>
      obtain ⟨rc, s2⟩ := q
      have hs2 := (hc s1 rc s2 hs1 h2).1
      cases rc <;> simp [bind, StateT.bind, h1, h2, StateT.run, pure, StateT.pure] <;>
        intro ha hb <;> subst ha <;> subst hb
      · exact ⟨hs2, fun a h => by cases h⟩
      · exact ⟨hs2, hp⟩

theorem allOkIn_tryCatch (o : LOps X Y E D CI CF V) {α : Type} {body : LM o α} {handler : LErr E → LM o α}
    {Q : α → Prop} (h : AllOkIn I o body Q) (hh : ∀ e, AllOkIn I o (handler e) Q) :
    AllOkIn I o (tryCatchL o body handler) Q := by
  intro s r s' hs hr
  unfold tryCatchL at hr
  simp only [ExceptT.run_mk] at hr
  revert hr
  cases h1 : ExceptT.run body s with
  | none => simp [bind, StateT.bind, h1, StateT.run]
  | some p =>
    obtain ⟨r1, s1⟩ := p
    obtain ⟨hs1, hp⟩ := h s r1 s1 hs h1
    cases r1 with
    | ok v =>
      simp [bind, StateT.bind, h1, StateT.run, pure, StateT.pure]
      intro ha hb
      subst ha; subst hb
      exact ⟨hs1, hp⟩
    | error e =>
      simp [bind, StateT.bind, h1, StateT.run]
      exact hh e s1 r s' hs1

theorem allOkIn_map (o : LOps X Y E D CI CF V) {α β : Type} {m : LM o α} {f : α → β}
    {P : α → Prop} {Q : β → Prop} (hm : AllOkIn I o m P) (hk : ∀ a, P a → Q (f a)) :
    AllOkIn I o (f <$> m) Q := by
  rw [map_eq_pure_bind]
  exact allOkIn_bind o hm fun a h => allOkIn_pure o (hk a h)

theorem allOkIn_forIn_early {σ R S : Type} (o : LOps X Y E D CI CF V) (xs : List σ) (init : Option R × S)
    (f : σ → Option R × S → LM o (ForInStep (Option R × S))) (QR : R → Prop)
    (h0 : ∀ r, init.1 = some r → QR r)
    (hf : ∀ x ∈ xs, ∀ b : Option R × S, (∀ r, b.1 = some r → QR r) →
      AllOkIn I o (f x b) (fun st => ∀ r, st.value.1 = some r → QR r)) :
    AllOkIn I o (forIn xs init f) (fun b => (∀ r, b.1 = some r → QR r) ∧ (xs = [] → b = init)) := by
  suffices h : ∀ init : Option R × S, (∀ r, init.1 = some r → QR r) →
      AllOkIn I o (forIn xs init f) (fun b => ∀ r, b.1 = some r → QR r) by
    cases xs with
    | nil => simp only [List.forIn_nil]; exact allOkIn_pure o ⟨h0, fun _ => rfl⟩
    | cons x rest =>
      intro s r s' hs hr
      obtain ⟨h1, h2⟩ := h init h0 s r s' hs hr
      exact ⟨h1, fun a ha => ⟨h2 a ha, fun hx => by cases hx⟩⟩
  clear h0 init
  induction xs with
  | nil => intro init h0; simp only [List.forIn_nil]; exact allOkIn_pure o h0
  | cons x rest ih =>
    intro init h0
    simp only [List.forIn_cons]
    refine allOkIn_bind o (hf x (by simp) init h0) fun st hst => ?_
    cases st with
    | done b => exact allOkIn_pure o hst
    | yield b => exact ih (fun y hy => hf y (by simp [hy])) b hst

end

macro "walk_leaf" : tactic => `(tactic| first
  | rfl
  | (intro r hr; cases hr; done)
  | (intro r hr; cases hr; rfl)
  | (intro h; cases h; done)
  | (simp_all; done)
  | (intros; simp_all; done)
  | (intro _ hw; revert ‹¬(($(Lean.mkIdent `wanted)).val != 0 && _ != $(Lean.mkIdent `wanted)) = true›;
      simp only [hw, bne_iff_ne, ne_eq, decide_true, Bool.true_and, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, Classical.not_not]; exact id))

/-- Wrapper for join-point lemmas in the context, so that `simp_all` leaves them alone. -/
def JpSpec (p : Prop) : Prop := p

open Lean Meta in
/-- The position of the monadic action in a run statement (`AllOk`, `AllOkIn` or `OkRunIn`); the
postcondition follows it. -/
def runActionIdx? (t : Expr) : Option Nat :=
  if t.isAppOfArity ``AllOk 11 then some 9
  else if t.isAppOfArity ``OkRunIn 12 || t.isAppOfArity ``AllOkIn 12 then some 10
  else none

open Lean Meta Elab Tactic in
/-- Handle a `have x := v; body` at the head of an `AllOk` goal. A function-valued monadic
join point gets a lemma `∀ args, AllOk o (x args) Q`, proved once; any other value is inlined.
A goal whose monadic action is a call of a local join point is closed by its lemma. -/
elab "jp_step" inl:("inline")? : tactic => do
  let inline := inl.isSome
  let g ← getMainGoal
  g.withContext do
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  let some (m, Q, mk) ← (do
      let args := tgt.getAppArgs
      if let some i := runActionIdx? tgt then
        let f := tgt.getAppFn
        pure (some (args[i]!, args[i + 1]!, fun (m' : Expr) => mkAppN f (args.set! i m')))
      else pure none) | throwError "jp_step: not an AllOk goal"
  let m := match m with
    | .app (.lam n t b bi) v => if t.isForall then Expr.letE n t v b true else (Expr.app (.lam n t b bi) v)
    | m => m
  if m.getAppFn.isLambda then
    let g' ← g.replaceTargetDefEq (mk m.headBeta)
    replaceMainGoal [g']
    return
  match m with
  | .letE n t v b _ =>
    let isJp ← forallTelescope t fun _ ret => do
      let ret ← whnfR ret
      pure (ret.getAppFn.isConstOf ``LM || ret.isAppOf ``ExceptT)
    -- A fact about the parsed header, its first include or the source checks must reach the join
    -- point, so inline it.
    let needsFacts ← if inline then pure false else forallTelescope t fun xs _ => xs.anyM fun x => do
      let ty ← inferType x
      pure (ty.isConstOf ``ParsedCacheHeader || ty.isConstOf ``CacheHeaderIncludes ||
        (ty.isAppOf ``Option && ty.appArg!.isAppOf ``AMap))
    if needsFacts then throwError "jp_step: join point that needs facts"
    if !isJp || !t.isForall then
      let g' ← g.replaceTargetDefEq (mk (b.instantiate1 v))
      replaceMainGoal [g']
    else if inline then
      let g' ← g.replaceTargetDefEq (.letE n t v (mk b) false)
      let (_, g'') ← g'.intro1P
      replaceMainGoal [g'']
    else
      let H ← withLocalDeclD n t fun jp => do
        let body ← forallTelescope t fun xs _ => do
          mkForallFVars xs (mk (mkAppN jp xs))
        mkLambdaFVars #[jp] body
      let hvTy ← forallTelescope t fun xs _ => do mkForallFVars xs (mk (v.beta xs))
      let hv ← mkFreshExprSyntheticOpaqueMVar hvTy (n.appendAfter "_def")
      let hbTy ← withLocalDeclD n t fun jp => do
        let hyp := mkApp (mkConst ``JpSpec) (H.beta #[jp])
        withLocalDeclD (n.appendAfter "_spec") hyp fun h => do
          mkForallFVars #[jp, h] (mk (b.instantiate1 jp))
      let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
      g.assign (mkAppN hb #[v, hv])
      replaceMainGoal [hv.mvarId!, hb.mvarId!]
  | _ =>
    let fn := m.getAppFn
    if !fn.isFVar then throwError "jp_step: no join point"
    if let some val ← fn.fvarId!.getValue? then
      let g' ← g.replaceTargetDefEq (mk (val.beta m.getAppArgs))
      replaceMainGoal [g']
      return
    let lctx ← getLCtx
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      unless ty.isAppOf ``JpSpec do continue
      let concl ← forallTelescope ty.appArg! fun _ c => pure c
      if let some i := runActionIdx? (← whnfR concl) then
        if (concl.getAppArgs[i]!).getAppFn == fn then
          let gs ← g.apply (mkFVar d.fvarId)
          replaceMainGoal gs
          return
    throwError "jp_step: no lemma for the join point"

open Lean Meta Elab Tactic in
/-- Case-split the `match` at the head of an `AllOk` goal: generalize the discriminants (keeping
equations), case on the first, and reduce the matcher. -/
elab "match_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  let some i := runActionIdx? tgt | throwError "match_step: not an AllOk goal"
  let m := tgt.getAppArgs[i]!
  let some app ← matchMatcherApp? m | throwError "match_step: not a match"
  let discrs := app.discrs
  let args : Array GeneralizeArg := discrs.map fun d =>
    { expr := d, xName? := some `d, hName? := some `hd }
  let (fvars, g) ← g.generalize args
  let subs ← g.cases fvars[0]!
  let mut out := []
  for sg in subs do
    let g := sg.mvarId
    let g' ← g.withContext do
      let t ← whnfR (← instantiateMVars (← g.getType))
      if let some i := runActionIdx? t then
        let a := t.getAppArgs
        match ← reduceMatcher? a[i]! with
        | ReduceMatcherResult.reduced e => g.replaceTargetDefEq (mkAppN t.getAppFn (a.set! i e))
        | _ => pure g
      else pure g
    out := out ++ [g']
  replaceMainGoal out

syntax "walk_step" : tactic
macro_rules | `(tactic| walk_step) => `(tactic| first
  | with_reducible intro _
  | (jp_step; next => (repeat' walk_step) <;> fail "jp spec failed")
  | jp_step inline
  | with_reducible_and_instances exact allOk_throw _
  | (with_reducible_and_instances apply allOk_pure); walk_leaf
  | with_reducible_and_instances apply allOk_tryFinally
  | ((with_reducible_and_instances apply allOk_tryCatch); intro _)
  | with_reducible_and_instances refine allOk_bind_and _ (allOk_forIn_early _ _ _ _ (fun (r : CacheStaleDecision _) => r.stale = true) (by simp) ?_) ?_
  | ((with_reducible_and_instances apply allOk_bind); first
      | ((with_reducible_and_instances apply $(Lean.mkIdent `hint1)) <;> assumption)
      | ((with_reducible_and_instances apply $(Lean.mkIdent `hint2)) <;> assumption)
      | ((with_reducible_and_instances apply $(Lean.mkIdent `hint3)) <;> assumption)
      | ((with_reducible_and_instances apply $(Lean.mkIdent `hint4)) <;> assumption)
      | exact allOk_any _ _)
  | ((with_reducible_and_instances apply allOk_ite) <;> intro _)
  | match_step
  | fail "walk stuck")

/-- No build is pinned: `pinned_builds()` is empty. -/
abbrev NoPins (s : World X D CI CF) : Prop := pinned_builds s = []

/-- What `stale_cachefile` calls keeps `I`. Used with `NoPins`: none of these functions sets
`PRERESOLVED`. -/
structure CalleesKeep {Stream Mod Reason PrefValue : Type} (I : World X D CI CF → Prop)
    (o : LOps X Y E D CI CF V) (ops : CacheStalenessOps o Stream Mod Reason PrefValue) : Prop where
  openRead : ∀ p, Keeps I o (ops.io.openRead p)
  close : ∀ st, Keeps I o (ops.io.close st)
  log : ∀ m, Keeps I o (ops.io.logDebug m)
  header : ∀ st, Keeps I o (read_cache_header o ops.io st)
  position : ∀ st, Keeps I o (ops.io.position st)
  readU8 : ∀ st, Keeps I o (ops.io.readU8 st)
  seek : ∀ st n, Keeps I o (ops.io.seek st n)
  coverage : ∀ a b, Keeps I o (match_cache_coverage o ops.coverage a b)
  currentRequest : ∀ a, Keeps I o (is_current_coverage_request o ops.coverage a)
  flagByte : ∀ f, Keeps I o (_cacheflag_to_uint8 o ops.coverage f)
  matchFlags : ∀ a b, Keeps I o (ops.jlMatchCacheFlags a b)
  plainCoverage : ∀ a b, Keeps I o (can_use_plain_coverage_cache o ops.coverage a b)
  parse : ∀ st p, Keeps I o (parse_cache_header o ops.io st p)
  parseRaw : ∀ st p, Keeps I o (_parse_cache_header o ops.io st p)
  tracked : ∀ a b, Keeps I o (path_is_tracked o ops.coverage a b)
  usePkgimages : Keeps I o ops.usePkgimages
  cloneTargets : ∀ t, Keeps I o (check_clone_targets o ops.cloneTargets t)
  objectPath : ∀ p, Keeps I o (ops.validation.objectCachePath p)
  isFile : ∀ p, Keeps I o (ops.io.isFile p)
  loadedPrecompile : ∀ p b, Keeps I o (maybe_loaded_precompile o ops.registry p b)
  rootModule : ∀ p, Keeps I o (maybe_root_module o ops.registry p)
  moduleBuildId : ∀ m, Keeps I o (module_build_id o ops.registry m)
  inSysimage : ∀ p, Keeps I o (ops.inSysimage p)
  locate : ∀ p, Keeps I o (ops.locatePackageLoadSpec p)
  plainAccepted : ∀ b, Keeps I o (plain_coverage_cache_accepted o ops.coverage b)
  abspath : ∀ p, Keeps I o (abspath o p)
  fixup : ∀ p, Keeps I o (ops.fixupStdlibPath p)
  identify : ∀ p n, Keeps I o (ops.identifyPackage p n)
  includes : ∀ incs p r, Keeps I o (any_includes_stale o ops.includes incs p r)
  checksums : ∀ st p oc r spl, Keeps I o (checksums_invalid_io o ops.io st p oc r spl)
  prefs : ∀ b, Keeps I o (stale_prefs o ops.preferences b)
  acceptPlain : ∀ b, Keeps I o (accept_plain_coverage_cache o ops.coverage b)

/-- Close a goal about one callee with the `CalleesKeep` hypothesis `hk`. -/
syntax "keep_leaf" : tactic
macro_rules | `(tactic| keep_leaf) => `(tactic| first
  | with_reducible_and_instances exact allOkIn_getW _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).usePkgimages
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).openRead _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).close _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).log _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).header _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).position _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).readU8 _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).seek _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).coverage _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).currentRequest _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).flagByte _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).matchFlags _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).plainCoverage _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).parse _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).parseRaw _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).tracked _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).cloneTargets _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).objectPath _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).isFile _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).loadedPrecompile _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).rootModule _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).moduleBuildId _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).inSysimage _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).locate _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).plainAccepted _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).abspath _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).fixup _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).identify _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).includes _ _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).checksums _ _ _ _ _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).prefs _
  | with_reducible_and_instances exact $(Lean.mkIdent `hk).acceptPlain _
  | with_reducible_and_instances exact allOkIn_map _ ($(Lean.mkIdent `hk).objectPath _) (fun _ _ => trivial))

syntax "walk_in" : tactic
macro_rules | `(tactic| walk_in) => `(tactic| first
  | with_reducible intro _
  | (jp_step; next => (repeat' walk_in) <;> fail "jp spec failed")
  | jp_step inline
  | with_reducible_and_instances exact allOkIn_throw _
  | with_reducible_and_instances exact allOkIn_throwL _
  | ((with_reducible_and_instances apply allOkIn_pure); walk_leaf)
  | with_reducible_and_instances apply allOkIn_tryFinally
  | with_reducible_and_instances refine allOkIn_tryCatch _ ?_ fun _ => ?_
  | with_reducible_and_instances exact allOkIn_throwL_bind _
  | with_reducible_and_instances apply allOkIn_pure_bind
  | with_reducible_and_instances apply allOkIn_andM
  | with_reducible_and_instances refine allOkIn_bind_and _ (allOkIn_forIn_early _ _ _ _ (fun (r : CacheStaleDecision _) => r.stale = true) (by simp) ?_) ?_
  | ((with_reducible_and_instances apply allOkIn_bind); first
      | ((with_reducible_and_instances apply $(Lean.mkIdent `hint1)) <;> assumption)
      | ((with_reducible_and_instances apply $(Lean.mkIdent `hint2)) <;> assumption)
      | ((with_reducible_and_instances apply $(Lean.mkIdent `hint3)) <;> assumption)
      | ((with_reducible_and_instances apply $(Lean.mkIdent `hint4)) <;> assumption)
      | keep_leaf)
  | ((with_reducible_and_instances apply allOkIn_ite) <;> intro _)
  | keep_leaf
  | match_step
  | with_reducible_and_instances refine allOkIn_bind (P := fun _ => True) _ ?_ ?_
  | fail "walk stuck")

end JuliaLean.Proofs.base.loading.Cachefile
