import JuliaLean.Proofs.src.module_c.Worlds

/-!
Implicit resolution terminates for any graph of `using`s, also with cycles, as long as the explicit
imports of that world do not form a cycle.
-/

namespace JuliaLean.Proofs.src.module_c.Termination

open JuliaLean.C.Module
open JuliaLean.Proofs.src.module_c (lookup_setAssoc lookup_append_other lookup_append_none)

/-- `m` started in `s` does not run out of budget, and a result has `Q`. -/
def Fin {α : Type} (s : St) (m : M α) (Q : α → St → Prop) : Prop :=
  match m s with
  | .ok a s' => Q a s'
  | .error e _ => e ≠ .outOfBudget

theorem Fin.bind {α β : Type} {s : St} {m : M α} {f : α → M β} {Q : β → St → Prop}
    (R : α → St → Prop) (h : Fin s m R) (h' : ∀ a s', R a s' → Fin s' (f a) Q) : Fin s (m >>= f) Q := by
  show Fin s (EStateM.bind m f) Q
  unfold Fin EStateM.bind at *
  cases e : m s with
  | ok a s' => rw [e] at h; exact h' a s' h
  | error x s' => rw [e] at h; exact h

theorem Fin.ite {α : Type} {s : St} {c : Prop} [Decidable c] {m m' : M α} {Q : α → St → Prop}
    (h : c → Fin s m Q) (h' : ¬c → Fin s m' Q) : Fin s (if c then m else m') Q := by
  split <;> simp_all

theorem Fin.mono {α : Type} {s : St} {m : M α} {Q Q' : α → St → Prop} (h : Fin s m Q)
    (hq : ∀ a s', Q a s' → Q' a s') : Fin s m Q' := by
  unfold Fin at *; split at h <;> simp_all

/-- The state while a resolution runs that started in `s₀`: the modules are the same, all bindings are in
`U`, and there is no new explicit import. -/
def Run (U : List BId) (s₀ s : St) : Prop :=
  s.mods = s₀.mods ∧ ∀ b v, s.find? b = some v → b ∈ U ∧
    ∀ p ∈ v.parts, p.kind.isExplicitImport = true → ∃ v₀, s₀.find? b = some v₀ ∧ p ∈ v₀.parts

variable {U : List BId} {s₀ : St}

theorem Run.other {s s' : St} (h : Run U s₀ s) (hm : s'.mods = s.mods) (hb : s'.bindings = s.bindings) :
    Run U s₀ s' := ⟨hm.trans h.1, fun b v hv => h.2 b v (by simpa [St.find?, hb] using hv)⟩

theorem fin_getBinding {s : St} (b : BId) :
    Fin s (getBinding b) (fun v s' => s' = s ∧ s.find? b = some v) := by
  unfold Fin getBinding
  cases e : s.find? b <;> simp

theorem fin_getMod {s : St} (m : Nat) : Fin s (getMod m) (fun v s' => s' = s ∧ s.mods[m]? = some v) := by
  unfold Fin getMod
  cases e : s.mods[m]? <;> simp

theorem fin_modifyBinding {s : St} (h : Run U s₀ s) {b : BId} {v : Binding} (hv : s.find? b = some v)
    {f : Binding → Binding}
    (hf : ∀ q ∈ (f v).parts, q ∈ v.parts ∨ q.kind.isExplicitImport = false) :
    Fin s (modifyBinding b f) (fun _ => Run U s₀) := by
  unfold modifyBinding
  refine Fin.bind _ (fin_getBinding b) ?_
  rintro u s' ⟨rfl, hu⟩
  rw [hv] at hu; cases hu
  refine ⟨h.1, fun b' u hu => ?_⟩
  simp only [St.find?, lookup_setAssoc] at hu
  split at hu
  · next hb =>
    subst hb
    rw [← St.find?, hv] at hu; cases hu
    refine ⟨(h.2 _ _ hv).1, fun p hp hk => ?_⟩
    rcases hf p hp with hp | hp
    · exact (h.2 _ _ hv).2 p hp hk
    · rw [hp] at hk; cases hk
  · exact h.2 b' u hu

theorem fin_allocBinding {s : St} (h : Run U s₀ s) {b : BId} (hb : b ∈ U) :
    Fin s (allocBinding b) (fun _ => Run U s₀) := by
  show Run U s₀ (match s.find? b with
    | some _ => s
    | none => { s with bindings := s.bindings ++ [(b, {})] })
  cases e : s.find? b with
  | some v => exact h
  | none =>
    refine ⟨h.1, fun b' v hv => ?_⟩
    by_cases hb' : b' = b
    · subst hb'
      rw [St.find?, lookup_append_none _ _ e] at hv
      cases hv; exact ⟨hb, by simp⟩
    · rw [St.find?, lookup_append_other hb'] at hv
      exact h.2 b' v hv

theorem mem_extendAt {l : List Part} {i m d : Nat} {q : Part} (h : q ∈ extendAt l i m d) :
    q ∈ l ∨ ∃ p, l[i]? = some p ∧ q = { p with minW := m } := by
  unfold extendAt at h
  split at h
  · next p hp =>
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact .inl (List.mem_of_mem_take h)
    · exact .inr ⟨p, hp, h⟩
    · exact .inl (List.mem_of_mem_drop h)
  · exact .inl h

theorem fin_resolved {s : St} (h : Run U s₀ s) (b : BId) (g : Gap) (r : Resolution)
    (hr : r.kind.isExplicitImport = false) :
    Fin s (implicitImportResolved b g r) (fun _ => Run U s₀) := by
  unfold implicitImportResolved
  dsimp only
  refine Fin.bind _ (fin_getBinding b) ?_
  rintro v s' ⟨rfl, hv⟩
  -- the two ways to change the chain
  have ins : ∀ (s : St), Run U s₀ s → s.find? b = some v → ∀ (c : Prop) [Decidable c]
      (P : Nat → Part) (f : Nat → Binding → Binding), (∀ i, (P i).kind = r.kind) →
      (∃ k, ∀ i, (f i v).parts = v.parts.take g.pos ++ P i :: v.parts.drop k) →
      Fin s (do
        let id ← freshId
        if c then pure none else do
          modifyBinding b (f id)
          pure (some (P id))) (fun _ => Run U s₀) := by
    intro s h hv c _ P f hP hf
    obtain ⟨k, hf⟩ := hf
    refine Fin.bind (fun _ s₁ => Run U s₀ s₁ ∧ s₁.find? b = some v) ⟨h.other rfl rfl, hv⟩ ?_
    rintro i s₁ ⟨h, hv⟩
    refine Fin.ite (fun _ => h) fun _ => ?_
    refine Fin.bind _ (fin_modifyBinding h hv fun q hq => ?_) fun _ _ h => h
    rw [hf i] at hq
    simp only [List.mem_append, List.mem_cons] at hq
    rcases hq with hq | rfl | hq
    · exact .inl (List.mem_of_mem_take hq)
    · exact .inr (by rw [hP]; exact hr)
    · exact .inl (List.mem_of_mem_drop hq)
  split
  · next prev hp =>
    have hp : v.parts[g.pos - 1]? = some prev := by
      split at hp
      · cases hp
      · exact hp
    refine Fin.bind (fun _ s₁ => Run U s₀ s₁ ∧ s₁.find? b = some v) ?_ ?_
    · show Run U s₀ _ ∧ _
      split
      · exact ⟨h, hv⟩
      · exact ⟨h.other rfl rfl, hv⟩
    rintro _ s₁ ⟨h, hv⟩
    refine Fin.ite (fun hsame => ?_) fun _ => ins s₁ h hv _ _ _ (fun _ => rfl) ⟨_, fun _ => rfl⟩
    have hk : prev.kind = r.kind := (of_decide_eq_true hsame).2.1
    have ext : ∀ (m d : Nat) (x : Option Part),
        Fin s₁ (do modifyBinding b fun v => { v with parts := extendAt v.parts (g.pos - 1) m d }; pure x)
          (fun _ => Run U s₀) := by
      intro m d x
      refine Fin.bind _ (fin_modifyBinding h hv fun q hq => ?_) fun _ _ h => h
      rcases mem_extendAt hq with hq | ⟨p, hq', rfl⟩
      · exact .inl hq
      · rw [hp] at hq'; cases hq'
        exact .inr (by show prev.kind.isExplicitImport = false; rw [hk]; exact hr)
    refine Fin.ite (fun _ => Fin.ite (fun _ => h) fun _ => ?_) fun _ =>
      ins s₁ h hv _ _ _ (fun _ => rfl) ⟨_, fun _ => rfl⟩
    split
    · exact Fin.ite (fun _ => ext _ _ _) fun _ => ext _ _ _
    · exact ext _ _ _
  · exact ins s' h hv _ _ _ (fun _ => rfl) ⟨_, fun _ => rfl⟩

/-- Follow explicit imports from `b` in the world `w`: each step lowers `rank`. -/
def Ranked (s₀ : St) (w : Nat) (rank : BId → Nat) : Prop :=
  ∀ b v p b', s₀.find? b = some v → p ∈ v.parts → p.minW ≤ w → w ≤ p.maxW →
    p.kind.isExplicitImport = true → p.restr = .binding b' → rank b' < rank b

theorem present_mem {w : Nat} : ∀ {l : List Part} {g : Gap} {p : Part},
    (getPartitionAux w l g).1 = some p → p ∈ l ∧ p.minW ≤ w ∧ w ≤ p.maxW
  | [], _, _, h => by simp [getPartitionAux] at h
  | x :: l, g, p, h => by
    unfold getPartitionAux at h
    split at h
    · split at h
      · cases h; exact ⟨by simp, by assumption, by assumption⟩
      · cases h
    · have := present_mem h; exact ⟨by simp [this.1], this.2⟩

theorem fin_chase {w : Nat} {rank : BId → Nat} (hr : Ranked s₀ w rank) (top : List BId) {s : St}
    (h : Run U s₀ s) : ∀ (fuel : Nat) (b : BId) (part : Option Part) (g : Gap) (lo hi : Nat), b ∈ U →
    (∀ p, part = some p → p.minW ≤ w ∧ w ≤ p.maxW ∧ ∃ v, s.find? b = some v ∧ p ∈ v.parts) →
    (fuel ≠ 0 ∧ ((∃ p, part = some p ∧ p.kind.isExplicitImport = true) → rank b < fuel)) →
    Fin s (chase top w fuel b part g lo hi) (fun c s' => s' = s ∧ c.b ∈ U) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; exact absurd rfl h.1
  | succ fuel ih =>
    intro b part g lo hi hb hp hf
    unfold chase
    split
    · exact ⟨rfl, hb⟩
    · next p =>
      refine Fin.ite (fun _ => ⟨rfl, hb⟩) fun _ => Fin.ite (fun _ => ⟨rfl, hb⟩) fun _ =>
        Fin.ite (fun _ => ⟨rfl, hb⟩) fun hk => ?_
      have hk : p.kind.isExplicitImport = true := by simpa using hk
      split
      · next b' hrs =>
        obtain ⟨p1, p2, v, hv, hpv⟩ := hp p rfl
        obtain ⟨v₀, hv₀, hpv₀⟩ := (h.2 _ _ hv).2 p hpv hk
        have hlt := hr b v₀ p b' hv₀ hpv₀ p1 p2 hk hrs
        have hle := hf.2 ⟨p, rfl, hk⟩
        refine Fin.bind _ (fin_getBinding b') ?_
        rintro u s' ⟨rfl, hu⟩
        refine ih _ _ _ _ _ (h.2 _ _ hu).1 (fun q hq => ?_) ⟨by omega, fun _ => by omega⟩
        have := present_mem hq
        exact ⟨this.2.1, this.2.2, u, hu, this.1⟩
      · simp [Fin, throw, throwThe, MonadExceptOf.throw, EStateM.throw]

def NoImport (r : Resolution) : Prop := r.kind.isExplicitImport = false

theorem noImport_update {t r : Resolution} (h : NoImport t) (h' : NoImport r) :
    NoImport (updateResolution t r) := by
  unfold updateResolution NoImport at *
  dsimp only
  repeat' split
  all_goals first | exact h | exact h' | rfl

theorem noImport_partition (p : Part) (b : BId) (f : Flags) (lo hi : Nat) :
    NoImport (resolutionOfPartition p b f lo hi) := by
  unfold resolutionOfPartition NoImport
  dsimp only
  split <;> rfl

def LoopNoImport (ls : LoopSt) : Prop := NoImport ls.imp ∧ NoImport ls.dep

theorem noImport_add (d : Bool) {ls : LoopSt} {r : Resolution} {lo hi : Nat} (h : LoopNoImport ls)
    (hr : NoImport r) :
    LoopNoImport (if d = true then ⟨ls.imp, updateResolution ls.dep r, lo, hi⟩
      else ⟨updateResolution ls.imp r, ls.dep, lo, hi⟩) := by
  split
  · exact ⟨h.1, noImport_update h.2 hr⟩
  · exact ⟨noImport_update h.1 hr, h.2⟩

/-- The recursive call is fine for each binding of `U`, if `top` is the stack. -/
def Rec (U : List BId) (s₀ : St) (top : List BId) (rec : BId → List BId → M Resolution) : Prop :=
  ∀ b ∈ U, ∀ s, Run U s₀ s → Fin s (rec b top) (fun r s' => Run U s₀ s' ∧ NoImport r)

theorem fin_source {rec : BId → List BId → M Resolution} {top : List BId} (hrec : Rec U s₀ top rec)
    (trust re : Bool) (flags : Flags) (u : Bool) (c : Chase) (ls : LoopSt) {s : St} (h : Run U s₀ s)
    (hb : c.b ∈ U) (hls : LoopNoImport ls) :
    Fin s (resolveSource rec top trust re flags u c ls) (fun ls s' => Run U s₀ s' ∧ LoopNoImport ls) := by
  unfold resolveSource
  dsimp only
  refine Fin.ite (fun _ => ⟨h, hls⟩) fun _ => Fin.ite (fun _ => ⟨h, hls⟩) fun _ =>
    Fin.ite (fun _ => ⟨h, hls⟩) fun _ => ?_
  refine Fin.bind (fun r? s' => Run U s₀ s' ∧ ∀ r, r? = some r → NoImport r) ?_ ?_
  · unfold sourceResolution
    split
    · refine Fin.bind _ (hrec c.b hb s h) ?_
      rintro r s' ⟨h, hr⟩
      exact Fin.ite (fun _ => ⟨h, by simp⟩) fun _ => ⟨h, by rintro _ ⟨⟩; exact hr⟩
    · exact ⟨h, by rintro _ ⟨⟩; exact noImport_partition _ _ _ _ _⟩
  · rintro r? s' ⟨h, hr⟩
    split
    · exact ⟨h, hls⟩
    · next r =>
      have hr : NoImport (if u = true then { r with reexported := true } else r) := by
        split <;> exact hr r rfl
      generalize (if u = true then { r with reexported := true } else r) = r' at *
      unfold addSource
      dsimp only
      refine Fin.ite (fun _ => ?_) fun _ => ⟨h, noImport_add _ hls hr⟩
      exact Fin.bind _ (fin_resolved h _ _ _ hr) fun _ _ h => ⟨h, noImport_add _ hls hr⟩

/-- All names of the resolution stay in `U`, and `K` bounds the rank of an explicit import. -/
structure Setup (U : List BId) (s₀ : St) (w K : Nat) (rank : BId → Nat) : Prop where
  ranked : Ranked s₀ w rank
  bound : ∀ b v, s₀.find? b = some v → rank b ≤ K
  closed : ∀ b ∈ U, ∀ (m : Nat) (v : Mod), s₀.mods[m]? = some v →
    ∀ u ∈ v.usings, (⟨u.mod, b.name⟩ : BId) ∈ U

theorem fin_using {w K : Nat} {rank : BId → Nat} (hs : Setup U s₀ w K rank)
    {rec : BId → List BId → M Resolution} {top : List BId} (hrec : Rec U s₀ top rec) (fuel : Nat)
    (hK : K < fuel) (name : Nat) (trust : Bool) (u : Using) (hu : (⟨u.mod, name⟩ : BId) ∈ U)
    (ls : LoopSt) {s : St} (h : Run U s₀ s) (hls : LoopNoImport ls) :
    Fin s (resolveUsing rec fuel name top w trust u ls)
      (fun ls s' => Run U s₀ s' ∧ LoopNoImport ls) := by
  unfold resolveUsing
  dsimp only
  refine Fin.ite (fun _ => ⟨h, hls⟩) fun _ => Fin.ite (fun _ => ⟨h, hls⟩) fun _ => ?_
  refine Fin.bind _ (fin_getMod u.mod) ?_
  rintro m s' ⟨rfl, _⟩
  have main : ∀ s, Run U s₀ s → Fin s (getBinding ⟨u.mod, name⟩ >>= fun x =>
      chase top w fuel ⟨u.mod, name⟩ (getPartitionIfPresent x.parts w).fst
        (getPartitionIfPresent x.parts w).snd (max ls.minW u.minW) (min ls.maxW u.maxW) >>= fun c =>
      if c.isDeleted = true then
        pure ({ imp := { ls.imp with sawCycle := true }, dep := { ls.dep with sawCycle := true },
                minW := c.minW, maxW := c.maxW } : LoopSt)
      else resolveSource rec top trust m.hasReexports
        (flagsAt (getPartitionIfPresent x.parts w).fst (getPartitionIfPresent x.parts w).snd)
        u.reexport c { ls with minW := c.minW, maxW := c.maxW })
      (fun ls s'' => Run U s₀ s'' ∧ LoopNoImport ls) := by
    intro s h
    refine Fin.bind _ (fin_getBinding _) ?_
    rintro x s₁ ⟨rfl, hx⟩
    refine Fin.bind _ (fin_chase hs.ranked top h fuel _ _ _ _ _ hu (fun p hp => ?_) ⟨by omega, ?_⟩) ?_
    · have := present_mem hp
      exact ⟨this.2.1, this.2.2, x, hx, this.1⟩
    · rintro ⟨p, hp, hk⟩
      obtain ⟨v₀, hv₀, _⟩ := (h.2 _ _ hx).2 p (present_mem hp).1 hk
      exact Nat.lt_of_le_of_lt (hs.bound _ _ hv₀) hK
    · rintro c s₂ ⟨rfl, hc⟩
      exact Fin.ite (fun _ => ⟨h, hls⟩) fun _ => fin_source hrec _ _ _ _ _ _ h hc hls
  refine Fin.bind (fun _ s => s = s') rfl ?_
  rintro _ s rfl
  refine Fin.ite (fun _ => Fin.ite (fun _ => ⟨h, hls⟩) fun _ => ?_) fun _ => main s h
  exact Fin.bind _ (fin_allocBinding h hu) fun _ s h => main s h

theorem fin_usings {w K : Nat} {rank : BId → Nat} (hs : Setup U s₀ w K rank)
    {rec : BId → List BId → M Resolution} {top : List BId} (hrec : Rec U s₀ top rec) (fuel : Nat)
    (hK : K < fuel) (name : Nat) (trust : Bool) : ∀ (us : List Using),
    (∀ u ∈ us, (⟨u.mod, name⟩ : BId) ∈ U) → ∀ (ls : LoopSt) (s : St), Run U s₀ s → LoopNoImport ls →
    Fin s (resolveUsings rec fuel name top w trust us ls) (fun ls s' => Run U s₀ s' ∧ LoopNoImport ls)
  | [], _, _, _, h, hls => ⟨h, hls⟩
  | u :: us, hu, ls, s, h, hls => by
    unfold resolveUsings
    refine Fin.ite (fun _ => ⟨h, hls⟩) fun _ => ?_
    refine Fin.bind _ (fin_using hs hrec fuel hK name trust u (hu u (by simp)) ls h hls) ?_
    rintro ls' s' ⟨h, hls⟩
    exact fin_usings hs hrec fuel hK name trust us (fun u h => hu u (by simp [h])) ls' s' h hls

/-- The bindings of `U` that are not on the stack. -/
def left (U st : List BId) : Nat := (U.filter (!st.contains ·)).length

theorem left_lt {U st : List BId} {b : BId} (hb : b ∈ U) (hs : st.contains b = false) :
    left U (b :: st) < left U st := by
  have : U.filter (fun x => !(b :: st).contains x) =
      (U.filter (fun x => !st.contains x)).filter (fun x => !(x == b)) := by
    rw [List.filter_filter]
    congr 1
    funext x
    by_cases h : x = b <;> simp [h]
  unfold left
  rw [this]
  refine List.length_filter_lt_length_iff_exists.2 ⟨b, ?_, by simp⟩
  simp only [List.mem_filter, hb, true_and, hs, Bool.not_false]

theorem fin_resolve {w K : Nat} {rank : BId → Nat} (hs : Setup U s₀ w K rank) (trust : Bool) :
    ∀ (k : Nat) (st : List BId) (fuel : Nat), left U st ≤ k → k + K + 1 ≤ fuel →
      Rec U s₀ st fun b st => resolveImplicit fuel b st w trust := by
  intro k
  induction k with
  | zero =>
    intro st fuel hk hf b hb s h
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    unfold resolveImplicit
    refine Fin.ite (fun _ => ⟨h, rfl⟩) fun hc => ?_
    have := left_lt hb (by simpa using hc)
    omega
  | succ k ih =>
    intro st fuel hk hf b hb s h
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    unfold resolveImplicit
    refine Fin.ite (fun _ => ⟨h, rfl⟩) fun hc => ?_
    have hlt := left_lt hb (by simpa using hc)
    refine Fin.bind _ (fin_getMod b.mod) ?_
    rintro m s' ⟨rfl, hm⟩
    refine Fin.bind _ (fin_usings hs (ih (b :: st) fuel (by omega) (by omega)) (fuel + 1) (by omega)
      b.name trust m.usings.reverse (fun u hu => ?_) {} s' h ⟨rfl, rfl⟩) ?_
    · rw [h.1] at hm
      exact hs.closed b hb _ m hm u (by simpa using hu)
    · rintro ls s ⟨h, hls⟩
      refine ⟨h, ?_⟩
      unfold LoopSt.finish NoImport
      dsimp only
      split
      · exact hls.2
      · exact hls.1

/-- For any modules, bindings and `using`s, the resolution of a name ends if no explicit imports form a
cycle in that world. The `using`s can form cycles. -/
def ResolutionTerminates : Prop :=
  ∀ (s : St) (b : BId) (w : Nat) (trustCache : Bool) (rank : BId → Nat), Ranked s w rank →
    ∃ n, ∀ fuel ≥ n, ∀ s', resolveImplicit fuel b [] w trustCache s ≠ .error .outOfBudget s'

theorem le_foldr_max (f : BId → Nat) : ∀ (l : List BId) (b : BId), b ∈ l →
    f b ≤ (l.map f).foldr max 0
  | x :: l, b, h => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_foldr_max f l b h; omega

theorem mem_of_lookup {b : BId} {v : Binding} : ∀ {l : List (BId × Binding)}, l.lookup b = some v →
    b ∈ l.map (·.1)
  | (c, u) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · next hb => simp [eq_of_beq hb]
    · simp [List.mem_map.1 (mem_of_lookup h)]

theorem resolutionTerminates_proven : ResolutionTerminates := by
  intro s b w trust rank hr
  let keys := b :: s.bindings.map (·.1)
  let ms := keys.map (·.mod) ++ s.mods.flatMap fun m => m.usings.map (·.mod)
  let U : List BId := ms.flatMap fun m => keys.map fun k => ⟨m, k.name⟩
  have hU : ∀ (b : BId), b ∈ U ↔ b.mod ∈ ms ∧ ∃ k ∈ keys, k.name = b.name := by
    intro b
    simp only [U, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨m, hm, k, hk, rfl⟩; exact ⟨hm, k, hk, rfl⟩
    · rintro ⟨hm, k, hk, e⟩; exact ⟨b.mod, hm, k, hk, by rw [e]⟩
  have hkeys : ∀ k ∈ keys, k ∈ U := fun k hk =>
    (hU k).2 ⟨List.mem_append_left _ (List.mem_map_of_mem hk), k, hk, rfl⟩
  let K := ((s.bindings.map (·.1)).map rank).foldr max 0
  have hs : Setup U s w K rank := by
    refine ⟨hr, fun b v hv => le_foldr_max rank _ b (mem_of_lookup hv), fun b hb m v hm u hu => ?_⟩
    refine (hU _).2 ⟨List.mem_append_right _ ?_, ((hU b).1 hb).2⟩
    exact List.mem_flatMap.2 ⟨v, List.mem_of_getElem? hm, List.mem_map_of_mem hu⟩
  have hrun : Run U s s :=
    ⟨rfl, fun b v hv => ⟨hkeys b (List.mem_cons_of_mem _ (mem_of_lookup hv)), fun p hp _ => ⟨v, hv, hp⟩⟩⟩
  refine ⟨left U [] + K + 1, fun fuel hf s' h => ?_⟩
  have := fin_resolve hs trust _ [] fuel (Nat.le_refl _) hf b (hkeys b (by simp [keys])) s hrun
  unfold Fin at this
  dsimp only at this
  rw [h] at this
  exact this rfl

end JuliaLean.Proofs.src.module_c.Termination
