import JuliaLean.src.module_c

/-!
The partitions of a binding never overlap: a proof that each step of `src/module.c` keeps the chain
of every binding sorted, whether the step succeeds or fails. It also shows that a lookup gives a
partition that contains the world.
-/

namespace JuliaLean.Proofs.src.module_c

open JuliaLean.C.Module

/-! ### Sorted chains -/

/-- All partitions of the chain end before `hi`, and each one starts after the end of the next. A
partition can be empty, and then it ends one world before it starts. -/
def Below : Nat → List Part → Prop
  | _, [] => True
  | hi, p :: rest => p.maxW < hi ∧ p.minW ≤ p.maxW + 1 ∧ Below p.minW rest

/-- The first world of the last partition of `pre`, or `hi`. -/
def lastMin : Nat → List Part → Nat
  | hi, [] => hi
  | _, p :: rest => lastMin p.minW rest

/-- The first world that `post` does not cover. -/
def gapMin : List Part → Nat
  | [] => 0
  | p :: _ => p.maxW + 1

theorem below_mono {hi hi' : Nat} (h : hi ≤ hi') : ∀ {l : List Part}, Below hi l → Below hi' l
  | [], _ => trivial
  | _ :: _, ⟨a, b, c⟩ => ⟨by omega, b, c⟩

theorem below_append {hi : Nat} {pre post : List Part} :
    Below hi (pre ++ post) ↔ Below hi pre ∧ Below (lastMin hi pre) post := by
  induction pre generalizing hi with
  | nil => simp [Below, lastMin]
  | cons p pre ih => simp [Below, lastMin, ih, and_assoc]

theorem below_gapMin {hi : Nat} {l : List Part} (h : Below hi l) : Below (gapMin l) l := by
  cases l with
  | nil => trivial
  | cons p l => exact ⟨by simp [gapMin], h.2⟩

theorem below_le {hi : Nat} {l : List Part} (h : Below hi l) : ∀ p ∈ l, p.minW ≤ hi := by
  induction l generalizing hi with
  | nil => simp
  | cons q l ih =>
    intro p hp
    obtain ⟨a, b, c⟩ := h
    rcases List.mem_cons.1 hp with rfl | hp
    · omega
    · have := ih c p hp; omega

/-- `Below` only looks at the worlds. -/
theorem below_congr {hi : Nat} : ∀ {l l' : List Part},
    l.map (fun p => (p.minW, p.maxW)) = l'.map (fun p => (p.minW, p.maxW)) → Below hi l → Below hi l'
  | [], [], _, _ => trivial
  | p :: l, q :: l', h, ⟨a, b, c⟩ => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨h2 ▸ a, h1 ▸ h2 ▸ b, h1 ▸ below_congr h3 c⟩

theorem lastMin_concat (hi : Nat) (pre : List Part) (p : Part) :
    lastMin hi (pre ++ [p]) = p.minW := by
  induction pre generalizing hi with
  | nil => rfl
  | cons q pre ih => exact ih _

/-- What holds for each chain while the world `N` is built. -/
def Good (N : Nat) (l : List Part) : Prop :=
  Below (typemaxWorld + 1) l ∧ ∀ p ∈ l, p.minW ≤ N

/-- `gap` describes the hole of the chain around the world `w`. -/
def GapFor (l : List Part) (g : Gap) (w : Nat) : Prop :=
  ∃ pre post, l = pre ++ post ∧ g.pos = pre.length ∧ g.maxW + 1 = lastMin (typemaxWorld + 1) pre ∧
    g.replace = post.head? ∧ g.minW = gapMin post ∧ g.minW ≤ w ∧ w ≤ g.maxW

theorem aux_spec (w : Nat) : ∀ (rest : List Part) (hi : Nat) (g : Gap), Below hi rest →
    g.maxW + 1 = hi → w ≤ g.maxW → g.minW ≤ w →
    ∃ pre post, rest = pre ++ post ∧ (getPartitionAux w rest g).2.pos = g.pos + pre.length ∧
      (getPartitionAux w rest g).2.maxW + 1 = lastMin hi pre ∧
      w ≤ (getPartitionAux w rest g).2.maxW ∧ (getPartitionAux w rest g).2.minW ≤ w ∧
      match (getPartitionAux w rest g).1 with
      | some p => post.head? = some p ∧ p.minW ≤ w ∧ w ≤ p.maxW
      | none => (getPartitionAux w rest g).2.replace = post.head? ∧
          (getPartitionAux w rest g).2.minW = gapMin post := by
  intro rest
  induction rest with
  | nil =>
    intro hi g _ h1 h2 h3
    exact ⟨[], [], rfl, by simp [getPartitionAux], by simpa [getPartitionAux, lastMin] using h1,
      by simpa [getPartitionAux] using h2, by simp [getPartitionAux],
      by simp [getPartitionAux, gapMin]⟩
  | cons p rest ih =>
    intro hi g hb h1 h2 h3
    obtain ⟨a, b, c⟩ := hb
    unfold getPartitionAux
    by_cases hp : w ≥ p.minW
    · by_cases hq : w ≤ p.maxW
      · rw [ite_eq_left hp, ite_eq_left hq]
        exact ⟨[], p :: rest, rfl, by simp, by simpa [lastMin] using h1, h2, h3, rfl, hp, hq⟩
      · rw [ite_eq_left hp, ite_eq_right hq]
        exact ⟨[], p :: rest, rfl, by simp, by simpa [lastMin] using h1, h2,
          by show p.maxW + 1 ≤ w; omega, rfl, rfl⟩
    · rw [ite_eq_right hp]
      obtain ⟨pre, post, e, h4, h5, h6, h7, h8⟩ :=
        ih p.minW { g with pos := g.pos + 1, maxW := p.minW - 1 } c (by simp; omega) (by simp; omega) h3
      exact ⟨p :: pre, post, by simp [e], by rw [h4]; simp; omega, h5, h6, h7, h8⟩

theorem ifPresent_none {l : List Part} {w : Nat} {g : Gap} {N : Nat} (h : Good N l)
    (hw : w ≤ typemaxWorld) (e : getPartitionIfPresent l w = (none, g)) : GapFor l g w := by
  obtain ⟨pre, post, h1, h2, h3, h4, h5, h6⟩ := aux_spec w l _
    { pos := 0, replace := none, minW := 0, maxW := typemaxWorld, inherited := {} } h.1 rfl hw
    (Nat.zero_le _)
  simp only [getPartitionIfPresent] at e
  rw [e] at h2 h3 h4 h5 h6
  exact ⟨pre, post, h1, by simpa using h2, h3, h6.1, h6.2, h5, h4⟩

theorem ifPresent_bounds {l : List Part} {w : Nat} {N : Nat} (h : Good N l) (hw : w ≤ typemaxWorld) :
    (getPartitionIfPresent l w).2.minW ≤ w ∧ w ≤ (getPartitionIfPresent l w).2.maxW ∧
      ∀ p, (getPartitionIfPresent l w).1 = some p → p.minW ≤ w ∧ w ≤ p.maxW ∧
        ∃ pre post, l = pre ++ p :: post ∧ (getPartitionIfPresent l w).2.pos = pre.length ∧
          (getPartitionIfPresent l w).2.maxW + 1 = lastMin (typemaxWorld + 1) pre := by
  obtain ⟨pre, post, h1, h2, h3, h4, h5, h6⟩ := aux_spec w l _
    { pos := 0, replace := none, minW := 0, maxW := typemaxWorld, inherited := {} } h.1 rfl hw
    (Nat.zero_le _)
  refine ⟨h5, h4, fun p hp => ?_⟩
  simp only [getPartitionIfPresent] at hp
  rw [hp] at h6
  obtain ⟨h6, h7, h8⟩ := h6
  cases post with
  | nil => cases h6
  | cons q post =>
    cases h6
    exact ⟨h7, h8, pre, post, h1, by simpa [getPartitionIfPresent] using h2, h3⟩

/-! ### The state -/

theorem lookup_setAssoc (b b' : BId) (v : Binding) : ∀ l : List (BId × Binding),
    (setAssoc b v l).lookup b' = if b' = b then (l.lookup b).map (fun _ => v) else l.lookup b'
  | [] => by simp [setAssoc]
  | (c, u) :: l => by
    by_cases h : c = b
    · subst h
      by_cases h' : b' = c
      · subst h'; simp [setAssoc]
      · simp [setAssoc, h', List.lookup, beq_eq_false_iff_ne.2 h']
    · by_cases h' : b' = c
      · subst h'; simp [setAssoc, h, List.lookup]
      · have h2 := lookup_setAssoc b b' v l
        simp only [setAssoc, h, ite_false, List.lookup, beq_eq_false_iff_ne.2 h',
          beq_eq_false_iff_ne.2 (Ne.symm h)]
        exact h2

/-- Each chain is sorted, and `N` is the world after the newest one. -/
def Inv (N : Nat) (s : St) : Prop :=
  s.world + 1 = N ∧ ∀ b v, s.find? b = some v → Good N v.parts

/-- The bindings `bs` have the same partitions in both states. -/
def Keep (bs : List BId) (s s' : St) : Prop :=
  ∀ b ∈ bs, ∀ v, s.find? b = some v → ∃ v', s'.find? b = some v' ∧ v'.parts = v.parts

theorem Keep.refl (bs : List BId) (s : St) : Keep bs s s := fun _ _ v h => ⟨v, h, rfl⟩

theorem Keep.trans {bs : List BId} {s s' s'' : St} (h : Keep bs s s') (h' : Keep bs s' s'') :
    Keep bs s s'' := fun b hb v hv => by
  obtain ⟨v', h1, h2⟩ := h b hb v hv
  obtain ⟨v'', h3, h4⟩ := h' b hb v' h1
  exact ⟨v'', h3, h4.trans h2⟩

theorem Keep.sub {bs bs' : List BId} {s s' : St} (h : Keep bs s s') (hs : ∀ b ∈ bs', b ∈ bs) :
    Keep bs' s s' := fun b hb => h b (hs b hb)

/-- `m` started in `s` either gives a result with `Q` or fails in a state with `E`. -/
def Spec {α : Type} (s : St) (m : M α) (Q : α → St → Prop) (E : St → Prop) : Prop :=
  match m s with
  | .ok a s' => Q a s'
  | .error _ s' => E s'

theorem Spec.bind {α β : Type} {s : St} {m : M α} {f : α → M β} {Q : β → St → Prop}
    {E : St → Prop} (R : α → St → Prop) (h : Spec s m R E)
    (h' : ∀ a s', R a s' → Spec s' (f a) Q E) : Spec s (m >>= f) Q E := by
  show Spec s (EStateM.bind m f) Q E
  unfold Spec EStateM.bind at *
  cases e : m s with
  | ok a s' => rw [e] at h; exact h' a s' h
  | error x s' => rw [e] at h; exact h

theorem Spec.pure {α : Type} {s : St} {a : α} {Q : α → St → Prop} {E : St → Prop} (h : Q a s) :
    Spec s (pure a) Q E := h

theorem Spec.throw {α : Type} {s : St} {x : Err} {Q : α → St → Prop} {E : St → Prop} (h : E s) :
    Spec s (throw x) Q E := h

theorem Spec.mono {α : Type} {s : St} {m : M α} {Q Q' : α → St → Prop} {E E' : St → Prop}
    (h : Spec s m Q E) (hq : ∀ a s', Q a s' → Q' a s') (he : ∀ s', E s' → E' s') : Spec s m Q' E' := by
  unfold Spec at *; split at h <;> simp_all

theorem Spec.ite {α : Type} {s : St} {c : Prop} [Decidable c] {m m' : M α} {Q : α → St → Prop}
    {E : St → Prop} (h : c → Spec s m Q E) (h' : ¬c → Spec s m' Q E) :
    Spec s (if c then m else m') Q E := by
  split <;> simp_all

theorem getBinding_spec {s : St} {b : BId} {Q : Binding → St → Prop} {E : St → Prop}
    (h : ∀ v, s.find? b = some v → Q v s) (he : E s) : Spec s (getBinding b) Q E := by
  unfold Spec getBinding; cases e : s.find? b with
  | none => exact he
  | some v => exact h v e

theorem getMod_spec {s : St} {m : Nat} {Q : Mod → St → Prop} {E : St → Prop}
    (h : ∀ v, Q v s) (he : E s) : Spec s (getMod m) Q E := by
  unfold Spec getMod; cases e : s.mods[m]? with
  | none => exact he
  | some v => exact h v

theorem get_spec {s : St} {Q : St → St → Prop} {E : St → Prop} (h : Q s s) :
    Spec s (get : M St) Q E := h

theorem modify_spec {s : St} {f : St → St} {Q : PUnit → St → Prop} {E : St → Prop}
    (h : Q ⟨⟩ (f s)) : Spec s (modify f : M PUnit) Q E := h

/-- A change of anything but the bindings and the world. -/
theorem Inv.other {N : Nat} {s s' : St} (h : Inv N s) (hb : s'.bindings = s.bindings)
    (hw : s'.world = s.world) : Inv N s' := by
  refine ⟨hw ▸ h.1, fun b v hv => h.2 b v ?_⟩
  simpa [St.find?, hb] using hv

theorem Keep.other {bs : List BId} {s s' : St} (hb : s'.bindings = s.bindings) : Keep bs s s' :=
  fun b _ v hv => ⟨v, by simpa [St.find?, hb] using hv, rfl⟩

theorem find?_set {s : St} {b b' : BId} {v u : Binding} (h : s.find? b = some u) :
    St.find? { s with bindings := setAssoc b v s.bindings } b' =
      if b' = b then some v else s.find? b' := by
  simp only [St.find?] at *
  rw [lookup_setAssoc, h]; rfl

/-- `modifyBinding`: the new value has to have a good chain. -/
theorem modifyBinding_spec {N : Nat} {s : St} {b : BId} {f : Binding → Binding}
    {Q : PUnit → St → Prop} (hi : Inv N s)
    (h : ∀ v, s.find? b = some v → Good N (f v).parts ∧
      ∀ s', Inv N s' → s'.world = s.world → s'.find? b = some (f v) →
        (∀ b', b' ≠ b → s'.find? b' = s.find? b') → Q ⟨⟩ s') :
    Spec s (modifyBinding b f) Q (Inv N) := by
  unfold modifyBinding
  refine Spec.bind (fun v s' => s' = s ∧ s.find? b = some v) (getBinding_spec (fun v e => ⟨rfl, e⟩) hi) ?_
  rintro v s' ⟨rfl, e⟩
  obtain ⟨h1, h2⟩ := h v e
  refine modify_spec (h2 _ ⟨hi.1, fun b' u hu => ?_⟩ rfl ?_ ?_)
  · rw [find?_set e] at hu
    split at hu
    · cases hu; exact h1
    · exact hi.2 _ _ hu
  · rw [find?_set e]; simp
  · intro b' hb'; rw [find?_set e]; simp [hb']

theorem lookup_append_other {b b' : BId} (h : b' ≠ b) (v : Binding) : ∀ l : List (BId × Binding),
    (l ++ [(b, v)]).lookup b' = l.lookup b'
  | [] => by simp [h]
  | (c, u) :: l => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_append_other h v l

theorem lookup_append_none {b : BId} (v : Binding) : ∀ l : List (BId × Binding),
    l.lookup b = none → (l ++ [(b, v)]).lookup b = some v
  | [], _ => by simp
  | (c, u) :: l, h => by
    simp only [List.cons_append, List.lookup] at *
    split at h
    · cases h
    · exact lookup_append_none v l h

theorem good_nil (N : Nat) : Good N [] := ⟨trivial, by simp⟩

theorem allocBinding_spec {N : Nat} {s : St} {b : BId} {Q : PUnit → St → Prop} {E : St → Prop}
    (hi : Inv N s) (h : ∀ s', Inv N s' → s'.world = s.world → (∀ bs, Keep bs s s') →
      (∃ v, s'.find? b = some v) → Q ⟨⟩ s') : Spec s (allocBinding b) Q E := by
  unfold allocBinding
  refine modify_spec ?_
  cases e : s.find? b with
  | some v => exact h s hi rfl (fun bs => Keep.refl bs s) ⟨v, e⟩
  | none =>
    refine h _ ⟨hi.1, fun b' v hv => ?_⟩ rfl (fun bs b' _ v hv => ⟨v, ?_, rfl⟩) ⟨_, lookup_append_none _ _ e⟩
    · by_cases hb : b' = b
      · subst hb
        rw [St.find?, lookup_append_none _ _ e] at hv
        cases hv; exact good_nil N
      · rw [St.find?, lookup_append_other hb] at hv
        exact hi.2 _ _ hv
    · by_cases hb : b' = b
      · subst hb; rw [e] at hv; cases hv
      · rw [St.find?, lookup_append_other hb]; exact hv

end JuliaLean.Proofs.src.module_c
