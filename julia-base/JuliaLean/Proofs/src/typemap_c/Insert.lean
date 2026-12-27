import JuliaLean.Proofs.src.typemap_c.Lookup

/-!
Insertion into a typemap adds the new entry and keeps all others, also when it splits a list into a level.
-/

namespace JuliaLean.Proofs.src.typemap_c

open JuliaLean.C

variable {α β : Type}

/-- `e` is filed below a key of a hash table. -/
def InTable (e : TypemapEntry) (l : List (MtKey × Typemap)) : Prop := ∃ p ∈ l, Mem e p.2

theorem mem_entries {e es} : Mem e (.entries es) ↔ e ∈ es :=
  ⟨fun h => by cases h; assumption, .entries⟩

theorem mem_memory {e l} : Mem e (.memory l) ↔ InTable e l :=
  ⟨fun h => by cases h with | memory h h' => exact ⟨_, h, h'⟩, fun ⟨_, h, h'⟩ => .memory h h'⟩

theorem mem_level {e a b c d l y} : Mem e (.level a b c d l y) ↔
    InTable e a ∨ InTable e b ∨ InTable e c ∨ InTable e d ∨ e ∈ l ∨ Mem e y := by
  constructor
  · intro h
    cases h with
    | arg1 h h' => exact .inl ⟨_, h, h'⟩
    | targ h h' => exact .inr (.inl ⟨_, h, h'⟩)
    | name1 h h' => exact .inr (.inr (.inl ⟨_, h, h'⟩))
    | tname h h' => exact .inr (.inr (.inr (.inl ⟨_, h, h'⟩)))
    | linear h => exact .inr (.inr (.inr (.inr (.inl h))))
    | any h => exact .inr (.inr (.inr (.inr (.inr h))))
  · rintro (⟨_, h, h'⟩ | ⟨_, h, h'⟩ | ⟨_, h, h'⟩ | ⟨_, h, h'⟩ | h | h)
    · exact .arg1 h h'
    · exact .targ h h'
    · exact .name1 h h'
    · exact .tname h h'
    · exact .linear h
    · exact .any h

theorem mem_listInsert {e x : TypemapEntry} {es} : x ∈ jlTypemapListInsert es e ↔ x = e ∨ x ∈ es := by
  induction es with
  | nil => simp [jlTypemapListInsert]
  | cons a es ih =>
    unfold jlTypemapListInsert
    split
    · simp
    · simp only [List.mem_cons, ih]; exact or_left_comm

theorem peek_lt (n : Nat) (T : Types) (cache : List (MtKey × Typemap)) (key : MtKey) :
    Post (mtcacheHashPeek n T cache key) fun r => ∀ p, r = some p → p < cache.length := by
  unfold mtcacheHashPeek
  have loop : ∀ (l : List (MtKey × Typemap)) (i : Nat), i + l.length = cache.length →
      Post (forIn l ((none : Option (Option Nat)), i) fun x s => do
          if ← mtcacheEq n T x.1 key then pure (ForInStep.done (some (some s.2), s.2))
          else pure (ForInStep.yield (none, s.2 + 1)))
        fun r => ∀ o, r.1 = some o → ∀ p, o = some p → p < cache.length := by
    intro l
    induction l with
    | nil => intro i _; rw [List.forIn_nil]; exact post_pure (by simp)
    | cons x l ih =>
      intro i hi
      rw [List.forIn_cons]
      rw [List.length_cons] at hi
      refine post_bind (Q := fun r => r = .done (some (some i), i) ∨ r = .yield (none, i + 1)) ?_ ?_
      · exact post_bind' fun _ => post_ite (fun _ => post_pure (.inl rfl)) fun _ => post_pure (.inr rfl)
      · rintro _ (rfl | rfl)
        · exact post_pure (by rintro _ ⟨⟩ _ ⟨⟩; omega)
        · exact ih (i + 1) (by omega)
  refine post_bind (loop cache 0 (by simp)) fun r hr => ?_
  dsimp only
  split
  · exact post_pure (hr _ ‹_›)
  · exact post_pure (by simp)

theorem inTable_cons {x : TypemapEntry} {q l} : InTable x (q :: l) ↔ Mem x q.2 ∨ InTable x l := by
  simp [InTable]

theorem inTable_set {x e : TypemapEntry} {k : MtKey} {v : Typemap} {l : List (MtKey × Typemap)} {p : Nat}
    (hp : p < l.length) (h : Mem x v ↔ x = e ∨ Mem x l[p].2) :
    InTable x (l.set p (k, v)) ↔ x = e ∨ InTable x l := by
  induction l generalizing p with
  | nil => simp at hp
  | cons q l ih =>
    cases p with
    | zero => rw [List.set_cons_zero, inTable_cons, inTable_cons, ← or_assoc]; exact or_congr_left h
    | succ p =>
      rw [List.set_cons_succ, inTable_cons, inTable_cons, ih (Nat.lt_of_succ_lt_succ hp) h]
      exact or_left_comm

/-- `m'` holds the entries of `m` and `e`. -/
abbrev Adds (e : TypemapEntry) (m m' : Typemap) : Prop := ∀ x, Mem x m' ↔ x = e ∨ Mem x m

abbrev AddsTable (e : TypemapEntry) (l l' : List (MtKey × Typemap)) : Prop :=
  ∀ x, InTable x l' ↔ x = e ∨ InTable x l

/-- A loop that inserts all entries of `es`. -/
theorem post_insertAll {γ : Type} (M : TypemapEntry → γ → Prop) {es : List TypemapEntry} {init : γ}
    {f : TypemapEntry → γ → CM (ForInStep γ)}
    (step : ∀ e c, Post (f e c) fun r => ∃ c', r = .yield c' ∧ ∀ x, M x c' ↔ x = e ∨ M x c) :
    Post (forIn es init f) fun c => ∀ x, M x c ↔ x ∈ es ∨ M x init := by
  induction es generalizing init with
  | nil => rw [List.forIn_nil]; exact post_pure (by simp)
  | cons e es ih =>
    rw [List.forIn_cons]
    refine post_bind (step e init) ?_
    rintro _ ⟨c', rfl, h⟩
    refine ih.mono fun c hc x => ?_
    rw [hc, h, List.mem_cons, ← or_assoc, or_comm (a := x ∈ es)]

structure Step (n : Nat) (T : Types) (ops : GfOps) : Prop where
  convert : ∀ es tparam offs ds, Post (jlMethodConvertListToCache n T ops es tparam offs ds)
    fun m => ∀ x, Mem x m ↔ x ∈ es
  generic : ∀ m e tparam offs ds, Post (jlTypemapInsertGeneric n T ops m e tparam offs ds) (Adds e m)
  table : ∀ l key e tparam offs ds, Post (jlTypemapMemoryInsert n T ops l key e tparam offs ds)
    (AddsTable e l)
  level : ∀ m e offs, Post (jlTypemapLevelInsert n T ops m e offs) (Adds e m)

theorem convert_step {n T ops} (ih : Step n T ops) (es tparam offs ds) :
    Post (jlMethodConvertListToCache (n + 1) T ops es tparam offs ds) fun m => ∀ x, Mem x m ↔ x ∈ es := by
  unfold jlMethodConvertListToCache
  refine post_ite (fun _ => ?_) fun _ => ?_
  · refine post_bind (post_insertAll (fun x l => InTable x l) fun e c => ?_) fun c hc => ?_
    · exact post_bind (ih.table _ _ _ _ _ _) fun c' h => post_pure ⟨c', rfl, h⟩
    · exact post_pure fun x => by rw [mem_memory, hc]; simp [InTable]
  · refine post_bind (post_insertAll (fun x m => Mem x m) fun e c => ?_) fun c hc => ?_
    · exact post_bind (ih.level _ _ _) fun c' h => post_pure ⟨c', rfl, h⟩
    · exact post_pure fun x => by rw [hc]; simp [jlNewTypemapLevel, mem_level, mem_entries, InTable]

theorem generic_step {n T ops} (ih : Step n T ops) (m e tparam offs ds) :
    Post (jlTypemapInsertGeneric (n + 1) T ops m e tparam offs ds) (Adds e m) := by
  unfold jlTypemapInsertGeneric
  cases m with
  | memory l =>
    cases ds with
    | none => exact post_error
    | some ds =>
      exact post_bind (ih.table _ _ _ _ _ _) fun l' h => post_pure fun x => by
        rw [mem_memory, mem_memory]; exact h x
  | level => exact ih.level _ _ _
  | entries es =>
    refine post_ite (fun _ => ?_) fun _ => post_pure fun x => by
      rw [mem_entries, mem_entries]; exact mem_listInsert
    refine post_bind (ih.convert _ _ _ _) fun m hm => ?_
    cases ds with
    | none => exact (ih.level _ _ _).mono fun m' h x => by rw [h, hm, mem_entries]
    | some ds =>
      cases m with
      | memory l =>
        exact post_bind (ih.table _ _ _ _ _ _) fun l' h => post_pure fun x => by
          rw [mem_memory, h, ← mem_memory, hm, mem_entries]
      | _ => exact post_error

theorem table_step {n T ops} (ih : Step n T ops) (l key e tparam offs ds) :
    Post (jlTypemapMemoryInsert (n + 1) T ops l key e tparam offs ds) (AddsTable e l) := by
  unfold jlTypemapMemoryInsert
  refine post_bind (peek_lt n T l key) fun r hr => ?_
  cases r with
  | none =>
    refine post_pure fun x => ?_
    simp only [InTable, mtcacheHashInsert, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨p, h | rfl, h'⟩
      · exact .inr ⟨p, h, h'⟩
      · exact .inl (by simpa [mem_entries] using h')
    · rintro (rfl | ⟨p, h, h'⟩)
      · exact ⟨_, .inr rfl, mem_entries.2 (.head _)⟩
      · exact ⟨p, .inl h, h'⟩
  | some p =>
    have hp := hr p rfl
    refine post_bind (ih.generic _ _ _ _ _) fun v hv => post_pure fun x => inTable_set hp ?_
    have he : l[p]! = l[p] := getElem!_pos l p hp
    exact he ▸ hv x

set_option maxHeartbeats 1000000 in
theorem level_step {n T ops} (ih : Step n T ops) (m e offs) :
    Post (jlTypemapLevelInsert (n + 1) T ops m e offs) (Adds e m) := by
  unfold jlTypemapLevelInsert
  cases m with
  | entries => exact post_error
  | memory => exact post_error
  | level a b c d l y =>
    dsimp (config := { zeta := false, zetaHave := false }) only
    repeat' with_reducible first
      | post_let
      | (post_jump; done)
      | (post_at letIn; first
          | refine post_jp1 (fun _ => ?_) fun jp hjp => ?_
          | refine post_jp3 (fun _ _ _ => ?_) fun jp hjp => ?_)
      | refine post_ite (fun _ => ?_) (fun _ => ?_)
      | (post_at jlTypemapInsertGeneric; refine post_bind (ih.generic _ _ _ _ _) fun m' hm => ?_)
      | (post_at jlTypemapMemoryInsert; refine post_bind (ih.table _ _ _ _ _ _) fun m' hm => ?_)
      | (post_at last pure; refine post_pure fun x => ?_)
      | (post_at Bind.bind; refine post_bind' fun _ => ?_)
      | split
      | dsimp only
    all_goals first
      | exact ‹∀ _, Post _ _› _
      | exact ‹∀ _ _ _, Post _ _› _ _ _
      | (simp only [mem_level, hm x]; grind)
      | (simp only [mem_level, mem_listInsert]; grind)

theorem step (n : Nat) (T : Types) (ops : GfOps) : Step n T ops := by
  induction n with
  | zero => 
    constructor <;> intros
    · unfold jlMethodConvertListToCache; exact post_budget
    · unfold jlTypemapInsertGeneric; exact post_budget
    · unfold jlTypemapMemoryInsert; exact post_budget
    · unfold jlTypemapLevelInsert; exact post_budget
  | succ n ih => exact ⟨convert_step ih, generic_step ih, table_step ih, level_step ih⟩

/-- The typemap after inserting `es` in order into `map`. -/
def insertAll (n : Nat) (T : Types) (ops : GfOps) (offs : Nat) (es : List TypemapEntry) (map : Typemap) :
    CM Typemap :=
  es.foldlM (fun m e => jlTypemapInsert n T ops m e offs) map

theorem insertAll_mem (n : Nat) (T : Types) (ops : GfOps) (offs : Nat) (es : List TypemapEntry)
    (map : Typemap) :
    Post (insertAll n T ops offs es map) fun m => ∀ x, Mem x m ↔ x ∈ es ∨ Mem x map := by
  unfold insertAll
  induction es generalizing map with
  | nil => exact post_pure (by simp)
  | cons e es ih =>
    rw [List.foldlM_cons]
    refine post_bind ((step n T ops).generic map e false offs none) fun m hm => (ih m).mono fun m' h x => ?_
    rw [h, hm, List.mem_cons, ← or_assoc, or_comm (a := x ∈ es)]

end JuliaLean.Proofs.src.typemap_c
