import JuliaLean.JuliaLowering.src.closure_conversion
import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Relation

/-!
The fields that `closure_type_fields` gives to a closure type: one for each captured variable, with
different names.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

/-! ### Names -/

theorem repr_inj {a b : Nat} (h : a.repr = b.repr) : a = b := by
  have := congrArg String.toList h
  simp only [Nat.toList_repr] at this
  rw [← @Nat.ofDigitChars_ten_toDigits a, this, Nat.ofDigitChars_ten_toDigits]

/-- The names that `uniqueName` tries. -/
def cand (name : String) : Nat → String
  | 0 => name
  | i + 1 => s!"{name}#{i + 1}"

theorem cand_ne (j : Nat) : cand name 0 ≠ cand name (j + 1) := by
  intro h
  have h : name = name ++ "#" ++ (j + 1).repr := h
  have := congrArg String.length h
  rw [String.length_append, String.length_append] at this
  have : "#".length = 1 := rfl
  omega

theorem cand_inj {name : String} : ∀ {i j : Nat}, cand name i = cand name j → i = j
  | 0, 0, _ => rfl
  | 0, j + 1, h => absurd h (cand_ne j)
  | i + 1, 0, h => absurd h.symm (cand_ne i)
  | i + 1, j + 1, h => by
    have := congrArg String.toList h
    simp only [cand, toString, String.toList_append, List.append_cancel_left_eq, List.append_assoc] at this
    exact repr_inj (String.toList_injective (by simpa using this))

theorem uniqueName_spec (taken : List String) (name : String) : ∀ n i, (∀ j < i, cand name j ∈ taken) →
    uniqueName taken name n (i + 1) (cand name i) ∉ taken ∨ ∀ j < i + n, cand name j ∈ taken
  | 0, i, h => .inr h
  | n + 1, i, h => by
    unfold uniqueName
    split
    · next c =>
      have := uniqueName_spec taken name n (i + 1) (fun j hj => by
        by_cases e : j = i
        · subst e; simpa using c
        · exact h j (by omega))
      rcases this with q | q
      · exact .inl q
      · exact .inr fun j hj => q j (by omega)
    · next c => exact .inl (by simpa using c)

theorem uniqueName_fresh (taken : List String) (name : String) :
    uniqueName taken name (taken.length + 1) 1 name ∉ taken := by
  rcases uniqueName_spec taken name (taken.length + 1) 0 (fun _ h => absurd h (Nat.not_lt_zero _)) with h | h
  · exact h
  · have nd : ((List.range (taken.length + 1)).map (cand name)).Nodup :=
      List.pairwise_map.2 (List.nodup_range.imp fun h e => h (cand_inj e))
    have := List.Nodup.length_le_of_subset nd (l₂ := taken) (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact h j (by simpa using hj))
    simp only [List.length_map, List.length_range] at this
    omega

theorem nameFields_spec : ∀ (l : List (Nat × String)) (acc : List (String × Nat)), (acc.map (·.1)).Nodup →
    ((nameFields l acc).map (·.1)).Nodup ∧ (nameFields l acc).map (·.2) = acc.map (·.2) ++ l.map (·.1)
  | [], acc, h => ⟨h, by simp [nameFields]⟩
  | (id, name) :: l, acc, h => by
    have f := uniqueName_fresh (acc.map (·.1)) name
    rw [List.length_map] at f
    have := nameFields_spec l (acc ++ [(uniqueName (acc.map (·.1)) name (acc.length + 1) 1 name, id)]) (by
      rw [List.map_append]
      refine List.nodup_append.2 ⟨h, by simp, ?_⟩
      intro a ha b hb e
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb; subst e
      exact f ha)
    exact ⟨this.1, by rw [nameFields, this.2]; simp⟩

/-! ### Sets and sorting -/

theorem insert_perm (lt : α → α → Bool) (x : α) : ∀ l, (sortBy.insert lt x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    unfold sortBy.insert
    split
    · exact .refl _
    · exact ((insert_perm lt x ys).cons y).trans (.swap x y ys)

theorem sortBy_perm (lt : α → α → Bool) (l : List α) : (sortBy lt l).Perm l := by
  have : ∀ (l acc : List α), (l.foldl (fun acc x => sortBy.insert lt x acc) acc).Perm (l ++ acc) := by
    intro l
    induction l with
    | nil => intro acc; exact .refl _
    | cons x l ih =>
      intro acc
      exact (ih _).trans (((insert_perm lt x acc).append_left l).trans List.perm_middle)
  have := this l []
  rwa [List.append_nil] at this

theorem setOf_spec (l : List Nat) : (sortBy ltNat (l.foldl ins [])).Nodup ∧
    ∀ x, x ∈ sortBy ltNat (l.foldl ins []) ↔ x ∈ l := by
  have : ∀ (l acc : List Nat), acc.Nodup → (l.foldl ins acc).Nodup ∧ ∀ x, x ∈ l.foldl ins acc ↔ x ∈ l ∨ x ∈ acc := by
    intro l
    induction l with
    | nil => intro acc h; exact ⟨h, by simp⟩
    | cons y l ih =>
      intro acc h
      have hy : (ins acc y).Nodup ∧ ∀ x, x ∈ ins acc y ↔ x = y ∨ x ∈ acc := by
        unfold ins
        split
        · next c => exact ⟨h, fun x => ⟨.inr, fun q => q.elim (fun e => by subst e; exact List.contains_iff_mem.1 c) id⟩⟩
        · next c => exact ⟨List.nodup_cons.2 ⟨by simpa using c, h⟩, by simp⟩
      refine ⟨(ih _ hy.1).1, fun x => ?_⟩
      rw [List.foldl_cons, (ih _ hy.1).2, hy.2, List.mem_cons, or_left_comm, or_assoc]
  obtain ⟨h1, h2⟩ := this l [] .nil
  exact ⟨(sortBy_perm _ _).nodup_iff.2 h1, fun x => by rw [(sortBy_perm _ _).mem_iff, h2]; simp⟩

/-! ### Runs of the monad of the pass -/

theorem bind_ok {x : C α} {f : α → C β} (h : (x >>= f).run s = .ok (r, s')) :
    ∃ a s₁, x.run s = .ok (a, s₁) ∧ (f a).run s₁ = .ok (r, s') := by
  rw [StateT.run_bind] at h
  cases e : x.run s with
  | error _ => rw [e] at h; cases h
  | ok p => rw [e] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem pure_ok {a r : α} {s s' : CSt} (h : (pure a : C α).run s = .ok (r, s')) : r = a ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

theorem mapM_ok {f : α → C β} {R : α → β → Prop} {s : CSt} (hf : ∀ a b s', (f a).run s = .ok (b, s') → s' = s ∧ R a b) :
    ∀ {l r s'}, (l.mapM f).run s = .ok (r, s') → s' = s ∧ All2 R l r
  | [], r, s', h => by
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, .nil⟩
  | a :: l, r, s', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, s₁, h1, h'⟩ := bind_ok h
    clear h
    obtain ⟨rfl, hb⟩ := hf _ _ _ h1
    obtain ⟨bs, s₂, h2, h''⟩ := bind_ok h'
    clear h'
    obtain ⟨rfl, hbs⟩ := mapM_ok hf h2
    obtain ⟨rfl, rfl⟩ := pure_ok h''
    exact ⟨rfl, .cons hb hbs⟩

/-- `b` is the binding `x`. -/
def At (s : CSt) (x : Nat) (b : BindingInfo) : Prop := s.st.bindings[x - 1]? = some b ∧ b.id = x

/-- The binding at each place has the number of that place. -/
def Numbered (s : CSt) : Prop := ∀ i b, s.st.bindings[i]? = some b → b.id = i + 1

theorem cb_ok (hn : Numbered s) (h : (cb x).run s = .ok (b, s')) : s' = s ∧ At s x b := by
  unfold cb at h
  split at h
  · cases h
  · next hx =>
    have hx : x ≠ 0 := by simpa using hx
    obtain ⟨s₀, s₁, h1, h⟩ := bind_ok h
    cases h1
    unfold creq at h
    split at h
    · next b' e =>
      obtain ⟨rfl, rfl⟩ := pure_ok h
      exact ⟨rfl, e, by rw [hn _ _ e]; omega⟩
    · cases h

theorem all2_ids (h : All2 (At s) l bs) : bs.map (·.id) = l := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ih, h.2]

theorem all2_mem {R : α → β → Prop} (h : All2 R l bs) : ∀ b ∈ bs, ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, h⟩
    · obtain ⟨a, ha, r⟩ := ih b hb; exact ⟨a, by simp [ha], r⟩

theorem all2_map {γ : Type} {g : Nat → β} {l : List (γ × Nat)} {bs : List β} (h : All2 (fun (p : γ × Nat) b => b = g p.2) l bs) :
    bs = (l.map (·.2)).map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h, ih]

/-- The binding `x`. -/
def infoAt (s : CSt) (x : Nat) : BindingInfo := (s.st.bindings[x - 1]?).getD default

/-- Which captured variables are type parameters and not fields. -/
def asParam (isOpaque : Bool) (b : BindingInfo) : Bool := b.kind = .staticParameter && !isOpaque

/-- What `closure_type_fields` returns. Its callers write the names in the order of `syms` in the
struct and the variables in the order of `origs` in `new`. -/
structure FieldsOk (s : CSt) (caps : List Nat) (isOpaque : Bool) (f : Fields) : Prop where
  nodup : f.origs.Nodup
  /-- Every captured variable has a field, and nothing else has one. -/
  mem : ∀ x, x ∈ f.origs ↔ x ∈ caps ∧ asParam isOpaque (infoAt s x) = false
  nodupSp : f.captSp.Nodup
  memSp : ∀ x, x ∈ f.captSp ↔ x ∈ caps ∧ asParam isOpaque (infoAt s x) = true
  length : f.syms.length = f.origs.length
  names : f.syms.Nodup
  isBox : f.isBox = f.origs.map fun x => isBoxed (infoAt s x)

theorem capturesOf_ok (h : (capturesOf cbs).run s = .ok (r, s')) : s' = s := by
  unfold capturesOf at h
  obtain ⟨s₀, s₁, h1, h⟩ := bind_ok h
  cases h1
  obtain ⟨l, s₂, h2, h⟩ := bind_ok h
  have := (mapM_ok (R := fun _ _ => True) (fun a b s' h => by
    unfold creq at h
    split at h
    · exact ⟨(pure_ok h).2, trivial⟩
    · cases h) h2).1
  obtain ⟨-, rfl⟩ := pure_ok h
  exact this

theorem closureTypeFields_ok (hn : Numbered s) (hc : (capturesOf cbs).run s = .ok (caps, s₀))
    (h : (closureTypeFields cbs op).run s = .ok (f, s')) : s' = s ∧ FieldsOk s caps op f := by
  unfold closureTypeFields at h
  obtain ⟨caps', s₁, h1, g⟩ := bind_ok h
  clear h
  rw [hc] at h1
  cases h1
  rw [capturesOf_ok hc] at g
  obtain ⟨capts, s₁, h1, h⟩ := bind_ok g
  clear g
  obtain ⟨e, hcapts⟩ := mapM_ok (fun _ _ _ => cb_ok hn) h1
  dsimp only at h
  rw [e] at h
  obtain ⟨cl, s₂, h2, g⟩ := bind_ok h
  clear h
  obtain ⟨e, hcl⟩ := mapM_ok (fun _ _ _ => cb_ok hn) h2
  rw [e] at g
  obtain ⟨isBox, s₃, h3, h⟩ := bind_ok g
  clear g
  obtain ⟨e, hb⟩ := mapM_ok (R := fun (p : Syn × Nat) b => b = isBoxed (infoAt s p.2)) (fun p b s' h => by
    obtain ⟨b', s₁, h1, h'⟩ := bind_ok h
    clear h
    obtain ⟨e, a, -⟩ := cb_ok hn h1
    obtain ⟨rfl, rfl⟩ := pure_ok h'
    exact ⟨e, by simp [infoAt, a]⟩) h3
  rw [e] at h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  refine ⟨rfl, ?_⟩
  have info : ∀ b ∈ capts, infoAt s' b.id = b ∧ b.id ∈ caps := by
    intro b hb
    obtain ⟨x, hx, e, e'⟩ := all2_mem hcapts b hb
    subst e'
    exact ⟨by simp [infoAt, e], hx⟩
  have part : ∀ (p : BindingInfo → Bool) x, x ∈ (capts.filter p).map (·.id) ↔ x ∈ caps ∧ p (infoAt s' x) = true := by
    intro p x
    constructor
    · intro hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hb, hp⟩ := List.mem_filter.1 hb
      obtain ⟨e, m⟩ := info b hb
      exact ⟨m, by rw [e]; exact hp⟩
    · rintro ⟨hx, hp⟩
      rw [← all2_ids hcapts] at hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      rw [(info b hb).1] at hp
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨hb, hp⟩)
  have clIds := all2_ids hcl
  -- the names and the variables of the fields
  have key : ∀ named : List (Syn × Nat), named = (if op then cl.zipIdx.map fun (b, i) => (valN (i + 1), b.id)
      else (sortBy (fun a b => decide (a.1 < b.1)) (nameFields (cl.map fun b => (b.id, b.name)) [])).map
        fun (n, id) => (symL n, id)) →
      (named.map (·.1)).Nodup ∧ (named.map (·.2)).Perm (cl.map (·.id)) := by
    rintro named rfl
    split
    · constructor
      · rw [List.map_map]
        have : ∀ (l : List BindingInfo) n, ((l.zipIdx n).map ((·.1) ∘ fun (b, i) => (valN (i + 1), b.id))).Nodup := by
          intro l
          induction l with
          | nil => intro n; exact .nil
          | cons b l ih =>
            intro n
            rw [List.zipIdx_cons, List.map_cons]
            refine List.nodup_cons.2 ⟨?_, ih _⟩
            intro hm
            obtain ⟨⟨b', i⟩, hi, e⟩ := List.mem_map.1 hm
            have := List.le_snd_of_mem_zipIdx hi
            have e : toString (i + 1) = toString (n + 1) := by
              have := congrArg (fun e : Syn => e.attr.str) e
              exact this
            have := repr_inj e
            simp only at *
            omega
        exact this cl 0
      · rw [List.map_map]
        have : ((·.2) ∘ fun (p : BindingInfo × Nat) => (valN (p.2 + 1), p.1.id)) = (·.id) ∘ Prod.fst := rfl
        rw [show (fun (p : BindingInfo × Nat) => match p with | (b, i) => (valN (i + 1), b.id)) =
          fun p => (valN (p.2 + 1), p.1.id) from rfl, this, ← List.map_map, List.zipIdx_map_fst]
    · obtain ⟨n1, n2⟩ := nameFields_spec (cl.map fun b => (b.id, b.name)) [] .nil
      have pm := sortBy_perm (fun (a b : String × Nat) => decide (a.1 < b.1)) (nameFields (cl.map fun b => (b.id, b.name)) [])
      constructor
      · rw [List.map_map]
        have nd := (pm.map (·.1)).nodup_iff.2 n1
        exact List.pairwise_map.2 ((List.pairwise_map.1 nd).imp fun h e => h (show (symL _).attr.str = (symL _).attr.str from
          congrArg (fun e : Syn => e.attr.str) e))
      · rw [List.map_map]
        refine (pm.map (·.2)).trans ?_
        rw [n2, List.map_map]
        exact .refl _
  obtain ⟨k1, k2⟩ := key _ rfl
  rw [clIds] at k2
  have l := setOf_spec ((capts.filter fun b : BindingInfo => !(decide (b.kind = .staticParameter) && !op)).map (·.id))
  have p := setOf_spec ((capts.filter fun b : BindingInfo => (decide (b.kind = .staticParameter) && !op)).map (·.id))
  refine ⟨k2.nodup_iff.2 l.1, fun x => ?_, p.1, fun x => ?_, by simp, k1, ?_⟩
  · refine k2.mem_iff.trans ((l.2 x).trans ((part _ x).trans ?_))
    show _ ∧ (!asParam op (infoAt s' x)) = true ↔ _
    cases asParam op (infoAt s' x) <;> simp
  · exact (p.2 x).trans (part _ x)
  · exact all2_map hb

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
