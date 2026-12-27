import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Convert

/-!
Steps on one variable: a new cell, a new box, an assignment, a read.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

structure CtxOk (G : Glob) (Γ : Ctx) : Prop where
  self : Γ.self ≤ G.N
  caps : Γ.caps Γ.self = false

/-- The same variables, apart from the ones that the pass made for one expression. -/
structure Same (G : Glob) (f f' : List (Nat × Val)) : Prop where
  old : ∀ x, x ≤ G.N → look f' x = look f x
  cl : ∀ ck, look f' (G.cl ck) = look f (G.cl ck)

theorem Same.refl : Same G f f := ⟨fun _ _ => rfl, fun _ => rfl⟩
theorem Same.trans (h : Same G f f') (h' : Same G f' f'') : Same G f f'' :=
  ⟨fun x l => (h'.old x l).trans (h.old x l), fun ck => (h'.cl ck).trans (h.cl ck)⟩

theorem Same.put (h : Tmp G t) (v : Val) : Same G f (put f t v) :=
  ⟨fun x l => by rw [look_put, if_neg]; have := h.new; omega,
   fun ck => by rw [look_put, if_neg]; exact (h.cl ck).symm⟩

theorem Same.del (h : Tmp G t) : Same G f (f.filter (·.1 != t)) :=
  ⟨fun x l => by rw [look_filter_ne, if_neg]; have := h.new; omega,
   fun ck => by rw [look_filter_ne, if_neg]; exact (h.cl ck).symm⟩

theorem FR.same (ok : CtxOk G Γ) (h : FR G Γ β w f f') (e : Same G f' f'') : FR G Γ β w f f'' where
  lam := h.lam
  lt := h.lt
  dom := h.dom
  captBox x a c l b := by rw [e.old _ ok.self]; exact h.captBox x a c l b
  captCell x a c l b := by rw [e.old _ ok.self]; exact h.captCell x a c l b
  box x a l c r b := by rw [e.old x l]; exact h.box x a l c r b
  slot x a l c r b := by rw [e.old x l]; exact h.slot x a l c r b
  inj := h.inj
  pend x v p := by rw [e.cl]; exact h.pend x v p

theorem Rel.same {t t' : StT} (ok : CtxOk G Γ) (h : Rel G Γ β s t) (e : Same G t.fr t'.fr) (w : t'.w = t.w) :
    Rel G Γ β s t' := ⟨w ▸ h.w, h.fr.same ok e⟩

/-! ### Reads -/

theorem primT_field (P : ProgT) (G : Glob) (hP : G.T = P) (v : Val) (n : String) (w : W)
    (h : G.field v n = some u) : primT P (.fn "getfield") [v, .sym n] w = some (.val u, w) := by
  subst hP
  unfold Glob.field at h
  split at h
  · simp only [primT, h]; rfl
  · simp at h

theorem EvT.slot' {e : Syn} (he : e.head = .bindingid) (hk : (P.info e.attr.id).kind ≠ .global)
    (h : look t.fr e.attr.id = some v) : EvT P e t (.val v) t := by
  refine Ev.succ ((Ev.const _).congr fun k => ?_)
  simp [evalT, stepT, he, hk, h]

theorem acc_field (ok : CtxOk G Γ) (hv : Var G Γ.self) (c : Γ.caps x = true) (h : look t.fr Γ.self = some v)
    (hf : G.field v (Γ.fname x) = some u) : EvT G.T (acc Γ x) t (.val u) t := by
  simp only [acc, c, if_true]
  exact .prim (.core _) (by decide) (.cons (.slot (by rw [hv.info]; exact hv.kind) h) (.cons (.sym _) .nil))
    (primT_field _ G rfl _ _ _ hf)

theorem acc_box (ok : CtxOk G Γ) (hs : Γ.caps x = true → Var G Γ.self) (hr : Rel G Γ β s t) (hx : Var G x)
    (hb : G.boxed x = true) (hc : look s.fr.cells x = some a) :
    ∃ b, EvT G.T (acc Γ x) t (.val (.box b)) t ∧ β a = some (b, x) := by
  by_cases c : Γ.caps x = true
  · obtain ⟨v, b, h1, h2, h3⟩ := hr.fr.captBox x a c hc hb
    exact ⟨b, acc_field ok (hs c) c h1 h2, h3⟩
  · have c : Γ.caps x = false := by simpa using c
    obtain ⟨b, h1, h2⟩ := hr.fr.box x a hx.le c hc hb
    refine ⟨b, ?_, h2⟩
    simp only [acc, c]
    exact .slot (by rw [hx.info]; exact hx.kind) h1

theorem acc_cell (ok : CtxOk G Γ) (hs : Γ.caps x = true → Var G Γ.self) (hr : Rel G Γ β s t) (hx : Var G x)
    (hb : G.boxed x = false) (hc : look s.fr.cells x = some a) (hv : s.w.load a = some v) :
    ∃ v', EvT G.T (acc Γ x) t (.val v') t ∧ VRw G β s.w v v' := by
  by_cases c : Γ.caps x = true
  · obtain ⟨v₀, u, u', h1, h2, h3, h4, h5⟩ := hr.fr.captCell x a c hc hb
    rw [hv] at h4; cases h4
    exact ⟨u', acc_field ok (hs c) c h1 h2, h5⟩
  · have c : Γ.caps x = false := by simpa using c
    obtain ⟨_, h2, _⟩ := hr.fr.slot x a hx.le c hc hb
    obtain ⟨v', h3, h4⟩ := h2 v hv
    refine ⟨v', ?_, h4⟩
    simp only [acc, c]
    exact .slot (by rw [hx.info]; exact hx.kind) h3

/-! ### Cells -/

/-- The variable `x` without a box gets the cell `a`, or `a` gets a new value. -/
theorem Rel.slotCell {s' : StS} {t' : StT} (hr : Rel G Γ β s t) (hx : Var G x)
    (selfs : look t'.fr Γ.self = look t.fr Γ.self) (hc : Γ.caps x = false) (hb : G.boxed x = false)
    (lam : s'.fr.lam = s.fr.lam) (pend : s'.fr.pending = s.fr.pending)
    (cells : ∀ y, look s'.fr.cells y = if y = x then some a else look s.fr.cells y)
    (lt : a < s'.w.heap.length) (len : s.w.heap.length ≤ s'.w.heap.length)
    (load : ∀ b, s'.w.load b = if b = a then ov else s.w.load b)
    (ha : a = s.w.heap.length ∨ look s.fr.cells x = some a) (hf : a ∉ s.w.frozen)
    (w : s'.w = { s.w with heap := s'.w.heap }) (w' : t'.w = t.w)
    (old : ∀ y, y ≤ G.N → y ≠ x → look t'.fr y = look t.fr y)
    (cl : ∀ ck, look t'.fr (G.cl ck) = look t.fr (G.cl ck))
    (new : (∀ v, ov = some v → ∃ v', look t'.fr x = some v' ∧ VRw G β s.w v v') ∧
      (ov = none → look t'.fr x = none ∨ (G.S.info x).isAlwaysDefined = true)) :
    Step G Γ β s β s' ∧ Rel G Γ β s' t' := by
  have ba : β a = none := by
    rcases ha with rfl | ha
    · cases h : β s.w.heap.length with
      | none => rfl
      | some p => exact absurd (hr.w.box _ p.1 p.2 h).1 (Nat.lt_irrefl _)
    · exact (hr.fr.slot x a hx.le hc ha hb).1
  have fz : s'.w.frozen = s.w.frozen := by rw [w]
  have g : Grow β s.w β s'.w := by
    refine ⟨fun _ _ h => h, len, fun _ _ h => h, fun b m => ⟨by rwa [fz], ?_⟩⟩
    rw [load, if_neg]; rintro rfl; exact hf m
  have other : ∀ y b, y ≤ G.N → Γ.caps y = false → G.boxed y = false → y ≠ x →
      look s.fr.cells y = some b → b ≠ a := by
    rintro y b hy cy by' ne h rfl
    rcases ha with rfl | ha
    · exact absurd (hr.fr.lt y _ h) (Nat.lt_irrefl _)
    · exact ne (hr.fr.inj y x b hy hx.le cy hc by' hb h ha)
  refine ⟨⟨g, fun b l _ n => ?_, fun y b hy cy by' h => ?_⟩, ⟨?_, ?_⟩⟩
  · rw [load, if_neg]
    rintro rfl
    rcases ha with rfl | ha
    · exact absurd l (Nat.lt_irrefl _)
    · exact n x hx.le hc hb ha
  · rw [cells] at h
    split at h
    · next e =>
      cases h
      subst e
      rcases ha with rfl | ha
      · exact .inr (Nat.le_refl _)
      · exact .inl ha
    · exact .inl h
  · have hw := hr.w
    refine ⟨by rw [w, w']; exact hw.log, by rw [w, w']; exact hw.oracle, by rw [w, w']; exact hw.count, ?_, ?_,
      hw.inj, ?_⟩
    · have := hw.cls.imp fun _ _ r => g.vr r
      rw [w']; rw [w] at this ⊢; exact this
    · intro b d y h
      obtain ⟨h1, h2, h3, h4⟩ := hw.box b d y h
      have ne : b ≠ a := by rintro rfl; rw [ba] at h; cases h
      rw [w', load, if_neg ne]
      refine ⟨Nat.lt_of_lt_of_le h1 len, h2, h3.imp fun _ _ r => g.vr r, h4⟩
    · intro b m
      rw [fz] at m
      refine ⟨(hw.frz b m).1, ?_⟩
      rw [(g.frz b m).2]; exact (hw.frz b m).2
  · have hh := hr.fr
    refine ⟨lam.trans hh.lam, fun y b h => ?_, fun y c => ?_, fun y b c h r => ?_, fun y b c h r => ?_,
      fun y b l c h r => ?_, fun y b l c h r => ?_, fun y z b l l' c c' r r' h h' => ?_, fun y v h => ?_⟩
    · rw [cells] at h
      split at h
      · cases h; exact lt
      · exact Nat.lt_of_lt_of_le (hh.lt y b h) len
    · rw [cells]
      split
      · simp
      · exact hh.dom y c
    · have ne : y ≠ x := by rintro rfl; simp [hc] at c
      rw [cells, if_neg ne] at h
      rw [selfs]; exact hh.captBox y b c h r
    · have ne : y ≠ x := by rintro rfl; simp [hc] at c
      rw [cells, if_neg ne] at h
      rw [selfs]
      obtain ⟨v, u, u', h1, h2, h3, h4, h5⟩ := hh.captCell y b c h r
      exact ⟨v, u, u', h1, h2, (g.frz b h3).1, (g.frz b h3).2.trans h4, g.vr h5⟩
    · have ne : y ≠ x := by rintro rfl; simp [hb] at r
      rw [cells, if_neg ne] at h
      rw [old y l ne]
      exact hh.box y b l c h r
    · rw [cells] at h
      split at h
      · next e =>
        cases h
        subst e
        rw [load, if_pos rfl]
        refine ⟨ba, fun v hv => ?_, new.2⟩
        obtain ⟨v', p, q⟩ := new.1 v hv
        exact ⟨v', p, g.vr q⟩
      · next ne =>
        rw [load, if_neg (other y b l c r ne h), old y l ne]
        obtain ⟨h1, h2, h3⟩ := hh.slot y b l c h r
        refine ⟨h1, fun v hv => ?_, h3⟩
        obtain ⟨v', p, q⟩ := h2 v hv
        exact ⟨v', p, g.vr q⟩
    · rw [cells] at h h'
      split at h <;> split at h'
      · next e e' => rw [e, e']
      · next e e' =>
        cases h
        exact absurd rfl (other z _ l' c' r' e' h')
      · next e e' =>
        cases h'
        exact absurd rfl (other y _ l c r e h)
      · exact hh.inj y z b l l' c c' r r' h h'
    · rw [pend] at h
      obtain ⟨v', p, q⟩ := hh.pend y v h
      exact ⟨v', by rw [cl]; exact p, g.vr q⟩

/-- The variable `x` gets a new cell with the box `b`. -/
theorem Rel.newBox {t' : StT} (hr : Rel G Γ β s t) (hx : Var G x) (hs : x ≠ Γ.self) (ok : CtxOk G Γ)
    (hc : Γ.caps x = false) (hb : G.boxed x = true) (cl : ∀ ck, x ≠ G.cl ck)
    (ho : OptR (VRw G β s.w) ov ov') (ht : ∀ v, ov = some v → typed G x v)
    (fr : t'.fr = put t.fr x (.box (t.w.alloc ov').1)) (w' : t'.w = (t.w.alloc ov').2) :
    ∃ β', Step G Γ β s β' (newCell x ov s) ∧ Rel G Γ β' (newCell x ov s) t' := by
  have hw := hr.w
  have hh := hr.fr
  have ba : β s.w.heap.length = none := by
    cases h : β s.w.heap.length with
    | none => rfl
    | some p => exact absurd (hw.box _ p.1 p.2 h).1 (Nat.lt_irrefl _)
  let β' : Boxes := fun a => if a = s.w.heap.length then some (t.w.heap.length, x) else β a
  have cells : ∀ y, look (newCell x ov s).fr.cells y = if y = x then some s.w.heap.length else look s.fr.cells y :=
    fun y => look_put _ _ _ _
  have load : ∀ a, (newCell x ov s).w.load a = if a = s.w.heap.length then ov else s.w.load a :=
    fun a => load_alloc _ _ _
  have lt_ne : ∀ a, a < s.w.heap.length → a ≠ s.w.heap.length := fun a h => Nat.ne_of_lt h
  have g : Grow β s.w β' (newCell x ov s).w := by
    refine ⟨fun a p h => ?_, by simp [newCell, W.alloc], fun a l h => ?_, fun a m => ⟨m, ?_⟩⟩
    · show (if _ then _ else _) = _
      rw [if_neg]; exact h
      rintro rfl; rw [ba] at h; cases h
    · show (if _ then _ else _) = _
      rw [if_neg (lt_ne a l)]; exact h
    · rw [load, if_neg]
      rintro rfl
      have := (hw.frz _ m).2
      cases q : s.w.load s.w.heap.length with
      | none => simp [q] at this
      | some v => exact absurd (load_lt q) (Nat.lt_irrefl _)
  have lt' : ∀ a, a < s.w.heap.length → a < (newCell x ov s).w.heap.length :=
    fun a l => Nat.lt_of_lt_of_le l g.len
  refine ⟨β', ⟨g, fun a l _ _ => by rw [load, if_neg (lt_ne a l)], fun y b hy cy by' h => ?_⟩, ⟨?_, ?_⟩⟩
  · rw [cells] at h
    split at h
    · next e => subst e; simp [hb] at by'
    · exact .inl h
  · refine ⟨by rw [w']; exact hw.log, by rw [w']; exact hw.oracle, by rw [w']; exact hw.count, ?_, ?_, ?_, ?_⟩
    · rw [w']; exact hw.cls.imp fun _ _ r => g.vr r
    · intro a b y h
      have load' : ∀ b, t'.w.load b = if b = t.w.heap.length then ov' else t.w.load b := by
        intro b; rw [w']; exact load_alloc _ _ _
      have len' : t'.w.heap.length = t.w.heap.length + 1 := by rw [w']; simp [W.alloc]
      by_cases e : a = s.w.heap.length
      · subst e
        have h : (if s.w.heap.length = s.w.heap.length then _ else _) = some (b, y) := h
        rw [if_pos rfl] at h
        cases h
        rw [load, if_pos rfl, load', if_pos rfl, len']
        refine ⟨by simp [newCell, W.alloc], by omega, ?_, ht⟩
        cases ho with
        | none => exact .none
        | some r => exact .some (g.vr r)
      · have h : (if a = s.w.heap.length then _ else _) = some (b, y) := h
        rw [if_neg e] at h
        obtain ⟨h1, h2, h3, h4⟩ := hw.box a b y h
        rw [load, if_neg e, load', if_neg (Nat.ne_of_lt h2), len']
        refine ⟨lt' a h1, by omega, h3.imp fun _ _ r => g.vr r, h4⟩
    · intro a a' b y y' h h'
      have h : (if a = s.w.heap.length then _ else _) = some (b, y) := h
      have h' : (if a' = s.w.heap.length then _ else _) = some (b, y') := h'
      split at h <;> split at h'
      · next e e' => rw [e, e']
      · cases h; exact absurd (hw.box _ _ _ h').2.1 (Nat.lt_irrefl _)
      · cases h'; exact absurd (hw.box _ _ _ h).2.1 (Nat.lt_irrefl _)
      · exact hw.inj a a' b y y' h h'
    · intro a m
      have m : a ∈ s.w.frozen := m
      have l : a < s.w.heap.length := by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hw.frz a m).2
        exact load_lt hv
      exact ⟨g.none a l (hw.frz a m).1, by rw [(g.frz a m).2]; exact (hw.frz a m).2⟩
  · have old : ∀ y, y ≠ x → look t'.fr y = look t.fr y := by
      intro y ne; rw [fr, look_put, if_neg ne]
    refine ⟨hh.lam, fun y b h => ?_, fun y c => ?_, fun y b c h r => ?_, fun y b c h r => ?_,
      fun y b l c h r => ?_, fun y b l c h r => ?_, fun y z b l l' c c' r r' h h' => ?_, fun y v h => ?_⟩
    · rw [cells] at h
      split at h
      · cases h; simp [newCell, W.alloc]
      · exact lt' b (hh.lt y b h)
    · rw [cells]
      split
      · simp
      · exact hh.dom y c
    · have ne : y ≠ x := by rintro rfl; simp [hc] at c
      rw [cells, if_neg ne] at h
      rw [old _ hs.symm]
      obtain ⟨v, b', h1, h2, h3⟩ := hh.captBox y b c h r
      exact ⟨v, b', h1, h2, g.box _ _ h3⟩
    · have ne : y ≠ x := by rintro rfl; simp [hc] at c
      rw [cells, if_neg ne] at h
      rw [old _ hs.symm]
      obtain ⟨v, u, u', h1, h2, h3, h4, h5⟩ := hh.captCell y b c h r
      exact ⟨v, u, u', h1, h2, (g.frz b h3).1, (g.frz b h3).2.trans h4, g.vr h5⟩
    · rw [cells] at h
      split at h
      · next e =>
        cases h
        subst e
        refine ⟨t.w.heap.length, by rw [fr, look_put, if_pos rfl]; rfl, if_pos rfl⟩
      · next ne =>
        rw [old y ne]
        obtain ⟨b', h1, h2⟩ := hh.box y b l c h r
        exact ⟨b', h1, g.box _ _ h2⟩
    · have ne : y ≠ x := by rintro rfl; simp [hb] at r
      rw [cells, if_neg ne] at h
      have hl := hh.lt y b h
      rw [load, if_neg (lt_ne b hl), old y ne]
      obtain ⟨h1, h2, h3⟩ := hh.slot y b l c h r
      refine ⟨g.none b hl h1, fun v hv => ?_, h3⟩
      obtain ⟨v', p, q⟩ := h2 v hv
      exact ⟨v', p, g.vr q⟩
    · have ne : y ≠ x := by rintro rfl; simp [hb] at r
      have ne' : z ≠ x := by rintro rfl; simp [hb] at r'
      rw [cells, if_neg ne] at h
      rw [cells, if_neg ne'] at h'
      exact hh.inj y z b l l' c c' r r' h h'
    · obtain ⟨v', p, q⟩ := hh.pend y v h
      exact ⟨v', by rw [old _ (cl _).symm]; exact p, g.vr q⟩

/-- An assignment to a variable with a box. -/
theorem Rel.boxStore {t' : StT} (ok : CtxOk G Γ) (hr : Rel G Γ β s t) (hx : β a = some (b, x))
    (hv : VRw G β s.w v v') (ht : typed G x v) (e : Same G t.fr t'.fr) (w' : t'.w = t.w.store b v') :
    Step G Γ β s β { s with w := s.w.store a v } ∧ Rel G Γ β { s with w := s.w.store a v } t' := by
  have hw := hr.w
  obtain ⟨la, lb, -, -⟩ := hw.box a b x hx
  have load : ∀ c, (s.w.store a v).load c = if c = a then some v else s.w.load c := fun c => load_store _ _ _ _ la
  have g : Grow β s.w β (s.w.store a v) := by
    refine ⟨fun _ _ h => h, by simp [W.store], fun _ _ h => h, fun c m => ⟨m, ?_⟩⟩
    rw [load, if_neg]; rintro rfl; rw [(hw.frz _ m).1] at hx; cases hx
  have k : ∀ c, c < s.w.heap.length → β c = none → (s.w.store a v).load c = s.w.load c := by
    intro c _ n
    rw [load, if_neg]; rintro rfl; rw [n] at hx; cases hx
  refine ⟨⟨g, fun c l n _ => k c l n, fun _ _ _ _ _ h => .inl h⟩, ⟨?_, (hr.fr.grow g k).same ok e⟩⟩
  refine ⟨by rw [w']; exact hw.log, by rw [w']; exact hw.oracle, by rw [w']; exact hw.count, ?_, ?_, hw.inj, ?_⟩
  · rw [w']; exact hw.cls.imp fun _ _ r => g.vr r
  · intro c d y h
    obtain ⟨h1, h2, h3, h4⟩ := hw.box c d y h
    show _ ∧ _ ∧ OptR _ ((s.w.store a v).load c) _ ∧ ∀ u, (s.w.store a v).load c = some u → _
    rw [w', load, load_store _ _ _ _ lb]
    refine ⟨by simpa [W.store] using h1, by simpa [W.store] using h2, ?_⟩
    by_cases e : c = a
    · subst e
      rw [hx] at h; cases h
      rw [if_pos rfl, if_pos rfl]
      exact ⟨.some (g.vr hv), fun u h => by cases h; exact ht⟩
    · rw [if_neg e, if_neg]
      · refine ⟨h3.imp fun _ _ r => g.vr r, h4⟩
      · rintro rfl; exact e (hw.inj _ _ _ _ _ h hx)
  · intro c m
    exact ⟨(hw.frz c m).1, by rw [(g.frz c m).2]; exact (hw.frz c m).2⟩

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
