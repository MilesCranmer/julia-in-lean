import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Closure

/-!
The converted program does what the reference does: closures, calls, and the induction over the run.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

variable {G : Glob} {Γ : Ctx}

theorem skolem {p : α → γ → Prop} (h : ∀ x, ∃ y, p x y) : ∃ f : α → γ, ∀ x, p x (f x) :=
  ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩

theorem primT_typeof : primT P (.fn "_typeof_captured_variable") [v] w = some (.val (.ty 0), w) := rfl
theorem primT_apply : primT P (.fn "apply_type") (.ty n :: vs) w = some (.val (.ty n), w) := rfl

/-- `convert_local_function_decl` makes the closure that `evalS` makes. -/
theorem functionDecl_sim (hf : Fn G Γ) (wf : Wf G) (hr : Rel G Γ β s t) (ck : ClosureKey) (hck : ck = ⟨name, Γ.lam⟩)
    {ys ps : List Nat} (hpre : ∀ i ∈ pre, ∀ t, EvT G.T i t (.val .nothing) t)
    (hys : ∀ y, y ∈ ys ↔ y ∈ G.S.captures ck) (hv : ∀ y ∈ ys, Var G y)
    (hps : ∀ y ∈ ps, y ∈ ys ∧ G.boxed y = false) (hfs : G.T.fields (G.ty ck) = some (ys.map (G.fname ck)))
    (hnd : (ys.map (G.fname ck)).Nodup) (hk : (G.T.info (G.ty ck)).kind = .global) (hct : Tmp G ct)
    (hcl : (G.T.info (G.cl ck)).kind ≠ .global) (hinj : ∀ ck', G.cl ck' = G.cl ck → ck' = ck)
    (hty : tyEx = if ps.isEmpty then bindingEx (G.ty ck) else callN (coreL "apply_type") (bindingEx (G.ty ck) ::
        ps.map fun y => callN (coreL "_typeof_captured_variable") [acc Γ y])) :
    Sim G Γ β s (match captureS G.S s (G.S.captures ck) [] s.w.frozen with
      | none => some (.bad, s)
      | some (cells, frozen) => some (.val .nothing, {
          fr := { s.fr with pending := put s.fr.pending name (.clo ck cells) }
          w := { s.w with frozen } }))
      fun k => evalT G.T k (node .block (pre ++ [latestworldIfToplevel,
        node .assign [bindingEx ct, tyEx],
        node .assign [bindingEx (G.cl ck), node (.other "new") (bindingEx ct :: ys.map (acc Γ))], tomb])) t := by
  cases hc : captureS G.S s (G.S.captures ck) [] s.w.frozen with
  | none => intro o s' e g; cases e; simp [Good] at g
  | some p =>
    obtain ⟨cells, frozen⟩ := p
    obtain ⟨c1, c2, c3, c4⟩ := captureS_spec hc (by simp)
    -- the value of each field
    have hval : ∀ t₁, Rel G Γ β s t₁ → ∀ y, ∃ w, y ∈ ys → ∃ a, look s.fr.cells y = some a ∧
        EvT G.T (acc Γ y) t₁ (.val w) t₁ ∧ (G.boxed y = true → ∃ b, w = .box b ∧ β a = some (b, y)) ∧
        (G.boxed y = false → a ∈ frozen ∧ ∃ v, s.w.load a = some v ∧ VRw G β s.w v w) := by
      intro t₁ hr₁ y
      by_cases m : y ∈ ys
      · obtain ⟨a, ha⟩ := (c2 y).2 (.inr ((hys y).1 m))
        obtain ⟨l, q⟩ := c1 _ ha
        have hy := hv y m
        cases hb : G.boxed y with
        | true =>
          obtain ⟨b, h1, h2⟩ := acc_box hf.toCtxOk (hf.var _) hr₁ hy hb l
          exact ⟨.box b, fun _ => ⟨a, l, h1, fun _ => ⟨b, rfl, h2⟩, fun h => by cases h⟩⟩
        | false =>
          obtain ⟨m', q⟩ := q hb
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 q
          obtain ⟨w, h1, h2⟩ := acc_cell hf.toCtxOk (hf.var _) hr₁ hy hb l hv
          exact ⟨w, fun _ => ⟨a, l, h1, fun h => (by cases h), fun _ => ⟨m', v, hv, h2⟩⟩⟩
      · exact ⟨.nothing, fun h => absurd h m⟩
    -- the type
    have ety : EvT G.T tyEx t (.val (.ty (G.ty ck))) t := by
      have e0 : EvT G.T (bindingEx (G.ty ck)) t (.val (.ty (G.ty ck))) t := .tyName hk (by simp [hfs])
      rw [hty]
      split
      · exact e0
      · refine EvT.prim (w := t.w) (.core _) (by decide) (.cons e0 (args_run (g := fun _ => .ty 0) fun y m => ?_)) primT_apply
        obtain ⟨w, h⟩ := hval t hr y
        obtain ⟨_, _, h, _⟩ := h (hps y m).1
        exact EvT.prim (w := t.w) (.core _) (by decide) (.cons h .nil) primT_typeof
    let t1 : StT := { t with fr := put t.fr ct (.ty (G.ty ck)) }
    have hr1 : Rel G Γ β s t1 := hr.same hf.toCtxOk (Same.put hct _) rfl
    obtain ⟨val, hval⟩ := skolem (hval t1 hr1)
    let obj : Val := .obj (G.ty ck) (ys.map val)
    let t2 : StT := { t with fr := put t1.fr (G.cl ck) obj }
    have enew : EvT G.T (node .assign [bindingEx (G.cl ck), node (.other "new") (bindingEx ct :: ys.map (acc Γ))]) t1
        (.val obj) t2 := by
      refine .assign rfl (.new (.cons (.slot hct.kind (by show look (put _ _ _) _ = _; rw [look_put, if_pos rfl]))
        (args_run fun y m => ?_)))
      obtain ⟨_, _, h, _⟩ := hval y m
      exact h
    -- the closure
    have hcells : ∀ x a, look cells x = some a → x ∈ ys ∧ look s.fr.cells x = some a := by
      intro x a h
      have m := look_mem h
      refine ⟨(hys x).2 ?_, (c1 _ m).1⟩
      rcases (c2 x).1 ⟨a, m⟩ with h | h
      · simp at h
      · exact h
    have hfield : ∀ x ∈ ys, G.field obj (G.fname ck x) = some (val x) := by
      intro x m
      simp only [Glob.field, obj, hfs, Option.bind_some]
      exact lookup_fields hnd m
    have g : Grow β s.w β { s.w with frozen } :=
      ⟨fun _ _ h => h, Nat.le_refl _, fun _ _ h => h, fun a m => ⟨c3 a m, rfl⟩⟩
    have hclo : VRw G β { s.w with frozen } (.clo ck cells) obj := by
      have pick : ∀ x, ∃ v, ∀ a, look cells x = some a → G.boxed x = false →
          a ∈ frozen ∧ s.w.load a = some v ∧ VRw G β s.w v (val x) := by
        intro x
        by_cases q : ∃ a, look cells x = some a ∧ G.boxed x = false
        · obtain ⟨a, h, hb⟩ := q
          obtain ⟨m, l⟩ := hcells x a h
          obtain ⟨a', l', -, -, h2⟩ := hval x m
          rw [l] at l'; cases l'
          obtain ⟨m', v, h3, h4⟩ := h2 hb
          exact ⟨v, fun a' h' _ => by rw [h] at h'; cases h'; exact ⟨m', h3, h4⟩⟩
        · exact ⟨.nothing, fun a h hb => absurd ⟨a, h, hb⟩ q⟩
      obtain ⟨vs, hvs⟩ := skolem pick
      refine .clo ck cells _ vs val (fun x => ?_) (fun x a h hb => ?_) (fun x a h hb => ?_) fun x a h hb => ?_
      · constructor
        · intro m
          obtain ⟨a, h⟩ := (c2 x).2 (.inr m)
          exact look_ne_none h
        · intro h
          cases e : look cells x with
          | none => exact absurd e h
          | some a => exact (hys x).1 (hcells x a e).1
      · obtain ⟨m, l⟩ := hcells x a h
        obtain ⟨a', l', -, h1, -⟩ := hval x m
        rw [l] at l'; cases l'
        obtain ⟨b, h1, h2⟩ := h1 hb
        exact ⟨b, by rw [← h1]; exact hfield x m, h2⟩
      · obtain ⟨h1, h2, -⟩ := hvs x a h hb
        exact ⟨h1, h2, hfield x (hcells x a h).1⟩
      · exact g.vr (hvs x a h hb).2.2
    intro o s' e _
    cases e
    refine ⟨β, .val .nothing, t2, ?_, ⟨g, fun _ _ _ _ => rfl, fun _ _ _ _ _ h => .inl h⟩, ⟨?_, ?_⟩, .val (.atom rfl)⟩
    · refine (List.append_assoc pre [_, _, _] [tomb] ▸ EvT.block (es := pre ++ [_, _, _]) ?_ .tomb :)
      have : ∀ {l : List Syn}, (∀ i ∈ l, ∀ t, EvT G.T i t (.val .nothing) t) → Runs G.T l t t := by
        intro l h
        induction l with
        | nil => exact .nil
        | cons a l ih => exact .cons (h a (List.mem_cons_self ..) t) (ih fun i m => h i (List.mem_cons_of_mem _ m))
      exact (this hpre).append (.cons .latest (.cons (.assign rfl ety) (.cons enew .nil)))
    · have hw := hr.w
      refine ⟨hw.log, hw.oracle, hw.count, hw.cls.imp fun _ _ r => g.vr r, fun a b x h => ?_, hw.inj, fun a m => ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hw.box a b x h
        exact ⟨h1, h2, h3.imp fun _ _ r => g.vr r, h4⟩
      · rcases c4 a m with m | ⟨x, mx, hb, l⟩
        · exact hw.frz a m
        · obtain ⟨b, hb'⟩ := (c2 x).2 (.inr mx)
          obtain ⟨l', q⟩ := c1 _ hb'
          have e : a = b := by rw [l] at l'; exact Option.some.inj l'
          subst e
          refine ⟨?_, (q hb).2⟩
          by_cases c : Γ.caps x = true
          · obtain ⟨_, _, _, _, _, m, _⟩ := hr.fr.captCell x a c l hb
            exact (hw.frz a m).1
          · exact (hr.fr.slot x a (hv x ((hys x).2 mx)).le (by simpa using c) l hb).1
    · have hh := (hr1.fr.grow g fun _ _ _ => rfl)
      have ne : ∀ x, x ≤ G.N → x ≠ G.cl ck := fun x l h => by have := wf.cl ck; omega
      have old : ∀ x, x ≤ G.N → look t2.fr x = look t1.fr x := fun x l => by
        show look (put _ _ _) _ = _; rw [look_put, if_neg (ne x l)]
      refine ⟨hh.lam, hh.lt, hh.dom, ?_, ?_, ?_, ?_, hh.inj, ?_⟩
      · intro x a c l b; rw [old _ hf.self]; exact hh.captBox x a c l b
      · intro x a c l b; rw [old _ hf.self]; exact hh.captCell x a c l b
      · intro x a l c r b; rw [old x l]; exact hh.box x a l c r b
      · intro x a l c r b; rw [old x l]; exact hh.slot x a l c r b
      · intro x v h
        have h : look (put s.fr.pending name (.clo ck cells)) x = some v := h
        rw [look_put] at h
        show ∃ v', look (put _ _ _) _ = _ ∧ _
        split at h
        · next e =>
          cases h
          subst e
          rw [← hck]
          exact ⟨obj, by rw [look_put, if_pos rfl], hclo⟩
        · next e =>
          rw [look_put, if_neg]
          · exact hh.pend x v h
          · intro q
            have := hinj _ q
            rw [hck] at this
            exact e (by injection this)

/-- The first method definition assigns the closure to its name. -/
theorem methodDefs_core (hf : Fn G Γ) (wf : Wf G) (hr : Rel G Γ β s t) (hx : Var G x) (hs : x ≠ Γ.self)
    (hk : (G.T.info (G.cl ⟨x, Γ.lam⟩)).kind ≠ .global) (ha : Asg G Γ x (bindingEx (G.cl ⟨x, Γ.lam⟩)) r)
    (e : (match look s.fr.pending x with
      | none => some (.bad, s)
      | some f => match assignS G.S x f { s with fr := { s.fr with
          pending := s.fr.pending.filter (·.1 != x) } } with
        | (.val _, s) => some (.val .nothing, s)
        | r => some r) = some (o, s')) (g : Good o = true) :
    ∃ β' o' t', EvT G.T r t o' t' ∧ Step G Γ β s β' s' ∧ Rel G Γ β' s' t' ∧
      ((o = .val .nothing ∧ ∃ w, o' = .val w) ∨ (done o' = true ∧ OR (VRw G β' s'.w) o o')) := by
  cases hp : look s.fr.pending x with
  | none => rw [hp] at e; cases e; simp [Good] at g
  | some f =>
    rw [hp] at e
    let s1 : StS := { s with fr := { s.fr with pending := s.fr.pending.filter (·.1 != x) } }
    obtain ⟨f', h1, h2⟩ := hr.fr.pend x f hp
    have hr1 : Rel G Γ β s1 t := by
      refine ⟨hr.w, ?_⟩
      have hh := hr.fr
      refine ⟨hh.lam, hh.lt, hh.dom, hh.captBox, hh.captCell, hh.box, hh.slot, hh.inj, fun y v h => ?_⟩
      have h : look (s.fr.pending.filter (·.1 != x)) y = some v := h
      rw [look_filter_ne] at h
      split at h
      · cases h
      · exact hh.pend y v h
    have st : Step G Γ β s β s1 := ⟨.refl, fun _ _ _ _ => rfl, fun _ _ _ _ _ h => .inl h⟩
    have main := asg_val hf.toCtxOk (hf.var _) hr1 wf.cl hx hs h2 (.slot hk h1) ha
    match q : assignS G.S x f s1 with
    | (o₁, s₁) =>
      have e : (match (o₁, s₁) with
        | (.val _, s) => some (.val .nothing, s)
        | r => some r) = some (o, s') := by rw [← q]; exact e
      have g₁ : Good o₁ = true := by
        cases o₁ <;> simp at e <;> first | rfl | (rw [← e.1] at g; exact g)
      obtain ⟨β', o', t', h3, h4, h5, h6⟩ := main o₁ s₁ (by rw [q]) g₁
      cases h6 with
      | val hv => cases e; exact ⟨β', _, t', h3, st.trans h4, h5, .inl ⟨rfl, _, rfl⟩⟩
      | brk hv => cases e; exact ⟨β', _, t', h3, st.trans h4, h5, .inr ⟨rfl, .brk hv⟩⟩
      | ret hv => cases e; exact ⟨β', _, t', h3, st.trans h4, h5, .inr ⟨rfl, .ret hv⟩⟩
      | thr => cases e; exact ⟨β', _, t', h3, st.trans h4, h5, .inr ⟨rfl, .thr⟩⟩

/-! ### Calls -/

/-- `Box` for each argument that needs one. -/
abbrev Boxing (G : Glob) (ps : List Nat) (bs : List Syn) : Prop :=
  All2 (fun p b => ∃ a : Attr, a.id = p ∧ b = node .assign [var a, callN (coreL "Box") [var a]])
    (ps.filter G.boxed) bs

/-- The function `Γ` of a method of the closure `ck`. -/
def methCtx (G : Glob) (ck : ClosureKey) (lam self : Nat) : Ctx :=
  { lam, self, caps := (G.S.captures ck).contains, fname := G.fname ck }

/-- `m'` is the converted form of the method `m` of the closure `ck`. -/
def MethOk (G : Glob) (ck : ClosureKey) (m m' : Meth) : Prop :=
  ∃ self rest bs c cs, m.params = self :: rest ∧ m'.params = m.params ∧ m.params.Nodup ∧
    (∀ p ∈ m.params, Var G p ∧ (G.S.captures ck).contains p = false ∧ (G.S.info p).type = none) ∧
    G.boxed self = false ∧ m'.body = node .block (bs ++ c :: cs) ∧ Boxing G m.params bs ∧
    Conv G (methCtx G ck m.lam self) m.body (node .block (c :: cs))

structure Linked (G : Glob) : Prop extends Wf G where
  meth : ∀ ck n, match pick G.S.methods (· = ck) n with
    | none => pick G.T.methods (· = G.ty ck) n = none
    | some m => ∃ m', pick G.T.methods (· = G.ty ck) n = some m' ∧ MethOk G ck m m'
  arities : ∀ ck, aritiesOf G.S.methods (· = ck) = aritiesOf G.T.methods (· = G.ty ck)

theorem params_sim (ok : CtxOk G Γ) (wf : Wf G) : ∀ (l : List (Nat × Val)) (bs : List Syn) (β : Boxes) (s : StS) (t : StT),
    Rel G Γ β s t →
    (∀ p ∈ l, Var G p.1 ∧ Γ.caps p.1 = false ∧ (G.S.info p.1).type = none ∧ (G.boxed p.1 = true → p.1 ≠ Γ.self)) →
    (l.map (·.1)).Nodup → (∀ p ∈ l, ∃ v', look t.fr p.1 = some v' ∧ VRw G β s.w p.2 v') →
    Boxing G (l.map (·.1)) bs →
    ∃ β' t', Runs G.T bs t t' ∧ Step G Γ β s β' (newCells l s) ∧ Rel G Γ β' (newCells l s) t'
  | [], bs, β, s, t, hr, _, _, _, hb => by
    cases hb
    exact ⟨β, t, .nil, .refl, hr⟩
  | (x, v) :: l, bs, β, s, t, hr, hp, hn, hv, hb => by
    obtain ⟨hx, hc, hty, hs⟩ := hp _ (List.mem_cons_self ..)
    obtain ⟨v', l1, r1⟩ := hv _ (List.mem_cons_self ..)
    simp only [List.map_cons, List.nodup_cons] at hn
    have ne : ∀ p ∈ l, p.1 ≠ x := fun p m e => hn.1 (e ▸ List.mem_map_of_mem m)
    have hp' := fun p m => hp p (List.mem_cons_of_mem _ m)
    cases b : G.boxed x with
    | false =>
      have hb' : Boxing G (l.map (·.1)) bs := by simpa [Boxing, List.filter, b] using hb
      have len : (newCell x (some v) s).w.heap.length = s.w.heap.length + 1 := by simp [newCell, W.alloc]
      obtain ⟨h1, h2⟩ := hr.slotCell (s' := newCell x (some v) s) (t' := t) (a := s.w.heap.length) (ov := some v)
        hx rfl hc b rfl rfl (fun y => look_put _ _ _ _) (by omega) (by omega) (fun c => load_alloc _ _ _) (.inl rfl)
        (fun m => absurd (frozen_lt hr.w _ m) (Nat.lt_irrefl _)) rfl rfl (fun _ _ _ => rfl) (fun _ => rfl)
        ⟨fun u e => by cases e; exact ⟨v', l1, r1⟩, fun e => by cases e⟩
      obtain ⟨β', t', h3, h4, h5⟩ := params_sim ok wf l bs β _ t h2 hp' hn.2 (fun p m => by
        obtain ⟨w, q1, q2⟩ := hv p (List.mem_cons_of_mem _ m)
        exact ⟨w, q1, h1.toGrow.vr q2⟩) hb'
      exact ⟨β', t', h3, h1.trans h4, h5⟩
    | true =>
      have hb' : Boxing G (x :: l.map (·.1)) bs := hb
      simp only [Boxing, List.filter, b] at hb'
      cases hb' with
      | @cons _ b₀ _ bs ha hb' =>
        obtain ⟨a, rfl, rfl⟩ := ha
        let t1 : StT := { fr := put t.fr a.id (.box (t.w.alloc (some v')).1), w := (t.w.alloc (some v')).2 }
        have e1 : EvT G.T (node .assign [var a, callN (coreL "Box") [var a]]) t (.val (.box (t.w.alloc (some v')).1)) t1 := by
          refine EvT.assign (t' := { t with w := (t.w.alloc (some v')).2 }) rfl
            (.prim (.core _) (by decide) (.cons (.slot' rfl ?_ l1) .nil) rfl)
          show (G.T.info a.id).kind ≠ _
          rw [hx.info]; exact hx.kind
        obtain ⟨β₁, h1, h2⟩ := hr.newBox (t' := t1) hx (hs b) ok hc b
          (fun ck e => by have := wf.cl ck; have := hx.le; omega) (.some r1)
          (fun u _ ty t h => by rw [hty] at h; cases h) rfl rfl
        obtain ⟨β', t', h3, h4, h5⟩ := params_sim ok wf l bs β₁ _ t1 h2 hp' hn.2 (fun p m => by
          obtain ⟨w, q1, q2⟩ := hv p (List.mem_cons_of_mem _ m)
          exact ⟨w, by show look (put _ _ _) _ = _; rw [look_put, if_neg (ne p m)]; exact q1, h1.toGrow.vr q2⟩) hb'
        exact ⟨β', t', .cons e1 h3, h1.trans h4, h5⟩

theorem pick_length (h : pick ms same n = some m) : m.params.length = n + 1 := by
  unfold pick at h
  obtain ⟨p, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.mem_of_getLast? h1
  simp at this
  exact this.2.2

theorem zip_look {R : Val → Val → Prop} (h : All2 R vs vs') : ∀ {ps : List Nat}, ps.Nodup → ps.length = vs.length →
    (∀ p ∈ ps.zip vs, ∃ v', look (ps.zip vs') p.1 = some v' ∧ R p.2 v') ∧ (ps.zip vs).map (·.1) = ps := by
  induction h with
  | nil => intro ps _ h; cases ps <;> simp at h ⊢
  | @cons v v' vs vs' r _ ih =>
    intro ps hn hl
    cases ps with
    | nil => simp at hl
    | cons x ps =>
      simp only [List.nodup_cons] at hn
      obtain ⟨h1, h2⟩ := ih hn.2 (by simpa using hl)
      refine ⟨fun p m => ?_, by simp [h2]⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨v', by simp [look], r⟩
      · obtain ⟨w, q1, q2⟩ := h1 p m
        refine ⟨w, ?_, q2⟩
        have ne : p.1 ≠ x := by
          intro e
          have : p.1 ∈ (ps.zip vs).map (·.1) := List.mem_map_of_mem m
          rw [h2, e] at this
          exact hn.1 this
        have : (p.1 == x) = false := by simpa using ne
        simp only [look, List.zip_cons_cons, List.lookup_cons, this]
        exact q1

theorem call_sim (L : Linked G) (hr : Rel G Γ β s t) (hv : VRw G β s.w f f') (ha : All2 (VRw G β s.w) as as')
    (ih : ∀ Γ, Fn G Γ → SimEv G Γ (Conv G Γ) (evalS G.S n) (evalT G.T)) :
    Sim G Γ β s (callS G.S (evalS G.S n) f as s) fun k => callT G.T (evalT G.T k) f' as' t := by
  cases hv with
  | atom h => cases f <;> simp [Val.atom] at h <;> (intro o s' e g; cases e; simp [Good] at g)
  | clo ck cells vs v w dom box cell val =>
    have hlink := L.meth ck as.length
    simp only [callS, callT, ← ha.length]
    cases hp : pick G.S.methods (· = ck) as.length with
    | none =>
      rw [hp] at hlink
      simp only [hlink]
      exact .ret hr fun _ => .thr
    | some m =>
      rw [hp] at hlink
      obtain ⟨m', hp', self, rest, bs, c, cs, e1, e2, hn, hps, hself, hbody, hbs, hcv⟩ := hlink
      simp only [hp']
      let Γ' := methCtx G ck m.lam self
      have hself' := hps self (by rw [e1]; exact List.mem_cons_self ..)
      have hf : Fn G Γ' := ⟨⟨hself'.1.le, hself'.2.1⟩, fun _ _ => hself'.1⟩
      let f := Val.clo ck cells
      let f' := Val.obj (G.ty ck) vs
      have hv : VRw G β s.w f f' := .clo ck cells vs v w dom box cell val
      let s0 : StS := { fr := { lam := m.lam, cells }, w := s.w }
      let t0 : StT := { fr := m'.params.zip (f' :: as'), w := t.w }
      have hz := zip_look (All2.cons hv ha) hn (pick_length hp)
      have hfself : look t0.fr self = some f' := by
        show look (m'.params.zip _) self = _
        rw [e2, e1]; simp [look]
      have caps : ∀ x, (G.S.captures ck).contains x = true ↔ look cells x ≠ none := fun x => by rw [← dom]; simp
      have hr0 : Rel G Γ' β s0 t0 := by
        refine ⟨hr.w, rfl, fun x a h => ?_, fun x c => (caps x).1 c, fun x a _ h b => ?_, fun x a _ h b => ?_,
          fun x a _ c h _ => ?_, fun x a _ c h _ => ?_, fun x _ a _ _ c _ _ _ h _ => ?_, fun x v h => ?_⟩
        · cases b : G.boxed x with
          | true => obtain ⟨b, -, h2⟩ := box x a h b; exact (hr.w.box _ _ _ h2).1
          | false => exact load_lt (cell x a h b).2.1
        · obtain ⟨d, h1, h2⟩ := box x a h b
          exact ⟨f', d, hfself, h1, h2⟩
        · obtain ⟨h1, h2, h3⟩ := cell x a h b
          exact ⟨f', v x, w x, hfself, h3, h1, h2, val x a h b⟩
        all_goals first
          | (have c : (G.S.captures ck).contains x = false := c
             have := (caps x).2 (by rw [show look cells x = some a from h]; simp)
             rw [c] at this; cases this)
          | simp [s0, look] at h
      have hbs' : Boxing G ((m.params.zip (f :: as)).map (·.1)) bs := by rw [hz.2]; exact hbs
      obtain ⟨β₁, t1, run, st1, hr1⟩ := params_sim hf.toCtxOk L.toWf (m.params.zip (f :: as)) bs β s0 t0 hr0
        (fun p hm => by
          have hm : p.1 ∈ m.params := by rw [← hz.2]; exact List.mem_map_of_mem hm
          obtain ⟨q1, q2, q3⟩ := hps p.1 hm
          exact ⟨q1, q2, q3, fun b e => by
            have e : p.1 = self := e
            rw [e, hself] at b; cases b⟩)
        (by rw [hz.2]; exact hn) (fun p hm => by
          have := hz.1 p hm
          rwa [← e2] at this) hbs'
      intro o s' e g
      -- the body
      have key : ∀ o₁ s₁, evalS G.S n m.body (newCells (m.params.zip (f :: as)) s0) = some (o₁, s₁) →
          Good o₁ = true → ∃ β' o' t', EvT G.T m'.body t0 o' t' ∧ OR (VRw G β' s₁.w) o₁ o' ∧
            Step G Γ β s β' { fr := s.fr, w := s₁.w } ∧ Rel G Γ β' { fr := s.fr, w := s₁.w } { fr := t.fr, w := t'.w } := by
        intro o₁ s₁ h g
        obtain ⟨β', o', t', h1, h2, h3, h4⟩ := ih Γ' hf _ _ _ _ _ hcv hr1 o₁ s₁ h g
        have st := st1.trans h2
        have keep : ∀ a, a < s.w.heap.length → β a = none → s₁.w.load a = s.w.load a := fun a l e =>
          st.keep a l e fun x _ c _ h => by
            have c : (G.S.captures ck).contains x = false := c
            have := (caps x).2 (by rw [show look cells x = some a from h]; simp)
            rw [c] at this; cases this
        refine ⟨β', o', t', ?_, h4, ⟨st.toGrow, fun a l e _ => keep a l e, fun _ _ _ _ _ h => .inl h⟩,
          ⟨h3.w, hr.fr.grow st.toGrow keep⟩⟩
        rw [hbody]
        refine Ev.succ (run.seq (some (o', t')) (fun v => ?_) .nothing)
        obtain ⟨k₀, h1⟩ := h1
        refine ⟨k₀, fun k hk => ?_⟩
        have := h1 (k + 1) (by omega)
        exact (by cases cs <;> exact this)
      revert e
      cases hb : evalS G.S n m.body (newCells (m.params.zip (f :: as)) s0) with
      | none =>
        intro e
        cases (show returned none s.fr = some (o, s') from e)
      | some p =>
        obtain ⟨o₁, s₁⟩ := p
        intro e
        have e : returned (some (o₁, s₁)) s.fr = some (o, s') := e
        have g₁ : Good o₁ = true := by
          cases o₁ <;> first | rfl | (cases e; exact g)
        obtain ⟨β', o', t', h1, h2, h3, h4⟩ := key o₁ s₁ hb g₁
        have fin : ∀ o₂ : Out, returned (some (o', t')) t.fr = some (o₂, { fr := t.fr, w := t'.w }) →
            Ev (fun k => returned (evalT G.T k m'.body t0) t.fr) (some (o₂, { fr := t.fr, w := t'.w })) := fun o₂ q =>
          Ev.bind (g := fun _ r => returned r t.fr) h1 ((Ev.const _).congr fun _ => q)
        cases h2 with
        | val hv => cases e; exact ⟨β', _, _, fin _ rfl, h3, h4, .val hv⟩
        | ret hv => cases e; exact ⟨β', _, _, fin _ rfl, h3, h4, .val hv⟩
        | thr => cases e; exact ⟨β', _, _, fin _ rfl, h3, h4, .thr⟩
        | brk hv => cases e; simp [Good] at g

/-! ### Applying a function -/

theorem primT_notfn (h : ∀ n, f ≠ .fn n) : primT P f as w = none := by
  unfold primT; split <;> simp_all

section
variable {callS' : Val → List Val → StS → Res FrS} {callT' : Nat → Val → List Val → StT → Res (List (Nat × Val))}
  {arS arT : Val → List Nat}

theorem callAuto_sim (hc : ∀ {β s t f f' as as'}, Rel G Γ β s t → VRw G β s.w f f' → All2 (VRw G β s.w) as as' →
      Sim G Γ β s (callS' f as s) fun k => callT' k f' as' t)
    (har : ∀ {β w f f'}, VRw G β w f f' → arS f = arT f') (hr : Rel G Γ β s t) (hv : VRw G β s.w f f') :
    Sim G Γ β s (callAuto arS callS' f s) fun k => callAuto arT (callT' k) f' t := by
  have ho := hr.w.oracle
  let s1 : StS := { s with w := s.w.ask.2 }
  let t1 : StT := { t with w := t.w.ask.2 }
  have st : Step G Γ β s β s1 := .same rfl rfl rfl
  have hr1 : Rel G Γ β s1 t1 := by
    refine ⟨⟨hr.w.log, ?_, hr.w.count, hr.w.cls, hr.w.box, hr.w.inj, hr.w.frz⟩,
      hr.fr.grow (.same rfl rfl) fun _ _ _ => rfl⟩
    simp only [s1, t1, W.ask, ho]
  have hv1 : VRw G β s1.w f f' := hv
  have hb : t.w.ask.1 = s.w.ask.1 := by simp only [W.ask, ho]
  refine .step st ?_
  simp only [callAuto, hb, ← har hv]
  cases s.w.ask.1 with
  | false => exact .ret hr1 fun _ => .val (.atom rfl)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    split
    · exact hc hr1 hv1 .nil
    · split
      · exact hc hr1 hv1 (.cons (.atom rfl) .nil)
      · split
        · exact hc hr1 hv1 (.cons (.atom rfl) (.cons (.atom rfl) .nil))
        · exact .ret hr1 fun _ => .val (.atom rfl)

theorem callEach_sim (hc : ∀ {β s t f f' as as'}, Rel G Γ β s t → VRw G β s.w f f' → All2 (VRw G β s.w) as as' →
      Sim G Γ β s (callS' f as s) fun k => callT' k f' as' t)
    (har : ∀ {β w f f'}, VRw G β w f f' → arS f = arT f') (hr : Rel G Γ β s t) (hv : All2 (VRw G β s.w) fs fs') :
    Sim G Γ β s (callEach arS callS' fs s) fun k => callEach arT (callT' k) fs' t := by
  induction fs generalizing β s t fs' with
  | nil => cases hv; exact .ret hr fun _ => .val (.atom rfl)
  | cons f fs ih =>
    cases hv with
    | cons h1 h2 => exact (callAuto_sim hc har hr h1).bind fun _ _ _ _ _ st hr _ => ih hr (h2.imp fun _ _ r => st.toGrow.vr r)

theorem applyV_sim (hc : ∀ {β s t f f' as as'}, Rel G Γ β s t → VRw G β s.w f f' → All2 (VRw G β s.w) as as' →
      Sim G Γ β s (callS' f as s) fun k => callT' k f' as' t)
    (har : ∀ {β w f f'}, VRw G β w f f' → arS f = arT f') (hr : Rel G Γ β s t) (hv : VRw G β s.w f f')
    (ha : All2 (VRw G β s.w) as as') :
    Sim G Γ β s (applyV arS callS' f as s) fun k => match primT G.T f' as' t.w with
      | some (o, w) => some (o, { t with w })
      | none => applyV arT (callT' k) f' as' t := by
  cases hv with
  | clo ck cells vs v w dom box cell val =>
    have : primT G.T (.obj (G.ty ck) vs) as' t.w = none := by simp [primT]
    simp only [this]
    exact hc hr (.clo ck cells vs v w dom box cell val) ha
  | atom hat =>
    cases f with
    | fn name =>
      by_cases hn : name = "call"
      · subst hn
        have : primT G.T (.fn "call") as' t.w = none := by simp [primT]
        simp only [this]
        cases ha with
        | nil => intro o s' e g; simp [applyV, prim] at e; rw [← e.1] at g; simp [Good] at g
        | cons h1 h2 =>
          cases h2 with
          | nil => exact callAuto_sim hc har hr h1
          | cons _ _ => intro o s' e g; simp [applyV, prim] at e; rw [← e.1] at g; simp [Good] at g
      by_cases hn' : name = "callall"
      · subst hn'
        have : primT G.T (.fn "callall") as' t.w = none := by simp [primT]
        simp only [this]
        cases ha with
        | cons _ _ => intro o s' e g; simp [applyV, prim] at e; rw [← e.1] at g; simp [Good] at g
        | nil =>
          have ho := hr.w.oracle
          let s1 : StS := { s with w := s.w.ask.2 }
          let t1 : StT := { t with w := t.w.ask.2 }
          have hr1 : Rel G Γ β s1 t1 := by
            refine ⟨⟨hr.w.log, ?_, hr.w.count, hr.w.cls, hr.w.box, hr.w.inj, hr.w.frz⟩,
      hr.fr.grow (.same rfl rfl) fun _ _ _ => rfl⟩
            simp only [s1, t1, W.ask, ho]
          have hb : t.w.ask.1 = s.w.ask.1 := by simp only [W.ask, ho]
          refine .step (β' := β) (s' := s1) (.same rfl rfl rfl) ?_
          simp only [applyV, hb]
          cases s.w.ask.1 with
          | false => exact .ret hr1 fun _ => .val (.atom rfl)
          | true => exact callEach_sim hc har hr1 hr1.w.cls.reverse
      · have eS : applyV arS callS' (.fn name) as s = some ((prim name as s.w).1, { s with w := (prim name as s.w).2 }) := by
          unfold applyV; split <;> simp_all
        have eT : ∀ k, applyV arT (callT' k) (.fn name) as' t =
            some ((prim name as' t.w).1, { t with w := (prim name as' t.w).2 }) := by
          intro k; unfold applyV; split <;> simp_all
        intro o s' e g
        rw [eS] at e
        cases e
        have hp := prim_names g
        have : primT G.T (.fn name) as' t.w = none := by
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [primT]
        obtain ⟨h1, h2, h3, h4⟩ := prim_sim hr.w ha g
        have st : Step G Γ β s β { s with w := (prim name as s.w).2 } := .same h3 h4 rfl
        refine ⟨β, _, { t with w := (prim name as' t.w).2 }, (Ev.const _).congr fun k => ?_, st, ⟨h2, ?_⟩,
          h1.imp fun _ _ r => st.toGrow.vr r⟩
        · simp only [this, eT]
        · exact hr.fr.grow st.toGrow fun a _ _ => by simp [W.load, h3]
    | clo _ _ | box _ | obj _ _ | ty _ => simp [Val.atom] at hat
    | int _ | bool _ | nothing | str _ | sym _ =>
      refine (hc hr (.atom hat) ha).congr fun k => ?_
      rw [primT_notfn (by simp)]
      rfl

theorem primT_none (hv : VRw G β s.w f f') (e : applyV arS callS' f as s = some (o, s')) (g : Good o = true) (as' : List Val) (w : W) :
    primT G.T f' as' w = none := by
  cases hv with
  | clo => exact primT_notfn (by simp)
  | atom hat =>
    cases f with
    | fn name =>
      have : name = "call" ∨ name = "callall" ∨ Good (prim name as s.w).1 = true := by
        unfold applyV at e
        split at e
        · next h => injection h with h; exact .inl h
        · next h => injection h with h; exact .inr (.inl h)
        · next h _ _ => injection h with h; subst h; cases e; exact .inr (.inr g)
        · exact absurd rfl (‹∀ n, Val.fn name = .fn n → False› name)
      rcases this with rfl | rfl | h
      · simp [primT]
      · simp [primT]
      · rcases prim_names h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [primT]
    | _ => first | exact primT_notfn (by simp) | simp [Val.atom] at hat

/-- `applyV_sim` without the functions of `Core`. -/
theorem applyV_sim' (hc : ∀ {β s t f f' as as'}, Rel G Γ β s t → VRw G β s.w f f' → All2 (VRw G β s.w) as as' →
      Sim G Γ β s (callS' f as s) fun k => callT' k f' as' t)
    (har : ∀ {β w f f'}, VRw G β w f f' → arS f = arT f') (hr : Rel G Γ β s t) (hv : VRw G β s.w f f')
    (ha : All2 (VRw G β s.w) as as') :
    Sim G Γ β s (applyV arS callS' f as s) fun k => applyV arT (callT' k) f' as' t := by
  intro o s' e g
  have := applyV_sim hc har hr hv ha o s' e g
  simpa only [primT_none hv e g] using this

end

/-! ### The whole simulation -/

theorem evalS_succ (P : ProgS) (n : Nat) (e : Syn) (s : StS) : evalS P (n + 1) e s = stepS P (evalS P n) e s := rfl

abbrev armsS : ProgS → Val → List Nat := fun P => fun | .clo ck _ => aritiesOf P.methods (· = ck) | _ => []
abbrev armsT : ProgT → Val → List Nat := fun P => fun | .obj ty _ => aritiesOf P.methods (· = ty) | _ => []

theorem arms_eq (L : Linked G) (h : VRw G β w f f') : armsS G.S f = armsT G.T f' := by
  cases h with
  | atom h => cases f <;> first | rfl | simp [Val.atom] at h
  | clo ck => exact L.arities ck

/-- The forms that keep their head. -/
def catchK (c : Sta φ → Res φ) (el : Option (Sta φ → Res φ)) (r : Res φ) : Res φ :=
  match r with
  | none => none
  | some (.thr _, s) => c s
  | some (.val v, s) => match el with
    | some el => el s
    | none => some (.val v, s)
  | r => r

def finallyK (f : Sta φ → Res φ) (r : Res φ) : Res φ :=
  match r with
  | none => none
  | some (.stuck, s) => some (.stuck, s)
  | some (.bad, s) => some (.bad, s)
  | some (o, s) => match f s with
    | some (.val _, s) => some (o, s)
    | r => r

theorem control_catch {ev : Syn → Sta φ → Res φ} {app} : JuliaLowering.scope.control ev app (.mk .trycatchelse a (e :: c :: el)) s =
    catchK (ev c) (el.head?.map ev) (ev e s) := by
  simp only [JuliaLowering.scope.control, Syn.head, Syn.children]
  cases ev e s with
  | none => cases el <;> rfl
  | some p => obtain ⟨o, s⟩ := p; cases el <;> cases o <;> rfl

theorem control_finally {ev : Syn → Sta φ → Res φ} {app} : JuliaLowering.scope.control ev app (.mk .tryfinally a [e, f]) s =
    finallyK (ev f) (ev e s) := by
  simp only [JuliaLowering.scope.control, Syn.head, Syn.children]
  cases ev e s with
  | none => rfl
  | some p =>
    obtain ⟨o, s⟩ := p
    cases o <;> simp only [finallyK] <;> (cases ev f s with
      | none => rfl
      | some p => obtain ⟨o, s⟩ := p; cases o <;> rfl)

def blockK (l : String) (r : Res φ) : Res φ :=
  match r with
  | some (.brk l' v, s) => some (if l = l' then .val v else .brk l' v, s)
  | r => r

theorem control_block {ev : Syn → Sta φ → Res φ} {app} : JuliaLowering.scope.control ev app (.mk .symbolicblock a [l, e]) s =
    blockK l.attr.str (ev e s) := by
  simp only [JuliaLowering.scope.control, Syn.head, Syn.children]
  cases ev e s with
  | none => rfl
  | some p => obtain ⟨o, s⟩ := p; cases o <;> rfl

theorem stepS_control (P : ProgS) (ev) (hh : h = .trycatchelse ∨ h = .tryfinally ∨ h = .symbolicblock) :
    stepS P ev (.mk h a cs) s = JuliaLowering.scope.control ev (applyV (armsS P) (callS P ev)) (.mk h a cs) s := by
  rcases hh with rfl | rfl | rfl <;> rfl

theorem evalT_control (P : ProgT) (k : Nat) (hh : h = .trycatchelse ∨ h = .tryfinally ∨ h = .symbolicblock) :
    evalT P (k + 1) (.mk h a cs) t = JuliaLowering.scope.control (evalT P k) (fun f args s => match primT P f args s.w with
      | some (o, w) => some (o, { s with w })
      | none => applyV (armsT P) (callT P (evalT P k)) f args s) (.mk h a cs) t := by
  rcases hh with rfl | rfl | rfl <;> rfl

theorem ctrl_sim (L : Linked G) (hf : Fn G Γ)
    (ih : ∀ Γ, Fn G Γ → SimEv G Γ (Conv G Γ) (evalS G.S n) (evalT G.T))
    (hh : ctrl h = true) (hn : h = .call → ∀ f l, cs' = f :: l → f.attr.str ≠ "eval_closure_type") (hc : All2 (Conv G Γ) cs cs') (hr : Rel G Γ β s t) :
    Sim G Γ β s (stepS G.S (evalS G.S n) (.mk h a cs) s) fun k => evalT G.T k (.mk h a cs') t := by
  have H := ih Γ hf
  have bad : ∀ {r g}, r = some (.stuck, s) → Sim G Γ β s r g := fun h o s' e gd => by
    rw [h] at e; cases e; simp [Good] at gd
  unfold ctrl at hh
  split at hh
  · -- a call
    cases hc with
    | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
    | @cons f f' es es' h1 h2 =>
      refine .succ (Sim.congr ?_ fun k => evalT_call (a := a) G.T (hn rfl f' es' rfl) es' t k)
      refine argsV_sim H (.cons h1 h2) hr .nil (k' := fun k => callK G.T k) fun β s t vs vs' hr hv => ?_
      cases hv with
      | nil => exact fun o s' e gd => by cases e; simp [Good] at gd
      | cons hv hvs => exact applyV_sim (fun hr hv ha => call_sim L hr hv ha ih) (arms_eq L) hr hv hvs
  · exact .succ (termsV_sim H hc hr)
  · exact .succ (termsV_sim H hc hr)
  · cases hc with
    | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
    | cons h1 h2 =>
      cases h2 with
      | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
      | cons h2 h3 =>
        refine .succ ((H _ _ _ _ _ h1 hr).bind fun β' v v' s' t' _ hr hv => condV_sim hr hv (H _ _ _ _ _ h2 hr) ?_)
        cases h3 with
        | nil => exact .ret hr fun _ => .val (.atom rfl)
        | cons h3 _ => exact H _ _ _ _ _ h3 hr
  · cases hc with
    | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
    | cons h1 h2 =>
      cases h2 with
      | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
      | cons h2 h3 =>
        refine .succ ((H _ _ _ _ _ h1 hr).bind fun β' v v' s' t' _ hr hv => condV_sim hr hv (H _ _ _ _ _ h2 hr) ?_)
        cases h3 with
        | nil => exact .ret hr fun _ => .val (.atom rfl)
        | cons h3 _ => exact H _ _ _ _ _ h3 hr
  · -- `while`
    cases hc with
    | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
    | cons h1 h2 =>
      cases h2 with
      | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
      | cons h2 h3 =>
        cases h3 with
        | cons _ _ => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
        | nil =>
          refine .succ ((H _ _ _ _ _ h1 hr).bind fun β' v v' s' t' _ hr hv => condV_sim hr hv ?_ ?_)
          · exact (H _ _ _ _ _ h2 hr).bind fun _ _ _ _ _ _ hr _ =>
              H _ _ _ _ _ (.ctrl rfl (fun h => by cases h) (.cons h1 (.cons h2 .nil))) hr
          · exact .ret hr fun _ => .val (.atom rfl)
  · cases hc with
    | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
    | cons h1 h2 =>
      cases h2 with
      | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
      | cons h2 h3 =>
        cases h3 with
        | cons _ _ => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
        | nil =>
          refine .succ ((H _ _ _ _ _ h1 hr).bind fun β' v v' s' t' _ hr _ =>
            (H _ _ _ _ _ h2 hr).bind fun _ _ _ _ _ _ hr hv => condV_sim hr hv ?_ ?_)
          · exact H _ _ _ _ _ (.ctrl rfl (fun h => by cases h) (.cons h1 (.cons h2 .nil))) hr
          · exact .ret hr fun _ => .val (.atom rfl)
  · -- `try` with `catch`
    cases hc with
    | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
    | cons h1 h2 =>
      cases h2 with
      | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
      | @cons c c' el el' h2 h3 =>
        refine .succ ?_
        simp only [stepS_control _ _ (.inl rfl), evalT_control _ _ (.inl rfl), control_catch]
        refine Sim.then (K := catchK _ _) (K' := fun k => catchK _ _) (H _ _ _ _ _ h1 hr) rfl ?_ ?_
        · intro o s' o₁ s₁ hg e
          cases o <;> simp [Good, catchK] at hg e <;> (rw [← e.1]; rfl)
        · intro β' o o' s' t' _ hr ho
          cases ho with
          | val hv => cases h3 with
            | nil => exact .ret hr fun _ => .val hv
            | cons h3 _ => exact H _ _ _ _ _ h3 hr
          | brk hv => exact .ret hr fun _ => .brk hv
          | ret hv => exact .ret hr fun _ => .ret hv
          | thr => exact H _ _ _ _ _ h2 hr
  · -- `try` with `finally`
    cases hc with
    | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
    | cons h1 h2 =>
      cases h2 with
      | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
      | @cons f f' _ _ h2 h3 =>
        cases h3 with
        | cons _ _ => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
        | nil =>
          have fin : ∀ {β s t} {o o' : Out}, Good o = true → Rel G Γ β s t → OR (VRw G β s.w) o o' →
              Sim G Γ β s (finallyK (evalS G.S n f) (some (o, s))) fun k => finallyK (evalT G.T k f') (some (o', t)) := by
            intro β s t o o' go hr ho
            intro o₁ s₁ e g
            cases hb : evalS G.S n f s with
            | none => cases o <;> simp [finallyK, hb, Good] at e go
            | some p =>
              obtain ⟨o₂, s₂⟩ := p
              have g₂ : Good o₂ = true := by
                cases o₂ <;> first | rfl | (cases o <;> simp [finallyK, hb, Good] at e go <;> (rw [← e.1] at g; simp [Good] at g))
              obtain ⟨β', o₂', t', q1, q2, q3, q4⟩ := H _ _ _ _ _ h2 hr o₂ s₂ hb g₂
              have go' : Good o' = true := by cases ho <;> rfl
              have eq : ∀ {φ} (o o₂ : Out) (s s₂ : Sta φ) (ev : Sta φ → Res φ), Good o = true → ev s = some (o₂, s₂) →
                  finallyK ev (some (o, s)) = some (match o₂ with | .val _ => o | r => r, s₂) := by
                intro φ o o₂ s s₂ ev go h
                cases o <;> simp [Good] at go <;> simp only [finallyK, h] <;> cases o₂ <;> rfl
              rw [eq o o₂ s s₂ _ go hb] at e
              cases e
              have ev := Ev.bind (f := fun k => evalT G.T k f' t)
                (g := fun _ r => finallyK (fun _ => r) (some (o', t))) q1 ((Ev.const _).congr fun k =>
                  eq o' o₂' t t' (fun _ => some (o₂', t')) go' rfl)
              refine ⟨β', _, t', ev.congr fun k => by cases o' <;> rfl, q2, q3, ?_⟩
              cases q4 with
              | val _ => exact ho.imp fun _ _ r => q2.toGrow.vr r
              | brk hv => exact .brk hv
              | ret hv => exact .ret hv
              | thr => exact .thr
          refine .succ ?_
          simp only [stepS_control _ _ (.inr (.inl rfl)), evalT_control _ _ (.inr (.inl rfl)), control_finally]
          refine Sim.then (K := finallyK _) (K' := fun k => finallyK _) (H _ _ _ _ _ h1 hr) rfl ?_ ?_
          · intro o s' o₁ s₁ hg e
            cases o <;> simp [Good, finallyK] at hg e <;> (rw [← e.1]; rfl)
          · intro β' o o' s' t' _ hr ho
            exact fin (by cases ho <;> rfl) hr ho
  · cases hc with
    | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
    | cons h1 h2 =>
      cases h2 with
      | cons _ _ => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
      | nil => exact .succ ((H _ _ _ _ _ h1 hr).bind fun _ _ _ _ _ _ hr hv => .ret hr fun _ => .ret hv)
  · cases hc with
    | nil => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
    | cons h1 h2 =>
      cases h2 with
      | cons _ _ => exact bad (by first | rfl | (cases h : a.leaf <;>
        simp [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, constant, h]))
      | nil => exact .succ (H _ _ _ _ _ h1 hr)
  · cases hh

theorem acc_val (hf : Fn G Γ) (hr : Rel G Γ β s t) (hx : Var G x) (hb : G.boxed x = false) :
    Sim G Γ β s (match (look s.fr.cells x).map s.w.load with
      | some (some v) => some (.val v, s)
      | some none => some (if (G.S.info x).isAlwaysDefined then .bad else .thr (.undef (G.S.info x).name), s)
      | none => some (.stuck, s)) fun k => evalT G.T k (acc Γ x) t := by
  cases hc : look s.fr.cells x with
  | none => intro o s' e g; cases e; simp [Good] at g
  | some a =>
    cases hl : s.w.load a with
    | some v =>
      intro o s' e g
      have e : some (Out.val v, s) = some (o, s') := by simpa [hl] using e
      cases e
      obtain ⟨v', h1, h2⟩ := acc_cell hf.toCtxOk (hf.var _) hr hx hb hc hl
      exact ⟨β, _, t, h1, .refl, hr, .val h2⟩
    | none =>
      intro o s' e g
      have e : some (if (G.S.info x).isAlwaysDefined then Out.bad else .thr (.undef (G.S.info x).name), s) =
          some (o, s') := by simpa [hl] using e
      cases hd : (G.S.info x).isAlwaysDefined with
      | true => rw [hd] at e; cases e; simp [Good] at g
      | false =>
        rw [hd] at e; cases e
        have c : Γ.caps x = false := by
          cases c : Γ.caps x with
          | false => rfl
          | true =>
            obtain ⟨_, _, _, _, _, _, h, _⟩ := hr.fr.captCell x a c hc hb
            rw [hl] at h; cases h
        obtain ⟨-, -, h3⟩ := hr.fr.slot x a hx.le c hc hb
        have h3 : look t.fr x = none := (h3 hl).resolve_right (by simp [hd])
        refine ⟨β, _, t, ?_, .refl, hr, .thr⟩
        have := EvT.undef (P := G.T) (t := t) (x := x) (by rw [hx.info]; exact hx.kind) h3
        rw [hx.info] at this
        simp only [acc, c]
        exact this

theorem global_get (n : String) : globalDefined n = .bool true ∨ globalDefined n = .bool false := by
  unfold globalDefined; split <;> simp

/-- A read of a variable with a box. `access` gets the value out of the box, if there is one. -/
theorem box_val (hf : Fn G Γ) (hr : Rel G Γ β s t) (hx : Var G x) (hb : G.boxed x = true)
    (tb : Tmp G b) (tu : Tmp G u) (ne : b ≠ u) {access : Syn} (hn : (G.T.info u).name = (G.S.info x).name)
    (ha : ∀ v v' t', VRw G β s.w v v' → typed G x v →
      Rel G Γ β s t' ∧ EvT G.T (callN (coreL "getfield") [bindingEx b, symL "contents"]) t' (.val v') t' →
      ∃ t'', Rel G Γ β s t'' ∧ EvT G.T access t' (.val v') t'') :
    Sim G Γ β s (match (look s.fr.cells x).map s.w.load with
      | some (some v) => some (.val v, s)
      | some none => some (if (G.S.info x).isAlwaysDefined then .bad else .thr (.undef (G.S.info x).name), s)
      | none => some (.stuck, s)) fun k => evalT G.T k (boxRead b u (acc Γ x) access) t := by
  cases hc : look s.fr.cells x with
  | none => intro o s' e g; cases e; simp [Good] at g
  | some a =>
    intro o s' e g
    rcases boxRead_run hf hr hx hb hc tb tu ne (access := access) hn with
      ⟨v, v', t', hl, hv, hty, hr', h1, h2⟩ | ⟨hl, t', hr', h1⟩
    · have e : some (Out.val v, s) = some (o, s') := by simpa [hl] using e
      cases e
      obtain ⟨t'', q1, q2⟩ := ha v v' t' hv hty ⟨hr', h1⟩
      exact ⟨β, _, t'', h2 _ _ q2, .refl, q1, .val hv⟩
    · have e : some (if (G.S.info x).isAlwaysDefined then Out.bad else .thr (.undef (G.S.info x).name), s) =
          some (o, s') := by simpa [hl] using e
      cases hd : (G.S.info x).isAlwaysDefined with
      | true => rw [hd] at e; cases e; simp [Good] at g
      | false => rw [hd] at e; cases e; exact ⟨β, _, t', h1, .refl, hr', .thr⟩

theorem cst_step {P : ProgS} {ev : Syn → StS → Res FrS} {e : Syn} (hc : (constant e).isSome = true)
    (hl : e.isLeaf = true) (hn : e.children = []) :
    ∃ v, constant e = some v ∧ Val.atom v = true ∧ stepS P ev e s = some (.val v, s) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hc
  refine ⟨v, hv, ?_, ?_⟩
  · clear hc
    unfold constant at hv
    split at hv <;> first
      | (cases hv; done)
      | (cases hv; rfl)
      | (injection hv with hv
         subst hv
         (repeat' split) <;> rfl)
  · obtain ⟨h, a, cs⟩ := e
    cases hn
    simp only [Syn.isLeaf, Syn.attr] at hl
    unfold constant at hv
    simp only [Syn.head] at hv
    split at hv <;> first
      | (simp at hv; done)
      | (simp only [stepS, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, hl, ite_true, constant]
         try (rw [hv])
         try (cases hv; rfl))

theorem isdef_step (hx : Var G a.id) : stepS G.S (evalS G.S n) (.mk .isdefined b [var a]) s =
    match (look s.fr.cells a.id).map s.w.load with
    | some (some _) => some (.val (.bool true), s)
    | some none =>
      some (if (G.S.info a.id).isAlwaysDefined || ((G.S.info a.id).isCaptured && !isBoxed (G.S.info a.id)) then .bad
        else .val (.bool false), s)
    | none => some (.stuck, s) := by
  have := hx.kind
  simp only [stepS, Syn.head, Syn.children, Syn.attr, this, ne_eq, not_true, if_false]
  rfl

theorem runs_pre {pre : List Syn} (h : ∀ i ∈ pre, ∀ t, EvT G.T i t (.val .nothing) t) (t : StT) : Runs G.T pre t t := by
  induction pre with
  | nil => exact .nil
  | cons a l ih => exact .cons (h a (List.mem_cons_self ..) t) (ih fun i m => h i (List.mem_cons_of_mem _ m))

theorem localBox_sim (hf : Fn G Γ) (wf : Wf G) (hr : Rel G Γ β s t) (h : LocalBox G Γ a) :
    ∃ β' v t', EvT G.T (node .assign [var a, callN (coreL "Box") []]) t (.val v) t' ∧
      Step G Γ β s β' (newCell a.id none s) ∧ Rel G Γ β' (newCell a.id none s) t' := by
  let t1 : StT := { fr := put t.fr a.id (.box (t.w.alloc none).1), w := (t.w.alloc none).2 }
  obtain ⟨β', h1, h2⟩ := hr.newBox (t' := t1) (ov := none) (ov' := none) h.var h.self hf.toCtxOk h.caps h.boxed
    (fun ck e => by have := wf.cl ck; have := h.var.le; omega) .none (fun _ h => by cases h) rfl rfl
  exact ⟨β', _, t1, EvT.assign (t' := { t with w := (t.w.alloc none).2 }) rfl (.prim (.core _) (by decide) .nil rfl), h1, h2⟩

theorem stmts_sim {Cv : Syn → Syn → Prop} (hf : Fn G Γ) (wf : Wf G) (H : SimEv G Γ Cv (evalS G.S n) (evalT G.T))
    (hc : Stmts G Γ Cv cs cs') (hr : Rel G Γ β s t) (hv : VRw G β s.w v v') :
    Sim G Γ β s (seqV (evalS G.S n) cs v s) fun k => seqV (evalT G.T k) cs' v' t := by
  induction hc generalizing β s t v v' with
  | nil => exact .ret hr fun _ => .val hv
  | last h => exact H _ _ _ _ _ h hr
  | cons h _ ih => exact (H _ _ _ _ _ h hr).bind fun β' v v' s' t' _ hr hv => ih hr hv
  | @localBox a c cs c' cs' b h _ ih =>
    cases n with
    | zero => intro o s' e; cases e
    | succ n =>
      obtain ⟨β', w, t', h1, h2, h3⟩ := localBox_sim hf wf hr h
      refine .step h2 fun o s' e g => ?_
      obtain ⟨β₂, o₂, t₂, q1, q2, q3, q4⟩ := ih (v := .nothing) (v' := .nothing) h3 (.atom rfl) o s' e g
      refine ⟨β₂, o₂, t₂, ?_, q2, q3, q4⟩
      exact Ev.bind (f := fun k => evalT G.T k _ t) (g := fun k r => bindV r fun v s => seqV (evalT G.T k) (c' :: cs') v s)
        h1 (by cases cs' <;> exact q1)
  | @methodDefs c cs c' cs' a r b tvs defs pre hx hs hk ha hp h ih =>
    cases n with
    | zero => intro o s' e; cases e
    | succ n =>
      intro o s' e g
      have key : ∀ o₁ s₁, evalS G.S (n + 1) (.mk .methodDefs b [var a, tvs, defs]) s = some (o₁, s₁) → Good o₁ = true → _ :=
        fun o₁ s₁ e g => methodDefs_core hf wf hr hx hs hk ha e g
      cases hb : evalS G.S (n + 1) (.mk .methodDefs b [var a, tvs, defs]) s with
      | none =>
        have : bindV (evalS G.S (n + 1) (.mk .methodDefs b [var a, tvs, defs]) s) _ = some (o, s') := e
        rw [hb] at this; cases this
      | some p =>
        obtain ⟨o₁, s₁⟩ := p
        have e : bindV (evalS G.S (n + 1) (.mk .methodDefs b [var a, tvs, defs]) s)
            (fun v s => seqV (evalS G.S (n + 1)) (c :: cs) v s) = some (o, s') := e
        rw [hb] at e
        have g₁ : Good o₁ = true := by
          cases o₁ <;> first | rfl | (cases e; exact g)
        obtain ⟨β', o', t', h1, h2, h3, h4⟩ := key o₁ s₁ hb g₁
        have run := EvT.block (runs_pre hp t) h1
        rcases h4 with ⟨rfl, w, rfl⟩ | ⟨h4, h5⟩
        · obtain ⟨β₂, o₂, t₂, q1, q2, q3, q4⟩ := ih (v := .nothing) (v' := .nothing) h3 (.atom rfl) o s' e g
          refine ⟨β₂, o₂, t₂, ?_, h2.trans q2, q3, q4⟩
          exact Ev.bind (f := fun k => evalT G.T k _ t) (g := fun k r => bindV r fun v s => seqV (evalT G.T k) (c' :: cs') v s)
            run (by cases cs' <;> exact q1)
        · have e : o₁ = o ∧ s₁ = s' := by
            cases h5 <;> first | (simp [done] at h4; done) | (cases e; exact ⟨rfl, rfl⟩)
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨β', o', t', ?_, h2, h3, h5⟩
          exact Ev.bind (f := fun k => evalT G.T k _ t) (g := fun k r => bindV r fun v s => seqV (evalT G.T k) (c' :: cs') v s)
            run ((Ev.const _).congr fun k => bindV_done h4)

theorem runs_nothing {pre : List Syn} (h : ∀ i ∈ pre, ∀ t, EvT G.T i t (.val .nothing) t) (t : StT) :
    Ev (fun k => seqV (evalT G.T k) pre .nothing t) (some (.val .nothing, t)) := by
  rcases List.eq_nil_or_concat pre with rfl | ⟨l, a, rfl⟩
  · exact .const _
  · rw [List.concat_eq_append] at h ⊢
    exact (runs_pre (fun i m => h i (by simp [m])) t).seq (l := []) _ (fun _ => h a (by simp) t) .nothing

/-- One step of `evalS`, when the simulation holds for the parts. -/
theorem step_sim (L : Linked G) (hf : Fn G Γ)
    (ih : ∀ Γ, Fn G Γ → SimEv G Γ (Conv G Γ) (evalS G.S n) (evalT G.T)) :
    ∀ (m : Nat) (e e' : Syn) (β : Boxes) (s : StS) (t : StT), sizeOf e' < m → Conv G Γ e e' → Rel G Γ β s t →
      Sim G Γ β s (stepS G.S (evalS G.S n) e s) fun k => evalT G.T k e' t
  | m + 1, _, r, β, s, t, hm, hc, hr => by
    have H := ih Γ hf
    have wf := L.toWf
    cases hc with
    | leaf hc hl hn =>
      obtain ⟨v, hv, ha, e'⟩ := cst_step (P := G.S) (ev := evalS G.S n) (s := s) hc hl hn
      rw [e']
      intro o s' e g
      cases e
      exact ⟨β, .val v, t, EvT.cst hv hl hn, .refl, hr, .val (.atom ha)⟩
    | @global a h1 h2 h3 =>
      have e1 : stepS G.S (evalS G.S n) (var a) s = some (readGlobal (G.S.info a.id).name, s) := by
        simp [stepS, Syn.head, Syn.attr, h1]
      have e2 : ∀ k, evalT G.T (k + 1) (bindingEx a.id) t = some (readGlobal (G.S.info a.id).name, t) := by
        intro k; simp [evalT, stepT, bindingEx, Syn.head, Syn.attr, h2, h1, h3]
      rw [e1]
      refine .succ ((Sim.ret hr fun _ => ?_).congr e2)
      unfold readGlobal
      split
      · exact .val (.atom rfl)
      · exact .thr
    | @var a hx hb =>
      have e1 : stepS G.S (evalS G.S n) (var a) s = _ := if_neg hx.kind
      rw [e1]
      exact acc_val hf hr hx hb
    | @box a b u hx hb hty tb tu ne hn =>
      have e1 : stepS G.S (evalS G.S n) (var a) s = _ := if_neg hx.kind
      rw [e1]
      exact box_val hf hr hx hb tb tu ne hn (fun v v' t' _ _ h => ⟨t', h.1, h.2⟩)
    | @boxTyped a ty ty' b u hx hb hty hty' tb tu ne hn =>
      have e1 : stepS G.S (evalS G.S n) (var a) s = _ := if_neg hx.kind
      rw [e1]
      obtain ⟨n', hn', hty'⟩ := hty'
      refine box_val hf hr hx hb tb tu ne hn (fun v v' t' hv ht h => ⟨t', h.1, ?_⟩)
      refine EvT.prim (w := t'.w) (.core _) (by decide) (.cons h.2 (.cons (hty' t') .nil)) ?_
      have := ht ty n' hty hn'
      rw [hv.isa_eq] at this
      simp [primT, this]
    | ctrl h hn hc => exact ctrl_sim L hf ih h hn hc hr
    | block h => exact .succ (stmts_sim hf wf H h hr (.atom rfl))
    | @sblock e e' a l h =>
      refine .succ ?_
      simp only [stepS_control _ _ (.inr (.inr rfl)), evalT_control _ _ (.inr (.inr rfl)), control_block]
      refine Sim.then (K := blockK _) (K' := fun _ => blockK _) (H _ _ _ _ _ h hr) rfl ?_ ?_
      · intro o s' o₁ s₁ hg e
        cases o <;> simp [Good, blockK] at hg e <;> (rw [← e.1]; rfl)
      · intro β' o o' s' t' _ hr ho
        cases ho with
        | val hv => exact .ret hr fun _ => .val hv
        | ret hv => exact .ret hr fun _ => .ret hv
        | thr => exact .ret hr fun _ => .thr
        | brk hv =>
          refine .ret hr fun _ => ?_
          split
          · exact .val hv
          · exact .brk hv
    | brk => exact .succ (.ret hr fun _ => .brk (.atom rfl))
    | brkVal h => exact .succ ((H _ _ _ _ _ h hr).bind fun _ _ _ _ _ _ hr hv => .ret hr fun _ => .brk hv)
    | @wrap pre e e' hp h =>
      have lt : sizeOf e' < m := by
        have h1 : sizeOf e' < sizeOf (pre ++ [e']) := List.sizeOf_lt_of_mem (by simp)
        have h2 : sizeOf (node .block (pre ++ [e'])) = _ := Syn.mk.sizeOf_spec ..
        omega
      intro o s' e g
      obtain ⟨β', o', t', q1, q2⟩ := step_sim L hf ih m _ _ β s t lt h hr o s' e g
      exact ⟨β', o', t', EvT.block (runs_pre hp t) q1, q2⟩
    | @drop x e e' b hx h =>
      obtain ⟨_, x₁, x₂⟩ := x
      cases (show _ = JuliaLowering.scope.H.placeholder from hx)
      have e1 : stepS G.S (evalS G.S n) (.mk .assign b [.mk .placeholder x₁ x₂, e]) s = bindV (evalS G.S n e s) fun v s => some (.val v, s) := rfl
      have e2 : ∀ k, evalT G.T (k + 1) (node .assign [.mk .placeholder x₁ x₂, e']) t = bindV (evalT G.T k e' t) fun v s => some (.val v, s) :=
        fun _ => rfl
      rw [e1]
      refine .succ (Sim.congr ?_ e2)
      exact (H _ _ _ _ _ h hr).bind fun _ _ _ _ _ _ hr hv => .ret hr fun _ => .val hv
    | @assign a e e' _ b hx hs h ha =>
      show Sim G Γ β s (bindV (evalS G.S n e s) fun v s => some (assignS G.S a.id v s)) _
      intro o s' eq g
      cases he : evalS G.S n e s with
      | none => rw [he] at eq; cases eq
      | some p =>
        obtain ⟨o₁, s₁⟩ := p
        rw [he] at eq
        have g₁ : Good o₁ = true := by
          cases o₁ <;> first | rfl | (cases eq; exact g)
        obtain ⟨β', o', t', q1, q2, q3, q4⟩ := H _ _ _ _ _ h hr o₁ s₁ he g₁
        have pass : done o' = true → EvT G.T r t o' t' := by
          intro hd
          cases ha with
          | plain _ _ => exact .assignEnd q1 hd
          | slot _ _ _ => exact EvT.blockEnd (es := []) .nil (.assignEnd q1 hd) hd
          | box _ _ _ => exact EvT.blockEnd (es := []) .nil (.assignEnd q1 hd) hd
        cases q4 with
        | val hv =>
          obtain ⟨β₂, o₂, t₂, h1, h2, h3⟩ := asg_val hf.toCtxOk (hf.var _) q3 wf.cl hx hs hv q1 ha o s' eq g
          exact ⟨β₂, o₂, t₂, h1, q2.trans h2, h3⟩
        | brk hv => cases eq; exact ⟨β', _, t', pass rfl, q2, q3, .brk hv⟩
        | ret hv => cases eq; exact ⟨β', _, t', pass rfl, q2, q3, .ret hv⟩
        | thr => cases eq; exact ⟨β', _, t', pass rfl, q2, q3, .thr⟩
    | @isdefGlobal a b m h =>
      have e1 : stepS G.S (evalS G.S n) (.mk .isdefined b [var a]) s = some (.val (globalDefined (G.S.info a.id).name), s) := by
        simp [stepS, Syn.head, Syn.children, Syn.attr, h]
      rw [e1]
      intro o s' e _
      cases e
      refine ⟨β, _, t, EvT.prim (w := t.w) (.core _) (by decide) (.cons (.cst (e := modL m) rfl rfl rfl) (.cons (.sym _) .nil))
        rfl, .refl, hr, .val (.atom ?_)⟩
      rcases global_get (G.S.info a.id).name with h | h <;> rw [h] <;> rfl
    | @isdefSlot a b hx hb hc =>
      have e1 : stepS G.S (evalS G.S n) (.mk .isdefined b [var a]) s = _ := isdef_step hx
      rw [e1]
      intro o s' e g
      have e2 : ∀ k, evalT G.T (k + 1) (.mk .isdefined b [var a]) t = some (.val (.bool (look t.fr a.id).isSome), t) :=
        fun _ => rfl
      cases hl : look s.fr.cells a.id with
      | none => rw [hl] at e; cases e; simp [Good] at g
      | some c =>
        obtain ⟨-, h2, h3⟩ := hr.fr.slot a.id c hx.le hc hl hb
        cases hv : s.w.load c with
        | some v =>
          have e : some (Out.val (.bool true), s) = some (o, s') := by simpa [hl, hv] using e
          cases e
          obtain ⟨v', h, -⟩ := h2 v hv
          refine ⟨β, .val (.bool true), t, Ev.succ ((Ev.const _).congr fun k => (e2 k).trans ?_), .refl, hr, .val (.atom rfl)⟩
          rw [h]; rfl
        | none =>
          have e : some (if (G.S.info a.id).isAlwaysDefined || ((G.S.info a.id).isCaptured && !isBoxed (G.S.info a.id))
              then Out.bad else .val (.bool false), s) = some (o, s') := by simpa [hl, hv] using e
          split at e
          · cases e; simp [Good] at g
          · next q =>
            cases e
            have h : look t.fr a.id = none := (h3 hv).resolve_right (by simp at q; simp [q.1])
            refine ⟨β, .val (.bool false), t, Ev.succ ((Ev.const _).congr fun k => (e2 k).trans ?_), .refl, hr, .val (.atom rfl)⟩
            rw [h]; rfl
    | @isdefBox a b hx hb =>
      have e1 : stepS G.S (evalS G.S n) (.mk .isdefined b [var a]) s = _ := isdef_step hx
      rw [e1]
      intro o s' e g
      cases hl : look s.fr.cells a.id with
      | none => rw [hl] at e; cases e; simp [Good] at g
      | some c =>
        obtain ⟨d, h1, h2⟩ := acc_box hf.toCtxOk (hf.var _) hr hx hb hl
        obtain ⟨-, -, h3, -⟩ := hr.w.box c d a.id h2
        have run : EvT G.T (callN (coreL "isdefined") [acc Γ a.id, symL "contents"]) t
            (.val (.bool (t.w.load d).isSome)) t :=
          EvT.prim (w := t.w) (.core _) (by decide) (.cons h1 (.cons (.sym _) .nil)) primT_isdef
        have h3 : (t.w.load d).isSome = (s.w.load c).isSome := by
          revert h3; generalize s.w.load c = x; generalize t.w.load d = y; intro h; cases h <;> rfl
        rw [h3] at run
        cases hv : s.w.load c with
        | some v =>
          have e : some (Out.val (.bool true), s) = some (o, s') := by simpa [hl, hv] using e
          rw [hv] at run
          cases e
          exact ⟨β, _, t, run, .refl, hr, .val (.atom rfl)⟩
        | none =>
          have e : some (if (G.S.info a.id).isAlwaysDefined || ((G.S.info a.id).isCaptured && !isBoxed (G.S.info a.id))
              then Out.bad else .val (.bool false), s) = some (o, s') := by simpa [hl, hv] using e
          rw [hv] at run
          split at e
          · cases e; simp [Good] at g
          · cases e; exact ⟨β, _, t, run, .refl, hr, .val (.atom rfl)⟩
    | @isdefCell a b hx hb hc =>
      have e1 : stepS G.S (evalS G.S n) (.mk .isdefined b [var a]) s = _ := isdef_step hx
      rw [e1]
      intro o s' e g
      cases hl : look s.fr.cells a.id with
      | none => rw [hl] at e; cases e; simp [Good] at g
      | some c =>
        cases hv : s.w.load c with
        | some v =>
          have e : some (Out.val (.bool true), s) = some (o, s') := by simpa [hl, hv] using e
          cases e
          exact ⟨β, .val (.bool true), t, EvT.cst (e := valB true) rfl rfl rfl, .refl, hr, .val (.atom rfl)⟩
        | none =>
          have hb : isBoxed (G.S.info a.id) = false := hb
          have e : some (if (G.S.info a.id).isAlwaysDefined || ((G.S.info a.id).isCaptured && !isBoxed (G.S.info a.id))
              then Out.bad else .val (.bool false), s) = some (o, s') := by simpa [hl, hv] using e
          simp only [hc, hb, Bool.not_false, Bool.and_self, Bool.or_true, if_true] at e
          cases e; simp [Good] at g
    | @localSlot a b hx hs hc hb =>
      intro o s' e _
      cases e
      have ne : ∀ ck, G.cl ck ≠ a.id := fun ck e => by have := wf.cl ck; have := hx.le; omega
      have len : (newCell a.id none s).w.heap.length = s.w.heap.length + 1 := by simp [newCell, W.alloc]
      let t1 : StT := { t with fr := t.fr.filter (·.1 != a.id) }
      have old : ∀ y, y ≠ a.id → look t1.fr y = look t.fr y := fun y h => by
        show look (t.fr.filter _) y = _; rw [look_filter_ne, if_neg h]
      obtain ⟨h1, h2⟩ := hr.slotCell (s' := newCell a.id none s) (t' := t1) (a := s.w.heap.length) (ov := none)
        (x := a.id) hx (old _ hs.symm) hc hb rfl rfl (fun y => look_put _ _ _ _) (by omega) (by omega) (fun c => load_alloc _ _ _) (.inl rfl)
        (fun m => absurd (frozen_lt hr.w _ m) (Nat.lt_irrefl _)) rfl rfl (fun y _ h => old y h) (fun ck => old _ (ne ck))
        ⟨fun u (e : none = some u) => (by cases e), fun _ => .inl (by show look (t.fr.filter _) _ = _; rw [look_filter_ne, if_pos rfl])⟩
      exact ⟨β, _, t1, EvT.newvar, h1, h2, .val (.atom rfl)⟩
    | @localNone a b hx hs hc hb hd =>
      intro o s' e _
      cases e
      have len : (newCell a.id none s).w.heap.length = s.w.heap.length + 1 := by simp [newCell, W.alloc]
      obtain ⟨h1, h2⟩ := hr.slotCell (s' := newCell a.id none s) (t' := t) (a := s.w.heap.length) (ov := none)
        hx rfl hc hb rfl rfl (fun y => look_put _ _ _ _) (by omega) (by omega) (fun c => load_alloc _ _ _) (.inl rfl)
        (fun m => absurd (frozen_lt hr.w _ m) (Nat.lt_irrefl _)) rfl rfl (fun _ _ _ => rfl) (fun _ => rfl)
        ⟨fun u (e : none = some u) => (by cases e), fun _ => .inr hd⟩
      exact ⟨β, _, t, EvT.tomb, h1, h2, .val (.atom rfl)⟩
    | decl =>
      intro o s' e _
      cases e
      exact ⟨β, _, t, EvT.tomb, .refl, hr, .val (.atom rfl)⟩
    | functionDecl ck ys ps h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      have := functionDecl_sim hf wf hr ck h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13
      rw [← hr.fr.lam] at h1
      subst h1
      exact this
    | methodDefs hx hs hk ha =>
      intro o s' e g
      obtain ⟨β', o', t', h1, h2, h3, h4⟩ := methodDefs_core hf wf hr hx hs hk ha e g
      rcases h4 with ⟨rfl, w, rfl⟩ | ⟨h4, h5⟩
      · exact ⟨β', _, t', EvT.block (.cons h1 .nil) .tomb, h2, h3, .val (.atom rfl)⟩
      · exact ⟨β', _, t', EvT.blockEnd (es := []) .nil h1 h4, h2, h3, h5⟩
    | later hp =>
      intro o s' e g
      cases e
      refine ⟨β, .val .nothing, t, Ev.succ ?_, .refl, hr, .val (.atom rfl)⟩
      exact runs_nothing hp t

/-- What `evalS` does, `evalT` does on the converted tree. -/
theorem sim (L : Linked G) : ∀ n Γ, Fn G Γ → SimEv G Γ (Conv G Γ) (evalS G.S n) (evalT G.T)
  | 0, _, _ => fun _ _ _ _ _ _ _ _ _ e => by cases e
  | n + 1, _, hf => fun e e' β s t hc hr => step_sim L hf (sim L n) (sizeOf e' + 1) e e' β s t (by omega) hc hr

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
