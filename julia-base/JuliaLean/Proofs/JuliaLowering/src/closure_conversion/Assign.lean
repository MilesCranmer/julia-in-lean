import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Cells

/-!
Reads and assignments of variables: `evalS` on the tree before the pass, `evalT` on the tree after it.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

variable {G : Glob} {Γ : Ctx}

/-! ### Ends of inserted code that are not a value -/

def done : Out → Bool
  | .val _ => false
  | _ => true

theorem bindV_done {o : Out} {k : Val → Sta φ → Res φ} (h : done o = true) :
    bindV (some (o, s)) k = some (o, s) := by cases o <;> simp [done] at h <;> rfl

theorem EvT.blockEnd {e : Syn} {l : List Syn} (h : Runs P es t t') (h' : EvT P e t' o t'') (hd : done o = true) :
    EvT P (node .block (es ++ e :: l)) t o t'' := by
  refine Ev.succ (h.seq (some (o, t'')) (fun _ => ?_) .nothing)
  cases l with
  | nil => exact h'
  | cons a l => exact Ev.bind (g := fun k r => bindV r _) h' ((Ev.const _).congr fun k => bindV_done hd)

theorem EvT.assignEnd {x e : Syn} (h : EvT P e t o t') (hd : done o = true) :
    EvT P (node .assign [x, e]) t o t' := by
  refine Ev.succ ?_
  simp only [evalT, stepT, Syn.head, Syn.children, node]
  exact Ev.bind (g := fun k r => bindV r _) h ((Ev.const _).congr fun k => bindV_done hd)

theorem EvT.callEnd {f e : Syn} {es : List Syn} (hf : EvT P f t (.val (.fn n)) t)
    (hn : f.attr.str ≠ "eval_closure_type") (h : EvT P e t o t') (hd : done o = true) :
    EvT P (callN f (e :: es)) t o t' := by
  refine Ev.succ ?_
  obtain ⟨m, hf⟩ := hf
  obtain ⟨m', h⟩ := h
  refine ⟨max m m', fun k hk => ?_⟩
  show evalT P (k + 1) _ t = _
  rw [evalT_call P hn]
  simp only [argsV]
  have hf := hf k (by omega)
  have h := h k (by omega)
  dsimp only at hf h
  rw [hf]
  simp only [bindV]
  rw [h]
  exact bindV_done hd

theorem EvT.ifEnd {c yes no : Syn} (h : EvT P c t (.val (.bool b)) t')
    (h' : EvT P (if b then yes else no) t' o t'') : EvT P (node .if_ [c, yes, no]) t o t'' := .if_ h h'

/-! ### Declared types -/

theorem convertT_true (h : isaT v n = some true) : convertT v n = .val v := by simp [convertT, h]

theorem convertT_false (h : isaT v n = some false) : (∃ e, convertT v n = .thr e) ∨
    ∃ u, convertT v n = .val u ∧ Val.atom u = true ∧ isaT u n = some true := by
  unfold convertT
  rw [h]
  dsimp only
  split <;> first
    | exact .inl ⟨_, rfl⟩
    | exact .inr ⟨_, rfl, rfl, rfl⟩

theorem VR.convert_eq (h : VR G β ld fz v w) (hi : isaT v n = some false) : convertT w n = convertT v n := by
  cases h with
  | atom h => rfl
  | clo ck cells vs v' w' =>
    have : isaT (.obj (G.ty ck) vs) n = some false := by
      rw [← hi]; unfold isaT; split <;> rfl
    unfold JuliaLean.JuliaLowering.scope.convertT
    rw [this, hi]
    dsimp only
    split <;> split <;> simp_all

theorem isa_some (h : convertT v n ≠ .stuck) : ∃ b, isaT v n = some b := by
  cases e : isaT v n with
  | none => simp [convertT, e] at h
  | some b => exact ⟨b, rfl⟩

theorem tmpKind (h : Tmp G t) : (G.T.info t).kind ≠ .global := h.kind

theorem primT_isa (h : isaT v n = some b) : primT P (.fn "isa") [v, .fn n] w = some (.val (.bool b), w) := by
  simp [primT, h]

/-- `convert_for_type_decl` runs like `convertT`, once. -/
theorem convDecl_run {ty' : Syn} {t : StT} (hty : ∀ t, EvT G.T ty' t (.val (.fn n)) t) (hm : Tmp G m) (htt : Tmp G tt)
    (n1 : m ≠ tt) (n2 : m ≠ src) (n3 : tt ≠ src) (hs : Tmp G src) (hv : look t.fr src = some v)
    (hc : convertT v n ≠ .stuck) :
    ∃ t', EvT G.T (convDecl m tt (bindingEx src) ty') t (convertT v n) t' ∧ Same G t.fr t'.fr ∧ t'.w = t.w ∧
      look t'.fr src = some v := by
  obtain ⟨b, hb⟩ := isa_some hc
  let t1 : StT := { t with fr := put t.fr tt (.fn n) }
  let t2 : StT := { t with fr := put t1.fr m v }
  have r1 : EvT G.T (node .assign [bindingEx tt, ty']) t (.val (.fn n)) t1 := .assign rfl (hty t)
  have r2 : EvT G.T (node .assign [bindingEx m, bindingEx src]) t1 (.val v) t2 := by
    refine .assign rfl (.slot (tmpKind hs) ?_)
    show look (put t.fr tt _) src = _
    rw [look_put, if_neg n3.symm]; exact hv
  have m2 : look t2.fr m = some v := by show look (put t1.fr m v) m = _; rw [look_put, if_pos rfl]
  have tt2 : look t2.fr tt = some (.fn n) := by
    show look (put (put t.fr tt _) m v) tt = _
    rw [look_put, if_neg n1.symm, look_put, if_pos rfl]
  have s2 : look t2.fr src = some v := by
    show look (put (put t.fr tt _) m v) src = _
    rw [look_put, if_neg n2.symm, look_put, if_neg n3.symm]; exact hv
  have same2 : Same G t.fr t2.fr := (Same.put htt _).trans (Same.put hm _)
  have em : EvT G.T (bindingEx m) t2 (.val v) t2 := .slot (tmpKind hm) m2
  have ett : EvT G.T (bindingEx tt) t2 (.val (.fn n)) t2 := .slot (tmpKind htt) tt2
  have cond : EvT G.T (callN (coreL "isa") [bindingEx m, bindingEx tt]) t2 (.val (.bool b)) t2 :=
    .prim (.core _) (by decide) (.cons em (.cons ett .nil)) (primT_isa hb)
  cases b with
  | true =>
    rw [convertT_true hb]
    refine ⟨t2, ?_, same2, rfl, s2⟩
    exact .block (.cons r1 (.cons r2 (.cons (.if_ cond .nothing) .nil))) em
  | false =>
    rcases convertT_false hb with ⟨e, he⟩ | ⟨u, he, -, hu⟩
    · rw [he]
      refine ⟨t2, ?_, same2, rfl, s2⟩
      refine EvT.blockEnd (l := [_]) (.cons r1 (.cons r2 .nil)) (.if_ cond ?_) rfl
      refine .assignEnd (.callEnd (.core _) (by decide) ?_ rfl) rfl
      exact EvT.prim (w := t2.w) (.top _) (by decide) (.cons ett (.cons em .nil)) (by simp [primT, he])
    · rw [he]
      let t3 : StT := { t with fr := put t2.fr m u }
      refine ⟨t3, ?_, same2.trans (Same.put hm _), rfl, ?_⟩
      · refine .block (.cons r1 (.cons r2 (.cons (.if_ cond (.assign rfl ?_)) .nil)))
          (.slot (tmpKind hm) (by show look (put t2.fr m u) m = _; rw [look_put, if_pos rfl]))
        refine .prim (w := t2.w) (.core _) (by decide) (.cons (b := u)
          (EvT.prim (w := t2.w) (.top _) (by decide) (.cons ett (.cons em .nil)) ?_) (.cons ett .nil)) ?_
        · simp [primT, he]
        · simp [primT, hu]
      · show look (put t2.fr m u) src = _
        rw [look_put, if_neg n2.symm]; exact s2

/-! ### Assignments -/

/-- What `assignS` stores. -/
def conv (P : ProgS) (x : Nat) (v : Val) : Out :=
  match (P.info x).type with
  | none => .val v
  | some ty => match typeName P.info ty with
    | some t => convertT v t
    | none => .stuck

theorem stored_run {t : StT} {r : Syn} (hs : Stored G x src r) (ht : Tmp G src) (hr : VRw G β w v v')
    (hv : look t.fr src = some v') (hc : conv G.S x v ≠ .stuck) :
    ∃ t', Same G t.fr t'.fr ∧ t'.w = t.w ∧ look t'.fr src = some v' ∧
      ((∃ e, conv G.S x v = .thr e ∧ EvT G.T r t (.thr e) t') ∨
       ∃ u u', conv G.S x v = .val u ∧ typed G x u ∧ VRw G β w u u' ∧ EvT G.T r t (.val u') t') := by
  cases hs with
  | same h =>
    refine ⟨t, .refl, rfl, hv, .inr ⟨v, v', by simp [conv, h], ?_, hr, .slot (tmpKind ht) hv⟩⟩
    intro ty t h'; rw [h] at h'; cases h'
  | @conv ty ty' m tt h hty hm htt n1 n2 n3 =>
    obtain ⟨n, hn, hty⟩ := hty
    have e : conv G.S x v = convertT v n := by simp [conv, h, hn]
    rw [e] at hc ⊢
    obtain ⟨b, hb⟩ := isa_some hc
    have ty_ : ∀ u, isaT u n = some true → typed G x u := by
      intro u hu ty₁ t₁ h₁ h₂; rw [h] at h₁; cases h₁; rw [hn] at h₂; cases h₂; exact hu
    cases b with
    | true =>
      have hb' : isaT v' n = some true := by rw [← hr.isa_eq]; exact hb
      have e' := convertT_true hb'
      obtain ⟨t', r1, r2, r3, r4⟩ := convDecl_run hty hm htt n1 n2 n3 ht hv (by rw [e']; simp)
      rw [e'] at r1
      exact ⟨t', r2, r3, r4, .inr ⟨v, v', convertT_true hb, ty_ v hb, hr, r1⟩⟩
    | false =>
      have e' := hr.convert_eq hb
      obtain ⟨t', r1, r2, r3, r4⟩ := convDecl_run hty hm htt n1 n2 n3 ht hv (by rw [e']; exact hc)
      rw [e'] at r1
      refine ⟨t', r2, r3, r4, ?_⟩
      rcases convertT_false hb with ⟨e, he⟩ | ⟨u, he, ha, hu⟩
      · exact .inl ⟨e, he, by rw [he] at r1; exact r1⟩
      · exact .inr ⟨u, u, he, ty_ u hu, .atom ha, by rw [he] at r1; exact r1⟩

/-- `assignS` once the conversion is done. -/
theorem assignS_eq (hk : (G.S.info x).kind ≠ .global) : assignS G.S x v s =
    if (look s.fr.cells x).isNone && G.boxed x then (.bad, s) else match conv G.S x v with
    | .val u =>
      let s := if (look s.fr.cells x).isSome then s else newCell x none s
      match look s.fr.cells x with
      | none => (.stuck, s)
      | some a => if s.w.frozen.contains a then (.bad, s) else (.val v, { s with w := s.w.store a u })
    | o => (o, s) := by
  unfold assignS conv
  simp only [hk, if_false, Glob.boxed]
  rfl

theorem assignS_cell (hk : (G.S.info x).kind ≠ .global) (hg : Good (assignS G.S x v s).1 = true) :
    ((look s.fr.cells x).isNone && G.boxed x) = false := by
  rw [assignS_eq hk] at hg
  cases h : (look s.fr.cells x).isNone && G.boxed x with
  | false => rfl
  | true => rw [h] at hg; simp [Good] at hg

theorem assignS_boxed (hk : (G.S.info x).kind ≠ .global) (hb : G.boxed x = true) (hc : conv G.S x v = .val u)
    (hg : Good (assignS G.S x v s).1 = true) :
    ∃ a, look s.fr.cells x = some a ∧ assignS G.S x v s = (.val v, { s with w := s.w.store a u }) := by
  rw [assignS_eq hk, hc] at hg ⊢
  cases e : look s.fr.cells x with
  | none => simp [e, hb, Good] at hg
  | some a =>
    refine ⟨a, rfl, ?_⟩
    simp only [e, Option.isNone_some, Bool.false_and, Option.isSome_some, if_true, Bool.false_eq_true,
      if_false] at hg ⊢
    by_cases m : s.w.frozen.contains a = true
    · rw [if_pos m] at hg; simp [Good] at hg
    · rw [if_neg m]

theorem assignS_slot (hk : (G.S.info x).kind ≠ .global) (hb : G.boxed x = false) (hc : conv G.S x v = .val u)
    (hg : Good (assignS G.S x v s).1 = true) (hl : ∀ y a, look s.fr.cells y = some a → a < s.w.heap.length)
    (hf : ∀ a ∈ s.w.frozen, a < s.w.heap.length) :
    ∃ a s', assignS G.S x v s = (.val v, s') ∧ ((a = s.w.heap.length ∧ look s.fr.cells x = none) ∨ look s.fr.cells x = some a) ∧
      a ∉ s.w.frozen ∧ s'.fr.lam = s.fr.lam ∧ s'.fr.pending = s.fr.pending ∧
      (∀ y, look s'.fr.cells y = if y = x then some a else look s.fr.cells y) ∧
      a < s'.w.heap.length ∧ s.w.heap.length ≤ s'.w.heap.length ∧
      (∀ b, s'.w.load b = if b = a then some u else s.w.load b) ∧ s'.w = { s.w with heap := s'.w.heap } := by
  rw [assignS_eq hk, hc] at hg ⊢
  cases e : look s.fr.cells x with
  | none =>
    have hc' : ∀ y, look (newCell x none s).fr.cells y =
        if y = x then some s.w.heap.length else look s.fr.cells y := fun y => look_put _ _ _ _
    have hn : (newCell x none s).w.frozen.contains s.w.heap.length = false := by
      simp only [List.contains_eq_mem, decide_eq_false_iff_not]
      intro m; exact absurd (hf _ m) (Nat.lt_irrefl _)
    have len : (newCell x none s).w.heap.length = s.w.heap.length + 1 := by simp [newCell, W.alloc]
    refine ⟨s.w.heap.length, { newCell x none s with w := (newCell x none s).w.store s.w.heap.length u },
      ?_, .inl ⟨rfl, rfl⟩, fun m => absurd (hf _ m) (Nat.lt_irrefl _), rfl, rfl, hc', ?_, ?_, fun b => ?_, rfl⟩
    · simp only [e, hb, Bool.and_false, Option.isSome_none, Bool.false_eq_true, if_false, hc', if_true, hn]
    · simp [W.store, len]
    · simp [W.store, len]
    · rw [load_store _ _ _ _ (by rw [len]; omega)]
      by_cases q : b = s.w.heap.length
      · simp [q]
      · rw [if_neg q, if_neg q]
        exact (load_alloc s.w b none).trans (if_neg q)
  | some a =>
    simp only [e, Option.isNone_some, Bool.false_and, Option.isSome_some, if_true, Bool.false_eq_true,
      if_false] at hg ⊢
    have hf' : ¬ s.w.frozen.contains a = true := by
      intro m; rw [if_pos m] at hg; simp [Good] at hg
    refine ⟨a, { s with w := s.w.store a u }, if_neg hf', .inr rfl, by simpa using hf', rfl, rfl, fun y => ?_,
      ?_, ?_, fun b => load_store _ _ _ _ (hl x a e), rfl⟩
    · split
      · next h => rw [h]; exact e
      · rfl
    · simpa [W.store] using hl x a e
    · simp [W.store]

/-- A call whose last argument changes the state. -/
theorem EvT.call3 {P : ProgT} {f a b c : Syn} (hf : EvT P f t (.val (.fn n)) t) (hn : f.attr.str ≠ "eval_closure_type")
    (ha : EvT P a t (.val va) t) (hb : EvT P b t (.val vb) t) (hc : EvT P c t o t')
    (h : (done o = true ∧ o' = o ∧ t'' = t') ∨
      ∃ v w, o = .val v ∧ primT P (.fn n) [va, vb, v] t'.w = some (o', w) ∧ t'' = { t' with w }) :
    EvT P (callN f [a, b, c]) t o' t'' := by
  refine Ev.succ (Ev.congr ?_ fun k => evalT_call P hn _ t k)
  simp only [argsV]
  refine Ev.bind (f := fun k => evalT P k f t) (g := fun k r => bindV r _) hf ?_
  show Ev (fun k => bindV (evalT P k a t) _) _
  refine Ev.bind (f := fun k => evalT P k a t) (g := fun k r => bindV r _) ha ?_
  show Ev (fun k => bindV (evalT P k b t) _) _
  refine Ev.bind (f := fun k => evalT P k b t) (g := fun k r => bindV r _) hb ?_
  show Ev (fun k => bindV (evalT P k c t) _) _
  refine Ev.bind (f := fun k => evalT P k c t) (g := fun k r => bindV r _) hc ?_
  refine (Ev.const _).congr fun k => ?_
  rcases h with ⟨h, rfl, rfl⟩ | ⟨v, w, rfl, h, rfl⟩
  · exact bindV_done h
  · simp [bindV, callK, h]

theorem primT_set : primT P (.fn "setfield!") [.box b, .sym "contents", v] w = some (.val v, w.store b v) := rfl

theorem frozen_lt (h : WR G β w w') : ∀ a ∈ w.frozen, a < w.heap.length := by
  intro a m
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h.frz a m).2
  exact load_lt hv

/-- An assignment, when the value is known. `rhs` runs from `t₀` to `t`. -/
theorem asg_val {t₀ t : StT} {rhs r : Syn} (ok : CtxOk G Γ) (hself : Γ.caps x = true → Var G Γ.self) (hr : Rel G Γ β s t)
    (hN : ∀ ck, G.N < G.cl ck) (hx : Var G x) (hs : x ≠ Γ.self) (hv : VRw G β s.w v v')
    (he : EvT G.T rhs t₀ (.val v') t) (ha : Asg G Γ x rhs r) :
    Sim G Γ β s (some (assignS G.S x v s)) fun k => evalT G.T k r t₀ := by
  intro o s' eq hg
  have eq : assignS G.S x v s = (o, s') := by simpa using eq
  have hg' : Good (assignS G.S x v s).1 = true := by rw [eq]; exact hg
  have hcell := assignS_cell hx.kind hg'
  have hstuck : conv G.S x v ≠ .stuck := by
    intro h; rw [assignS_eq hx.kind, hcell, h] at hg'; simp [Good] at hg'
  -- a slot
  have slotCase : ∀ (u u' : Val) (t' : StT), conv G.S x v = .val u → VRw G β s.w u u' → G.boxed x = false →
      t'.w = t.w → (∀ y, y ≤ G.N → y ≠ x → look t'.fr y = look t.fr y) →
      (∀ ck, look t'.fr (G.cl ck) = look t.fr (G.cl ck)) → look t'.fr x = some u' → o = .val v ∧
      Step G Γ β s β s' ∧ Rel G Γ β s' t' := by
    intro u u' t' hc hu hb w1 h1 h2 h3
    obtain ⟨a, s'', q, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ :=
      assignS_slot hx.kind hb hc hg' hr.fr.lt (frozen_lt hr.w)
    rw [eq] at q; cases q
    have hcap : Γ.caps x = false := by
      cases c : Γ.caps x with
      | false => rfl
      | true =>
        rcases p1 with ⟨-, p1⟩ | p1
        · exact absurd p1 (hr.fr.dom x c)
        · obtain ⟨_, _, _, _, _, m, _⟩ := hr.fr.captCell x a c p1 hb
          exact absurd m p2
    refine ⟨rfl, ?_⟩
    refine hr.slotCell hx (h1 _ ok.self hs.symm) hcap hb p3 p4 p5 p6 p7 p8 (p1.imp_left (·.1)) p2 p9 w1 h1 h2 ⟨fun v hv => ?_, fun h => by cases h⟩
    cases hv
    exact ⟨u', h3, hu⟩
  have hcl : ∀ ck, G.cl ck ≠ x := fun ck h => by have := hN ck; have := hx.le; omega
  cases ha with
  | plain h hb =>
    have hc : conv G.S x v = .val v := by simp [conv, h]
    obtain ⟨rfl, h1, h2⟩ := slotCase v v' { t with fr := put t.fr x v' } hc hv hb rfl
      (fun y _ n => by rw [look_put, if_neg n]) (fun ck => by rw [look_put, if_neg (hcl ck)])
      (by rw [look_put, if_pos rfl])
    exact ⟨β, .val v', _, EvT.assign rfl he, h1, h2, .val (h1.toGrow.vr hv)⟩
  | @slot tmp r' hb ht hst =>
    have r1 : EvT G.T (node .assign [bindingEx tmp, rhs]) t₀ (.val v') { t with fr := put t.fr tmp v' } :=
      .assign rfl he
    obtain ⟨t', e1, w1, l1, h⟩ := stored_run (t := { t with fr := put t.fr tmp v' }) hst ht hv
      (by rw [look_put, if_pos rfl]) hstuck
    have e1 := (Same.put ht v').trans e1
    have ne : tmp ≠ x := by have := ht.new; have := hx.le; omega
    rcases h with ⟨e, hc, hr1⟩ | ⟨u, u', hc, -, hu, hr1⟩
    · rw [assignS_eq hx.kind, hcell, hc] at eq
      cases eq
      exact ⟨β, .thr e, t', EvT.blockEnd (.cons r1 .nil) (.assignEnd hr1 rfl) rfl, .refl, hr.same ok e1 w1, .thr⟩
    · obtain ⟨rfl, h1, h2⟩ := slotCase u u' { t' with fr := put t'.fr x u' } hc hu hb w1
        (fun y l n => by rw [look_put, if_neg n]; exact e1.old y l)
        (fun ck => by rw [look_put, if_neg (hcl ck)]; exact e1.cl ck) (by rw [look_put, if_pos rfl])
      refine ⟨β, .val v', _, EvT.block (.cons r1 (.cons (.assign rfl hr1) .nil)) (.slot ht.kind ?_), h1, h2,
        .val (h1.toGrow.vr hv)⟩
      rw [look_put]; exact (if_neg ne).trans l1
  | @box tmp r' hb ht hst =>
    let t1 : StT := { t with fr := put t.fr tmp v' }
    have r1 : EvT G.T (node .assign [bindingEx tmp, rhs]) t₀ (.val v') t1 := .assign rfl he
    have hr1 : Rel G Γ β s t1 := hr.same ok (Same.put ht v') rfl
    obtain ⟨t', e1, w1, l1, h⟩ := stored_run (t := t1) hst ht hv (by rw [look_put, if_pos rfl]) hstuck
    rcases h with ⟨e, hc, h2⟩ | ⟨u, u', hc, hty, hu, h2⟩
    · rw [assignS_eq hx.kind, hcell, hc] at eq
      cases eq
      obtain ⟨a, hl⟩ : ∃ a, look s.fr.cells x = some a := by
        cases l : look s.fr.cells x with
        | none => simp [l, hb] at hcell
        | some a => exact ⟨a, rfl⟩
      obtain ⟨b, ha, -⟩ := acc_box ok hself hr1 hx hb hl
      exact ⟨β, .thr e, t', EvT.blockEnd (.cons r1 .nil) (.call3 (.core _) (by decide) ha (.sym _) h2
        (.inl ⟨rfl, rfl, rfl⟩)) rfl, .refl, hr1.same ok e1 w1, .thr⟩
    · obtain ⟨a, hl, e⟩ := assignS_boxed hx.kind hb hc hg'
      rw [e] at eq; cases eq
      obtain ⟨b, ha, hβ⟩ := acc_box ok hself hr1 hx hb hl
      obtain ⟨h3, h4⟩ := hr1.boxStore (t' := { t' with w := t'.w.store b u' }) ok hβ hu hty e1 (by rw [w1])
      refine ⟨β, .val v', _, EvT.block (.cons r1 (.cons (.call3 (.core _) (by decide) ha (.sym _) h2
        (.inr ⟨u', _, rfl, primT_set, rfl⟩)) .nil)) (.slot ht.kind l1), h3, h4, .val (h3.toGrow.vr hv)⟩

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
