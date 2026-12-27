import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Assign

/-!
Reads of variables, and how a closure is made.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

variable {G : Glob} {Γ : Ctx}

/-- What does not depend on the function. -/
structure Wf (G : Glob) : Prop where
  cl : ∀ ck, G.N < G.cl ck

structure Fn (G : Glob) (Γ : Ctx) : Prop extends CtxOk G Γ where
  var : ∀ x, Γ.caps x = true → Var G Γ.self

theorem primT_isdef : primT P (.fn "isdefined") [.box b, .sym "contents"] w = some (.val (.bool (w.load b).isSome), w) := rfl

theorem primT_get (h : w.load b = some v) :
    primT P (.fn "getfield") [.box b, .sym "contents"] w = some (.val v, w) := by simp [primT, h]

/-- The start of `get_box_contents`: `box` gets the box, and an empty box throws. -/
theorem boxRead_run (hf : Fn G Γ) (hr : Rel G Γ β s t) (hx : Var G x) (hb : G.boxed x = true)
    (hc : look s.fr.cells x = some a) (tb : Tmp G b) (tu : Tmp G u) (ne : b ≠ u) {access : Syn}
    (hn : (G.T.info u).name = (G.S.info x).name) :
    (∃ v v' t', s.w.load a = some v ∧ VRw G β s.w v v' ∧ typed G x v ∧ Rel G Γ β s t' ∧
      (EvT G.T (callN (coreL "getfield") [bindingEx b, symL "contents"]) t' (.val v') t') ∧
      (∀ o t'', EvT G.T access t' o t'' → EvT G.T (boxRead b u (acc Γ x) access) t o t'')) ∨
    (s.w.load a = none ∧ ∃ t', Rel G Γ β s t' ∧
      EvT G.T (boxRead b u (acc Γ x) access) t (.thr (.undef (G.S.info x).name)) t') := by
  obtain ⟨d, ha, hβ⟩ := acc_box hf.toCtxOk (hf.var _) hr hx hb hc
  let t1 : StT := { t with fr := put t.fr b (.box d) }
  have r1 : EvT G.T (node .assign [bindingEx b, acc Γ x]) t (.val (.box d)) t1 := .assign rfl ha
  have h1 : Rel G Γ β s t1 := hr.same hf.toCtxOk (Same.put tb _) rfl
  have eb : EvT G.T (bindingEx b) t1 (.val (.box d)) t1 :=
    .slot tb.kind (by show look (put _ _ _) _ = _; rw [look_put, if_pos rfl])
  obtain ⟨-, -, h3, h4⟩ := hr.w.box a d x hβ
  have cond : EvT G.T (callN (coreL "isdefined") [bindingEx b, symL "contents"]) t1
      (.val (.bool (t.w.load d).isSome)) t1 :=
    .prim (.core _) (by decide) (.cons eb (.cons (.sym _) .nil)) primT_isdef
  cases q : s.w.load a with
  | none =>
    refine .inr ⟨rfl, ?_⟩
    have q' : t.w.load d = none := by rw [q] at h3; revert h3; generalize t.w.load d = z; intro h3; cases h3; rfl
    let t2 : StT := { t1 with fr := t1.fr.filter (·.1 != u) }
    refine ⟨t2, h1.same hf.toCtxOk (Same.del tu) rfl, ?_⟩
    have hu : EvT G.T (bindingEx u) t2 (.thr (.undef (G.S.info x).name)) t2 := by
      rw [← hn]
      refine .undef tu.kind ?_
      show look (t1.fr.filter _) u = none
      rw [look_filter_ne, if_pos rfl]
    refine EvT.blockEnd (l := [access]) (.cons r1 .nil) (.if_ (b := false) (by rw [q'] at cond; exact cond) ?_) rfl
    exact .block (.cons .newvar .nil) hu
  | some v =>
    rw [q] at h3
    obtain ⟨v', q', hv⟩ : ∃ v', t.w.load d = some v' ∧ VRw G β s.w v v' := by
      revert h3; generalize t.w.load d = z; intro h3
      cases h3 with | some h => exact ⟨_, rfl, h⟩
    refine .inl ⟨v, v', t1, rfl, hv, h4 v q, h1, ?_, ?_⟩
    · exact .prim (w := t1.w) (.core _) (by decide) (.cons eb (.cons (.sym _) .nil)) (primT_get q')
    · intro o t'' h
      exact .block (.cons r1 (.cons (.if_ (b := true) (by rw [q'] at cond; exact cond) .tomb) .nil)) h

/-! ### Closures -/

theorem look_mem {d : List (Nat × α)} (h : look d k = some v) : (k, v) ∈ d := by
  induction d with
  | nil => simp [look] at h
  | cons p d ih =>
    obtain ⟨k₀, v₀⟩ := p
    simp only [look, List.lookup_cons] at h
    split at h
    · next e => simp at e; subst e; simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem look_ne_none {d : List (Nat × α)} (h : (k, v) ∈ d) : look d k ≠ none := by
  induction d with
  | nil => simp at h
  | cons p d ih =>
    obtain ⟨k₀, v₀⟩ := p
    simp only [look, List.lookup_cons]
    split
    · simp
    · next e =>
      rcases List.mem_cons.1 h with q | q
      · cases q; simp at e
      · exact ih q

theorem captureS_spec {P : ProgS} {s : StS} : ∀ {ids cells fz cells' fz'},
    captureS P s ids cells fz = some (cells', fz') →
    (∀ p ∈ cells, look s.fr.cells p.1 = some p.2 ∧ (isBoxed (P.info p.1) = false → p.2 ∈ fz ∧ (s.w.load p.2).isSome)) →
    (∀ p ∈ cells', look s.fr.cells p.1 = some p.2 ∧
      (isBoxed (P.info p.1) = false → p.2 ∈ fz' ∧ (s.w.load p.2).isSome)) ∧
    (∀ x, (∃ a, (x, a) ∈ cells') ↔ (∃ a, (x, a) ∈ cells) ∨ x ∈ ids) ∧
    (∀ a ∈ fz, a ∈ fz') ∧
    (∀ a ∈ fz', a ∈ fz ∨ ∃ x ∈ ids, isBoxed (P.info x) = false ∧ look s.fr.cells x = some a)
  | [], cells, fz, cells', fz', h, hc => by
    simp only [captureS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun p m => hc p (by simpa using m), by simp, fun _ h => h, fun _ h => .inl h⟩
  | id :: ids, cells, fz, cells', fz', h, hc => by
    simp only [captureS] at h
    split at h
    · cases h
    · next a ha =>
      split at h
      · next hb =>
        have := captureS_spec h fun p m => by
          rcases List.mem_cons.1 m with rfl | m
          · exact ⟨ha, fun q => by simp [hb] at q⟩
          · exact hc p m
        refine ⟨this.1, fun x => ?_, this.2.2.1, fun a m => ?_⟩
        · rw [this.2.1]
          simp only [List.mem_cons, Prod.mk.injEq]
          constructor
          · rintro (⟨a, ⟨rfl, -⟩ | h⟩ | h) <;> simp_all
            exact .inl ⟨a, h⟩
          · rintro (⟨a, h⟩ | rfl | h)
            · exact .inl ⟨a, .inr h⟩
            · exact .inl ⟨a, .inl ⟨rfl, rfl⟩⟩
            · exact .inr h
        · rcases this.2.2.2 a m with h | ⟨x, h, h'⟩
          · exact .inl h
          · exact .inr ⟨x, List.mem_cons_of_mem _ h, h'⟩
      · next hb =>
        split at h
        · next hl =>
          have := captureS_spec h fun p m => by
            rcases List.mem_cons.1 m with rfl | m
            · exact ⟨ha, fun _ => ⟨List.mem_cons_self .., hl⟩⟩
            · exact ⟨(hc p m).1, fun q => ⟨List.mem_cons_of_mem _ ((hc p m).2 q).1, ((hc p m).2 q).2⟩⟩
          refine ⟨this.1, fun x => ?_, fun a m => this.2.2.1 a (List.mem_cons_of_mem _ m), fun a m => ?_⟩
          · rw [this.2.1]
            simp only [List.mem_cons, Prod.mk.injEq]
            constructor
            · rintro (⟨a, ⟨rfl, -⟩ | h⟩ | h) <;> simp_all
              exact .inl ⟨a, h⟩
            · rintro (⟨a, h⟩ | rfl | h)
              · exact .inl ⟨a, .inr h⟩
              · exact .inl ⟨a, .inl ⟨rfl, rfl⟩⟩
              · exact .inr h
          · rcases this.2.2.2 a m with h | ⟨x, h, h'⟩
            · rcases List.mem_cons.1 h with rfl | h
              · exact .inr ⟨id, List.mem_cons_self .., by simpa using hb, ha⟩
              · exact .inl h
            · exact .inr ⟨x, List.mem_cons_of_mem _ h, h'⟩
        · cases h

theorem lookup_fields {f : Nat → String} {g : Nat → Val} : ∀ {ys : List Nat}, (ys.map f).Nodup → x ∈ ys →
    ((ys.map f).zip (ys.map g)).lookup (f x) = some (g x)
  | y :: ys, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases e : f x = f y
    · have : x = y := by
        rcases List.mem_cons.1 hm with h | h
        · exact h
        · exact absurd (e ▸ List.mem_map_of_mem h) hn.1
      subst this; simp
    · have e' : (f x == f y) = false := by simpa using e
      rw [e']
      rcases List.mem_cons.1 hm with h | h
      · subst h; exact absurd rfl e
      · exact lookup_fields hn.2 h

theorem args_run {P : ProgT} {t : StT} {f : Nat → Syn} {g : Nat → Val} : ∀ {ys : List Nat},
    (∀ y ∈ ys, EvT P (f y) t (.val (g y)) t) → All2 (fun e v => EvT P e t (.val v) t) (ys.map f) (ys.map g)
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (List.mem_cons_self ..)) (args_run fun y m => h y (List.mem_cons_of_mem _ m))

theorem EvT.tyName {P : ProgT} {t : StT} (hk : (P.info x).kind = .global) (hf : (P.fields x).isSome = true) :
    EvT P (bindingEx x) t (.val (.ty x)) t := by
  refine Ev.succ ((Ev.const _).congr fun k => ?_)
  simp [evalT, stepT, bindingEx, Syn.head, Syn.attr, hk, hf]

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
