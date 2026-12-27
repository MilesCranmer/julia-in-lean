import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Relation

/-!
The parts of the evaluators that closure conversion does not change: functions that programs call,
and control flow.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

/-! ### Changes of the world -/

theorem FR.grow (h : FR G Γ β w f f') (g : Grow β w β' w')
    (k : ∀ a, a < w.heap.length → β a = none → w'.load a = w.load a) : FR G Γ β' w' f f' where
  lam := h.lam
  lt x a e := Nat.lt_of_lt_of_le (h.lt x a e) g.len
  dom := h.dom
  captBox x a c e b := by
    obtain ⟨v, b, h1, h2, h3⟩ := h.captBox x a c e b
    exact ⟨v, b, h1, h2, g.box _ _ h3⟩
  captCell x a c e b := by
    obtain ⟨v, u, u', h1, h2, h3, h4, h5⟩ := h.captCell x a c e b
    exact ⟨v, u, u', h1, h2, (g.frz a h3).1, (g.frz a h3).2.trans h4, g.vr h5⟩
  box x a l c e b := by
    obtain ⟨b, h1, h2⟩ := h.box x a l c e b
    exact ⟨b, h1, g.box _ _ h2⟩
  slot x a l c e b := by
    obtain ⟨h1, h2, h3⟩ := h.slot x a l c e b
    rw [k a (h.lt x a e) h1]
    refine ⟨g.none a (h.lt x a e) h1, fun v hv => ?_, h3⟩
    obtain ⟨v', p, q⟩ := h2 v hv
    exact ⟨v', p, g.vr q⟩
  inj := h.inj
  pend x v e := by
    obtain ⟨v', p, q⟩ := h.pend x v e
    exact ⟨v', p, g.vr q⟩

/-- A change of the log, the oracle, the counter or the stored closures. -/
theorem Grow.same (h : w'.heap = w.heap) (f : w'.frozen = w.frozen) : Grow β w β w' := by
  refine ⟨fun _ _ h => h, by rw [h]; exact Nat.le_refl _, fun _ _ h => h, fun a m => ?_⟩
  rw [f]
  exact ⟨m, by simp [W.load, h]⟩

theorem Step.same {s s' : StS} (h : s'.w.heap = s.w.heap) (f : s'.w.frozen = s.w.frozen)
    (e : s'.fr = s.fr) : Step G Γ β s β s' :=
  ⟨.same h f, fun a _ _ _ => by simp [W.load, h], fun _ _ _ _ _ q => .inl (by rwa [e] at q)⟩

theorem All2.shown (h : All2 (VR G β ld fz) as as') : as.map (·.shown) = as'.map (·.shown) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [VR.shown h, ih]

theorem prim_sim (hw : WR G β w w') (ha : All2 (VRw G β w) as as') (hg : Good (prim f as w).1 = true) :
    OR (VRw G β w) (prim f as w).1 (prim f as' w').1 ∧ WR G β (prim f as w).2 (prim f as' w').2 ∧
      (prim f as w).2.heap = w.heap ∧ (prim f as w).2.frozen = w.frozen := by
  have ho := hw.oracle
  have hc := hw.count
  have keepW : ∀ (l l' o o' c c') , l = l' → o = o' → c = c' →
      WR G β { w with log := l, oracle := o, count := c } { w' with log := l', oracle := o', count := c' } :=
    fun _ _ _ _ _ _ a b c => ⟨a, b, c, hw.cls, hw.box, hw.inj, hw.frz⟩
  revert hg
  unfold prim
  split
  · intro _
    have hs : " ".intercalate (as.map (·.shown)) = " ".intercalate (as'.map (·.shown)) := by rw [ha.shown]
    refine ⟨.val (.atom rfl), keepW _ _ _ _ _ _ ?_ ho hc, rfl, rfl⟩
    simp only [List.map] at hs ⊢
    rw [hs, hw.log]
  · cases ha
    intro _
    simp only [W.ask, ← ho]
    exact ⟨.val (.atom rfl), keepW _ _ _ _ _ _ hw.log rfl hc, trivial, trivial⟩
  · cases ha
    intro _
    simp only [← hc]
    exact ⟨.val (.atom rfl), keepW _ _ _ _ _ _ hw.log ho rfl, trivial, trivial⟩
  · cases ha
    intro _
    simp only [W.ask, ← ho]
    refine ⟨?_, keepW _ _ _ _ _ _ hw.log rfl hc, trivial, trivial⟩
    by_cases e : w.oracle.headD false = true
    · simp only [e, if_true]; exact .thr
    · simp only [e, if_false]; exact .val (.atom rfl)
  · rcases ha with _ | ⟨h, ⟨⟩⟩
    intro _
    exact ⟨.val (.atom rfl), ⟨hw.log, ho, hc, .cons h hw.cls, hw.box, hw.inj, hw.frz⟩, rfl, rfl⟩
  · rcases ha with _ | ⟨h, _ | ⟨h', ⟨⟩⟩⟩
    cases h; cases h'
    intro _
    exact ⟨.val (.atom rfl), hw, rfl, rfl⟩
  · intro h; simp [Good] at h

/-- The names of the functions that programs can call. -/
theorem prim_names (h : Good (prim f as w).1 = true) :
    f = "lg" ∨ f = "rnd" ∨ f = "fresh" ∨ f = "mt" ∨ f = "keep" ∨ f = "+" := by
  revert h
  unfold prim
  split <;> simp [Good]

theorem VR.fn_iff (h : VR G β ld fz v w) : v = .fn n ↔ w = .fn n := by
  cases h <;> simp

section
variable {evS : Syn → StS → Res FrS} {evT : Nat → Syn → StT → Res (List (Nat × Val))}
  {Cv : Syn → Syn → Prop}

/-- What the evaluators do for each part of an expression. -/
def SimEv (G : Glob) (Γ : Ctx) (Cv : Syn → Syn → Prop) (evS : Syn → StS → Res FrS)
    (evT : Nat → Syn → StT → Res (List (Nat × Val))) : Prop :=
  ∀ e e' β s t, Cv e e' → Rel G Γ β s t → Sim G Γ β s (evS e s) fun k => evT k e' t

theorem seqV_sim (H : SimEv G Γ Cv evS evT) (hc : All2 Cv es es') (hr : Rel G Γ β s t)
    (hv : VRw G β s.w v v') : Sim G Γ β s (seqV evS es v s) fun k => seqV (evT k) es' v' t := by
  induction hc generalizing β s t v v' with
  | nil => exact .ret hr fun _ => .val hv
  | @cons e e' as bs h h' ih =>
    cases h' with
    | nil => exact H _ _ _ _ _ h hr
    | cons h₂ h₃ => exact (H _ _ _ _ _ h hr).bind fun β' v v' s' t' _ hr hv => ih hr hv

theorem argsV_sim (H : SimEv G Γ Cv evS evT) (hc : All2 Cv es es') (hr : Rel G Γ β s t)
    (hv : All2 (VRw G β s.w) vs vs') {k : List Val → StS → Res FrS}
    {k' : Nat → List Val → StT → Res (List (Nat × Val))}
    (hk : ∀ β s t vs vs', Rel G Γ β s t → All2 (VRw G β s.w) vs vs' →
      Sim G Γ β s (k vs s) fun n => k' n vs' t) :
    Sim G Γ β s (argsV evS es vs s k) fun n => argsV (evT n) es' vs' t (k' n) := by
  induction hc generalizing β s t vs vs' with
  | nil => exact hk _ _ _ _ _ hr hv.reverse
  | cons h _ ih =>
    exact (H _ _ _ _ _ h hr).bind fun β' v v' s' t' st hr hv' =>
      ih hr (.cons hv' (hv.imp fun _ _ r => st.toGrow.vr r))

/-- A condition is the same `Bool` on both sides, or none on both sides. -/
theorem VR.bool (h : VR G β ld fz v w) : (∃ b, v = .bool b ∧ w = .bool b) ∨
    ((∀ b, v ≠ .bool b) ∧ ∀ b, w ≠ .bool b) := by
  cases h with
  | atom h => cases v <;> simp
  | clo => simp

theorem condV_sim (hr : Rel G Γ β s t) (hv : VRw G β s.w v v') {yes no : StS → Res FrS}
    {yes' no' : Nat → StT → Res (List (Nat × Val))}
    (hy : Sim G Γ β s (yes s) fun k => yes' k t) (hn : Sim G Γ β s (no s) fun k => no' k t) :
    Sim G Γ β s (condV v s yes no) fun k => condV v' t (yes' k) (no' k) := by
  rcases hv.bool with ⟨b, rfl, rfl⟩ | ⟨h, h'⟩
  · cases b
    · exact hn
    · exact hy
  · have e : condV v s yes no = some (.thr .typeError, s) := by
      unfold condV; split <;> simp_all
    have e' : ∀ k, condV v' t (yes' k) (no' k) = some (.thr .typeError, t) := by
      intro k; unfold condV; split <;> simp_all
    rw [e]
    exact (Sim.ret hr fun _ => .thr).congr e'

theorem termsV_sim (H : SimEv G Γ Cv evS evT) (hc : All2 Cv es es') (hr : Rel G Γ β s t) :
    Sim G Γ β s (termsV evS stop es s) fun k => termsV (evT k) stop es' t := by
  induction hc generalizing β s t with
  | nil => exact .ret hr fun _ => .val (.atom rfl)
  | cons h h' ih =>
    cases h' with
    | nil => exact H _ _ _ _ _ h hr
    | @cons _ _ as bs h₂ h₃ =>
      refine (H _ _ _ _ _ h hr).bind fun β' v v' s' t' _ hr hv => ?_
      rcases hv.bool with ⟨b, rfl, rfl⟩ | ⟨h, h'⟩
      · by_cases e : b = stop
        · simp only [e, if_true]
          exact .ret hr fun _ => .val (.atom rfl)
        · simp only [e, if_false]
          exact ih hr
      · cases v <;> cases v' <;> simp at h h' <;> exact .ret hr fun _ => .thr

end

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
