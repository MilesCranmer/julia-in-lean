import JuliaLean.Proofs.src.subtype.Obvious

/-!
The full algorithm of `src/subtype.c` on ground types (see `Order.lean`): whenever `subtype` answers,
its answer is the order `Sub`, and it leaves the environment as it was.
-/

namespace JuliaLean.Proofs.src.subtype

open JuliaLean.C

variable {T : Types} {sup : Val → Val}

/-- An environment without type variables and without a pending tuple length offset. -/
structure Plain (e : StEnv) : Prop where
  vars : e.vars = #[]
  typevars : e.typevars = []
  offset : e.Loffset = 0

theorem resolve_plain {e : StEnv} (he : Plain e) (n : Nat) (v : Val) :
    PostE e (resolveVal n v) fun r e' => r = v ∧ e' = e := by
  cases n with
  | zero => unfold resolveVal; exact PostE.budget
  | succ n =>
    unfold resolveVal
    refine PostE.get (PostE.ite (fun _ => PostE.pure ⟨rfl, rfl⟩) fun h => ?_)
    exact absurd (by simp [he.typevars]) h

theorem pop_push (st : UnionState) : popUnionstate st (pushUnionstate st) = st := by
  unfold popUnionstate pushUnionstate
  obtain ⟨d, m, u, k⟩ := st
  simp only [UnionState.mk.injEq, true_and, Array.size_extract, Nat.sub_zero]
  apply Array.ext'
  simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero,
    Nat.sub_zero, ← Array.length_toList]
  rw [List.take_of_length_le (l := List.drop _ _) (by simp)]
  rcases Nat.le_total (((u + 7) / 8) * 8) k.toList.length with h | h
  · rw [Nat.min_eq_left h, List.take_append_drop]
  · rw [Nat.min_eq_right h, List.take_of_length_le h]; simp

theorem nextUnionState_none {e : StEnv} {R : Bool}
    (h : (if R then e.Runions else e.Lunions).more = 0) :
    PostE e (nextUnionState R) fun r e' => r = false ∧ e' = e := by
  unfold nextUnionState unionState
  refine PostE.bind (P := fun st e' => st.more = 0 ∧ e' = e) (PostE.get (PostE.pure ⟨h, rfl⟩)) ?_
  rintro st _ ⟨h, rfl⟩
  refine PostE.ite (fun _ => PostE.pure ⟨rfl, rfl⟩) fun h' => ?_
  exact absurd (by simp_all) h'

theorem mark_plain {e : StEnv} (he : Plain e) (n : Nat) (v : Val) :
    PostE e (markRequiredTupleElement n T v) fun _ e' => e' = e := by
  unfold markRequiredTupleElement
  refine PostE.get (PostE.ite (fun _ => PostE.pure rfl) fun _ => PostE.get ?_)
  rw [he.vars]
  refine PostE.bind (P := fun _ e' => e' = e) ?_ fun _ _ h => PostE.pure h
  exact PostE.forRange 0 _ _ (fun _ _ e' => e' = e) _ rfl (fun i hi => absurd hi (by omega)) fun _ _ h => h

theorem egal_iff (n : Nat) {a b : Val} (ga : Ground T a) (gb : Ground T b) :
    PostC (egal n T a b) fun r => (r = true ↔ a = b) := by
  by_cases h : a = b
  · subst h
    cases n with
    | zero => unfold egal; exact PostC.budget
    | succ n =>
      unfold egal
      exact PostC.ite (fun _ => PostC.pure (by simp)) fun h => absurd (beq_self a) h
  · exact (egal_ground n ga gb).mono fun r hr => ⟨hr, fun h' => absurd h' h⟩

theorem last_plain {ps : List Val} (h : ∀ p ∈ ps, Ground T p) :
    (ps.getLast?.getD .bottom).varargKind = .none := by
  cases hl : ps.getLast? with
  | none => rfl
  | some a => exact (h a (List.mem_of_getLast? hl)).shape.2.2.2.2.2.2.2.2.1

theorem Ground.not_indefinite {x : Val} (h : Ground T x) : isIndefiniteLengthTupleType x = false := by
  unfold isIndefiniteLengthTupleType
  rw [h.shape.2.2.2.2.2.2.2.1]
  cases h with
  | data n ps _ hp =>
    cases hl : ps.getLast? with
    | none => simp [Val.params, hl]
    | some a =>
      have := (hp a (List.mem_of_getLast? hl)).shape.2.2.2.2.2.2.2.2.1
      simp [Val.params, hl, this, show (VarargKind.none == .unbound) = false from rfl]
  | _ => simp [Val.isTupleType, Val.name?]

/-- What each function of the algorithm computes on ground types, at fuel `n`. -/
structure Right (T : Types) (sup : Val → Val) (n : Nat) : Prop where
  subtype : ∀ {x y e param}, Ground T x → Ground T y → Plain e →
    PostE e (subtype n T x y param) fun r e' => (r = true ↔ Sub sup x y) ∧ e' = e
  exists_ : ∀ {x y e se param}, Ground T x → Ground T y → Plain e →
    PostE e (existsSubtype n T x y se param) fun r e' => (r = true ↔ Sub sup x y) ∧
      (r = true → e'.Lunions.more = 0)
  forallExists : ∀ {x y e param}, Ground T x → Ground T y → Plain e →
    PostE e (forallExistsSubtype n T x y param) fun r _ => (r = true ↔ Sub sup x y)
  jlSubtypeEnv : ∀ {x y}, Ground T x → Ground T y →
    PostC (jlSubtypeEnv n T x y) fun r => (r = true ↔ Sub sup x y)
  jlSubtype : ∀ {x y}, Ground T x → Ground T y →
    PostC (jlSubtype n T x y) fun r => (r = true ↔ Sub sup x y)
  tail : ∀ {ps qs e param}, (∀ p ∈ ps, Ground T p) → (∀ p ∈ qs, Ground T p) →
    ps.length = qs.length → Plain e →
    PostE e (subtypeTupleTail n T (tuple ps) (tuple qs) false param) fun r e' =>
      (r = true ↔ Sub sup (tuple ps) (tuple qs)) ∧ e' = e
  tup : ∀ {ps qs e param}, (∀ p ∈ ps, Ground T p) → (∀ p ∈ qs, Ground T p) → Plain e →
    PostE e (subtypeTuple n T (tuple ps) (tuple qs) param) fun r e' =>
      (r = true ↔ Sub sup (tuple ps) (tuple qs)) ∧ e' = e
  equal : ∀ {x y e}, Ground T x → Ground T y → Plain e →
    PostE e (forallExistsEqual n T x y) fun r e' => (r = true ↔ x = y) ∧ e' = e
  local_ : ∀ {x y e param lim}, Ground T x → Ground T y → Plain e →
    PostE e (localForallExistsSubtype n T x y param lim) fun r e' => (r = true ↔ Sub sup x y) ∧ e' = e

theorem right_zero : Right T sup 0 := by
  constructor <;> intros
  · unfold C.subtype; exact PostE.budget
  · unfold existsSubtype; exact PostE.budget
  · unfold forallExistsSubtype; exact PostE.budget
  · unfold C.jlSubtypeEnv; exact PostC.budget
  · unfold C.jlSubtype; exact PostC.budget
  · unfold subtypeTupleTail; exact PostE.budget
  · unfold subtypeTuple; exact PostE.budget
  · unfold forallExistsEqual; exact PostE.budget
  · unfold localForallExistsSubtype; exact PostE.budget

section
variable {n : Nat} (D : Declared T sup) (R : Right T sup n)
include D R

omit D in
theorem exists_step {x y : Val} {e : StEnv} {se : SavedEnv} {param : ParamPos} (gx : Ground T x)
    (gy : Ground T y) (he : Plain e) :
    PostE e (existsSubtype (n + 1) T x y se param) fun r e' => (r = true ↔ Sub sup x y) ∧
      (r = true → e'.Lunions.more = 0) := by
  unfold existsSubtype
  refine PostE.modify ?_
  refine PostE.bind (PostE.forRange _ _ _ (fun i s e => s.1 = none ∧ Plain e)
    (fun s e => s.1 = none ∨ ∃ r, s.1 = some r ∧ (r = true ↔ Sub sup x y) ∧ (r = true → e.Lunions.more = 0))
    ⟨rfl, ⟨he.vars, he.typevars, he.offset⟩⟩ ?_ fun b e h => .inl h.1) ?_
  · rintro i _ b e ⟨_, he⟩
    refine PostE.modify ?_
    refine PostE.bind (R.subtype gx gy ⟨he.vars, he.typevars, he.offset⟩) ?_
    rintro r _ ⟨hr, rfl⟩
    refine PostE.ite (fun h => PostE.pure (.inr ⟨true, rfl, ?_⟩)) fun h => ?_
    · exact ⟨by simpa [h] using hr, fun _ => rfl⟩
    refine PostE.bind (nextUnionState_none rfl) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine PostE.ite (fun h => by cases h) fun _ => ?_
    refine PostE.bind (P := fun _ _ => True) PostC.triv fun _ _ _ => PostE.pure (.inr ⟨false, rfl, ?_⟩)
    exact ⟨by simpa [h] using hr, by simp⟩
  · rintro ⟨_ | r, _⟩ e (h | ⟨r', h, hr⟩)
    · exact PostE.budget
    · cases h
    · cases h
    · cases h; exact PostE.pure hr

omit D in
theorem forall_step {x y : Val} {e : StEnv} {param : ParamPos} (gx : Ground T x)
    (gy : Ground T y) (he : Plain e) :
    PostE e (forallExistsSubtype (n + 1) T x y param) fun r _ => (r = true ↔ Sub sup x y) := by
  unfold forallExistsSubtype
  refine PostE.bind (P := fun _ e' => e' = e) (PostE.get (PostE.pure (P := fun _ e' => e' = e) rfl)) ?_
  rintro se _ rfl
  refine PostE.modify ?_
  refine PostE.bind (PostE.forRange _ _ _ (fun i s e => s.1 = none ∧ Plain e)
    (fun s e => s.1 = none ∨ ∃ r, s.1 = some r ∧ (r = true ↔ Sub sup x y))
    ⟨rfl, ⟨he.vars, he.typevars, he.offset⟩⟩ ?_ fun b e h => .inl h.1) ?_
  · rintro i _ b e ⟨_, he⟩
    refine PostE.bind (R.exists_ gx gy he) ?_
    rintro r e' ⟨hr, h0⟩
    refine PostE.ite (fun h => ?_) fun h => ?_
    · refine PostE.bind (nextUnionState_none (h0 h)) ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact PostE.ite (fun _ => PostE.pure (.inr ⟨r, rfl, hr⟩)) fun h => absurd (by simp) h
    · refine PostE.ret ?_
      exact PostE.ite (fun _ => PostE.pure (.inr ⟨r, rfl, hr⟩)) fun h => absurd (by simp) h
  · rintro ⟨_ | r, _⟩ e (h | ⟨r', h, hr⟩)
    · exact PostE.budget
    · cases h
    · cases h
    · cases h; exact PostE.pure hr

theorem jlSubtypeEnv_step {x y : Val} (gx : Ground T x) (gy : Ground T y) :
    PostC (jlSubtypeEnv (n + 1) T x y) fun r => (r = true ↔ Sub sup x y) := by
  unfold jlSubtypeEnv
  refine PostC.ite (fun h => PostC.pure ?_) fun h1 => ?_
  · simp only [true_iff]
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rw [(gy.beq_iff _).1 h]; exact .any _
    · rw [(gx.beq_iff _).1 h]; exact .bot _
  refine PostC.ite (fun h => PostC.pure ?_) fun h2 => ?_
  · simp only [true_iff]
    rw [(gx.beq_iff _).1 h]; exact .refl _
  refine PostC.ite (fun h => ?_) fun _ => ?_
  · simp [gy.shape, Val.isSomeType] at h
  refine PostC.ite (fun h => by simp [gx.shape, gy.shape] at h) fun _ => ?_
  refine PostC.bind (obviousSubtype_ground D n gx gy) fun r hr => ?_
  cases r with
  | some b => exact PostC.pure (hr b rfl)
  | none =>
    have h := R.forallExists (param := .none) (e := { initStenv with closedInputs := none, inputs := (x, y) })
        gx gy ⟨rfl, rfl, rfl⟩
    exact PostC.bind (P := fun p : Bool × StEnv => p.1 = true ↔ Sub sup x y) h fun p hp => PostC.pure hp

omit D in
theorem local_step {x y : Val} {e : StEnv} {param : ParamPos} {lim : Int} (gx : Ground T x)
    (gy : Ground T y) :
    PostE e (localForallExistsSubtype (n + 1) T x y param lim) fun r e' =>
      (r = true ↔ Sub sup x y) ∧ e' = e := by
  unfold localForallExistsSubtype
  refine PostE.get ?_
  refine PostE.bindLift (P := fun r => r = true → x = y) ?_ fun r hr => ?_
  · cases n with
    | zero => unfold obviouslyInUnion; exact PostC.budget
    | succ n =>
      unfold obviouslyInUnion
      cases gx <;> cases gy <;> first
        | exact (obviouslyEgal_ground n (by constructor <;> assumption) (by constructor <;> assumption)).mono
            fun r h h' => (h h').symm
  refine PostE.ite (fun h => PostE.pure ⟨by simp [hr h, Sub.refl], rfl⟩) fun _ => ?_
  refine PostE.ite (fun _ => ?_) fun h => absurd (by simp [gx.closed, gy.closed]) h
  exact PostE.lift (R.jlSubtype gx gy)

theorem equal_step {x y : Val} {e : StEnv} (gx : Ground T x) (gy : Ground T y) (he : Plain e) :
    PostE e (forallExistsEqual (n + 1) T x y) fun r e' => (r = true ↔ x = y) ∧ e' = e := by
  unfold forallExistsEqual
  refine PostE.bindLift (obviouslyEgal_ground n gx gy) fun r hr => ?_
  refine PostE.ite (fun h => PostE.pure ⟨by simp [hr h], rfl⟩) fun h => ?_
  refine PostE.ite (fun h => by simp [gx.not_indefinite, gy.not_indefinite] at h) fun _ => ?_
  have rest : PostE e (do
      let __do_lift ← MonadState.get
      let oldL := pushUnionstate __do_lift.Lunions
      let sub ← localForallExistsSubtype n T x y .invariant (-1)
      let jp : Unit → Bool → STM Bool := fun _ sub => do
        modify fun e => { e with Lunions := popUnionstate e.Lunions oldL }
        pure sub
      if sub = true then do
        modify fun e => { e with Loffset := -e.Loffset }
        let sub ← localForallExistsSubtype n T y x .none 0
        let r ← modify fun e => { e with Loffset := -e.Loffset }
        jp r sub
      else jp () sub) fun r e' => (r = true ↔ x = y) ∧ e' = e := by
    have back : ∀ r : Bool, (r = true ↔ x = y) →
        PostE e (do
          modify fun e' => { e' with Lunions := popUnionstate e'.Lunions (pushUnionstate e.Lunions) }
          pure r) fun r e' => (r = true ↔ x = y) ∧ e' = e := by
      intro r hr
      refine PostE.modify (PostE.pure ⟨hr, ?_⟩)
      rw [pop_push]
    refine PostE.get ?_
    refine PostE.bind (R.local_ gx gy he) ?_
    rintro r _ ⟨hr, rfl⟩
    refine PostE.ite (fun h => ?_) fun h => ?_
    · refine PostE.modify ?_
      have same : ∀ e : StEnv, Plain e → { e with Loffset := -e.Loffset } = e := by
        intro e he
        have := he.offset
        cases e; simp_all
      rw [same _ he]
      refine PostE.bind (R.local_ gy gx he) ?_
      rintro r' _ ⟨hr', rfl⟩
      refine PostE.modify ?_
      rw [same _ he]
      exact back r' ⟨fun h' => Sub.antisymm D gx gy (hr.1 h) (hr'.1 h'), fun h' => hr'.2 (h' ▸ .refl _)⟩
    · exact back r ⟨fun h' => absurd h' h, fun h' => hr.2 (h' ▸ .refl _)⟩
  refine PostE.ite (fun h => ?_) fun _ => ?_
  · refine PostE.ite (fun h => PostE.pure ⟨?_, rfl⟩) fun hn => ?_
    · refine ⟨fun h => Bool.noConfusion h, ?_⟩
      rintro rfl
      simp at h
    refine PostE.ite (fun ht => ?_) fun ht => ?_
    · clear rest
      refine (R.subtype gx gy he).mono ?_
      rintro r e' ⟨hr, h1⟩
      refine ⟨hr.trans ⟨fun hs => ?_, fun h => h ▸ .refl _⟩, h1⟩
      cases gx <;> cases gy <;> simp [Val.isDatatype, Val.name?, Val.isTupleType] at h hn ht
      subst hn
      rw [Sub.same_name D (.data _ _ ‹_› ‹_›) ht hs]
    all_goals
      cases gx <;> cases gy <;>
        exact PostE.get (PostE.ite (fun h => by simp [Val.isTypevar] at h) fun _ =>
          PostE.ite (fun h => by simp [Val.isTypevar] at h) fun _ => rest)
  · cases gx <;> cases gy <;>
      exact PostE.get (PostE.ite (fun h => by simp [Val.isTypevar] at h) fun _ =>
        PostE.ite (fun h => by simp [Val.isTypevar] at h) fun _ => rest)

theorem tup_step {ps qs : List Val} {e : StEnv} {param : ParamPos} (hp : ∀ p ∈ ps, Ground T p)
    (hq : ∀ p ∈ qs, Ground T p) (he : Plain e) :
    PostE e (subtypeTuple (n + 1) T (tuple ps) (tuple qs) param) fun r e' =>
      (r = true ↔ Sub sup (tuple ps) (tuple qs)) ∧ e' = e := by
  unfold subtypeTuple
  refine PostE.ite (fun h => PostE.pure ⟨?_, rfl⟩) fun _ => ?_
  · have : ps = [] ∧ qs = [] := by simpa [tuple, Val.nparams, Val.params] using h
    simp [this, Sub.refl]
  have kx := last_plain hp
  have ky := last_plain hq
  refine PostE.ite (fun h => absurd (kx ▸ h : (VarargKind.none == .bound) = true) (by decide)) fun _ => ?_
  refine PostE.ret (PostE.ret ?_)
  refine PostE.ite (fun h => ?_) fun _ => ?_
  · exact absurd h (by rw [show (tuple ps).params = ps from rfl, kx]; decide)
  refine PostE.ite (fun h => absurd (kx ▸ h : (VarargKind.none == .int) = true) (by decide)) fun _ => ?_
  refine PostE.ite (fun h => absurd (ky ▸ h : (VarargKind.none == .int) = true) (by decide)) fun _ => ?_
  refine PostE.ite (fun h => absurd (ky ▸ h : (VarargKind.none != .none) = true) (by decide)) fun _ => ?_
  refine PostE.ite (fun _ => ?_) fun h => absurd (by rw [show (tuple qs).params = qs from rfl, ky]; rfl) h
  refine PostE.ite (fun h => PostE.pure ⟨?_, rfl⟩) fun h => ?_
  · refine ⟨fun h => Bool.noConfusion h, fun h' => ?_⟩
    rcases h'.of_tuple D with h1 | ⟨rs, h1, len, _⟩
    · exact absurd h1 (tuple_ne_any qs)
    · cases h1; simp [tuple, Val.nparams, Val.params, len] at h
  exact R.tail hp hq (by simp [tuple, Val.nparams, Val.params] at h; omega) he

set_option hygiene false in
/-- The end of one round of the tuple loop, after the pair of elements was found in order. -/
local macro "round_done" h:term : tactic => `(tactic| (
  have inv := inv $h
  refine PostE.ite (fun _ => PostE.bind (mark_plain he n _) ?_) fun _ => ?_
  · rintro _ _ rfl
    exact PostE.ite (fun _ => PostE.ite (fun _ => PostE.pure (inv _)) fun h => absurd (by simp) h)
      fun h => absurd (by simp) h
  · exact PostE.ite (fun _ => PostE.ite (fun _ => PostE.pure (inv _)) fun h => absurd (by simp) h)
      fun h => absurd (by simp) h))

theorem tail_step {ps qs : List Val} {e : StEnv} {param : ParamPos} (hp : ∀ p ∈ ps, Ground T p)
    (hq : ∀ p ∈ qs, Ground T p) (len : ps.length = qs.length) (he : Plain e) :
    PostE e (subtypeTupleTail (n + 1) T (tuple ps) (tuple qs) false param) fun r e' =>
      (r = true ↔ Sub sup (tuple ps) (tuple qs)) ∧ e' = e := by
  unfold subtypeTupleTail
  refine PostE.bind (PostE.forRange _ _ _
    (fun k s e' => e' = e ∧ k ≤ ps.length ∧
      (∀ m (h : m < ps.length), m < k → Sub sup ps[m] (qs[m]'(len ▸ h))) ∧
      ∃ reps lastx lasty xi yi, s = (none, k, k, 0, 0, reps, lastx, lasty, xi, yi, false) ∧
        ((lastx = none ∧ lasty = none) ∨ ∃ a b, lastx = some a ∧ lasty = some b ∧ Ground T a ∧ Ground T b ∧ Sub sup a b))
    (fun s e' => e' = e ∧ ((s.1 = some false ∧ ¬ Sub sup (tuple ps) (tuple qs)) ∨
      (s.1 = none ∧ (s.2.2.2.2.2.2.2.2.2.2 = true → s.2.2.2.2.1 = 0 ∧ Sub sup (tuple ps) (tuple qs)))))
    ⟨rfl, by omega, by omega, _, _, _, _, _, rfl, .inl ⟨rfl, rfl⟩⟩ ?_ ?_) ?_
  · rintro i hi _ e₀ ⟨he₀, hle, done, reps, lastx, lasty, xi, yi, rfl, hl⟩
    subst he₀
    by_cases hi' : ¬ i < ps.length
    · refine PostE.ite (fun h => absurd h hi') fun _ => ?_
      refine PostE.ite (fun h => absurd (len ▸ h) hi') fun _ => ?_
      refine PostE.ite (fun _ => PostE.pure ?_) fun h => absurd (Nat.le_of_not_lt hi') h
      exact ⟨rfl, .inr ⟨rfl, fun _ => ⟨rfl, Sub.tup _ _ len fun m hm => done m hm (by omega)⟩⟩⟩
    have hi' := Decidable.not_not.1 hi'
    have hA : (tuple ps).params[i]! = ps[i] := getElem!_pos ps i hi'
    have hB : (tuple qs).params[i]! = qs[i] := getElem!_pos qs i (len ▸ hi')
    have ga := hp _ (List.getElem_mem hi')
    have gb := hq _ (List.getElem_mem (len ▸ hi'))
    refine PostE.ite (fun _ => ?_) fun h => absurd hi' h
    rw [hA]
    refine PostE.ite (fun h => by simp [ga.shape] at h) fun _ => ?_
    refine PostE.ite (fun _ => ?_) fun h => absurd (show i < qs.length from len ▸ hi') h
    rw [hB]
    refine PostE.ite (fun h => by simp [gb.shape] at h) fun _ => ?_
    refine PostE.ite (fun h => absurd h (Nat.not_le_of_lt hi')) fun _ => ?_
    refine PostE.ite (fun h => by simp at h) fun _ => ?_
    refine PostE.ite (fun h => by simp at h) fun _ => ?_
    refine PostE.ite (fun h => absurd (len ▸ h) (Nat.not_le_of_lt hi')) fun _ => ?_
    simp -zeta only [show ((0 : Nat) != 0) = false from rfl, Bool.false_eq_true, ite_false]
    refine PostE.ite (fun h => by simp at h) fun _ => ?_
    have fail : ¬ Sub sup ps[i] qs[i] → ¬ Sub sup (tuple ps) (tuple qs) := by
      intro h h'
      rcases h'.of_tuple D with h1 | ⟨rs, h1, _, h2⟩
      · exact absurd h1 (tuple_ne_any qs)
      · cases h1; exact h (h2 i hi')
    have inv : Sub sup ps[i] qs[i] → ∀ reps' : Nat, e₀ = e₀ ∧ i + 1 ≤ ps.length ∧
        (∀ m (h : m < ps.length), m < i + 1 → Sub sup ps[m] (qs[m]'(len ▸ h))) ∧
        ∃ reps lastx lasty xi yi, ((none : Option Bool), i + 1, i + 1, 0, 0, reps', some ps[i], some qs[i], ps[i], qs[i], false) =
          (none, i + 1, i + 1, 0, 0, reps, lastx, lasty, xi, yi, false) ∧
          ((lastx = none ∧ lasty = none) ∨
            ∃ a b, lastx = some a ∧ lasty = some b ∧ Ground T a ∧ Ground T b ∧ Sub sup a b) := by
      intro hs reps'
      refine ⟨rfl, hi', fun m hm hmi => ?_, reps', _, _, _, _, rfl, .inr ⟨_, _, rfl, rfl, ga, gb, hs⟩⟩
      by_cases hmi' : m = i
      · subst hmi'; exact hs
      · exact done m hm (by omega)
    rcases hl with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, ga', gb', hab⟩
    case' inl =>
      refine PostE.ret ?_
      refine PostE.ite (fun h => by simp at h) fun _ => ?_
      refine PostE.ret ?_
      have same : (false && false) = true → Sub sup ps[i] qs[i] := by simp
    case' inr =>
      refine PostE.bindLift (obviouslyEgal_ground n ga ga') fun xsame hx => ?_
      refine PostE.ite (fun h => by simp at h) fun _ => ?_
      refine PostE.bindLift (obviouslyEgal_ground n gb gb') fun ysame hy => ?_
      have same : (ysame && xsame) = true → Sub sup ps[i] qs[i] := by
        intro h
        rw [Bool.and_eq_true] at h
        have ea : ps[i] = a := hx h.2
        have eb : qs[i] = b := hy h.1
        rw [← ea, ← eb] at hab; exact hab
    all_goals
      refine PostE.get ?_
      refine PostE.ite (fun h1 => PostE.ite (fun h2 => by
        refine PostE.ite (fun _ => ?_) fun h => absurd (by simp) h
        round_done (same (by simp only [Bool.and_eq_true] at h1 h2 ⊢; exact ⟨h2.1.1, h1.1⟩)))
          fun _ => PostE.ite (fun h => by simp at h) fun _ => ?_) fun _ => ?_
    all_goals
      refine PostE.ite (fun h => by
        round_done (same (Decidable.byContradiction fun hn => by
          rw [ite_eq_right hn] at h; exact absurd h (by decide)))) fun _ => ?_
    all_goals
      refine PostE.ite (fun _ => PostE.ret ?_) fun _ => PostE.bindLift (P := fun _ => True) PostC.triv fun sep _ => ?_
    all_goals
      refine PostE.ite (fun _ => PostE.bindLift (R.jlSubtype ga gb) fun r hr => ?_) fun _ =>
        PostE.bind (R.subtype ga gb he) fun r e1 hr => ?_
    all_goals first
      | (obtain ⟨hr, rfl⟩ := hr)
      | skip
    all_goals
      refine PostE.ite (fun h => PostE.pure ⟨rfl, .inl ⟨rfl, fail fun h' => ?_⟩⟩) fun h => ?_
      · have := hr.2 h'; simp [this] at h
      · round_done (hr.1 (by simpa using h))
  · rintro _ _ ⟨rfl, hle, done, reps, lastx, lasty, xi, yi, rfl, hl⟩
    exact ⟨rfl, .inr ⟨rfl, by simp⟩⟩
  · rintro ⟨r, i, j, vx, vy, reps, lastx, lasty, xi, yi, fin⟩ _ ⟨rfl, ⟨rfl, hn⟩ | ⟨rfl, hf⟩⟩
    · exact PostE.pure ⟨by simpa using hn, rfl⟩
    refine PostE.ite (fun _ => PostE.bind PostE.budget (P := fun _ _ => False) fun _ _ h => h.elim) fun h => ?_
    have hf := hf (by simpa using h)
    refine PostE.ite (fun h => by simp [show vy = 0 from hf.1] at h) fun _ => ?_
    exact PostE.pure ⟨by simpa using hf.2, rfl⟩

theorem subtype_step {x y : Val} {e : StEnv} {param : ParamPos} (gx : Ground T x) (gy : Ground T y)
    (he : Plain e) :
    PostE e (subtype (n + 1) T x y param) fun r e' => (r = true ↔ Sub sup x y) ∧ e' = e := by
  unfold subtype
  refine PostE.bind (resolve_plain he n x) ?_
  rintro x _ ⟨rfl, rfl⟩
  refine PostE.bind (resolve_plain he n y) ?_
  rintro y _ ⟨rfl, rfl⟩
  refine PostE.ite (fun h => by simp [gx.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gy.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gx.shape] at h) fun _ => ?_
  split
  · cases gy
  refine PostE.ite (fun h => by simp [gx.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gy.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => PostE.pure ⟨?_, rfl⟩) fun hy => ?_
  · have : y = anyType := (gy.beq_iff _).1 (by simpa [gx.closed] using h)
    simp [this, Sub.any]
  have hy : y ≠ anyType := fun h => hy (by rw [h, gx.closed]; rfl)
  refine PostE.ite (fun h => PostE.pure ⟨?_, rfl⟩) fun hx => ?_
  · have : x = .bottom := (gx.beq_iff _).1 (by simpa [gy.closed] using h)
    simp [this, Sub.bot]
  have hx : x ≠ .bottom := fun h => hx (by rw [h, gy.closed]; rfl)
  refine PostE.ite (fun h => ?_) fun _ => ?_
  · simp [gx.shape, gy.shape, (gx.beq_iff _).2, (gy.beq_iff _).2, bne] at h
  refine PostE.ite (fun h => by simp [gx.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gx.shape, Val.isSomeType] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gy.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gx.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gy.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gy.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gy.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gx.shape] at h) fun _ => ?_
  refine PostE.ite (fun h => by simp [gy.shape] at h) fun _ => ?_
  refine PostE.ite (fun hd => ?_) fun hd => ?_
  · obtain ⟨dx, dy⟩ := Bool.and_eq_true_iff.1 hd
    refine PostE.ite (fun h => PostE.pure ⟨?_, rfl⟩) fun _ => ?_
    · simp [(gx.beq_iff _).1 h, Sub.refl]
    refine PostE.ite (fun h => absurd ((gy.beq_iff _).1 h) hy) fun _ => ?_
    refine PostE.bind (PostE.forRange _ _ _
      (fun _ s e => s.2 = false ∧ Ground T s.1 ∧ s.1.isDatatype = true ∧ (Sub sup x y ↔ Sub sup s.1 y) ∧ e = _)
      (fun s e => Ground T s.1 ∧ s.1.isDatatype = true ∧ (Sub sup x y ↔ Sub sup s.1 y) ∧ e = _ ∧
        (s.2 = true → s.1 = anyType ∨ s.1.name? = y.name?))
      ⟨rfl, gx, dx, .rfl, rfl⟩ ?_ fun s e h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by simp [h.1]⟩) ?_
    · rintro i _ ⟨u, f⟩ e ⟨hf, gu, du, hu, rfl⟩
      cases hf
      refine PostE.ite (fun h => PostE.pure ⟨gu, du, hu, rfl, fun _ => ?_⟩) fun h => ?_
      · rcases Bool.or_eq_true_iff.1 h with h | h
        · exact .inl ((gu.beq_iff _).1 h)
        · exact .inr (by simpa using h)
      have hn : u.name? ≠ y.name? := fun hn => h (by simp [hn])
      refine PostE.bindLift (D.super n n u gu) ?_
      rintro _ rfl
      exact PostE.pure ⟨rfl, D.ground _ gu, D.data _ du, hu.trans (Sub.step_iff du hy hn), rfl⟩
    rintro ⟨u, f⟩ e ⟨gu, du, hu, rfl, hn⟩
    refine PostE.ite (fun _ => PostE.bind PostE.budget (P := fun _ _ => False) fun _ _ h => h.elim) fun hf => ?_
    have hn := hn (by simpa using hf)
    refine PostE.ite (fun h => PostE.pure ⟨⟨fun h => Bool.noConfusion h, fun h' => ?_⟩, rfl⟩) fun ha => ?_
    · rw [hu, (gu.beq_iff _).1 h] at h'
      exact absurd (h'.of_any D) hy
    have hn := hn.resolve_left fun h => ha ((gu.beq_iff _).2 h)
    rw [hu]
    rcases gu with _ | _ | _ | ⟨na, ps, ara, hp⟩
    iterate 3 exact Bool.noConfusion (show false = true from du)
    rcases gy with _ | _ | _ | ⟨nb, qs, arb, hq⟩
    iterate 3 exact Bool.noConfusion (show false = true from dy)
    have hn : na = nb := Option.some.inj hn
    subst hn
    refine PostE.ite (fun ht => ?_) fun ht => ?_
    · have : na = tupleName := by simpa [Val.isTupleType, Val.name?] using ht
      subst this
      exact R.tup hp hq he
    have ht : na ≠ tupleName := by simpa [Val.isTupleType, Val.name?] using ht
    have len : ps.length = qs.length := by
      obtain ⟨tn, h1, h2⟩ := ara.resolve_left ht
      obtain ⟨tn', h1', h2'⟩ := arb.resolve_left ht
      cases h1.symm.trans h1'
      exact h2.trans h2'.symm
    have key : Sub sup (.datatype na ps) (.datatype na qs) ↔ ps = qs :=
      ⟨Sub.same_name D (.data _ _ ara hp) ht, fun h => h ▸ .refl _⟩
    rw [key]
    refine PostE.modify ?_
    refine PostE.bind (PostE.forRange _ _ _
      (fun i r e' => r = true ∧ e' = _ ∧ ∀ m (h : m < ps.length), m < i → ps[m] = qs[m]'(len ▸ h))
      (fun r e' => (r = true ↔ ps = qs) ∧ e' = { e with invdepth := e.invdepth + 1 }) ⟨rfl, rfl, by omega⟩ ?_ ?_) ?_
    · rintro i hi _ _ ⟨rfl, rfl, done⟩
      have hi : i < ps.length := hi
      have hA : (Val.datatype na ps).params[i]! = ps[i] := getElem!_pos ps i hi
      have hB : (Val.datatype na qs).params[i]! = qs[i] := getElem!_pos qs i (len ▸ hi)
      have ga := hp _ (List.getElem_mem hi)
      have gb := hq _ (List.getElem_mem (len ▸ hi))
      have next : ps[i] = qs[i] → ∀ m (h : m < ps.length), m < i + 1 → ps[m] = qs[m]'(len ▸ h) := by
        intro hs m hm hmi
        by_cases hmi' : m = i
        · subst hmi'; exact hs
        · exact done m hm (by omega)
      rw [hA, hB]
      refine PostE.ite (fun _ => ?_) fun h => ?_
      · refine PostE.bind (R.equal ga gb ⟨he.vars, he.typevars, he.offset⟩) ?_
        rintro r _ ⟨hr, rfl⟩
        refine PostE.ite (fun h => PostE.pure ⟨⟨fun h => Bool.noConfusion h, fun h' => ?_⟩, rfl⟩) fun h => ?_
        · subst h'; simp [hr.2 rfl] at h
        · exact PostE.pure ⟨rfl, rfl, next (hr.1 (by simpa using h))⟩
      · exact PostE.pure ⟨rfl, rfl, next ((ga.beq_iff _).1 (by simpa [bne] using h))⟩
    · rintro _ _ ⟨rfl, rfl, done⟩
      exact ⟨by simpa using List.ext_getElem len fun m h _ => done m h h, rfl⟩
    · rintro r _ ⟨hr, rfl⟩
      exact PostE.modify (PostE.pure ⟨hr, rfl⟩)
  · have key : Sub sup x y ↔ x = y := by
      refine ⟨fun h => ?_, fun h => h ▸ .refl _⟩
      cases dx : x.isDatatype with
      | true => exact absurd (by simp [dx, h.data D dx]) hd
      | false => exact ((h.of_value dx hx).resolve_right hy).symm
    rw [key]
    refine PostE.ite (fun h => PostE.pure ⟨?_, rfl⟩) fun _ => ?_
    · refine ⟨fun h => absurd ((gx.beq_iff _).1 h) hx, ?_⟩
      rintro rfl
      cases gx <;> first
        | exact absurd rfl hx
        | exact absurd rfl hd
        | exact absurd (show false = true from h) (by decide)
    cases gx <;> cases gy <;> first
      | exact PostE.lift (egal_iff n (by constructor <;> assumption) (by constructor <;> assumption))
      | (refine PostE.get (PostE.pure ⟨?_, rfl⟩)
         simp [he.offset])
end

theorem right (D : Declared T sup) : ∀ n, Right T sup n
  | 0 => right_zero
  | n + 1 =>
    have R := right D n
    { subtype := subtype_step D R
      exists_ := exists_step R
      forallExists := forall_step R
      jlSubtypeEnv := jlSubtypeEnv_step D R
      jlSubtype := fun gx gy => by unfold C.jlSubtype; exact R.jlSubtypeEnv gx gy
      tail := tail_step D R
      tup := tup_step D R
      equal := equal_step D R
      local_ := fun gx gy _ => local_step R gx gy }

end JuliaLean.Proofs.src.subtype
