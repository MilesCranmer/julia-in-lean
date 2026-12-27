import JuliaLean.Proofs.src.subtype.Order

/-!
On ground types, `obvious_subtype` never gives a wrong quick answer.
-/

set_option maxHeartbeats 4000000

namespace JuliaLean.Proofs.src.subtype

open JuliaLean.C

variable {T : Types} {sup : Val → Val}

theorem Ground.closedList {ps : List Val} (h : ∀ p ∈ ps, hasFreeTypevars p [] = false) :
    hasFreeTypevarsList ps [] = false := by
  induction ps with
  | nil => simp [hasFreeTypevarsList]
  | cons p ps ih => simp [hasFreeTypevarsList, h p (by simp), ih fun p hp => h p (by simp [hp])]

theorem Ground.closed {x : Val} (h : Ground T x) : x.hasFreeTypevars = false := by
  unfold Val.hasFreeTypevars
  induction h with
  | data n ps _ _ ih => simp [hasFreeTypevars, closedList ih]
  | _ => simp [hasFreeTypevars]

theorem Ground.dtClosed {n : String} {ps : List Val} (h : ∀ p ∈ ps, Ground T p) :
    (Val.datatype n ps).dtHasFreeTypevars = false :=
  closedList fun p hp => (h p hp).closed

theorem Ground.shape {x : Val} (h : Ground T x) :
    x.isUnionall = false ∧ x.isTypevar = false ∧ x.isVararg = false ∧ x.isUnion = false ∧
      x.isIntersect = false ∧ x.isTypeeq = false ∧ x.isTypeegal = false ∧ x.unwrapUnionall = x ∧
      x.varargKind = .none ∧ x.isTypeapp = false := by
  cases h <;> simp [Val.isUnionall, Val.isTypevar, Val.isVararg, Val.isUnion, Val.isIntersect,
    Val.isTypeeq, Val.isTypeegal, Val.unwrapUnionall, Val.varargKind, Val.isTypeapp]

theorem Ground.normalize {x : Val} (h : Ground T x) (n : Nat) :
    PostC (normalizeTypeofbottomTypealias n x) (· = x) := by
  unfold normalizeTypeofbottomTypealias isTypeofbottomTypealias
  by_cases hx : (x == typeofbottomType) = true
  · have := (h.beq_iff _).1 hx
    simp only [hx, ite_true, pure_bind]
    exact PostC.pure this.symm
  · simp only [hx, h.shape, Bool.false_eq_true, ite_false, pure_bind]
    exact PostC.pure rfl

theorem allM_post {l : List (Val × Val)} {f : Val × Val → CM Bool} {R : Val × Val → Prop}
    (h : ∀ p ∈ l, PostC (f p) fun r => r = true → R p) :
    PostC (l.allM f) fun r => r = true → ∀ p ∈ l, R p := by
  induction l with
  | nil => exact PostC.pure (by simp)
  | cons p l ih =>
    refine PostC.bind (h p (by simp)) fun r hr => ?_
    cases r with
    | false => exact PostC.pure (by simp)
    | true =>
      refine (ih fun q hq => h q (by simp [hq])).mono fun r h' hr' q hq => ?_
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hr rfl
      · exact h' hr' q hq

theorem eq_of_zip {ps qs : List Val} (len : ps.length = qs.length)
    (h : ∀ p ∈ ps.zip qs, p.1 = p.2) : ps = qs := by
  refine List.ext_getElem len fun i hi hj => ?_
  have := h (ps[i], qs[i]) (by
    rw [← List.getElem_zip (h := by simp; omega)]
    exact List.getElem_mem _)
  exact this

theorem Ground.params {n : String} {ps : List Val} (h : Ground T (.datatype n ps)) :
    ∀ p ∈ ps, Ground T p := by
  cases h with | data _ _ _ h => exact h

/-- `jl_egal` holds only for identical ground types. -/
theorem egal_ground (n : Nat) : ∀ {a b : Val}, Ground T a → Ground T b →
    PostC (egal n T a b) fun r => r = true → a = b := by
  induction n with
  | zero => intros; unfold egal; exact PostC.budget
  | succ n ih =>
    intro a b ha hb
    unfold egal
    refine PostC.ite (fun h => PostC.pure fun _ => ha.beq_eq _ h) fun _h => ?_
    refine PostC.ite (fun _ => PostC.pure (by simp)) fun _h => ?_
    cases ha <;> cases hb <;> dsimp only <;> first | exact PostC.pure (by simp) | skip
    clear _h
    rename_i na ps _ hp nb qs _ hq
    refine PostC.ite (fun h => PostC.pure (by simp)) fun hn => ?_
    have hn : na = nb := by simpa using hn
    have rest : PostC (if ps.length != qs.length then pure false else
        (ps.zip qs).allM fun (x, y) => egal n T x y)
        fun r => r = true → Val.datatype na ps = Val.datatype nb qs := by
      refine PostC.ite (c := (ps.length != qs.length) = true) (fun h => PostC.pure (by simp)) fun hl => ?_
      refine PostC.mono (allM_post (R := fun p => p.1 = p.2) fun p hm => ?_) fun r hr h => ?_
      · have := List.of_mem_zip (a := p.1) (b := p.2) hm
        exact ih (hp _ this.1) (hq _ this.2)
      · rw [hn, eq_of_zip (by simpa using hl) (hr h)]
    refine PostC.bind PostC.triv fun c _ => ?_
    refine PostC.bind PostC.triv fun c' _ => ?_
    exact PostC.ite (fun _ => PostC.pure (by simp)) fun _ => rest

/-- `obviously_egal` holds only for identical ground types. -/
theorem obviouslyEgal_ground (n : Nat) : ∀ {a b : Val}, Ground T a → Ground T b →
    PostC (obviouslyEgal n T a b) fun r => r = true → a = b := by
  induction n with
  | zero => intros; unfold obviouslyEgal; exact PostC.budget
  | succ n ih =>
    intro a b ha hb
    unfold obviouslyEgal
    refine PostC.ite (fun h => PostC.pure fun _ => ha.beq_eq _ h) fun _h => ?_
    refine PostC.ite (fun _ => PostC.pure (by simp)) fun _h => ?_
    have key := egal_ground n ha hb
    cases ha <;> cases hb <;> dsimp only <;>
      first
        | exact PostC.ite (fun _ => key) fun _ => PostC.pure (by simp)
        | skip
    clear _h key
    rename_i na ps _ hp nb qs _ hq
    refine PostC.ite (fun h => PostC.pure (by simp)) fun hn => ?_
    refine PostC.bind PostC.triv fun c _ => ?_
    refine PostC.ite (fun _ => PostC.pure (by simp)) fun _ => ?_
    refine PostC.bind PostC.triv fun c _ => ?_
    refine PostC.ite (fun _ => PostC.pure (by simp)) fun _ => ?_
    refine PostC.ite (fun h => PostC.pure (by simp)) fun hl => ?_
    refine (allM_post (R := fun p => p.1 = p.2) fun p hm => ?_).mono fun r hr h => ?_
    · have := List.of_mem_zip (a := p.1) (b := p.2) hm
      exact ih (hp _ this.1) (hq _ this.2)
    · rw [show na = nb by simpa using hn, eq_of_zip (by simpa using hl) (hr h)]

theorem getD_ground {ps : List Val} (h : ∀ p ∈ ps, Ground T p) (i : Nat) :
    (ps[i]!).varargKind = .none ∧ (ps[i]!).isTypevar = false ∧ (ps[i]!).hasFreeTypevars = false := by
  by_cases hi : i < ps.length
  · rw [getElem!_pos ps i hi]
    have g := h _ (List.getElem_mem hi)
    exact ⟨g.shape.2.2.2.2.2.2.2.2.1, g.shape.2.1, g.closed⟩
  · rw [getElem!_neg ps i hi]
    simp [default, instInhabitedVal.default, Val.varargKind, Val.isTypevar, Val.hasFreeTypevars, hasFreeTypevars, hasFreeTypevarsList]

/-- One step up from a type whose name differs from the target's. -/
theorem Sub.step_iff {x y : Val} (hd : x.isDatatype = true) (hy : y ≠ anyType)
    (hn : x.name? ≠ y.name?) : Sub sup x y ↔ Sub sup (sup x) y := by
  refine ⟨fun h => ?_, .up _ _ hd⟩
  cases h with
  | bot => cases hd
  | any => exact absurd rfl hy
  | refl => exact absurd rfl hn
  | tup => exact absurd rfl hn
  | up _ _ _ h => exact h

/-- What the walk up the supertypes of `x`, until the type name of `y`, ends with. -/
def Climbed (T : Types) (sup : Val → Val) (x y : Val) (s : Option (Option Bool) × Val × Bool) : Prop :=
  (s.1 = none ∧ Ground T s.2.1 ∧ (Sub sup x y ↔ Sub sup s.2.1 y)) ∨
    (s.1 = some (some false) ∧ ¬ Sub sup x y)

theorem obvious_climb (D : Declared T sup) (n : Nat) {x y : Val} (gx : Ground T x)
    (hd : x.isDatatype = true) (hy : y ≠ anyType) :
    PostC (forIn [:n] ((none : Option (Option Bool)), x, false) fun _ __s =>
        if (__s.snd.fst.name? == y.name?) = true then
          pure (ForInStep.done (none, __s.snd.fst, true))
        else do
          let temp ← superOf n T (subOps n T) __s.snd.fst
          if (temp == anyType) = true then
            pure (ForInStep.done (some (some false), temp, __s.snd.snd))
          else pure (ForInStep.yield (none, temp, __s.snd.snd))) (Climbed T sup x y) := by
  refine PostC.forRange _ _ _ (fun _ s => s.1 = none ∧ Ground T s.2.1 ∧ s.2.1.isDatatype = true ∧
    (Sub sup x y ↔ Sub sup s.2.1 y)) _ ⟨rfl, gx, hd, .rfl⟩ ?_ fun b h => .inl ⟨h.1, h.2.1, h.2.2.2⟩
  rintro i hi ⟨r, u, f⟩ ⟨hr, gu, du, hu⟩
  cases hr
  refine PostC.ite (fun h => PostC.pure (.inl ⟨rfl, gu, hu⟩)) fun h => ?_
  refine PostC.bind (D.super n n u gu) ?_
  rintro _ rfl
  have hs := hu.trans (Sub.step_iff du hy (by simpa using h))
  refine PostC.ite (fun h => PostC.pure (.inr ⟨rfl, fun hxy => ?_⟩)) fun h =>
    PostC.pure ⟨rfl, D.ground _ gu, D.data _ du, hs⟩
  rw [hs, ((D.ground _ gu).beq_iff _).1 h] at hxy
  exact hy (hxy.of_any D)

theorem typename_post (T : Types) (name : String) :
    PostC (T.typename name) fun tn => T.names.find? name = some tn := by
  unfold Types.typename
  split
  · exact PostC.pure ‹_›
  · exact PostC.error

/-- A `UnionAll` on the left is never obviously below a ground type other than `Any`. -/
theorem obvious_wrapper {w y : Val} (hw : w.isUnionall = true) (gy : Ground T y) (hy : y ≠ anyType)
    (n : Nat) : PostC (obviousSubtype n T w y) fun r => r ≠ some true := by
  cases n with
  | zero => unfold obviousSubtype; exact PostC.budget
  | succ n =>
    unfold obviousSubtype
    refine PostC.ite (fun h => ?_) fun _ => ?_
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · cases w <;> cases hw
        cases gy <;> cases h
      · exact absurd ((gy.beq_iff _).1 h) hy
    refine PostC.bind (P := fun s => s.1 = some (some false) ∨ s.1 = some none ∨
        (s.1 = none ∧ s.2.2.2 = false))
      (PostC.forRange _ _ _ (fun _ s => s = (none, w, y, false)) _ rfl ?_
        fun b h => by subst h; simp) ?_
    · rintro i hi _ rfl
      refine PostC.ite (fun h => by simp [hw] at h) fun _ => ?_
      refine PostC.ite (fun _ => ?_) fun h => by simp [gy.shape] at h
      refine PostC.bind PostC.triv fun r _ => ?_
      exact PostC.ite (fun _ => PostC.pure (.inl rfl)) fun _ => PostC.pure (.inr (.inl rfl))
    · rintro ⟨r, x', y', f⟩ (h | h | ⟨h, h'⟩)
      · cases h; exact PostC.pure (by simp)
      · cases h; exact PostC.pure (by simp)
      · cases h; cases h'
        exact PostC.bind (P := fun _ => False) PostC.budget fun _ h => h.elim

/-- What the loop over the parameters ends with: a definite "no", or the relation `R` on every
pair unless some pair was not decided. -/
def Compared (R : Val → Val → Prop) (N : Prop) (ps qs : List Val) (k : Nat)
    (s : Option (Option Bool) × Bool) : Prop :=
  (s.1 = some (some false) ∧ N) ∨
    (s.1 = none ∧ (s.2 = false → ∀ i (h : i < ps.length) (h' : i < qs.length), i < k → R ps[i] qs[i]))

theorem Compared.next {R : Val → Val → Prop} {ps qs : List Val} {k : Nat} {u : Bool}
    (h : u = false → ∀ i (h : i < ps.length) (h' : i < qs.length), i < k → R ps[i] qs[i])
    (hk : ∀ (h : k < ps.length) (h' : k < qs.length), R ps[k] qs[k]) :
    u = false → ∀ i (h : i < ps.length) (h' : i < qs.length), i < k + 1 → R ps[i] qs[i] := by
  intro hu i hi hi' hik
  by_cases he : i = k
  · subst he; exact hk hi hi'
  · exact h hu i hi hi' (by omega)

/-- `obvious_subtype` on ground types: every answer it gives is the order `Sub`. -/
theorem obviousSubtype_ground (D : Declared T sup) (n : Nat) : ∀ {x y : Val}, Ground T x → Ground T y →
    PostC (obviousSubtype n T x y) fun r => ∀ b, r = some b → (b = true ↔ Sub sup x y) := by
  induction n with
  | zero => intros; unfold obviousSubtype; exact PostC.budget
  | succ n ih =>
    intro x y gx gy
    unfold obviousSubtype
    have quick : ∀ {x y : Val}, Ground T x → Ground T y → (x == y || y == anyType) = true →
        PostC (pure (some true) : CM (Option Bool)) fun r => ∀ b, r = some b → (b = true ↔ Sub sup x y) := by
      intro x y gx gy h
      refine PostC.pure ?_
      rintro b ⟨⟩
      simp only [true_iff]
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [(gx.beq_iff _).1 h]; exact .refl _
      · rw [(gy.beq_iff _).1 h]; exact .any _
    refine PostC.ite (quick gx gy) fun _ => ?_
    have sx := gx.shape
    have sy := gy.shape
    refine PostC.bind (P := fun s => s = (none, x, y, true) ∨ s = (none, x, y, false))
      (PostC.forRange _ _ _ (fun i s => s = (none, x, y, false)) _ rfl ?_ fun b h => .inr h) ?_
    · rintro i hi _ rfl
      rw [ite_eq_left (show (!x.isUnionall) = true by simp [sx])]
      exact PostC.pure (.inl rfl)
    rintro _ (rfl | rfl)
    rotate_left
    · exact PostC.bind PostC.budget (P := fun _ => False) fun _ h => h.elim
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [sy.2.2.2.2.2.2.2.1]
    refine PostC.bind (gx.normalize n) fun _ h => ?_
    subst h
    refine PostC.bind (gy.normalize n) fun _ h => ?_
    subst h
    refine PostC.ite (quick gx gy) fun hxy => ?_
    refine PostC.ite (fun h => by simp [sx, sy] at h) fun _ => ?_
    refine PostC.ite (fun h => ?_) fun hx => ?_
    · rw [(gx.beq_iff _).1 h]
      exact PostC.pure (by rintro b ⟨⟩; simp [Sub.bot])
    have hx := fun h => hx ((gx.beq_iff _).2 h)
    refine PostC.ite (fun h => ?_) fun hy => ?_
    · rw [(gy.beq_iff _).1 h]
      exact PostC.pure (by rintro b ⟨⟩; simpa using fun h => hx (Sub.to_bot D h))
    refine PostC.ite (fun h => by simp [sx] at h) fun _ => ?_
    have key := egal_ground n gx gy
    have hxy' : _ ≠ _ := fun h => hxy (by rw [(gx.beq_iff _).2 h]; rfl)
    have hy := fun h => hy ((gy.beq_iff _).2 h)
    have hy' : _ ≠ anyType := fun h => hxy (by rw [(gy.beq_iff _).2 h]; simp)
    cases gx with
    | bottom => exact absurd rfl hx
    | long _ | symbol _ =>
      cases gy with
      | bottom => exact absurd rfl hy
      | _ =>
        refine PostC.ite (fun h => by cases h) fun _ => ?_
        refine PostC.ite (fun _ => ?_) fun h => absurd (by rfl) h
        refine PostC.bind key fun r hr => PostC.pure ?_
        rintro b ⟨⟩
        refine ⟨fun h => absurd (hr h) hxy', fun h => ?_⟩
        rcases h.of_value rfl hx with h | h
        · exact absurd h.symm hxy'
        · exact absurd h hy'
    | data na ps ara hp =>
      cases gy with
      | bottom => exact absurd rfl hy
      | long _ | symbol _ =>
        refine PostC.ite (fun h => by cases h) fun _ => ?_
        refine PostC.ite (fun _ => ?_) fun h => absurd (by rfl) h
        refine PostC.bind key fun r hr => PostC.pure ?_
        rintro b ⟨⟩
        refine ⟨fun h => absurd (hr h) hxy', fun h => ?_⟩
        cases h.data D rfl
      | data nb qs arb hq =>
        have gx : Ground T (.datatype na ps) := .data na ps ara hp
        have gy : Ground T (.datatype nb qs) := .data nb qs arb hq
        refine PostC.ite (fun h => by cases h) fun _ => ?_
        refine PostC.ite (fun h => Bool.noConfusion (show false = true from h)) fun _ => ?_
        refine PostC.ite (fun h => by cases h) fun _ => ?_
        refine PostC.ite (fun h => by cases h) fun _ => ?_
        refine PostC.ite (fun h => ?_) fun hxa => ?_
        · rw [(gx.beq_iff _).1 h]
          exact PostC.pure (by rintro b ⟨⟩; simpa using fun h => hy' (Sub.of_any D h))
        have hxa := fun h => hxa ((gx.beq_iff _).2 h)
        refine PostC.ite (fun h => by cases h) fun _ => ?_
        refine PostC.ite (fun _ => ?_) fun h => absurd (by rfl) h
        refine PostC.ite (fun hn => ?_) fun hn => ?_
        · refine PostC.bind (obvious_climb D n gx rfl hy') ?_
          rintro ⟨r, u, f⟩ (⟨hr, gu, hu⟩ | ⟨hr, hn⟩)
          · cases hr
            have last : PostC (do
                let r ← obviousSubtype n T u (.datatype nb qs)
                if (r == some true) = true then pure (some true) else pure none)
                fun r => ∀ b, r = some b → (b = true ↔ Sub sup (.datatype na ps) (.datatype nb qs)) := by
              refine PostC.bind (ih gu gy) fun r hr => ?_
              refine PostC.ite (fun h => PostC.pure ?_) fun h => PostC.pure (by simp)
              rintro b ⟨⟩
              rw [hu]
              exact hr true (by simpa using h)
            exact PostC.ite (fun _ => PostC.bind PostC.triv fun _ _ => last) fun _ => last
          · cases hr
            exact PostC.pure (by rintro b ⟨⟩; simpa using hn)
        · have hn : na = nb := by simpa [Val.name?] using hn
          subst hn
          by_cases ht : na = tupleName
          · subst ht
            have kx : (Val.datatype tupleName ps).params[(Val.datatype tupleName ps).nparams - 1]!.varargKind = .none :=
              (getD_ground hp _).1
            have ky : (Val.datatype tupleName qs).params[(Val.datatype tupleName qs).nparams - 1]!.varargKind = .none :=
              (getD_ground hq _).1
            have hx0 : ∀ {v : VarargKind}, v = .none → ¬ (v != .none) = true := by rintro _ rfl; decide
            refine PostC.ite (fun h => by cases h) fun _ => ?_
            refine PostC.ite (fun _ => ?_) fun h => absurd (by rfl) h
            refine PostC.ite (fun _ => PostC.ite (fun h => absurd h (hx0 kx)) fun _ => ?_) fun _ => ?_
            all_goals refine PostC.ite (fun _ => PostC.ite (fun h => absurd h (hx0 ky)) fun _ => ?_) fun _ => ?_
            all_goals
              have no : (h : Sub sup (tuple ps) (tuple qs)) → ∃ len : ps.length = qs.length,
                  ∀ i (h : i < ps.length), Sub sup ps[i] (qs[i]'(len ▸ h)) := by
                intro h
                rcases h.of_tuple D with h | ⟨rs, h, r⟩
                · exact absurd h hy'
                · cases h; exact r
              try rw [kx]
              try rw [ky]
              refine PostC.ite (fun h => ?_) fun hl => ?_
              · have hl : ps.length ≠ qs.length := by
                  simp [Val.nparams, Val.params, show (VarargKind.none != .none) = false from rfl] at h
                  omega
                refine PostC.ite (fun _ => ?_) fun h => absurd (by rfl) h
                refine PostC.ite (fun _ => PostC.pure ?_) fun h => absurd (by rfl) h
                rintro b ⟨⟩
                simpa [tuple] using fun h => hl (no h).1
              have hl : ps.length = qs.length := by
                simp [Val.nparams, Val.params, show (VarargKind.none != .none) = false from rfl] at hl
                omega
              refine PostC.bind (P := Compared (Sub sup) (¬ Sub sup (tuple ps) (tuple qs)) ps qs qs.length)
                (PostC.forRange _ _ _ (fun i s => s.1 = none ∧ (s.2 = false → ∀ k (h : k < ps.length)
                  (h' : k < qs.length), k < i → Sub sup ps[k] qs[k])) _ ⟨rfl, by simp⟩ ?_ fun b h => .inr h) ?_
              · rintro i hi ⟨r, u⟩ ⟨hr, hu⟩
                cases hr
                have hi : i < qs.length := hi
                have hA : (if i ≥ (Val.datatype tupleName ps).nparams - (if (VarargKind.none == VarargKind.none) = true then 0 else 1)
                    then Val.bottom else (Val.datatype tupleName ps).params[i]!) = ps[i] := by
                  refine (ite_eq_right (show ¬ i ≥ ps.length from by omega)).trans ?_
                  exact getElem!_pos ps i (hl ▸ hi)
                have hB : (Val.datatype tupleName qs).params[i]! = qs[i] := getElem!_pos qs i hi
                have ga := hp _ (List.getElem_mem (hl ▸ hi))
                have gb := hq _ (List.getElem_mem hi)
                refine PostC.ite (fun _ => ?_) fun h => absurd (by rfl) h
                rw [hA, hB]
                refine PostC.bind (ih ga gb) fun r1 h1 => ?_
                rcases r1 with _ | _ | _
                · exact PostC.pure ⟨rfl, by simp⟩
                · refine PostC.pure (.inl ⟨rfl, fun h => ?_⟩)
                  have := (h1 false rfl).2 ((no h).2 i (hl ▸ hi))
                  cases this
                · refine PostC.ite (fun h => absurd h (by simp [gb.closed])) fun _ => ?_
                  exact PostC.pure ⟨rfl, Compared.next hu fun _ _ => (h1 true rfl).1 rfl⟩
              · rintro ⟨r, u⟩ (⟨hr, hn⟩ | ⟨hr, hu⟩)
                · cases hr; exact PostC.pure (by rintro b ⟨⟩; simpa [tuple] using hn)
                · cases hr
                  refine PostC.ite (fun h => ?_) fun _ => ?_
                  · have h : (qs.length : Int) < ps.length := h
                    omega
                  refine PostC.pure ?_
                  cases u with
                  | true => simp
                  | false =>
                    rintro b ⟨⟩
                    simpa [tuple] using Sub.tup _ _ hl fun i h => hu rfl i h (hl ▸ h) (hl ▸ h)
          · have ht' : (Val.datatype na qs).isTupleType = false := by simp [Val.isTupleType, Val.name?, ht]
            refine PostC.ite (fun _ => ?wrap) fun h => ?tail
            case' wrap =>
              refine PostC.bind (typename_post _ _) fun tn htn => ?_
              refine PostC.bind (P := fun r => r = some true → Sub sup (.datatype na ps) (.datatype na qs)) ?_ fun r hr => ?_
              · by_cases hw : tn.wrapper.isUnionall = true
                · exact (obvious_wrapper hw gy hy' n).mono fun r h h' => absurd h' h
                · have hw := D.wrapper na tn htn ht (by simpa using hw)
                  obtain ⟨tn', htn', this⟩ := ara.resolve_left ht
                  cases htn.symm.trans htn'
                  rw [hw] at this ⊢
                  cases ps with
                  | nil => exact (ih gx gy).mono fun r h h' => (h true h').1 rfl
                  | cons => cases this
              refine PostC.ite (fun h => PostC.pure ?_) fun h => ?_
              · rintro b ⟨⟩; simpa using hr (by simpa using h)
              refine PostC.ite (fun h => by simp [ht'] at h) fun _ => ?_
            case' tail => refine PostC.ite (fun h => by simp [ht'] at h) fun _ => ?_
            all_goals
              have key : ps ≠ qs := fun h => hxy' (by rw [h])
              have no : ps ≠ qs → ¬ Sub sup (.datatype na ps) (.datatype na qs) :=
                fun h h' => h (h'.same_name D gx ht)
              refine PostC.ite (fun h => PostC.pure ?_) fun hl => ?_
              · rintro b ⟨⟩; simpa using no key
              have hl : ps.length = qs.length := by simpa [Val.nparams, Val.params] using hl
              refine PostC.bind (P := Compared (· = ·) True ps qs qs.length)
                (PostC.forRange _ _ _ (fun i s => s.1 = none ∧ (s.2 = false → ∀ k (h : k < ps.length)
                  (h' : k < qs.length), k < i → ps[k] = qs[k])) _ ⟨rfl, by simp⟩ ?_ fun b h => .inr h) ?_
              · rintro i hi ⟨r, u⟩ ⟨hr, hu⟩
                cases hr
                have hi : i < qs.length := hi
                have hA : (if i ≥ (Val.datatype na ps).nparams - (if (VarargKind.none == VarargKind.none) = true then 0 else 1)
                    then Val.bottom else (Val.datatype na ps).params[i]!) = ps[i] := by
                  refine (ite_eq_right (show ¬ i ≥ ps.length from by omega)).trans ?_
                  exact getElem!_pos ps i (hl ▸ hi)
                have hB : (Val.datatype na qs).params[i]! = qs[i] := getElem!_pos qs i hi
                have ga := hp _ (List.getElem_mem (hl ▸ hi))
                have gb := hq _ (List.getElem_mem hi)
                refine PostC.ite (fun h => by rw [hB, ht'] at h; simp [gb.shape] at h) fun _ => ?_
                rw [hA, hB]
                refine PostC.bind (obviouslyEgal_ground n ga gb) fun r hr => ?_
                have next := fun h => Compared.next (R := (· = ·)) (k := i) (u := u) (ps := ps) (qs := qs) hu h
                refine PostC.ite (fun h => ?_) fun h =>
                  PostC.pure ⟨rfl, next fun _ _ => hr (by simpa using h)⟩
                refine PostC.bind (ih ga gb) fun r1 h1 => ?_
                rcases r1 with _ | _ | _
                · refine PostC.ite (fun _ => ?_) fun _ => PostC.pure ⟨rfl, by simp⟩
                  refine PostC.bind (ih gb ga) fun r2 h2 => ?_
                  rcases r2 with _ | _ | _
                  · exact PostC.pure ⟨rfl, by simp⟩
                  · exact PostC.pure (.inl ⟨rfl, trivial⟩)
                  · exact PostC.ite (fun h => PostC.pure ⟨rfl, by simp⟩) fun _ => PostC.pure ⟨rfl, by simp⟩
                · exact PostC.pure (.inl ⟨rfl, trivial⟩)
                · refine PostC.ite (fun h => absurd h (by simp [gb.closed])) fun _ => ?_
                  refine PostC.ite (fun _ => ?_) fun h => absurd (by simp [gb.closed]) h
                  refine PostC.bind (ih gb ga) fun r2 h2 => ?_
                  rcases r2 with _ | _ | _
                  · exact PostC.pure ⟨rfl, by simp⟩
                  · exact PostC.pure (.inl ⟨rfl, trivial⟩)
                  · refine PostC.ite (fun h => absurd h (by simp [ga.closed])) fun _ => ?_
                    exact PostC.pure ⟨rfl, next fun _ _ =>
                      Sub.antisymm D ga gb ((h1 true rfl).1 rfl) ((h2 true rfl).1 rfl)⟩
              · rintro ⟨r, u⟩ (⟨hr, _⟩ | ⟨hr, hu⟩)
                · cases hr; exact PostC.pure (by rintro b ⟨⟩; simpa using no key)
                · cases hr
                  refine PostC.ite (fun h => ?_) fun _ => ?_
                  · have h : (qs.length : Int) < ps.length := h
                    omega
                  refine PostC.pure ?_
                  cases u with
                  | true => simp
                  | false => exact absurd (List.ext_getElem hl fun i h h' => hu rfl i h h' h') key

end JuliaLean.Proofs.src.subtype
