import JuliaLean.src.subtype_c

/-!
Partial-correctness rules for the two monads of the subtyping model.

`PostC m P` says that every answer of `m` satisfies `P`. A run that ends in an error, such as an
exhausted recursion budget, gives no answer, so it satisfies every `PostC`. `PostE` is the same for
the environment monad `STM`, started without type variables; it also says that no variable is added.
-/

namespace JuliaLean.Proofs.src.subtype

open JuliaLean.C

/-- The condition after one round of a loop: `I` when it goes on, `Q` when it stops. -/
def StepPost {σ : Type} (I Q : σ → Prop) : ForInStep σ → Prop
  | .yield b => I b
  | .done b => Q b

def PostC {α : Type} (m : CM α) (P : α → Prop) : Prop :=
  ∀ (s : Nat) (r : α) (s' : Nat), m s = .ok (r, s') → P r

namespace PostC
variable {α β σ : Type}

theorem pure {a : α} {P : α → Prop} (h : P a) : PostC (pure a) P := by
  intro s r s' e
  cases e
  exact h

theorem error {e : String} {P : α → Prop} : PostC (throw e : CM α) P := by
  intro s r s' h
  cases h

theorem budget {P : α → Prop} : PostC (outOfBudget : CM α) P := error

theorem bind {m : CM α} {f : α → CM β} {P : α → Prop} {Q : β → Prop} (hm : PostC m P)
    (hf : ∀ a, P a → PostC (f a) Q) : PostC (m >>= f) Q := by
  intro s r s' h
  cases hms : m s with
  | error e => simp [Bind.bind, StateT.bind, hms, Except.bind] at h
  | ok p =>
    simp [Bind.bind, StateT.bind, hms, Except.bind] at h
    exact hf p.1 (hm s p.1 p.2 hms) p.2 r s' h

theorem mono {m : CM α} {P Q : α → Prop} (h : PostC m P) (hpq : ∀ a, P a → Q a) : PostC m Q :=
  fun s r s' e => hpq r (h s r s' e)

theorem triv {m : CM α} : PostC m fun _ => True := fun _ _ _ _ => trivial

theorem ite {c : Prop} [Decidable c] {a b : CM α} {P : α → Prop} (ha : c → PostC a P)
    (hb : ¬c → PostC b P) : PostC (if c then a else b) P := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

/-- A loop over a list with an invariant that may depend on the number of rounds done. -/
theorem forList (l : List β) (k : Nat) (init : σ) (f : β → σ → CM (ForInStep σ)) (I : Nat → σ → Prop)
    (Q : σ → Prop) (h0 : I k init)
    (step : ∀ i (hi : i < l.length) b, I (k + i) b → PostC (f l[i] b) (StepPost (I (k + i + 1)) Q))
    (last : ∀ b, I (k + l.length) b → Q b) : PostC (forIn l init f) Q := by
  induction l generalizing k init with
  | nil => exact PostC.pure (last init h0)
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (step 0 (by simp) init h0) ?_
    intro r hr
    cases r with
    | done b => exact PostC.pure hr
    | yield b =>
      refine ih (k + 1) b hr ?_ ?_
      · intro i hi b' hb'
        have := step (i + 1) (by simp; omega) b' (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hb')
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      · intro b' hb'
        exact last b' (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb')

/-- A loop `for i in [0:n]`. -/
theorem forRange (n : Nat) (init : σ) (f : Nat → σ → CM (ForInStep σ)) (I : Nat → σ → Prop)
    (Q : σ → Prop) (h0 : I 0 init)
    (step : ∀ i, i < n → ∀ b, I i b → PostC (f i b) (StepPost (I (i + 1)) Q))
    (last : ∀ b, I n b → Q b) : PostC (forIn [:n] init f) Q := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forList _ 0 init f I Q h0 ?_ ?_
  · intro i hi b hb
    simp [Std.Legacy.Range.size] at hi
    have := step i hi b (by simpa using hb)
    simpa using this
  · intro b hb
    exact last b (by simpa [Std.Legacy.Range.size] using hb)

end PostC

/-- If `m` answers from the environment `e`, its answer and the new environment satisfy `P`. -/
def PostE {α : Type} (e : StEnv) (m : STM α) (P : α → StEnv → Prop) : Prop :=
  PostC (m e) fun p => P p.1 p.2

def StepE {σ : Type} (I Q : σ → StEnv → Prop) : ForInStep σ → StEnv → Prop
  | .yield b, e => I b e
  | .done b, e => Q b e

namespace PostE
variable {α β σ : Type} {e : StEnv}

theorem pure {a : α} {P : α → StEnv → Prop} (h : P a e) : PostE e (pure a) P := PostC.pure h

theorem lift {m : CM α} {P : α → Prop} (h : PostC m P) :
    PostE e (liftM m) fun a e' => P a ∧ e' = e := by
  change PostC (m >>= fun a => Pure.pure (a, e)) _
  exact PostC.bind h fun a ha => PostC.pure (P := fun p : α × StEnv => P p.1 ∧ p.2 = e) ⟨ha, rfl⟩

theorem error {s : String} {P : α → StEnv → Prop} : PostE e (throw s : STM α) P := by
  intro s r s' h
  cases h

theorem budget {P : α → StEnv → Prop} : PostE e (liftM (outOfBudget : CM α)) P :=
  PostC.mono (lift (P := fun _ => False) PostC.budget) fun _ h => h.1.elim

theorem bind {m : STM α} {f : α → STM β} {P : α → StEnv → Prop} {Q : β → StEnv → Prop}
    (hm : PostE e m P) (hf : ∀ a e', P a e' → PostE e' (f a) Q) : PostE e (m >>= f) Q :=
  PostC.bind hm fun p hp => hf p.1 p.2 hp

theorem bindLift {m : CM α} {f : α → STM β} {P : α → Prop} {Q : β → StEnv → Prop}
    (hm : PostC m P) (hf : ∀ a, P a → PostE e (f a) Q) : PostE e (liftM m >>= f) Q :=
  bind (lift hm) fun a _ h => h.2 ▸ hf a h.1

theorem ret {a : α} {f : α → STM β} {Q : β → StEnv → Prop} (h : PostE e (f a) Q) :
    PostE e (Pure.pure a >>= f) Q := h

theorem get {f : StEnv → STM β} {Q : β → StEnv → Prop} (h : PostE e (f e) Q) :
    PostE e (MonadState.get >>= f) Q := h

theorem modify {g : StEnv → StEnv} {f : Unit → STM β} {Q : β → StEnv → Prop}
    (h : PostE (g e) (f ()) Q) : PostE e (_root_.modify g >>= f) Q := h

theorem mono {m : STM α} {P Q : α → StEnv → Prop} (h : PostE e m P) (hpq : ∀ a e, P a e → Q a e) :
    PostE e m Q := PostC.mono h fun p hp => hpq p.1 p.2 hp

theorem ite {c : Prop} [Decidable c] {a b : STM α} {P : α → StEnv → Prop} (ha : c → PostE e a P)
    (hb : ¬c → PostE e b P) : PostE e (if c then a else b) P := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem forList (l : List β) (k : Nat) (init : σ) (f : β → σ → STM (ForInStep σ))
    (I : Nat → σ → StEnv → Prop) (Q : σ → StEnv → Prop) (h0 : I k init e)
    (step : ∀ i (hi : i < l.length) b e, I (k + i) b e →
      PostE e (f l[i] b) (StepE (I (k + i + 1)) Q))
    (last : ∀ b e, I (k + l.length) b e → Q b e) : PostE e (forIn l init f) Q := by
  induction l generalizing k init e with
  | nil => exact pure (last init e h0)
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (step 0 (by simp) init e h0) ?_
    intro r e' hr
    cases r with
    | done b => exact pure hr
    | yield b =>
      refine ih (k + 1) b hr ?_ ?_
      · intro i hi b' e' hb'
        have := step (i + 1) (by simp; omega) b' e' (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hb')
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      · intro b' e' hb'
        exact last b' e' (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb')

/-- A loop `for i in [0:n]`. -/
theorem forRange (n : Nat) (init : σ) (f : Nat → σ → STM (ForInStep σ)) (I : Nat → σ → StEnv → Prop)
    (Q : σ → StEnv → Prop) (h0 : I 0 init e)
    (step : ∀ i, i < n → ∀ b e, I i b e → PostE e (f i b) (StepE (I (i + 1)) Q))
    (last : ∀ b e, I n b e → Q b e) : PostE e (forIn [:n] init f) Q := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forList _ 0 init f I Q h0 ?_ ?_
  · intro i hi b e hb
    simp [Std.Legacy.Range.size] at hi
    have := step i hi b e (by simpa using hb)
    simpa using this
  · intro b e hb
    exact last b e (by simpa [Std.Legacy.Range.size] using hb)

end PostE

end JuliaLean.Proofs.src.subtype
