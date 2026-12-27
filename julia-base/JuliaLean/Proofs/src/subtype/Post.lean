import JuliaLean.src.subtype_c

/-!
Partial-correctness rules for the two monads of the subtyping model.

`PostC m P` says that every answer of `m` satisfies `P`. A run that ends in an error, such as an
exhausted recursion budget, gives no answer, so it satisfies every `PostC`. `PostS` is the same for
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

/-- An environment without type variables. -/
def NoVars (e : StEnv) : Prop := e.vars = #[] ∧ e.typevars = []

def PostS {α : Type} (m : STM α) (P : α → Prop) : Prop :=
  ∀ e, NoVars e → PostC (m e) fun p => NoVars p.2 ∧ P p.1

namespace PostS
variable {α β σ : Type}

theorem pure {a : α} {P : α → Prop} (h : P a) : PostS (pure a) P :=
  fun _ he => PostC.pure ⟨he, h⟩

theorem lift {m : CM α} {P : α → Prop} (h : PostC m P) : PostS (liftM m) P := by
  intro e he
  change PostC (m >>= fun a => Pure.pure (a, e)) _
  exact PostC.bind h fun a ha => PostC.pure (P := fun p : α × StEnv => NoVars p.2 ∧ P p.1) ⟨he, ha⟩

theorem error {e : String} {P : α → Prop} : PostS (throw e : STM α) P := by
  intro e _ s r s' h
  cases h

theorem budget {P : α → Prop} : PostS (liftM (outOfBudget : CM α)) P := lift PostC.budget

theorem bind {m : STM α} {f : α → STM β} {P : α → Prop} {Q : β → Prop} (hm : PostS m P)
    (hf : ∀ a, P a → PostS (f a) Q) : PostS (m >>= f) Q :=
  fun e he => PostC.bind (hm e he) fun p hp => hf p.1 hp.2 p.2 hp.1

theorem mono {m : STM α} {P Q : α → Prop} (h : PostS m P) (hpq : ∀ a, P a → Q a) : PostS m Q :=
  fun e he => (h e he).mono fun p hp => ⟨hp.1, hpq p.1 hp.2⟩

theorem get : PostS (MonadState.get : STM StEnv) NoVars := fun _ he => PostC.pure ⟨he, he⟩

theorem modify {f : StEnv → StEnv} {P : Unit → Prop} (hf : ∀ e, NoVars e → NoVars (f e)) (h : P ()) :
    PostS (_root_.modify f : STM Unit) P := fun e he => PostC.pure ⟨hf e he, h⟩

theorem ite {c : Prop} [Decidable c] {a b : STM α} {P : α → Prop} (ha : c → PostS a P)
    (hb : ¬c → PostS b P) : PostS (if c then a else b) P := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem forList (l : List β) (k : Nat) (init : σ) (f : β → σ → STM (ForInStep σ)) (I : Nat → σ → Prop)
    (Q : σ → Prop) (h0 : I k init)
    (step : ∀ i (hi : i < l.length) b, I (k + i) b → PostS (f l[i] b) (StepPost (I (k + i + 1)) Q))
    (last : ∀ b, I (k + l.length) b → Q b) : PostS (forIn l init f) Q := by
  induction l generalizing k init with
  | nil => exact PostS.pure (last init h0)
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (step 0 (by simp) init h0) ?_
    intro r hr
    cases r with
    | done b => exact PostS.pure hr
    | yield b =>
      refine ih (k + 1) b hr ?_ ?_
      · intro i hi b' hb'
        have := step (i + 1) (by simp; omega) b' (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hb')
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      · intro b' hb'
        exact last b' (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb')

theorem forRange (n : Nat) (init : σ) (f : Nat → σ → STM (ForInStep σ)) (I : Nat → σ → Prop)
    (Q : σ → Prop) (h0 : I 0 init)
    (step : ∀ i, i < n → ∀ b, I i b → PostS (f i b) (StepPost (I (i + 1)) Q))
    (last : ∀ b, I n b → Q b) : PostS (forIn [:n] init f) Q := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forList _ 0 init f I Q h0 ?_ ?_
  · intro i hi b hb
    simp [Std.Legacy.Range.size] at hi
    have := step i hi b (by simpa using hb)
    simpa using this
  · intro b hb
    exact last b (by simpa [Std.Legacy.Range.size] using hb)

end PostS

end JuliaLean.Proofs.src.subtype
