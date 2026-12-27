import JuliaLean.src.typemap_c

/-!
What holds for every result of a computation in `CM`. A Julia error or an exhausted recursion budget has
no result.
-/

namespace JuliaLean.Proofs.src.typemap_c

open JuliaLean.C

def Post {α : Type} (x : CM α) (P : α → Prop) : Prop :=
  ∀ s a s', x.run s = .ok (a, s') → P a

variable {α β : Type}

theorem post_true (x : CM α) : Post x fun _ => True := fun _ _ _ _ => trivial

theorem Post.mono {x : CM α} {P Q : α → Prop} (h : Post x P) (i : ∀ a, P a → Q a) : Post x Q :=
  fun s a s' e => i a (h s a s' e)

theorem post_pure {a : α} {P : α → Prop} (h : P a) : Post (pure a) P := by
  intro s b s' e
  simp only [StateT.run_pure] at e
  cases e; exact h

theorem post_error {e : String} {P : α → Prop} : Post (throw e : CM α) P := by
  intro s b s' h
  cases h

theorem post_budget {P : α → Prop} : Post (outOfBudget : CM α) P := post_error

theorem post_bind {x : CM α} {f : α → CM β} {Q : α → Prop} {P : β → Prop} (hx : Post x Q)
    (hf : ∀ a, Q a → Post (f a) P) : Post (x >>= f) P := by
  intro s b s' h
  rw [StateT.run_bind] at h
  cases hr : x.run s with
  | error e => rw [hr] at h; cases h
  | ok r => rw [hr] at h; exact hf r.1 (hx s r.1 r.2 hr) r.2 b s' h

/-- A step whose result is not used in the claim. -/
theorem post_bind' {x : CM α} {f : α → CM β} {P : β → Prop} (hf : ∀ a, Post (f a) P) :
    Post (x >>= f) P :=
  post_bind (post_true x) fun a _ => hf a

theorem post_ite {c : Prop} [Decidable c] {x y : CM α} {P : α → Prop} (hx : c → Post x P)
    (hy : ¬c → Post y P) : Post (if c then x else y) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

def stepState : ForInStep β → β
  | .done b | .yield b => b

theorem post_forIn {l : List α} {f : α → β → CM (ForInStep β)} (I : β → Prop) {init : β}
    (h0 : I init) (step : ∀ a ∈ l, ∀ b, I b → Post (f a b) fun r => I (stepState r)) :
    Post (forIn l init f) I := by
  induction l generalizing init with
  | nil => rw [List.forIn_nil]; exact post_pure h0
  | cons a l ih =>
    rw [List.forIn_cons]
    refine post_bind (step a (.head _) init h0) fun r hr => ?_
    cases r with
    | done b => exact post_pure hr
    | yield b => exact ih hr fun a' m => step a' (.tail _ m)

end JuliaLean.Proofs.src.typemap_c
