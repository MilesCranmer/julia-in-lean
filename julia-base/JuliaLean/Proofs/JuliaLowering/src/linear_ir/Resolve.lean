import JuliaLean.JuliaLowering.src.linear_ir

/-! `renumber_body` turns every label and every SSA value into the number of a statement. -/

namespace JuliaLean.Proofs.JuliaLowering.src.linear_ir

open JuliaLean.JuliaLowering.linear_ir

mutual
/-- Labels are in `1:n+1`, SSA values are in `1:n`, and no binding is left. -/
def resolved (n : Nat) : Ex → Bool
  | .mk (.label l) _ => 1 ≤ l && l ≤ n + 1
  | .mk (.ssavalue i) _ => 1 ≤ i && i ≤ n
  | .mk (.bindingid _) _ => false
  | .mk _ cs => resolvedL n cs
def resolvedL (n : Nat) : List Ex → Bool
  | [] => true
  | e :: es => resolved n e && resolvedL n es
end

/-- Every label and SSA value in the code of a lambda is the number of a statement. A label can
also be one past the last statement (`JumpsStayInside`). -/
def NumbersResolve : Prop :=
  ∀ (lam : Lambda) (fuel : Nat) (code : List Ex),
    compileLambda fuel lam = .ok code → resolvedL code.length code = true

/-- What `m` returns, when it returns, has the property `P`. -/
def Post {α : Type} (m : M α) (P : α → Prop) : Prop :=
  ∀ s a s', m s = .ok (a, s') → P a

namespace Post
variable {α β : Type}

theorem pure {a : α} {P : α → Prop} (h : P a) : Post (Pure.pure a : M α) P := by
  intro s b s' hb
  cases hb
  exact h

theorem throw {e : LErr} {P : α → Prop} : Post (MonadExcept.throw e : M α) P := by
  intro s b s' hb
  cases hb

theorem bind {m : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (hm : Post m P)
    (hf : ∀ a, P a → Post (f a) Q) : Post (m >>= f) Q := by
  intro s b s' hb
  change StateT.bind m f s = _ at hb
  unfold StateT.bind at hb
  cases h : m s with
  | error e => simp [h, Bind.bind, Except.bind] at hb
  | ok r =>
    obtain ⟨a, s''⟩ := r
    simp only [h, Bind.bind, Except.bind] at hb
    exact hf a (hm s a s'' h) s'' b s' hb

theorem any (m : M α) : Post m fun _ => True := fun _ _ _ _ => trivial

theorem mono {m : M α} {P Q : α → Prop} (h : Post m P) (hq : ∀ a, P a → Q a) : Post m Q :=
  fun s a s' hs => hq a (h s a s' hs)
end Post

/-- All values of a table are in `1:n`. -/
def ValuesTo (n : Nat) (t : List (Nat × Nat)) : Prop := ∀ p ∈ t, 1 ≤ p.2 ∧ p.2 ≤ n

theorem ValuesTo.mono {m n : Nat} {t : List (Nat × Nat)} (h : ValuesTo m t) (hmn : m ≤ n) :
    ValuesTo n t := fun p hp => ⟨(h p hp).1, Nat.le_trans (h p hp).2 hmn⟩

theorem ValuesTo.cons {n k v : Nat} {t : List (Nat × Nat)} (h : ValuesTo n t) (h1 : 1 ≤ v)
    (h2 : v ≤ n) : ValuesTo n ((k, v) :: t) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨h1, h2⟩
  · exact h p hp

theorem ValuesTo.lookup {n k v : Nat} {t : List (Nat × Nat)} (h : ValuesTo n t)
    (hv : t.lookup k = some v) : 1 ≤ v ∧ v ≤ n := by
  induction t with
  | nil => simp at hv
  | cons a t ih =>
    obtain ⟨k', v'⟩ := a
    rw [List.lookup_cons] at hv
    split at hv
    · cases hv
      exact h _ List.mem_cons_self
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) hv

mutual
theorem renumber_post {n : Nat} {t : Tables} (h1 : ValuesTo n t.ssaRewrites)
    (h2 : ValuesTo (n + 1) t.labelTable) : ∀ e, Post (renumber t e) (resolved n · = true)
  | .mk k cs => by
    unfold renumber
    split
    · split
      · rename_i hl
        exact Post.pure (by simpa [resolved] using h1.lookup hl)
      · exact Post.pure (by simp [resolved, resolvedL])
      · refine Post.bind (Post.any _) fun b _ => ?_
        split
        · exact Post.pure (by simp [resolved, resolvedL])
        · exact Post.throw
    · split
      · rename_i hl
        exact Post.pure (by simpa [resolved] using h2.lookup hl)
      · exact Post.throw
    · exact Post.throw
    · exact Post.throw
    · rename_i he
      cases he
      refine Post.bind (renumberL_post h1 h2 cs) fun cs' h => Post.pure ?_
      unfold resolved
      split <;> simp_all
theorem renumberL_post {n : Nat} {t : Tables} (h1 : ValuesTo n t.ssaRewrites)
    (h2 : ValuesTo (n + 1) t.labelTable) :
    ∀ es, Post (renumberL t es) fun r => r.length = es.length ∧ resolvedL n r = true
  | [] => by unfold renumberL; exact Post.pure ⟨rfl, rfl⟩
  | e :: es => by
    unfold renumberL
    refine Post.bind (renumber_post h1 h2 e) fun e' he => ?_
    refine Post.bind (renumberL_post h1 h2 es) fun es' hes => Post.pure ?_
    simp [resolvedL, he, hes]
end

theorem dropLabels_post : ∀ (input : List Ex) (n : Nat) (ssa labels : List (Nat × Nat)),
    ValuesTo n ssa → ValuesTo (n + 1) labels → Post (dropLabels input n ssa labels) fun r =>
      ValuesTo (n + r.1.length) r.2.1 ∧ ValuesTo (n + r.1.length + 1) r.2.2
  | [], n, ssa, labels, h1, h2 => by unfold dropLabels; exact Post.pure ⟨h1, h2⟩
  | ex :: input, n, ssa, labels, h1, h2 => by
    have ih := dropLabels_post input
    have keep : ∀ (e : Ex) (ssa' : List (Nat × Nat)), ValuesTo (n + 1) ssa' →
        Post (do let (code, r) ← dropLabels input (n + 1) ssa' labels; return (e :: code, r))
          fun r => ValuesTo (n + r.1.length) r.2.1 ∧ ValuesTo (n + r.1.length + 1) r.2.2 := by
      intro e ssa' h
      refine Post.bind (ih (n + 1) ssa' labels h (h2.mono (by omega))) fun r hr => Post.pure ?_
      have e1 : n + (e :: r.1).length = n + 1 + r.1.length := by simp only [List.length_cons]; omega
      simpa only [e1] using hr
    unfold dropLabels
    dsimp only
    split
    · refine Post.bind (Post.any _) fun b _ => ?_
      split
      · split
        · exact Post.bind Post.throw fun _ (h : False) => h.elim
        · refine Post.bind (Post.any _) fun c _ => ?_
          split
          · split
            · rename_i hl
              exact ih n _ _ (h1.cons (h1.lookup hl).1 (h1.lookup hl).2) h2
            · exact Post.throw
          · exact keep _ _ ((h1.mono (by omega)).cons (by omega) (by omega))
      · exact keep _ _ (h1.mono (by omega))
    · exact ih n _ _ h1 (h2.cons (by omega) (by omega))
    · exact ih n _ _ h1 h2
    · exact keep _ _ (h1.mono (by omega))

theorem numbersResolve : NumbersResolve := by
  intro lam fuel code h
  have key : Post (do
      let (code, slots) ← compileLambdaBody fuel lam
      renumberBody code slots : M (List Ex)) fun code => resolvedL code.length code = true := by
    refine Post.bind (Post.any _) fun r _ => ?_
    unfold renumberBody
    refine Post.bind (dropLabels_post _ 0 [] [] (by intro p hp; cases hp) (by intro p hp; cases hp))
      fun r hr => ?_
    refine Post.mono (renumberL_post (n := r.1.length) (by simpa using hr.1) (by simpa using hr.2) _)
      fun c hc => ?_
    rw [hc.1]; exact hc.2
  unfold compileLambda at h
  cases hr : (do
      let (code, slots) ← compileLambdaBody fuel lam
      renumberBody code slots : M (List Ex)).run {} with
  | error e => rw [hr] at h; cases h
  | ok r =>
    rw [hr] at h
    cases h
    exact key _ _ _ hr

end JuliaLean.Proofs.JuliaLowering.src.linear_ir
