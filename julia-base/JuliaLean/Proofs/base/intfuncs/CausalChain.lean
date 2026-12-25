namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

def BatchCausalChain {A : Type} (condition : List A → A → Prop)
    (prior : List A) : List A → Prop
  | [] => True
  | event :: rest => condition prior event ∧
      BatchCausalChain condition (prior ++ [event]) rest

theorem batchCausal_append_one {A : Type}
    (condition : List A → A → Prop) (prior trace : List A) (event : A) :
    BatchCausalChain condition prior trace →
    condition (prior ++ trace) event →
    BatchCausalChain condition prior (trace ++ [event]) := by
  induction trace generalizing prior with
  | nil => intro h he; simpa [BatchCausalChain] using he
  | cons first rest ih =>
      intro h he
      refine ⟨h.1, ih (prior ++ [first]) h.2 ?_⟩
      simpa [List.append_assoc] using he

private theorem batchCausal_split {A : Type}
    (condition : List A → A → Prop) (prior before : List A)
    (event : A) (after : List A) :
    BatchCausalChain condition prior (before ++ event :: after) →
      condition (prior ++ before) event := by
  induction before generalizing prior with
  | nil => intro h; simpa using h.1
  | cons first rest ih =>
      intro h
      simpa [List.append_assoc] using ih (prior ++ [first]) h.2

theorem batchCausal_sound {A : Type}
    (condition : List A → A → Prop) (trace : List A)
    (h : BatchCausalChain condition [] trace) :
    ∀ before event after, trace = before ++ event :: after → condition before event := by
  intro before event after heq
  subst trace
  simpa using batchCausal_split condition [] before event after h

end JuliaLean.Proofs.base.intfuncs.Models2Group16
