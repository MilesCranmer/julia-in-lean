import JuliaLean.JuliaLowering.src.linear_ir.Semantics
import JuliaLean.JuliaLowering.src.linear_ir.Check

/-!
What the last lowering pass promises, stated for lambdas with plain bindings, and the
counterexamples to four of the promises.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.linear_ir

open JuliaLean.JuliaLowering.linear_ir

/-! ### Lambdas that earlier passes can produce -/

mutual
/-- Every node of a tree. -/
def nodes : Ex → List Ex
  | e@(.mk _ cs) => e :: nodesL cs
def nodesL : List Ex → List Ex
  | [] => []
  | e :: es => nodes e ++ nodesL es
end

/-- One node of a plain lambda: variables exist, assignments go to a local or to an argument that
is marked as assigned, and `removable` does not appear (it only wraps reads that may be dropped). -/
def plainNode (lam : Lambda) : Ex → Bool
  | .mk (.bindingid id) _ => lam.params.contains id || lam.locals.contains id ||
      (match lam.bindings[id - 1]? with | some { kind := .global _, .. } => 1 ≤ id | _ => false)
  | .mk .assign (.mk (.bindingid id) _ :: _) => lam.locals.contains id ||
      (match lam.bindings[id - 1]? with | some b => b.isAssigned | _ => false)
  | .mk .newvar [.mk (.bindingid id) _] => lam.locals.contains id
  | .mk .removable _ => false
  | _ => true

/-- A lambda whose locals have no flags, as when the earlier analysis knows nothing about them.
Its tree has no SSA values. The numbers of the arguments come before those of the locals. -/
def plain (lam : Lambda) : Bool :=
  lam.params == List.range' 1 lam.params.length &&
  lam.locals == List.range' (lam.params.length + 1) lam.locals.length &&
  lam.params.length + lam.locals.length ≤ lam.bindings.length &&
  ((lam.bindings.take lam.params.length).all fun b => b.kind == .argument && b.isAlwaysDefined &&
    !b.isSsa && !b.isCaptured) &&
  (((lam.bindings.drop lam.params.length).take lam.locals.length).all fun b => b == {}) &&
  ((lam.bindings.drop (lam.params.length + lam.locals.length)).all fun b =>
    match b with
    | { kind := .global f, isSsa := false, isAlwaysDefined := false, .. } => f != .other
    | _ => false) &&
  (nodes lam.body).all (plainNode lam)

/-- The names of labels and named blocks. The blocks of plain loops have no name. -/
def labelNames (e : Ex) : List Lab :=
  (nodes e).filterMap fun
    | .mk (.symboliclabel l) _ => some l
    | .mk (.symbolicblock l) _ => if l = .loopExit || l = .loopCont then none else some l
    | _ => none

/-- A `break` without a value that can end a block with a value. -/
def valuelessBreak (e : Ex) : Bool :=
  (nodes e).any fun
    | .mk (.brk (.name _)) [] | .mk (.brk .loopExit) [] => true
    | _ => false

/-! ### Statements -/

/-- `code` does what `lam` says: each run of the tree that ends is also the run of the code. -/
def RunsLike (lam : Lambda) (code : List Ex) : Prop :=
  ∀ (args : List V) (oracle : List Bool) (n : Nat), args.length = lam.params.length →
    (runTree n lam args oracle).out ≠ .fuel → (runTree n lam args oracle).out ≠ .stuck →
    ∃ m, runFlat m code args oracle = runTree n lam args oracle

/-- The statement list of a plain lambda has the log, the result and the exception of its tree. -/
def RunsAsWritten : Prop :=
  ∀ (lam : Lambda) (fuel : Nat) (code : List Ex), plain lam = true →
    compileLambda fuel lam = .ok code → RunsLike lam code

/-- The same without a `break` that has no value. -/
def RunsAsWrittenValued : Prop :=
  ∀ (lam : Lambda) (fuel : Nat) (code : List Ex), plain lam = true →
    valuelessBreak lam.body = false → compileLambda fuel lam = .ok code → RunsLike lam code

/-- Every jump goes to a statement. -/
def JumpsStayInside : Prop :=
  ∀ (lam : Lambda) (fuel : Nat) (code : List Ex), plain lam = true →
    compileLambda fuel lam = .ok code → labelsInRange code = true

/-- On each path to a use of an SSA value, the statement of that value runs first. -/
def SsaDefinedBeforeUse : Prop :=
  ∀ (lam : Lambda) (fuel : Nat) (code : List Ex), plain lam = true →
    compileLambda fuel lam = .ok code → ssaDominated code = true

/-- A label is reported as defined twice only when the source defines it twice. -/
def DuplicateLabelsAreReal : Prop :=
  ∀ (lam : Lambda) (fuel : Nat), plain lam = true → (labelNames lam.body).Nodup →
    compileLambda fuel lam ≠ .error .duplicateLabel

/-- Handlers and catch blocks are balanced on all paths, and no jump goes into a `try` or a
`catch` from outside. -/
def HandlersBalanced : Prop :=
  ∀ (lam : Lambda) (fuel : Nat) (code : List Ex), plain lam = true →
    compileLambda fuel lam = .ok code → labelsInRange code = true → balanced code = true

/-! ### Counterexamples -/

private def fnLg : BInfo := { kind := .global .lg }
private def fnCd : BInfo := { kind := .global .cd }
private def fnMt : BInfo := { kind := .global .mt }
private def callOne (f : Nat) (x : Ex) : Ex := .mk .call [bid f, x]
private def int (n : Int) : Ex := leaf (.int n)

/-- `f() = while cd(1); lg(@label b begin; cd(2) && break b; 5; end); end` -/
def staleBreak : Lambda where
  bindings := [fnLg, fnCd]
  params := []
  locals := []
  body := .mk (.symbolicblock .loopExit) [.mk .while_ [callOne 2 (int 1),
    callOne 1 (.mk (.symbolicblock (.name 1)) [.mk .block [
      .mk .and [callOne 2 (int 2), .mk (.brk (.name 1)) []], int 5]])]]

/-- `f() = try; @label h; mt(1); @goto h; finally; if cd(2); lg(3); end; end` -/
def pastEnd : Lambda where
  bindings := [fnLg, fnCd, fnMt]
  params := []
  locals := []
  body := .mk .tryfinally [
    .mk .block [leaf (.symboliclabel (.name 1)), callOne 3 (int 1), leaf (.symbolicgoto (.name 1))],
    .mk .block [.mk .ite [callOne 2 (int 2), callOne 1 (int 3)]]]

/-- `f() = (cd(1) && @goto l; lg(begin; @label l; 2; end))` -/
def intoCall : Lambda where
  bindings := [fnLg, fnCd]
  params := []
  locals := []
  body := .mk .block [.mk .and [callOne 2 (int 1), leaf (.symbolicgoto (.name 1))],
    callOne 1 (.mk .block [leaf (.symboliclabel (.name 1)), int 2])]

/-- `f() = try; lg(1); finally; @label b begin; cd(2) && break b; lg(3); end; end` -/
def labelInFinally : Lambda where
  bindings := [fnLg, fnCd]
  params := []
  locals := []
  body := .mk .tryfinally [callOne 1 (int 1), .mk .block [.mk (.symbolicblock (.name 1)) [.mk .block [
    .mk .and [callOne 2 (int 2), .mk (.brk (.name 1)) []], callOne 1 (int 3)]]]]

/-- The code of a lambda, or no code when the pass gives an error. -/
def codeOf (fuel : Nat) (lam : Lambda) : List Ex := (compileLambda fuel lam).toOption.getD []

theorem compile_codeOf {fuel lam} (h : (compileLambda fuel lam).toOption.isSome = true) :
    compileLambda fuel lam = .ok (codeOf fuel lam) := by
  unfold codeOf
  cases hc : compileLambda fuel lam with
  | ok c => rfl
  | error e => simp [hc, Except.toOption] at h

/-- More steps do not change a run that ended. -/
theorem runStmts_mono (code : List Ex) : ∀ (n k : Nat) (s : FS),
    (runStmts code n s).1 ≠ .fuel → runStmts code (n + k) s = runStmts code n s := by
  intro n
  induction n with
  | zero => intro k s h; exact absurd rfl h
  | succ n ih =>
    intro k s h
    rw [show n + 1 + k = (n + k) + 1 by omega]
    unfold runStmts at h ⊢
    cases hs : code[s.pc - 1]? with
    | none => rfl
    | some st =>
      simp only [hs] at h ⊢
      cases ht : stepStmt st s with
      | inl r => rfl
      | inr s' => simp only [ht] at h ⊢; exact ih k s' h

/-- Two runs of the code that end are the same. -/
theorem runFlat_unique {code args oracle m n} (hm : (runFlat m code args oracle).out ≠ .fuel)
    (hn : (runFlat n code args oracle).out ≠ .fuel) :
    runFlat m code args oracle = runFlat n code args oracle := by
  have key : ∀ a b, (runFlat a code args oracle).out ≠ .fuel → a ≤ b →
      runFlat b code args oracle = runFlat a code args oracle := by
    intro a b h hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    unfold runFlat at h ⊢
    simp only [] at h ⊢
    rw [runStmts_mono code a k _ h]
  rcases Nat.le_total m n with h | h
  · exact (key m n hm h).symm
  · exact key n m hn h

/-- A lambda whose code gives another result than its tree. -/
theorem not_runsLike {lam code} (oracle : List Bool) (n m : Nat) (hp : lam.params = [])
    (h1 : (runTree n lam [] oracle).out ≠ .fuel) (h2 : (runTree n lam [] oracle).out ≠ .stuck)
    (h3 : (runFlat m code [] oracle).out ≠ .fuel)
    (h4 : runFlat m code [] oracle ≠ runTree n lam [] oracle) : ¬ RunsLike lam code := by
  intro h
  obtain ⟨k, hk⟩ := h [] oracle n (by simp [hp]) h1 h2
  exact h4 ((runFlat_unique h3 (hk ▸ h1)).trans hk)

theorem runsAsWritten_refuted : ¬ RunsAsWritten := fun h =>
  not_runsLike [true, false, true, true, false] 30 200 rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (h staleBreak 30 _ (by decide +kernel) (compile_codeOf (by decide +kernel)))

theorem jumpsStayInside_refuted : ¬ JumpsStayInside := fun h =>
  absurd (h pastEnd 30 _ (by decide +kernel) (compile_codeOf (by decide +kernel))) (by decide +kernel)

theorem ssaDefinedBeforeUse_refuted : ¬ SsaDefinedBeforeUse := fun h =>
  absurd (h intoCall 30 _ (by decide +kernel) (compile_codeOf (by decide +kernel))) (by decide +kernel)

theorem duplicateLabelsAreReal_refuted : ¬ DuplicateLabelsAreReal := fun h =>
  h labelInFinally 30 (by decide +kernel) (by decide +kernel) (by
    have : (match compileLambda 30 labelInFinally with
      | .error .duplicateLabel => true | _ => false) = true := by decide +kernel
    revert this
    cases compileLambda 30 labelInFinally with
    | ok _ => simp
    | error e => cases e <;> simp)

end JuliaLean.Proofs.JuliaLowering.src.linear_ir
