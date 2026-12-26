import JuliaLean.Proofs.Compiler.src.inferencestate.TryCatchVisit
import JuliaLean.Proofs.Compiler.src.inferencestate.TryCatchTerm

/-! `ComputeTryCatch` agrees with the paths, and returns on well-formed code. -/

namespace JuliaLean.Proofs.Compiler.src.inferencestate

open JuliaLean.Compiler.ssair JuliaLean.Compiler.inferencestate

variable {code : Array TCStmt} {bbs : Option (Array TCBlock)} {hs : Array Int}
  {hat₀ : Array (Int × Int)}

theorem run_spec (S : Scanned code bbs (code.size + 1) hs hat₀)
    (hbs : BlocksOK code.size bbs) (own : OwnBlocks code bbs) (pops : PopsCaught code bbs) :
    ∀ fuel {pc bb w P}, Inv code bbs hs hat₀ w none (pc :: P) → Waits bbs w.ip P →
      InBlock bbs bb pc →
      match run code bbs hs fuel pc bb w with
      | .ok w' => ∃ P', Inv code bbs hs hat₀ w' none P' ∧ Waits bbs w'.ip P'
      | .error s => s = "outOfBudget" ∨ ¬ WellFormed code bbs
  | 0, _, _, _, _, _, _, _ => .inl rfl
  | fuel + 1, pc, bb, w, P, I, hw, hb => by
    have h := visit_spec S hbs own pops I hw hb
    simp only [run]
    cases hv : visit code bbs hs pc bb w with
    | error s => rw [hv] at h; exact .inr h
    | ok r =>
      rw [hv] at h
      obtain ⟨w', o⟩ := r
      cases o with
      | none => exact h
      | some o =>
        obtain ⟨P', I', hw', hb'⟩ := h
        exact run_spec S hbs own pops fuel I' hw' hb'

theorem inBlock_of_startOf (hbs : BlocksOK code.size bbs) {p t : Int} (h : startOf bbs p = some t) :
    InBlock bbs p t := by
  rintro bs rfl
  simp only [startOf, Option.map_eq_some_iff] at h
  obtain ⟨B, h1, h2⟩ := h
  have := (hbs.2.1 _ _ h1).2.1
  exact ⟨B, h1, by omega, by omega⟩

theorem drain_spec (S : Scanned code bbs (code.size + 1) hs hat₀)
    (hbs : BlocksOK code.size bbs) (own : OwnBlocks code bbs) (pops : PopsCaught code bbs) :
    ∀ fuel {w P}, Inv code bbs hs hat₀ w none P → Waits bbs w.ip P →
      match drain code bbs hs fuel w with
      | .ok w' => Inv code bbs hs hat₀ w' none []
      | .error s => s = "outOfBudget" ∨ ¬ WellFormed code bbs := by
  have empty : ∀ {w P}, Inv code bbs hs hat₀ w none P → Waits bbs w.ip P → w.ip = [] →
      Inv code bbs hs hat₀ w none [] := by
    intro w P I hw h
    rw [Waits, h] at hw
    cases P with
    | nil => exact I
    | cons => cases hw
  intro fuel
  induction fuel with
  | zero =>
    intro w P I hw
    cases h : w.ip with
    | nil => simp only [drain, h]; exact empty I hw h
    | cons p ip => simp only [drain, h]; exact .inl rfl
  | succ fuel ih =>
    intro w P I hw
    cases h : w.ip with
    | nil => simp only [drain, h]; exact empty I hw h
    | cons p ip =>
      rw [Waits, h] at hw
      cases P with
      | nil => cases hw
      | cons t P =>
        simp only [List.map_cons, List.cons.injEq] at hw
        simp only [drain, h, target_eq, hw.1, bind, Except.bind]
        have I' : Inv code bbs hs hat₀ { w with ip } none (t :: P) :=
          ⟨I.sizeH, I.sizeR, I.init, I.nodup, I.pending,
            fun x hr hn => Done.mono (w' := { w with ip }) I (fun _ _ h => h) hr (I.done x hr hn),
            I.good, I.wit, I.first⟩
        have hr := run_spec S hbs own pops (code.size + 1) I' hw.2 (inBlock_of_startOf hbs hw.1)
        split at hr
        · rename_i w' h1; rw [h1]
          obtain ⟨P', I2, hw2⟩ := hr
          exact ih I2 hw2
        · rename_i s h1; rw [h1]; exact hr

/-- The state of the second loop at its start. -/
theorem inv_start (S : Scanned code bbs (code.size + 1) hs hat₀) (hbs : BlocksOK code.size bbs)
    (hn : 0 < code.size) :
    ∃ r, aset (Array.replicate code.size false) 1 true = .ok r ∧
      Inv code bbs hs hat₀ ⟨hat₀, r, [1]⟩ none [1] ∧ Waits bbs [1] [1] := by
  have h1 : at? (Array.replicate code.size false) 1 = some false := by simp [at?, hn]
  obtain ⟨r, e, z, a, -⟩ := aset_some true h1
  have hat1 : at? hat₀ 1 = some (0, 0) := S.start.resolve_right (by omega)
  have only : ∀ x, at? r x = some true → x = 1 := by
    intro x hx
    rw [a] at hx
    split at hx
    · assumption
    · have h2 := at?_range hx
      simp only [Array.size_replicate] at h2
      have h3 : (x - 1).toNat < code.size := by omega
      simp only [at?, h2.1, ite_true, Array.getElem?_replicate, h3] at hx
      cases hx
  have v1 : ∀ x v, Val ⟨hat₀, r, [1]⟩ x v → x = 1 ∧ v = (0, 0) := by
    intro x v hv
    have := only x hv.1; subst this
    exact ⟨rfl, hv.eq hat1 ▸ rfl⟩
  refine ⟨r, e, ⟨S.size, by rw [z]; simp, fun _ _ => rfl, by simp, ?_, ?_, ?_, ?_,
    by show at? r 1 = _; rw [a, ite_eq_left rfl], hat1⟩, ?_⟩
  · intro x hx
    simp only [Option.toList, List.nil_append, List.mem_singleton] at hx
    subst hx; show at? r 1 = _; rw [a, ite_eq_left rfl]
  · intro x hx hx'
    exact (hx' (by simp [only x hx])).elim
  · intro x a b hv
    have := (v1 x _ hv).2; cases this
    exact ⟨.inl rfl, .inl rfl⟩
  · intro x v hv
    obtain ⟨rfl, rfl⟩ := v1 x v hv
    exact ⟨[], [], .start, rfl, rfl⟩
  · cases bbs with
    | none => rfl
    | some bs =>
      obtain ⟨⟨B, h2, h3⟩, -⟩ := hbs
      simp [Waits, startOf, h2, h3]

/-- When nothing waits, every path to a statement has the stacks its state stands for. -/
theorem path_state {w : Walk} (I : Inv code bbs hs hat₀ w none []) {s : PathState}
    (hR : Reachable code bbs s) : s.pc ≤ code.size →
    ∃ v, Val w s.pc v ∧ HandlerChain hs w.handlerAt v.1 s.handlers ∧
      ExcChain hs w.handlerAt v.2 s.exceptions := by
  induction hR with
  | start => exact fun _ => ⟨_, I.first, rfl, rfl⟩
  | @step s s' _ hstep ih =>
    intro hle
    have back : ∀ {pc h e st}, s = ⟨pc, h, e⟩ → at? code pc = some st →
        ∃ a b, Val w pc (a, b) ∧ HandlerChain hs w.handlerAt a h ∧ ExcChain hs w.handlerAt b e ∧
          Done code bbs hs w pc := by
      rintro pc h e st rfl hst
      obtain ⟨⟨a, b⟩, h1, h2, h3⟩ := ih (at?_range hst).2
      exact ⟨a, b, h1, h2, h3, I.done _ h1.1 (by simp)⟩
    cases hstep with
    | goto hst ht =>
      obtain ⟨a, b, hv, hH, hE, hd⟩ := back rfl hst
      have := hd a b hv.2; simp only [hst] at this
      exact ⟨_, this _ ht hle, hH, hE⟩
    | branch hst ht =>
      obtain ⟨a, b, hv, hH, hE, hd⟩ := back rfl hst
      have := hd a b hv.2; simp only [hst] at this
      exact ⟨_, this.1 _ ht, hH, hE⟩
    | noBranch hst hf =>
      obtain ⟨a, b, hv, hH, hE, hd⟩ := back rfl hst
      have := hd a b hv.2; simp only [hst] at this
      exact ⟨_, this.2 hle hf, hH, hE⟩
    | enterTry hst hf =>
      obtain ⟨a, b, hv, hH, hE, hd⟩ := back rfl hst
      have := hd a b hv.2; simp only [hst] at this
      obtain ⟨-, i, hi, hn⟩ := this
      exact ⟨_, hn hle hf, ⟨hi, _, hv.2, hH⟩, hE⟩
    | enterCatch hst hc ht =>
      obtain ⟨a, b, hv, hH, hE, hd⟩ := back rfl hst
      have := hd a b hv.2; simp only [hst] at this
      obtain ⟨i, hi, hn⟩ := this.1 _ hc ht
      exact ⟨_, hn, hH, hi, _, hv.2, hE⟩
    | leave hst hf hk =>
      obtain ⟨a, b, hv, hH, hE, hd⟩ := back rfl hst
      have := hd a b hv.2; simp only [hst] at this
      obtain ⟨a', hl, hn⟩ := this
      exact ⟨_, hn hle hf, hH.drop rfl hl hk, hE⟩
    | popException hst hf =>
      obtain ⟨a, b, hv, hH, hE, hd⟩ := back rfl hst
      have := hd a b hv.2; simp only [hst] at this
      obtain ⟨b', hn, hb⟩ := this
      obtain ⟨hin, v, hvt, hE2⟩ := hE.split
      obtain ⟨v', hv', rfl⟩ := hb hin
      rw [hvt] at hv'; cases hv'
      exact ⟨_, hn hle hf, hH, hE2⟩
    | nothing hst hf =>
      obtain ⟨a, b, hv, hH, hE, hd⟩ := back rfl hst
      have := hd a b hv.2; simp only [hst] at this
      exact ⟨_, this hle hf, hH, hE⟩
    | other hst hf =>
      obtain ⟨a, b, hv, hH, hE, hd⟩ := back rfl hst
      have := hd a b hv.2; simp only [hst] at this
      exact ⟨_, this hle hf, hH, hE⟩

theorem HandlerChain.innermost {hat : Array (Int × Int)} {a : Int} {h : List Int}
    (c : HandlerChain hs hat a h) : IsInnermost hs a h := by
  cases h with
  | nil => exact c
  | cons k h => exact ⟨by rintro rfl; have := at?_range c.1; omega, c.1⟩

theorem ExcChain.innermost {hat : Array (Int × Int)} {a : Int} {h : List Int}
    (c : ExcChain hs hat a h) : IsInnermost hs a h := by
  cases h with
  | nil => exact c
  | cons k h => exact ⟨by rintro rfl; have := at?_range c.1; omega, c.1⟩

/-- The whole computation, on code whose `:enter`s have their own blocks. -/
theorem compute_spec (hbs : BlocksOK code.size bbs) (own : OwnBlocks code bbs)
    (pops : PopsCaught code bbs) :
    match computeTryCatch code bbs with
    | .ok none => True
    | .ok (some info) => ∃ hat₀ w, Scanned code bbs (code.size + 1) info.handlers hat₀ ∧
        w.handlerAt = info.handlerAt ∧ Inv code bbs info.handlers hat₀ w none []
    | .error s => s = "outOfBudget" ∨ ¬ WellFormed code bbs := by
  have h := scan_spec code bbs own hbs code.toList [] none rfl
    (fun k c hk h => by have := at?_range h; simp at hk; omega)
  simp only [List.length_nil, Int.natCast_zero, Int.zero_add] at h
  unfold computeTryCatch
  split at h
  · rename_i h1; rw [h1]; trivial
  · rename_i i h1; rw [h1]
    obtain ⟨hs, hat₀⟩ := i
    obtain ⟨S, k, c, hk⟩ := h
    have := at?_range hk
    obtain ⟨r, e, I, hw⟩ := inv_start S hbs (by omega)
    simp only [bind, Except.bind, e]
    have hd := drain_spec S hbs own pops (code.size + 1) I hw
    split at hd
    · rename_i w h2; rw [h2]; exact ⟨hat₀, w, S, rfl, hd⟩
    · rename_i s h2; rw [h2]; exact hd
  · rename_i s h1; rw [h1]
    obtain ⟨-, k, c, h2, h3⟩ := h
    exact .inr fun wf => h3 ⟨(wf.enter _ _ h2).1, (wf.enter _ _ h2).2.2⟩

theorem handlersMatchPaths : HandlersMatchPaths := by
  intro code bbs info hbs own pops hc pc h e hR hle
  have hs := compute_spec hbs own pops
  rw [hc] at hs
  obtain ⟨hat₀, w, S, hw, I⟩ := hs
  obtain ⟨⟨a, b⟩, hv, hH, hE⟩ := path_state I hR hle
  have hat := hv.2
  rw [hw] at hat
  refine ⟨?_, a, b, hat, hH.innermost, hE.innermost⟩
  simp only [gethandler, aget_some hat, bind, Except.bind]
  cases h with
  | nil => have : a = 0 := hH; subst this; rfl
  | cons k h =>
    have hi := hH.innermost
    have : (a == 0) = false := by simpa using hi.1
    simp only [this, Bool.false_eq_true, ite_false, aget_some hi.2, pure, Except.pure, List.head?]

theorem noThrowOnWellFormed : NoThrowOnWellFormed := by
  intro code bbs wf
  have hs := compute_spec wf.blocks wf.own wf.pop
  have ht := computeTryCatch_terminates code bbs
  cases h : computeTryCatch code bbs with
  | ok r => exact ⟨r, rfl⟩
  | error s =>
    rw [h] at hs ht
    rcases hs with rfl | hs
    · exact (ht rfl).elim
    · exact (hs wf).elim

end JuliaLean.Proofs.Compiler.src.inferencestate
