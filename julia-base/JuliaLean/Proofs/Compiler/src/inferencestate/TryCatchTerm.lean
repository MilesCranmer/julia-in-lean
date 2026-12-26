import JuliaLean.Proofs.Compiler.src.inferencestate.TryCatchBasic

/-! `ComputeTryCatch` terminates on every input, and returns `nothing` exactly when there is no
`:enter`. The count of the statements that are not reached bounds the passes of both loops. -/

namespace JuliaLean.Proofs.Compiler.src.inferencestate

open JuliaLean.Compiler.ssair JuliaLean.Compiler.inferencestate

variable {α β : Type}

theorem bounds_ne : ("julia:BoundsError" : String) ≠ "outOfBudget" := by decide
theorem assert_ne : ("julia:AssertionError" : String) ≠ "outOfBudget" := by decide

/-- `r` does not run out of fuel, and satisfies `Q` if it returns. -/
def Within (r : JM α) (Q : α → Prop) : Prop :=
  match r with
  | .ok a => Q a
  | .error s => s ≠ "outOfBudget"

theorem Within.pure {a : α} {Q : α → Prop} (h : Q a) : Within (Pure.pure a : JM α) Q := h

theorem Within.throw {Q : α → Prop} {s : String} (h : s ≠ "outOfBudget") :
    Within (MonadExcept.throw s : JM α) Q := h

theorem Within.bind {r : JM α} {f : α → JM β} {P : α → Prop} {Q : β → Prop} (h : Within r P)
    (hf : ∀ a, P a → Within (f a) Q) : Within (r >>= f) Q := by
  cases r with
  | ok a => exact hf a h
  | error s => exact h

theorem Within.mono {r : JM α} {P Q : α → Prop} (h : Within r P) (hf : ∀ a, P a → Q a) :
    Within r Q := by
  cases r with
  | ok a => exact hf a h
  | error s => exact h

theorem within_aget (a : Array α) (i : Int) : Within (aget a i) (fun x => at? a i = some x) := by
  cases h : at? a i with
  | none => rw [aget_none h]; exact bounds_ne
  | some x => rw [aget_some h]; exact rfl

theorem within_aset (a : Array α) (i : Int) (v : α) :
    Within (aset a i v) (fun b => b = a.set! (i - 1).toNat v) := by
  cases h : at? a i with
  | none => rw [aset_none v h]; exact bounds_ne
  | some x => obtain ⟨b, h1, -, -, h2⟩ := aset_some v h; rw [h1]; exact h2

theorem within_target (bbs : Option (Array TCBlock)) (l : Int) :
    Within (target bbs l) (fun _ => True) := by
  rw [target_eq]
  cases startOf bbs l with
  | none => exact bounds_ne
  | some t => trivial

/-- `w'` has no more unreached statements than `w`, nor more work in total. -/
def NoMore (w w' : Walk) : Prop :=
  unreachedCount w'.reached ≤ unreachedCount w.reached ∧
  w'.ip.length + unreachedCount w'.reached ≤ w.ip.length + unreachedCount w.reached

theorem within_countLeave (code : Array TCStmt) :
    ∀ args, Within (countLeave code args) (fun _ => True)
  | [] => trivial
  | none :: args => within_countLeave code args
  | some id :: args => by
    simp only [countLeave]
    refine (within_aget _ _).bind fun st _ => ?_
    split
    · exact within_countLeave code args
    · have := within_countLeave code args
      cases h : countLeave code args with
      | ok k => trivial
      | error s => rw [h] at this; exact this
    · exact assert_ne

theorem within_leaveHandlers (hs : Array Int) (hat : Array (Int × Int)) :
    ∀ k a, Within (leaveHandlers hs hat k a) (fun _ => True)
  | 0, _ => trivial
  | k + 1, a => by
    simp only [leaveHandlers]
    exact (within_aget _ _).bind fun _ _ => (within_aget _ _).bind fun _ _ =>
      within_leaveHandlers hs hat k _

theorem within_transfer (code : Array TCStmt) (bbs : Option (Array TCBlock)) (hs : Array Int)
    (pc bb : Int) (cur : Int × Int) (w : Walk) (stmt : TCStmt) :
    Within (transfer code bbs hs pc bb cur w stmt)
      (fun r => ∀ w' x, r = some (w', x) → NoMore w w') := by
  have same : ∀ x : Int × Int × (Int × Int), ∀ w' x', some (w, x) = some (w', x') → NoMore w w' := by
    intro x w' x' h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  cases stmt with
  | goto l => simp only [transfer]; exact (within_target _ _).bind fun _ _ => same _
  | gotoIfNot l =>
    simp only [transfer]
    refine (within_target _ _).bind fun t _ => (within_aget _ _).bind fun r hr => ?_
    cases r with
    | true =>
      simp only [ite_true]
      refine (within_aget _ _).bind fun v _ => ?_
      split
      · exact assert_ne
      · exact same _
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine (within_aset _ _ _).bind fun hat _ => (within_aset _ _ _).bind fun r' h' => ?_
      intro w' x h; cases h
      have := unreachedCount_set hr h'
      simp only [NoMore, List.length_cons]; omega
  | ret v =>
    simp only [transfer]
    split
    · exact assert_ne
    · intro w' x h; cases h
  | enter c =>
    have second : ∀ w₁, NoMore w w₁ → Within (do
          if ← aget w₁.reached (pc + 1) then throw "julia:AssertionError"
          return some (w₁, pc + 1, bb, ((← aget w₁.handlerAt (pc + 1)).1, cur.2)))
        (fun r => ∀ w' x, r = some (w', x) → NoMore w w') := by
      intro w₁ h1
      refine (within_aget _ _).bind fun r _ => ?_
      cases r with
      | true => exact assert_ne
      | false =>
        refine (within_aget _ _).bind fun v _ => ?_
        intro w' x h; cases h; exact h1
    simp only [transfer]
    split
    · refine (within_target _ _).bind fun l _ => ?_
      split
      · refine (within_aget _ _).bind fun r hr => ?_
        cases r with
        | true => exact assert_ne
        | false =>
          refine (within_aget _ _).bind fun _ _ => (within_aset _ _ _).bind fun hat _ =>
            (within_aset _ _ _).bind fun r' h' => ?_
          have := unreachedCount_set hr h'
          refine second ⟨hat, r', c :: w.ip⟩ ?_
          simp only [NoMore, List.length_cons]; omega
      · exact second w ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [pure_bind, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact second w ⟨Nat.le_refl _, Nat.le_refl _⟩
  | leave args =>
    simp only [transfer]
    exact (within_countLeave _ _).bind fun _ _ => (within_leaveHandlers _ _ _ _).bind fun _ _ => same _
  | popException tok => simp only [transfer]; exact (within_aget _ _).bind fun _ _ => same _
  | nothing => exact same _
  | other => exact same _

theorem within_blockEnd (bbs : Option (Array TCBlock)) (pc bb : Int) (stmt : TCStmt) :
    Within (blockEnd bbs pc bb stmt) (fun _ => True) := by
  unfold blockEnd
  cases bbs with
  | none => trivial
  | some bs =>
    refine (within_aget _ _).bind fun b _ => ?_
    dsimp only
    cases stmt <;> dsimp only <;> repeat' first | exact trivial | split

theorem within_visit (code : Array TCStmt) (bbs : Option (Array TCBlock)) (hs : Array Int)
    (pc bb : Int) (w : Walk) :
    Within (visit code bbs hs pc bb w) (fun r => NoMore w r.1 ∧
      (r.2.isSome = true → unreachedCount r.1.reached < unreachedCount w.reached)) := by
  unfold visit
  refine (within_aget _ _).bind fun cur _ => (within_aget _ _).bind fun stmt _ =>
    (within_transfer _ _ _ _ _ _ _ _).bind fun r hr => ?_
  cases r with
  | none => exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, fun h => by cases h⟩
  | some r =>
    obtain ⟨w₁, next, bb₁, cur₁⟩ := r
    have h1 := hr _ _ rfl
    dsimp only
    refine (within_blockEnd _ _ _ _).bind fun b _ => ?_
    cases b with
    | none => exact ⟨h1, fun h => by cases h⟩
    | some b =>
      dsimp only
      split
      · exact ⟨h1, fun h => by cases h⟩
      · refine (within_aget _ _).bind fun r hr => ?_
        cases r with
        | true =>
          simp only [ite_true]
          refine (within_aget _ _).bind fun v _ => ?_
          split
          · exact assert_ne
          · exact ⟨h1, fun h => by cases h⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          refine (within_aset _ _ _).bind fun hat _ => (within_aset _ _ _).bind fun r' h' => ?_
          have := unreachedCount_set hr h'
          simp only [NoMore] at h1
          show NoMore w _ ∧ _
          simp only [NoMore]
          exact ⟨by omega, fun _ => by omega⟩

theorem within_run (code : Array TCStmt) (bbs : Option (Array TCBlock)) (hs : Array Int) :
    ∀ fuel pc bb w, unreachedCount w.reached < fuel →
      Within (run code bbs hs fuel pc bb w) (NoMore w)
  | 0, _, _, _, h => by omega
  | fuel + 1, pc, bb, w, h => by
    simp only [run]
    refine (within_visit _ _ _ _ _ _).bind fun r hr => ?_
    obtain ⟨w', o⟩ := r
    cases o with
    | none => exact hr.1
    | some o =>
      have h1 := hr.2 rfl
      have h2 := hr.1
      dsimp only at h1 h2 ⊢
      refine (within_run code bbs hs fuel _ _ w' (by omega)).mono fun w'' h3 => ?_
      simp only [NoMore] at h2 h3 ⊢; omega

theorem within_drain (code : Array TCStmt) (bbs : Option (Array TCBlock)) (hs : Array Int) :
    ∀ fuel w, w.ip.length + unreachedCount w.reached ≤ fuel → unreachedCount w.reached ≤ code.size →
      Within (drain code bbs hs fuel w) (fun _ => True)
  | 0, w, h, _ => by
    simp only [drain]
    split
    · trivial
    · rename_i h1; rw [h1] at h; simp at h
  | fuel + 1, w, h, h' => by
    simp only [drain]
    split
    · trivial
    · rename_i p ip h1; rw [h1] at h
      simp only [List.length_cons] at h
      refine (within_target _ _).bind fun pc _ =>
        (within_run code bbs hs _ _ _ { w with ip } (by simpa using by omega)).bind fun w' h2 => ?_
      simp only [NoMore] at h2
      exact within_drain code bbs hs fuel w' (by omega) (by omega)

theorem within_scan (bbs : Option (Array TCBlock)) (n : Nat) :
    ∀ rest pc info, Within (scanEnters bbs n pc rest info)
      (fun r => r = none ↔ info = none ∧ ∀ c, TCStmt.enter c ∉ rest)
  | [], _, info => by simp [scanEnters, Within, Pure.pure, Except.pure]
  | stmt :: rest, pc, info => by
    by_cases h : ∃ c, stmt = .enter c
    · obtain ⟨c, rfl⟩ := h
      simp only [scanEnters]
      have next : ∀ i, Within (scanEnters bbs n (pc + 1) rest (some i))
          (fun r => r = none ↔ info = none ∧ ∀ c', TCStmt.enter c' ∉ TCStmt.enter c :: rest) := by
        intro i
        refine (within_scan bbs n rest _ _).mono fun r hr => ?_
        rw [hr]
        exact ⟨fun h => (by cases h.1), fun h => (h.2 c (List.mem_cons_self ..)).elim⟩
      split
      · refine (within_target _ _).bind fun l _ => (within_aset _ _ _).bind fun hat _ => ?_
        split
        · exact (within_aset _ _ _).bind fun _ _ => next _
        · exact next _
      · simp only [pure_bind, bne_self_eq_false, Bool.false_eq_true, ite_false]
        exact (within_aset _ _ _).bind fun hat _ => next _
    · have : scanEnters bbs n pc (stmt :: rest) info = scanEnters bbs n (pc + 1) rest info := by
        cases stmt <;> first | rfl | exact (h ⟨_, rfl⟩).elim
      rw [this]
      refine (within_scan bbs n rest _ _).mono fun r hr => ?_
      rw [hr]
      refine and_congr_right fun _ => forall_congr' fun c => ?_
      simp only [List.mem_cons, not_or]
      exact ⟨fun h1 => ⟨fun h2 => h ⟨c, h2.symm⟩, h1⟩, fun h1 => h1.2⟩

theorem mem_iff_at? {a : Array α} {x : α} : x ∈ a.toList ↔ ∃ i, at? a i = some x := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
    refine ⟨i + 1, ?_⟩
    have : ((i : Int) + 1 - 1).toNat = i := by omega
    simp only [at?, this]
    rw [ite_eq_left (by omega)]
    rw [Array.getElem?_eq_getElem (by simpa using hi)]
    simpa using he
  · rintro ⟨i, h⟩
    unfold at? at h
    split at h
    · exact Array.mem_def.mp (Array.mem_of_getElem? h)
    · cases h

theorem within_computeTryCatch (code : Array TCStmt) (bbs : Option (Array TCBlock)) :
    Within (computeTryCatch code bbs)
      (fun r => r = none ↔ ∀ pc c, at? code pc ≠ some (.enter c)) := by
  unfold computeTryCatch
  refine (within_scan _ _ _ _ _).bind fun r hr => ?_
  have hmem : (∀ c, TCStmt.enter c ∉ code.toList) ↔ ∀ pc c, at? code pc ≠ some (.enter c) :=
    ⟨fun h pc c h1 => h c (mem_iff_at?.mpr ⟨pc, h1⟩),
      fun h c h1 => let ⟨pc, h2⟩ := mem_iff_at?.mp h1; h pc c h2⟩
  simp only [true_and, hmem] at hr
  cases r with
  | none => exact hr
  | some info =>
    obtain ⟨hs, hat⟩ := info
    dsimp only
    cases h1 : at? (Array.replicate code.size false) 1 with
    | none =>
      rw [aset_none _ h1]; exact bounds_ne
    | some b =>
      have hb : b = false := by
        have h2 := at?_range h1
        simp only [Array.size_replicate] at h2
        have h3 : 0 < code.size := by omega
        simpa [at?, h3] using h1.symm
      subst hb
      obtain ⟨r', e1, -, -, h2⟩ := aset_some true h1
      have hc := unreachedCount_set h1 h2
      have hn : unreachedCount (Array.replicate code.size false) = code.size := by
        simp [unreachedCount]
      rw [e1]
      refine (within_drain code bbs hs _ ⟨hat, r', [1]⟩ (by simp only [List.length_cons, List.length_nil]; omega)
        (by simp only; omega)).bind fun w _ => ?_
      exact ⟨fun h => (by cases h), fun h => (by have := hr.mpr h; cases this)⟩

theorem computeTryCatch_terminates : Terminates := by
  intro code bbs h
  have := within_computeTryCatch code bbs
  rw [h] at this
  exact this rfl

theorem nothingIffNoEnter : NothingIffNoEnter := by
  intro code bbs r h
  have := within_computeTryCatch code bbs
  rw [h] at this
  exact this

end JuliaLean.Proofs.Compiler.src.inferencestate
