import JuliaLean.Proofs.Compiler.src.inferencestate.TryCatchSpec

/-! Lemmas about checked array access and the first loop of `ComputeTryCatch`. -/

namespace JuliaLean.Proofs.Compiler.src.inferencestate

open JuliaLean.Compiler.ssair JuliaLean.Compiler.inferencestate

variable {α : Type}

theorem aget_some {a : Array α} {i : Int} {x : α} (h : at? a i = some x) : aget a i = .ok x := by
  unfold at? at h
  split at h
  · rename_i h1
    obtain ⟨h3, h4⟩ := Array.getElem?_eq_some_iff.mp h
    simp only [aget, h1, h3, and_self, dite_true, h4]; rfl
  · simp at h

theorem aget_none {a : Array α} {i : Int} (h : at? a i = none) :
    aget a i = .error "julia:BoundsError" := by
  unfold at? at h
  split at h
  · rename_i h1
    have h2 := Array.getElem?_eq_none_iff.mp h
    have : ¬ (1 ≤ i ∧ (i - 1).toNat < a.size) := by omega
    simp only [aget, this, dite_false]; rfl
  · rename_i h1
    simp only [aget, h1, false_and, dite_false]; rfl

theorem at?_range {a : Array α} {i : Int} {x : α} (h : at? a i = some x) :
    1 ≤ i ∧ i ≤ a.size := by
  unfold at? at h
  split at h
  · have h2 := (Array.getElem?_eq_some_iff.mp h).1
    omega
  · simp at h

theorem at?_of_range {a : Array α} {i : Int} (h : 1 ≤ i ∧ i ≤ a.size) : ∃ x, at? a i = some x := by
  have : (i - 1).toNat < a.size := by omega
  exact ⟨a[(i - 1).toNat], by simp only [at?, h.1, ite_true, Array.getElem?_eq_getElem this]⟩

theorem at?_none {a : Array α} {i : Int} (h : at? a i = none) : ¬ (1 ≤ i ∧ i ≤ a.size) := by
  intro h'
  obtain ⟨x, hx⟩ := at?_of_range h'
  simp [h] at hx

theorem aset_none {a : Array α} {i : Int} (v : α) (h : at? a i = none) :
    aset a i v = .error "julia:BoundsError" := by
  have := at?_none h
  have : ¬ (1 ≤ i ∧ (i - 1).toNat < a.size) := by omega
  simp only [aset, this, ite_false]; rfl

theorem aset_some {a : Array α} {i : Int} {y : α} (v : α) (h : at? a i = some y) :
    ∃ b, aset a i v = .ok b ∧ b.size = a.size ∧
      (∀ j, at? b j = if j = i then some v else at? a j) ∧ b = a.set! (i - 1).toNat v := by
  have hr := at?_range h
  have h1 : 1 ≤ i ∧ (i - 1).toNat < a.size := by omega
  refine ⟨a.set! (i - 1).toNat v, by simp only [aset, h1, and_self, ite_true]; rfl, by simp, ?_, rfl⟩
  intro j
  unfold at?
  by_cases hj : j = i
  · subst hj
    simp only [hr.1, ite_true, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt h1.2]
  · simp only [hj, ite_false]
    split
    · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne]
      omega
    · rfl

/-- The unvisited statements, which bound the passes of the loops. -/
def unreachedCount (r : Array Bool) : Nat := r.toList.count false

theorem unreachedCount_set {r r' : Array Bool} {i : Int} (h : at? r i = some false)
    (h' : r' = r.set! (i - 1).toNat true) : unreachedCount r' + 1 = unreachedCount r := by
  have hr := at?_range h
  have hlt : (i - 1).toNat < r.toList.length := by simp; omega
  have hv : r.toList[(i - 1).toNat] = false := by
    unfold at? at h
    simp only [hr.1, ite_true] at h
    have := (Array.getElem?_eq_some_iff.mp h).2
    simpa using this
  have hpos : 0 < r.toList.count false := by
    rw [List.count_pos_iff]
    exact hv ▸ List.getElem_mem hlt
  subst h'
  unfold unreachedCount
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.count_set hlt, hv]
  simp only [beq_self_eq_true, ite_true, show ((true == false) = true) = False by simp, ite_false]
  omega

/-! ### The first loop -/

/-- What the first loop leaves: the handlers are the `:enter`s, each once, and each one is
recorded at its `try` and `catch` block. -/
structure Scanned (code : Array TCStmt) (bbs : Option (Array TCBlock)) (upto : Int)
    (hs : Array Int) (hat : Array (Int × Int)) : Prop where
  size : hat.size = code.size
  isEnter : ∀ i k, at? hs i = some k → k < upto ∧ ∃ c, at? code k = some (.enter c)
  inj : ∀ i j k, at? hs i = some k → at? hs j = some k → i = j
  start : at? hat 1 = some (0, 0) ∨ code.size = 0
  tryBlock : ∀ k c, k < upto → at? code k = some (.enter c) →
    ∃ i x, at? hs i = some k ∧ at? hat (k + 1) = some (i, x)
  catchBlock : ∀ k c, k < upto → at? code k = some (.enter c) → c ≠ 0 →
    ∃ i x t, startOf bbs c = some t ∧ at? hs i = some k ∧ at? hat t = some (x, i)

theorem target_eq (bbs : Option (Array TCBlock)) (l : Int) :
    target bbs l = match startOf bbs l with
      | some t => .ok t
      | none => .error "julia:BoundsError" := by
  unfold target startOf
  cases bbs with
  | none => rfl
  | some bs =>
    dsimp only
    cases h : at? bs l with
    | none => rw [aget_none h]; rfl
    | some B => rw [aget_some h]; rfl

theorem at?_push {a : Array α} {v : α} (i : Int) :
    at? (a.push v) i = if i = a.size + 1 then some v else at? a i := by
  unfold at?
  by_cases h : i = a.size + 1
  · subst h
    have : ((a.size : Int) + 1 - 1).toNat = a.size := by omega
    rw [ite_eq_left (by omega), this, Array.getElem?_push_size]; simp
  · simp only [h, ite_false]
    split
    · rw [Array.getElem?_push]
      rw [ite_eq_right (by omega)]
    · rfl

theorem at?_toList {a : Array α} {pre : List α} {x : α} {rest : List α}
    (h : a.toList = pre ++ x :: rest) : at? a (pre.length + 1) = some x := by
  have h1 : a = (pre ++ x :: rest).toArray := by rw [← h]
  subst h1
  unfold at?
  have : ((pre.length : Int) + 1 - 1).toNat = pre.length := by omega
  rw [this]
  simp
  omega

theorem startOf_ne_zero {n : Nat} {bbs : Option (Array TCBlock)} {l t : Int}
    (hbs : BlocksOK n bbs) (hl : l ≠ 0) (h : startOf bbs l = some t) : t ≠ 0 := by
  cases bbs with
  | none => cases h; exact hl
  | some bs =>
    simp only [startOf, Option.map_eq_some_iff] at h
    obtain ⟨B, h1, h2⟩ := h
    have := (hbs.2.1 _ _ h1).1
    omega

/-- The first loop keeps `Scanned`, returns unless an `:enter` names a target out of range, and
returns `none` only when there is no `:enter`. -/
theorem scan_spec (code : Array TCStmt) (bbs : Option (Array TCBlock)) (own : OwnBlocks code bbs)
    (hbs : BlocksOK code.size bbs) :
    ∀ (rest pre : List TCStmt) (info : Option HandlerInfo), code.toList = pre ++ rest →
      (match info with
        | none => ∀ (k c : Int), k < pre.length + 1 → at? code k ≠ some (.enter c)
        | some i => Scanned code bbs (pre.length + 1) i.handlers i.handlerAt ∧
            ∃ k c, at? code k = some (.enter c)) →
      match scanEnters bbs code.size (pre.length + 1) rest info with
      | .ok none => ∀ k c, at? code k ≠ some (.enter c)
      | .ok (some i) => Scanned code bbs (code.size + 1) i.handlers i.handlerAt ∧
          ∃ k c, at? code k = some (.enter c)
      | .error s => s = "julia:BoundsError" ∧ ∃ k c, at? code k = some (.enter c) ∧
          ¬ (k + 1 ≤ code.size ∧ (c ≠ 0 → ∃ t, startOf bbs c = some t ∧ 1 ≤ t ∧ t ≤ code.size)) := by
  intro rest
  induction rest with
  | nil =>
    intro pre info hc hi
    have hl : pre.length = code.size := by
      have := congrArg List.length hc; simpa using this.symm
    simp only [scanEnters, pure, Except.pure]
    cases info with
    | none =>
      intro k c hk
      have := at?_range hk
      exact hi k c (by rw [hl]; omega) hk
    | some i => simpa only [hl] using hi
  | cons stmt rest ih =>
    intro pre info hc hi
    have hstmt := at?_toList hc
    have hc' : code.toList = (pre ++ [stmt]) ++ rest := by simp [hc]
    have hlen : ((pre ++ [stmt]).length : Int) = pre.length + 1 := by simp
    have hsize : (pre.length : Int) + 1 ≤ code.size := (at?_range hstmt).2
    have plain : (∀ c, stmt ≠ .enter c) →
        scanEnters bbs code.size (pre.length + 1) (stmt :: rest) info =
          scanEnters bbs code.size ((pre ++ [stmt]).length + 1) rest info := by
      intro hne
      rw [hlen]
      cases stmt <;> first | rfl | exact absurd rfl (hne _)
    by_cases hne : ∀ c, stmt ≠ .enter c
    · rw [plain hne]
      apply ih _ _ hc'
      have key : ∀ k c, k < (pre.length : Int) + 1 + 1 → at? code k = some (.enter c) →
          k < (pre.length : Int) + 1 := by
        intro k c hk hs
        by_cases he : k = pre.length + 1
        · subst he; rw [hstmt] at hs; exact absurd (Option.some.inj hs) (hne c)
        · omega
      cases info with
      | none =>
        intro k c hk hs
        rw [hlen] at hk
        exact hi k c (key k c hk hs) hs
      | some i =>
        obtain ⟨hs, hex⟩ := hi
        refine ⟨⟨hs.size, ?_, hs.inj, hs.start, ?_, ?_⟩, hex⟩
        · intro j k hj
          have := hs.isEnter j k hj
          exact ⟨by rw [hlen]; omega, this.2⟩
        · intro k c hk hs'; rw [hlen] at hk
          exact hs.tryBlock k c (key k c hk hs') hs'
        · intro k c hk hs'; rw [hlen] at hk
          exact hs.catchBlock k c (key k c hk hs') hs'
    · have : ∃ c, stmt = .enter c := by
        cases stmt with
        | enter c => exact ⟨c, rfl⟩
        | _ => exact absurd (fun c => by simp) hne
      obtain ⟨c, rfl⟩ := this
      -- the state before, with an empty `info` made explicit
      have hstate : Scanned code bbs (pre.length + 1)
          (info.getD ⟨#[], Array.replicate code.size (0, 0)⟩).handlers
          (info.getD ⟨#[], Array.replicate code.size (0, 0)⟩).handlerAt := by
        cases info with
        | some i => exact hi.1
        | none =>
          refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
          · intro i k h; simp [at?] at h
          · intro i j k h; simp [at?] at h
          · left; have : 0 < code.size := by omega
            simp [at?, this]
          · intro k c hk hs; exact absurd hs (hi k c hk)
          · intro k c hk hs; exact absurd hs (hi k c hk)
      generalize hinfo : info.getD ⟨#[], Array.replicate code.size (0, 0)⟩ = i₀ at hstate
      obtain ⟨hs, hat⟩ := i₀
      dsimp only at hstate
      simp only [scanEnters, hinfo]
      -- the target
      by_cases hsucc : (pre.length : Int) + 1 + 1 ≤ code.size
      case neg =>
        have hn : at? hat ((pre.length : Int) + 1 + 1) = none := by
          cases h : at? hat ((pre.length : Int) + 1 + 1) with
          | none => rfl
          | some x => have := at?_range h; rw [hstate.size] at this; omega
        have hbad : ∃ k c, at? code k = some (.enter c) ∧
          ¬ (k + 1 ≤ code.size ∧ (c ≠ 0 → ∃ t, startOf bbs c = some t ∧ 1 ≤ t ∧ t ≤ code.size)) :=
          ⟨_, c, hstmt, fun h => hsucc h.1⟩
        by_cases hc0 : c = 0
        · subst hc0
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, pure, Except.pure, bind,
            Except.bind, aset_none _ hn]
          exact ⟨trivial, hbad⟩
        · have : (c != 0) = true := by simp [hc0]
          simp only [this, ite_true, target_eq]
          cases startOf bbs c <;>
            simp only [bind, Except.bind, aset_none _ hn] <;> exact ⟨trivial, hbad⟩
      obtain ⟨y, hy⟩ := at?_of_range (a := hat) (i := (pre.length : Int) + 1 + 1)
        (by rw [hstate.size]; omega)
      have hnew : ∀ k, at? hs k = some ((pre.length : Int) + 1) → False := by
        intro k hk; have := (hstate.isEnter _ _ hk).1; omega
      have hsz : (hs.push ((pre.length : Int) + 1)).size = hs.size + 1 := by simp
      -- the facts about the handlers do not depend on the `catch` block
      have hE : ∀ i k, at? (hs.push ((pre.length : Int) + 1)) i = some k →
          k < ((pre ++ [TCStmt.enter c]).length : Int) + 1 ∧ ∃ c, at? code k = some (.enter c) := by
        intro i k h
        rw [at?_push] at h; rw [hlen]
        split at h
        · cases h; exact ⟨by omega, c, hstmt⟩
        · have := hstate.isEnter i k h; exact ⟨by omega, this.2⟩
      have hI : ∀ i j k, at? (hs.push ((pre.length : Int) + 1)) i = some k →
          at? (hs.push ((pre.length : Int) + 1)) j = some k → i = j := by
        intro i j k h1 h2
        rw [at?_push] at h1 h2
        split at h1 <;> split at h2
        · omega
        · cases h1; exact (hnew _ h2).elim
        · cases h2; exact (hnew _ h1).elim
        · exact hstate.inj i j k h1 h2
      have hmono : ∀ i k, at? hs i = some k → at? (hs.push ((pre.length : Int) + 1)) i = some k := by
        intro i k h
        rw [at?_push]
        have := at?_range h
        rw [ite_eq_right (by omega)]; exact h
      have hlast : at? (hs.push ((pre.length : Int) + 1)) ((hs.size : Int) + 1) =
          some ((pre.length : Int) + 1) := by rw [at?_push]; simp
      have hcast : (((hs.push ((pre.length : Int) + 1)).size : Nat) : Int) = (hs.size : Int) + 1 := by
        rw [hsz]; simp
      obtain ⟨hat1, e1, z1, g1, -⟩ := aset_some ((hs.size : Int) + 1, (0 : Int)) hy
      by_cases hc0 : c = 0
      · subst hc0
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, pure, Except.pure, bind,
          Except.bind, hcast, e1]
        have := ih (pre ++ [.enter 0]) (some ⟨_, hat1⟩) hc'
          ⟨⟨z1.trans hstate.size, hE, hI, ?_, ?_, ?_⟩, _, _, hstmt⟩
        · rw [hlen] at this; exact this
        · rcases hstate.start with h | h
          · left; dsimp only; rw [g1, ite_eq_right (by omega)]; exact h
          · exact .inr h
        · intro k c' hk hs'
          rw [hlen] at hk
          dsimp only
          by_cases he : k = pre.length + 1
          · subst he; exact ⟨_, 0, hlast, by rw [g1, ite_eq_left rfl]⟩
          · obtain ⟨i, x, h1, h2⟩ := hstate.tryBlock k c' (by omega) hs'
            exact ⟨i, x, hmono _ _ h1, by rw [g1, ite_eq_right (by omega)]; exact h2⟩
        · intro k c' hk hs' hc'0
          rw [hlen] at hk
          dsimp only
          have he : k ≠ pre.length + 1 := by
            rintro rfl; rw [hstmt] at hs'; injection hs' with hs'; injection hs' with hs'; exact hc'0 hs'.symm
          obtain ⟨i, x, t, h0, h1, h2⟩ := hstate.catchBlock k c' (by omega) hs' hc'0
          exact ⟨i, x, t, h0, hmono _ _ h1, by
            rw [g1, ite_eq_right (own.catch_ne_try _ _ _ _ _ hs' hc'0 h0 hstmt)]; exact h2⟩
      · have hcb : (c != 0) = true := by simp [hc0]
        simp only [hcb, ite_true, target_eq]
        cases ht : startOf bbs c with
        | none =>
          exact ⟨rfl, _, c, hstmt, fun h => by
            obtain ⟨t, h1, -⟩ := h.2 hc0; rw [ht] at h1; cases h1⟩
        | some t =>
          have htry := own.catch_ne_try _ _ _ _ _ hstmt hc0 ht hstmt
          simp only [bind, Except.bind, hcast, e1]
          have ht0 : t ≠ 0 := startOf_ne_zero hbs hc0 ht
          · have htb : (t != 0) = true := by simp [ht0]
            simp only [htb, ite_true]
            cases h2 : at? hat1 t with
            | none =>
              rw [aset_none _ h2]
              exact ⟨rfl, _, c, hstmt, fun h => by
                obtain ⟨t', h1, h3⟩ := h.2 hc0
                rw [ht] at h1; cases h1
                exact at?_none h2 (by rw [z1, hstate.size]; exact h3)⟩
            | some y2 =>
              obtain ⟨hat2, e2, z2, g2, -⟩ := aset_some ((0 : Int), (hs.size : Int) + 1) h2
              rw [e2]
              have := ih (pre ++ [.enter c]) (some ⟨_, hat2⟩) hc'
                ⟨⟨(z2.trans z1).trans hstate.size, hE, hI, ?_, ?_, ?_⟩, _, _, hstmt⟩
              · rw [hlen] at this; exact this
              · rcases hstate.start with h | h
                · left; dsimp only
                  rw [g2, ite_eq_right (by
                    intro h1; subst h1; exact own.catch_ne_start _ _ hstmt hc0 ht),
                    g1, ite_eq_right (by omega)]
                  exact h
                · exact .inr h
              · intro k c' hk hs'
                rw [hlen] at hk
                dsimp only
                have hnt : k + 1 ≠ t := fun h => own.catch_ne_try _ _ _ _ _ hstmt hc0 ht hs' h.symm
                by_cases he : k = pre.length + 1
                · subst he
                  exact ⟨_, 0, hlast, by rw [g2, ite_eq_right hnt, g1, ite_eq_left rfl]⟩
                · obtain ⟨i, x, h1, h3⟩ := hstate.tryBlock k c' (by omega) hs'
                  exact ⟨i, x, hmono _ _ h1, by
                    rw [g2, ite_eq_right hnt, g1, ite_eq_right (by omega)]; exact h3⟩
              · intro k c' hk hs' hc'0
                rw [hlen] at hk
                dsimp only
                by_cases he : k = pre.length + 1
                · subst he
                  rw [hstmt] at hs'
                  injection hs' with hs'; injection hs' with hs'; subst hs'
                  exact ⟨_, 0, t, ht, hlast, by rw [g2, ite_eq_left rfl]⟩
                · obtain ⟨i, x, t', h0, h1, h3⟩ := hstate.catchBlock k c' (by omega) hs' hc'0
                  refine ⟨i, x, t', h0, hmono _ _ h1, ?_⟩
                  have hne' : t' ≠ t := by
                    rintro rfl; exact he (own.catch_inj _ _ _ _ _ hs' hc'0 h0 hstmt hc0 ht)
                  rw [g2, ite_eq_right hne', g1,
                    ite_eq_right (own.catch_ne_try _ _ _ _ _ hs' hc'0 h0 hstmt)]
                  exact h3

end JuliaLean.Proofs.Compiler.src.inferencestate
