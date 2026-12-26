import JuliaLean.Proofs.Compiler.src.inferencestate.Worklist
import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Steps

/-!
Phase 2 of the slow path: which statements it visits again. What the def-use map lists is visited.
The map itself can miss uses (`compiler-inferencestate-defuse-kill-loses-uses`,
`compiler-irinterp-scan-once`), and phase 2 does not start with every changed statement
(`compiler-irinterp-fixpoint`).
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.irinterp

open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.irinterp
open JuliaLean.Compiler.inferencestate JuliaLean.Proofs.Compiler.src.inferencestate

/-- `converge` with a log: the statements that were visited, each with the uses that were put on
the worklist after the visit. -/
def loggedConverge (I : Interp) : Nat → BSBMP → IRSV → List (Int × List Int) →
    JM (IRSV × List (Int × List Int))
  | 0, stmtIp, s, log => do
    if (← stmtIp.isempty).1 then return (s, log) else outOfBudget
  | fuel + 1, stmtIp, s, log => do
    let (empty, stmtIp) ← stmtIp.isempty
    if empty then return (s, log)
    let (idx, stmtIp) ← stmtIp.popfirst
    let (again, s) ← s.reprocess I idx none
    let uses ← if again then s.tpdum.uses idx else pure []
    loggedConverge I fuel (stmtIp.append uses) s (log ++ [(idx, uses)])

/-- The def-use map only names the statements 1 to `n`. A 0 is a free slot. -/
def UsesInRange (n : Int) (t : TPDUM) : Prop := ∀ x ∈ t.data.toList, x = 0 ∨ 1 ≤ x ∧ x ≤ n

/-- When phase 2 ends, it has visited every statement that was on the worklist at the start, and
after each visit that asked for it, every use of that statement that the def-use map lists. The last
statement, `n`, is the one exception: the worklist can lose its greatest element. -/
def UsesVisited : Prop :=
  ∀ (I : Interp) (fuel : Nat) (n : Int) (stmtIp : BSBMP) (s s' : IRSV), 0 ≤ n → Built n stmtIp →
    UsesInRange n s.tpdum → converge I fuel stmtIp s = .ok s' →
    ∃ log, loggedConverge I fuel stmtIp s [] = .ok (s', log) ∧
      (∀ x, Holds stmtIp x → x ≠ n → x ∈ log.map (·.1)) ∧
      ∀ pre idx uses post, log = pre ++ (idx, uses) :: post → ∀ u ∈ uses, u ≠ n → u ∈ post.map (·.1)

/-- The log changes nothing: `converge` gives the same result with it. -/
theorem converge_logged {I : Interp} : ∀ {fuel : Nat} {ip : BSBMP} {s s' : IRSV} (log : List (Int × List Int)),
    converge I fuel ip s = .ok s' → ∃ log', loggedConverge I fuel ip s log = .ok (s', log')
  | 0, ip, s, s', log, h => by
    simp only [converge] at h
    obtain ⟨r, h1, h⟩ := bok.mp h
    split at h
    · rename_i hr
      cases pok.mp h
      exact ⟨log, by simp only [loggedConverge, h1, bind, Except.bind, hr, ite_true]; rfl⟩
    · exact (nok h).elim
  | fuel + 1, ip, s, s', log, h => by
    simp only [converge, convergeStep] at h
    obtain ⟨r, h1, h⟩ := bok.mp h
    obtain ⟨⟨e, ip1⟩, h2, h1⟩ := bok.mp h1
    split at h1
    · rename_i he
      dsimp only at he
      cases pok.mp h1
      cases pok.mp h
      exact ⟨log, by simp only [loggedConverge, h2, bind, Except.bind, he, ite_true]; rfl⟩
    · rename_i he
      dsimp only at he
      obtain ⟨⟨idx, ip2⟩, h3, h1⟩ := bok.mp h1
      obtain ⟨⟨again, s1⟩, h4, h1⟩ := bok.mp h1
      split at h1
      · rename_i ha
        dsimp only at ha
        obtain ⟨us, h5, h1⟩ := bok.mp h1
        cases pok.mp h1
        obtain ⟨log', h6⟩ := converge_logged (log ++ [(idx, us)]) h
        exact ⟨log', by
          rw [← h6]
          simp only [loggedConverge, h2, h3, h4, bind, Except.bind, he, ha, ite_true, h5]
          rfl⟩
      · rename_i ha
        dsimp only at ha
        cases pok.mp h1
        obtain ⟨log', h6⟩ := converge_logged (log ++ [(idx, [])]) h
        exact ⟨log', by
          rw [← h6]
          simp only [loggedConverge, h2, h3, h4, bind, Except.bind, he, ha]
          rfl⟩

/-! ## The def-use map -/

theorem mem_mapM {α β : Type} {f : α → JM β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
    ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h => by simp only [List.mapM_nil] at h; cases pok.mp h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := bok.mp h
    obtain ⟨ys', h2, h⟩ := bok.mp h
    cases pok.mp h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, by simp, h1⟩
    · obtain ⟨a, ha, h3⟩ := mem_mapM h2 z hz
      exact ⟨a, by simp [ha], h3⟩

theorem countUses_spec (data : Array Int) : ∀ (l : List Int) (c : Int), countUses data l = .ok c →
    ∀ j : Nat, (j : Int) < c → ∃ i x, l[j]? = some i ∧ aget data i = .ok x ∧ x ≠ 0
  | [], c, h => by simp only [countUses] at h; cases pok.mp h; intro j hj; omega
  | i :: l, c, h => by
    simp only [countUses] at h
    obtain ⟨x, h1, h⟩ := bok.mp h
    split at h
    · cases pok.mp h; intro j hj; omega
    · rename_i hx
      obtain ⟨c', h2, h⟩ := bok.mp h
      cases pok.mp h
      intro j hj
      cases j with
      | zero => exact ⟨i, x, rfl, h1, by simpa using hx⟩
      | succ j =>
        obtain ⟨i', x', h3, h4⟩ := countUses_spec data l c' h2 j (by omega)
        exact ⟨i', x', by simpa using h3, h4⟩

theorem mem_of_aget {data : Array Int} {i x : Int} (h : aget data i = .ok x) : x ∈ data.toList := by
  have h := aget_iff.mp h
  unfold at? at h
  split at h
  · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)
  · cases h

theorem uses_mem {t : TPDUM} {d : Int} {us : List Int} (h : t.uses d = .ok us) :
    ∀ u ∈ us, u ≠ 0 ∧ u ∈ t.data.toList := by
  simp only [TPDUM.uses] at h
  obtain ⟨v, h1, h⟩ := bok.mp h
  simp only [TPDUM.getindex] at h1
  split at h1
  · obtain ⟨_, h1, -⟩ := bok.mp h1; exact (nok h1).elim
  · obtain ⟨⟨first, last⟩, -, h1⟩ := bok.mp h1
    obtain ⟨c, h2, h1⟩ := bok.mp h1
    cases pok.mp h1
    intro u hu
    obtain ⟨i, hi, h3⟩ := mem_mapM h u hu
    rw [mem_irange] at hi
    obtain ⟨i', x, h4, h5, h6⟩ := countUses_spec _ _ _ h2 (i - 1).toNat (by dsimp only at hi; omega)
    have e : i' = first + i - 1 := by
      simp only [irange, List.getElem?_map, Option.map_eq_some_iff] at h4
      obtain ⟨k, h7, rfl⟩ := h4
      have := List.getElem?_eq_some_iff.mp h7
      obtain ⟨h8, h9⟩ := this
      rw [List.getElem_range] at h9
      omega
    simp only [TPView.getindex, ← e, h5] at h3
    have h3 : u = x := by
      repeat' split at h3
      all_goals first | exact (nok h3).elim | exact (pok.mp h3).symm | cases ‹_ = _›; exact (pok.mp h3).symm
    subst h3
    exact ⟨h6, mem_of_aget h5⟩

theorem range_aset {n v i : Int} {a b : Array Int} (h : aset a i v = .ok b) (hv : v = 0 ∨ 1 ≤ v ∧ v ≤ n)
    (ha : ∀ x ∈ a.toList, x = 0 ∨ 1 ≤ x ∧ x ≤ n) : ∀ x ∈ b.toList, x = 0 ∨ 1 ≤ x ∧ x ≤ n := by
  unfold aset at h
  split at h
  · cases pok.mp h
    intro x hx
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact ha x hx
    · exact hv
  · exact (nok h).elim

theorem shiftUses_range {n last : Int} : ∀ (fuel : Nat) (idx : Int) (a : Array Int) (r : Int × Array Int),
    shiftUses last fuel idx a = .ok r → (∀ x ∈ a.toList, x = 0 ∨ 1 ≤ x ∧ x ≤ n) →
    ∀ x ∈ r.2.toList, x = 0 ∨ 1 ≤ x ∧ x ≤ n
  | 0, idx, a, r, h, ha => by
    simp only [shiftUses] at h
    split at h
    · exact (nok h).elim
    · cases pok.mp h; exact ha
  | fuel + 1, idx, a, r, h, ha => by
    simp only [shiftUses] at h
    split at h
    · obtain ⟨x, h1, h⟩ := bok.mp h
      split at h
      · cases pok.mp h; exact ha
      · obtain ⟨b, h2, h⟩ := bok.mp h
        exact shiftUses_range fuel _ b r h (range_aset h2 (ha x (mem_of_aget h1)) ha)
    · cases pok.mp h; exact ha

theorem kill_range {n d use : Int} {t t' : TPDUM} (h : t.kill! d use = .ok t') (ht : UsesInRange n t) :
    UsesInRange n t' := by
  simp only [TPDUM.kill!] at h
  split at h
  · obtain ⟨_, -, h⟩ := bok.mp h
    obtain ⟨_, -, h⟩ := bok.mp h
    cases pok.mp h; exact ht
  · obtain ⟨⟨first, last⟩, -, h⟩ := bok.mp h
    obtain ⟨o, -, h⟩ := bok.mp h
    split at h
    · exact (nok h).elim
    · obtain ⟨⟨idx, data⟩, h1, h⟩ := bok.mp h
      obtain ⟨b, h2, h⟩ := bok.mp h
      cases pok.mp h
      exact range_aset h2 (.inl rfl) (shiftUses_range _ _ _ _ h1 ht)

theorem updatePhis_tpdum (frm : Int) : ∀ (l : List Int) (s s' : IRSV), updatePhis frm l s = .ok s' →
    s'.tpdum = s.tpdum
  | [], s, s', h => by simp only [updatePhis] at h; cases pok.mp h; rfl
  | i :: l, s, s', h => by
    simp only [updatePhis] at h
    obtain ⟨inst, -, h⟩ := bok.mp h
    split at h
    · cases pok.mp h; rfl
    · split at h
      · split at h
        · obtain ⟨ir, -, h⟩ := bok.mp h
          have := updatePhis_tpdum frm l _ _ h; exact this
        · exact updatePhis_tpdum frm l _ _ h
      · exact updatePhis_tpdum frm l _ _ h

theorem runKillLog_tpdum (preds : Blocks) (frm to : Int) : ∀ (l : List KillEvent) (dead : List Int)
    (s s' : IRSV), runKillLog preds frm to l dead s = .ok s' → s'.tpdum = s.tpdum
  | [], _, s, s', h => by simp only [runKillLog] at h; cases pok.mp h; rfl
  | .block b :: l, dead, s, s', h => by
    simp only [runKillLog] at h
    obtain ⟨ir, -, h⟩ := bok.mp h
    have := runKillLog_tpdum preds frm to l _ _ _ h; exact this
  | .edge f t :: l, dead, s, s', h => by
    simp only [runKillLog] at h
    obtain ⟨tb, -, h⟩ := bok.mp h
    obtain ⟨m, h2, h⟩ := bok.mp h
    rw [runKillLog_tpdum preds frm to l _ _ _ h]
    unfold updatePhi at h2
    split at h2
    · simp only [bok, mok] at h2
      obtain ⟨_, ⟨ir, -, rfl⟩, b, -, h2⟩ := h2
      have := updatePhis_tpdum _ _ _ _ h2; exact this
    · simp only [bok, pok] at h2
      obtain ⟨_, rfl, b, -, h2⟩ := h2
      exact updatePhis_tpdum _ _ _ _ h2

theorem killEdge_tpdum {s s' : IRSV} {frm to : Int} (h : s.killEdge frm to = .ok s') : s'.tpdum = s.tpdum := by
  simp only [IRSV.killEdge] at h
  obtain ⟨_, -, h⟩ := bok.mp h
  obtain ⟨k, -, h⟩ := bok.mp h
  have := runKillLog_tpdum _ _ _ _ _ _ _ h; exact this

theorem modify_tpdum {s s' : IRSV} {idx : Int} {f : Inst → Inst} (h : s.modify idx f = .ok s') :
    s'.tpdum = s.tpdum := by
  obtain ⟨ir, -, rfl⟩ := IRSV_modify_ok h; rfl

theorem refineType_tpdum {I : Interp} {s s' : IRSV} {idx : Int} {rt : Ty} {b : Bool}
    (h : s.refineType I idx rt = .ok (b, s')) : s'.tpdum = s.tpdum := by
  simp only [IRSV.refineType] at h
  obtain ⟨inst, -, h⟩ := bok.mp h
  split at h
  · split at h
    · obtain ⟨m, h1, h⟩ := bok.mp h; cases pok.mp h; exact modify_tpdum h1
    · cases pok.mp h; rfl
  · split at h
    · obtain ⟨m, h1, h⟩ := bok.mp h
      split at h
      · obtain ⟨m', h2, h⟩ := bok.mp h; cases pok.mp h
        exact (modify_tpdum h2).trans (modify_tpdum h1)
      · cases pok.mp h; exact modify_tpdum h1
    · split at h
      · obtain ⟨m, h1, h⟩ := bok.mp h; cases pok.mp h; exact modify_tpdum h1
      · cases pok.mp h; rfl

theorem branch_tpdum {s s2 s' : IRSV} {idx bb d : Int} {cv b : Bool} (h1 : s.modify idx (Inst.addFlag · IR_FLAG_NOTHROW) = .ok s2)
    (h : (if cv = true then (do
        let s ← s2.modify idx fun inst => { inst with stmt := .nothing }
        return (true, ← s.killEdge bb d))
      else (do
        let s ← s2.modify idx fun inst => { inst with stmt := .goto d }
        return (true, ← s.killEdge bb (bb + 1))) : JM (Bool × IRSV)) = .ok (b, s')) : s'.tpdum = s.tpdum := by
  split at h <;>
  · obtain ⟨m, h2, h⟩ := bok.mp h
    obtain ⟨m', h3, h⟩ := bok.mp h
    cases pok.mp h
    exact (killEdge_tpdum h3).trans ((modify_tpdum h2).trans (modify_tpdum h1))

theorem reprocess_range {I : Interp} {n : Int} {s s' : IRSV} {idx : Int} {bb : Option Int} {b : Bool}
    (h : s.reprocess I idx bb = .ok (b, s')) (ht : UsesInRange n s.tpdum) : UsesInRange n s'.tpdum := by
  have refine_ : ∀ {s1 : IRSV} {rt}, s1.tpdum = s.tpdum → s1.refineType I idx rt = .ok (b, s') →
      UsesInRange n s'.tpdum := fun e h => by rw [refineType_tpdum h, e]; exact ht
  simp only [IRSV.reprocess] at h
  obtain ⟨inst, -, h⟩ := bok.mp h
  split at h
  · obtain ⟨t, -, h⟩ := bok.mp h
    split at h
    · split at h
      · simp only [bok, mok] at h
        obtain ⟨s1, ⟨t, h0, rfl⟩, h⟩ := h
        have ht := kill_range h0 ht
        split at h <;>
        · obtain ⟨bb', -, h⟩ := bok.mp h
          obtain ⟨s2, h1, h⟩ := bok.mp h
          rw [branch_tpdum h1 h]; exact ht
      · simp only [bok, pok] at h
        obtain ⟨s1, rfl, h⟩ := h
        split at h <;>
        · obtain ⟨bb', -, h⟩ := bok.mp h
          obtain ⟨s2, h1, h⟩ := bok.mp h
          rw [branch_tpdum h1 h]; exact ht
    · cases pok.mp h; exact ht
  · obtain ⟨tys, -, h⟩ := bok.mp h
    obtain ⟨⟨rt, fl⟩, -, h⟩ := bok.mp h
    obtain ⟨s1, h1, h⟩ := bok.mp h
    exact refine_ (modify_tpdum h1) h
  · obtain ⟨t, -, h⟩ := bok.mp h
    split at h
    · cases pok.mp h; exact ht
    · obtain ⟨m, h1, h⟩ := bok.mp h
      cases pok.mp h; rw [modify_tpdum h1]; exact ht
    · exact refine_ rfl h
  · cases pok.mp h; exact ht
  · obtain ⟨rt, -, h⟩ := bok.mp h; exact refine_ rfl h
  · obtain ⟨rt, -, h⟩ := bok.mp h; exact refine_ rfl h
  · exact (nok h).elim
  · cases pok.mp h; exact ht
  · cases pok.mp h; exact ht
  · cases pok.mp h; exact ht
  · obtain ⟨rt, -, h⟩ := bok.mp h; exact refine_ rfl h
  · split at h
    · cases pok.mp h; exact ht
    · obtain ⟨rt, -, h⟩ := bok.mp h; exact refine_ rfl h
  · exact (nok h).elim

/-! ## The loop -/

theorem append_good {n : Int} : ∀ (us : List Int) (ip : BSBMP), Good n ip → (∀ u ∈ us, 1 ≤ u ∧ u ≤ n) →
    Good n (ip.append us) ∧ (∀ y, Holds ip y → y ≠ n → Holds (ip.append us) y) ∧
    ∀ u ∈ us, u ≠ n → Holds (ip.append us) u
  | [], ip, g, _ => ⟨g, fun _ h _ => h, by simp⟩
  | u :: us, ip, g, hu => by
    have h1 := hu u (by simp)
    obtain ⟨g1, h2, h3⟩ := g.push h1.1 h1.2
    obtain ⟨g2, h4, h5⟩ := append_good us (ip.push u) g1 fun v hv => hu v (by simp [hv])
    refine ⟨g2, fun y hy hn => h4 y (h3 y hy hn) hn, fun v hv hn => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h4 v h2 hn
    · exact h5 v hv hn

/-- Every statement that has to be visited is on the worklist, or later in the log. -/
structure LoopInv (n : Int) (ip0 ip : BSBMP) (log : List (Int × List Int)) : Prop where
  good : Good n ip
  start : ∀ x, Holds ip0 x → x ≠ n → Holds ip x ∨ x ∈ log.map (·.1)
  uses : ∀ pre idx us post, log = pre ++ (idx, us) :: post → ∀ u ∈ us, u ≠ n →
    Holds ip u ∨ u ∈ post.map (·.1)

theorem loop_spec {I : Interp} {n : Int} (hn : 0 ≤ n) {ip0 : BSBMP} : ∀ (fuel : Nat) (ip : BSBMP) (s s' : IRSV)
    (log log' : List (Int × List Int)), LoopInv n ip0 ip log → UsesInRange n s.tpdum →
    loggedConverge I fuel ip s log = .ok (s', log') →
    ∃ ip', LoopInv n ip0 ip' log' ∧ ∀ x, ¬ Holds ip' x
  | 0, ip, s, s', log, log', J, _, h => by
    simp only [loggedConverge] at h
    obtain ⟨r, q, e, -, h1, -⟩ := J.good.isempty hn
    rw [e] at h
    obtain ⟨_, h2, h⟩ := bok.mp h
    cases h2
    split at h
    · rename_i hr; cases pok.mp h; exact ⟨ip, J, h1.mp hr⟩
    · exact (nok h).elim
  | fuel + 1, ip, s, s', log, log', J, ht, h => by
    simp only [loggedConverge] at h
    obtain ⟨r, q, e, g, h1, h2⟩ := J.good.isempty hn
    rw [e] at h
    obtain ⟨_, h3, h⟩ := bok.mp h
    cases h3
    split at h
    · rename_i hr; cases pok.mp h; exact ⟨ip, J, h1.mp hr⟩
    · obtain ⟨⟨m, q2⟩, h3, h⟩ := bok.mp h
      obtain ⟨⟨again, s1⟩, h4, h⟩ := bok.mp h
      obtain ⟨g2, h5⟩ : Good n q2 ∧ ∀ x, Holds q2 x ↔ Holds q x ∧ x ≠ m := by
        rcases g.popfirst hn with ⟨-, h6⟩ | ⟨m', s2, h6, h7, -, -, h8⟩
        · rw [h6] at h3; cases h3
        · rw [h6] at h3; cases h3; exact ⟨h7, h8⟩
      have ht1 := reprocess_range h4 ht
      have step : ∀ us : List Int, (∀ u ∈ us, 1 ≤ u ∧ u ≤ n) →
          LoopInv n ip0 (q2.append us) (log ++ [(m, us)]) := by
        intro us hus
        obtain ⟨a1, a2, a3⟩ := append_good us q2 g2 hus
        have move : ∀ x, x ≠ n → Holds ip x → Holds (q2.append us) x ∨ x = m := by
          intro x hx h
          by_cases hm : x = m
          · exact .inr hm
          · exact .inl (a2 x ((h5 x).mpr ⟨(h2 x).mpr h, hm⟩) hx)
        refine ⟨a1, fun x hx hxn => ?_, fun pre idx us' post he u hu hun => ?_⟩
        · rw [List.map_append, List.mem_append]
          rcases J.start x hx hxn with h | h
          · exact (move x hxn h).imp id fun e => .inr (by simp [e])
          · exact .inr (.inl h)
        · rcases List.append_eq_append_iff.mp he with ⟨a', h6, h7⟩ | ⟨c', h6, h7⟩
          · cases a' with
            | nil =>
              simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h7
              obtain ⟨⟨-, rfl⟩, rfl⟩ := h7
              exact .inl (a3 u hu hun)
            | cons a0 a' => simp at h7
          · cases c' with
            | nil =>
              simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h7
              obtain ⟨⟨-, rfl⟩, rfl⟩ := h7
              exact .inl (a3 u hu hun)
            | cons c0 c' =>
              simp only [List.cons_append, List.cons.injEq] at h7
              obtain ⟨rfl, rfl⟩ := h7
              rw [List.map_append, List.mem_append]
              rcases J.uses pre idx us' c' h6 u hu hun with h | h
              · exact (move u hun h).imp id fun e => .inr (by simp [e])
              · exact .inr (.inl h)
      split at h
      · obtain ⟨us, h6, h⟩ := bok.mp h
        have hus : ∀ u ∈ us, 1 ≤ u ∧ u ≤ n := by
          intro u hu
          obtain ⟨h7, h8⟩ := uses_mem h6 u hu
          exact (ht1 u h8).resolve_left h7
        exact loop_spec hn fuel _ s1 s' _ log' (step us hus) ht1 h
      · obtain ⟨us, h6, h⟩ := bok.mp h
        cases pok.mp h6
        exact loop_spec hn fuel _ s1 s' _ log' (step [] (by simp)) ht1 h

theorem usesVisited : UsesVisited := by
  intro I fuel n ip s s' hn hb ht h
  obtain ⟨log, h1⟩ := converge_logged [] h
  obtain ⟨ip', J, h2⟩ := loop_spec (ip0 := ip) hn fuel ip s s' [] log
    ⟨hb.good hn, fun _ h _ => .inl h, by simp⟩ ht h1
  exact ⟨log, h1, fun x hx hxn => (J.start x hx hxn).resolve_left (h2 x),
    fun pre idx us post he u hu hun => (J.uses pre idx us post he u hu hun).resolve_left (h2 u)⟩

end JuliaLean.Proofs.Compiler.src.ssair.irinterp
