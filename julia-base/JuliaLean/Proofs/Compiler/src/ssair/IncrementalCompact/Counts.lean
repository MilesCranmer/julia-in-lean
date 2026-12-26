import JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact.Checks

/-!
General facts about the use counts: `count_added_node!` adds and `kill_current_uses!` subtracts
the uses of a statement, and `compact[ssa] = stmt` keeps exact counts exact.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR

/-- `a[i]`, or 0 out of bounds. -/
def cnt (a : Array Int) (i : Int) : Int := a.toList.getD (i - 1).toNat 0

theorem aget_inv {α : Type} {a : Array α} {i : Int} {x : α} (h : aget a i = .ok x) :
    1 ≤ i ∧ (i - 1).toNat < a.size ∧ a.toList[(i - 1).toNat]? = some x := by
  unfold aget at h
  split at h
  · rename_i hi
    cases h
    exact ⟨hi.1, hi.2, by simp⟩
  · cases h

theorem aset_inv {α : Type} {a b : Array α} {i : Int} {x : α} (h : aset a i x = .ok b) :
    1 ≤ i ∧ (i - 1).toNat < a.size ∧ b.toList = a.toList.set (i - 1).toNat x := by
  unfold aset at h
  split at h
  · rename_i hi
    cases h
    exact ⟨hi.1, hi.2, by simp⟩
  · cases h

theorem bind_inv {α β : Type} {x : JM α} {f : α → JM β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem bump_inv {a b : Array Int} {i d : Int} (h : bump a i d = .ok b) :
    1 ≤ i ∧ b.size = a.size ∧ ∀ j, 1 ≤ j → cnt b j = cnt a j + if j = i then d else 0 := by
  obtain ⟨x, hx, h⟩ := bind_inv h
  obtain ⟨h1, h2, h3⟩ := aget_inv hx
  obtain ⟨_, _, h4⟩ := aset_inv h
  refine ⟨h1, by simpa using congrArg List.length h4, fun j hj => ?_⟩
  unfold cnt
  rw [h4, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : j = i
  · subst e
    simp only [h3, ite_true, Option.getD_some, Array.length_toList, h2]
  · have : (i - 1).toNat ≠ (j - 1).toNat := by omega
    simp only [e, this, ite_false, Int.add_zero]

/-- `c'` is `c` with `f` added to the counts. -/
def Delta (c c' : Compact) (f : Opnd → Int) : Prop :=
  ∃ u n, c' = { c with usedSsas := u, newNewUsedSsas := n } ∧
    u.size = c.usedSsas.size ∧ n.size = c.newNewUsedSsas.size ∧
    (∀ j, 1 ≤ j → cnt u j = cnt c.usedSsas j + f (.ssa j)) ∧
    ∀ j, 1 ≤ j → cnt n j = cnt c.newNewUsedSsas j + f (.new (-j))

theorem Delta.zero (c : Compact) (f : Opnd → Int) (h1 : ∀ j, 1 ≤ j → f (.ssa j) = 0)
    (h2 : ∀ j, 1 ≤ j → f (.new (-j)) = 0) : Delta c c f :=
  ⟨c.usedSsas, c.newNewUsedSsas, rfl, rfl, rfl, fun j hj => by simp [h1 j hj],
    fun j hj => by simp [h2 j hj]⟩

theorem Delta.trans {c c' c'' : Compact} {f g : Opnd → Int} (h : Delta c c' f) (h' : Delta c' c'' g) :
    Delta c c'' (fun v => f v + g v) := by
  obtain ⟨u, n, rfl, a1, a2, a3, a4⟩ := h
  obtain ⟨u', n', rfl, b1, b2, b3, b4⟩ := h'
  refine ⟨u', n', rfl, b1.trans a1, b2.trans a2, fun j hj => ?_, fun j hj => ?_⟩
  · rw [b3 j hj, a3 j hj]; exact Int.add_assoc ..
  · rw [b4 j hj, a4 j hj]; exact Int.add_assoc ..

/-- `d` for `val` itself and 0 for every other operand. -/
def one (val : Opnd) (d : Int) (v : Opnd) : Int := if v = val then d else 0

theorem st_bind_inv {α β : Type} {x : CM α} {f : α → CM β} {c c' : Compact} {b : β}
    (h : (x >>= f) c = .ok (b, c')) : ∃ a c₁, x c = .ok (a, c₁) ∧ f a c₁ = .ok (b, c') := by
  obtain ⟨⟨a, c₁⟩, h1, h2⟩ := bind_inv (x := x c) (f := fun p => f p.1 p.2) h
  exact ⟨a, c₁, h1, h2⟩

theorem jassert_inv {b : Bool} {c c' : Compact} {u : Unit} (h : jassert b c = .ok (u, c')) :
    b = true ∧ c = c' := by
  cases b
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem lift_inv {α : Type} {x : JM α} {c c' : Compact} {a : α}
    (h : (liftM x : CM α) c = .ok (a, c')) : x = .ok a ∧ c = c' := by
  cases x with
  | error e => cases h
  | ok b => cases h; exact ⟨rfl, rfl⟩

theorem bumpUsed_inv {c c' : Compact} {i d : Int} {u : Unit} (h : bumpUsed i d c = .ok (u, c')) :
    Delta c c' (one (.ssa i) d) := by
  obtain ⟨_, _, h0, h⟩ := st_bind_inv h
  cases h0
  obtain ⟨a, _, h0, h⟩ := st_bind_inv h
  obtain ⟨ha, rfl⟩ := lift_inv h0
  cases h
  obtain ⟨_, h2, h3⟩ := bump_inv ha
  exact ⟨a, _, rfl, h2, rfl, fun j hj => by simp [h3 j hj, one], fun j hj => by simp [one]⟩

theorem bumpNewNew_inv {c c' : Compact} {i d : Int} {u : Unit} (h : bumpNewNew i d c = .ok (u, c')) :
    Delta c c' (one (.new (-i)) d) := by
  obtain ⟨_, _, h0, h⟩ := st_bind_inv h
  cases h0
  obtain ⟨a, _, h0, h⟩ := st_bind_inv h
  obtain ⟨ha, rfl⟩ := lift_inv h0
  cases h
  obtain ⟨_, h2, h3⟩ := bump_inv ha
  exact ⟨_, a, rfl, rfl, h2, fun j hj => by simp [one],
    fun j hj => by simp [h3 j hj, one, Int.neg_inj]⟩

theorem countAddedVal_inv {val : Opnd} {c c' : Compact} {b : Bool}
    (h : countAddedVal val c = .ok (b, c')) : Delta c c' (one val 1) := by
  cases val with
  | ssa id =>
    obtain ⟨_, _, h1, h2⟩ := st_bind_inv h
    cases h2; exact bumpUsed_inv h1
  | new id =>
    obtain ⟨_, _, h1, h2⟩ := st_bind_inv h
    obtain ⟨_, _, h2, h3⟩ := st_bind_inv h2
    obtain ⟨_, rfl⟩ := jassert_inv h1
    cases h3; simpa using bumpNewNew_inv h2
  | _ => cases h; exact .zero _ _ (fun _ _ => by simp [one]) (fun _ _ => by simp [one])

theorem killCurrentUse_inv {val : Opnd} {c c' : Compact} {u : Unit}
    (h : killCurrentUse val c = .ok (u, c')) : Delta c c' (one val (-1)) := by
  cases val with
  | ssa id =>
    obtain ⟨_, _, a1, h1⟩ := st_bind_inv h
    cases a1
    obtain ⟨_, _, a2, h2⟩ := st_bind_inv h1
    obtain ⟨_, rfl⟩ := lift_inv a2
    obtain ⟨_, _, a3, h3⟩ := st_bind_inv h2
    obtain ⟨_, rfl⟩ := jassert_inv a3
    exact bumpUsed_inv h3
  | new id =>
    obtain ⟨_, _, a0, h0⟩ := st_bind_inv h
    obtain ⟨_, rfl⟩ := jassert_inv a0
    obtain ⟨_, _, a1, h1⟩ := st_bind_inv h0
    cases a1
    obtain ⟨_, _, a2, h2⟩ := st_bind_inv h1
    obtain ⟨_, rfl⟩ := lift_inv a2
    obtain ⟨_, _, a3, h3⟩ := st_bind_inv h2
    obtain ⟨_, rfl⟩ := jassert_inv a3
    simpa using bumpNewNew_inv h3
  | _ => cases h; exact .zero _ _ (fun _ _ => by simp [one]) (fun _ _ => by simp [one])

theorem count_cons (val : Opnd) (l : List Opnd) (v : Opnd) :
    (((val :: l).count v : Nat) : Int) = one val 1 v + (l.count v : Nat) := by
  rw [List.count_cons]
  by_cases h : v = val
  · subst h; simp [one]; omega
  · have : ¬ val = v := fun e => h e.symm
    simp [one, h, this]

/-- `count_added_node!` adds the number of uses in the statement. -/
theorem countAddedNode_inv {s : IR.Stmt} {c c' : Compact} {b : Bool}
    (h : countAddedNode s c = .ok (b, c')) : Delta c c' (fun v => (s.ops.count v : Nat)) := by
  unfold countAddedNode at h
  generalize s.ops = l at h ⊢
  revert h
  generalize false = b0
  induction l generalizing c b0 with
  | nil => intro h; cases h; exact .zero _ _ (fun _ _ => by simp) (fun _ _ => by simp)
  | cons val l ih =>
    intro h
    rw [List.foldlM_cons] at h
    obtain ⟨_, _, h1, h2⟩ := st_bind_inv h
    obtain ⟨_, _, h1, h3⟩ := st_bind_inv h1
    cases h3
    have := (countAddedVal_inv h1).trans (ih _ h2)
    simpa only [← count_cons] using this

/-- `kill_current_uses!` subtracts it. -/
theorem killCurrentUses_inv {s : IR.Stmt} {c c' : Compact} {u : Unit}
    (h : killCurrentUses s c = .ok (u, c')) : Delta c c' (fun v => -(s.ops.count v : Nat)) := by
  unfold killCurrentUses at h
  generalize s.ops = l at h ⊢
  induction l generalizing c with
  | nil => cases h; exact .zero _ _ (fun _ _ => by simp) (fun _ _ => by simp)
  | cons val l ih =>
    change (killCurrentUse val >>= fun _ => l.forM killCurrentUse) c = _ at h
    obtain ⟨_, _, h1, h2⟩ := st_bind_inv h
    have := (killCurrentUse_inv h1).trans (ih h2)
    have e : (fun v => -(((val :: l).count v : Nat) : Int)) =
        fun v => one val (-1) v + -((l.count v : Nat) : Int) := by
      funext v; rw [count_cons]; unfold one; split <;> omega
    rw [e]; exact this

/-! ## `compact[ssa] = stmt` -/

/-- The counts are the numbers of uses in the compacted statements and the new nodes. -/
def ExactCounts (c : Compact) : Prop :=
  (∀ j : Int, 1 ≤ j → j ≤ c.usedSsas.size → cnt c.usedSsas j = usesIn (compacted c) (.ssa j)) ∧
  ∀ j : Int, 1 ≤ j → j ≤ c.newNewUsedSsas.size → cnt c.newNewUsedSsas j = usesIn (compacted c) (.new (-j))

def slotUses (v : Opnd) (o : Option Inst) : Int := match o with
  | some i => (i.stmt.ops.count v : Nat)
  | none => 0

theorem usesIn_compacted (c : Compact) (v : Opnd) : usesIn (compacted c) v =
    ((c.result.toList.take (c.resultIdx - 1).toNat).map (slotUses v)).sum +
      (c.newNewNodes.toList.map fun n => ((n.inst.stmt.ops.count v : Nat) : Int)).sum := by
  unfold usesIn compacted
  rw [List.map_append, List.sum_append]
  congr 1
  · generalize List.take _ _ = l
    induction l with
    | nil => rfl
    | cons o l ih => cases o <;> simp_all [slotUses]
  · simp [Function.comp_def]

theorem sum_set {α : Type} (f : α → Int) (l : List α) (k : Nat) (x y : α) (h : l[k]? = some x) :
    ((l.set k y).map f).sum = (l.map f).sum - f x + f y := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    cases k with
    | zero => simp at h; subst h; simp; omega
    | succ k =>
      have := ih k (by simpa using h)
      rw [List.set_cons_succ, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, this]; omega

/-- `setindex!(compact, v, ssa)` keeps the counts exact, for `SSAValue` and `NewSSAValue`. -/
def SetKeepsCounts : Prop := ∀ (ssa : Opnd) (v : IR.Stmt) (c c' : Compact) (u : Unit),
  ExactCounts c → setSSA ssa v c = .ok (u, c') → ExactCounts c'

theorem exact_of_delta {c c' : Compact} {old v : IR.Stmt} (h : ExactCounts c)
    (hu : ∀ x, usesIn (compacted c') x = usesIn (compacted c) x - (old.ops.count x : Nat) + (v.ops.count x : Nat))
    (s1 : c'.usedSsas.size = c.usedSsas.size) (s2 : c'.newNewUsedSsas.size = c.newNewUsedSsas.size)
    (h1 : ∀ j, 1 ≤ j → cnt c'.usedSsas j =
      cnt c.usedSsas j - (old.ops.count (.ssa j) : Nat) + (v.ops.count (.ssa j) : Nat))
    (h2 : ∀ j, 1 ≤ j → cnt c'.newNewUsedSsas j =
      cnt c.newNewUsedSsas j - (old.ops.count (.new (-j)) : Nat) + (v.ops.count (.new (-j)) : Nat)) :
    ExactCounts c' :=
  ⟨fun j a b => by rw [h1 j a, hu, h.1 j a (s1 ▸ b)], fun j a b => by rw [h2 j a, hu, h.2 j a (s2 ▸ b)]⟩

theorem res_inv {c : Compact} {i : Int} {x : Inst} (h : c.res i = .ok x) :
    1 ≤ i ∧ c.result.toList[(i - 1).toNat]? = some (some x) := by
  unfold Compact.res at h
  split at h
  · obtain ⟨o, h1, h2⟩ := bind_inv h
    obtain ⟨a, _, b⟩ := aget_inv h1
    cases o with
    | none => cases h2
    | some y => cases h2; exact ⟨a, b⟩
  · cases h

/-- Writing the statement of a compacted slot. -/
theorem setRes_inv {c c' : Compact} {i : Int} {s : IR.Stmt} {u : Unit} {old : Inst}
    (h : setResStmt i s c = .ok (u, c')) (ho : c.res i = .ok old) :
    ∃ r, c' = { c with result := r } ∧
      r.toList = c.result.toList.set (i - 1).toNat (some { old with stmt := s }) := by
  unfold setResStmt modRes at h
  obtain ⟨_, _, a1, h1⟩ := st_bind_inv h
  cases a1
  obtain ⟨_, _, a2, h2⟩ := st_bind_inv h1
  obtain ⟨_, rfl⟩ := lift_inv a2
  obtain ⟨_, _, a3, h3⟩ := st_bind_inv h2
  obtain ⟨e, rfl⟩ := lift_inv a3
  rw [ho] at e; cases e
  obtain ⟨r, _, a4, h4⟩ := st_bind_inv h3
  obtain ⟨e, rfl⟩ := lift_inv a4
  cases h4
  exact ⟨r, rfl, (aset_inv e).2.2⟩

theorem uses_setRes {c : Compact} {r : Array (Option Inst)} {i : Int} {s : IR.Stmt} {old : Inst}
    (hr : r.toList = c.result.toList.set (i - 1).toNat (some { old with stmt := s }))
    (ho : c.res i = .ok old) (hi : i < c.resultIdx) (x : Opnd) :
    usesIn (compacted { c with result := r }) x =
      usesIn (compacted c) x - (old.stmt.ops.count x : Nat) + (s.ops.count x : Nat) := by
  obtain ⟨h1, h2⟩ := res_inv ho
  rw [usesIn_compacted, usesIn_compacted]
  show ((r.toList.take (c.resultIdx - 1).toNat).map _).sum + _ = _
  rw [hr, List.take_set, sum_set (slotUses x) _ _ (some old) _ (by
    rw [List.getElem?_take_of_lt (by omega)]; exact h2)]
  simp only [slotUses]; omega

/-- What is left after the write: the uses of the new statement are added. -/
theorem finish_set {ssa : Opnd} {v : IR.Stmt} {c c₁ c₂ c' : Compact} {old : Inst} {u : Unit}
    (h : ExactCounts c) (hk : Delta c c₁ (fun x => -(old.stmt.ops.count x : Nat)))
    (hu : ∀ x, usesIn (compacted c₂) x =
      usesIn (compacted c) x - (old.stmt.ops.count x : Nat) + (v.ops.count x : Nat))
    (e1 : c₂.usedSsas = c₁.usedSsas) (e2 : c₂.newNewUsedSsas = c₁.newNewUsedSsas)
    (ht : (do if ← countAddedNode v then
                if let .ssa id := ssa then pushLateFixup id : CM Unit) c₂ = .ok (u, c')) :
    ExactCounts c' := by
  obtain ⟨b, c₃, h1, h2⟩ := st_bind_inv ht
  obtain ⟨u1, n1, rfl, a1, a2, a3, a4⟩ := hk
  obtain ⟨u2, n2, rfl, b1, b2, b3, b4⟩ := countAddedNode_inv h1
  have key : ExactCounts { c₂ with usedSsas := u2, newNewUsedSsas := n2 } := by
    refine exact_of_delta (old := old.stmt) (v := v) h (fun x => hu x) ?_ ?_ (fun j hj => ?_) (fun j hj => ?_)
    · show u2.size = _; rw [b1, e1, a1]
    · show n2.size = _; rw [b2, e2, a2]
    · show cnt u2 j = _; rw [b3 j hj, e1]; show cnt u1 j + _ = _; rw [a3 j hj]; simp only; omega
    · show cnt n2 j = _; rw [b4 j hj, e2]; show cnt n1 j + _ = _; rw [a4 j hj]; simp only; omega
  cases b
  · cases h2; exact key
  · cases ssa <;> cases h2 <;> exact key

theorem setKeepsCounts : SetKeepsCounts := by
  intro ssa v c c' u hc h
  unfold setSSA at h
  obtain ⟨_, _, a1, h1⟩ := st_bind_inv h
  cases a1
  obtain ⟨old, _, a2, h2⟩ := st_bind_inv h1
  obtain ⟨hold, rfl⟩ := lift_inv a2
  clear h h1 a2
  split at h2
  · cases h2; exact hc
  obtain ⟨_, c₁, hk, h⟩ := st_bind_inv h2
  have hk := killCurrentUses_inv hk
  have hres : ∀ {i} {cc : Compact}, Delta c cc (fun x => -(old.stmt.ops.count x : Nat)) →
      c.res i = .ok old → cc.res i = .ok old := by
    rintro i _ ⟨_, _, rfl, _⟩ h; exact h
  have slot : ∀ {i : Int} {t : Unit → CM Unit}, c.res i = .ok old → i < c.resultIdx →
      (t = fun _ => (do if ← countAddedNode v then
                if let .ssa id := ssa then pushLateFixup id : CM Unit)) →
      (setResStmt i v >>= t) c₁ = .ok (u, c') → ExactCounts c' := by
    intro i t ho hi ht h
    subst ht
    obtain ⟨_, c₂, hs, h⟩ := st_bind_inv h
    obtain ⟨r, rfl, hr⟩ := setRes_inv hs (hres hk ho)
    refine finish_set (c₂ := { c₁ with result := r }) hc hk (fun x => ?_) rfl rfl h
    obtain ⟨_, _, rfl, _⟩ := hk
    exact uses_setRes (c := c) hr ho hi x
  cases ssa with
  | ssa id =>
    unfold Compact.get at hold
    simp only at hold
    split at hold
    · rename_i hi; exact slot hold hi.2 rfl h
    · cases hold
  | new id =>
    unfold Compact.get at hold
    simp only at hold
    by_cases hid : id < 0
    · simp only [hid, ite_true] at hold h
      split at hold
      · obtain ⟨n, hn, ho⟩ := bind_inv hold
        cases ho
        obtain ⟨_, _, a1, h3⟩ := st_bind_inv h
        cases a1
        obtain ⟨n', _, a2, h4⟩ := st_bind_inv h3
        obtain ⟨hn', rfl⟩ := lift_inv a2
        have hk' := hk
        obtain ⟨u1, n1, rfl, -⟩ := hk'
        rw [show aget c.newNewNodes (-id) = _ from hn] at hn'
        cases hn'
        obtain ⟨arr, _, a3, h5⟩ := st_bind_inv h4
        obtain ⟨harr, rfl⟩ := lift_inv a3
        obtain ⟨_, c₂, a4, h6⟩ := st_bind_inv h5
        cases a4
        refine finish_set (ssa := .new id) (c₂ := { c with usedSsas := u1, newNewUsedSsas := n1, newNewNodes := arr }) hc hk (fun x => ?_) rfl rfl h6
        rw [usesIn_compacted, usesIn_compacted]
        show _ + (arr.toList.map _).sum = _
        rw [(aset_inv harr).2.2, sum_set _ _ _ n _ (aget_inv hn).2.2]
        show ((List.take (c.resultIdx - 1).toNat c.result.toList).map _).sum + _ = _
        simp only; omega
      · cases hold
    · simp only [hid, ite_false] at hold h
      split at hold
      · rename_i hi; exact slot hold hi.2 rfl h
      · cases hold
  | _ => cases h

/-! ## The order of the new nodes -/

/-- `perm` of the constructor has every new node once, sorted by position, with φ-nodes first at a
position. -/
def PermSorted : Prop := ∀ nodes : Array NewInst,
  (newNodePerm nodes).toList.Perm ((List.range nodes.size).map fun i : Nat => (i : Int) + 1) ∧
  (newNodePerm nodes).toList.Pairwise fun i j =>
    ∀ a b, nodes[(i - 1).toNat]? = some a → nodes[(j - 1).toNat]? = some b →
      orderLt (newNodeOrder a.info a.inst.stmt i) (newNodeOrder b.info b.inst.stmt j) = true

theorem orderLt_iff (a b : Int × Int × Int) : orderLt a b = true ↔
    a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2) := by
  simp [orderLt]

theorem orderInsert_perm (x : (Int × Int × Int) × Int) (l) : (orderInsert x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y l ih =>
    unfold orderInsert
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y l)

theorem orderInsert_sorted (x : (Int × Int × Int) × Int) (l) (h : l.Pairwise (orderLt ·.1 ·.1 = true))
    (ne : ∀ y ∈ l, y.1.2.2 ≠ x.1.2.2) : (orderInsert x l).Pairwise (orderLt ·.1 ·.1 = true) := by
  induction l with
  | nil => simp [orderInsert]
  | cons y l ih =>
    rw [List.pairwise_cons] at h
    unfold orderInsert
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · have := h.1 z hz
        rw [orderLt_iff] at *; omega
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih h.2 fun z hz => ne z (List.mem_cons_of_mem _ hz)⟩
      rcases List.mem_cons.mp ((orderInsert_perm x l).mem_iff.mp hz) with rfl | hz
      · have := ne y List.mem_cons_self
        rw [orderLt_iff] at *; omega
      · exact h.1 z hz

theorem foldl_insert (xs acc : List ((Int × Int × Int) × Int))
    (hs : acc.Pairwise (orderLt ·.1 ·.1 = true))
    (hd : (acc ++ xs).Pairwise fun x y => x.1.2.2 ≠ y.1.2.2) :
    (xs.foldl (fun l x => orderInsert x l) acc).Perm (acc ++ xs) ∧
      (xs.foldl (fun l x => orderInsert x l) acc).Pairwise (orderLt ·.1 ·.1 = true) := by
  induction xs generalizing acc with
  | nil => simpa using hs
  | cons x xs ih =>
    have p : (orderInsert x acc ++ xs).Perm (acc ++ x :: xs) :=
      ((orderInsert_perm x acc).append_right xs).trans List.perm_middle.symm
    have hx : ∀ y ∈ acc, y.1.2.2 ≠ x.1.2.2 := fun y hy =>
      (List.pairwise_append.mp hd).2.2 y hy x List.mem_cons_self
    obtain ⟨a, b⟩ := ih (orderInsert x acc) (orderInsert_sorted x acc hs hx)
      ((p.pairwise_iff fun h => Ne.symm h).mpr hd)
    exact ⟨a.trans p, b⟩

theorem permSorted : PermSorted := by
  intro nodes
  let keyed := nodes.toList.zipIdx.map fun (n, i) =>
    (newNodeOrder n.info n.inst.stmt ((i : Int) + 1), (i : Int) + 1)
  have hids : keyed.map (·.2) = (List.range nodes.size).map fun i : Nat => (i : Int) + 1 := by
    apply List.ext_getElem? ; intro k
    simp only [keyed, List.getElem?_map, List.getElem?_zipIdx]
    by_cases hk : k < nodes.size <;> simp [hk]
  have hd : ([] ++ keyed).Pairwise (fun (x y : (Int × Int × Int) × Int) => x.1.2.2 ≠ y.1.2.2) := by
    have h3 : keyed.map (·.1.2.2) = (List.range nodes.size).map fun i : Nat => (i : Int) + 1 := by
      rw [← hids]; simp [keyed, newNodeOrder, Function.comp_def]
    rw [List.nil_append]
    have : (keyed.map (·.1.2.2)).Pairwise (· ≠ ·) := by
      rw [h3]
      exact List.Pairwise.map _ (fun a b (h : a ≠ b) => by omega) List.nodup_range
    exact List.pairwise_map.mp this
  obtain ⟨p, s⟩ := foldl_insert keyed [] .nil hd
  rw [List.nil_append] at p
  constructor
  · show (List.map _ _).Perm _
    rw [← hids]; exact p.map _
  · show (List.map _ _).Pairwise _
    rw [List.pairwise_map]
    refine s.imp_of_mem fun {x y} hx hy hxy a b ha hb => ?_
    have key : ∀ z ∈ keyed, ∀ n, nodes[(z.2 - 1).toNat]? = some n → z.1 = newNodeOrder n.info n.inst.stmt z.2 := by
      intro z hz n hn
      obtain ⟨⟨m, i⟩, hm, rfl⟩ := List.mem_map.mp hz
      have := List.mem_zipIdx_iff_getElem?.mp hm
      simp at hn this
      rw [this] at hn; cases hn; rfl
    rw [← key x (p.mem_iff.mp hx) a ha, ← key y (p.mem_iff.mp hy) b hb]
    exact hxy

end JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact
