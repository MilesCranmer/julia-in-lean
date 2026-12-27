import JuliaLean.Proofs.Compiler.src.ssair.tarjan.Spec

/-!
The proof of `KillEdgesReducible`. `Inv` is the invariant of the worklist loop of `kill_edge!`: a
block that is still live has a forward edge into it, and a block on the worklist is unreachable.
When the worklist is empty, the forward edges lead back to block 1, because their numbers fall.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.tarjan

open JuliaLean.Compiler.ssair JuliaLean.Proofs.Compiler.src.inferencestate

/-! ### Paths -/

theorem Path.mono {E E' : Int → Int → Prop} (h : ∀ x y, E x y → E' x y) {b : Int}
    (p : Path E b) : Path E' b := by
  induction p with
  | start => exact .start
  | step _ he ih => exact .step ih (h _ _ he)

/-- A reachable block other than 1 has an edge from a block it does not dominate. -/
theorem Path.last {E : Int → Int → Prop} {b : Int} (hb : b ≠ 1) (p : Path E b) :
    ∃ x, Path (fun x y => E x y ∧ y ≠ b) x ∧ E x b := by
  have key : ∀ y, Path E y → Path (fun x y => E x y ∧ y ≠ b) y ∨
      ∃ x, Path (fun x y => E x y ∧ y ≠ b) x ∧ E x b := by
    intro y p
    induction p with
    | start => exact .inl .start
    | @step x y _ he ih =>
      rcases ih with ih | ih
      · by_cases h : y = b
        · subst h; exact .inr ⟨x, ih, he⟩
        · exact .inl (.step ih ⟨he, h⟩)
      · exact .inr ih
  rcases key b p with h | h
  · cases h with
    | start => exact (hb rfl).elim
    | step _ he => exact (he.2 rfl).elim
  · exact h

/-! ### Edits of the CFG -/

theorem findfirst_erase {xs : Array Int} {v : Int} (h : v ∈ xs.toList) :
    ∃ i, findfirstInt xs v = .ok i ∧ (xs.eraseIdxIfInBounds i).toList = xs.toList.erase v := by
  have h1 : xs.findIdx? (· == v) = xs.toList.idxOf? v := by
    obtain ⟨l⟩ := xs; simp [List.idxOf?]
  have h2 := List.erase_eq_eraseIdx xs.toList v
  cases h3 : xs.toList.idxOf? v with
  | none => simp [List.idxOf?_eq_none_iff] at h3; exact (h3 (by simpa using h)).elim
  | some i =>
    refine ⟨i, by simp only [findfirstInt, h1, h3]; rfl, ?_⟩
    rw [h3] at h2
    rw [h2, Array.toList_eraseIdxIfInBounds]

theorem predsAt_of {blocks : Blocks} {y : Int} {b : BasicBlock} (h : at? blocks y = some b) :
    predsAt blocks y = b.preds.toList := by simp [predsAt, h]

theorem succsAt_of {blocks : Blocks} {y : Int} {b : BasicBlock} (h : at? blocks y = some b) :
    succsAt blocks y = b.succs.toList := by simp [succsAt, h]

theorem at?_of_mem_preds {blocks : Blocks} {x y : Int} (h : x ∈ predsAt blocks y) :
    ∃ b, at? blocks y = some b := by
  cases h' : at? blocks y with
  | none => simp [predsAt, h'] at h
  | some b => exact ⟨b, rfl⟩

theorem at?_of_mem_succs {blocks : Blocks} {x y : Int} (h : x ∈ succsAt blocks y) :
    ∃ b, at? blocks y = some b := by
  cases h' : at? blocks y with
  | none => simp [succsAt, h'] at h
  | some b => exact ⟨b, rfl⟩

/-- Store a changed block. -/
theorem aset_block {blocks : Blocks} {y : Int} {b : BasicBlock} (h : at? blocks y = some b)
    (b' : BasicBlock) : ∃ blocks', aset blocks y b' = .ok blocks' ∧ blocks'.size = blocks.size ∧
      (∀ z, at? blocks' z = if z = y then some b' else at? blocks z) ∧
      (∀ z, predsAt blocks' z = if z = y then b'.preds.toList else predsAt blocks z) ∧
      (∀ z, succsAt blocks' z = if z = y then b'.succs.toList else succsAt blocks z) := by
  obtain ⟨blocks', h1, h2, h3, -⟩ := aset_some b' h
  refine ⟨blocks', h1, h2, h3, fun z => ?_, fun z => ?_⟩ <;>
    simp only [predsAt, succsAt, h3] <;> split <;> rfl

theorem mem_erase' {l : List Int} (h : l.Nodup) {a b : Int} :
    a ∈ l.erase b ↔ a ≠ b ∧ a ∈ l := h.mem_erase_iff

/-! ### The invariant -/

section
variable (E₀ : Int → Int → Prop) (E₁ : Int → Int → Prop) (dt : GenericDomTree) (N : Nat)

/-- Block `b` is not marked unreachable. -/
def Live (reach : CFGReachability) (b : Int) : Prop := ∃ s, at? reach.scc b = some s ∧ s ≠ 0

/-- The loop is visiting `node`, and still has to delete the edges to `todo`. -/
def Cur (cur : Option (Int × List Int)) (x : Int) : Prop := ∃ todo, cur = some (x, todo)

/-- The successors whose edges are not deleted yet. -/
def succsNow (blocks : Blocks) (cur : Option (Int × List Int)) (x : Int) : List Int :=
  match cur with
  | some (node, todo) => if x = node then todo else succsAt blocks x
  | none => succsAt blocks x

/-- `E₀` are the edges the domtree was built for, and `E₁` those after the deletion that
`kill_edge!` was called for. `hole` is a block that has just lost an edge. -/
structure Inv (blocks : Blocks) (reach : CFGReachability) (cur : Option (Int × List Int))
    (hole : Option Int) : Prop where
  dom : reach.domtree = dt
  size : reach.scc.size = blocks.size
  total : blocks.size = N
  match_ : ∀ x y, x ≠ 0 → (y ∈ succsNow blocks cur x ↔ x ∈ predsAt blocks y)
  nodupP : ∀ y, (predsAt blocks y).Nodup
  nodupS : ∀ x, (succsNow blocks cur x).Nodup
  sub : ∀ x y, Edge blocks x y → E₁ x y
  keep : ∀ x y, E₁ x y → Live reach x → Edge blocks x y
  from_ : ∀ x y, Edge blocks x y → Live reach y → Live reach x ∨ x ∈ reach.worklist.toList ∨ Cur cur x
  fwd : ∀ b, Live reach b → b ≠ 1 → some b ≠ hole → ∃ x, Edge blocks x b ∧ ¬ Dom E₀ b x
  live : ∀ b, Path E₁ b → Live reach b
  orig : ∀ b, Live reach b ∨ b ∈ reach.worklist.toList ∨ Cur cur b → Path E₀ b
  dead : ∀ b, b ∈ reach.worklist.toList ∨ Cur cur b → at? reach.scc b = some 0
  loops : ∀ b, Live reach b → at? reach.irreducible b = some (some false)

end

section
variable {E₀ : Int → Int → Prop} {E₁ : Int → Int → Prop} {dt : GenericDomTree} {N : Nat}
  {blocks : Blocks} {reach : CFGReachability} {cur : Option (Int × List Int)}

/-- The scan for a forward edge. -/
theorem forwardEdge_spec (hdt : DomtreeOK E₀ dt) (hd : reach.domtree = dt) {bb : Int}
    (hbb : Path E₀ bb) : ∀ preds : List Int, (∀ p ∈ preds, p ≠ 0 → Path E₀ p) →
    ∃ r, enqueueIfUnreachable!.forwardEdge reach bb preds = .ok r ∧
      (r = true ↔ ∃ p ∈ preds, p ≠ 0 ∧ ¬ Dom E₀ bb p)
  | [], _ => ⟨false, rfl, by simp⟩
  | p :: preds, h => by
    obtain ⟨r, h1, h2⟩ := forwardEdge_spec hdt hd hbb preds
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [enqueueIfUnreachable!.forwardEdge]
    by_cases hp : p = 0
    · subst hp
      refine ⟨r, by simpa using h1, h2.trans ?_⟩
      simp
    · have : (p == 0) = false := by simpa using hp
      obtain ⟨r', h3, h4⟩ := hdt bb p hbb (h p (List.mem_cons_self ..) hp)
      simp only [this, Bool.false_eq_true, ite_false, hd, h3, bind, Except.bind]
      cases r' with
      | true =>
        refine ⟨r, by simpa using h1, h2.trans ?_⟩
        have := h4.mp rfl
        simp [this]
      | false =>
        refine ⟨true, rfl, ?_⟩
        have : ¬ Dom E₀ bb p := fun h => by have := h4.mpr h; cases this
        simp [this, hp]

/-- The count of the live blocks and of the work, which bounds the passes. -/
def work (reach : CFGReachability) : Nat :=
  (reach.scc.toList.filter (· != 0)).length + reach.worklist.size

theorem filter_set : ∀ (l : List Int) (i : Nat) (h : i < l.length), l[i] ≠ 0 →
    ((l.set i 0).filter (· != 0)).length + 1 = (l.filter (· != 0)).length
  | x :: l, 0, _, h => by
    have : (x != 0) = true := by simpa using h
    simp [this]
  | x :: l, i + 1, h, h' => by
    have := filter_set l i (by simpa using h) (by simpa using h')
    simp only [List.set_cons_succ, List.filter_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem live_iff {b s : Int} (h : at? reach.scc b = some s) : Live reach b ↔ s ≠ 0 :=
  ⟨fun ⟨s', h1, h2⟩ => by rw [h] at h1; cases h1; exact h2, fun h' => ⟨s, h, h'⟩⟩

theorem enqueue_spec (hdt : DomtreeOK E₀ dt) (h01 : ∀ x y, E₁ x y → E₀ x y) {bb : Int}
    (hb : Live reach bb) (I : Inv E₀ E₁ dt N blocks reach cur (some bb)) :
    ∃ reach' r, enqueueIfUnreachable! reach blocks bb = .ok (reach', r) ∧
      Inv E₀ E₁ dt N blocks reach' cur none ∧ work reach' = work reach := by
  obtain ⟨s, hs, hs0⟩ := hb
  have hb : Live reach bb := ⟨s, hs, hs0⟩
  have hsb : (s == 0) = false := by simpa using hs0
  simp only [enqueueIfUnreachable!, aget_some hs, bind, Except.bind, hsb, Bool.false_eq_true, ite_false]
  by_cases h1 : bb = 1
  · subst h1
    refine ⟨reach, false, rfl, ⟨I.dom, I.size, I.total, I.match_, I.nodupP, I.nodupS, I.sub, I.keep, I.from_,
      fun b h h1 _ => I.fwd b h h1 fun h => h1 (Option.some.inj h), I.live, I.orig, I.dead, I.loops⟩, rfl⟩
  have h1b : (bb == 1) = false := by simpa using h1
  obtain ⟨b, hbk⟩ := at?_of_range (a := blocks) (i := bb) (by rw [← I.size]; exact at?_range hs)
  have hpreds := predsAt_of hbk
  obtain ⟨r, h2, h3⟩ := forwardEdge_spec hdt I.dom (I.orig _ (.inl hb)) b.preds.toList (by
    intro p hp hp0
    exact I.orig _ (I.from_ p bb ⟨hp0, hpreds ▸ hp⟩ hb))
  have hloop : bbInIrreducibleLoop reach bb = .ok false := by
    simp only [bbInIrreducibleLoop, aget_some (I.loops _ hb), bind, Except.bind]; rfl
  simp only [h1b, Bool.false_eq_true, ite_false, hloop, aget_some hbk, h2]
  cases r with
  | true =>
    obtain ⟨p, hp, hp0, hd⟩ := h3.mp rfl
    refine ⟨reach, false, rfl, ⟨I.dom, I.size, I.total, I.match_, I.nodupP, I.nodupS, I.sub, I.keep, I.from_,
      fun c h h1 _ => ?_, I.live, I.orig, I.dead, I.loops⟩, rfl⟩
    by_cases hc : c = bb
    · subst hc; exact ⟨p, ⟨hp0, hpreds ▸ hp⟩, hd⟩
    · exact I.fwd c h h1 fun h => hc (Option.some.inj h)
  | false =>
    have hall : ∀ p, Edge blocks p bb → Dom E₀ bb p := by
      intro p hp
      by_cases h : Dom E₀ bb p
      · exact h
      · have := h3.mpr ⟨p, hpreds ▸ hp.2, hp.1, h⟩; cases this
    obtain ⟨scc', e1, z1, a1, set1⟩ := aset_some (0 : Int) hs
    simp only [Bool.false_eq_true, ite_false, e1]
    refine ⟨_, true, rfl, ?_, ?_⟩
    · have lv : ∀ c, Live { reach with scc := scc', worklist := reach.worklist.push bb } c ↔
          c ≠ bb ∧ Live reach c := by
        intro c
        simp only [Live, a1]
        split
        · rename_i h; simp [h]
        · rename_i h; simp [h]
      have mw : ∀ c, c ∈ (reach.worklist.push bb).toList ↔ c = bb ∨ c ∈ reach.worklist.toList := by
        intro c; simp [or_comm]
      refine ⟨I.dom, z1.trans I.size, I.total, I.match_, I.nodupP, I.nodupS, I.sub, fun x y h hl => ?_,
        fun x y h hl => ?_, fun c hl h1 _ => ?_, fun c hp => ?_, fun c hc => ?_, fun c hc => ?_,
        fun c hl => ?_⟩
      · exact I.keep x y h ((lv x).mp hl).2
      · by_cases hx : x = bb
        · exact .inr (.inl ((mw x).mpr (.inl hx)))
        · rcases I.from_ x y h ((lv y).mp hl).2 with h | h | h
          · exact .inl ((lv x).mpr ⟨hx, h⟩)
          · exact .inr (.inl ((mw x).mpr (.inr h)))
          · exact .inr (.inr h)
      · have := (lv c).mp hl
        exact I.fwd c this.2 h1 fun h => this.1 (Option.some.inj h)
      · refine (lv c).mpr ⟨?_, I.live c hp⟩
        rintro rfl
        obtain ⟨x, hx, he⟩ := hp.last h1
        have hx1 : Live reach x := I.live x (hx.mono fun _ _ h => h.1)
        rcases hall x (I.keep x c he hx1) with h | h
        · exact h1 h
        · exact h (hx.mono fun _ _ h => ⟨h01 _ _ h.1, h.2⟩)
      · rcases hc with hc | hc | hc
        · exact I.orig c (.inl ((lv c).mp hc).2)
        · rcases (mw c).mp hc with rfl | hc
          · exact I.orig c (.inl hb)
          · exact I.orig c (.inr (.inl hc))
        · exact I.orig c (.inr (.inr hc))
      · show at? scc' c = some 0
        rw [a1]
        split
        · rfl
        · rename_i hne
          rcases hc with hc | hc
          · exact I.dead c (.inl (((mw c).mp hc).resolve_left hne))
          · exact I.dead c (.inr hc)
      · exact I.loops c ((lv c).mp hl).2
    · have hr := at?_range hs
      have hlt : (bb - 1).toNat < reach.scc.toList.length := by simp; omega
      have hv : reach.scc.toList[(bb - 1).toNat] = s := by
        have h := hs
        unfold at? at h
        simp only [hr.1, ite_true] at h
        have := (Array.getElem?_eq_some_iff.mp h).2
        simpa using this
      have := filter_set reach.scc.toList _ hlt (by rw [hv]; exact hs0)
      subst set1
      simp only [work, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, Array.size_push]
      omega

/-- One step of the `for succ` loop. -/
theorem killSucc_spec (hdt : DomtreeOK E₀ dt) (h01 : ∀ x y, E₁ x y → E₀ x y) {node succ : Int}
    {todo : List Int} {log : Array KillEvent}
    (I : Inv E₀ E₁ dt N blocks reach (some (node, succ :: todo)) none) :
    ∃ s', killSucc! node ⟨reach, blocks, log⟩ succ = .ok s' ∧
      Inv E₀ E₁ dt N s'.blocks s'.reach (some (node, todo)) none ∧ work s'.reach = work reach ∧
      ∀ c, .block c ∈ s'.log → .block c ∈ log := by
  have hnode : at? reach.scc node = some 0 := I.dead node (.inr ⟨_, rfl⟩)
  have hn0 : node ≠ 0 := by have := at?_range hnode; omega
  have hnl : ¬ Live reach node := fun h => (live_iff hnode).mp h rfl
  have hmem : node ∈ predsAt blocks succ := (I.match_ node succ hn0).mp (by simp [succsNow])
  obtain ⟨b, hb⟩ := at?_of_mem_preds hmem
  have hpb := predsAt_of hb
  obtain ⟨i, h1, h2⟩ := findfirst_erase (hpb ▸ hmem)
  obtain ⟨blocks', e1, z1, -, p1, s1⟩ :=
    aset_block hb { b with preds := b.preds.eraseIdxIfInBounds i }
  have hnd := I.nodupS node
  simp only [succsNow, ite_true, List.nodup_cons] at hnd
  have edge : ∀ x y, x ∈ predsAt blocks' y ↔ x ∈ predsAt blocks y ∧ ¬ (x = node ∧ y = succ) := by
    intro x y
    rw [p1]
    split
    · rename_i h; subst h
      show x ∈ (b.preds.eraseIdxIfInBounds i).toList ↔ _
      rw [h2, ← hpb, mem_erase' (I.nodupP y)]
      simp [and_comm]
    · rename_i h; simp [h]
  have ssame : ∀ x, succsAt blocks' x = succsAt blocks x := by
    intro x; rw [s1]
    split
    · rename_i h; subst h; exact (succsAt_of hb).symm
    · rfl
  have I1 : Inv E₀ E₁ dt N blocks' reach (some (node, todo)) (some succ) := by
    refine ⟨I.dom, by rw [z1]; exact I.size, z1.trans I.total, fun x y hx => ?_, fun y => ?_, fun x => ?_, fun x y h => ?_,
      fun x y h hl => ?_, fun x y h hl => ?_, fun c hl h1 hc => ?_, I.live, fun c hc => ?_, fun c hc => ?_,
      I.loops⟩
    · rw [edge, ← I.match_ x y hx]
      simp only [succsNow, ssame]
      by_cases hxn : x = node
      · subst hxn
        simp only [ite_true, List.mem_cons, true_and]
        constructor
        · intro h; exact ⟨.inr h, fun h' => hnd.1 (h' ▸ h)⟩
        · rintro ⟨h | h, h'⟩
          · exact (h' h).elim
          · exact h
      · simp [hxn]
    · rw [p1]
      split
      · show (b.preds.eraseIdxIfInBounds i).toList.Nodup
        rw [h2, ← hpb]; exact (I.nodupP succ).erase _
      · exact I.nodupP y
    · have := I.nodupS x
      simp only [succsNow, ssame] at this ⊢
      split at this
      · rename_i h; simp only [h, ite_true]; exact hnd.2
      · rename_i h; simp only [h, ite_false]; exact this
    · exact I.sub x y ⟨h.1, ((edge x y).mp h.2).1⟩
    · have he := I.keep x y h hl
      refine ⟨he.1, (edge x y).mpr ⟨he.2, fun h => ?_⟩⟩
      exact hnl (h.1 ▸ hl)
    · rcases I.from_ x y ⟨h.1, ((edge x y).mp h.2).1⟩ hl with h | h | ⟨_, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · cases h; exact .inr (.inr ⟨_, rfl⟩)
    · obtain ⟨x, he, hd⟩ := I.fwd c hl h1 (by simp)
      refine ⟨x, ⟨he.1, (edge x c).mpr ⟨he.2, fun h => hc (by rw [h.2])⟩⟩, hd⟩
    · refine I.orig c ?_
      rcases hc with h | h | ⟨_, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · cases h; exact .inr (.inr ⟨_, rfl⟩)
    · refine I.dead c ?_
      rcases hc with h | ⟨_, h⟩
      · exact .inl h
      · cases h; exact .inr ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := at?_of_range (a := reach.scc) (i := succ) (by rw [I.size]; exact at?_range hb)
  simp only [killSucc!, aget_some hb, bind, Except.bind, h1, e1, aget_some hs]
  by_cases h0 : s = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true]
    refine ⟨_, rfl, ⟨I1.dom, I1.size, I1.total, I1.match_, I1.nodupP, I1.nodupS, I1.sub, I1.keep, I1.from_,
      fun c hl h1 _ => I1.fwd c hl h1 ?_, I1.live, I1.orig, I1.dead, I1.loops⟩, rfl, fun _ h => h⟩
    intro h; cases h
    exact (live_iff hs).mp hl rfl
  · have : (s == 0) = false := by simpa using h0
    obtain ⟨reach', r, h3, I2, hw⟩ := enqueue_spec hdt h01 ⟨s, hs, h0⟩ I1
    simp only [this, Bool.false_eq_true, ite_false, h3]
    cases r with
    | true => exact ⟨_, rfl, I2, hw, fun _ h => h⟩
    | false => exact ⟨_, rfl, I2, hw, fun _ h => by simpa using h⟩

theorem killSuccs_spec (hdt : DomtreeOK E₀ dt) (h01 : ∀ x y, E₁ x y → E₀ x y) {node : Int} :
    ∀ (todo : List Int) (s : KillState), Inv E₀ E₁ dt N s.blocks s.reach (some (node, todo)) none →
    ∃ s', todo.foldlM (killSucc! node) s = .ok s' ∧
      Inv E₀ E₁ dt N s'.blocks s'.reach (some (node, [])) none ∧ work s'.reach = work s.reach ∧
      ∀ c, .block c ∈ s'.log → .block c ∈ s.log
  | [], s, I => ⟨s, rfl, I, rfl, fun _ h => h⟩
  | succ :: todo, ⟨reach, blocks, log⟩, I => by
    obtain ⟨s1, h1, I1, w1, l1⟩ := killSucc_spec (log := log) hdt h01 I
    obtain ⟨s2, h2, I2, w2, l2⟩ := killSuccs_spec hdt h01 todo s1 I1
    exact ⟨s2, by simp only [List.foldlM_cons, h1, bind, Except.bind]; exact h2, I2, w2.trans w1, fun c h => l1 c (l2 c h)⟩

/-- `block_callback` only runs for blocks that the edges left do not reach. -/
theorem killLoop_spec (hdt : DomtreeOK E₀ dt) (h01 : ∀ x y, E₁ x y → E₀ x y) :
    ∀ (fuel : Nat) (s : KillState), work s.reach ≤ fuel → Inv E₀ E₁ dt N s.blocks s.reach none none →
    ∃ s', killLoop! fuel s = .ok s' ∧ Inv E₀ E₁ dt N s'.blocks s'.reach none none ∧
      s'.reach.worklist = #[] ∧ ∀ c, .block c ∈ s'.log → .block c ∈ s.log ∨ ¬ Path E₁ c
  | 0, s, hw, I => by
    have : s.reach.worklist = #[] := by
      apply Array.eq_empty_of_size_eq_zero; simp only [work] at hw; omega
    exact ⟨s, by simp only [killLoop!, this]; rfl, I, this, fun _ h => .inl h⟩
  | fuel + 1, s, hw, I => by
    by_cases he : s.reach.worklist = #[]
    · exact ⟨s, by simp only [killLoop!, he]; rfl, I, he, fun _ h => .inl h⟩
    have hne : s.reach.worklist.isEmpty = false := by simpa using he
    have hpos : 0 < s.reach.worklist.size := by
      rcases Nat.eq_zero_or_pos s.reach.worklist.size with h | h
      · exact (he (Array.eq_empty_of_size_eq_zero h)).elim
      · exact h
    obtain ⟨node, hn⟩ := at?_of_range (a := s.reach.worklist) (i := s.reach.worklist.size) (by omega)
    have hpush : s.reach.worklist.toList = s.reach.worklist.pop.toList ++ [node] := by
      have h := hn
      unfold at? at h
      rw [ite_eq_left (by omega)] at h
      have h2 : ((s.reach.worklist.size : Int) - 1).toNat = s.reach.worklist.size - 1 := by omega
      rw [h2] at h
      obtain ⟨h3, h4⟩ := Array.getElem?_eq_some_iff.mp h
      have h5 : s.reach.worklist.toList ≠ [] := by simpa using he
      rw [Array.toList_pop, ← h4]
      conv => lhs; rw [← List.dropLast_concat_getLast h5]
      simp [List.getLast_eq_getElem]
    have hmem : ∀ c, c ∈ s.reach.worklist.toList ↔ c ∈ s.reach.worklist.pop.toList ∨ c = node := by
      intro c; rw [hpush]; simp
    have hdead := I.dead node (.inl ((hmem node).mpr (.inr rfl)))
    have hn1 : node ≠ 1 := by
      rintro rfl
      exact (live_iff hdead).mp (I.live 1 .start) rfl
    obtain ⟨b, hb⟩ := at?_of_range (a := s.blocks) (i := node)
      (by rw [← I.size]; exact at?_range hdead)
    have I1 : Inv E₀ E₁ dt N s.blocks { s.reach with worklist := s.reach.worklist.pop }
        (some (node, b.succs.toList)) none := by
      have hsn : ∀ x, succsNow s.blocks (some (node, b.succs.toList)) x = succsAt s.blocks x := by
        intro x; simp only [succsNow]; split
        · rename_i h; subst h; exact (succsAt_of hb).symm
        · rfl
      have cv : ∀ c, c ∈ s.reach.worklist.toList ∨ Cur none c ↔
          c ∈ s.reach.worklist.pop.toList ∨ Cur (some (node, b.succs.toList)) c := by
        intro c; rw [hmem]
        simp only [Cur, reduceCtorEq, exists_false, or_false, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro (h | rfl)
          · exact .inl h
          · exact .inr ⟨_, rfl, rfl⟩
        · rintro (h | ⟨_, h, -⟩)
          · exact .inl h
          · exact .inr h.symm
      refine ⟨I.dom, I.size, I.total, fun x y hx => ?_, I.nodupP, fun x => ?_, I.sub, I.keep, fun x y h hl => ?_, I.fwd,
        I.live, fun c hc => ?_, fun c hc => ?_, I.loops⟩
      · rw [hsn]; exact I.match_ x y hx
      · rw [hsn]; exact I.nodupS x
      · exact (I.from_ x y h hl).imp id (cv x).mp
      · exact I.orig c (hc.imp id (cv c).mpr)
      · exact I.dead c ((cv c).mpr hc)
    obtain ⟨s1, h1, I2, w1, l1⟩ := killSuccs_spec hdt h01 b.succs.toList
      ⟨{ s.reach with worklist := s.reach.worklist.pop }, s.blocks, s.log.push (.block node)⟩ I1
    have hdead2 := I2.dead node (.inr ⟨_, rfl⟩)
    obtain ⟨b2, hb2⟩ := at?_of_range (a := s1.blocks) (i := node)
      (by rw [← I2.size]; exact at?_range hdead2)
    obtain ⟨blocks', e1, z1, -, p1, s1'⟩ := aset_block hb2 { b2 with succs := #[] }
    have psame : ∀ y, predsAt blocks' y = predsAt s1.blocks y := by
      intro y; rw [p1]; split
      · rename_i h; subst h; exact (predsAt_of hb2).symm
      · rfl
    have hedge : ∀ x y, Edge blocks' x y ↔ Edge s1.blocks x y := by
      intro x y; simp only [Edge, psame]
    have hsn : ∀ x, succsNow blocks' none x = succsNow s1.blocks (some (node, [])) x := by
      intro x; simp only [succsNow, s1']
    have cv : ∀ x, Cur (none : Option (Int × List Int)) x → Cur (some (node, ([] : List Int))) x := by
      rintro x ⟨_, h⟩; cases h
    have I3 : Inv E₀ E₁ dt N blocks' s1.reach none none := by
      refine ⟨I2.dom, by rw [z1]; exact I2.size, z1.trans I2.total, fun x y hx => ?_, fun y => ?_, fun x => ?_, fun x y h => ?_,
        fun x y h hl => ?_, fun x y h hl => ?_, fun c hl h1 hc => ?_, I2.live, fun c hc => ?_, fun c hc => ?_,
        I2.loops⟩
      · rw [hsn, psame]; exact I2.match_ x y hx
      · rw [psame]; exact I2.nodupP y
      · rw [hsn]; exact I2.nodupS x
      · exact I2.sub x y ((hedge x y).mp h)
      · exact (hedge x y).mpr (I2.keep x y h hl)
      · rcases I2.from_ x y ((hedge x y).mp h) hl with h' | h' | ⟨t, h'⟩
        · exact .inl h'
        · exact .inr (.inl h')
        · -- all edges out of `node` are deleted
          simp only [Option.some.injEq, Prod.mk.injEq] at h'
          have h2 := (I2.match_ x y h.1).mpr ((hedge x y).mp h).2
          simp only [succsNow, ← h'.1, ite_true] at h2
          cases h2
      · obtain ⟨x, h2, h3⟩ := I2.fwd c hl h1 hc
        exact ⟨x, (hedge x c).mpr h2, h3⟩
      · exact I2.orig c (hc.imp id (Or.imp id (cv c)))
      · exact I2.dead c (hc.imp id (cv c))
    have hw1 : work s1.reach ≤ fuel := by
      rw [w1]; simp only [work, Array.size_pop] at hw ⊢; omega
    obtain ⟨s2, h2, I4, e4, l2⟩ := killLoop_spec hdt h01 fuel { s1 with blocks := blocks' } hw1 I3
    refine ⟨s2, ?_, I4, e4, fun c hc => ?_⟩
    rotate_left
    · rcases l2 c hc with h | h
      · have := l1 c h
        simp only [Array.mem_push, KillEvent.block.injEq] at this
        rcases this with h | rfl
        · exact .inl h
        · exact .inr fun p => (live_iff hdead).mp (I.live _ p) rfl
      · exact .inr h
    have hnb : (node == 1) = false := by simpa using hn1
    simp only [killLoop!, hne, Bool.false_eq_true, ite_false, aget_some hn, bind, Except.bind,
      aget_some hdead, bne_self_eq_false, hnb, Bool.or_self, aget_some hb, h1, aget_some hb2, e1, h2]

/-- When the worklist is empty, the live blocks are the reachable ones. -/
theorem Inv.exact (hr : Reducible E₀) (h01 : ∀ x y, E₁ x y → E₀ x y)
    (I : Inv E₀ E₁ dt N blocks reach none none) (hw : reach.worklist = #[]) {b : Int} (h : Live reach b) :
    Path (Edge blocks) b := by
  obtain ⟨rank, hrank⟩ := hr
  have key : ∀ (k : Nat) (b : Int), rank b < k → Live reach b → Path (Edge blocks) b := by
    intro k
    induction k with
    | zero => intro b h; omega
    | succ k ih =>
      intro b hk h
      by_cases h1 : b = 1
      · subst h1; exact .start
      · obtain ⟨x, he, hd⟩ := I.fwd b h h1 (by simp)
        have hx : Live reach x := by
          rcases I.from_ x b he h with h | h | ⟨_, h⟩
          · exact h
          · rw [hw] at h; simp at h
          · cases h
        have := hrank x b (I.orig x (.inl hx)) (h01 _ _ (I.sub _ _ he)) hd
        exact .step (ih x (by omega) hx) he
  exact key _ b (Nat.lt_succ_self _) h

end

/-- What stays true from one call of `kill_edge!` to the next. `E` are the edges that no call
deleted. -/
structure Between (E₀ E : Int → Int → Prop) (dt : GenericDomTree) (N : Nat) (blocks : Blocks)
    (reach : CFGReachability) : Prop where
  ok : CFGOk blocks
  state : StateOK blocks reach
  dom : reach.domtree = dt
  total : blocks.size = N
  sub₀ : ∀ x y, Edge blocks x y → E₀ x y
  sub : ∀ x y, Edge blocks x y → Path (Edge blocks) x → E x y
  keep : ∀ x y, Path (Edge blocks) x → E x y → Edge blocks x y
  range : ∀ x y, E x y → 1 ≤ x ∧ x ≤ N
  noDead : ∀ x y, Edge blocks x y → Path (Edge blocks) y → Path (Edge blocks) x

theorem path_iff {E E' : Int → Int → Prop} (h : ∀ x y, E' x y → Path E' x → E x y)
    (h' : ∀ x y, Path E' x → E x y → E' x y) (b : Int) : Path E' b ↔ Path E b := by
  constructor
  · intro p
    induction p with
    | start => exact .start
    | step p he ih => exact .step ih (h _ _ he p)
  · intro p
    induction p with
    | start => exact .start
    | step _ he ih => exact .step ih (h' _ _ ih he)

theorem StateOK.live' {blocks : Blocks} {reach : CFGReachability} (h1 : 1 ≤ blocks.size)
    (S : StateOK blocks reach) {b : Int} : Live reach b ↔ Path (Edge blocks) b := by
  constructor
  · rintro ⟨s, h1, h2⟩; exact (S.live b s h1).mp h2
  · intro p
    have hr : 1 ≤ b ∧ b ≤ blocks.size := by
      cases p with
      | start => omega
      | step _ he => obtain ⟨_, h⟩ := at?_of_mem_preds he.2; exact at?_range h
    obtain ⟨s, hs⟩ := at?_of_range (a := reach.scc) (i := b) (by rw [S.size]; exact hr)
    exact ⟨s, hs, (S.live b s hs).mpr p⟩

/-- `kill_cfg_edge!` deletes the edge and nothing else. -/
theorem killCfgEdge_spec {blocks : Blocks} (ok : CFGOk blocks) {f t : Int} (h : Edge blocks f t) :
    ∃ blocks', killCfgEdge! blocks f t = .ok blocks' ∧ blocks'.size = blocks.size ∧
      CFGOk blocks' ∧ ∀ x y, Edge blocks' x y ↔ Edge blocks x y ∧ ¬ (x = f ∧ y = t) := by
  obtain ⟨hf0, hp⟩ := h
  have hs := (ok.match_ f t hf0).mpr hp
  obtain ⟨bt, hbt⟩ := at?_of_mem_preds hp
  obtain ⟨bf, hbf⟩ := at?_of_mem_succs hs
  obtain ⟨i, h1, h2⟩ := findfirst_erase (predsAt_of hbt ▸ hp)
  obtain ⟨j, h3, h4⟩ := findfirst_erase (succsAt_of hbf ▸ hs)
  obtain ⟨b1, e1, z1, a1, p1, s1⟩ := aset_block hbt { bt with preds := bt.preds.eraseIdxIfInBounds i }
  have ssame : ∀ x, succsAt b1 x = succsAt blocks x := by
    intro x; rw [s1]; split
    · rename_i h; subst h; exact (succsAt_of hbt).symm
    · rfl
  obtain ⟨bf', hbf'⟩ := at?_of_range (a := b1) (i := f) (by rw [z1]; exact at?_range hbf)
  obtain ⟨b2, e2, z2, -, p2, s2⟩ :=
    aset_block hbf' { bf' with succs := bf.succs.eraseIdxIfInBounds j }
  have hP : ∀ y, predsAt b2 y = if y = t then (predsAt blocks t).erase f else predsAt blocks y := by
    intro y
    have : predsAt b2 y = predsAt b1 y := by
      rw [p2]; split
      · rename_i h; subst h; exact (predsAt_of hbf').symm
      · rfl
    rw [this, p1, predsAt_of hbt]
    split
    · exact h2
    · rfl
  have hS : ∀ x, succsAt b2 x = if x = f then (succsAt blocks f).erase t else succsAt blocks x := by
    intro x
    rw [s2, succsAt_of hbf]
    split
    · exact h4
    · exact ssame x
  have hE : ∀ x y, x ∈ predsAt b2 y ↔ x ∈ predsAt blocks y ∧ ¬ (x = f ∧ y = t) := by
    intro x y; rw [hP]; split
    · rename_i h; subst h; rw [mem_erase' (ok.nodupP y)]; simp [and_comm]
    · rename_i h; simp [h]
  refine ⟨b2, ?_, z2.trans z1, ⟨by rw [z2, z1]; exact ok.nonempty, fun x y hx => ?_, fun y => ?_,
    fun x => ?_⟩, fun x y => ?_⟩
  · simp only [killCfgEdge!, aget_some hbt, aget_some hbf, bind, Except.bind, h1, e1, h3,
      aget_some hbf', e2]
  · rw [hE, ← ok.match_ x y hx, hS]; split
    · rename_i h; subst h; rw [mem_erase' (ok.nodupS x)]; simp [and_comm]
    · rename_i h; simp [h]
  · rw [hP]; split
    · exact (ok.nodupP t).erase _
    · exact ok.nodupP y
  · rw [hS]; split
    · exact (ok.nodupS f).erase _
    · exact ok.nodupS x
  · simp only [Edge, hE, and_assoc]

theorem work_le {reach : CFGReachability} (h : reach.worklist = #[]) :
    work reach ≤ reach.scc.size := by
  have := List.length_filter_le (· != 0) reach.scc.toList
  simp only [work, h] at *; simpa using this

/-- One call. -/
theorem killEdge_step {E₀ E : Int → Int → Prop} {dt : GenericDomTree} {N : Nat} {blocks : Blocks}
    {reach : CFGReachability} (hdt : DomtreeOK E₀ dt) (hr : Reducible E₀)
    (B : Between E₀ E dt N blocks reach) {f t : Int} (hft : E f t) :
    ∃ s, reachKillEdge! reach blocks f t = .ok s ∧
      Between E₀ (fun x y => E x y ∧ ¬ (x = f ∧ y = t)) dt N s.blocks s.reach ∧
      ∀ c, .block c ∈ s.log → ¬ Path (fun x y => E x y ∧ ¬ (x = f ∧ y = t)) c := by
  have L : ∀ {b}, Live reach b ↔ Path (Edge blocks) b := B.state.live' B.ok.nonempty
  obtain ⟨sf, hsf⟩ := at?_of_range (a := reach.scc) (i := f)
    (by rw [B.state.size, B.total]; exact B.range _ _ hft)
  by_cases h0 : sf = 0
  · -- the source is unreachable already
    subst h0
    have hnf : ¬ Path (Edge blocks) f := fun p => (live_iff hsf).mp (L.mpr p) rfl
    refine ⟨⟨reach, blocks, #[]⟩, by simp only [reachKillEdge!, aget_some hsf, bind, Except.bind]; rfl,
      ⟨B.ok, B.state, B.dom, B.total, B.sub₀, fun x y e p => ⟨B.sub x y e p, ?_⟩,
        fun x y p e => B.keep x y p e.1, fun x y e => B.range x y e.1, B.noDead⟩, by simp⟩
    rintro ⟨rfl, -⟩; exact hnf p
  have pf : Path (Edge blocks) f := L.mp ⟨sf, hsf, h0⟩
  have eft := B.keep f t pf hft
  have pt : Path (Edge blocks) t := .step pf eft
  obtain ⟨st, hst, hst0⟩ := L.mpr pt
  obtain ⟨b1, e1, z1, ok1, hE⟩ := killCfgEdge_spec B.ok eft
  have sub1 : ∀ x y, Edge b1 x y → Edge blocks x y := fun x y e => ((hE x y).mp e).1
  have nw : ∀ c, c ∈ reach.worklist.toList ∨ Cur (none : Option (Int × List Int)) c → False := by
    rintro c (h | ⟨_, h⟩)
    · rw [B.state.idle] at h; simp at h
    · cases h
  have I : Inv E₀ (Edge b1) dt N b1 reach none (some t) := by
    refine ⟨B.dom, by rw [z1]; exact B.state.size, z1.trans B.total, ok1.match_, ok1.nodupP, ok1.nodupS,
      fun _ _ e => e, fun _ _ e _ => e, fun x y e hl => .inl (L.mpr (B.noDead x y (sub1 x y e) (L.mp hl))),
      fun b hl h1 hb => ?_, fun b p => L.mpr (p.mono sub1), fun b hb => ?_, fun b hb => (nw b hb).elim,
      fun b hl => B.state.loops b (L.mp hl)⟩
    · obtain ⟨x, hx, he⟩ := (L.mp hl).last h1
      refine ⟨x, (hE x b).mpr ⟨he, fun h => hb (by rw [h.2])⟩, ?_⟩
      rintro (h | h)
      · exact h1 h
      · exact h (hx.mono fun _ _ e => ⟨B.sub₀ _ _ e.1, e.2⟩)
    · rcases hb with hb | hb
      · exact (L.mp hb).mono B.sub₀
      · exact (nw b hb).elim
  have h01 : ∀ x y, Edge b1 x y → E₀ x y := fun x y e => B.sub₀ _ _ (sub1 _ _ e)
  obtain ⟨r1, q, h1, I1, w1⟩ := enqueue_spec hdt h01 ⟨st, hst, hst0⟩ I
  obtain ⟨s, h2, I2, hw, hl⟩ := killLoop_spec hdt h01 b1.size
    ⟨r1, b1, if q then #[] else #[.edge f t]⟩
    (by
      show work r1 ≤ _
      rw [w1]; have := work_le B.state.idle; rw [B.state.size] at this; omega) I1
  have ex : ∀ {b}, Live s.reach b ↔ Path (Edge s.blocks) b := fun {b} =>
    ⟨I2.exact hr h01 hw, fun p => I2.live b (p.mono I2.sub)⟩
  suffices H : reachKillEdge! reach blocks f t = .ok s ∧
      Between E₀ (fun x y => E x y ∧ ¬ (x = f ∧ y = t)) dt N s.blocks s.reach by
    refine ⟨s, H.1, H.2, fun c hc p => ?_⟩
    rcases hl c hc with h | h
    · revert h; cases q <;> simp
    · exact h (((path_iff H.2.sub H.2.keep c).mpr p).mono I2.sub)
  refine ⟨?_, ⟨⟨by rw [I2.total, ← B.total]; exact B.ok.nonempty, I2.match_, I2.nodupP, I2.nodupS⟩,
    ⟨I2.size, fun b s' h => (live_iff h).symm.trans ex, fun b p => I2.loops b (ex.mpr p), hw⟩,
    I2.dom, I2.total, fun x y e => h01 _ _ (I2.sub _ _ e), fun x y e p => ?_, fun x y p e => ?_,
    fun x y e => B.range x y e.1, fun x y e p => ?_⟩⟩
  · have a : (sf == 0) = false := by simpa using h0
    have b : (st == 0) = false := by simpa using hst0
    simp only [reachKillEdge!, aget_some hsf, bind, Except.bind, a, Bool.false_eq_true, ite_false,
      aget_some hst, b, e1, h1, h2]
  · have := (hE x y).mp (I2.sub _ _ e)
    exact ⟨B.sub x y this.1 (p.mono fun _ _ e => sub1 _ _ (I2.sub _ _ e)), this.2⟩
  · refine I2.keep x y ((hE x y).mpr ⟨B.keep x y (p.mono fun _ _ e => sub1 _ _ (I2.sub _ _ e)) e.1, e.2⟩)
      (ex.mpr p)
  · rcases I2.from_ x y e (ex.mpr p) with h | h | ⟨_, h⟩
    · exact ex.mp h
    · rw [hw] at h; simp at h
    · cases h

theorem killAll_spec {E₀ : Int → Int → Prop} {dt : GenericDomTree} {N : Nat}
    (hdt : DomtreeOK E₀ dt) (hr : Reducible E₀) :
    ∀ (ks : List (Int × Int)) (E : Int → Int → Prop) (blocks : Blocks) (reach : CFGReachability),
      Between E₀ E dt N blocks reach → ks.Nodup → (∀ k ∈ ks, E k.1 k.2) →
      ∃ blocks' reach', killAll blocks reach ks = .ok (blocks', reach') ∧
        Between E₀ (fun x y => E x y ∧ (x, y) ∉ ks) dt N blocks' reach'
  | [], E, blocks, reach, B, _, _ => ⟨blocks, reach, rfl, by simpa using B⟩
  | (f, t) :: ks, E, blocks, reach, B, hnd, hE => by
    simp only [List.nodup_cons] at hnd
    obtain ⟨s, h1, B1, -⟩ := killEdge_step hdt hr B (hE (f, t) (List.mem_cons_self ..))
    obtain ⟨b', r', h2, B2⟩ := killAll_spec hdt hr ks _ _ _ B1 hnd.2 (by
      rintro ⟨x, y⟩ hk
      refine ⟨hE _ (List.mem_cons_of_mem _ hk), ?_⟩
      rintro ⟨rfl, rfl⟩
      exact hnd.1 hk)
    refine ⟨b', r', by simp only [killAll, h1, bind, Except.bind]; exact h2, ?_⟩
    have : (fun x y => E x y ∧ (x, y) ∉ (f, t) :: ks) =
        fun x y => (E x y ∧ ¬ (x = f ∧ y = t)) ∧ (x, y) ∉ ks := by
      funext x y; simp only [List.mem_cons, Prod.mk.injEq, not_or, and_assoc]
    rw [this]; exact B2

theorem killEdgesReducible : KillEdgesReducible := by
  intro blocks reach ks ok st hdt hr nd hnd hks
  have B : Between (Edge blocks) (Edge blocks) reach.domtree blocks.size blocks reach :=
    ⟨ok, st, rfl, rfl, fun _ _ e => e, fun _ _ e _ => e, fun _ _ _ e => e, fun x y e => by
      obtain ⟨_, h⟩ := at?_of_mem_succs ((ok.match_ x y e.1).mpr e.2); exact at?_range h, nd⟩
  obtain ⟨b', r', h, B'⟩ := killAll_spec hdt hr ks _ _ _ B hnd hks
  refine ⟨b', r', h, fun b h1 h2 => ?_⟩
  obtain ⟨s, hs⟩ := at?_of_range (a := r'.scc) (i := b) (by rw [B'.state.size, B'.total]; exact ⟨h1, h2⟩)
  refine ⟨s == 0, by simp only [reachUnreachable, aget_some hs]; rfl, ?_⟩
  rw [← path_iff B'.sub B'.keep, ← B'.state.live b s hs]
  simp

end JuliaLean.Proofs.Compiler.src.ssair.tarjan
