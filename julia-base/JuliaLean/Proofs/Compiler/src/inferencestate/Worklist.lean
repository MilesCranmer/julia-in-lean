import JuliaLean.Compiler.src.inferencestate

/-!
`BitSetBoundedMinPrioritySet` against a plain set. It is a priority queue that never loses an
element below `max`, but its `for` loop, its `in` and the element `max` do not follow the set.
-/

namespace JuliaLean.Proofs.Compiler.src.inferencestate

open JuliaLean.Compiler.ssair JuliaLean.Compiler.inferencestate

/-- `x` is waiting in the queue. Elements of `elems` below `min` do not count. -/
def Holds (s : BSBMP) (x : Int) : Prop :=
  (s.minExact = true ∧ s.min ≤ s.max ∧ x = s.min) ∨ (x ∈ s.elems ∧ s.min ≤ x)

/-- The sets that `push!`, `popfirst!` and `isempty` build from an empty one with bound `max`. -/
inductive Built (max : Int) : BSBMP → Prop
  | new : Built max (BSBMP.new max)
  | push {s x} : Built max s → 1 ≤ x → x ≤ max → Built max (s.push x)
  | popfirst {s m s'} : Built max s → s.popfirst = .ok (m, s') → Built max s'
  | isempty {s r s'} : Built max s → s.isempty = .ok (r, s') → Built max s'

/-- As a priority queue the set is right, apart from the element `max`:

* `isempty` is true exactly when no element waits, and changes nothing;
* `popfirst!` returns the least waiting element and removes it alone, and throws an
  `ArgumentError` when no element waits;
* after `push!(s, x)`, `x` waits, and so does every element other than `max` that did before. -/
def QueueSpec : Prop :=
  ∀ (max : Int) (s : BSBMP), 0 ≤ max → Built max s →
    (∃ r s', s.isempty = .ok (r, s') ∧ (r = true ↔ ∀ x, ¬ Holds s x) ∧ ∀ x, Holds s' x ↔ Holds s x) ∧
    ((∀ x, ¬ Holds s x) → s.popfirst = .error "julia:ArgumentError") ∧
    (∀ y, Holds s y → ∃ m s', s.popfirst = .ok (m, s') ∧ Holds s m ∧ (∀ x, Holds s x → m ≤ x) ∧
      ∀ x, Holds s' x ↔ Holds s x ∧ x ≠ m) ∧
    ∀ x, 1 ≤ x → x ≤ max → Holds (s.push x) x ∧ ∀ y, Holds s y → y ≠ max → Holds (s.push x) y

/-- A `for` loop over the set sees the elements that were pushed. -/
def IterateSeesElements : Prop :=
  ∀ (max : Int) (xs : List Int), (∀ x ∈ xs, 1 ≤ x ∧ x ≤ max) →
    ∀ x, x ∈ ((BSBMP.new max).append xs).iterated ↔ x ∈ xs

/-- Every pushed element waits until it is popped, `max` included. -/
def PushKeepsElements : Prop :=
  ∀ (max : Int) (s : BSBMP), Built max s → ∀ x, 1 ≤ x → x ≤ max →
    ∀ y, Holds s y → Holds (s.push x) y

/-- An element is not in the set after `popfirst!` returned it. -/
def PopRemoves : Prop :=
  ∀ (max : Int) (s : BSBMP), Built max s → ∀ m s', s.popfirst = .ok (m, s') → s'.mem m = false

/-! ### Proofs -/

theorem mem_bitsetInsert (x y : Int) : ∀ l, y ∈ bitsetInsert x l ↔ y = x ∨ y ∈ l
  | [] => by simp [bitsetInsert]
  | z :: l => by
    simp only [bitsetInsert]
    split
    · simp
    · split
      · rename_i h; simp only [beq_iff_eq] at h; subst h; simp
      · simp only [List.mem_cons, mem_bitsetInsert x y l]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem sorted_bitsetInsert (x : Int) : ∀ l, l.Pairwise (· < ·) → (bitsetInsert x l).Pairwise (· < ·)
  | [], _ => by simp [bitsetInsert]
  | z :: l, h => by
    simp only [List.pairwise_cons] at h
    simp only [bitsetInsert]
    split
    · rename_i hx
      simp only [List.pairwise_cons, List.mem_cons]
      refine ⟨?_, h⟩
      rintro a (rfl | ha)
      · exact hx
      · exact Int.lt_trans hx (h.1 a ha)
    · split
      · exact List.pairwise_cons.mpr h
      · rename_i h1 h2
        simp only [beq_iff_eq] at h2
        refine List.pairwise_cons.mpr ⟨fun a ha => ?_, sorted_bitsetInsert x l h.2⟩
        rcases (mem_bitsetInsert x a l).mp ha with rfl | ha
        · omega
        · exact h.1 a ha

/-- The least element at or above `m` of a sorted list. -/
theorem find_least (m : Int) : ∀ l : List Int, l.Pairwise (· < ·) →
    match l.find? (m ≤ ·) with
    | some y => y ∈ l ∧ m ≤ y ∧ ∀ x ∈ l, m ≤ x → y ≤ x
    | none => ∀ x ∈ l, ¬ m ≤ x
  | [], _ => by simp
  | z :: l, h => by
    simp only [List.pairwise_cons] at h
    simp only [List.find?_cons]
    by_cases hz : m ≤ z
    · simp only [hz, decide_true]
      refine ⟨List.mem_cons_self .., trivial, fun x hx _ => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Int.le_refl _
      · exact Int.le_of_lt (h.1 x hx)
    · simp only [hz, decide_false]
      have ih := find_least m l h.2
      split at ih
      · rename_i y hy
        rw [hy]
        refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, fun x hx hm => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (hz hm).elim
        · exact ih.2.2 x hx hm
      · rename_i hy
        rw [hy]
        intro x hx hm
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hz hm
        · exact ih x hx hm

structure Good (max : Int) (s : BSBMP) : Prop where
  bound : s.max = max
  sorted : s.elems.Pairwise (· < ·)
  range : ∀ x ∈ s.elems, 1 ≤ x ∧ x ≤ max
  lo : 0 ≤ s.min
  hi : s.min ≤ max + 1

theorem Good.advance {max : Int} {s : BSBMP} (hm : 0 ≤ max) (g : Good max s) (h : s.minExact = false) :
    ∃ s', s.advance = .ok s' ∧ Good max s' ∧ s'.minExact = true ∧ ∀ x, Holds s' x ↔ Holds s x := by
  have hf := find_least s.min s.elems g.sorted
  have nd : s.elems.Nodup := g.sorted.imp fun h => by omega
  simp only [BSBMP.advance, h, Bool.false_eq_true, ite_false]
  refine ⟨_, rfl, ?_⟩
  split at hf
  · rename_i y hy
    obtain ⟨h1, h2, h3⟩ := hf
    have hr := g.range y h1
    have hneg : ¬ y < 0 := by omega
    simp only [hy, Option.getD_some, hneg, ite_false]
    refine ⟨⟨g.bound, g.sorted.sublist (List.erase_sublist ..), fun x hx => g.range x (List.mem_of_mem_erase hx),
      by show 0 ≤ y; omega, by show y ≤ _; omega⟩, trivial, fun x => ?_⟩
    simp only [Holds, h, nd.mem_erase_iff, g.bound, Bool.false_eq_true, false_and, false_or, true_and]
    constructor
    · rintro (⟨-, rfl⟩ | h4)
      · exact ⟨h1, h2⟩
      · exact ⟨h4.1.2, by omega⟩
    · rintro ⟨h4, h5⟩
      by_cases hxy : x = y
      · exact .inl ⟨by omega, hxy⟩
      · exact .inr ⟨⟨hxy, h4⟩, h3 x h4 h5⟩
  · rename_i hy
    have hneg : (-1 : Int) < 0 := by decide
    have hne : s.max + 1 ∉ s.elems := fun h => by have := g.range _ h; have := g.bound; omega
    simp only [hy, Option.getD_none, hneg, ite_true, List.erase_of_not_mem hne]
    have hb := g.bound
    refine ⟨⟨g.bound, g.sorted, g.range, by show 0 ≤ s.max + 1; omega,
      by show s.max + 1 ≤ _; omega⟩, trivial, fun x => ?_⟩
    simp only [Holds, h, Bool.false_eq_true, false_and, false_or, true_and]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
      · omega
      · have := g.range x h1; omega
    · rintro ⟨h1, h2⟩; exact (hf x h1 h2).elim

theorem Good.isempty {max : Int} {s : BSBMP} (hm : 0 ≤ max) (g : Good max s) :
    ∃ r s', s.isempty = .ok (r, s') ∧ Good max s' ∧ (r = true ↔ ∀ x, ¬ Holds s x) ∧
      ∀ x, Holds s' x ↔ Holds s x := by
  have hb := g.bound
  simp only [BSBMP.isempty]
  by_cases h1 : s.min > s.max
  · rw [ite_eq_left h1]
    refine ⟨true, s, rfl, g, ⟨fun _ x hx => ?_, fun _ => rfl⟩, fun _ => Iff.rfl⟩
    rcases hx with ⟨-, h2, -⟩ | ⟨h2, h3⟩
    · omega
    · have := g.range x h2; omega
  · rw [ite_eq_right h1]
    cases h2 : s.minExact with
    | true =>
      refine ⟨false, s, rfl, g, ⟨fun h => (by cases h), fun h => ?_⟩, fun _ => Iff.rfl⟩
      exact (h s.min (.inl ⟨h2, by omega, rfl⟩)).elim
    | false =>
      obtain ⟨s', h3, g', h4, h5⟩ := g.advance hm h2
      have hb' := g'.bound
      simp only [Bool.false_eq_true, ite_false, h3, bind, Except.bind]
      refine ⟨_, s', rfl, g', ?_, h5⟩
      simp only [decide_eq_true_eq, ← h5]
      constructor
      · intro h x hx
        rcases hx with ⟨-, h6, -⟩ | ⟨h6, h7⟩
        · omega
        · have := g'.range x h6; omega
      · intro h
        by_cases h6 : s'.min ≤ s'.max
        · exact (h s'.min (.inl ⟨h4, h6, rfl⟩)).elim
        · omega

theorem Good.popfirst {max : Int} {s : BSBMP} (hm : 0 ≤ max) (g : Good max s) :
    ((∀ x, ¬ Holds s x) ∧ s.popfirst = .error "julia:ArgumentError") ∨
    ∃ m s', s.popfirst = .ok (m, s') ∧ Good max s' ∧ Holds s m ∧ (∀ x, Holds s x → m ≤ x) ∧
      ∀ x, Holds s' x ↔ Holds s x ∧ x ≠ m := by
  -- after `_advance_bsbmp!`, `min` is exact
  have : ∃ s', s.popfirst = (if s'.min > s'.max then .error "julia:ArgumentError"
      else .ok (s'.min, { s' with min := s'.min + 1, minExact := false })) ∧ Good max s' ∧
      s'.minExact = true ∧ ∀ x, Holds s' x ↔ Holds s x := by
    cases h : s.minExact with
    | true =>
      refine ⟨s, ?_, g, h, fun _ => Iff.rfl⟩
      simp only [BSBMP.popfirst, h, ite_true, bind, Except.bind, pure, Except.pure]
      split <;> rfl
    | false =>
      obtain ⟨s', h1, h2⟩ := g.advance hm h
      refine ⟨s', ?_, h2⟩
      simp only [BSBMP.popfirst, h, h1, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]
      split <;> rfl
  obtain ⟨s1, h1, g1, h2, h3⟩ := this
  have hb := g1.bound
  rw [h1]
  by_cases h4 : s1.min > s1.max
  · left
    refine ⟨fun x hx => ?_, by rw [ite_eq_left h4]⟩
    rcases (h3 x).mpr hx with ⟨-, h5, -⟩ | ⟨h5, h6⟩
    · omega
    · have := g1.range x h5; omega
  · right
    have hmin : Holds s1 s1.min := .inl ⟨h2, by omega, rfl⟩
    refine ⟨s1.min, _, by rw [ite_eq_right h4], ?_, (h3 _).mp hmin, fun x hx => ?_, fun x => ?_⟩
    · exact ⟨g1.bound, g1.sorted, g1.range, by have := g1.lo; show 0 ≤ s1.min + 1; omega,
        by show s1.min + 1 ≤ _; omega⟩
    · rcases (h3 x).mpr hx with ⟨-, -, rfl⟩ | ⟨-, h5⟩
      · exact Int.le_refl _
      · exact h5
    · rw [← h3]
      simp only [Holds, h2, Bool.false_eq_true, false_and, false_or, true_and]
      constructor
      · rintro ⟨h5, h6⟩; exact ⟨.inr ⟨h5, by omega⟩, by omega⟩
      · rintro ⟨⟨-, h5⟩ | ⟨h5, h6⟩, h7⟩
        · exact (h7 h5).elim
        · exact ⟨h5, by omega⟩

theorem Good.push {max x : Int} {s : BSBMP} (g : Good max s) (h1 : 1 ≤ x) (h2 : x ≤ max) :
    Good max (s.push x) ∧ Holds (s.push x) x ∧ ∀ y, Holds s y → y ≠ max → Holds (s.push x) y := by
  have hb := g.bound
  have lo := g.lo
  have hi := g.hi
  simp only [BSBMP.push]
  by_cases hx : x ≤ s.min
  · rw [ite_eq_left hx]
    by_cases hc : (s.minExact && s.min < s.max && x != s.min) = true
    · simp only [hc, ite_true]
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
      obtain ⟨⟨h3, h4⟩, h5⟩ := hc
      refine ⟨⟨hb, sorted_bitsetInsert _ _ g.sorted, fun y hy => ?_, by show 0 ≤ x; omega,
        by show x ≤ _; omega⟩, .inl ⟨rfl, by show x ≤ s.max; omega, rfl⟩, fun y hy _ => .inr ⟨?_, ?_⟩⟩
      · rcases (mem_bitsetInsert _ _ _).mp hy with rfl | hy
        · omega
        · exact g.range y hy
      · refine (mem_bitsetInsert _ _ _).mpr ?_
        rcases hy with ⟨-, -, h⟩ | ⟨h, -⟩
        · exact .inl h
        · exact .inr h
      · show x ≤ y
        rcases hy with ⟨-, -, h⟩ | ⟨-, h⟩ <;> omega
    · simp only [hc]
      refine ⟨⟨hb, g.sorted, g.range, by show 0 ≤ x; omega, by show x ≤ _; omega⟩,
        .inl ⟨rfl, by show x ≤ s.max; omega, rfl⟩, fun y hy hne => ?_⟩
      rcases hy with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
      · left
        refine ⟨rfl, by show x ≤ s.max; omega, ?_⟩
        show y = x
        have : s.min < s.max := by omega
        simp only [h3, this, decide_true, Bool.and_self, Bool.true_and, bne_iff_ne, ne_eq,
          Decidable.not_not] at hc
        omega
      · exact .inr ⟨h3, by show x ≤ y; omega⟩
  · rw [ite_eq_right hx]
    refine ⟨⟨hb, sorted_bitsetInsert _ _ g.sorted, fun y hy => ?_, lo, hi⟩,
      .inr ⟨(mem_bitsetInsert _ _ _).mpr (.inl rfl), by show s.min ≤ x; omega⟩, fun y hy _ => ?_⟩
    · rcases (mem_bitsetInsert _ _ _).mp hy with rfl | hy
      · exact ⟨h1, h2⟩
      · exact g.range y hy
    · rcases hy with h | ⟨h3, h4⟩
      · exact .inl h
      · exact .inr ⟨(mem_bitsetInsert _ _ _).mpr (.inr h3), h4⟩

theorem Built.good {max : Int} {s : BSBMP} (hm : 0 ≤ max) (b : Built max s) : Good max s := by
  induction b with
  | new => exact ⟨rfl, .nil, fun _ h => by simp [BSBMP.new] at h, by show 0 ≤ max + 1; omega,
      by show max + 1 ≤ max + 1; omega⟩
  | push _ h1 h2 ih => exact (ih.push h1 h2).1
  | popfirst _ h ih =>
    rcases ih.popfirst hm with ⟨-, h1⟩ | ⟨m, s', h1, g, -⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h; exact g
  | isempty _ h ih =>
    obtain ⟨r, s', h1, g, -⟩ := ih.isempty hm
    rw [h1] at h; cases h; exact g

theorem queueSpec : QueueSpec := by
  intro max s hm b
  have g := b.good hm
  obtain ⟨r, s', h1, -, h2, h3⟩ := g.isempty hm
  refine ⟨⟨r, s', h1, h2, h3⟩, fun h => ?_, fun y hy => ?_, fun x h4 h5 => (g.push h4 h5).2⟩
  · rcases g.popfirst hm with h4 | ⟨m, s', -, -, h4, -⟩
    · exact h4.2
    · exact (h m h4).elim
  · rcases g.popfirst hm with h4 | ⟨m, s', h4, -, h5, h6, h7⟩
    · exact (h4.1 y hy).elim
    · exact ⟨m, s', h4, h5, h6, h7⟩

/-! ### Refutations -/

theorem iterateSeesElements_refuted : ¬ IterateSeesElements := by
  intro h
  have := (h 5 [3] (by decide) 3).mpr (by decide)
  exact absurd this (by decide)

theorem pushKeepsElements_refuted : ¬ PushKeepsElements := by
  intro h
  have b : Built 5 ((BSBMP.new 5).push 5) := .push .new (by decide) (by decide)
  have := h 5 _ b 3 (by decide) (by decide) 5 (.inl ⟨by decide, by decide, by decide⟩)
  rcases this with ⟨-, -, h1⟩ | ⟨h1, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- `push! 1, push! 2, popfirst!` leaves `min = 2` as a lower bound and 2 in `elems`. Then
`push! 2` makes `min = 2` exact, without taking it out of `elems`. -/
theorem popRemoves_refuted : ¬ PopRemoves := by
  intro h
  have b1 : Built 5 ⟨[2], 1, true, 5⟩ :=
    (Built.push (.push .new (by decide : (1 : Int) ≤ 1) (by decide)) (by decide : (1 : Int) ≤ 2) (by decide) :
      Built 5 (((BSBMP.new 5).push 1).push 2))
  have b2 : Built 5 ⟨[2], 2, false, 5⟩ := .popfirst (m := 1) b1 rfl
  have b3 : Built 5 ⟨[2], 2, true, 5⟩ := (Built.push b2 (by decide : (1 : Int) ≤ 2) (by decide) :
    Built 5 (BSBMP.push ⟨[2], 2, false, 5⟩ 2))
  have := h 5 _ b3 2 ⟨[2], 3, false, 5⟩ rfl
  exact absurd this (by decide)

end JuliaLean.Proofs.Compiler.src.inferencestate
