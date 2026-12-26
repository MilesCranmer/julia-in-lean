import JuliaLean.Proofs.Compiler.src.ssair.passes.Run

/-!
The type operations that SROA and ADCE use are right for every value: the comparisons that
`lift_comparison!` folds, and the narrower type that `adce_pass!` gives a φ-node.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes.Types

open JuliaLean.Compiler.ssair.IR
open JuliaLean.Compiler.ssair.passes.Immutable
open JuliaLean.Proofs.Compiler.src.ssair.passes.Run

/-- `v isa t`. -/
def Has (v : Val) : Ty → Prop
  | .const l => v = ofLit l
  | t => v.bit &&& t.bits ≠ 0

/-- A value that Julia code can have, so not a token of the optimizer. -/
def Real : Val → Prop
  | .lit (.token _) => False
  | _ => True

theorem bit_pow {v : Val} (h : Real v) : ∃ k, k < 6 ∧ v.bit = 2 ^ k := by
  match v with
  | .lit .nothing => exact ⟨0, by decide, rfl⟩
  | .lit (.bool _) => exact ⟨1, by decide, rfl⟩
  | .lit (.int _) => exact ⟨2, by decide, rfl⟩
  | .lit (.big _) => exact ⟨3, by decide, rfl⟩
  | .lit (.pr ..) | .lit (.pr1 _) => exact ⟨5, by decide, rfl⟩
  | .lit (.token _) => exact h.elim
  | .tup .. => exact ⟨4, by decide, rfl⟩
  | .str _ | .str2 .. => exact ⟨5, by decide, rfl⟩

theorem pow_and (k m : Nat) : 2 ^ k &&& m ≠ 0 ↔ m.testBit k = true := by
  rw [Nat.and_comm, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.testBit_eq_decide_div_mod_eq (x := m) (i := k)
  constructor
  · intro h
    rw [← this]
    cases hb : m.testBit k with
    | true => rfl
    | false =>
      refine absurd ?_ h
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : k = i
      · subst hi; simp [Nat.testBit_and, hb]
      · simp [Nat.testBit_and, hi]
  · intro h h0
    rw [← this] at h
    have := congrArg (·.testBit k) h0
    simp [Nat.testBit_and, h] at this

theorem real_ofLit {l : Lit} (h : ∀ b, l ≠ .token b) : Real (ofLit l) := by
  cases l <;> simp_all [ofLit, Real]

/-- `Val.bit` of a constant is the bit of its type. -/
theorem bit_ofLit {l : Lit} (h : ∀ b, l ≠ .token b) : (ofLit l).bit = (Ty.const l).bits := by
  cases l <;> first | rfl | simp_all

theorem ofLit_inj : ∀ {a b : Lit}, ofLit a = ofLit b → a = b
  | .pr a b, .pr c d, h => by
    simp only [ofLit, Val.str2.injEq] at h
    rw [ofLit_inj h.1, ofLit_inj h.2]
  | .pr1 a, .pr1 b, h => by
    simp only [ofLit, Val.str.injEq] at h
    rw [ofLit_inj h]
  | .pr .., .pr1 _, h | .pr1 _, .pr .., h => by simp [ofLit] at h
  | .pr .., .nothing, h | .pr .., .bool _, h | .pr .., .int _, h | .pr .., .big _, h | .pr .., .token _, h
  | .pr1 _, .nothing, h | .pr1 _, .bool _, h | .pr1 _, .int _, h | .pr1 _, .big _, h | .pr1 _, .token _, h
  | .nothing, .pr .., h | .bool _, .pr .., h | .int _, .pr .., h | .big _, .pr .., h | .token _, .pr .., h
  | .nothing, .pr1 _, h | .bool _, .pr1 _, h | .int _, .pr1 _, h | .big _, .pr1 _, h | .token _, .pr1 _, h => by
    simp [ofLit] at h
  | .nothing, .nothing, _ => rfl
  | .bool _, .bool _, h | .int _, .int _, h | .big _, .big _, h | .token _, .token _, h => by
    simpa [ofLit] using h
  | .nothing, .bool _, h | .nothing, .int _, h | .nothing, .big _, h | .nothing, .token _, h
  | .bool _, .nothing, h | .bool _, .int _, h | .bool _, .big _, h | .bool _, .token _, h
  | .int _, .nothing, h | .int _, .bool _, h | .int _, .big _, h | .int _, .token _, h
  | .big _, .nothing, h | .big _, .bool _, h | .big _, .int _, h | .big _, .token _, h
  | .token _, .nothing, h | .token _, .bool _, h | .token _, .int _, h | .token _, .big _, h => by
    simp [ofLit] at h

/-- A value has a bit in its type. -/
theorem has_bits {v : Val} {t : Ty} (hv : Real v) (h : Has v t) : v.bit &&& t.bits ≠ 0 := by
  match t with
  | .const l =>
    have hl : ∀ b, l ≠ .token b := by
      rintro b rfl; subst h; exact hv
    have h' : v = ofLit l := h
    subst h'
    rw [bit_ofLit hl, Nat.and_self, ← bit_ofLit hl]
    obtain ⟨k, _, hk⟩ := bit_pow hv
    rw [hk]; exact Nat.ne_of_gt (Nat.two_pow_pos k)
  | .any | .bottom | .nothing | .bool | .int | .big | .tup | .str | .intBool | .union _ => exact h

theorem widen_bits (t : Ty) (h : ∀ b, t ≠ .const (.token b)) : t.widen.bits = t.bits := by
  cases t <;> try rfl
  rename_i l; cases l <;> first | rfl | simp_all

/-- Two types of one value meet. -/
theorem meets_of_has {v : Val} {a b : Ty} (hv : Real v) (ha : Has v a) (hb : Has v b) :
    a.widen.meets b.widen = true := by
  have nt : ∀ {t : Ty}, Has v t → ∀ u, t ≠ .const (.token u) := by
    rintro t h u rfl; have h' : v = ofLit (.token u) := h; subst h'; exact hv
  obtain ⟨k, _, hk⟩ := bit_pow hv
  have ha := has_bits hv ha |> fun h => (pow_and k _).mp (hk ▸ h)
  have hb := has_bits hv hb |> fun h => (pow_and k _).mp (hk ▸ h)
  simp only [Ty.meets, widen_bits a (nt ‹Has v a›), widen_bits b (nt ‹Has v b›), bne_iff_ne]
  intro h0
  have := congrArg (·.testBit k) h0
  simp [Nat.testBit_and, ha, hb] at this

/-! ## The entries that `adce_pass!` drops -/

/-- An entry of a φ-node that `adce_pass!` drops has a type that no value of the new type has. -/
def DroppedEntries : Prop := ∀ (v : Val) (entry new : Ty), Real v → Has v entry →
  (!entry.widen.meets new.widen) = true → ¬ Has v new

theorem droppedEntries : DroppedEntries := by
  intro v entry new hv he hd hn
  rw [meets_of_has hv he hn] at hd
  exact absurd hd (by decide)

/-! ## The new type of a φ-node -/

theorem bits_ofBits {m : Nat} (h : m < 64) : (Ty.ofBits m).bits = m := by
  unfold Ty.ofBits
  rw [if_neg (by omega)]
  split <;> rfl

theorem ofBits_has {v : Val} {m : Nat} (hv : Real v) : v.bit &&& m ≠ 0 → Has v (Ty.ofBits m) := by
  intro h
  obtain ⟨k, hk, hb⟩ := bit_pow hv
  have key : v.bit &&& (Ty.ofBits m).bits ≠ 0 := by
    by_cases hm : m < 64
    · rwa [bits_ofBits hm]
    · unfold Ty.ofBits
      rw [if_pos (by omega), hb, pow_and]
      show (127 : Nat).testBit k = true
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  revert key
  unfold Ty.ofBits
  split
  · exact id
  · split <;> exact id

theorem eq_nothing {v : Val} (hv : Real v) (h : Has v .nothing) : v = .lit .nothing := by
  match v with
  | .lit .nothing => rfl
  | .lit (.bool _) | .lit (.int _) | .lit (.big _) | .lit (.pr ..) | .lit (.pr1 _)
  | .tup .. | .str _ | .str2 .. => exact (h (by simp [Val.bit, Lit.typeof, Ty.bits])).elim
  | .lit (.token _) => exact hv.elim

theorem sub_has {v : Val} {a b : Ty} (hv : Real v) (h : Has v a) (hs : a.sub b = true) :
    v.bit &&& b.bits ≠ 0 := by
  obtain ⟨k, _, hb⟩ := bit_pow hv
  have ha := (pow_and k _).mp (hb ▸ has_bits hv h)
  rw [hb, pow_and]
  have := congrArg (·.testBit k) (beq_iff_eq.mp hs)
  simpa [Nat.testBit_and, ha] using this

/-- `a ⊑ b` is right. -/
theorem le_has {v : Val} {a b : Ty} (hv : Real v) (h : Has v a) (hle : a.le b = true) : Has v b := by
  have bot : ¬ Has v .bottom := fun h => h (Nat.and_zero _)
  unfold Ty.le at hle
  split at hle
  · rw [← beq_iff_eq.mp hle]; exact h
  · rcases Bool.or_eq_true _ _ |>.mp hle with h' | h' <;> rw [beq_iff_eq.mp h'] at h
    · exact eq_nothing hv h
    · exact (bot h).elim
  · rw [beq_iff_eq.mp hle] at h; exact (bot h).elim
  · have := sub_has hv h hle
    cases b <;> first | exact this | simp_all

/-- `tmerge(a, b)` has the values of both types. -/
theorem merge_has {v : Val} {a b : Ty} (hv : Real v) (h : Has v a ∨ Has v b) : Has v (a.merge b) := by
  unfold Ty.merge
  split
  · exact h.elim (le_has hv · ‹_›) id
  · split
    · exact h.elim id (le_has hv · ‹_›)
    · apply ofBits_has hv
      obtain ⟨k, _, hb⟩ := bit_pow hv
      rw [hb, pow_and, Nat.testBit_or, Bool.or_eq_true]
      exact h.imp (fun h => (pow_and k _).mp (hb ▸ has_bits hv h))
        (fun h => (pow_and k _).mp (hb ▸ has_bits hv h))

/-- The type that `adce_pass!` collects for a φ-node, from `Union{}` and the types of the π-nodes and
φ-nodes that use it, has every value that one of these uses can have. -/
def NarrowedPhiType : Prop := ∀ (v : Val) (uses : List Ty) (t : Ty), Real v → t ∈ uses → Has v t →
  Has v (uses.foldl Ty.merge .bottom)

theorem foldl_has {v : Val} (hv : Real v) : ∀ (uses : List Ty) (acc : Ty),
    (Has v acc ∨ ∃ t ∈ uses, Has v t) → Has v (uses.foldl Ty.merge acc)
  | [], _, h => h.elim id fun ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | u :: us, acc, h => by
    apply foldl_has hv us
    rcases h with h | ⟨t, ht, h⟩
    · exact .inl (merge_has hv (.inl h))
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact .inl (merge_has hv (.inr h))
      · exact .inr ⟨t, ht, h⟩

theorem narrowedPhiType : NarrowedPhiType := fun _ uses t hv ht h => foldl_has hv uses .bottom (.inr ⟨t, ht, h⟩)

/-! ## Comparisons of leaves -/

/-- The type of `v === w` that `lift_comparison!` uses has the real result. -/
def EgalLeaf : Prop := ∀ (v w : Val) (a b : Ty), Real v → Real w → Has v a → Has w b →
  Has (.lit (.bool (v == w))) (egalTfunc a b)

theorem egalLeaf : EgalLeaf := by
  intro v w a b hv hw ha hb
  unfold egalTfunc
  split
  · rename_i l m
    have ha : v = ofLit l := ha
    have hb : w = ofLit m := hb
    show Val.lit _ = Val.lit _
    subst ha hb
    congr 2
    by_cases h : l = m
    · subst h; simp
    · have h' : ofLit l ≠ ofLit m := fun e => h (ofLit_inj e)
      rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
  · rw [show v = .lit .nothing from ha, eq_nothing hw hb]; rfl
  · rw [show w = .lit .nothing from hb, eq_nothing hv ha]; rfl
  · split
    · show (2 : Nat) &&& 2 ≠ 0; decide
    · rename_i hm
      show Val.lit _ = Val.lit _
      have : v ≠ w := by rintro rfl; exact hm (meets_of_has hv ha hb)
      rw [beq_eq_false_iff_ne.mpr this]

/-- The type of `isa(v, T)` that `lift_comparison!` uses has the real result, where `T` is the union
that the bits of `m` name. -/
def IsaLeaf : Prop := ∀ (v : Val) (a : Ty) (m : Nat), Real v → m < 64 → Has v a →
  Has (.lit (.bool (v.bit &&& m != 0))) (isaTfunc a (Ty.ofBits m))

theorem isaLeaf : IsaLeaf := by
  intro v a m hv hm ha
  have hbits := bits_ofBits hm
  have ofb : Has v (Ty.ofBits m) → v.bit &&& m ≠ 0 := fun h => hbits ▸ has_bits hv h
  have no : ¬ Has v (Ty.ofBits m) → (v.bit &&& m != 0) = false := fun h => by
    simpa using fun h' => h (ofBits_has hv h')
  unfold isaTfunc
  split
  · have := ofb (le_has hv ha ‹_›)
    show Val.lit _ = Val.lit _
    simp [this]
  · rename_i hle
    split
    · rename_i l
      have hv' : v = ofLit l := ha
      show Val.lit _ = Val.lit _
      rw [no]
      intro h
      apply hle
      have ht : ∀ b, l ≠ .token b := by rintro b rfl; subst hv'; exact hv
      have hb : v.bit = (Ty.const l).bits := hv' ▸ bit_ofLit ht
      obtain ⟨k, _, hk⟩ := bit_pow hv
      have hs : (Ty.const l).sub (Ty.ofBits m) = true := by
        unfold Ty.sub
        rw [hbits, ← hb, beq_iff_eq, hk]
        have h1 := (pow_and k m).mp (hk ▸ ofb h)
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : k = i
        · subst hi; simp [Nat.testBit_and, h1]
        · simp [Nat.testBit_and, hi]
      revert hs
      unfold Ty.ofBits
      split
      · exact id
      · split <;> exact id
    · split
      · show (2 : Nat) &&& 2 ≠ 0; decide
      · rename_i hm'
        show Val.lit _ = Val.lit _
        rw [no]
        intro h
        apply hm'
        obtain ⟨k, _, hk⟩ := bit_pow hv
        have h1 := (pow_and k _).mp (hk ▸ has_bits hv ha)
        have h2 := (pow_and k _).mp (hk ▸ has_bits hv h)
        simp only [Ty.meets, bne_iff_ne]
        intro h0
        have := congrArg (·.testBit k) h0
        simp [Nat.testBit_and, h1, h2] at this

end JuliaLean.Proofs.Compiler.src.ssair.passes.Types
