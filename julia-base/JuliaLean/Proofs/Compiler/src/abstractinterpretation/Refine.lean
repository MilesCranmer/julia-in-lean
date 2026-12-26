import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Sem

/-!
The three ways a state changes: a branch on a condition (`conditional_change`), an assignment
(`stoverwrite1!`) and a join (`stupdate!`). Each keeps the state right about the run.
-/

namespace JuliaLean.Proofs.Compiler.src.abstractinterpretation

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice
open JuliaLean.Proofs.Compiler.src.typelattice JuliaLean.Proofs.Compiler.src.inferenceresult

/-! ## The branch on a condition -/

theorem ssadefs_set {vt : List VarState} {i : Nat} {vs : VarState} {typ : LElt} {u : Bool}
    (h : vt[i]? = some vs) : ssadefs (vt.set i ⟨typ, vs.ssadef, u⟩) = ssadefs vt := by
  funext s
  unfold ssadefs
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  rw [List.getElem?_set]
  split
  · rename_i heq; subst heq
    have hl : s.toNat - 1 < vt.length := by
      rcases Nat.lt_or_ge (s.toNat - 1) vt.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    rw [List.getElem?_eq_getElem hl] at h
    simp only [Option.some.injEq] at h
    simp [hl, h]
  · rfl

/-- `strefine1!` keeps a state right when the new type and the new `undef` are right. -/
theorem returns_strefine1 {S : Sem} {σ : Env S} {vt : List VarState} (hst : StateOk S σ vt)
    {r : StateRefinement}
    (h1 : ∀ v, σ r.slot = some v → Sat S σ (ssadefs vt) r.newtyp v)
    (h2 : σ r.slot = none → r.undef = true) :
    Returns (strefine1 vt r) (fun vt' => StateOk S σ vt' ∧ ssadefs vt' = ssadefs vt ∧
      vt'.length = vt.length) := by
  unfold strefine1
  refine returns_bind (returns_vtGet _ _) (fun old ⟨hs, hold⟩ => ?_)
  refine returns_pure ⟨?_, ssadefs_set hold, by simp⟩
  intro i vs hi
  rw [ssadefs_set hold]
  rw [List.getElem?_set] at hi
  split at hi
  · rename_i heq
    have hidx : ((i : Int) + 1) = r.slot := by omega
    split at hi
    · cases hi; rw [hidx]; exact ⟨h1, h2⟩
    · cases hi
  · exact hst i vs hi

/-- `conditional_change` on the branch that belongs to the value `v` of the condition, followed
by `strefine1!`. -/
theorem conditionalChange_ok {S : Sem} {σ : Env S} {vt : List VarState}
    {n : Nat} {E : CEnv} {Lt : Lattice} {slot d : Int} {t e : LElt} {isdef : Bool} {v : S.V}
    {branch : Bool} (hst : StateOk S σ vt) (hv : v = if branch then S.tr else S.fa)
    (hc : SatW S σ (ssadefs vt) (.conditional slot d t e isdef) v) (hd : d = ssadefs vt slot) :
    Returns (conditionalChange n E Lt vt (.conditional slot d t e isdef) branch)
      (fun r => ∀ ref, r = some ref →
        Returns (strefine1 vt ref) (fun vt' => StateOk S σ vt' ∧ ssadefs vt' = ssadefs vt ∧
          vt'.length = vt.length)) := by
  obtain ⟨hpt, hpe, -, hcur⟩ := hc
  have hcur := hcur hd
  -- what the branch type says
  have hmem : ∀ x, σ slot = some x → S.Mem (if branch then t else e) x := by
    cases branch
    · exact hcur.2 hv
    · exact (hcur.1 hv).1
  have hplain : Plain (if branch then t else e) := by cases branch <;> assumption
  have hdef : isdef = true → branch = true → σ slot ≠ none := by
    rintro h1 rfl; exact (hcur.1 hv).2 h1
  unfold conditionalChange
  simp only []
  refine returns_bind (returns_vtGet _ _) (fun vs ⟨hs, hvs⟩ => ?_)
  have hcast : ((slot.toNat - 1 : Nat) : Int) + 1 = slot := by omega
  have hold := hst _ _ hvs
  rw [hcast] at hold
  -- the refinement to the branch type
  have main : Returns (do
      let newtyp ← narrowMustalias n E Lt (if branch then t else e) vs.typ
      let newtyp ← narrowLimitedTyp newtyp vs.typ
      return some (⟨slot, newtyp, if isdef then !branch else vs.undef⟩ : StateRefinement) : CM _)
      (fun r => ∀ ref, r = some ref →
        Returns (strefine1 vt ref) (fun vt' => StateOk S σ vt' ∧ ssadefs vt' = ssadefs vt ∧
          vt'.length = vt.length)) := by
    refine returns_bind (Q := fun r => ∀ x, σ slot = some x → Sat S σ (ssadefs vt) r x) ?_ (fun r hr => ?_)
    · intro s r s' hr x hx
      exact returns_narrowMustalias hplain (hmem x hx) (hold.1 x hx) s r s' hr
    refine returns_bind (Q := fun r => ∀ x, σ slot = some x → Sat S σ (ssadefs vt) r x) ?_ (fun r₂ hr₂ => ?_)
    · intro s r₂ s' hr₂ x hx
      have := returns_narrowLimited r vs.typ (fun _ => sat_ignore_unlimited (hr x hx)) s r₂ s' hr₂
      exact (sat_congr this.1).2 (hr x hx)
    refine returns_pure (fun ref href => ?_)
    cases href
    refine returns_strefine1 hst hr₂ (fun hn => ?_)
    cases isdef
    · exact hold.2 hn
    · cases branch
      · rfl
      · exact absurd hn (hdef rfl rfl)
  have rest : ∀ c : Bool, Returns (if c = true then (do
      if isdef && branch && vs.undef then
        return some (⟨slot, vs.typ, false⟩ : StateRefinement)
      return none : CM (Option StateRefinement)) else (do
      let newtyp ← narrowMustalias n E Lt (if branch then t else e) vs.typ
      let newtyp ← narrowLimitedTyp newtyp vs.typ
      return some (⟨slot, newtyp, if isdef then !branch else vs.undef⟩ : StateRefinement) : CM _))
      (fun r => ∀ ref, r = some ref →
        Returns (strefine1 vt ref) (fun vt' => StateOk S σ vt' ∧ ssadefs vt' = ssadefs vt ∧
          vt'.length = vt.length)) := by
    intro c
    refine returns_ite (fun _ => ?_) (fun _ => main)
    refine returns_ite (fun hh => returns_pure (fun ref href => ?_)) (fun _ => returns_pure (fun _ h => by cases h))
    cases href
    simp only [Bool.and_eq_true] at hh
    exact returns_strefine1 hst hold.1 (fun hn => absurd hn (hdef hh.1.1 hh.1.2))
  refine returns_ite (fun _ => ?_) (fun _ => main)
  refine returns_bind (returns_true _) (fun wm _ => ?_)
  refine returns_bind (returns_true _) (fun c _ => ?_)
  exact rest (!c)

/-- A branch on a condition keeps the state right (`apply_refinement!` on the `Conditional` of a
`GotoIfNot`): if the state is right, the condition has the value of the branch, and
`conditional_valid` accepts it, the state with the refined slot is right. The refined types and
the `undef` flag come from `conditional_change`. -/
def ConditionalChangeSound : Prop :=
  ∀ (S : Sem) (σ : Env S) (vt : List VarState) (n : Nat) (E : CEnv) (Lt : Lattice) (condt : LElt)
    (branch : Bool),
    StateOk S σ vt → condt.isLimited = false →
    Sat S σ (ssadefs vt) condt (if branch then S.tr else S.fa) →
    Returns (do
      if ← conditionalValid condt vt then
        if let some ref ← conditionalChange n E Lt vt condt branch then
          return ← strefine1 vt ref
      return vt)
      (StateOk S σ)

theorem conditionalChangeSound_proven : ConditionalChangeSound := by
  intro S σ vt n E Lt condt branch hst hl hc
  cases condt <;> try (exact fun s r s' h => by cases h)
  case conditional slot d t e isdef =>
    refine returns_bind (Q := fun b => b = true → d = ssadefs vt slot) ?_ (fun b hb => ?_)
    · unfold conditionalValid
      refine returns_ite (fun _ => returns_jlThrow _ _ _) (fun _ => ?_)
      refine returns_bind (returns_vtGet _ _) (fun x hx => returns_pure (fun h => ?_))
      rw [ssadefs_some hx.1 hx.2]; exact (eq_of_beq h).symm
    refine returns_ite (fun h => ?_) (fun _ => returns_pure hst)
    refine returns_bind (conditionalChange_ok hst rfl hc (hb h)) (fun r hr => ?_)
    cases r with
    | none => exact returns_pure hst
    | some ref => exact returns_mono (hr ref rfl) (fun _ h => h.1)

/-! ## Assignment -/

/-- The slot and definition that a `Conditional` or `MustAlias` refers to, also inside a
`LimitedAccuracy`. -/
def refersTo (x : LElt) : Option (Int × Int) := wrapperSsadef (ignorelimited x)

/-- A `Conditional` or `MustAlias` about a slot says nothing any more once the slot has another
definition. `slot = v` at statement `pc` gives the slot the type of `v` and the definition `pc`.
The state is then right about the new values, although no entry of the table is changed or removed.

The premise is that nothing refers to the definition `pc` of `slot` yet. In a loop that is what
the join at the loop header ensures (`stateJoinSound_proven`): there the slot has
another definition on the other edge, and `renumber_slotwrapper` drops or renumbers the references
to `pc`. Without it, `compiler-isa-flag-loop` was a wrong result on earlier versions. -/
def AssignmentSound : Prop :=
  ∀ (S : Sem) (σ : Env S) (vt : List VarState) (slot pc : Int) (typ : LElt) (v : S.V),
    StateOk S σ vt → Sat S σ (ssadefs vt) typ v →
    refersTo typ ≠ some (slot, pc) → (∀ vs ∈ vt, refersTo vs.typ ≠ some (slot, pc)) →
    Returns (stoverwrite1 vt slot ⟨typ, pc, false⟩)
      (StateOk S (fun s => if s = slot then some v else σ s))

theorem sat_assign {S : Sem} {σ : Env S} {δ δ' : Int → Int} {slot pc : Int} {v w : S.V} {x : LElt}
    (h : Sat S σ δ x w) (hr : refersTo x ≠ some (slot, pc)) (h1 : δ' slot = pc)
    (h2 : ∀ s, s ≠ slot → δ' s = δ s) :
    Sat S (fun s => if s = slot then some v else σ s) δ' x w := by
  unfold Sat at *
  unfold refersTo at hr
  cases hx : ignorelimited x <;> rw [hx] at h hr <;> try exact h
  case conditional s d t e i =>
    refine ⟨h.1, h.2.1, h.2.2.1, fun hd => ?_⟩
    by_cases hs : s = slot
    · subst hs; exact absurd (by simp [wrapperSsadef, hd, h1]) hr
    · simp only [hs, ite_false]; exact h.2.2.2 (by rw [hd, h2 s hs])
  case mustAlias s d vt k f =>
    refine ⟨h.1, h.2.1, h.2.2.1, fun hd => ?_⟩
    by_cases hs : s = slot
    · subst hs; exact absurd (by simp [wrapperSsadef, hd, h1]) hr
    · simp only [hs, ite_false]; exact h.2.2.2 (by rw [hd, h2 s hs])

theorem assignmentSound_proven : AssignmentSound := by
  intro S σ vt slot pc typ v hst hs hr hvt
  unfold stoverwrite1
  refine returns_bind (returns_vtGet _ _) (fun old ⟨h1, hold⟩ => returns_pure ?_)
  have hlt : slot.toNat - 1 < vt.length := by
    rcases Nat.lt_or_ge (slot.toNat - 1) vt.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hold; cases hold
  have hd1 : ssadefs (vt.set (slot.toNat - 1) ⟨typ, pc, false⟩) slot = pc :=
    ssadefs_some (vs := ⟨typ, pc, false⟩) h1 (by simp [hlt])
  have hd2 : ∀ s, s ≠ slot → ssadefs (vt.set (slot.toNat - 1) ⟨typ, pc, false⟩) s = ssadefs vt s := by
    intro s hs
    unfold ssadefs
    refine ite_congr rfl (fun _ => rfl) (fun h => ?_)
    rw [List.getElem?_set_ne (by omega)]
  intro i vs hi
  rw [List.getElem?_set] at hi
  split at hi
  · rename_i heq
    have hidx : ((i : Int) + 1) = slot := by omega
    cases hi
    simp only [hidx, ite_true, Option.some.injEq, reduceCtorEq, false_implies, and_true]
    rintro w rfl
    exact sat_assign hs hr hd1 hd2
  · rename_i hne
    have hidx : ((i : Int) + 1) ≠ slot := by omega
    simp only [hidx, ite_false]
    exact ⟨fun w hw => sat_assign ((hst i vs hi).1 w hw) (hvt vs (List.mem_of_getElem? hi)) hd1 hd2,
      (hst i vs hi).2⟩

end JuliaLean.Proofs.Compiler.src.abstractinterpretation
