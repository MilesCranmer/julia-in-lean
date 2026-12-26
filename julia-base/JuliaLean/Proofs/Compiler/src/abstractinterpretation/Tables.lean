import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Join

/-!
The slot alias table, the entry state of a block, the definition that reaches a statement, the
arguments of an opaque closure call, and the recursion check of constant propagation.
-/

namespace JuliaLean.Proofs.Compiler.src.abstractinterpretation

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice
open JuliaLean.Proofs.Compiler.src.typelattice JuliaLean.Proofs.Compiler.src.inferenceresult
open JuliaLean.Proofs.Compiler.Tfuncs (cxE)

/-! ## The slot alias table -/

/-- The alias table is right about the slot values `σ`: a slot with an alias has the same value
as the slot it is an alias of (or both have none). -/
def AliasOk {V : Type} (σ : Nat → Option V) (aliases : List Nat) : Prop :=
  ∀ i a : Nat, aliases[i]? = some a → a ≠ 0 → σ (i + 1) = σ a

/-- The alias table stays right (`clear_slot_aliases!`, `update_alias_table!` and
`intersect_alias_tables!`).

* After an assignment or `newvar` of `slot`, the table cleared for `slot` is right about the new
  slot values.
* `lhs = rhs` may also record a new alias. `chaseSSA` finds the slot that `rhs` was read from and
  the statement of the read. The premise is that the slot still has the value of `rhs`
  when the read is this statement, or is in the same block with no definition of the slot since.
* At a join the table is right for a run that comes from either side. If the table did not
  change, the function says so. -/
def AliasTableSound : Prop :=
  ∀ (V : Type) (σ : Nat → Option V) (aliases : List Nat), AliasOk σ aliases →
    (∀ (slot : Nat) (x : Option V), 1 ≤ slot →
      AliasOk (fun s => if s = slot then x else σ s) (clearSlotAliases aliases slot)) ∧
    (∀ (lhs : Nat) (rhs : SlotExpr) (code : List SlotStmt) (defs : List Int) (bbstart currpc : Nat)
      (v : Option V), 1 ≤ lhs →
      (∀ s s' readpc src, (chaseSSA code (code.length + 1) rhs currpc).run s = .ok ((readpc, some src), s') →
        1 ≤ src ∧ ∀ d, defs[src - 1]? = some d →
          (readpc = currpc ∨ (bbstart ≤ readpc ∧ ¬((readpc : Int) < d ∧ d < currpc)) → v = σ src)) →
      defs.length = aliases.length →
      Returns (updateAliasTable aliases (.assign lhs rhs) code defs bbstart currpc)
        (AliasOk (fun s => if s = lhs then v else σ s))) ∧
    (∀ other : List Nat, other.length = aliases.length →
      AliasOk σ (intersectAliasTables aliases other).1 ∧ AliasOk σ (intersectAliasTables other aliases).1 ∧
      ((intersectAliasTables aliases other).2 = false → (intersectAliasTables aliases other).1 = aliases))

theorem getElem?_clear {aliases : List Nat} {slot i a : Nat}
    (h : (clearSlotAliases aliases slot)[i]? = some a) (ha : a ≠ 0) :
    i ≠ slot - 1 ∧ aliases[i]? = some a ∧ a ≠ slot := by
  unfold clearSlotAliases at h
  rw [List.getElem?_set] at h
  split at h
  · split at h
    · cases h; exact absurd rfl ha
    · cases h
  · rename_i hne
    refine ⟨Ne.symm hne, ?_⟩
    rw [List.getElem?_map] at h
    cases hx : aliases[i]? with
    | none => rw [hx] at h; cases h
    | some b =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq] at h
      split at h
      · exact absurd h.symm ha
      · rename_i hb
        subst h
        exact ⟨rfl, by simpa using hb⟩

theorem clear_ok {V : Type} {σ : Nat → Option V} {aliases : List Nat} (h : AliasOk σ aliases)
    {slot : Nat} (x : Option V) (hs : 1 ≤ slot) :
    AliasOk (fun s => if s = slot then x else σ s) (clearSlotAliases aliases slot) := by
  intro i a hi ha
  obtain ⟨h1, h2, h3⟩ := getElem?_clear hi ha
  have : i + 1 ≠ slot := by omega
  simp only [this, h3, ite_false]
  exact h i a h2 ha

theorem intersect_get {dest src : List Nat} {i a : Nat}
    (h : (intersectAliasTables dest src).1[i]? = some a) (ha : a ≠ 0) :
    dest[i]? = some a ∧ src[i]? = some a := by
  unfold intersectAliasTables at h
  simp only [List.getElem?_zipWith] at h
  cases hd : dest[i]? <;> cases hs : src[i]? <;> rw [hd, hs] at h <;> try (cases h; done)
  rename_i d s
  simp only [Option.some.injEq] at h
  split at h
  · exact absurd h.symm ha
  · rename_i hc
    subst h
    simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, not_and, Decidable.not_not] at hc
    exact ⟨rfl, by rw [hc ha]⟩

theorem intersect_unchanged : ∀ {dest src : List Nat}, src.length = dest.length →
    (intersectAliasTables dest src).2 = false → (intersectAliasTables dest src).1 = dest
  | [], _, _, _ => rfl
  | d :: dest, [], h, _ => by simp at h
  | d :: dest, s :: src, h, hc => by
    have ih := @intersect_unchanged dest src (by simpa using h)
    simp only [intersectAliasTables, List.zip_cons_cons, List.any_cons, Bool.or_eq_false_iff,
      List.zipWith_cons_cons] at hc ih ⊢
    rw [ih hc.2]
    congr 1
    rw [hc.1]; rfl

theorem aliasTableSound_proven : AliasTableSound := by
  intro V σ aliases h
  refine ⟨fun slot x hs => clear_ok h x hs, ?_, ?_⟩
  · intro lhs rhs code defs bbstart currpc v hl hread hlen
    have hclear := clear_ok h v hl
    unfold updateAliasTable
    refine returns_bind (Q := fun p => ∀ src, p.2 = some src → 1 ≤ src ∧ ∀ d, defs[src - 1]? = some d →
          (p.1 = currpc ∨ (bbstart ≤ p.1 ∧ ¬((p.1 : Int) < d ∧ d < currpc)) → v = σ src)) ?_ (fun p hp => ?_)
    · rintro s ⟨rp, src⟩ s' hr x hx
      cases hx
      exact hread s s' rp x hr
    obtain ⟨readpc, src⟩ := p
    cases src with
    | none => exact returns_pure hclear
    | some src =>
      obtain ⟨hs1, hval⟩ := hp src rfl
      have record : (∀ d, defs[src - 1]? = some d → v = σ src) →
          Returns (do
            let rhsAlias ← jlIndex (clearSlotAliases aliases lhs) src
            return (clearSlotAliases aliases lhs).set (lhs - 1) (if rhsAlias == 0 then src else rhsAlias) : CM _)
            (AliasOk (fun s => if s = lhs then v else σ s)) := by
        intro hv
        refine returns_bind (returns_jlIndex _ _) (fun ra hra => returns_pure ?_)
        intro i a hi ha
        rw [List.getElem?_set] at hi
        split at hi
        · rename_i heq
          split at hi
          · cases hi
            have hi1 : i + 1 = lhs := by omega
            have hv : v = σ src := by
              have hlt : src - 1 < (clearSlotAliases aliases lhs).length := by
                rcases Nat.lt_or_ge (src - 1) (clearSlotAliases aliases lhs).length with h' | h'
                · exact h'
                · rw [List.getElem?_eq_none h'] at hra; cases hra.2
              have hlt : src - 1 < defs.length := by simpa [clearSlotAliases, hlen] using hlt
              exact hv _ (List.getElem?_eq_getElem hlt)
            simp only [hi1, ite_true]
            split
            · -- the new alias is `src` itself
              split
              · rfl
              · exact hv
            · rename_i hra0
              have hra0 : ra ≠ 0 := by simpa using hra0
              obtain ⟨h1, h2, h3⟩ := getElem?_clear hra.2 hra0
              rw [ite_eq_right h3, hv]
              have := h _ _ h2 hra0
              rwa [show src - 1 + 1 = src by omega] at this
          · cases hi
        · exact hclear i a hi ha
      refine returns_ite (fun hne => ?_) (fun heq => ?_)
      · refine returns_ite (fun _ => returns_pure hclear) (fun hbb => ?_)
        refine returns_bind (returns_jlIndex _ _) (fun d hd => ?_)
        refine returns_ite (fun _ => returns_pure hclear) (fun hd' => ?_)
        refine record (fun d' hd2 => hval d' hd2 (Or.inr ⟨by omega, ?_⟩))
        rw [hd.2] at hd2; cases hd2
        simpa using hd'
      · refine record (fun d' hd2 => hval d' hd2 (Or.inl ?_))
        simpa using heq
  · intro other hlen
    refine ⟨fun i a hi ha => h i a (intersect_get hi ha).1 ha,
      fun i a hi ha => h i a (intersect_get hi ha).2 ha, intersect_unchanged hlen⟩

/-! ## The entry state of a block -/

/-- `update_bbstate!` returns whether the entry state of the block changed, and the block is
inferred again only then. So when it returns false, the `latestworld` flag of the block is what it
was. -/
def UpdateBbstateReportsLatestworld : Prop :=
  ∀ (n : Nat) (E : CEnv) (tmerge : Lattice → LElt → LElt → CM LElt) (Lt : Lattice) (st : BBState)
    (vartable : List VarState) (aliases : List Nat) (saw : Bool) (pc : Nat),
    Returns (updateBbstate n E tmerge Lt st vartable aliases saw pc)
      (fun r => r.2 = false → r.1.sawLatestworld = st.sawLatestworld)

theorem updateBbstateReportsLatestworld_refuted : ¬UpdateBbstateReportsLatestworld := by
  intro h
  have := h 0 cxE (fun _ a _ => pure a) .jlType ⟨some ([], []), false⟩ [] [] true 1 0
    (⟨some ([], []), true⟩, false) 0
    (by simp [updateBbstate, stupdate, intersectAliasTables, Std.Legacy.Range.forIn_eq_forIn_range',
          Std.Legacy.Range.size]
        rfl) rfl
  cases this

/-! ## Conditions about an argument that was assigned -/

/-- A `Bool` result that `bool_rt_to_conditional` turns into a condition is about an argument, so
the slot must still have the definition 0 (the argument itself) where the function returns. -/
def BoolRtToConditionalAboutArgument : Prop :=
  ∀ (n : Nat) (E : CEnv) (Lt : Lattice) (rt : LElt) (info : BestguessInfo) (slot : Nat),
    rt.isInterConditional = false →
    Returns (boolRtToConditional1 n E Lt rt slot info) (fun r => ∀ s t e, r = .interConditional s t e →
      ∃ vs, info.changes[s.toNat - 1]? = some vs ∧ vs.ssadef = 0)

theorem boolRtToConditionalAboutArgument_refuted : ¬BoolRtToConditionalAboutArgument := by
  intro h
  obtain ⟨vs, h1, h2⟩ := h 1 cxE (.conditionals simpleInferenceLattice) (.ty boolTy)
    ⟨.ty boolTy, 1, [.ty anyType], [⟨.const (.long 1), 1, false⟩]⟩ 1 rfl 0
    (.interConditional 1 (.const (.long 1)) (.const (.long 1))) 0 (by rfl) _ _ _ rfl
  cases h1
  cases h2

/-! ## The arguments of an opaque closure call -/

/-- `from_interconditional` takes `argtypes[i]` as the type of the slot that `fargs[i]` reads
(`ArgsOk`). When `abstract_call_unknown` passes on the arguments of a call to an opaque closure,
they are still the types of those slots. -/
def OpaqueClosureArgsPaired : Prop :=
  ∀ (ft env : LElt) (argtypes : List LElt) (slots : List (Option Int)) (vtypes : List VarState),
    (∃ t p s, ft = .partialOpaque t env p s) → argtypes[0]? = some ft →
    (∀ (i : Nat) (s : Int), slots[i]? = some (some s) → (vtypes[s.toNat - 1]?).map (·.typ) = argtypes[i]?) →
    ∀ (i : Nat) (s : Int), slots[i]? = some (some s) →
      (vtypes[s.toNat - 1]?).map (·.typ) = (opaqueClosureArgtypes env argtypes)[i]?

theorem opaqueClosureArgsPaired_refuted : ¬OpaqueClosureArgsPaired := by
  intro h
  have := h (.partialOpaque anyType (.ty anyType) 0 0) (.ty anyType) [.partialOpaque anyType (.ty anyType) 0 0]
    [some 1] [⟨.partialOpaque anyType (.ty anyType) 0 0, 0, false⟩] ⟨_, _, _, rfl⟩ rfl
    (by intro i s hs; cases i with
        | zero => cases hs; rfl
        | succ i => cases hs) 0 1 rfl
  cases this

/-! ## The definition that reaches a statement -/

/-- `slot_ssadef_before(sv, slot, pc)` is the definition of `slot` that a run through the block
of `pc` has at `pc`: the last statement of the block before `pc` that defines the slot, or the
definition at the entry of the block when there is none. -/
def SlotSsadefBeforeSpec : Prop :=
  ∀ (sv : SlotView) (slot pc first last : Nat) (entry : List Int), 1 ≤ first → 1 ≤ slot →
    sv.blocks.find? (fun b => b.1 ≤ pc && pc ≤ b.2.1) = some (first, last, some entry) →
    Returns (slotSsadefBefore sv slot pc) (fun r =>
      (∃ d : Nat, r = d ∧ first ≤ d ∧ d < pc ∧ (sv.code[d - 1]?).map slotDefId = some slot ∧
        ∀ k, d < k → k < pc → (sv.code[k - 1]?).map slotDefId ≠ some slot) ∨
      (entry[slot - 1]? = some r ∧
        ∀ k, first ≤ k → k < pc → (sv.code[k - 1]?).map slotDefId ≠ some slot))

theorem mem_slotDefs {code : List SlotStmt} {slot k : Nat} :
    k ∈ slotDefs code slot ↔ 1 ≤ k ∧ (code[k - 1]?).map slotDefId = some slot := by
  unfold slotDefs
  simp only [List.mem_filterMap, Prod.exists, List.mk_mem_zipIdx_iff_le_and_getElem?_sub]
  constructor
  · rintro ⟨st, i, ⟨h1, h2⟩, h3⟩
    split at h3
    · rename_i h4; cases h3; exact ⟨h1, by rw [h2]; simpa using h4⟩
    · cases h3
  · rintro ⟨h1, h2⟩
    cases hx : code[k - 1]? with
    | none => rw [hx] at h2; cases h2
    | some st =>
      rw [hx] at h2
      exact ⟨st, k, ⟨h1, hx⟩, by simp only [Option.map_some, Option.some.injEq] at h2; simp [h2]⟩

theorem slotDefs_sorted (code : List SlotStmt) (slot : Nat) : (slotDefs code slot).Pairwise (· < ·) := by
  unfold slotDefs
  rw [List.pairwise_filterMap]
  have h : (code.zipIdx 1).Pairwise (fun a b => a.2 < b.2) := by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
    exact List.pairwise_lt_range'
  refine h.imp ?_
  intro a b hab x hx y hy
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
  rw [← hx.2, ← hy.2]; exact hab

theorem getLast_max : ∀ {l : List Nat}, l.Pairwise (· < ·) → ∀ {d}, l.getLast? = some d →
    ∀ k ∈ l, k ≤ d
  | [], _, _, h, _, _ => by cases h
  | [a], _, d, h, k, hk => by simp at h hk; omega
  | a :: b :: l, hp, d, h, k, hk => by
    rw [List.getLast?_cons_cons] at h
    have ih := @getLast_max (b :: l) hp.of_cons d h
    rcases List.mem_cons.1 hk with rfl | hk
    · have := (List.pairwise_cons.1 hp).1 b (by simp)
      have := ih b (by simp)
      omega
    · exact ih k hk

theorem slotSsadefBeforeSpec_proven : SlotSsadefBeforeSpec := by
  intro sv slot pc first last entry hf hs hb
  have hpc : first ≤ pc := by
    have := List.find?_some hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  unfold slotSsadefBefore
  rw [hb]
  simp only []
  have none_after : ∀ (l : Option Nat), ((slotDefs sv.code slot).filter (· ≤ pc - 1)).getLast? = l →
      (∀ d, l = some d → d < first) →
      Returns (jlIndex entry slot) (fun r =>
        (∃ d : Nat, r = d ∧ first ≤ d ∧ d < pc ∧ (sv.code[d - 1]?).map slotDefId = some slot ∧
          ∀ k, d < k → k < pc → (sv.code[k - 1]?).map slotDefId ≠ some slot) ∨
        (entry[slot - 1]? = some r ∧
          ∀ k, first ≤ k → k < pc → (sv.code[k - 1]?).map slotDefId ≠ some slot)) := by
    intro l hl hd
    refine returns_mono (returns_jlIndex _ _) (fun r hr => Or.inr ⟨hr.2, fun k h1 h2 h3 => ?_⟩)
    have hk : k ∈ (slotDefs sv.code slot).filter (· ≤ pc - 1) := by
      rw [List.mem_filter, mem_slotDefs]
      exact ⟨⟨by omega, h3⟩, by simp; omega⟩
    cases l with
    | none => rw [List.getLast?_eq_none_iff] at hl; rw [hl] at hk; cases hk
    | some d =>
      have := getLast_max ((slotDefs_sorted _ _).filter _) hl k hk
      have := hd d rfl
      omega
  split
  · rename_i d hd
    refine returns_ite (fun hfd => returns_pure (Or.inl ⟨d, rfl, hfd, ?_⟩)) (fun hfd => ?_)
    · have hm := List.mem_of_getLast? hd
      rw [List.mem_filter, mem_slotDefs] at hm
      have h1 := hm.1.1
      have h2 : d ≤ pc - 1 := by simpa using hm.2
      refine ⟨by omega, hm.1.2, fun k hk1 hk2 hk3 => ?_⟩
      have := getLast_max ((slotDefs_sorted _ _).filter _) hd k (by
        rw [List.mem_filter, mem_slotDefs]
        exact ⟨⟨by omega, hk3⟩, by simp; omega⟩)
      omega
    · exact none_after _ hd (fun d' h => by cases h; omega)
  · rename_i hd
    exact none_after _ rfl (fun d h => absurd h (hd d))

/-! ## Constant propagation does not nest forever -/

/-- A stack of inference frames as `abstract_call_method_with_const_args` grows it: a frame for
constant propagation is only pushed when `is_constprop_recursed` allows it. `edgecycle` is true
whenever the method instance is already on the stack, which is what `abstract_call_method` finds
in its walk over the call stack. -/
inductive Admitted : List FrameView → Prop
  | nil : Admitted []
  | regular {f stack} : f.constproped = false → Admitted stack → Admitted (f :: stack)
  | constprop {f stack edgecycle edgelimited} : f.constproped = true →
      ((∃ sv ∈ stack, sv.mi = f.mi) → edgecycle = true) →
      (∀ sv ∈ stack, sv.mi = f.mi → sv.method = f.method) →
      isConstpropRecursed edgecycle edgelimited f.mi f.method stack = false →
      Admitted stack → Admitted (f :: stack)

/-- Constant propagation never nests in itself for one method instance. So a stack has at most as
many frames of constant propagation as there are method instances, even when the constants of a
recursive call grow without end. -/
def ConstpropNestingBounded : Prop :=
  ∀ stack : List FrameView, Admitted stack →
    ((stack.filter (·.constproped)).map (·.mi)).Nodup ∧
    ∀ mis : List ObjId, (∀ sv ∈ stack, sv.mi ∈ mis) →
      (stack.filter (·.constproped)).length ≤ mis.length

theorem constpropNestingBounded_proven : ConstpropNestingBounded := by
  intro stack h
  have nd : ((stack.filter (·.constproped)).map (·.mi)).Nodup := by
    induction h with
    | nil => simp
    | regular hf _ ih => simpa [List.filter_cons, hf] using ih
    | @constprop f stack ec el hf hc hm hr _ ih =>
      simp only [List.filter_cons, hf, ite_true, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih⟩
      obtain ⟨sv, hsv, hmi⟩ := List.mem_map.1 hmem
      rw [List.mem_filter] at hsv
      have hec := hc ⟨sv, hsv.1, hmi⟩
      subst hec
      simp only [isConstpropRecursed, Bool.true_and] at hr
      split at hr
      · simp only [isConstpropMethodRecursed, List.any_eq_false] at hr
        exact hr sv hsv.1 (by simp [hsv.2, hm sv hsv.1 hmi])
      · simp only [isConstpropEdgeRecursed, List.any_eq_false] at hr
        exact hr sv hsv.1 (by simp [hsv.2, hmi])
  refine ⟨nd, fun mis hmis => ?_⟩
  have := nd.length_le_of_subset (l₂ := mis) (by
    intro x hx
    obtain ⟨sv, hsv, rfl⟩ := List.mem_map.1 hx
    exact hmis sv (List.mem_filter.1 hsv).1)
  simpa using this

end JuliaLean.Proofs.Compiler.src.abstractinterpretation
