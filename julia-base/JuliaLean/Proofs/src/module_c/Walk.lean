import JuliaLean.src.module_c

/-!
Agreement of the C walk and the Julia walk over imports, and the order in which `using`s are combined.
-/

namespace JuliaLean.Proofs.src.module_c

open JuliaLean.C.Module

/-- `jl_walk_binding_inplace`, `jl_walk_binding_inplace_depwarn` and `walk_binding_partition` of the compiler
end at the same binding and partition, and the last two agree on the deprecation warning. They also create
the same partitions on the way, and fail in the same way. -/
def WalksAgree : Prop :=
  ∀ (fuel : Nat) (b : BId) (p : Part) (w : Nat),
    walk b p w fuel =
      (fun r => (r.2.binding, r.2.part)) <$> walkBindingPartition fuel b p w false ∧
    walkDepwarn b p w false false false fuel =
      (fun r => (r.2.binding, r.2.part, r.2.depwarn)) <$> walkBindingPartition fuel b p w false

theorem walk_eq (w : Nat) : ∀ (fuel : Nat) (b : BId) (p : Part) (lo hi : Nat) (e d : Bool),
    walk b p w fuel =
      (fun r => (r.2.binding, r.2.part)) <$> walkBindingPartitionLoop b p w lo hi e d fuel := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro b p lo hi e d
    unfold walk walkBindingPartitionLoop isLeafPartition
    split
    · simp
    · generalize p.restr = x
      cases x with
      | binding b' =>
        simp only [map_bind]
        congr 1
        funext p'
        exact ih _ _ _ _ _ _
      | _ => rfl

theorem bindingImport_cases {k : Kind} (h : k.isBindingImport = true) :
    decide (k ≠ .implicitGlobal) = k.isExplicitImport := by cases k <;> first | rfl | cases h

theorem walkDepwarn_eq (w : Nat) : ∀ (fuel : Nat) (b : BId) (p : Part) (lo hi : Nat) (e d : Bool),
    walkDepwarn b p w e false d fuel = (fun r => (r.2.binding, r.2.part, r.2.depwarn)) <$>
      walkBindingPartitionLoop b p w lo hi e (d || (!e && p.flags.depwarn)) fuel := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro b p lo hi e d
    have hf : (if (!e && !false) = true then d || p.flags.depwarn else d) =
        (d || (!e && p.flags.depwarn)) := by cases e <;> simp
    unfold walkDepwarn walkBindingPartitionLoop isLeafPartition
    dsimp only
    rw [hf]
    split
    · simp
    · next hk =>
      have hk : p.kind.isBindingImport = true := by simpa using hk
      generalize p.restr = x
      cases x with
      | binding b' =>
        simp only [map_bind]
        congr 1
        funext p'
        rw [bindingImport_cases hk]
        exact ih _ _ _ _ _ _
      | _ => rfl

theorem walksAgree_proven : WalksAgree := by
  intro fuel b p w
  constructor
  · exact walk_eq w fuel b p _ _ _ _
  · have := walkDepwarn_eq w fuel b p p.minW p.maxW false false
    simpa [walkBindingPartition] using this

/-- What `update_implicit_resolution` decides for the partition: where the name comes from, the worlds, if
it is exported again, and if a cycle was seen. -/
def decision (r : Resolution) : Kind × Restr × Nat × Nat × Bool × Bool :=
  (r.kind, r.restr, r.minW, r.maxW, r.sawCycle, r.reexported)

/-- The order in which the sources of a name are combined does not matter. An ambiguous source has no
restriction, as in `jl_resolve_implicit_import`. -/
def SourceOrderIrrelevant : Prop :=
  ∀ (t : Resolution) (rs rs' : List Resolution), rs.Perm rs' →
    (∀ r ∈ rs, r.kind = .failed → r.restr = .null) →
    decision (rs.foldl updateResolution t) = decision (rs'.foldl updateResolution t)

def updateDecision (t : Kind × Restr × Nat × Nat × Bool × Bool) (r : Resolution) :
    Kind × Restr × Nat × Nat × Bool × Bool :=
  let (k, x, lo, hi, c, e) := t
  let c := c || r.sawCycle || r.cycle
  let kx := if r.cycle ∨ r.kind = .guard then (k, x) else if k = .guard then (r.kind, r.restr)
    else if r.kind = k ∧ r.restr = x then (k, x) else (.failed, .null)
  (kx.1, kx.2, max lo r.minW, min hi r.maxW, c, e || r.reexported)

theorem decision_update (t r : Resolution) :
    decision (updateResolution t r) = updateDecision (decision t) r := by
  unfold decision updateResolution updateDecision
  dsimp only
  by_cases h : r.cycle = true <;> by_cases h1 : r.kind = .guard <;> by_cases h2 : t.kind = .guard <;>
    by_cases h3 : r.kind = t.kind ∧ r.restr = t.restr <;> simp [h, h1, h2, h3]

theorem decision_foldl (rs : List Resolution) : ∀ t : Resolution,
    decision (rs.foldl updateResolution t) = rs.foldl updateDecision (decision t) := by
  induction rs with
  | nil => intro t; rfl
  | cons r rs ih => intro t; rw [List.foldl_cons, ih, decision_update]; rfl

theorem update_comm (z : Kind × Restr × Nat × Nat × Bool × Bool) (a b : Resolution)
    (ha : a.kind = .failed → a.restr = .null) (hb : b.kind = .failed → b.restr = .null) :
    updateDecision (updateDecision z a) b = updateDecision (updateDecision z b) a := by
  obtain ⟨k, x, lo, hi, c, e⟩ := z
  unfold updateDecision
  dsimp only
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, by omega, by omega, by ac_rfl, by ac_rfl⟩ <;>
  · generalize a.cycle = ac; generalize b.cycle = bc
    generalize a.kind = ak at *; generalize b.kind = bk at *
    generalize a.restr = ar at *; generalize b.restr = br at *
    grind

theorem sourceOrderIrrelevant_proven : SourceOrderIrrelevant := by
  intro t rs rs' hp h
  rw [decision_foldl, decision_foldl]
  exact hp.foldl_eq' (fun a ha b hb z => update_comm z a b (h a ha) (h b hb)) _

end JuliaLean.Proofs.src.module_c
