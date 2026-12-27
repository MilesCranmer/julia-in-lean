import JuliaLean.Proofs.src.module_c.Steps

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

/-- The compiler also intersects the worlds of the partitions, and an empty result is an
`AssertionError`. So the walks differ if they start at a partition that is not valid in the world, as
`invalidate_code_for_globalref!` can do. -/
theorem walksAgree_refuted : ¬ WalksAgree := by
  intro h
  let s : St := { mods := [{}, {}], world := 5, bindings := [(⟨0, 0⟩, { parts :=
    [{ id := 0, kind := .global, flags := {}, restr := .type 0, minW := 5, maxW := 5 },
     { id := 1, kind := .guard, flags := {}, restr := .null, minW := 0, maxW := 4 }] })] }
  let p : Part :=
    { id := 2, kind := .explicit, flags := {}, restr := .binding ⟨0, 0⟩, minW := 5, maxW := 4 }
  have := congrFun (h 3 ⟨1, 0⟩ p 4).1 s
  have := congrArg (fun r => match r with | EStateM.Result.ok .. => true | .error .. => false) this
  revert this
  decide +kernel

/-- `WalksAgree` for the partition of a world, in the state after any script. -/
def WalksAgreeInWorld : Prop :=
  ∀ (fuel n w : Nat) (ops : List Op) (b : BId) (p : Part) (world : Nat),
    w + ops.length < typemaxWorld →
    let s := runScript fuel ops (St.init n w)
    world ≤ s.world + 1 → p.minW ≤ world → world ≤ p.maxW →
    walk b p world fuel s =
      ((fun r => (r.2.binding, r.2.part)) <$> walkBindingPartition fuel b p world false : M _) s ∧
    walkDepwarn b p world false false false fuel s =
      ((fun r => (r.2.binding, r.2.part, r.2.depwarn)) <$> walkBindingPartition fuel b p world false :
        M _) s

theorem bind_congr {α β : Type} {N w : Nat} {b : BId} {m : M Part} {f : Part → M α} {g : Part → M β}
    {k : β → α} {s : St} (hs : Spec s m (Got N w b) (Inv N))
    (h : ∀ p s', Inv N s' → p.minW ≤ w → w ≤ p.maxW → f p s' = (k <$> g p : M α) s') :
    (m >>= f) s = (k <$> (m >>= g) : M α) s := by
  rw [map_bind]
  show EStateM.bind m f s = EStateM.bind m (fun p => k <$> g p) s
  unfold EStateM.bind
  unfold Spec at hs
  cases e : m s with
  | ok p s' => rw [e] at hs; exact h p s' hs.1 hs.2.1 hs.2.2.1
  | error x s' => rfl

theorem jlAssert_true {α : Type} {c : Bool} (h : c = true) (msg : String) (m : M α) :
    (jlAssert c msg >>= fun _ => m) = m := by subst h; rfl

theorem walk_eq {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) :
    ∀ (fuel : Nat) (b : BId) (p : Part) (lo hi : Nat) (e d : Bool) (s : St), Inv N s → lo ≤ w → w ≤ hi →
    walk b p w fuel s =
      ((fun r => (r.2.binding, r.2.part)) <$> walkBindingPartitionLoop b p w lo hi e d fuel : M _) s := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro b p lo hi e d s hs h1 h2
    unfold walk walkBindingPartitionLoop isLeafPartition
    split
    · simp
    · generalize p.restr = x
      cases x with
      | binding b' =>
        refine bind_congr (getPartition_spec (by omega) hwN b' _ s hs) fun p' s' a c d => ?_
        rw [jlAssert_true (by simp only [decide_eq_true_eq]; omega)]
        exact ih _ _ _ _ _ _ s' a (by omega) (by omega)
      | _ => rfl

theorem bindingImport_cases {k : Kind} (h : k.isBindingImport = true) :
    decide (k ≠ .implicitGlobal) = k.isExplicitImport := by cases k <;> first | rfl | cases h

theorem walkDepwarn_eq {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) :
    ∀ (fuel : Nat) (b : BId) (p : Part) (lo hi : Nat) (e d : Bool) (s : St), Inv N s → lo ≤ w → w ≤ hi →
    walkDepwarn b p w e false d fuel s = ((fun r => (r.2.binding, r.2.part, r.2.depwarn)) <$>
      walkBindingPartitionLoop b p w lo hi e (d || (!e && p.flags.depwarn)) fuel : M _) s := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro b p lo hi e d s hs h1 h2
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
        refine bind_congr (getPartition_spec (by omega) hwN b' _ s hs) fun p' s' a c d => ?_
        rw [jlAssert_true (by simp only [decide_eq_true_eq]; omega), bindingImport_cases hk]
        exact ih _ _ _ _ _ _ s' a (by omega) (by omega)
      | _ => rfl

theorem walksAgreeInWorld_proven : WalksAgreeInWorld := by
  intro fuel n w ops b p world hw s hle h1 h2
  have hs := runScript_sorted fuel ops (St.init n w) (init_sorted n w) hw
  have hb : (St.init n w).world = w := rfl
  have hw' : s.world + 1 ≤ typemaxWorld := by
    have : s.world ≤ (St.init n w).world + ops.length := hs.2
    omega
  constructor
  · exact walk_eq hw' hle fuel b p _ _ _ _ s hs.1 h1 h2
  · have := walkDepwarn_eq hw' hle fuel b p p.minW p.maxW false false s hs.1 h1 h2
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
