import JuliaLean.Proofs.base.multidimensional.except_decidability

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional
open AliasData
/-! ## Logical mask selection -/

/-- With a valid output count, scanning returns the first true key in iterator order. -/
def LogicalSelection : Prop :=
  ∀ (M K S : Type) (readMask : M → K → Bool) (L : LogicalIndex M) (n : I64)
    (trace : List (K × S)), n ≤ L.sum →
    logicalIterate (fun m k => .ok (readMask m k)) L n trace =
      match trace.find? (fun pair => readMask L.mask pair.1) with
      | none => .error .typeError
      | some (key, state) => .ok (some (key, (n + int 1, state)))

private theorem scan_selection {M K S : Type} (readMask : M → K → Bool)
    (L : LogicalIndex M) (n : I64) (trace : List (K × S)) :
    logicalIterate.scan (fun m k => .ok (readMask m k)) L n trace =
      match trace.find? (fun pair => readMask L.mask pair.1) with
      | none => .error .typeError
      | some (key, state) => .ok (some (key, (n + int 1, state))) := by
  induction trace with
  | nil => rfl
  | cons pair rest ih =>
    cases pair with
    | mk key state =>
      cases h : readMask L.mask key <;>
        simp [logicalIterate.scan, List.find?, h, pure, Except.pure, bind, Except.bind, ih]

theorem logicalSelection : LogicalSelection := by
  intro M K S readMask L n trace valid
  rw [logicalIterate, ite_eq_right (by change ¬ L.sum.val < n.val; change n.val ≤ L.sum.val at valid; omega)]
  exact scan_selection readMask L n trace

/-- The retained mask's current true positions govern every iterator cursor.
The array getter is a foreign-file interface, required to read the specified
current Boolean cells at the underlying iterator's valid keys. -/
def LogicalIndexTracksMask : Prop :=
  ∀ (M K S : Type) (readMask : M → K → Result Bool) (mask : M)
    (before after : List Bool) (trace : List (K × S)) (position : Nat),
    before.length = after.length → trace.length = after.length →
    (after.length : Int) ≤ IntTy.max .i64 → position ≤ after.length →
    (∀ pair ∈ trace.zip after, readMask mask pair.1.1 = .ok pair.2) →
    let L : LogicalIndex M := ⟨mask, int (before.count true)⟩
    let n := int ((after.take position).count true + 1)
    (logicalIterate readMask L n (trace.drop position)).map
      (fun output => output.map (fun pair => pair.1)) =
      .ok ((((trace.drop position).zip (after.drop position)).find? (fun pair => pair.2)).map
        (fun pair => pair.1.1))

theorem logicalIndexTracksMask_refuted : ¬ LogicalIndexTracksMask := by
  intro h
  have bad := h (List Bool) I64 I64 vectorRead [true, true] [true, false] [true, true]
    [(int 1, int 2), (int 2, int 3)] 1 rfl rfl (by decide) (by decide)
    (by
      intro pair member
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> decide)
  have counter :
      ((logicalIterate vectorRead (⟨[true, true], int 1⟩ : LogicalIndex (List Bool))
        (int 2) [(int 2, int 3)]).map (fun output => output.map (fun pair => pair.1))) = .ok none := by
    decide +kernel
  change ((logicalIterate vectorRead (⟨[true, true], int 1⟩ : LogicalIndex (List Bool))
    (int 2) [(int 2, int 3)]).map (fun output => output.map (fun pair => pair.1))) =
      (Except.ok (some (int 2)) : LR (Option I64)) at bad
  rw [counter] at bad
  contradiction

end JuliaLean.Proofs.base.multidimensional
