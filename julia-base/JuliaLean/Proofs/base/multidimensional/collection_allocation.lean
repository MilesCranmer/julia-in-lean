import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional
section
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxRecDepth 4096
set_option maxRecDepth 4096
set_option maxRecDepth 4096
set_option maxRecDepth 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.array
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
variable {α β γ : Type}


theorem collect7_vector_pure_run (x : β) (heap : VectorHeap α) :
    (pure x : VectorM α β).run heap = .ok (x, heap) := rfl

theorem collect7_vector_bind_run (action : VectorM α β) (next : β → VectorM α γ)
    (heap : VectorHeap α) :
    (action >>= next).run heap =
      match action.run heap with
      | .error e => .error e
      | .ok (x, state) => (next x).run state := by
  simp only [StateT.run, StateT.bind, Bind.bind, Except.bind]
  cases h : action heap with
  | error e => rfl
  | ok pair => cases pair; rfl

theorem collect7_vector_throw_run (e : Error) (heap : VectorHeap α) :
    (throw e : VectorM α β).run heap = .error e := rfl

def collect7_memoryFits (l : MemoryLayout) (nel : Nat) : Prop :=
  nel < maxIntVal - 1 ∧
    nel * (if l.isboxed then 8 else l.size) + (if l.isunion then nel else 0) < maxIntVal - 1

instance (l : MemoryLayout) (nel : Nat) : Decidable (collect7_memoryFits l nel) := by
  unfold collect7_memoryFits; infer_instance


def collect7_arrayAllocError (l : MemoryLayout) (dims : List Int) : Option Error :=
  match dims with
  | [d] => if d < 0 ∨ ¬ collect7_memoryFits l d.toNat then some (.argument genericMemorySizeMessage) else none
  | _ =>
    if 2 ≤ dims.length ∧ ((∃ d ∈ dims, d < 0 ∨ d = 9223372036854775807) ∨
        9223372036854775807 < dims.prod) then
      some (.argument "invalid Array dimensions")
    else if ¬ collect7_memoryFits l dims.prod.toNat then some (.argument genericMemorySizeMessage)
    else none


def collect7_allocOutcome {Tag α : Type} (l : MemoryLayout) (target : Tag) (dims : List Int)
    (heap : VectorHeap α) : Except Error (HeapArray Tag × VectorHeap α) :=
  match collect7_arrayAllocError l dims with
  | some e => .error e
  | none =>
    let shape := dims.map Int.toNat
    .ok (⟨heap.length, target, shape, shape.map (fun n => (1, n))⟩,
      heap ++ [List.replicate shape.prod none])

theorem collect7_heapAllocGenericMemory_run (l : MemoryLayout) (nel : Nat) (heap : VectorHeap α) :
    (allocGenericMemory (some l) (heapAllocate 0) heapAllocate nel).run heap =
      if collect7_memoryFits l nel then .ok (heap.length, heap ++ [List.replicate nel none])
      else .error (.argument genericMemorySizeMessage) := by
  by_cases hz : nel = 0
  · subst hz
    have hf : collect7_memoryFits l 0 := by unfold collect7_memoryFits maxIntVal; simp
    simp only [allocGenericMemory, ite_true, hf]
    rfl
  · cases l with
    | mk size isboxed isunion =>
      have hM : maxIntVal - 1 = 9223372036854775806 := rfl
      unfold collect7_memoryFits
      dsimp only
      simp only [allocGenericMemory, hz, ite_false, newGenericMemory]
      cases isboxed <;> cases isunion <;> simp only [Bool.false_eq_true, ite_false, ite_true,
        sizeMulOverflow, sizeAddOverflow] <;> split <;> rename_i hg
      · rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, hM, Nat.reducePow] at hg; (try generalize nel * 8 = P at hg ⊢); omega)]; rfl
      · rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, hM, Nat.reducePow] at hg; (try generalize nel * 8 = P at hg ⊢); omega)]; rfl
      · rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, hM, Nat.reducePow] at hg; (try generalize nel * 8 = P at hg ⊢); omega)]; rfl
      · rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, hM, Nat.reducePow] at hg; (try generalize nel * 8 = P at hg ⊢); omega)]; rfl
      · rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, hM, Nat.reducePow] at hg; (try generalize nel * 8 = P at hg ⊢); omega)]; rfl
      · rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, hM, Nat.reducePow] at hg; (try generalize nel * 8 = P at hg ⊢); omega)]; rfl
      · rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, hM, Nat.reducePow] at hg; (try generalize nel * 8 = P at hg ⊢); omega)]; rfl
      · rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, hM, Nat.reducePow] at hg; (try generalize nel * 8 = P at hg ⊢); omega)]; rfl


theorem collect7_heapMemorynew_run (l : MemoryLayout) (n : I) (heap : VectorHeap α) :
    (memorynew (some l) (heapAllocate 0) heapAllocate n).run heap =
      if 0 ≤ n.val ∧ collect7_memoryFits l n.val.toNat then
        .ok (heap.length, heap ++ [List.replicate n.val.toNat none])
      else .error (.argument genericMemorySizeMessage) := by
  have hb := scalar7_i64_bounds n
  simp only [memorynew, collect7_heapAllocGenericMemory_run]
  by_cases hn : 0 ≤ n.val
  · have hmod : (n.val % 2 ^ 64).toNat = n.val.toNat := by
      rw [Int.emod_eq_of_lt hn (by omega)]
    rw [hmod]
    simp only [hn, true_and]
  · have hmod : (n.val % 2 ^ 64).toNat = (n.val + 2 ^ 64).toNat := by
      rw [show n.val % 2 ^ 64 = n.val + 2 ^ 64 by omega]
    rw [hmod]
    have hf : ¬ collect7_memoryFits l (n.val + 2 ^ 64).toNat := by
      unfold collect7_memoryFits maxIntVal; omega
    simp only [hf, hn, ite_false, false_and]


theorem collect7_arrayAllocError_many (l : MemoryLayout) (D : List I) (hD : 2 ≤ D.length) :
    collect7_arrayAllocError l (D.map (·.val)) =
      if (∃ x ∈ D, collect7_badDim x) ∨ 9223372036854775807 < collect7_dimProd D then
        some (Error.argument "invalid Array dimensions")
      else if ¬ collect7_memoryFits l (collect7_dimProd D).toNat then some (Error.argument genericMemorySizeMessage)
      else none := by
  have hlen : 2 ≤ (D.map (·.val)).length := by simpa using hD
  have hne : ∀ d, D.map (·.val) ≠ [d] := by
    intro d h; rw [h] at hlen; simp at hlen
  have hex : (∃ d ∈ D.map (·.val), d < 0 ∨ d = 9223372036854775807) ↔ ∃ x ∈ D, collect7_badDim x := by
    simp [collect7_badDim]
  unfold collect7_arrayAllocError
  split
  · rename_i d h; exact absurd h (hne d)
  · simp only [hlen, true_and, hex]
    rfl


theorem collect7_heapArrayUndef_run {Tag : Type} (layout : Tag → Option MemoryLayout) (target : Tag)
    (l : MemoryLayout) (hl : layout target = some l) (dims : List I) (heap : VectorHeap α) :
    (heapArrayUndef layout target dims).run heap = collect7_allocOutcome l target (dims.map (·.val)) heap := by
  have hdims : ∀ d : List I, (∀ x ∈ d, 0 ≤ x.val) →
      d.map (fun x => x.val.toNat) = (d.map (·.val)).map Int.toNat := by
    intro d _; simp
  match dims with
  | [m] =>
    have hb := scalar7_i64_bounds m
    simp only [heapArrayUndef, arrayUndef, arrayUndef1, memoryUndef, hl, collect7_vector_bind_run,
      collect7_heapMemorynew_run]
    unfold collect7_allocOutcome collect7_arrayAllocError
    simp only [List.map_cons, List.map_nil]
    by_cases hc : 0 ≤ m.val ∧ collect7_memoryFits l m.val.toNat
    · have hneg : ¬ m.val < 0 := by omega
      simp only [hc, hneg, and_self, ite_true, ite_false, collect7_vector_pure_run, List.prod_cons,
        List.prod_nil, Nat.mul_one, not_true_eq_false, or_false]
    · have hc' : m.val < 0 ∨ ¬ collect7_memoryFits l m.val.toNat := by
        by_cases h0 : 0 ≤ m.val
        · exact Or.inr (fun hf => hc ⟨h0, hf⟩)
        · exact Or.inl (by omega)
      simp only [hc, hc', ite_true, ite_false]
  | [] =>
    simp only [heapArrayUndef, arrayUndef, arrayUndefN, newAsMemoryref, memoryUndef, checkedDims,
      checkedDims0, hl, collect7_vector_bind_run, collect7_vector_pure_run, collect7_heapMemorynew_run]
    have hone : (one : I).val = 1 := rfl
    unfold collect7_allocOutcome collect7_arrayAllocError
    by_cases hf : collect7_memoryFits l 1
    · simp only [hone, Int.toNat_one, hf, show (0 : Int) ≤ 1 by decide, and_self, ite_true]
      simp [hf]
    · simp only [hone, Int.toNat_one, hf, and_false, ite_false]
      simp [hf]
  | m :: n :: rest =>
    have hlen : 2 ≤ (m :: n :: rest).length := by simp
    obtain ⟨hbad, hgood⟩ := collect7_checkedMulDims_spec (m :: n :: rest) hlen
    have hcm :
        (arrayUndef (layout target) (heapAllocate 0) heapAllocate
          (fun handle ds => (pure ⟨handle, target, ds.map (·.val.toNat), ds.map (fun d => (1, d.val.toNat))⟩ :
            VectorM α (HeapArray Tag))) (m :: n :: rest)) =
        (do
          let mem ← newAsMemoryref (layout target) (heapAllocate 0) heapAllocate
            (← checkedDimsMany (m := VectorM α) (m :: n :: rest))
          pure ⟨mem, target, (m :: n :: rest).map (·.val.toNat),
            (m :: n :: rest).map (fun d => (1, d.val.toNat))⟩) := by
      match rest with
      | [] => rfl
      | [o] => rfl
      | _ :: _ :: _ => rfl
    simp only [heapArrayUndef]
    rw [hcm]
    simp only [checkedDimsMany, newAsMemoryref, memoryUndef, hl, collect7_vector_bind_run]
    unfold collect7_allocOutcome
    rw [collect7_arrayAllocError_many l (m :: n :: rest) hlen]
    by_cases hb : ∃ d ∈ m :: n :: rest, collect7_badDim d
    · have := hbad hb
      simp only [this, ite_true, hb, true_or, collect7_vector_bind_run, collect7_vector_throw_run, collect7_vector_pure_run]
    · have hg : ∀ x ∈ m :: n :: rest, ¬ collect7_badDim x := fun x hx h => hb ⟨x, hx, h⟩
      obtain ⟨hflag, hval⟩ := hgood hg
      by_cases hp : 9223372036854775807 < collect7_dimProd (m :: n :: rest)
      · have : (checkedMulDims (m :: n :: rest)).2 = true := by rw [hflag]; simp [hp]
        simp only [this, ite_true, hp, or_true, collect7_vector_bind_run, collect7_vector_throw_run, collect7_vector_pure_run]
      · have hf2 : (checkedMulDims (m :: n :: rest)).2 = false := by rw [hflag]; simp [hp]
        have hv := hval hf2
        have hnn : ∀ x ∈ m :: n :: rest, 0 ≤ x.val := fun x hx => by
          have := hg x hx; unfold collect7_badDim at this; omega
        have hp0 := collect7_dimProd_nonneg _ hnn
        have hprod : (List.map (Int.toNat ∘ fun x : I => x.val) (m :: n :: rest)).prod =
            (collect7_dimProd (m :: n :: rest)).toNat := by
          rw [← List.map_map]; exact collect7_dimProd_toNat _ hnn
        simp only [hf2, Bool.false_eq_true, ite_false, hb, hp, or_self, collect7_vector_bind_run, collect7_vector_throw_run, collect7_vector_pure_run, collect7_heapMemorynew_run]
        rw [hv]
        simp only [hp0, true_and, List.map_map, hprod]
        by_cases hfit : collect7_memoryFits l (collect7_dimProd (m :: n :: rest)).toNat
        · simp only [hfit, ite_true, not_true_eq_false, ite_false]
          rfl
        · simp only [hfit, ite_false, not_false_eq_true, ite_true]



end Models1Group5.Topic9


namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.array
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Collection
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem collect7_memoryFits_int (layout : MemoryLayout) (n : Int) (hn : 0 ≤ n) :
    collect7_memoryFits layout n.toNat ↔
      n = 0 ∨
        (n < IntTy.max .i64 - 1 ∧
          n * ((if layout.isboxed then 8 else (layout.size : Int)) +
            (if layout.isunion then 1 else 0)) < IntTy.max .i64 - 1) := by
  have hnat : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
  have hbytes :
      ((n.toNat * (if layout.isboxed then 8 else layout.size) +
        (if layout.isunion then n.toNat else 0) : Nat) : Int) =
      n * ((if layout.isboxed then 8 else (layout.size : Int)) +
        (if layout.isunion then 1 else 0)) := by
    cases layout with
    | mk size boxed union =>
      cases boxed <;> cases union <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, Int.natCast_add,
          Int.natCast_mul, Int.natCast_zero, hnat,
          Int.mul_add, Int.mul_one, Int.mul_zero, Int.add_zero] <;> rfl
  unfold collect7_memoryFits
  change n.toNat < 9223372036854775806 ∧
    n.toNat * (if layout.isboxed then 8 else layout.size) +
      (if layout.isunion then n.toNat else 0) < 9223372036854775806 ↔
    n = 0 ∨ (n < 9223372036854775806 ∧
      n * ((if layout.isboxed then 8 else (layout.size : Int)) +
        (if layout.isunion then 1 else 0)) < 9223372036854775806)
  by_cases hz : n = 0
  · subst n
    simp only [Int.toNat_zero, Nat.zero_mul, Nat.add_zero, Int.zero_mul,
      true_or, and_self]
    cases layout.isunion <;> decide
  · omega

theorem collect7_forall_values (dimensions : List I) (P : Int → Prop) :
    (∀ value ∈ dimensions.map (fun d => d.val), P value) ↔
      ∀ dimension ∈ dimensions, P dimension.val := by
  constructor
  · intro h d hd
    exact h d.val (List.mem_map.mpr ⟨d, hd, rfl⟩)
  · intro h value hv
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
    exact h d hd

theorem collect7_admitted_characterization (layout : MemoryLayout) (dimensions : List I) :
    AllocationAdmitted layout (dimensions.map (fun d => d.val)) ↔
      (∀ d ∈ dimensions, 0 ≤ d.val) ∧
      (dimensions.length ≤ 1 ∨ ∀ d ∈ dimensions, d.val < 9223372036854775807) ∧
      collect7_dimProd dimensions ≤ 9223372036854775807 ∧
      collect7_memoryFits layout (collect7_dimProd dimensions).toNat := by
  unfold AllocationAdmitted
  rw [collect7_forall_values, List.length_map, collect7_forall_values]
  change ((∀ d ∈ dimensions, 0 ≤ d.val) ∧
      (dimensions.length ≤ 1 ∨ ∀ d ∈ dimensions, d.val < 9223372036854775807) ∧
      collect7_dimProd dimensions ≤ 9223372036854775807 ∧ _) ↔ _
  constructor
  · rintro ⟨hn, hd, hp, hf⟩
    exact ⟨hn, hd, hp, (collect7_memoryFits_int layout _ (collect7_dimProd_nonneg dimensions hn)).mpr hf⟩
  · rintro ⟨hn, hd, hp, hf⟩
    exact ⟨hn, hd, hp, (collect7_memoryFits_int layout _ (collect7_dimProd_nonneg dimensions hn)).mp hf⟩

theorem collect7_badDim_iff (dimensions : List I) :
    ¬ (∃ d ∈ dimensions, collect7_badDim d) ↔
      (∀ d ∈ dimensions, 0 ≤ d.val) ∧
      (∀ d ∈ dimensions, d.val < 9223372036854775807) := by
  constructor
  · intro h
    constructor
    · intro d hd
      have hx : ¬ collect7_badDim d := fun hb => h ⟨d, hd, hb⟩
      unfold collect7_badDim at hx
      omega
    · intro d hd
      have hx : ¬ collect7_badDim d := fun hb => h ⟨d, hd, hb⟩
      have hb := scalar7_i64_bounds d
      unfold collect7_badDim at hx
      omega
  · rintro ⟨hn, ht⟩ ⟨d, hd, hb⟩
    have hdn := hn d hd
    have hdt := ht d hd
    unfold collect7_badDim at hb
    omega

theorem collect7_allocError_none_iff (layout : MemoryLayout) (dimensions : List I) :
    collect7_arrayAllocError layout (dimensions.map (fun d => d.val)) = none ↔
      AllocationAdmitted layout (dimensions.map (fun d => d.val)) := by
  rw [collect7_admitted_characterization]
  cases dimensions with
  | nil =>
    simp only [collect7_arrayAllocError, List.map_nil, List.length_nil, List.prod_nil,
      collect7_dimProd, List.not_mem_nil, false_implies, forall_const, Nat.zero_le,
      true_or, true_and]
    by_cases hf : collect7_memoryFits layout 1 <;> simp [hf]
  | cons d dimensions =>
    cases dimensions with
    | nil =>
      have hb := scalar7_i64_bounds d
      simp only [collect7_arrayAllocError, List.map_cons, List.map_nil, List.length_cons,
        List.length_nil, collect7_dimProd, List.prod_cons, List.prod_nil, Int.mul_one,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq, Nat.le_refl, true_or,
        true_and]
      by_cases hn : 0 ≤ d.val
      · have hn' : ¬ d.val < 0 := by omega
        simp only [hn, hn', false_or, true_and, hb.2]
        by_cases hf : collect7_memoryFits layout d.val.toNat <;> simp [hf]
      · have hn' : d.val < 0 := by omega
        simp only [hn, hn', true_or, ite_true, false_and]
        decide
    | cons e dimensions =>
      let dims := d :: e :: dimensions
      have hlen : 2 ≤ dims.length := by simp only [dims, List.length_cons]; omega
      have hnotshort : ¬ dims.length ≤ 1 := by omega
      have hbad : (∃ v ∈ dims.map (fun x => x.val), v < 0 ∨ v = 9223372036854775807) ↔
          ∃ x ∈ dims, collect7_badDim x := by
        simp only [List.mem_map, collect7_badDim]
        constructor
        · rintro ⟨v, ⟨x, hx, rfl⟩, hv⟩
          exact ⟨x, hx, hv⟩
        · rintro ⟨x, hx, hv⟩
          exact ⟨x.val, ⟨x, hx, rfl⟩, hv⟩
      change (if 2 ≤ (dims.map (fun x => x.val)).length ∧
          ((∃ v ∈ dims.map (fun x => x.val), v < 0 ∨ v = 9223372036854775807) ∨
            9223372036854775807 < collect7_dimProd dims) then
          some (Error.argument "invalid Array dimensions")
        else if ¬ collect7_memoryFits layout (collect7_dimProd dims).toNat then
          some (Error.argument genericMemorySizeMessage)
        else none) = none ↔
        (∀ x ∈ dims, 0 ≤ x.val) ∧
        (dims.length ≤ 1 ∨ ∀ x ∈ dims, x.val < 9223372036854775807) ∧
        collect7_dimProd dims ≤ 9223372036854775807 ∧
        collect7_memoryFits layout (collect7_dimProd dims).toNat
      simp only [List.length_map, hbad, hlen, true_and, hnotshort, false_or]
      rw [show ((∀ x ∈ dims, 0 ≤ x.val) ∧
          (∀ x ∈ dims, x.val < 9223372036854775807) ∧
          collect7_dimProd dims ≤ 9223372036854775807 ∧
          collect7_memoryFits layout (collect7_dimProd dims).toNat) =
          ((¬ ∃ x ∈ dims, collect7_badDim x) ∧
          collect7_dimProd dims ≤ 9223372036854775807 ∧
          collect7_memoryFits layout (collect7_dimProd dims).toNat) by
        apply propext
        rw [collect7_badDim_iff]
        exact and_assoc.symm]
      by_cases hb : ∃ x ∈ dims, collect7_badDim x <;>
        by_cases hp : 9223372036854775807 < collect7_dimProd dims <;>
        by_cases hf : collect7_memoryFits layout (collect7_dimProd dims).toNat <;>
        simp [hb, hp, hf] <;> omega


theorem collect7_arrayAllocError_cases (layout : MemoryLayout) (dimensions : List Int) :
    collect7_arrayAllocError layout dimensions = none ∨
      ∃ message : String, collect7_arrayAllocError layout dimensions = some (.argument message) := by
  unfold collect7_arrayAllocError
  split
  · split
    · exact Or.inr ⟨genericMemorySizeMessage, rfl⟩
    · exact Or.inl rfl
  · split
    · exact Or.inr ⟨"invalid Array dimensions", rfl⟩
    · split
      · exact Or.inr ⟨genericMemorySizeMessage, rfl⟩
      · exact Or.inl rfl

theorem collect7_allocError_argument_iff (layout : MemoryLayout) (dimensions : List I) :
    (∃ message : String, collect7_arrayAllocError layout (dimensions.map (fun d => d.val)) =
      some (.argument message)) ↔
      ¬ AllocationAdmitted layout (dimensions.map (fun d => d.val)) := by
  constructor
  · rintro ⟨message, hmessage⟩ hadmitted
    have hnone := (collect7_allocError_none_iff layout dimensions).mpr hadmitted
    rw [hnone] at hmessage
    cases hmessage
  · intro hnot
    rcases collect7_arrayAllocError_cases layout (dimensions.map (fun d => d.val)) with hn | he
    · exact False.elim (hnot ((collect7_allocError_none_iff layout dimensions).mp hn))
    · exact he

end Models1Group5.Topic9


namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

theorem collect7_signed_of_mod (count : I64) (value : Int)
    (h : (count.val - value) % 18446744073709551616 = 0) :
    count.val = Collection.Signed64 value := by
  have hb := scalar7_i64_bounds count
  change count.val = (value + 9223372036854775808) % 18446744073709551616 - 9223372036854775808
  omega

theorem collect7_countDimension (axis : OrdinalRange64) (count : I64)
    (hc : MachineAxisCount axis count) :
    count.val = Collection.DimensionValue axis := by
  cases axis with
  | oneTo raw =>
    change count = raw.stop at hc
    exact congrArg Subtype.val hc
  | unit raw => exact collect7_signed_of_mod count _ hc
  | stepped raw => exact collect7_signed_of_mod count _ hc

theorem collect7_dimensions_values (ranges : Region64) (counts : CI)
    (hc : Coordinatewise MachineAxisCount ranges counts) :
    counts.map (fun dimension => dimension.val) = Collection.DimensionValues ranges := by
  induction ranges generalizing counts with
  | nil =>
    cases counts with
    | nil => rfl
    | cons count counts => cases hc
  | cons axis axes ih =>
    cases counts with
    | nil => cases hc
    | cons count counts =>
      change count.val :: counts.map (fun dimension => dimension.val) =
        Collection.DimensionValue axis :: Collection.DimensionValues axes
      rw [collect7_countDimension axis count hc.1, ih counts hc.2]

theorem collect7_dimensions_run (ranges : Region64) (ha : Collection.RegionDomain ranges) :
    ∃ dimensions : CI, regionSize ranges = .ok dimensions ∧
      dimensions.map (fun dimension => dimension.val) = Collection.DimensionValues ranges ∧
      regionAxes ranges = .ok (dimensions.map (fun dimension => .oneTo ⟨dimension⟩)) := by
  obtain ⟨dimensions, hsize, haxes, hcounts⟩ := scalar7_axes_counts ranges ha.2
  exact ⟨dimensions, hsize, collect7_dimensions_values ranges dimensions hcounts, haxes⟩

end Models1Group5.Topic9


set_option maxRecDepth 4096

namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.Collection

 theorem collect7_while_no_error {S A E : Type}
    (step : S → Except E (Sum A S)) (error : E)
    (hstep : ∀ state, step state ≠ .error error) :
    ∀ state, JuliaLean.base.reduce.whileLoop step state ≠ some (.error error) := by
  apply JuliaLean.base.reduce.whileLoop.fixpoint_induct step
    (fun loop => ∀ state, loop state ≠ some (.error error))
  · exact Lean.Order.admissible_pi_apply
      (fun (_state : S) (output : Option (Except E A)) => output = some (.error error) → False)
      (fun _state => Lean.Order.Option.admissible_eq_some False (Except.error error : Except E A))
  · intro loop ih state hrun
    cases hs : step state with
    | error found =>
      have he : found = error := by
        simpa only [hs, Option.some.injEq, Except.error.injEq] using hrun
      subst found
      exact hstep state hs
    | ok outcome =>
      cases outcome with
      | inl value => simp only [hs, Option.some.injEq] at hrun; contradiction
      | inr next => exact ih next (by simpa only [hs] using hrun)

def collect7_NoStoredArgument {A : Type} (action : StoredM A) : Prop :=
  ∀ heap message, action heap ≠ .error (.inl (.argument message))

def collect7_NoCollectArgument {A : Type} (action : CollectM A) : Prop :=
  ∀ heap message, (action heap).run ≠ some (.error (.inl (.argument message)))

theorem collect7_stored_bind_run {A B : Type} (action : StoredM A)
    (next : A → StoredM B) (heap : CollectionHeap) :
    (action >>= next) heap =
      match action heap with
      | .error e => .error e
      | .ok (value, after) => next value after := by
  simp only [StateT.bind, Bind.bind, Except.bind]
  cases hr : action heap with
  | error e => rfl
  | ok pair => cases pair; rfl

theorem collect7_collect_bind_run {A B : Type} (action : CollectM A)
    (next : A → CollectM B) (heap : CollectionHeap) :
    ((action >>= next) heap).run =
      (action heap).run.bind fun result => match result with
      | .error e => some (.error e)
      | .ok (value, after) => (next value after).run := by
  simp only [StateT.bind, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont]
  cases hr : action heap with
  | none => rfl
  | some result => cases result with
    | error e => rfl
    | ok pair => cases pair; rfl

theorem collect7_stored_bind {A B : Type} (action : StoredM A) (next : A → StoredM B)
    (ha : collect7_NoStoredArgument action)
    (hn : ∀ value, collect7_NoStoredArgument (next value)) :
    collect7_NoStoredArgument (action >>= next) := by
  intro heap message h
  rw [collect7_stored_bind_run] at h
  cases hr : action heap with
  | error e =>
    have he : e = .inl (.argument message) := by
      simpa only [hr, Except.error.injEq] using h
    subst e
    exact ha heap message hr
  | ok pair => exact hn pair.1 pair.2 message (by simpa only [hr] using h)

theorem collect7_collect_bind {A B : Type} (action : CollectM A) (next : A → CollectM B)
    (ha : collect7_NoCollectArgument action)
    (hn : ∀ value, collect7_NoCollectArgument (next value)) :
    collect7_NoCollectArgument (action >>= next) := by
  intro heap message h
  rw [collect7_collect_bind_run] at h
  cases hr : (action heap).run with
  | none => simp only [hr, Option.bind_none] at h; contradiction
  | some result =>
    cases result with
    | error e =>
      have he : e = .inl (.argument message) := by
        simpa only [hr, Option.bind_some, Option.some.injEq, Except.error.injEq] using h
      subst e
      exact ha heap message hr
    | ok pair => exact hn pair.1 pair.2 message (by simpa only [hr, Option.bind_some] using h)

theorem collect7_stored_pure {A : Type} (value : A) :
    collect7_NoStoredArgument (pure value) := by
  intro heap message h
  cases h

theorem collect7_collect_pure {A : Type} (value : A) :
    collect7_NoCollectArgument (pure value) := by
  intro heap message h
  cases h

theorem collect7_liftRegion {A : Type} (result : RegionResult A) :
    collect7_NoStoredArgument (liftRegion result) := by
  intro heap message h
  cases result <;> cases h

theorem collect7_liftStored {A : Type} (action : StoredM A)
    (ha : collect7_NoStoredArgument action) :
    collect7_NoCollectArgument (liftStored action) := by
  intro heap message h
  exact ha heap message (Option.some.inj h)

theorem collect7_liftArray {A : Type} (action : JuliaLean.base.array.VectorM CI A)
    (ha : ∀ heap message, action heap ≠ .error (.argument message)) :
    collect7_NoStoredArgument (liftArray action) := by
  intro heap message h
  change (action heap).mapError Sum.inl = .error (.inl (.argument message)) at h
  cases hr : action heap with
  | error e =>
    have he : e = .argument message := by
      simpa only [hr, Except.mapError, Except.error.injEq, Sum.inl.injEq] using h
    subst e
    exact ha heap message hr
  | ok value => simp only [hr, Except.mapError] at h; contradiction


theorem collect7_loop_vector_bind_run {A B : Type}
    (action : JuliaLean.base.array.VectorM CI A)
    (next : A → JuliaLean.base.array.VectorM CI B) (heap : CollectionHeap) :
    (action >>= next) heap =
      match action heap with
      | .error e => .error e
      | .ok (value, after) => next value after := by
  simp only [StateT.bind, Bind.bind, Except.bind]
  cases hr : action heap with
  | error e => rfl
  | ok pair => cases pair; rfl

theorem collect7_vector_lift_run {A : Type}
    (value : Except JuliaLean.base.array.Error A) (heap : CollectionHeap) :
    (liftM value : JuliaLean.base.array.VectorM CI A) heap = value.map (fun x => (x, heap)) := by
  cases value <;> rfl

theorem collect7_vector_get_run (heap : CollectionHeap) :
    (get : JuliaLean.base.array.VectorM CI CollectionHeap) heap = .ok (heap, heap) := rfl

theorem collect7_heapSlots_run (handle : Nat) (heap : CollectionHeap) :
    JuliaLean.base.array.heapSlots handle heap =
      match heap[handle]? with
      | none => .error .bounds
      | some slots => .ok (slots, heap) := by
  simp only [JuliaLean.base.array.heapSlots, collect7_loop_vector_bind_run, collect7_vector_get_run]
  cases heap[handle]? <;> rfl

theorem collect7_heapSet_no_argument (handle : Nat) (value : CI) (index : I64)
    (heap : CollectionHeap) (message : String) :
    JuliaLean.base.array.heapSet handle value index heap ≠ .error (.argument message) := by
  simp only [JuliaLean.base.array.heapSet, collect7_loop_vector_bind_run, collect7_heapSlots_run]
  cases hs : heap[handle]? with
  | none => intro h; cases h
  | some slots =>
    have hget : JuliaLean.base.array.vectorGet slots index ≠ .error (.argument message) := by
      unfold JuliaLean.base.array.vectorGet
      split
      · cases slots[(index.val - 1).toNat]? <;> intro h <;> cases h
      · intro h; cases h
    simp only [collect7_vector_lift_run]
    cases hv : JuliaLean.base.array.vectorGet slots index with
    | error e =>
      intro h
      have he : e = .argument message := Except.error.inj h
      exact hget (hv.trans (congrArg Except.error he))
    | ok item => intro h; cases h

theorem collect7_stored_get_run (heap : CollectionHeap) :
    (get : StoredM CollectionHeap) heap = .ok (heap, heap) := rfl

theorem collect7_storeInbounds_no_argument (reference : Nat × I64) (value : CI) :
    collect7_NoStoredArgument (storeInbounds reference value) := by
  intro heap message
  simp only [storeInbounds, collect7_stored_bind_run, collect7_stored_get_run]
  cases hs : heap[reference.1]? with
  | none => intro h; cases h
  | some slots =>
    dsimp only
    split
    · exact collect7_liftArray _ (collect7_heapSet_no_argument reference.1 value reference.2) heap message
    · intro h; cases h

theorem collect7_setDestination_no_argument (dest : CollectionArray) (value : CI) (index : I64) :
    collect7_NoStoredArgument (setDestination dest value index) := by
  unfold setDestination JuliaLean.base.array.setindexScalar JuliaLean.base.array.setindexTyped
  simp only [ite_true, id_eq]
  apply collect7_stored_bind _ _ (collect7_stored_pure _)
  intro value
  apply collect7_stored_bind _ _ (collect7_stored_pure _)
  intro _
  apply collect7_stored_bind _ _ (collect7_stored_pure _)
  intro reference
  apply collect7_stored_bind _ _ (collect7_storeInbounds_no_argument reference value)
  intro _
  exact collect7_stored_pure _


theorem collect7_except_bind_no_error {A B E : Type} (action : Except E A)
    (next : A → Except E B) (error : E)
    (ha : action ≠ .error error) (hn : ∀ value, next value ≠ .error error) :
    (action >>= next) ≠ .error error := by
  cases action with
  | error e =>
    intro h
    change (Except.error e : Except E B) = .error error at h
    cases h
    exact ha rfl
  | ok value => exact hn value

theorem collect7_range_map_no_argument {A : Type} (result : RegionResult A) (message : String) :
    result.mapError Sum.inr ≠ .error (.inl (JuliaLean.base.array.Error.argument message)) := by
  cases result <;> intro h <;> cases h

theorem collect7_fillDestination_no_argument (dest : CollectionArray)
    (ranges : Region64) (counter : I64) :
    collect7_NoCollectArgument (fillDestination dest ranges counter) := by
  intro heap message
  unfold fillDestination
  apply collect7_while_no_error
  intro state
  apply collect7_except_bind_no_error
  · exact collect7_range_map_no_argument _ message
  · intro item
    cases item with
    | none => intro h; cases h
    | some pair =>
      rcases pair with ⟨value, next⟩
      apply collect7_except_bind_no_error
      · exact collect7_setDestination_no_argument dest value _ state.heap message
      · intro after h
        cases after
        cases h

theorem collect7_collect_region {A : Type} (result : RegionResult A) :
    collect7_NoCollectArgument (liftStored (liftRegion result)) :=
  collect7_liftStored _ (collect7_liftRegion _)

theorem collect7_collect_throw_range {A : Type} (error : JuliaLean.base.range.Exc) :
    collect7_NoCollectArgument (throw (Sum.inr error) : CollectM A) := by
  intro heap message h
  cases h

theorem collect7_copyToFresh_no_argument (dest : CollectionArray) (ranges : Region64) :
    collect7_NoCollectArgument (copyToFresh dest ranges) := by
  unfold copyToFresh
  apply collect7_collect_bind _ _ (collect7_collect_region _)
  intro empty
  cases empty
  · simp only [Bool.false_eq_true, ite_false]
    apply collect7_collect_bind _ _ (collect7_collect_region _)
    intro idf
    apply collect7_collect_bind _ _ (collect7_collect_region _)
    intro isf
    apply collect7_collect_bind _ _ (collect7_collect_region _)
    intro left
    apply collect7_collect_bind _ _ (collect7_collect_region _)
    intro last
    apply collect7_collect_bind _ _ (collect7_collect_region _)
    intro right
    split
    · exact collect7_collect_throw_range _
    · exact collect7_fillDestination_no_argument _ _ _
  · simp only [ite_true]
    exact collect7_collect_pure _

theorem collect7_collect_argument_bind {A B : Type} (action : CollectM A)
    (next : A → CollectM B) (hn : ∀ value, collect7_NoCollectArgument (next value))
    (heap : CollectionHeap) (message : String) :
    ((action >>= next) heap).run = some (.error (.inl (.argument message))) ↔
      (action heap).run = some (.error (.inl (.argument message))) := by
  rw [collect7_collect_bind_run]
  cases hr : (action heap).run with
  | none => constructor <;> intro h <;> cases h
  | some result =>
    cases result with
    | error e => simp only [Option.bind_some, Option.some.injEq, Except.error.injEq]
    | ok pair =>
      constructor
      · intro h
        exact False.elim (hn pair.1 pair.2 message h)
      · intro h
        cases h

theorem collect7_after_allocate_no_argument (dest : CollectionArray) (ranges : Region64) :
    collect7_NoCollectArgument (do
      if ← liftStored (liftRegion (RegionSetDependencies.regionIsEmpty64 ranges)) then
        return dest
      copyToFresh dest ranges) := by
  apply collect7_collect_bind _ _ (collect7_collect_region _)
  intro empty
  cases empty
  · exact collect7_copyToFresh_no_argument _ _
  · exact collect7_collect_pure _

theorem collect7_collectIndices_argument (layout : JuliaLean.base.array.MemoryLayout)
    (axes ranges : Region64) (heap : CollectionHeap) (message : String) :
    (collectIndices layout axes ranges heap).run = some (.error (.inl (.argument message))) ↔
      allocate layout ranges (axes.map RangeDependencies.rangeLast) heap =
        .error (.inl (.argument message)) := by
  cases axes with
  | nil =>
    unfold collectIndices
    simp only [List.isEmpty_nil, ite_true, JuliaLean.base.array.collectIndicesZero, List.map_nil]
    rw [collect7_collect_argument_bind _ _ (fun dest => collect7_after_allocate_no_argument dest ranges)]
    simp only [liftStored, ExceptT.run, ExceptT.mk, Option.some.injEq]
  | cons axis axes =>
    unfold collectIndices
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, JuliaLean.base.array.collectIndicesOneTo]
    rw [collect7_collect_argument_bind _ _ (fun dest => collect7_after_allocate_no_argument dest ranges)]
    simp only [liftStored, ExceptT.run, ExceptT.mk, Option.some.injEq]

theorem collect7_collectGeneral_argument (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (dimensions : List I64)
    (hsize : regionSize ranges = .ok dimensions) (heap : CollectionHeap) (message : String) :
    (collectGeneral layout ranges heap).run = some (.error (.inl (.argument message))) ↔
      allocate layout ranges dimensions heap = .error (.inl (.argument message)) := by
  unfold collectGeneral
  rw [collect7_collect_bind_run]
  simp only [liftStored, liftRegion, hsize, Except.map, Except.mapError, ExceptT.mk, ExceptT.run,
    Option.bind_some]
  change ((liftStored (allocate layout ranges dimensions) >>= fun dest =>
      fillDestination dest ranges (int 0)) heap).run = _ ↔ _
  rw [collect7_collect_argument_bind _ _ (fun dest => collect7_fillDestination_no_argument dest ranges _)]
  simp only [liftStored, ExceptT.run, ExceptT.mk, Option.some.injEq]

theorem collect7_collectUnit_argument (layout : JuliaLean.base.array.MemoryLayout)
    (ranges axes : Region64) (haxes : regionAxes ranges = .ok axes)
    (heap : CollectionHeap) (message : String) :
    (collectUnit layout ranges heap).run = some (.error (.inl (.argument message))) ↔
      allocate layout ranges (axes.map RangeDependencies.rangeLast) heap =
        .error (.inl (.argument message)) := by
  unfold collectUnit
  rw [collect7_collect_bind_run]
  simp only [liftStored, liftRegion, haxes, Except.map, Except.mapError, ExceptT.mk, ExceptT.run,
    Option.bind_some]
  exact collect7_collectIndices_argument layout axes ranges heap message

end Models1Group5.Topic9


namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Collection

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem collect7_allocate_message (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (dimensions : CI) (heap : CollectionHeap) (message : String) :
    allocate layout ranges dimensions heap = .error (.inl (.argument message)) ↔
      collect7_arrayAllocError layout (dimensions.map (fun d => d.val)) =
        some (.argument message) := by
  unfold allocate liftArray
  change ((JuliaLean.base.array.heapArrayUndef (fun _ : Nat => some layout)
    ranges.length dimensions).run heap).mapError Sum.inl = _ ↔ _
  rw [collect7_heapArrayUndef_run (fun _ : Nat => some layout)
    ranges.length layout rfl dimensions heap]
  unfold collect7_allocOutcome
  cases h : collect7_arrayAllocError layout (dimensions.map (fun d => d.val)) with
  | none =>
    constructor <;> intro hbad <;> cases hbad
  | some error =>
    simp only [Except.mapError, Except.error.injEq, Sum.inl.injEq, Option.some.injEq]

theorem collect7_allocate_arguments (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (dimensions : CI) (heap : CollectionHeap) :
    (∃ message : String, allocate layout ranges dimensions heap =
      .error (.inl (.argument message))) ↔
      ¬ AllocationAdmitted layout (dimensions.map (fun d => d.val)) := by
  rw [← collect7_allocError_argument_iff layout dimensions]
  exact exists_congr (collect7_allocate_message layout ranges dimensions heap)

theorem Models1G5CollectionAllocationErrors_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.Collection.CollectionAllocationErrors := by
  intro method layout ranges heap hregion _ _ _
  obtain ⟨dimensions, hsize, hvalues, haxes⟩ := collect7_dimensions_run ranges hregion
  have hunit (message : String) :
      (collectUnit layout ranges heap).run = some (.error (.inl (.argument message))) ↔
        allocate layout ranges dimensions heap = .error (.inl (.argument message)) := by
    simpa only [scalar7_counts_stops] using
      collect7_collectUnit_argument layout ranges _ haxes heap message
  have hgeneral (message : String) :=
    collect7_collectGeneral_argument layout ranges dimensions hsize heap message
  have hrun (message : String) :
      RunCollection method layout ranges heap = some (.error (.inl (.argument message))) ↔
        allocate layout ranges dimensions heap = .error (.inl (.argument message)) := by
    cases method with
    | unit => exact hunit message
    | general => exact hgeneral message
    | selected =>
      simp only [RunCollection, collectRegion]
      split
      · exact hunit message
      · exact hgeneral message
  calc
    (∃ message, RunCollection method layout ranges heap =
        some (.error (.inl (.argument message)))) ↔
        (∃ message, allocate layout ranges dimensions heap =
          .error (.inl (.argument message))) := exists_congr hrun
    _ ↔ ¬ AllocationAdmitted layout (dimensions.map (fun d => d.val)) :=
      collect7_allocate_arguments layout ranges dimensions heap
    _ ↔ ¬ AllocationAdmitted layout (DimensionValues ranges) := by rw [hvalues]


end Models1Group5.Topic9

end

end JuliaLean.Proofs.base.multidimensional
