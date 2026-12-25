import JuliaLean.Proofs.base.bitarray.common.count
import JuliaLean.Proofs.base.bitarray.common.shift
import JuliaLean.Proofs.base.bitarray.PushProofHelpersCopy
import JuliaLean.Reasonable
import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.base.bitarray.PushProofHelpersReverse

open JuliaLean JuliaLean.Reasonable JuliaLean.base.array JuliaLean.base.int JuliaLean.base.bitarray
open JuliaLean.Proofs.base.bitarray
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic2.Group4
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group1
open JuliaLean.Proofs.base.bitarray.JuliaLean.Derived.Topic3.Group2
open JuliaLean.Proofs.base.bitarray.PushProofHelpersCopy

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem packedInt_mul_nat (a b : Nat) (ha : a ≤ 9223372036854775807)
    (hb : b ≤ 9223372036854775807) (hab : a * b ≤ 9223372036854775807) :
    int (a : Int) * int (b : Int) = int ((a * b : Nat) : Int) := by
  apply Subtype.ext
  change wrapInt .i64 ((int (a : Int)).val * (int (b : Int)).val) = (int ((a * b : Nat) : Int)).val
  rw [packedInt_val a ha, packedInt_val b hb, packedInt_val (a * b) hab]
  rw [← Int.natCast_mul]
  exact wrapInt_of_inRange .i64 _ ⟨by change -9223372036854775808 ≤ _; omega,
    by change _ ≤ 9223372036854775807; omega⟩

private theorem int_eq_of_val (x : I64) (n : Nat) (hn : n ≤ 9223372036854775807)
    (hv : x.val = (n : Int)) : x = int (n : Int) := by
  apply Subtype.ext
  rw [hv, packedInt_val n hn]

private theorem foldl_mul_acc (l : List Nat) (a : Nat) :
    l.foldl (· * ·) a = a * l.foldl (· * ·) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.one_mul]
      rw [ih (a * x), ih x, Nat.mul_assoc]

private theorem foldl_mul_pos (l : List Nat) (h : ∀ x ∈ l, 0 < x) :
    0 < l.foldl (· * ·) 1 := by
  induction l with
  | nil => decide
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.one_mul]
      rw [foldl_mul_acc]
      exact Nat.mul_pos (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem foldl_mul_one (l : List Nat) (h : ∀ x ∈ l, x = 1) :
    l.foldl (· * ·) 1 = 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons, h x List.mem_cons_self, Nat.one_mul]
      exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem foldl_mul_split (l : List Nat) (d : Nat) (hd : d < l.length) :
    l.foldl (· * ·) 1 =
      (l.take d).foldl (· * ·) 1 * l.getD d 1 * (l.drop (d + 1)).foldl (· * ·) 1 := by
  have hcat : l = l.take d ++ [l[d]'hd] ++ l.drop (d + 1) := by
    have h1 := List.take_append_drop d l
    have h2 : l.drop d = l[d]'hd :: l.drop (d + 1) := List.drop_eq_getElem_cons hd
    rw [h2] at h1
    simpa [List.append_assoc] using h1.symm
  have hf : l.foldl (· * ·) 1 = (l.take d ++ [l[d]'hd] ++ l.drop (d + 1)).foldl (· * ·) 1 :=
    congrArg (List.foldl (· * ·) 1) hcat
  rw [hf]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [foldl_mul_acc (l.drop (d + 1))]
  have hg : l.getD d 1 = l[d]'hd := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd, Option.getD_some]
  rw [hg]

private theorem axesTotalLength_eq_foldl (dims : List I64) :
    axesTotalLength (dims.map fun d => ((1 : Int), d.val)) =
      (dims.map fun d => d.val.toNat).foldl (· * ·) 1 := by
  unfold axesTotalLength
  rw [List.foldl_map, List.foldl_map]
  have hstep : (fun acc (d : I64) => acc * (d.val - 1 + 1).toNat) =
      (fun acc (d : I64) => acc * d.val.toNat) := by
    funext acc d
    congr 2
    omega
  rw [hstep]

private theorem foldl_mul_i64_eq (ds : List I64)
    (hpos : ∀ d ∈ ds, 1 ≤ d.val)
    (hbound : (ds.map fun d => d.val.toNat).foldl (· * ·) 1 ≤ 2 ^ 31) :
    ds.foldl (· * ·) (int 1) = int (((ds.map fun d => d.val.toNat).foldl (· * ·) 1 : Nat) : Int) := by
  have aux : ∀ (l : List I64) (acc : Nat),
      (∀ d ∈ l, 1 ≤ d.val) →
      acc * (l.map fun d => d.val.toNat).foldl (· * ·) 1 ≤ 2 ^ 31 →
      0 < acc →
      l.foldl (· * ·) (int (acc : Int)) =
        int (((l.map fun d => d.val.toNat).foldl (· * ·) acc : Nat) : Int) := by
    intro l
    induction l with
    | nil => intro acc _ _ _; rfl
    | cons x xs ih =>
        intro acc hp hb hacc
        have hx1 : 1 ≤ x.val := hp x List.mem_cons_self
        have hxsPos : ∀ y ∈ xs, 1 ≤ y.val := fun y hy => hp y (List.mem_cons_of_mem x hy)
        have hprodPos : 0 < (xs.map fun d => d.val.toNat).foldl (· * ·) 1 :=
          foldl_mul_pos _ (fun y hy => by
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
            have := hxsPos d hd
            omega)
        have hbx : acc * (x.val.toNat * (xs.map fun d => d.val.toNat).foldl (· * ·) 1) ≤ 2 ^ 31 := by
          rw [List.map_cons, List.foldl_cons, Nat.one_mul, foldl_mul_acc] at hb
          exact hb
        have haccLe : acc ≤ 2 ^ 31 := by
          have h1 : 1 ≤ x.val.toNat * (xs.map fun d => d.val.toNat).foldl (· * ·) 1 :=
            Nat.mul_pos (by omega) hprodPos
          exact Nat.le_trans (Nat.le_mul_of_pos_right acc h1) hbx
        have hxLe : x.val.toNat ≤ 2 ^ 31 := by
          have h1 : x.val.toNat ≤ acc * x.val.toNat := Nat.le_mul_of_pos_left _ hacc
          have h2 : acc * x.val.toNat ≤ acc * x.val.toNat * (xs.map fun d => d.val.toNat).foldl (· * ·) 1 :=
            Nat.le_mul_of_pos_right _ hprodPos
          rw [Nat.mul_assoc] at h2
          exact Nat.le_trans (Nat.le_trans h1 h2) hbx
        have hmulLe : acc * x.val.toNat ≤ 2 ^ 31 := by
          have h2 : acc * x.val.toNat ≤ acc * x.val.toNat * (xs.map fun d => d.val.toNat).foldl (· * ·) 1 :=
            Nat.le_mul_of_pos_right _ hprodPos
          rw [Nat.mul_assoc] at h2
          exact Nat.le_trans h2 hbx
        have hxeq : x = int (x.val.toNat : Int) :=
          int_eq_of_val x x.val.toNat (by omega) (by omega)
        have hmul : int (acc : Int) * x = int ((acc * x.val.toNat : Nat) : Int) :=
          calc int (acc : Int) * x
              = int (acc : Int) * int (x.val.toNat : Int) := congrArg (int (acc : Int) * ·) hxeq
            _ = int ((acc * x.val.toNat : Nat) : Int) :=
                packedInt_mul_nat acc x.val.toNat (by omega) (by omega) (by omega)
        simp only [List.foldl_cons, List.map_cons]
        rw [hmul]
        exact ih (acc * x.val.toNat) hxsPos (Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _)) hbx)
          (Nat.mul_pos hacc (by omega))
  simpa only [Nat.one_mul, Int.natCast_one] using
    aux ds 1 hpos (by simpa only [Nat.one_mul] using hbound) (by decide)

private theorem bm_do_yield (m : BitMutationM Unit) (s0 s1 : State)
    (hm : m.run s0 = (.ok (), s1)) :
    (do m; pure (ForInStep.yield PUnit.unit)).run s0 =
      (.ok (ForInStep.yield PUnit.unit), s1) := by
  simp only [shape_run_bind, hm, shape_run_pure]

private theorem bm_let_yield {α : Type} (m : BitMutationM α) (s0 s1 : State) (a : α)
    (hm : m.run s0 = (.ok a, s1)) :
    (do let _ ← m; pure (ForInStep.yield PUnit.unit)).run s0 =
      (.ok (ForInStep.yield PUnit.unit), s1) := by
  simp only [shape_run_bind, hm, shape_run_pure]

private theorem bm_nested_do_yield {α : Type} (m : BitMutationM α) (f : α → BitMutationM Unit)
    (s0 s1 s2 : State) (a : α)
    (hm : m.run s0 = (.ok a, s1)) (hf : (f a).run s1 = (.ok (), s2)) :
    (do f (← m); pure (ForInStep.yield PUnit.unit)).run s0 =
      (.ok (ForInStep.yield PUnit.unit), s2) := by
  simp only [shape_run_bind, hm, hf, shape_run_pure]

private theorem bm_nested_let_yield {α : Type} (m : BitMutationM α) (f : α → BitMutationM Unit)
    (s0 s1 s2 : State) (a : α)
    (hm : m.run s0 = (.ok a, s1)) (hf : (f a).run s1 = (.ok (), s2)) :
    (do let _ ← f (← m); pure (ForInStep.yield PUnit.unit)).run s0 =
      (.ok (ForInStep.yield PUnit.unit), s2) := by
  simp only [shape_run_bind, hm, hf, shape_run_pure]

private theorem forIn_list_bm_inv {ι : Type} (L : List ι) (step : ι → BitMutationM (ForInStep PUnit))
    (P : List ι → State → Prop) (s0 : State) (h0 : P [] s0)
    (hstep : ∀ pre x suf s, pre ++ x :: suf = L → P pre s →
      ∃ s', (step x).run s = (.ok (ForInStep.yield PUnit.unit), s') ∧ P (pre ++ [x]) s') :
    ∃ s', (forIn L PUnit.unit (fun x _ => step x)).run s0 = (.ok PUnit.unit, s') ∧ P L s' := by
  have aux : ∀ (pre rest : List ι) (s : State), pre ++ rest = L → P pre s →
      ∃ s', (forIn rest PUnit.unit (fun x _ => step x)).run s = (.ok PUnit.unit, s') ∧ P (pre ++ rest) s' := by
    intro pre rest
    induction rest generalizing pre with
    | nil =>
        intro s _ hp
        exact ⟨s, rfl, by simpa only [List.append_nil] using hp⟩
    | cons x suf ih =>
        intro s heq hp
        obtain ⟨s1, hrun1, hp1⟩ := hstep pre x suf s heq hp
        obtain ⟨s2, hrun2, hp2⟩ := ih (pre ++ [x]) s1
          (by simpa only [List.append_assoc, List.singleton_append] using heq) hp1
        refine ⟨s2, ?_, by simpa only [List.append_assoc, List.singleton_append] using hp2⟩
        rw [List.forIn_cons, shape_run_bind, hrun1]; dsimp only
        exact hrun2
  simpa only [List.nil_append] using aux [] L s0 rfl h0

private theorem forIn_range_bm_inv (n : Nat) (step : Nat → BitMutationM (ForInStep PUnit))
    (P : Nat → State → Prop) (s0 : State) (h0 : P 0 s0)
    (hstep : ∀ k s, k < n → P k s →
      ∃ s', (step k).run s = (.ok (ForInStep.yield PUnit.unit), s') ∧ P (k + 1) s') :
    ∃ s', (forIn (List.range n) PUnit.unit (fun k _ => step k)).run s0 =
      (.ok PUnit.unit, s') ∧ P n s' := by
  obtain ⟨s', hrun, hp⟩ := forIn_list_bm_inv (List.range n) step (fun pre s => P pre.length s) s0 h0
    (fun pre x suf s heq hp => by
      have hlen : pre.length + 1 + suf.length = n := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_cons, List.length_range] at this
        omega
      have hx : x = pre.length := by
        have hget := congrArg (fun l => l[pre.length]?) heq
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_range (by omega)] at hget
        exact Option.some.inj hget
      subst hx
      obtain ⟨s1, hrun1, hp1⟩ := hstep pre.length s (by omega) hp
      exact ⟨s1, hrun1, by simpa only [List.length_append, List.length_singleton] using hp1⟩)
  exact ⟨s', hrun, by simpa only [List.length_range] using hp⟩

private theorem forIn_map_range_bm_inv {α : Type} (n : Nat) (f : Nat → α)
    (step : α → BitMutationM (ForInStep PUnit))
    (P : Nat → State → Prop) (s0 : State) (h0 : P 0 s0)
    (hstep : ∀ k s, k < n → P k s →
      ∃ s', (step (f k)).run s = (.ok (ForInStep.yield PUnit.unit), s') ∧ P (k + 1) s') :
    ∃ s', (forIn (m := BitMutationM) ((List.range n).map f) PUnit.unit (fun a _ => step a)).run s0 =
      (.ok PUnit.unit, s') ∧ P n s' := by
  rw [List.forIn_map]
  exact forIn_range_bm_inv n (fun k => step (f k)) P s0 h0 hstep

private theorem forIn_count_general (L : List I64) (pred : I64 → Prop) [DecidablePred pred]
    (step : I64 → I64 → BitMutationM (ForInStep I64))
    (hstep : ∀ i r s, (step i r).run s =
      if pred i then (Except.ok (ForInStep.yield (r + int 1)), s)
      else (Except.ok (ForInStep.yield r), s))
    (init : Nat) (s : State) :
    (forIn (m := BitMutationM) L (int (init : Int)) step).run s =
      (Except.ok (int (((init + (L.filter (fun i => decide (pred i))).length : Nat) : Int))), s) := by
  induction L generalizing init with
  | nil => simp only [List.forIn_nil, List.filter_nil, List.length_nil, Nat.add_zero]; rfl
  | cons x xs ih =>
      rw [List.forIn_cons, shape_run_bind, hstep x (int (init : Int)) s]
      simp only [List.filter_cons]
      by_cases hx : pred x
      · simp only [hx, ite_true, decide_true, List.length_cons]
        have hadd : int (init : Int) + int 1 = int ((init + 1 : Nat) : Int) := by
          rw [packedInt_add]; rfl
        rw [hadd, ih (init + 1)]
        congr 3
        omega
      · simp only [hx, ite_false, decide_false]
        exact ih init

private theorem forIn_count_zero (L : List I64) (pred : I64 → Prop) [DecidablePred pred]
    (step : I64 → I64 → BitMutationM (ForInStep I64))
    (hstep : ∀ i r s, (step i r).run s =
      if pred i then (Except.ok (ForInStep.yield (r + int 1)), s)
      else (Except.ok (ForInStep.yield r), s))
    (s : State) :
    (forIn (m := BitMutationM) L (int 0) step).run s =
      (Except.ok (int (((L.filter (fun i => decide (pred i))).length : Nat) : Int)), s) := by
  simpa only [Nat.zero_add, Int.natCast_zero] using forIn_count_general L pred step hstep 0 s

private theorem cloneBitArray_from (B : BitArray 2) (n : I64) (chunks : Nat) (s0 s1 s2 : State)
    (hlen : (mutableLength B.chunks).run s0 = (.ok n, s0))
    (halloc : (mutableAllocate (some ⟨8, false, false⟩) B.chunks n).run s0 = (.ok chunks, s1))
    (hloop : (forIn (m := BitMutationM) (intRange (int 1) n) PUnit.unit
      (fun i _ => do mutableSet chunks (← mutableGet B.chunks i) i; pure (ForInStep.yield PUnit.unit))).run s1 =
        (.ok PUnit.unit, s2)) :
    (cloneBitArray B).run s0 = (.ok { B with chunks := chunks }, s2) := by
  unfold cloneBitArray
  rw [shape_run_bind, hlen]; dsimp only
  rw [shape_run_bind, halloc]; dsimp only
  rw [shape_run_bind, hloop]; dsimp only
  exact shape_run_pure _ _

private theorem cloneBitArray_run (xs : List Bool) (dims : List I64)
    (hn : xs.length ≤ 2 ^ 31) :
    let B : BitArray 2 := ⟨0, int xs.length, dims⟩
    (cloneBitArray B).run (initWords (encodeBits xs)) =
      (.ok { B with chunks := 1 },
        shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits xs).map some)) := by
  dsimp only
  have hnMax : xs.length ≤ 9223372036854775807 := by omega
  have hwc : wordCount xs.length ≤ 576460752303423488 := by unfold wordCount; omega
  have hwcMax : wordCount xs.length ≤ 9223372036854775807 := by omega
  have hlenEnc : (encodeBits xs).length = wordCount xs.length := packedEncoded_length xs
  have hlen0 : (initWords (encodeBits xs)).arrays.length = 1 := rfl
  have hlenRun : (mutableLength 0).run (initWords (encodeBits xs)) =
      (.ok (int ((wordCount xs.length : Nat) : Int)), initWords (encodeBits xs)) := by
    have h := dequeWordLength (encodeBits xs) 32
    rw [dequeWordStoreInitial, hlenEnc] at h
    exact h
  have halloc : (mutableAllocate (some ⟨8, false, false⟩) 0 (int ((wordCount xs.length : Nat) : Int))).run
      (initWords (encodeBits xs)) =
      (.ok 1, shiftFreshHeap (initWords (encodeBits xs)) (List.replicate (wordCount xs.length) none)) := by
    have h := shiftFreshAllocate (initWords (encodeBits xs)) (wordCount xs.length) hwc
    unfold allocateChunkVectorModel at h
    rw [hlen0] at h
    exact h
  have hloop : (forIn (m := BitMutationM) (intRange (int 1) (int ((wordCount xs.length : Nat) : Int))) PUnit.unit
      (fun i _ => do mutableSet 1 (← mutableGet 0 i) i; pure (ForInStep.yield PUnit.unit))).run
      (shiftFreshHeap (initWords (encodeBits xs)) (List.replicate (wordCount xs.length) none)) =
      (.ok PUnit.unit, shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits xs).map some)) := by
    rw [packedObserve_intRange (wordCount xs.length) hwcMax, List.forIn_map]
    let sBase := initWords (encodeBits xs)
    let P : Nat → State → Prop := fun t st =>
      ∃ ws : List (Option U64), st = shiftFreshHeap sBase ws ∧ ws.length = wordCount xs.length ∧
        ∀ j < t, ws[j]? = some (some ((encodeBits xs).getD j (u64 0)))
    obtain ⟨sOut, hrun, ⟨wsOut, hEqOut, hLenOut, hFilled⟩⟩ :=
      forIn_range_bm_inv (wordCount xs.length)
        (fun j => do
          mutableSet 1 (← mutableGet 0 (int ((j + 1 : Nat) : Int))) (int ((j + 1 : Nat) : Int))
          pure (ForInStep.yield PUnit.unit))
        P (shiftFreshHeap sBase (List.replicate (wordCount xs.length) none))
        ⟨List.replicate (wordCount xs.length) none, rfl, List.length_replicate, fun _ h => by omega⟩
        (fun j st hj ⟨ws, hst, hwl, hinv⟩ => by
          subst hst
          have hget := shiftFreshSource (encodeBits xs) ws j (by rw [hlenEnc]; exact hwcMax) (by rw [hlenEnc]; exact hj)
          have hset := shiftFreshSet sBase ws j ((encodeBits xs).getD j (u64 0))
            (by rw [hwl]; exact hwcMax) (by rw [hwl]; exact hj)
          rw [hlen0] at hset
          refine ⟨shiftFreshHeap sBase (ws.set j (some ((encodeBits xs).getD j (u64 0)))), ?_,
            ⟨ws.set j (some ((encodeBits xs).getD j (u64 0))), rfl, by rw [List.length_set]; exact hwl, ?_⟩⟩
          · dsimp only [sBase]
            exact bm_nested_do_yield (mutableGet 0 (int ((j + 1 : Nat) : Int)))
              (fun v => mutableSet 1 v (int ((j + 1 : Nat) : Int))) _ _ _ _ hget hset
          · intro k hk
            by_cases hkj : k = j
            · subst hkj
              rw [List.getElem?_set_self (by omega)]
            · rw [List.getElem?_set_ne (Ne.symm hkj)]
              exact hinv k (by omega))
    have hwsEq : wsOut = (encodeBits xs).map some := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < wordCount xs.length
      · rw [hFilled j hj, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [hlenEnc]; exact hj), Option.map_some,
          List.getElem_eq_getD (fallback := u64 0)]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_map, hlenEnc]; omega)]
    rw [hEqOut, hwsEq] at hrun
    exact hrun
  exact cloneBitArray_from ⟨0, int xs.length, dims⟩ _ 1 _ _ _ hlenRun halloc hloop

private theorem similarBitArray_from (B : BitArray 2) (n : I64) (chunks : Nat) (s0 s1 s2 : State)
    (halloc : (mutableAllocate (some ⟨8, false, false⟩) B.chunks (numBitChunks B.len)).run s0 = (.ok chunks, s1))
    (hlen : (mutableLength chunks).run s1 = (.ok n, s1))
    (hloop : (forIn (m := BitMutationM) (intRange (int 1) n) PUnit.unit
      (fun i _ => do mutableSet chunks (u64 0) i; pure (ForInStep.yield PUnit.unit))).run s1 =
        (.ok PUnit.unit, s2)) :
    (similarBitArray B).run s0 = (.ok { B with chunks := chunks }, s2) := by
  unfold similarBitArray
  rw [shape_run_bind, halloc]; dsimp only
  rw [shape_run_bind, hlen]; dsimp only
  rw [shape_run_bind, hloop]; dsimp only
  exact shape_run_pure _ _

private theorem similarBitArray_run (xs : List Bool) (dims : List I64)
    (hn : xs.length ≤ 2 ^ 31) :
    let B : BitArray 2 := ⟨0, int xs.length, dims⟩
    (similarBitArray B).run (initWords (encodeBits xs)) =
      (.ok { B with chunks := 1 },
        shiftFreshHeap (initWords (encodeBits xs)) ((List.replicate (wordCount xs.length) (u64 0)).map some)) := by
  dsimp only
  have hnMax : xs.length ≤ 9223372036854775807 := by omega
  have hwc : wordCount xs.length ≤ 576460752303423488 := by unfold wordCount; omega
  have hwcMax : wordCount xs.length ≤ 9223372036854775807 := by omega
  have hlen0 : (initWords (encodeBits xs)).arrays.length = 1 := rfl
  have hnc : numBitChunks (int xs.length) = int ((wordCount xs.length : Nat) : Int) :=
    shiftFreshNumChunks xs.length hnMax
  have halloc : (mutableAllocate (some ⟨8, false, false⟩) 0 (numBitChunks (int xs.length))).run
      (initWords (encodeBits xs)) =
      (.ok 1, shiftFreshHeap (initWords (encodeBits xs)) (List.replicate (wordCount xs.length) none)) := by
    rw [hnc]
    have h := shiftFreshAllocate (initWords (encodeBits xs)) (wordCount xs.length) hwc
    unfold allocateChunkVectorModel at h
    rw [hlen0] at h
    exact h
  have hlenRun : (mutableLength 1).run
      (shiftFreshHeap (initWords (encodeBits xs)) (List.replicate (wordCount xs.length) none)) =
      (.ok (int ((wordCount xs.length : Nat) : Int)),
        shiftFreshHeap (initWords (encodeBits xs)) (List.replicate (wordCount xs.length) none)) := by
    have h := shiftFreshLength (initWords (encodeBits xs)) (List.replicate (wordCount xs.length) none)
    rw [hlen0, List.length_replicate] at h
    exact h
  have hloop : (forIn (m := BitMutationM) (intRange (int 1) (int ((wordCount xs.length : Nat) : Int))) PUnit.unit
      (fun i _ => do mutableSet 1 (u64 0) i; pure (ForInStep.yield PUnit.unit))).run
      (shiftFreshHeap (initWords (encodeBits xs)) (List.replicate (wordCount xs.length) none)) =
      (.ok PUnit.unit,
        shiftFreshHeap (initWords (encodeBits xs)) ((List.replicate (wordCount xs.length) (u64 0)).map some)) := by
    rw [packedObserve_intRange (wordCount xs.length) hwcMax, List.forIn_map]
    have hw := shiftFreshWriteLoop (initWords (encodeBits xs)) (List.range (wordCount xs.length))
      (List.replicate (wordCount xs.length) none) (fun _ => u64 0)
      (by rw [List.length_replicate]; exact hwcMax)
      (fun i hi => by rw [List.length_replicate]; exact List.mem_range.mp hi)
    rw [hlen0] at hw
    have hc := shiftFreshFoldConstant (List.replicate (wordCount xs.length) none) (u64 0)
    simp only [List.length_replicate] at hc
    rw [hc, ← List.map_replicate] at hw
    exact hw
  exact similarBitArray_from ⟨0, int xs.length, dims⟩ _ 1 _ _ _ halloc hlenRun hloop

private theorem bitValues_fresh_heap (xs : List Bool) (dims : List I64) (ws : List U64)
    (f : Nat → Bool) (hn : xs.length ≤ 9223372036854775807)
    (hl : ws.length = wordCount xs.length)
    (hbits : ∀ i, i < xs.length → packedBit (ws.getD (i / 64) (u64 0)) (i % 64) = f i) :
    bitValues (shiftFreshHeap (initWords (encodeBits xs)) (ws.map some))
      ({ chunks := 1, len := int xs.length, dims := dims } : BitArray 2) =
      (List.range xs.length).map f := by
  have hw : ws.length ≤ 9223372036854775807 := by rw [hl]; unfold wordCount; omega
  have hcontents : (shiftFreshHeap (initWords (encodeBits xs)) (ws.map some)).contents 1 = ws.map some := by
    have h := shiftFreshContents (initWords (encodeBits xs)) (ws.map some) (by rw [List.length_map]; exact hw)
    exact h
  unfold bitValues
  rw [packedInt_val xs.length hn, Int.toNat_natCast]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i hi hi'
    have hib : i < xs.length := by simpa only [List.length_map, List.length_range] using hi
    have hj : i / 64 < ws.length := by rw [hl]; unfold wordCount; omega
    simp only [List.getElem_map, List.getElem_range]
    have hb := scalar_bitAt_contents (shiftFreshHeap (initWords (encodeBits xs)) (ws.map some))
      ({ chunks := 1, len := int xs.length, dims := dims } : BitArray 2) ws i hcontents hj
    rw [List.getElem_eq_getD (fallback := u64 0), hbits i hib] at hb
    exact hb

private theorem rangeByStep_unit (B : BitArray 2) (n : Nat) (hp : 0 < n) (hn : n ≤ 2 ^ 31) :
    rangeByStep B (int 1) (int n) (int 1) =
      (List.range n).map (fun k => int ((k + 1 : Nat) : Int)) := by
  unfold rangeByStep
  have h1 : ¬ (int 1 ≤ int 0) := by decide
  have h2 : ¬ (int (n : Int) < int 1) := by
    change ¬ ((int (n : Int)).val < 1)
    rw [packedInt_val n (by omega)]
    omega
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ite_false]
  have hcnt : ((int (n : Int)).val - (int 1).val).toNat / (int 1).val.toNat + 1 = n := by
    rw [packedInt_val n (by omega)]
    change ((n : Int) - 1).toNat / 1 + 1 = n
    omega
  rw [hcnt]
  apply List.map_congr_left
  intro k hk
  have hkb : k < n := List.mem_range.mp hk
  have hmul1 : int (k : Int) * int 1 = int (k : Int) := by
    simpa only [Nat.mul_one, Int.natCast_one] using packedInt_mul_nat k 1 (by omega) (by decide) (by omega)
  change int 1 + int (k : Int) * int 1 = int ((k + 1 : Nat) : Int)
  rw [hmul1, packedInt_add]
  apply congrArg int
  omega

private theorem rangeByStep_blocks (B : BitArray 2) (block trailing : Nat)
    (hb : 0 < block) (ht : 0 < trailing) (hprod : block * trailing ≤ 2 ^ 31) :
    rangeByStep B (int 0) (int ((block * trailing : Nat) : Int) - int block) (int block) =
      (List.range trailing).map (fun q => int ((q * block : Nat) : Int)) := by
  unfold rangeByStep
  have hble : block ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.le_mul_of_pos_right block ht) hprod
  have htle : trailing ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.le_mul_of_pos_left trailing hb) hprod
  have hsub : int ((block * trailing : Nat) : Int) - int block = int (((block * trailing - block : Nat) : Int)) := by
    rw [dequeIntSub]
    apply congrArg int
    have : block ≤ block * trailing := Nat.le_mul_of_pos_right block ht
    omega
  rw [hsub]
  have h1 : ¬ (int (block : Int) ≤ int 0) := by
    change ¬ ((int (block : Int)).val ≤ 0)
    rw [packedInt_val block (by omega)]
    omega
  have h2 : ¬ (int ((block * trailing - block : Nat) : Int) < int 0) := by
    change ¬ ((int ((block * trailing - block : Nat) : Int)).val < 0)
    rw [packedInt_val _ (by omega)]
    omega
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ite_false]
  have hcnt : ((int ((block * trailing - block : Nat) : Int)).val - (int 0).val).toNat /
      (int (block : Int)).val.toNat + 1 = trailing := by
    rw [packedInt_val _ (by omega), packedInt_val block (by omega)]
    change ((block * trailing - block : Nat) : Int).toNat / block + 1 = trailing
    rw [Int.toNat_natCast]
    have hmul : block * trailing - block = (trailing - 1) * block := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
    rw [hmul, Nat.mul_div_cancel _ hb]
    omega
  rw [hcnt]
  apply List.map_congr_left
  intro q hq
  have hqb : q < trailing := List.mem_range.mp hq
  have hqmul : q * block ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.mul_le_mul_right block (Nat.le_of_lt hqb)) (by rwa [Nat.mul_comm])
  change int 0 + int (q : Int) * int (block : Int) = int ((q * block : Nat) : Int)
  rw [packedInt_mul_nat q block (by omega) (by omega) (by omega), packedInt_add]
  apply congrArg int
  omega

private theorem filter_all_of_length_eq {α : Type} (p : α → Bool) (l : List α)
    (h : (l.filter p).length = l.length) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a as ih =>
      intro x hx
      simp only [List.filter_cons] at h
      cases hp : p a with
      | false =>
          have hle := List.length_filter_le p as
          simp only [hp, Bool.false_eq_true, ite_false, List.length_cons] at h
          omega
      | true =>
          simp only [hp, ite_true, List.length_cons] at h
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hp
          · exact ih (Nat.succ.inj h) x hmem

private theorem bitArrayReverseDim_sd1 {N : Nat} {A : Type}
    (ndims : BitArray N → I64) (sizeDim : BitArray N → I64 → I64)
    (copy similar : BitArray N → BitMutationM (BitArray N))
    (get : BitArray N → I64 → BitMutationM Bool)
    (set : BitArray N → Bool → I64 → BitMutationM Unit)
    (prod : List I64 → I64)
    (copyChunksCall : Nat → I64 → Nat → I64 → I64 → BitMutationM Unit)
    (dimensionRange : BitArray N → I64 → I64 → I64 → List I64)
    (a : BitArray N) (d : I64) (s : State)
    (hLo : int 1 ≤ d) (hHi : d ≤ ndims a)
    (hSd : (sizeDim a d == int 1) = true) :
    (bitArrayReverseDim (A := A) ndims sizeDim copy similar get set prod copyChunksCall dimensionRange a d).run s =
      (copy a).run s := by
  have hcond : (!(int 1 ≤ d ∧ d ≤ ndims a)) = false := by
    simp only [hLo, hHi, and_self, decide_true, Bool.not_true]
  unfold bitArrayReverseDim
  dsimp only
  rw [hcond, if_neg (by decide)]
  rw [hSd, if_pos rfl]

private theorem bitArrayReverseDim_allOnes {N : Nat} {A : Type}
    (ndims : BitArray N → I64) (sizeDim : BitArray N → I64 → I64)
    (copy similar : BitArray N → BitMutationM (BitArray N))
    (get : BitArray N → I64 → BitMutationM Bool)
    (set : BitArray N → Bool → I64 → BitMutationM Unit)
    (prod : List I64 → I64)
    (copyChunksCall : Nat → I64 → Nat → I64 → I64 → BitMutationM Unit)
    (dimensionRange : BitArray N → I64 → I64 → I64 → List I64)
    (a b : BitArray N) (d sd : I64) (s0 s1 s2 : State)
    (hLo : int 1 ≤ d) (hHi : d ≤ ndims a)
    (hSd : sizeDim a d = sd) (hSdNe : (sd == int 1) = false)
    (hSim : (similar a).run s0 = (Except.ok b, s1))
    (hNndEq : (int ((((dimensionRange a (int 1) (ndims a) (int 1)).filter
      (fun i => decide ((sizeDim a i == int 1) = true ∨ (i == d) = true))).length : Nat) : Int) == ndims a) = true)
    (hLoop : (forIn (m := BitMutationM) (intRange (int 1) sd) PUnit.unit (fun i _ => do
      let _ ← set b (← get a (sd + int 1 - i)) i
      pure (ForInStep.yield PUnit.unit))).run s1 = (Except.ok PUnit.unit, s2)) :
    (bitArrayReverseDim (A := A) ndims sizeDim copy similar get set prod copyChunksCall dimensionRange a d).run s0 =
      (Except.ok b, s2) := by
  have hcond : (!(int 1 ≤ d ∧ d ≤ ndims a)) = false := by
    simp only [hLo, hHi, and_self, decide_true, Bool.not_true]
  unfold bitArrayReverseDim
  dsimp only
  rw [hcond, if_neg (by decide)]
  rw [hSd, hSdNe, if_neg (by decide)]
  rw [shape_run_bind, hSim]; dsimp only
  rw [shape_run_bind]
  rw [forIn_count_zero (dimensionRange a (int 1) (ndims a) (int 1))
    (fun i => (sizeDim a i == int 1) = true ∨ (i == d) = true) _
    (fun i r s => by
      by_cases hp : (sizeDim a i == int 1) = true ∨ (i == d) = true
      · simp only [hp, ite_true, shape_run_pure]
      · simp only [hp, ite_false, shape_run_pure])
    s1]
  dsimp only
  rw [hNndEq, if_pos rfl]
  rw [shape_run_bind, hLoop]; dsimp only
  exact shape_run_pure _ _

private theorem bitArrayReverseDim_m1 {N : Nat} {A : Type}
    (ndims : BitArray N → I64) (sizeDim : BitArray N → I64 → I64)
    (copy similar : BitArray N → BitMutationM (BitArray N))
    (get : BitArray N → I64 → BitMutationM Bool)
    (set : BitArray N → Bool → I64 → BitMutationM Unit)
    (prod : List I64 → I64)
    (copyChunksCall : Nat → I64 → Nat → I64 → I64 → BitMutationM Unit)
    (dimensionRange : BitArray N → I64 → I64 → I64 → List I64)
    (a b : BitArray N) (d sd m : I64) (s0 s1 s2 : State)
    (hLo : int 1 ≤ d) (hHi : d ≤ ndims a)
    (hSd : sizeDim a d = sd) (hSdNe : (sd == int 1) = false)
    (hSim : (similar a).run s0 = (Except.ok b, s1))
    (hNndNe : (int ((((dimensionRange a (int 1) (ndims a) (int 1)).filter
      (fun i => decide ((sizeDim a i == int 1) = true ∨ (i == d) = true))).length : Nat) : Int) == ndims a) = false)
    (hM : prod (a.dims.take (d.val - 1).toNat) = m)
    (hM1 : (m == int 1) = true)
    (hLoop : (forIn (m := BitMutationM) (dimensionRange a (int 0) (a.len - m * sd) (m * sd)) PUnit.unit (fun j _ => do
      let _ ← forIn (intRange (int 1) sd) PUnit.unit (fun i _ => do
        let _ ← set b (← get a (j + i)) (j + (sd + int 1 - i))
        pure (ForInStep.yield PUnit.unit))
      pure (ForInStep.yield PUnit.unit))).run s1 = (Except.ok PUnit.unit, s2)) :
    (bitArrayReverseDim (A := A) ndims sizeDim copy similar get set prod copyChunksCall dimensionRange a d).run s0 =
      (Except.ok b, s2) := by
  have hcond : (!(int 1 ≤ d ∧ d ≤ ndims a)) = false := by
    simp only [hLo, hHi, and_self, decide_true, Bool.not_true]
  unfold bitArrayReverseDim
  dsimp only
  rw [hcond, if_neg (by decide)]
  rw [hSd, hSdNe, if_neg (by decide)]
  rw [shape_run_bind, hSim]; dsimp only
  rw [shape_run_bind]
  rw [forIn_count_zero (dimensionRange a (int 1) (ndims a) (int 1))
    (fun i => (sizeDim a i == int 1) = true ∨ (i == d) = true) _
    (fun i r s => by
      by_cases hp : (sizeDim a i == int 1) = true ∨ (i == d) = true
      · simp only [hp, ite_true, shape_run_pure]
      · simp only [hp, ite_false, shape_run_pure])
    s1]
  dsimp only
  rw [hNndNe, if_neg (by decide)]
  rw [hM, hM1, if_pos rfl]
  rw [shape_run_bind, hLoop]; dsimp only
  exact shape_run_pure _ _

private theorem bitArrayReverseDim_copy {N : Nat} {A : Type}
    (ndims : BitArray N → I64) (sizeDim : BitArray N → I64 → I64)
    (copy similar : BitArray N → BitMutationM (BitArray N))
    (get : BitArray N → I64 → BitMutationM Bool)
    (set : BitArray N → Bool → I64 → BitMutationM Unit)
    (prod : List I64 → I64)
    (copyChunksCall : Nat → I64 → Nat → I64 → I64 → BitMutationM Unit)
    (dimensionRange : BitArray N → I64 → I64 → I64 → List I64)
    (a b : BitArray N) (d sd m : I64) (s0 s1 s2 : State)
    (hLo : int 1 ≤ d) (hHi : d ≤ ndims a)
    (hSd : sizeDim a d = sd) (hSdNe : (sd == int 1) = false)
    (hSim : (similar a).run s0 = (Except.ok b, s1))
    (hNndNe : (int ((((dimensionRange a (int 1) (ndims a) (int 1)).filter
      (fun i => decide ((sizeDim a i == int 1) = true ∨ (i == d) = true))).length : Nat) : Int) == ndims a) = false)
    (hM : prod (a.dims.take (d.val - 1).toNat) = m)
    (hMNe : (m == int 1) = false)
    (hLoop : (forIn (m := BitMutationM) (intRange (int 1) sd) PUnit.unit (fun i _ => do
      let _ ← forIn (dimensionRange a (int 0) (a.len - m * sd) (m * sd)) PUnit.unit (fun j _ => do
        copyChunksCall b.chunks (j + int 1 + (sd + int 1 - i - int 1) * m) a.chunks (j + int 1 + (i - int 1) * m) m
        pure (ForInStep.yield PUnit.unit))
      pure (ForInStep.yield PUnit.unit))).run s1 = (Except.ok PUnit.unit, s2)) :
    (bitArrayReverseDim (A := A) ndims sizeDim copy similar get set prod copyChunksCall dimensionRange a d).run s0 =
      (Except.ok b, s2) := by
  have hcond : (!(int 1 ≤ d ∧ d ≤ ndims a)) = false := by
    simp only [hLo, hHi, and_self, decide_true, Bool.not_true]
  unfold bitArrayReverseDim
  dsimp only
  rw [hcond, if_neg (by decide)]
  rw [hSd, hSdNe, if_neg (by decide)]
  rw [shape_run_bind, hSim]; dsimp only
  rw [shape_run_bind]
  rw [forIn_count_zero (dimensionRange a (int 1) (ndims a) (int 1))
    (fun i => (sizeDim a i == int 1) = true ∨ (i == d) = true) _
    (fun i r s => by
      by_cases hp : (sizeDim a i == int 1) = true ∨ (i == d) = true
      · simp only [hp, ite_true, shape_run_pure]
      · simp only [hp, ite_false, shape_run_pure])
    s1]
  dsimp only
  rw [hNndNe, if_neg (by decide)]
  rw [hM, hMNe, if_neg (by decide)]
  rw [shape_run_bind, hLoop]; dsimp only
  exact shape_run_pure _ _

private theorem reverseDimTyped_sd1 (B : BitArray 2) (axis : I64) (s : State)
    (hLo : int 1 ≤ axis) (hHi : axis ≤ int (B.dims.length : Int))
    (hSd : (B.dims.getD (axis.val.toNat - 1) (int 1) == int 1) = true) :
    (reverseDimTyped B axis).run s = (cloneBitArray B).run s :=
  bitArrayReverseDim_sd1 (A := Bool) (fun a => int a.dims.length)
    (fun a i => a.dims.getD (i.val.toNat - 1) (int 1))
    cloneBitArray similarBitArray
    (fun a i => unsafeBitGetIndex a.chunks i) (fun a x i => unsafeBitSetIndex a.chunks x i)
    (fun dims => dims.foldl (· * ·) (int 1)) copyChunks rangeByStep
    B axis s hLo hHi hSd

private theorem reverseDimTyped_allOnes (B b : BitArray 2) (axis sd : I64)
    (s0 s1 s2 : State)
    (hLo : int 1 ≤ axis) (hHi : axis ≤ int (B.dims.length : Int))
    (hSd : B.dims.getD (axis.val.toNat - 1) (int 1) = sd)
    (hSdNe : (sd == int 1) = false)
    (hSim : (similarBitArray B).run s0 = (Except.ok b, s1))
    (hNndEq : (int ((((rangeByStep B (int 1) (int (B.dims.length : Int)) (int 1)).filter
      (fun i => decide ((B.dims.getD (i.val.toNat - 1) (int 1) == int 1) = true ∨ (i == axis) = true))).length : Nat) : Int) ==
      int (B.dims.length : Int)) = true)
    (hLoop : (forIn (m := BitMutationM) (intRange (int 1) sd) PUnit.unit (fun i _ => do
      let _ ← unsafeBitSetIndex b.chunks (← unsafeBitGetIndex B.chunks (sd + int 1 - i)) i
      pure (ForInStep.yield PUnit.unit))).run s1 = (Except.ok PUnit.unit, s2)) :
    (reverseDimTyped B axis).run s0 = (Except.ok b, s2) :=
  bitArrayReverseDim_allOnes (A := Bool) (fun a => int a.dims.length)
    (fun a i => a.dims.getD (i.val.toNat - 1) (int 1))
    cloneBitArray similarBitArray
    (fun a i => unsafeBitGetIndex a.chunks i) (fun a x i => unsafeBitSetIndex a.chunks x i)
    (fun dims => dims.foldl (· * ·) (int 1)) copyChunks rangeByStep
    B b axis sd s0 s1 s2 hLo hHi hSd hSdNe hSim hNndEq hLoop

private theorem reverseDimTyped_m1 (B b : BitArray 2) (axis sd m : I64)
    (s0 s1 s2 : State)
    (hLo : int 1 ≤ axis) (hHi : axis ≤ int (B.dims.length : Int))
    (hSd : B.dims.getD (axis.val.toNat - 1) (int 1) = sd)
    (hSdNe : (sd == int 1) = false)
    (hSim : (similarBitArray B).run s0 = (Except.ok b, s1))
    (hNndNe : (int ((((rangeByStep B (int 1) (int (B.dims.length : Int)) (int 1)).filter
      (fun i => decide ((B.dims.getD (i.val.toNat - 1) (int 1) == int 1) = true ∨ (i == axis) = true))).length : Nat) : Int) ==
      int (B.dims.length : Int)) = false)
    (hM : (B.dims.take (axis.val - 1).toNat).foldl (· * ·) (int 1) = m)
    (hM1 : (m == int 1) = true)
    (hLoop : (forIn (m := BitMutationM) (rangeByStep B (int 0) (B.len - m * sd) (m * sd)) PUnit.unit (fun j _ => do
      let _ ← forIn (intRange (int 1) sd) PUnit.unit (fun i _ => do
        let _ ← unsafeBitSetIndex b.chunks (← unsafeBitGetIndex B.chunks (j + i)) (j + (sd + int 1 - i))
        pure (ForInStep.yield PUnit.unit))
      pure (ForInStep.yield PUnit.unit))).run s1 = (Except.ok PUnit.unit, s2)) :
    (reverseDimTyped B axis).run s0 = (Except.ok b, s2) :=
  bitArrayReverseDim_m1 (A := Bool) (fun a => int a.dims.length)
    (fun a i => a.dims.getD (i.val.toNat - 1) (int 1))
    cloneBitArray similarBitArray
    (fun a i => unsafeBitGetIndex a.chunks i) (fun a x i => unsafeBitSetIndex a.chunks x i)
    (fun dims => dims.foldl (· * ·) (int 1)) copyChunks rangeByStep
    B b axis sd m s0 s1 s2 hLo hHi hSd hSdNe hSim hNndNe hM hM1 hLoop

private theorem reverseDimTyped_copy (B b : BitArray 2) (axis sd m : I64)
    (s0 s1 s2 : State)
    (hLo : int 1 ≤ axis) (hHi : axis ≤ int (B.dims.length : Int))
    (hSd : B.dims.getD (axis.val.toNat - 1) (int 1) = sd)
    (hSdNe : (sd == int 1) = false)
    (hSim : (similarBitArray B).run s0 = (Except.ok b, s1))
    (hNndNe : (int ((((rangeByStep B (int 1) (int (B.dims.length : Int)) (int 1)).filter
      (fun i => decide ((B.dims.getD (i.val.toNat - 1) (int 1) == int 1) = true ∨ (i == axis) = true))).length : Nat) : Int) ==
      int (B.dims.length : Int)) = false)
    (hM : (B.dims.take (axis.val - 1).toNat).foldl (· * ·) (int 1) = m)
    (hMNe : (m == int 1) = false)
    (hLoop : (forIn (m := BitMutationM) (intRange (int 1) sd) PUnit.unit (fun i _ => do
      let _ ← forIn (rangeByStep B (int 0) (B.len - m * sd) (m * sd)) PUnit.unit (fun j _ => do
        copyChunks b.chunks (j + int 1 + (sd + int 1 - i - int 1) * m) B.chunks (j + int 1 + (i - int 1) * m) m
        pure (ForInStep.yield PUnit.unit))
      pure (ForInStep.yield PUnit.unit))).run s1 = (Except.ok PUnit.unit, s2)) :
    (reverseDimTyped B axis).run s0 = (Except.ok b, s2) :=
  bitArrayReverseDim_copy (A := Bool) (fun a => int a.dims.length)
    (fun a i => a.dims.getD (i.val.toNat - 1) (int 1))
    cloneBitArray similarBitArray
    (fun a i => unsafeBitGetIndex a.chunks i) (fun a x i => unsafeBitSetIndex a.chunks x i)
    (fun dims => dims.foldl (· * ·) (int 1)) copyChunks rangeByStep
    B b axis sd m s0 s1 s2 hLo hHi hSd hSdNe hSim hNndNe hM hMNe hLoop

private theorem reverseDim_loop_allOnes (xs : List Bool) (size : Nat)
    (hLenSize : xs.length = size) (hSizeLe : size ≤ 2 ^ 31) :
    let s0 := initWords (encodeBits xs)
    let zeros := List.replicate (wordCount xs.length) (u64 0)
    let s1 := shiftFreshHeap s0 (zeros.map some)
    ∃ wsOut : List U64,
      (forIn (m := BitMutationM) (intRange (int 1) (int (size : Int))) PUnit.unit (fun i _ => do
        let _ ← unsafeBitSetIndex 1 (← unsafeBitGetIndex 0 (int (size : Int) + int 1 - i)) i
        pure (ForInStep.yield PUnit.unit))).run s1 =
        (Except.ok PUnit.unit, shiftFreshHeap s0 (wsOut.map some)) ∧
      wsOut.length = wordCount xs.length ∧
      ∀ j < size, packedBit (wsOut.getD (j / 64) (u64 0)) (j % 64) = xs.getD (size - 1 - j) false := by
  dsimp only
  let s0 := initWords (encodeBits xs)
  let zeros := List.replicate (wordCount xs.length) (u64 0)
  let s1 := shiftFreshHeap s0 (zeros.map some)
  have hZerosLen : zeros.length = wordCount xs.length := List.length_replicate
  let P : Nat → State → Prop := fun t st =>
    ∃ ws : List U64, st = shiftFreshHeap s0 (ws.map some) ∧ ws.length = wordCount xs.length ∧
      ∀ j < t, packedBit (ws.getD (j / 64) (u64 0)) (j % 64) = xs.getD (size - 1 - j) false
  obtain ⟨sOut, hrunLoop, ⟨wsOut, hEqOut, hLenOut, hBitsOut⟩⟩ :=
    forIn_range_bm_inv size
      (fun k => do
        let _ ← unsafeBitSetIndex 1
          (← unsafeBitGetIndex 0 (int (size : Int) + int 1 - int ((k + 1 : Nat) : Int)))
          (int ((k + 1 : Nat) : Int))
        pure (ForInStep.yield PUnit.unit))
      P s1 ⟨zeros, rfl, hZerosLen, fun _ h => by omega⟩
      (fun k st hk ⟨ws, hst, hwl, hinv⟩ => by
        subst hst
        have hsrcIdx : int (size : Int) + int 1 - int ((k + 1 : Nat) : Int) =
            int (((size - 1 - k) + 1 : Nat) : Int) := by
          rw [packedInt_add, dequeIntSub]; apply congrArg int; omega
        rw [hsrcIdx]
        have hget := fresh_unsafeBitGetIndex xs ws (size - 1 - k) (by omega) (by omega)
        obtain ⟨ws', hwl', hset, hsetBits⟩ := fresh_unsafeBitSetIndex xs ws k
          (xs.getD (size - 1 - k) false) (by omega) hwl (by omega)
        refine ⟨shiftFreshHeap s0 (ws'.map some), ?_, ⟨ws', rfl, hwl'.trans hwl, ?_⟩⟩
        · dsimp only [s0]
          exact bm_nested_let_yield (unsafeBitGetIndex 0 (int (((size - 1 - k) + 1 : Nat) : Int)))
            (fun v => unsafeBitSetIndex 1 v (int ((k + 1 : Nat) : Int))) _ _ _ _ hget hset
        · intro j hj
          rw [hsetBits j (by omega)]
          by_cases heq : j = k
          · subst heq; rw [if_pos rfl]
          · rw [if_neg heq]; exact hinv j (by omega))
  refine ⟨wsOut, ?_, hLenOut, hBitsOut⟩
  rw [packedObserve_intRange size (by omega), List.forIn_map, ← hEqOut]
  exact hrunLoop

private theorem reverseDim_loop_m1_inner (xs : List Bool) (ws0 : List U64) (size q : Nat)
    (hSizeLe : size ≤ 2 ^ 31) (hLenBound : xs.length ≤ 2 ^ 31)
    (hwl0 : ws0.length = wordCount xs.length) (hqBound : q * size + size ≤ xs.length) :
    let s0 := initWords (encodeBits xs)
    ∃ wsMid : List U64,
      (forIn (m := BitMutationM) (intRange (int 1) (int (size : Int))) PUnit.unit (fun i _ => do
        let _ ← unsafeBitSetIndex 1
          (← unsafeBitGetIndex 0 (int ((q * size : Nat) : Int) + i))
          (int ((q * size : Nat) : Int) + (int (size : Int) + int 1 - i))
        pure (ForInStep.yield PUnit.unit))).run (shiftFreshHeap s0 (ws0.map some)) =
        (Except.ok PUnit.unit, shiftFreshHeap s0 (wsMid.map some)) ∧
      wsMid.length = wordCount xs.length ∧
      (∀ idx < q * size,
        packedBit (wsMid.getD (idx / 64) (u64 0)) (idx % 64) =
          packedBit (ws0.getD (idx / 64) (u64 0)) (idx % 64)) ∧
      (∀ c < size,
        packedBit (wsMid.getD ((q * size + (size - 1 - c)) / 64) (u64 0))
          ((q * size + (size - 1 - c)) % 64) = xs.getD (q * size + c) false) := by
  dsimp only
  let s0 := initWords (encodeBits xs)
  let Pin : Nat → State → Prop := fun t st =>
    ∃ ws : List U64, st = shiftFreshHeap s0 (ws.map some) ∧ ws.length = wordCount xs.length ∧
      (∀ idx < q * size,
        packedBit (ws.getD (idx / 64) (u64 0)) (idx % 64) =
          packedBit (ws0.getD (idx / 64) (u64 0)) (idx % 64)) ∧
      (∀ c < t,
        packedBit (ws.getD ((q * size + (size - 1 - c)) / 64) (u64 0))
          ((q * size + (size - 1 - c)) % 64) = xs.getD (q * size + c) false)
  obtain ⟨sMid, hrunIn, ⟨wsMid, hEqMid, hLenMid, hPresMid, hCurMid⟩⟩ :=
    forIn_map_range_bm_inv size (fun c => int ((c + 1 : Nat) : Int))
      (fun i => do
        let _ ← unsafeBitSetIndex 1
          (← unsafeBitGetIndex 0 (int ((q * size : Nat) : Int) + i))
          (int ((q * size : Nat) : Int) + (int (size : Int) + int 1 - i))
        pure (ForInStep.yield PUnit.unit))
      Pin (shiftFreshHeap s0 (ws0.map some))
      ⟨ws0, rfl, hwl0, fun _ _ => rfl, fun _ h => by omega⟩
      (fun c st' hc ⟨ws, hst', hwl, hpres, hcur⟩ => by
        subst hst'
        have hsrcIdx : int ((q * size : Nat) : Int) + int ((c + 1 : Nat) : Int) =
            int (((q * size + c) + 1 : Nat) : Int) := by
          rw [packedInt_add]; apply congrArg int; omega
        have hdstIdx : int ((q * size : Nat) : Int) +
            (int (size : Int) + int 1 - int ((c + 1 : Nat) : Int)) =
            int (((q * size + (size - 1 - c)) + 1 : Nat) : Int) := by
          rw [packedInt_add, dequeIntSub, packedInt_add]
          apply congrArg int; omega
        rw [hsrcIdx, hdstIdx]
        have hget := fresh_unsafeBitGetIndex xs ws (q * size + c) (by omega) (by omega)
        obtain ⟨ws', hwl', hset, hsetBits⟩ := fresh_unsafeBitSetIndex xs ws
          (q * size + (size - 1 - c)) (xs.getD (q * size + c) false)
          (by omega) hwl (by omega)
        refine ⟨shiftFreshHeap s0 (ws'.map some), ?_,
          ⟨ws', rfl, hwl'.trans hwl, ?_, ?_⟩⟩
        · dsimp only [s0]
          exact bm_nested_let_yield
            (unsafeBitGetIndex 0 (int (((q * size + c) + 1 : Nat) : Int)))
            (fun v => unsafeBitSetIndex 1 v (int (((q * size + (size - 1 - c)) + 1 : Nat) : Int)))
            _ _ _ _ hget hset
        · intro idx hidx
          rw [hsetBits idx (by omega), if_neg (by omega)]
          exact hpres idx hidx
        · intro c' hc'
          rw [hsetBits _ (by omega)]
          by_cases heq : c' = c
          · subst heq; rw [if_pos rfl]
          · rw [if_neg (by omega)]; exact hcur c' (by omega))
  refine ⟨wsMid, ?_, hLenMid, hPresMid, hCurMid⟩
  rw [packedObserve_intRange size (by omega), ← hEqMid]
  exact hrunIn

private theorem reverseDim_loop_m1 (xs : List Bool) (size trailing : Nat)
    (hSizePos : 0 < size) (hTrailingPos : 0 < trailing)
    (hSplit : xs.length = size * trailing) (hLenBound : xs.length ≤ 2 ^ 31) :
    let s0 := initWords (encodeBits xs)
    let zeros := List.replicate (wordCount xs.length) (u64 0)
    let s1 := shiftFreshHeap s0 (zeros.map some)
    ∃ wsOut : List U64,
      (forIn (m := BitMutationM) ((List.range trailing).map (fun q => int ((q * size : Nat) : Int))) PUnit.unit
        (fun j _ => do
          let _ ← forIn (intRange (int 1) (int (size : Int))) PUnit.unit (fun i _ => do
            let _ ← unsafeBitSetIndex 1 (← unsafeBitGetIndex 0 (j + i)) (j + (int (size : Int) + int 1 - i))
            pure (ForInStep.yield PUnit.unit))
          pure (ForInStep.yield PUnit.unit))).run s1 =
        (Except.ok PUnit.unit, shiftFreshHeap s0 (wsOut.map some)) ∧
      wsOut.length = wordCount xs.length ∧
      ∀ idx < xs.length,
        packedBit (wsOut.getD (idx / 64) (u64 0)) (idx % 64) =
          xs.getD ((idx / size) * size + (size - 1 - idx % size)) false := by
  dsimp only
  let s0 := initWords (encodeBits xs)
  let zeros := List.replicate (wordCount xs.length) (u64 0)
  let s1 := shiftFreshHeap s0 (zeros.map some)
  have hZerosLen : zeros.length = wordCount xs.length := List.length_replicate
  have hSizeLe : size ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.le_mul_of_pos_right size hTrailingPos) (by rwa [← hSplit])
  let Pout : Nat → State → Prop := fun q st =>
    ∃ ws : List U64, st = shiftFreshHeap s0 (ws.map some) ∧ ws.length = wordCount xs.length ∧
      ∀ idx < q * size,
        packedBit (ws.getD (idx / 64) (u64 0)) (idx % 64) =
          xs.getD ((idx / size) * size + (size - 1 - idx % size)) false
  obtain ⟨sOut, hrunOut, ⟨wsOut, hEqOut, hLenOut, hBitsOut⟩⟩ :=
    forIn_map_range_bm_inv trailing (fun q => int ((q * size : Nat) : Int))
      (fun j => do
        let _ ← forIn (intRange (int 1) (int (size : Int))) PUnit.unit (fun i _ => do
          let _ ← unsafeBitSetIndex 1 (← unsafeBitGetIndex 0 (j + i)) (j + (int (size : Int) + int 1 - i))
          pure (ForInStep.yield PUnit.unit))
        pure (ForInStep.yield PUnit.unit))
      Pout s1 ⟨zeros, rfl, hZerosLen, fun _ h => by omega⟩
      (fun q st hq ⟨ws0, hst0, hwl0, hinv0⟩ => by
        subst hst0
        have hqBound : q * size + size ≤ xs.length := by
          rw [hSplit]
          calc q * size + size = (q + 1) * size := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ trailing * size := Nat.mul_le_mul_right size hq
            _ = size * trailing := Nat.mul_comm _ _
        obtain ⟨wsMid, hrunIn, hLenMid, hPresMid, hCurMid⟩ :=
          reverseDim_loop_m1_inner xs ws0 size q hSizeLe hLenBound hwl0 hqBound
        refine ⟨shiftFreshHeap s0 (wsMid.map some), ?_, ⟨wsMid, rfl, hLenMid, ?_⟩⟩
        · exact bm_let_yield _ _ _ PUnit.unit hrunIn
        · intro idx hidx
          by_cases hlt : idx < q * size
          · rw [hPresMid idx hlt]; exact hinv0 idx hlt
          · have hdiv : idx / size = q := Nat.div_eq_of_lt_le (by omega) hidx
            have hmodLt : idx % size < size := Nat.mod_lt idx hSizePos
            let c := size - 1 - idx % size
            have hcLt : c < size := by omega
            have hidxEq : q * size + (size - 1 - c) = idx := by
              have hdm := Nat.div_add_mod' idx size
              rw [hdiv] at hdm
              omega
            have h := hCurMid c hcLt
            rw [hidxEq] at h
            rw [h, hdiv])
  refine ⟨wsOut, ?_, hLenOut, fun idx hidx => hBitsOut idx (by rw [hSplit, Nat.mul_comm] at hidx; exact hidx)⟩
  rw [← hEqOut]
  exact hrunOut

private theorem reverseDim_loop_copy_inner (xs : List Bool) (ws0 : List U64)
    (stride size trailing c : Nat)
    (hStridePos : 0 < stride) (hSizePos : 0 < size) (hTrailingPos : 0 < trailing)
    (hc : c < size) (hSplit : xs.length = (stride * size) * trailing) (hLenBound : xs.length ≤ 2 ^ 31)
    (hwl0 : ws0.length = wordCount xs.length) :
    let block := stride * size
    let s0 := initWords (encodeBits xs)
    let revTarget (idx : Nat) : Bool :=
      xs.getD ((idx / block) * block + (size - 1 - (idx % block) / stride) * stride + idx % stride) false
    ∃ wsMid : List U64,
      (forIn (m := BitMutationM) ((List.range trailing).map (fun q => int ((q * block : Nat) : Int))) PUnit.unit
        (fun j _ => do
          copyChunks 1 (j + int 1 + (int (size : Int) + int 1 - int ((c + 1 : Nat) : Int) - int 1) * int (stride : Int))
            0 (j + int 1 + (int ((c + 1 : Nat) : Int) - int 1) * int (stride : Int)) (int (stride : Int))
          pure (ForInStep.yield PUnit.unit))).run (shiftFreshHeap s0 (ws0.map some)) =
        (Except.ok PUnit.unit, shiftFreshHeap s0 (wsMid.map some)) ∧
      wsMid.length = wordCount xs.length ∧
      ∀ idx < xs.length,
        packedBit (wsMid.getD (idx / 64) (u64 0)) (idx % 64) =
          if (idx % block) / stride = size - 1 - c then revTarget idx
          else packedBit (ws0.getD (idx / 64) (u64 0)) (idx % 64) := by
  dsimp only
  let block := stride * size
  let s0 := initWords (encodeBits xs)
  have hBlockPos : 0 < block := Nat.mul_pos hStridePos hSizePos
  have hBlockLe : block ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.le_mul_of_pos_right block hTrailingPos) (by rwa [← hSplit])
  have hStrideLe : stride ≤ 2 ^ 31 := Nat.le_trans (Nat.le_mul_of_pos_right stride hSizePos) hBlockLe
  have hSizeLe : size ≤ 2 ^ 31 := Nat.le_trans (Nat.le_mul_of_pos_left size hStridePos) hBlockLe
  let revTarget (idx : Nat) : Bool :=
    xs.getD ((idx / block) * block + (size - 1 - (idx % block) / stride) * stride + idx % stride) false
  let Pin : Nat → State → Prop := fun r st =>
    ∃ ws : List U64, st = shiftFreshHeap s0 (ws.map some) ∧ ws.length = wordCount xs.length ∧
      ∀ idx < xs.length,
        packedBit (ws.getD (idx / 64) (u64 0)) (idx % 64) =
          if idx / block < r ∧ (idx % block) / stride = size - 1 - c then revTarget idx
          else packedBit (ws0.getD (idx / 64) (u64 0)) (idx % 64)
  obtain ⟨sMid, hrunIn, ⟨wsMid, hEqMid, hLenMid, hMidInv⟩⟩ :=
    forIn_map_range_bm_inv trailing (fun q => int ((q * block : Nat) : Int))
      (fun j => do
        copyChunks 1 (j + int 1 + (int (size : Int) + int 1 - int ((c + 1 : Nat) : Int) - int 1) * int (stride : Int))
          0 (j + int 1 + (int ((c + 1 : Nat) : Int) - int 1) * int (stride : Int)) (int (stride : Int))
        pure (ForInStep.yield PUnit.unit))
      Pin (shiftFreshHeap s0 (ws0.map some))
      ⟨ws0, rfl, hwl0, fun idx _ => by simp only [Nat.not_lt_zero, false_and, ite_false]⟩
      (fun q st' hq ⟨ws, hst', hwl, hinv⟩ => by
        subst hst'
        let posS := q * block + c * stride
        let posD := q * block + (size - 1 - c) * stride
        have hqBlockLe : (q + 1) * block ≤ xs.length := by
          rw [hSplit, Nat.mul_comm block trailing]
          exact Nat.mul_le_mul_right block hq
        have hPosSBound : posS + stride ≤ xs.length := by
          have h1 : (c + 1) * stride ≤ block := by
            dsimp only [block]; rw [Nat.mul_comm stride size]; exact Nat.mul_le_mul_right stride hc
          have h2 : posS + stride = q * block + (c + 1) * stride := by
            dsimp only [posS]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          rw [h2]
          calc q * block + (c + 1) * stride ≤ q * block + block := Nat.add_le_add_left h1 _
            _ = (q + 1) * block := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ xs.length := hqBlockLe
        have hPosDBound : posD + stride ≤ xs.length := by
          have h1 : (size - 1 - c + 1) * stride ≤ block := by
            dsimp only [block]; rw [Nat.mul_comm stride size]
            exact Nat.mul_le_mul_right stride (show size - 1 - c + 1 ≤ size by omega)
          have h2 : posD + stride = q * block + (size - 1 - c + 1) * stride := by
            dsimp only [posD]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          rw [h2]
          calc q * block + (size - 1 - c + 1) * stride ≤ q * block + block := Nat.add_le_add_left h1 _
            _ = (q + 1) * block := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ xs.length := hqBlockLe
        have hOffs : int ((q * block : Nat) : Int) + int 1 +
            (int ((c + 1 : Nat) : Int) - int 1) * int stride =
            int ((posS + 1 : Nat) : Int) := by
          have hsub1 : int ((c + 1 : Nat) : Int) - int 1 = int (c : Int) := by
            rw [dequeIntSub]; apply congrArg int; omega
          have hcmul : c * stride ≤ 2 ^ 31 :=
            Nat.le_trans (Nat.mul_le_mul_right stride (Nat.le_of_lt hc))
              (by rw [Nat.mul_comm]; exact hBlockLe)
          rw [hsub1, packedInt_mul_nat c stride (by omega) (by omega) (by omega),
            packedInt_add, packedInt_add]
          apply congrArg int; dsimp only [posS]; omega
        have hBoffs : int ((q * block : Nat) : Int) + int 1 +
            (int (size : Int) + int 1 - int ((c + 1 : Nat) : Int) - int 1) * int stride =
            int ((posD + 1 : Nat) : Int) := by
          have hsub2 : int (size : Int) + int 1 - int ((c + 1 : Nat) : Int) - int 1 =
              int ((size - 1 - c : Nat) : Int) := by
            rw [packedInt_add, dequeIntSub, dequeIntSub]; apply congrArg int; omega
          have hdmul : (size - 1 - c) * stride ≤ 2 ^ 31 :=
            Nat.le_trans (Nat.mul_le_mul_right stride (show size - 1 - c ≤ size by omega))
              (by rw [Nat.mul_comm]; exact hBlockLe)
          rw [hsub2, packedInt_mul_nat (size - 1 - c) stride (by omega) (by omega) (by omega),
            packedInt_add, packedInt_add]
          apply congrArg int; dsimp only [posD]; omega
        rw [hOffs, hBoffs]
        obtain ⟨ws', hwl', hcopy, hcopyBits⟩ := copyChunks_fresh_heap xs ws posD posS stride
          (by omega) hwl hPosDBound hPosSBound
        refine ⟨shiftFreshHeap s0 (ws'.map some), ?_,
          ⟨ws', rfl, hwl'.trans hwl, ?_⟩⟩
        · dsimp only [s0]
          exact bm_do_yield _ _ _ hcopy
        · intro idx hidx
          rw [hcopyBits idx hidx]
          have hRangeIff : (posD ≤ idx ∧ idx < posD + stride) ↔
              (idx / block = q ∧ (idx % block) / stride = size - 1 - c) := by
            constructor
            · rintro ⟨hlo', hhi'⟩
              have hq1 : q * block ≤ idx := by dsimp only [posD] at hlo'; omega
              have hq2 : idx < (q + 1) * block := by
                dsimp only [posD] at hhi'
                have : (size - 1 - c) * stride + stride ≤ block := by
                  dsimp only [block]; rw [← Nat.succ_mul, Nat.mul_comm stride size]
                  exact Nat.mul_le_mul_right stride (show (size - 1 - c).succ ≤ size by omega)
                rw [Nat.add_mul, Nat.one_mul]; omega
              have hdivB : idx / block = q := Nat.div_eq_of_lt_le hq1 hq2
              have hmodB : idx % block = idx - q * block := by
                have hdm := Nat.div_add_mod' idx block; rw [hdivB] at hdm; omega
              have hc1 : (size - 1 - c) * stride ≤ idx % block := by
                dsimp only [posD] at hlo'; omega
              have hc2 : idx % block < (size - 1 - c + 1) * stride := by
                dsimp only [posD] at hhi'; rw [Nat.add_mul, Nat.one_mul]; omega
              exact ⟨hdivB, Nat.div_eq_of_lt_le hc1 hc2⟩
            · rintro ⟨hdivB, hdivC⟩
              have hdmB := Nat.div_add_mod' idx block
              have hdmC := Nat.div_add_mod' (idx % block) stride
              have hmodLt := Nat.mod_lt (idx % block) hStridePos
              rw [hdivB] at hdmB
              rw [hdivC] at hdmC
              dsimp only [posD]
              omega
          by_cases hIn : posD ≤ idx ∧ idx < posD + stride
          · rw [if_pos hIn]
            obtain ⟨hdivB, hdivC⟩ := hRangeIff.mp hIn
            rw [if_pos ⟨by omega, hdivC⟩]
            have hmodS : idx - posD = idx % stride := by
              have hdmB := Nat.div_add_mod' idx block
              have hdmC := Nat.div_add_mod' (idx % block) stride
              rw [hdivB] at hdmB
              rw [hdivC] at hdmC
              have hmodMod : (idx % block) % stride = idx % stride := by
                dsimp only [block]
                exact Nat.mod_mul_right_mod idx stride size
              dsimp only [posD]
              omega
            dsimp only [revTarget]
            rw [hdivB, hdivC, show size - 1 - (size - 1 - c) = c by omega, hmodS]
          · rw [if_neg hIn, hinv idx hidx]
            have hNotHit : ¬ (idx / block = q ∧ (idx % block) / stride = size - 1 - c) :=
              fun h => hIn (hRangeIff.mpr h)
            by_cases hprev : idx / block < q ∧ (idx % block) / stride = size - 1 - c
            · rw [if_pos hprev, if_pos ⟨by omega, hprev.2⟩]
            · rw [if_neg hprev, if_neg (fun h => by
                by_cases heq : idx / block = q
                · exact hNotHit ⟨heq, h.2⟩
                · exact hprev ⟨by omega, h.2⟩)])
  refine ⟨wsMid, by rw [← hEqMid]; exact hrunIn, hLenMid, ?_⟩
  intro idx hidx
  rw [hMidInv idx hidx]
  have hqLt : idx / block < trailing := by
    have h1 : idx < trailing * block := by rwa [hSplit, Nat.mul_comm] at hidx
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h1)
  by_cases hcEq : (idx % block) / stride = size - 1 - c
  · rw [if_pos ⟨hqLt, hcEq⟩, if_pos hcEq]
  · rw [if_neg (fun h => hcEq h.2), if_neg hcEq]

private theorem reverseDim_loop_copy (xs : List Bool) (stride size trailing : Nat)
    (hStridePos : 0 < stride) (hSizePos : 0 < size) (hTrailingPos : 0 < trailing)
    (hSplit : xs.length = (stride * size) * trailing) (hLenBound : xs.length ≤ 2 ^ 31) :
    let block := stride * size
    let s0 := initWords (encodeBits xs)
    let zeros := List.replicate (wordCount xs.length) (u64 0)
    let s1 := shiftFreshHeap s0 (zeros.map some)
    ∃ wsOut : List U64,
      (forIn (m := BitMutationM) (intRange (int 1) (int (size : Int))) PUnit.unit (fun i _ => do
        let _ ← forIn ((List.range trailing).map (fun q => int ((q * block : Nat) : Int))) PUnit.unit (fun j _ => do
          copyChunks 1 (j + int 1 + (int (size : Int) + int 1 - i - int 1) * int (stride : Int))
            0 (j + int 1 + (i - int 1) * int (stride : Int)) (int (stride : Int))
          pure (ForInStep.yield PUnit.unit))
        pure (ForInStep.yield PUnit.unit))).run s1 =
        (Except.ok PUnit.unit, shiftFreshHeap s0 (wsOut.map some)) ∧
      wsOut.length = wordCount xs.length ∧
      ∀ idx < xs.length,
        packedBit (wsOut.getD (idx / 64) (u64 0)) (idx % 64) =
          xs.getD ((idx / block) * block + (size - 1 - (idx % block) / stride) * stride + idx % stride) false := by
  dsimp only
  let block := stride * size
  let s0 := initWords (encodeBits xs)
  let zeros := List.replicate (wordCount xs.length) (u64 0)
  let s1 := shiftFreshHeap s0 (zeros.map some)
  have hZerosLen : zeros.length = wordCount xs.length := List.length_replicate
  have hBlockPos : 0 < block := Nat.mul_pos hStridePos hSizePos
  have hBlockLe : block ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.le_mul_of_pos_right block hTrailingPos) (by rwa [← hSplit])
  have hSizeLe : size ≤ 2 ^ 31 := Nat.le_trans (Nat.le_mul_of_pos_left size hStridePos) hBlockLe
  let revTarget (idx : Nat) : Bool :=
    xs.getD ((idx / block) * block + (size - 1 - (idx % block) / stride) * stride + idx % stride) false
  let Pout : Nat → State → Prop := fun t st =>
    ∃ ws : List U64, st = shiftFreshHeap s0 (ws.map some) ∧ ws.length = wordCount xs.length ∧
      ∀ idx < xs.length, size - t ≤ (idx % block) / stride →
        packedBit (ws.getD (idx / 64) (u64 0)) (idx % 64) = revTarget idx
  obtain ⟨sOut, hrunOut, ⟨wsOut, hEqOut, hLenOut, hBitsOut⟩⟩ :=
    forIn_map_range_bm_inv size (fun c => int ((c + 1 : Nat) : Int))
      (fun i => do
        let _ ← forIn ((List.range trailing).map (fun q => int ((q * block : Nat) : Int))) PUnit.unit (fun j _ => do
          copyChunks 1 (j + int 1 + (int (size : Int) + int 1 - i - int 1) * int (stride : Int))
            0 (j + int 1 + (i - int 1) * int (stride : Int)) (int (stride : Int))
          pure (ForInStep.yield PUnit.unit))
        pure (ForInStep.yield PUnit.unit))
      Pout s1 ⟨zeros, rfl, hZerosLen, fun idx _ hge => by
        exfalso
        have hlt : (idx % block) / stride < size :=
          Nat.div_lt_of_lt_mul (Nat.mod_lt idx hBlockPos)
        omega⟩
      (fun c st hc ⟨ws0, hst0, hwl0, hinv0⟩ => by
        subst hst0
        obtain ⟨wsMid, hrunIn, hLenMid, hMidBits⟩ :=
          reverseDim_loop_copy_inner xs ws0 stride size trailing c
            hStridePos hSizePos hTrailingPos hc hSplit hLenBound hwl0
        refine ⟨shiftFreshHeap s0 (wsMid.map some), ?_, ⟨wsMid, rfl, hLenMid, ?_⟩⟩
        · exact bm_let_yield _ _ _ PUnit.unit hrunIn
        · intro idx hidx hge
          rw [hMidBits idx hidx]
          by_cases hcEq : (idx % block) / stride = size - 1 - c
          · rw [if_pos hcEq]
          · rw [if_neg hcEq]; exact hinv0 idx hidx (by omega))
  refine ⟨wsOut, ?_, hLenOut, fun idx hidx => hBitsOut idx hidx (by rw [Nat.sub_self]; exact Nat.zero_le _)⟩
  rw [packedObserve_intRange size (by omega), ← hEqOut]
  exact hrunOut

/-- Main proof of `ReverseDimsNonemptyAgrees` under `ReasonableShape`, `ReasonableArray`,
and `ReasonableJInt` input hypotheses. -/
theorem reverseDimsNonempty_reasonable_proof (dims : List I64) (xs : List Bool) (axis : I64)
    (hArr : ReasonableArray (dims.map fun d => ((1 : Int), d.val)) xs.length)
    (hPos : ∀ d ∈ dims, int 0 < d) (hLo : int 1 ≤ axis) (hHi : axis ≤ int (Int.ofNat dims.length)) :
    let B : BitArray 2 := ⟨0, int xs.length, dims⟩
    let state := initWords (encodeBits xs)
    match (reverseDimTyped B axis).run state with
    | (.ok result, state') => result.dims = dims ∧ bitValues state' result = reverseAxisBits dims axis xs
    | (.error _, _) => False := by
  dsimp only
  let B : BitArray 2 := ⟨0, int xs.length, dims⟩
  let s0 := initWords (encodeBits xs)
  let sizes := dims.map fun d => d.val.toNat
  have hAxes := hArr.1
  have hLenEq : xs.length = sizes.foldl (· * ·) 1 := by
    rw [hArr.2, axesTotalLength_eq_foldl]
  have hLenBound : xs.length ≤ 2 ^ 31 := by
    rw [hArr.2]; exact hAxes.2.2
  have hRank : dims.length ≤ 32 := by
    simpa only [List.length_map] using hAxes.1
  have hDimPos : ∀ d ∈ dims, 1 ≤ d.val ∧ d.val ≤ 2 ^ 31 := by
    intro d hd
    have hp : 0 < d.val := hPos d hd
    have ha := hAxes.2.1 ((1 : Int), d.val) (List.mem_map.mpr ⟨d, hd, rfl⟩)
    exact ⟨by omega, ha.2.2⟩
  have hSizesPos : ∀ s ∈ sizes, 0 < s := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
    have := (hDimPos d hd).1
    omega
  have hLenPos : 0 < xs.length := by
    rw [hLenEq]; exact foldl_mul_pos sizes hSizesPos
  have hAxisLo : 1 ≤ axis.val := hLo
  have hHiCast : axis ≤ int (dims.length : Int) := hHi
  have hAxisHi : axis.val ≤ (dims.length : Int) := by
    have hv := packedInt_val dims.length (by omega)
    have h : axis.val ≤ (int (dims.length : Int)).val := hHiCast
    rwa [hv] at h
  have hRankPos : 0 < dims.length := by omega
  let d := axis.val.toNat - 1
  have hdLt : d < dims.length := by dsimp only [d]; omega
  have hAxisEq : axis = int ((d + 1 : Nat) : Int) :=
    int_eq_of_val axis (d + 1) (by omega) (by dsimp only [d]; omega)
  have hdSub : (axis.val - 1).toNat = d := by dsimp only [d]; omega
  let size := sizes.getD d 1
  let stride := (sizes.take d).foldl (· * ·) 1
  let trailing := (sizes.drop (d + 1)).foldl (· * ·) 1
  let block := stride * size
  have hSizeDef : size = (dims.getD d (int 1)).val.toNat := by
    have hdLtS : d < sizes.length := by simp only [sizes, List.length_map]; exact hdLt
    simp only [size, sizes, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hdLt, Option.map_some, Option.getD_some]
  have hSplit : xs.length = block * trailing := by
    rw [hLenEq, foldl_mul_split sizes d (by simp only [sizes, List.length_map]; exact hdLt)]
  have hSizePos : 0 < size := by
    have hdLtS : d < sizes.length := by simp only [sizes, List.length_map]; exact hdLt
    have hmem : sizes[d]'hdLtS ∈ sizes := List.getElem_mem hdLtS
    have hg : size = sizes[d]'hdLtS := by
      simp only [size, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdLtS, Option.getD_some]
    rw [hg]; exact hSizesPos _ hmem
  have hStridePos : 0 < stride :=
    foldl_mul_pos _ (fun s hs => hSizesPos s (List.mem_of_mem_take hs))
  have hTrailingPos : 0 < trailing :=
    foldl_mul_pos _ (fun s hs => hSizesPos s (List.mem_of_mem_drop hs))
  have hBlockPos : 0 < block := Nat.mul_pos hStridePos hSizePos
  have hBlockLe : block ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.le_mul_of_pos_right block hTrailingPos) (by rwa [← hSplit])
  have hStrideLe : stride ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.le_mul_of_pos_right stride hSizePos) hBlockLe
  have hSizeLe : size ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.le_mul_of_pos_left size hStridePos) hBlockLe
  have hSdEq : dims.getD (axis.val.toNat - 1) (int 1) = int (size : Int) := by
    change dims.getD d (int 1) = int (size : Int)
    have hmem : dims.getD d (int 1) ∈ dims := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdLt, Option.getD_some]
      exact List.getElem_mem hdLt
    have hp := (hDimPos _ hmem).1
    exact int_eq_of_val _ size (by omega) (by rw [hSizeDef]; omega)
  -- Dispatch by `size = 1` vs `size ≥ 2` without unfolding `bitArrayReverseDim` inside `match`
  rcases Decidable.em (size = 1) with hSize1 | hSizeNe1
  -- Case 1: sd == 1
  · have hbeq : (B.dims.getD (axis.val.toNat - 1) (int 1) == int 1) = true := by
      change (dims.getD (axis.val.toNat - 1) (int 1) == int 1) = true
      rw [hSdEq, hSize1]; rfl
    have hrun : (reverseDimTyped B axis).run s0 =
        (.ok { B with chunks := 1 },
          shiftFreshHeap (initWords (encodeBits xs)) ((encodeBits xs).map some)) := by
      rw [reverseDimTyped_sd1 B axis s0 hLo hHiCast hbeq]
      exact cloneBitArray_run xs dims hLenBound
    rw [hrun]
    refine ⟨rfl, ?_⟩
    have hbv := bitValues_fresh_heap xs dims (encodeBits xs) (fun i => xs.getD i false)
      (by omega) (packedEncoded_length xs) (fun i hi => by
        have hc : i / 64 < wordCount xs.length := by unfold wordCount; omega
        rw [shiftNearLeftEncodedGet xs _ hc, packedWord_bit xs _ _ (Nat.mod_lt _ (by decide)),
          show i / 64 * 64 + i % 64 = i by omega])
    rw [hbv]
    unfold reverseAxisBits
    dsimp only
    apply List.map_congr_left
    intro i _
    change xs.getD i false =
      xs.getD ((i / (stride * size)) * (stride * size) +
        (size - 1 - (i % (stride * size)) / stride) * stride + i % stride) false
    rw [hSize1, Nat.mul_one]
    have hcoord : (i % stride) / stride = 0 := Nat.div_eq_of_lt (Nat.mod_lt i hStridePos)
    rw [hcoord]
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    exact congrArg (fun idx => xs.getD idx false) (Nat.div_add_mod' i stride).symm
  -- Case 2: sd != 1 (so size ≥ 2)
  · have hSizeGe2 : 2 ≤ size := by omega
    have hbeq : (int (size : Int) == int 1) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro h
      have hv := congrArg Subtype.val h
      rw [packedInt_val size (by omega)] at hv
      change (size : Int) = 1 at hv
      omega
    have hsim := similarBitArray_run xs dims hLenBound
    dsimp only at hsim
    let b : BitArray 2 := { B with chunks := 1 }
    let zeros := List.replicate (wordCount xs.length) (u64 0)
    have hZerosLen : zeros.length = wordCount xs.length := List.length_replicate
    let s1 := shiftFreshHeap s0 (zeros.map some)
    let countPred : I64 → Prop := fun i => dims.getD (i.val.toNat - 1) (int 1) == int 1 ∨ i == axis
    let nndNat := (((List.range dims.length).map (fun k => int ((k + 1 : Nat) : Int))).filter
      (fun i => decide (countPred i))).length
    have hNndLen : ((rangeByStep B (int 1) (int (B.dims.length : Int)) (int 1)).filter
        (fun i => decide ((B.dims.getD (i.val.toNat - 1) (int 1) == int 1) = true ∨ (i == axis) = true))).length = nndNat := by
      change ((rangeByStep B (int 1) (int (dims.length : Int)) (int 1)).filter
        (fun i => decide (countPred i))).length = nndNat
      rw [rangeByStep_unit B dims.length hRankPos (by omega)]
    have hnndLe : nndNat ≤ dims.length := by
      have h1 := List.length_filter_le (fun i => decide (countPred i))
        ((List.range dims.length).map (fun k => int ((k + 1 : Nat) : Int)))
      simpa only [List.length_map, List.length_range] using h1
    rcases Decidable.em (nndNat = dims.length) with hAllOnes | hNotAllOnes
    -- Subcase 2a: nnd == nd (all other dimensions are 1)
    · have hEqNnd : (int ((((rangeByStep B (int 1) (int (B.dims.length : Int)) (int 1)).filter
          (fun i => decide ((B.dims.getD (i.val.toNat - 1) (int 1) == int 1) = true ∨ (i == axis) = true))).length : Nat) : Int) ==
          int (B.dims.length : Int)) = true := by
        rw [hNndLen]
        change (int (nndNat : Int) == int (dims.length : Int)) = true
        rw [hAllOnes]; exact beq_self_eq_true _
      have hAllPred : ∀ k, k < dims.length → k ≠ d → sizes.getD k 1 = 1 := by
        intro k hk hne
        have hlenL : ((List.range dims.length).map (fun k => int ((k + 1 : Nat) : Int))).length = dims.length := by
          simp only [List.length_map, List.length_range]
        have hfilt := filter_all_of_length_eq (fun i => decide (countPred i))
          ((List.range dims.length).map (fun k => int ((k + 1 : Nat) : Int)))
          (by rw [hlenL]; exact hAllOnes)
        have hmem : int ((k + 1 : Nat) : Int) ∈ (List.range dims.length).map (fun k => int ((k + 1 : Nat) : Int)) :=
          List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
        have hp := of_decide_eq_true (hfilt _ hmem)
        have hkv : (int ((k + 1 : Nat) : Int)).val.toNat - 1 = k := by
          rw [packedInt_val (k + 1) (by omega)]; omega
        rcases hp with h1 | h2
        · rw [hkv] at h1
          have heq1 : dims.getD k (int 1) = int 1 := eq_of_beq h1
          have hsDef : sizes.getD k 1 = (dims.getD k (int 1)).val.toNat := by
            simp only [sizes, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
          rw [hsDef, heq1]; rfl
        · exfalso
          have heq2 : int ((k + 1 : Nat) : Int) = axis := eq_of_beq h2
          rw [hAxisEq] at heq2
          have hv := congrArg Subtype.val heq2
          rw [packedInt_val (k + 1) (by omega), packedInt_val (d + 1) (by omega)] at hv
          exact hne (Nat.succ.inj (Int.ofNat.inj hv))
      have hStride1 : stride = 1 := by
        apply foldl_mul_one
        intro s hs
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
        have hkb : k < d ∧ k < dims.length := by
          simp only [List.length_take, sizes, List.length_map] at hk; omega
        rw [List.getElem_take]
        have hkS : k < sizes.length := by simp only [sizes, List.length_map]; exact hkb.2
        have hg : sizes[k]'hkS = sizes.getD k 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkS]; rfl
        rw [hg]; exact hAllPred k hkb.2 (by omega)
      have hTrailing1 : trailing = 1 := by
        apply foldl_mul_one
        intro s hs
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
        have hkb : d + 1 + k < dims.length := by
          simp only [List.length_drop, sizes, List.length_map] at hk; omega
        rw [List.getElem_drop]
        have hkS : d + 1 + k < sizes.length := by simp only [sizes, List.length_map]; exact hkb
        have hg : sizes[d + 1 + k]'hkS = sizes.getD (d + 1 + k) 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkS]; rfl
        rw [hg]; exact hAllPred (d + 1 + k) hkb (by omega)
      have hLenSize : xs.length = size := by
        rw [hSplit]; simp only [block, hStride1, hTrailing1, Nat.one_mul, Nat.mul_one]
      obtain ⟨wsOut, hrunLoop', hLenOut, hBitsOut⟩ := reverseDim_loop_allOnes xs size hLenSize hSizeLe
      have hrun := reverseDimTyped_allOnes B b axis (int (size : Int)) s0 s1
        (shiftFreshHeap s0 (wsOut.map some)) hLo hHiCast hSdEq hbeq hsim hEqNnd hrunLoop'
      rw [hrun]
      refine ⟨rfl, ?_⟩
      dsimp only [b, B, s0]
      rw [bitValues_fresh_heap xs dims wsOut (fun j => xs.getD (size - 1 - j) false)
        (by omega) hLenOut (fun j hj => hBitsOut j (by omega))]
      unfold reverseAxisBits
      dsimp only
      apply List.map_congr_left
      intro j hj
      have hjb : j < size := by rw [← hLenSize]; exact List.mem_range.mp hj
      change xs.getD (size - 1 - j) false =
        xs.getD ((j / (stride * size)) * (stride * size) +
          (size - 1 - (j % (stride * size)) / stride) * stride + j % stride) false
      rw [hStride1, Nat.one_mul, Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_one,
        Nat.div_eq_of_lt hjb, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hjb]
    -- Subcase 2b & 2c: nnd != nd
    · have hNeNnd : (int ((((rangeByStep B (int 1) (int (B.dims.length : Int)) (int 1)).filter
          (fun i => decide ((B.dims.getD (i.val.toNat - 1) (int 1) == int 1) = true ∨ (i == axis) = true))).length : Nat) : Int) ==
          int (B.dims.length : Int)) = false := by
        rw [hNndLen]
        change (int (nndNat : Int) == int (dims.length : Int)) = false
        apply beq_eq_false_iff_ne.mpr
        intro h
        have hv := congrArg Subtype.val h
        rw [packedInt_val nndNat (by omega), packedInt_val dims.length (by omega)] at hv
        omega
      have hLeadingFold : (B.dims.take (axis.val - 1).toNat).foldl (· * ·) (int 1) = int (stride : Int) := by
        change (dims.take (axis.val - 1).toNat).foldl (· * ·) (int 1) = int (stride : Int)
        rw [hdSub]
        have h := foldl_mul_i64_eq (dims.take d)
          (fun x hx => (hDimPos x (List.mem_of_mem_take hx)).1)
          (by rw [List.map_take]; exact hStrideLe)
        simpa only [List.map_take] using h
      have hBlockMul : int (stride : Int) * int (size : Int) = int (block : Int) :=
        packedInt_mul_nat stride size (by omega) (by omega) (by omega)
      have hRangeB := rangeByStep_blocks B block trailing hBlockPos hTrailingPos
        (by rwa [← hSplit])
      rw [← hSplit] at hRangeB
      rcases Decidable.em (stride = 1) with hStride1 | hStrideNe1
      -- Subcase 2b: m == 1 (stride = 1)
      · have hBeqM : (int (stride : Int) == int 1) = true := by rw [hStride1]; exact beq_self_eq_true _
        have hBlockSize : block = size := by dsimp only [block]; rw [hStride1, Nat.one_mul]
        have hSplitSize : xs.length = size * trailing := by rw [hSplit, hBlockSize]
        obtain ⟨wsOut, hrunOut, hLenOut, hBitsOut⟩ :=
          reverseDim_loop_m1 xs size trailing hSizePos hTrailingPos hSplitSize hLenBound
        have hrunOut' : (forIn (m := BitMutationM) (rangeByStep B (int 0) (B.len - int (stride : Int) * int (size : Int))
              (int (stride : Int) * int (size : Int))) PUnit.unit (fun j _ => do
            let _ ← forIn (intRange (int 1) (int (size : Int))) PUnit.unit (fun i _ => do
              let _ ← unsafeBitSetIndex b.chunks (← unsafeBitGetIndex B.chunks (j + i)) (j + (int (size : Int) + int 1 - i))
              pure (ForInStep.yield PUnit.unit))
            pure (ForInStep.yield PUnit.unit))).run s1 = (Except.ok PUnit.unit, shiftFreshHeap s0 (wsOut.map some)) := by
          rw [hBlockMul, show B.len = int (xs.length : Int) from rfl, hRangeB, hBlockSize]
          exact hrunOut
        have hrun := reverseDimTyped_m1 B b axis (int (size : Int)) (int (stride : Int))
          s0 s1 (shiftFreshHeap s0 (wsOut.map some)) hLo hHiCast hSdEq hbeq hsim hNeNnd hLeadingFold hBeqM hrunOut'
        rw [hrun]
        refine ⟨rfl, ?_⟩
        dsimp only [b, B, s0]
        rw [bitValues_fresh_heap xs dims wsOut
          (fun idx => xs.getD ((idx / size) * size + (size - 1 - idx % size)) false)
          (by omega) hLenOut hBitsOut]
        unfold reverseAxisBits
        dsimp only
        apply List.map_congr_left
        intro idx _
        change xs.getD ((idx / size) * size + (size - 1 - idx % size)) false =
          xs.getD ((idx / (stride * size)) * (stride * size) +
            (size - 1 - (idx % (stride * size)) / stride) * stride + idx % stride) false
        rw [hStride1, Nat.one_mul, Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_one]
      -- Subcase 2c: m != 1 (stride ≥ 2) -> copyChunks loop!
      · have hBeqM : (int (stride : Int) == int 1) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro h
          have hv := congrArg Subtype.val h
          rw [packedInt_val stride (by omega)] at hv
          change (stride : Int) = 1 at hv
          omega
        obtain ⟨wsOut, hrunOut, hLenOut, hBitsOut⟩ :=
          reverseDim_loop_copy xs stride size trailing hStridePos hSizePos hTrailingPos hSplit hLenBound
        have hrunOut' : (forIn (m := BitMutationM) (intRange (int 1) (int (size : Int))) PUnit.unit (fun i _ => do
            let _ ← forIn (rangeByStep B (int 0) (B.len - int (stride : Int) * int (size : Int))
                (int (stride : Int) * int (size : Int))) PUnit.unit (fun j _ => do
              copyChunks b.chunks (j + int 1 + (int (size : Int) + int 1 - i - int 1) * int (stride : Int))
                B.chunks (j + int 1 + (i - int 1) * int (stride : Int)) (int (stride : Int))
              pure (ForInStep.yield PUnit.unit))
            pure (ForInStep.yield PUnit.unit))).run s1 =
            (Except.ok PUnit.unit, shiftFreshHeap s0 (wsOut.map some)) := by
          have hrb : rangeByStep B (int 0) (B.len - int (stride : Int) * int (size : Int))
              (int (stride : Int) * int (size : Int)) =
              (List.range trailing).map (fun q => int ((q * block : Nat) : Int)) := by
            rw [hBlockMul, show B.len = int (xs.length : Int) from rfl, hRangeB]
          simp only [hrb]
          exact hrunOut
        have hrun := reverseDimTyped_copy B b axis (int (size : Int)) (int (stride : Int))
          s0 s1 (shiftFreshHeap s0 (wsOut.map some)) hLo hHiCast hSdEq hbeq hsim hNeNnd hLeadingFold hBeqM hrunOut'
        rw [hrun]
        refine ⟨rfl, ?_⟩
        dsimp only [b, B, s0]
        rw [bitValues_fresh_heap xs dims wsOut
          (fun idx => xs.getD ((idx / block) * block + (size - 1 - (idx % block) / stride) * stride + idx % stride) false)
          (by omega) hLenOut hBitsOut]
        unfold reverseAxisBits
        dsimp only

end JuliaLean.Proofs.base.bitarray.PushProofHelpersReverse
