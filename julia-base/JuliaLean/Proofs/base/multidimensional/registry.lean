import JuliaLean.Reasonable.Array
import JuliaLean.Proofs.base.multidimensional.logical_selection
import JuliaLean.Proofs.base.multidimensional.exception_counterexamples
import JuliaLean.Proofs.base.multidimensional.array_hash_proofs
import JuliaLean.Proofs.base.multidimensional.mask_axes_protocol
import JuliaLean.Proofs.base.multidimensional.range_membership
import JuliaLean.Proofs.base.multidimensional.cartesian_construction
import JuliaLean.Proofs.base.multidimensional.atomic_observations
import JuliaLean.Proofs.base.multidimensional.cartesian_range_constructors
import JuliaLean.Proofs.base.multidimensional.region_geometry_refutations
import JuliaLean.Proofs.base.multidimensional.native_partition
import JuliaLean.Proofs.base.multidimensional.collection_allocation
import JuliaLean.Proofs.base.multidimensional.region_indexing
import JuliaLean.Proofs.base.multidimensional.native_overlap
import JuliaLean.Proofs.base.multidimensional.permutation_bounds
import JuliaLean.Proofs.base.multidimensional.region_collection
import JuliaLean.Proofs.base.multidimensional.index_observations
import JuliaLean.Proofs.base.multidimensional.overlap_observations
import JuliaLean.Proofs.base.multidimensional.display_and_hash_observations
import JuliaLean.Proofs.base.multidimensional.prechecked_observations
import JuliaLean.Proofs.base.multidimensional.logical_bounds
import JuliaLean.Proofs.base.multidimensional.circular_observations
import JuliaLean.Proofs.base.multidimensional.bitassigned_refutation
import JuliaLean.Proofs.base.multidimensional.partition_reconstruction
import JuliaLean.Proofs.base.multidimensional.cartesian_scaling
import JuliaLean.Proofs.base.multidimensional.stored_region_endpoints
import JuliaLean.Proofs.base.multidimensional.cartesian_numeric_conversion
import JuliaLean.Proofs.base.multidimensional.stored_region_membership
import JuliaLean.Proofs.base.multidimensional.stored_iterator_steps
import JuliaLean.Proofs.base.multidimensional.collection_overflow
import JuliaLean.Proofs.base.multidimensional.collection_contracts
import JuliaLean.Proofs.base.multidimensional.native_bit_protocol
import JuliaLean.Proofs.base.multidimensional.RegistryProofs_Topic1
import JuliaLean.Proofs.base.multidimensional.RegistryProofs_Topic2
import JuliaLean.Proofs.base.multidimensional.RegistryProofs_Topic3
import JuliaLean.Proofs.base.multidimensional.RegistryProofs_Topic4
import JuliaLean.Proofs.base.multidimensional.RegistryRTierHelpers

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional
open AliasData
open JuliaLean.Registry

open JuliaLean.Reasonable in
/-- Reasonable-input tier of `CirccopyCorrect`: 1-based `ReasonableArray` destination and source. -/
def CirccopyCorrectReasonable : Prop :=
  ∀ (V : Type) (showSize : CI → String) (dest src : CellArray V),
    ReasonableArray (dest.axes.map (fun r => (r.start.val, r.last.val))) dest.cells.length →
    ReasonableArray (src.axes.map (fun r => (r.start.val, r.last.val))) src.cells.length →
    dest.identity ≠ src.identity →
    dest.axes.length = src.axes.length →
    (∀ r ∈ dest.axes, r.WF) → (∀ r ∈ src.axes, r.WF) →
    dest.axes.map (·.len) = src.axes.map (·.len) →
    dest.cells.length = (dest.axes.map (·.len)).prod →
    src.cells.length = (src.axes.map (·.len)).prod →
    ∃ out, circcopyOutcome showSize dest src = .ok out

theorem circcopyCorrectReasonable_weaken :
    CirccopyCorrect → CirccopyCorrectReasonable :=
  fun h V showSize dest src _ _ hid hlen hdw hsw hmap hdc hsc =>
    h V showSize dest src hid hlen hdw hsw hmap hdc hsc

private theorem zipWith_sub_start_all_zero (xs ys : CIs)
    (hx : ∀ r ∈ xs, r.start = int 1) (hy : ∀ r ∈ ys, r.start = int 1) :
    (List.zipWith (fun isrc idest => isrc.start - idest.start) xs ys).all (fun x => x == int 0) = true := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.all_cons,
        hx x List.mem_cons_self, hy y List.mem_cons_self]
      have h0 : (int 1 - int 1 == int 0) = true := by decide
      rw [h0, Bool.true_and]
      exact ih ys (fun r hr => hx r (List.mem_cons_of_mem _ hr))
        (fun r hr => hy r (List.mem_cons_of_mem _ hr))

theorem circcopyCorrectReasonable_proven : CirccopyCorrectReasonable := by
  intro V showSize dest src hdest hsrc hid _ _ _ hmap hdc hsc
  have h1val : (int 1).val = 1 := by decide
  have hdStart : ∀ r ∈ dest.axes, r.start = int 1 := by
    intro r hr
    have hax := hdest.1.2.1 (r.start.val, r.last.val) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    exact Subtype.ext (hax.1.trans h1val.symm)
  have hsStart : ∀ r ∈ src.axes, r.start = int 1 := by
    intro r hr
    have hax := hsrc.1.2.1 (r.start.val, r.last.val) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    exact Subtype.ext (hax.1.trans h1val.symm)
  have hsz : src.axes.map (fun r => int r.len) = dest.axes.map (fun r => int r.len) := by
    have hs : src.axes.map (fun r => int r.len) =
        (src.axes.map (·.len)).map (fun n : Nat => int (n : Int)) := by
      simp [List.map_map]
    have hd : dest.axes.map (fun r => int r.len) =
        (dest.axes.map (·.len)).map (fun n : Nat => int (n : Int)) := by
      simp [List.map_map]
    rw [hs, hd, hmap]
  have hshift := zipWith_sub_start_all_zero src.axes dest.axes hsStart hdStart
  have hlenEq : dest.cells.length = src.cells.length := by rw [hdc, hsc, hmap]
  have hidFalse : (dest.identity == src.identity) = false := beq_false_of_ne hid
  refine ⟨{ dest with cells := src.cells }, ?_⟩
  unfold circcopyOutcome circcopy
  simp only [hidFalse, Bool.false_eq_true, ↓reduceIte, CellArray.axes, hsz, bne_self_eq_false,
    hshift, CellArray.copy, hlenEq, ↓reduceIte]

open JuliaLean.Reasonable in
/-- Reasonable-input tier of `PermutedimsOffsetCorrect`: 1-based unit-step `ReasonableArray`
with all cells initialized (since `permutedims` legitimately raises `UndefRefError` on `#undef`). -/
def PermutedimsOffsetCorrectReasonable : Prop :=
  ∀ (V : Type) (source : CellArray V),
    ReasonableArray (source.axes.map (fun r => (r.start.val, r.last.val))) source.cells.length →
    (∀ r ∈ source.axes, r.step = int 1) →
    (∀ c ∈ source.cells, c.isSome = true) →
    (∀ r ∈ source.axes, r.WF) →
    source.cells.length = (source.axes.map (·.len)).prod →
    ∀ perm : CI, perm.length = source.axes.length → permutationValid perm = true →
      ∃ output, permutedArrayOutcome source perm = .ok output

theorem permutedimsOffsetCorrectReasonable_weaken :
    PermutedimsOffsetCorrect → PermutedimsOffsetCorrectReasonable :=
  fun h V source _ _ _ hwf hlen perm hplen hpv => h V source hwf hlen perm hplen hpv

section PermutedimsReasonable
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private theorem md_int_val (x : Int) (hlo : -9223372036854775808 ≤ x) (hhi : x ≤ 9223372036854775807) :
    (int x).val = x :=
  wrapInt_of_inRange .i64 x (by
    change -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807
    omega)

private theorem md_add_val (a b : I64)
    (hlo : -9223372036854775808 ≤ a.val + b.val) (hhi : a.val + b.val ≤ 9223372036854775807) :
    (a + b).val = a.val + b.val := by
  change wrapInt .i64 (a.val + b.val) = a.val + b.val
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val + b.val ∧ a.val + b.val ≤ 9223372036854775807
    omega)

private theorem md_sub_val (a b : I64)
    (hlo : -9223372036854775808 ≤ a.val - b.val) (hhi : a.val - b.val ≤ 9223372036854775807) :
    (a - b).val = a.val - b.val := by
  change wrapInt .i64 (a.val - b.val) = a.val - b.val
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val - b.val ∧ a.val - b.val ≤ 9223372036854775807
    omega)

private theorem md_mul_val (a b : I64)
    (hlo : -9223372036854775808 ≤ a.val * b.val) (hhi : a.val * b.val ≤ 9223372036854775807) :
    (a * b).val = a.val * b.val := by
  change wrapInt .i64 (a.val * b.val) = a.val * b.val
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ a.val * b.val ∧ a.val * b.val ≤ 9223372036854775807
    omega)

private theorem axesTotalLength_fold (xs : List (Int × Int)) (acc : Nat) :
    xs.foldl (fun a p => a * (p.2 - p.1 + 1).toNat) acc =
      acc * (xs.map (fun p => (p.2 - p.1 + 1).toNat)).prod := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, Nat.mul_assoc]

private theorem oneTo_rng_props (r : Rng) (hstart : r.start.val = 1) (hstep : r.step = int 1)
    (hwf : r.WF) (hlast_hi : r.last.val ≤ 2147483648) :
    r.last.val = (r.len : Int) ∧ r.len ≤ 2147483648 ∧
      r = unitRange (int 1) (int r.len) ∧
      r.elems = (List.range r.len).map (fun (k : Nat) => int ((k + 1 : Nat) : Int)) := by
  have h1val : (int 1).val = 1 := by decide
  have hstep_val : r.step.val = 1 := by rw [hstep]; exact h1val
  have hlast : r.last.val = (r.len : Int) := by
    cases hlen : r.len with
    | zero =>
      unfold Rng.last Rng.elem
      rw [hstart, hstep_val, hlen]
      decide
    | succ m =>
      have hm := hwf.2 m (by omega)
      have helem : r.elem (m : Int) = ((m + 1 : Nat) : Int) := by
        unfold Rng.elem
        rw [hstart, hstep_val]
        omega
      have hfit : IntTy.min .i64 ≤ ((m + 1 : Nat) : Int) ∧ ((m + 1 : Nat) : Int) ≤ IntTy.max .i64 := by
        simpa [helem] using hm
      unfold Rng.last Rng.elem
      rw [hstart, hstep_val, hlen]
      have harg : 1 + ((↑(m + 1) : Int) - 1) * 1 = ((m + 1 : Nat) : Int) := by omega
      rw [harg]
      exact wrapInt_of_inRange .i64 _ hfit
  have hlen_le : r.len ≤ 2147483648 := by omega
  have hr_eq : r = unitRange (int 1) (int r.len) := by
    rcases r with ⟨s, st, l⟩
    dsimp only at hstart hstep hlen_le ⊢
    unfold unitRange
    have hs : s = int 1 := Subtype.ext (hstart.trans h1val.symm)
    have hlv : (int (l : Int)).val = (l : Int) := md_int_val l (by omega) (by omega)
    have hln : ((int (l : Int)).val - (int 1).val + 1).toNat = l := by rw [hlv, h1val]; omega
    rw [hs, hstep, hln]
  have helems : r.elems = (List.range r.len).map (fun (k : Nat) => int ((k + 1 : Nat) : Int)) := by
    unfold Rng.elems
    apply List.map_congr_left
    intro k _
    unfold Rng.elem int
    rw [hstart, hstep_val]
    congr 1
    omega
  exact ⟨hlast, hlen_le, hr_eq, helems⟩

attribute [local irreducible] int JInt.wrap wrapInt

private theorem md_bind_ok {α β : Type} {x : Result α} {f : α → Result β} {a : α} {b : β}
    (hx : x = .ok a) (hf : f a = .ok b) : (x >>= f) = .ok b := by
  rw [hx]
  exact hf

private theorem perm_sum_eq {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem perm_prod_eq {l1 l2 : List Nat} (h : l1.Perm l2) : l1.prod = l2.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons, ih]
  | swap x y l => simp only [List.prod_cons, Nat.mul_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem md_int_nat_val (n : Nat) (hn : n ≤ 68719476736) :
    (int (n : Int)).val = (n : Int) :=
  md_int_val (n : Int) (by omega) (by omega)

private theorem md_add_val_of {a b : I64} {x y : Int} (ha : a.val = x) (hb : b.val = y)
    (hlo : -68719476736 ≤ x + y) (hhi : x + y ≤ 68719476736) :
    (a + b).val = x + y := by
  have hlo' : -9223372036854775808 ≤ a.val + b.val := by rw [ha, hb]; omega
  have hhi' : a.val + b.val ≤ 9223372036854775807 := by rw [ha, hb]; omega
  rw [md_add_val a b hlo' hhi', ha, hb]

private theorem md_sub_val_of {a b : I64} {x y : Int} (ha : a.val = x) (hb : b.val = y)
    (hlo : -68719476736 ≤ x - y) (hhi : x - y ≤ 68719476736) :
    (a - b).val = x - y := by
  have hlo' : -9223372036854775808 ≤ a.val - b.val := by rw [ha, hb]; omega
  have hhi' : a.val - b.val ≤ 9223372036854775807 := by rw [ha, hb]; omega
  rw [md_sub_val a b hlo' hhi', ha, hb]

private theorem md_mul_val_of {a b : I64} {x y : Int} (ha : a.val = x) (hb : b.val = y)
    (hlo : -68719476736 ≤ x * y) (hhi : x * y ≤ 68719476736) :
    (a * b).val = x * y := by
  have hlo' : -9223372036854775808 ≤ a.val * b.val := by rw [ha, hb]; omega
  have hhi' : a.val * b.val ≤ 9223372036854775807 := by rw [ha, hb]; omega
  rw [md_mul_val a b hlo' hhi', ha, hb]

private theorem md_mapM_ok {α β : Type} (xs : List α) (f : α → Result β) (g : α → β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, List.map_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), bind, Except.bind, pure, Except.pure]

private theorem md_vectorRead_at {α : Type} (xs : List α) (k : Nat)
    (hk : k < xs.length) (hlen : xs.length ≤ 32) :
    vectorRead xs (int (Int.ofNat (k + 1))) = .ok xs[k] := by
  have hc : Int.ofNat (k + 1) = ((k + 1 : Nat) : Int) := rfl
  have hv : (int (Int.ofNat (k + 1))).val = ((k + 1 : Nat) : Int) := by
    rw [hc]
    exact md_int_nat_val (k + 1) (by omega)
  unfold vectorRead JuliaLean.base.array.vectorGet
  have h1 : 1 ≤ (int (Int.ofNat (k + 1))).val ∧ (int (Int.ofNat (k + 1))).val ≤ xs.length := by
    rw [hv]; omega
  have hsub : ((int (Int.ofNat (k + 1))).val - 1).toNat = k := by
    rw [hv]; omega
  rw [if_pos h1, hsub, List.getElem?_eq_getElem hk]
  rfl

private theorem md_tupleGet_at {α : Type} (xs : List α) (i : I64)
    (hlo : 1 ≤ i.val) (hhi : i.val ≤ xs.length) :
    tupleGet xs i = .ok xs[i.val.toNat - 1] := by
  have hk : i.val.toNat - 1 < xs.length := by omega
  unfold tupleGet
  simp only [hlo, ↓reduceIte, List.getElem?_eq_getElem hk]

private theorem nat_le_int_bound {a : Nat} (h : a ≤ 68719476736) :
    -68719476736 ≤ (a : Int) ∧ (a : Int) ≤ 68719476736 := by omega

private theorem nat_add_int_bound {a b : Nat} (h : a + b ≤ 68719476736) :
    -68719476736 ≤ (a : Int) + (b : Int) ∧ (a : Int) + (b : Int) ≤ 68719476736 := by omega

private theorem nat_sub_int_bound {a b : Nat} (ha : a ≤ 68719476736) (hb : b ≤ 68719476736) :
    -68719476736 ≤ (a : Int) - (b : Int) ∧ (a : Int) - (b : Int) ≤ 68719476736 := by omega

private theorem md_tupleGet_idx {α : Type} (xs : List α) (k : Nat)
    (hk : k < xs.length) (hlen : xs.length ≤ 32) :
    tupleGet xs (int (Int.ofNat (k + 1))) = .ok xs[k] := by
  have hc : Int.ofNat (k + 1) = ((k + 1 : Nat) : Int) := rfl
  have hv : (int (Int.ofNat (k + 1))).val = ((k + 1 : Nat) : Int) := by
    rw [hc]
    exact md_int_nat_val (k + 1) (by omega)
  have hres := md_tupleGet_at xs (int (Int.ofNat (k + 1))) (by rw [hv]; omega) (by rw [hv]; omega)
  simpa only [hv, Int.toNat_natCast, Nat.add_sub_cancel] using hres

private theorem permValid_entry_bounds (perm : CI) (hpv : permutationValid perm = true)
    (k : Nat) (hk : k < perm.length) :
    1 ≤ perm[k].val ∧ perm[k].val ≤ perm.length ∧ perm[k].val.toNat - 1 < perm.length := by
  have hperm : (perm.map (fun x => x.val.toNat)).Perm ((List.range perm.length).map (· + 1)) :=
    of_decide_eq_true hpv
  have hmem : perm[k].val.toNat ∈ (List.range perm.length).map (· + 1) :=
    hperm.subset (List.mem_map.mpr ⟨perm[k], List.getElem_mem hk, rfl⟩)
  obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hmem
  have hjlt := List.mem_range.mp hj
  have hval : perm[k].val = ((j + 1 : Nat) : Int) := by omega
  omega

private def pIdx (perm : CI) (k : Nat) : Nat :=
  (perm[k]?.getD (int 0)).val.toNat - 1

private theorem permValid_idx_perm (perm : CI) (hpv : permutationValid perm = true) :
    ((List.range perm.length).map (pIdx perm)).Perm (List.range perm.length) := by
  have hperm : (perm.map (fun x => x.val.toNat)).Perm ((List.range perm.length).map (· + 1)) :=
    of_decide_eq_true hpv
  have h1 : (List.range perm.length).map (pIdx perm) =
      (perm.map (fun x => x.val.toNat)).map (· - 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, pIdx,
        List.getElem?_eq_getElem (by simpa using hi1), Option.getD_some]
  have h2 : ((List.range perm.length).map (· + 1)).map (· - 1) = List.range perm.length := by
    simp [List.map_map, Function.comp_def]
  rw [h1, ← h2]
  exact hperm.map (· - 1)

private theorem permuteLoops_empty {PType : Type}
    (body : I64 → PType × I64 × I64 → Result (PType × I64 × I64)) :
    ∀ (pairs : List (CI × I64)) (state : PType × I64 × I64),
      (∃ p ∈ pairs, p.1 = []) →
      ∃ state', permuteLoops body pairs state = .ok state'
  | [], _, ⟨p, hp, _⟩ => by cases hp
  | (axis, stride) :: rest, state, ⟨p, hp, hpNil⟩ => by
    rcases List.mem_cons.mp hp with hEq | hMem
    · subst hEq
      dsimp only at hpNil
      subst hpNil
      exact ⟨state, rfl⟩
    · have hfold : ∀ (xs : CI) (st : PType × I64 × I64),
          ∃ st', xs.foldlM (fun (P, sumc, ind) i_d => do
            let sumc := sumc + i_d * stride
            let (P, sumc, ind) ← permuteLoops body rest (P, sumc, ind)
            let sumc := sumc - i_d * stride
            return (P, sumc, ind)) st = .ok st' := by
        intro xs
        induction xs with
        | nil => intro st; exact ⟨st, rfl⟩
        | cons x xs ih =>
          intro ⟨P, sumc, ind⟩
          obtain ⟨⟨P1, sumc1, ind1⟩, hrec⟩ := permuteLoops_empty body rest
            (P, sumc + x * stride, ind) ⟨p, hMem, hpNil⟩
          obtain ⟨st', hrest⟩ := ih (P1, sumc1 - x * stride, ind1)
          refine ⟨st', ?_⟩
          rw [List.foldlM_cons]
          refine md_bind_ok (a := (P1, sumc1 - x * stride, ind1)) ?_ hrest
          refine md_bind_ok hrec rfl
      exact hfold axis state

private theorem list_prod_pos (ns : List Nat) (h : ∀ n ∈ ns, 1 ≤ n) : 1 ≤ ns.prod := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.prod_cons]
    exact Nat.mul_le_mul (h n List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem cellArray_strides_len (first : I64) (dims : CI) :
    (CellArray.strides first dims).length = dims.length := by
  induction dims generalizing first with
  | nil => rfl
  | cons d ds ih =>
    simp only [CellArray.strides, List.length_cons, ih]

private theorem cellArray_strides_eq (ns : List Nat) (acc : Nat)
    (hacc : 1 ≤ acc) (hpos : ∀ n ∈ ns, 1 ≤ n) (hle : acc * ns.prod ≤ 2147483648) :
    CellArray.strides (int acc) (ns.map (fun n : Nat => int (n : Int))) =
      (List.range ns.length).map (fun k => int ((acc * (ns.take k).prod : Nat) : Int)) := by
  induction ns generalizing acc with
  | nil => rfl
  | cons n ns ih =>
    have hn : 1 ≤ n := hpos n List.mem_cons_self
    have hns : ∀ x ∈ ns, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have hprod : 1 ≤ ns.prod := list_prod_pos ns hns
    have hn_le : n ≤ 2147483648 := by
      have : n ≤ acc * (n * ns.prod) :=
        Nat.le_trans (Nat.le_mul_of_pos_right n hprod) (Nat.le_mul_of_pos_left _ hacc)
      simpa only [List.prod_cons] using Nat.le_trans this hle
    have hacc_le : acc ≤ 2147483648 := by
      have : acc ≤ acc * (n * ns.prod) := Nat.le_mul_of_pos_right acc (Nat.mul_pos hn hprod)
      simpa only [List.prod_cons] using Nat.le_trans this hle
    have haccn_le : acc * n ≤ 2147483648 := by
      have : acc * n ≤ acc * (n * ns.prod) := by
        rw [← Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ hprod
      simpa only [List.prod_cons] using Nat.le_trans this hle
    have hmul : int (acc : Int) * int (n : Int) = int ((acc * n : Nat) : Int) := by
      apply Subtype.ext
      have ha : (int (acc : Int)).val = (acc : Int) := md_int_val _ (by omega) (by omega)
      have hb : (int (n : Int)).val = (n : Int) := md_int_val _ (by omega) (by omega)
      have hab : (int ((acc * n : Nat) : Int)).val = ((acc * n : Nat) : Int) :=
        md_int_val _ (by omega) (by omega)
      have hnat : (acc : Int) * (n : Int) = ((acc * n : Nat) : Int) := by simp
      rw [md_mul_val _ _ (by rw [ha, hb, hnat]; omega) (by rw [ha, hb, hnat]; omega),
        ha, hb, hab, hnat]
    simp only [List.map_cons, CellArray.strides, List.length_cons, List.range_succ_eq_map,
      List.take_zero, List.prod_nil, Nat.mul_one, hmul]
    congr 1
    rw [ih (acc * n) (Nat.mul_pos hacc hn) hns (by simpa only [List.prod_cons, Nat.mul_assoc] using hle)]
    simp only [List.map_map, Function.comp_def, List.take_succ_cons, List.prod_cons, Nat.mul_assoc]

private theorem maxZeroBased_canon (dims : List Nat) (hpos : ∀ d ∈ dims, 1 ≤ d) :
    ((List.range dims.length).map (fun k => (dims.getD k 1 - 1) * (dims.take k).prod)).sum + 1 =
      dims.prod := by
  induction dims with
  | nil => simp
  | cons d ds ih =>
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    have hds : ∀ x ∈ ds, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons]
    simp only [List.getD_cons_zero, List.take_zero, List.prod_nil, Nat.mul_one,
      List.map_map, Function.comp_def, List.getD_cons_succ, List.take_succ_cons, List.prod_cons]
    have hmul : ((List.range ds.length).map
        (fun x => (ds.getD x 1 - 1) * (d * (ds.take x).prod))).sum =
        d * ((List.range ds.length).map (fun x => (ds.getD x 1 - 1) * (ds.take x).prod)).sum := by
      clear ih
      induction (List.range ds.length) with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, iha, Nat.mul_add]
        have hcomm : (ds.getD a 1 - 1) * (d * (ds.take a).prod) =
            d * ((ds.getD a 1 - 1) * (ds.take a).prod) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (ds.getD a 1 - 1) d, Nat.mul_assoc]
        rw [hcomm]
    rw [hmul]
    have ih' := ih hds
    have hstep : d * ds.prod = d * ((List.range ds.length).map
        (fun x => (ds.getD x 1 - 1) * (ds.take x).prod)).sum + d := by
      rw [← ih', Nat.mul_add, Nat.mul_one]
    omega

private theorem maxSum_canon (dims : List Nat) (hpos : ∀ d ∈ dims, 1 ≤ d) :
    ((List.range dims.length).map (fun k => dims.getD k 1 * (dims.take k).prod)).sum ≤
      dims.length * dims.prod := by
  induction dims with
  | nil => simp
  | cons d ds ih =>
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    have hds : ∀ x ∈ ds, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have hprod : 1 ≤ ds.prod := list_prod_pos ds hds
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons]
    simp only [List.getD_cons_zero, List.take_zero, List.prod_nil, Nat.mul_one,
      List.map_map, Function.comp_def, List.getD_cons_succ, List.take_succ_cons, List.prod_cons]
    have hmul : ((List.range ds.length).map
        (fun x => ds.getD x 1 * (d * (ds.take x).prod))).sum =
        d * ((List.range ds.length).map (fun x => ds.getD x 1 * (ds.take x).prod)).sum := by
      clear ih
      induction (List.range ds.length) with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, iha, Nat.mul_add]
        have hcomm : ds.getD a 1 * (d * (ds.take a).prod) =
            d * (ds.getD a 1 * (ds.take a).prod) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (ds.getD a 1) d, Nat.mul_assoc]
        rw [hcomm]
    rw [hmul]
    have ih' := ih hds
    have h1 : d * ((List.range ds.length).map (fun x => ds.getD x 1 * (ds.take x).prod)).sum ≤
        d * (ds.length * ds.prod) := Nat.mul_le_mul_left d ih'
    have h2 : d ≤ d * ds.prod := Nat.le_mul_of_pos_right d hprod
    have h3 : d * (ds.length * ds.prod) = ds.length * (d * ds.prod) := by
      rw [← Nat.mul_assoc, Nat.mul_comm d ds.length, Nat.mul_assoc]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem foldl_add_int (xs : List Nat) (acc : Nat)
    (hbound : acc + xs.sum ≤ 68719476736) :
    (xs.map (fun n : Nat => int (n : Int))).foldl (· + ·) (int (acc : Int)) =
      int ((acc + xs.sum : Nat) : Int) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons] at hbound ⊢
    have hadd : int (acc : Int) + int (x : Int) = int ((acc + x : Nat) : Int) := by
      apply Subtype.ext
      have ha := md_int_val (acc : Int) (by omega) (by omega)
      have hx := md_int_val (x : Int) (by omega) (by omega)
      have hax := md_int_val ((acc + x : Nat) : Int) (by omega) (by omega)
      rw [md_add_val _ _ (by omega) (by omega), ha, hx, hax]
      omega
    rw [hadd, ih (acc + x) (by omega), Nat.add_assoc]

private def permLoopPairs (spec : List (Nat × Nat)) : List (CI × I64) :=
  spec.map (fun p => ((List.range p.1).map (fun (k : Nat) => int ((k + 1 : Nat) : Int)), int (p.2 : Int)))

private def specMaxSum (spec : List (Nat × Nat)) : Nat :=
  (spec.map (fun p => p.1 * p.2)).sum

private def specStrideSum (spec : List (Nat × Nat)) : Nat :=
  (spec.map Prod.snd).sum

private def specMaxZeroBased (spec : List (Nat × Nat)) : Nat :=
  (spec.map (fun p => (p.1 - 1) * p.2)).sum

private def specLenProd (spec : List (Nat × Nat)) : Nat :=
  (spec.map Prod.fst).prod

private theorem specMaxSum_cons (l s : Nat) (rest : List (Nat × Nat)) :
    specMaxSum ((l, s) :: rest) = l * s + specMaxSum rest := rfl

private theorem specStrideSum_cons (l s : Nat) (rest : List (Nat × Nat)) :
    specStrideSum ((l, s) :: rest) = s + specStrideSum rest := rfl

private theorem specMaxZeroBased_cons (l s : Nat) (rest : List (Nat × Nat)) :
    specMaxZeroBased ((l, s) :: rest) = (l - 1) * s + specMaxZeroBased rest := rfl

private theorem specLenProd_cons (l s : Nat) (rest : List (Nat × Nat)) :
    specLenProd ((l, s) :: rest) = l * specLenProd rest := rfl

private theorem permLoop_step_bounds
    (totalLen totalStrideSum l s m sumcNat zeroBasedNat pickedStride indNat
      restStride restZb restMax restProd : Nat)
    (hl_pos : 1 ≤ l) (hrestProdPos : 1 ≤ restProd) (hm : m + 1 ≤ l)
    (hsumcEq : sumcNat = zeroBasedNat + pickedStride)
    (hpickEq : pickedStride + (s + restStride) = totalStrideSum)
    (hzbLe : zeroBasedNat + ((l - 1) * s + restZb) ≤ totalLen - 1)
    (hmaxLe : sumcNat + (l * s + restMax) ≤ 68719476736)
    (hindLo : 1 ≤ indNat)
    (hindHi : indNat - 1 + l * restProd ≤ totalLen)
    (htot_le : totalLen ≤ 2147483648) :
    m + 1 ≤ 68719476736 ∧
    s ≤ 68719476736 ∧
    (m + 1) * s ≤ 68719476736 ∧
    sumcNat ≤ 68719476736 ∧
    sumcNat + (m + 1) * s ≤ 68719476736 ∧
    sumcNat + (m + 1) * s = (zeroBasedNat + m * s) + (pickedStride + s) ∧
    (pickedStride + s) + restStride = totalStrideSum ∧
    (zeroBasedNat + m * s) + restZb ≤ totalLen - 1 ∧
    (sumcNat + (m + 1) * s) + restMax ≤ 68719476736 ∧
    1 ≤ indNat + m * restProd ∧
    (indNat + m * restProd) - 1 + restProd ≤ totalLen := by
  have hl_tot : l ≤ totalLen := by
    have : l ≤ l * restProd := Nat.le_mul_of_pos_right l hrestProdPos
    omega
  have hks_le : m * s ≤ (l - 1) * s := Nat.mul_le_mul_right s (by omega)
  have hk1s_le : (m + 1) * s ≤ l * s := Nat.mul_le_mul_right s hm
  have hm1_prod : (m + 1) * restProd ≤ l * restProd := Nat.mul_le_mul_right restProd hm
  rw [Nat.add_mul, Nat.one_mul] at hm1_prod
  have hms_eq : (m + 1) * s = m * s + s := by rw [Nat.add_mul, Nat.one_mul]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

private theorem permuteLoops_nonempty {V : Type} (source : CellArray V)
    (hsome : ∀ c ∈ source.cells, c.isSome = true)
    (totalLen totalStrideSum : Nat)
    (htot_eq : source.cells.length = totalLen)
    (htot_pos : 1 ≤ totalLen)
    (htot_le : totalLen ≤ 2147483648)
    (hstride_le : totalStrideSum ≤ 68719476736)
    (offset : I64) (hoff : offset.val = 1 - (totalStrideSum : Int)) :
    ∀ (spec : List (Nat × Nat)) (P : CellArray V) (sumcNat zeroBasedNat pickedStride indNat : Nat),
      (∀ p ∈ spec, 1 ≤ p.1) →
      P.cells.length = totalLen →
      sumcNat = zeroBasedNat + pickedStride →
      pickedStride + specStrideSum spec = totalStrideSum →
      zeroBasedNat + specMaxZeroBased spec ≤ totalLen - 1 →
      sumcNat + specMaxSum spec ≤ 68719476736 →
      1 ≤ indNat →
      indNat - 1 + specLenProd spec ≤ totalLen →
      ∃ P' : CellArray V,
        P'.cells.length = totalLen ∧
        permuteLoops
          (fun sumc (P, sumcState, ind) => do
            let copied ← CellArray.linearSet P (← CellArray.linearGet source (sumc + offset)) ind
            return (copied, sumcState, ind + int 1))
          (permLoopPairs spec) (P, int (sumcNat : Int), int (indNat : Int)) =
        .ok (P', int (sumcNat : Int), int ((indNat + specLenProd spec : Nat) : Int))
  | [], P, sumcNat, zeroBasedNat, pickedStride, indNat,
      _, hPlen, hsumcEq, hpickEq, hzbLe, hmaxLe, hindLo, hindHi => by
    have hpickFull : pickedStride = totalStrideSum := by
      simpa [specStrideSum] using hpickEq
    have hzbLt : zeroBasedNat ≤ totalLen - 1 := by
      simpa [specMaxZeroBased] using hzbLe
    have hsumcLe : sumcNat ≤ 68719476736 := by
      simpa [specMaxSum] using hmaxLe
    have hprod1 : specLenProd [] = 1 := rfl
    have hindLeTot : indNat ≤ totalLen := by
      rw [hprod1] at hindHi
      clear offset hoff hsome hPlen
      omega
    have hsumcVal : (int (sumcNat : Int)).val = (sumcNat : Int) :=
      md_int_nat_val sumcNat hsumcLe
    have hsrcIdxVal : (int (sumcNat : Int) + offset).val = (zeroBasedNat + 1 : Int) := by
      have h1 := md_add_val_of hsumcVal hoff
        (by clear offset hoff hsumcVal; omega) (by clear offset hoff hsumcVal; omega)
      rw [h1]
      clear offset hoff hsumcVal h1
      omega
    have hsrcBounds : 1 ≤ (int (sumcNat : Int) + offset).val ∧
        (int (sumcNat : Int) + offset).val ≤ source.cells.length := by
      rw [hsrcIdxVal, htot_eq]
      clear offset hoff hsumcVal hsrcIdxVal
      omega
    have hsrcK : ((int (sumcNat : Int) + offset).val - 1).toNat = zeroBasedNat := by
      rw [hsrcIdxVal]
      clear offset hoff hsumcVal hsrcIdxVal hsrcBounds
      omega
    have hsrcLt : zeroBasedNat < source.cells.length := by
      rw [htot_eq]
      clear offset hoff hsumcVal hsrcIdxVal hsrcBounds hsrcK
      omega
    have hcellSome : (source.cells[zeroBasedNat]).isSome = true :=
      hsome source.cells[zeroBasedNat] (List.getElem_mem hsrcLt)
    cases hopt : source.cells[zeroBasedNat] with
    | none => simp [hopt] at hcellSome
    | some v =>
      have hget : CellArray.linearGet source (int (sumcNat : Int) + offset) = .ok v := by
        unfold CellArray.linearGet vectorRead JuliaLean.base.array.vectorGet
        rw [if_pos hsrcBounds, hsrcK, List.getElem?_eq_getElem hsrcLt, hopt]
        rfl
      have hindVal : (int (indNat : Int)).val = (indNat : Int) :=
        md_int_nat_val indNat (Nat.le_trans hindLeTot (Nat.le_trans htot_le (by decide)))
      have hdstBounds : 1 ≤ (int (indNat : Int)).val ∧
          (int (indNat : Int)).val ≤ P.cells.length := by
        rw [hindVal, hPlen]
        clear offset hoff hsumcVal hsrcIdxVal hsrcBounds hsrcK hindVal hget
        omega
      have hdstLt : ((int (indNat : Int)).val - 1).toNat < P.cells.length := by
        rw [hindVal, hPlen]
        clear offset hoff hsumcVal hsrcIdxVal hsrcBounds hsrcK hindVal hget hdstBounds
        omega
      have hset : CellArray.linearSet P v (int (indNat : Int)) =
          .ok { P with cells := P.cells.set ((int (indNat : Int)).val - 1).toNat (some v) } := by
        unfold CellArray.linearSet vectorRead JuliaLean.base.array.vectorGet
        rw [if_pos hdstBounds, List.getElem?_eq_getElem hdstLt]
        rfl
      have hindNext : int (indNat : Int) + int 1 = int ((indNat + 1 : Nat) : Int) := by
        apply Subtype.ext
        have h1v : (int 1).val = 1 := md_int_nat_val 1 (by decide)
        have hnv : (int ((indNat + 1 : Nat) : Int)).val = ((indNat + 1 : Nat) : Int) :=
          md_int_nat_val (indNat + 1) (by
            clear offset hoff hsumcVal hsrcIdxVal hsrcBounds hsrcK hindVal hget hdstBounds hdstLt hset h1v
            omega)
        have hsum := md_add_val_of hindVal h1v
          (by clear offset hoff hsumcVal hsrcIdxVal hsrcBounds hsrcK hindVal hget hdstBounds hdstLt hset h1v hnv; omega)
          (by clear offset hoff hsumcVal hsrcIdxVal hsrcBounds hsrcK hindVal hget hdstBounds hdstLt hset h1v hnv; omega)
        rw [hsum, hnv]
        simp
      refine ⟨{ P with cells := P.cells.set ((int (indNat : Int)).val - 1).toNat (some v) },
        by simp [hPlen], ?_⟩
      rw [permLoopPairs, List.map_nil, permuteLoops, hprod1]
      dsimp only
      refine md_bind_ok hget ?_
      refine md_bind_ok hset ?_
      rw [hindNext]
      rfl
  | (l, s) :: rest, P, sumcNat, zeroBasedNat, pickedStride, indNat,
      hpos, hPlen, hsumcEq, hpickEq, hzbLe, hmaxLe, hindLo, hindHi => by
    have hl_pos : 1 ≤ l := hpos (l, s) List.mem_cons_self
    have hrest_pos : ∀ p ∈ rest, 1 ≤ p.1 := fun p hp => hpos p (List.mem_cons_of_mem _ hp)
    rw [specStrideSum_cons] at hpickEq
    rw [specMaxZeroBased_cons] at hzbLe
    rw [specMaxSum_cons] at hmaxLe
    rw [specLenProd_cons] at hindHi ⊢
    have hrestProdPos : 1 ≤ specLenProd rest := by
      unfold specLenProd
      exact list_prod_pos _ (fun d hd => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        exact hrest_pos p hp)
    have hfold : ∀ (m : Nat), m ≤ l →
        ∃ P' : CellArray V,
          P'.cells.length = totalLen ∧
          ((List.range m).map (fun (k : Nat) => int ((k + 1 : Nat) : Int))).foldlM
            (fun (P, sumc, ind) i_d => do
              let sumc := sumc + i_d * int (s : Int)
              let (P, sumc, ind) ← permuteLoops
                (fun sumc (P, sumcState, ind) => do
                  let copied ← CellArray.linearSet P (← CellArray.linearGet source (sumc + offset)) ind
                  return (copied, sumcState, ind + int 1))
                (permLoopPairs rest) (P, sumc, ind)
              let sumc := sumc - i_d * int (s : Int)
              return (P, sumc, ind))
            (P, int (sumcNat : Int), int (indNat : Int)) =
          .ok (P', int (sumcNat : Int), int ((indNat + m * specLenProd rest : Nat) : Int)) := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨P, hPlen, ?_⟩
        simp only [List.range_zero, List.map_nil, List.foldlM_nil, Nat.zero_mul, Nat.add_zero,
          pure, Except.pure]
      | succ m ihm =>
        obtain ⟨Pm, hPmLen, hPmFold⟩ := ihm (Nat.le_of_succ_le hm)
        obtain ⟨hm1_le, hs_le, hms_le, hsumc_le, hsumc_add_le, hsumcEq',
          hpickEq', hzbLe', hmaxLe', hindLo', hindHi'⟩ :=
          permLoop_step_bounds totalLen totalStrideSum l s m sumcNat zeroBasedNat pickedStride indNat
            (specStrideSum rest) (specMaxZeroBased rest) (specMaxSum rest) (specLenProd rest)
            hl_pos hrestProdPos hm hsumcEq hpickEq hzbLe hmaxLe hindLo hindHi htot_le
        have hm1_val : (int ((m + 1 : Nat) : Int)).val = ((m + 1 : Nat) : Int) :=
          md_int_nat_val (m + 1) hm1_le
        have hs_val : (int (s : Int)).val = (s : Int) := md_int_nat_val s hs_le
        have hnat_ms : ((m + 1 : Nat) : Int) * (s : Int) = (((m + 1) * s : Nat) : Int) := by simp
        have hprod_val : (int ((m + 1 : Nat) : Int) * int (s : Int)).val = (((m + 1) * s : Nat) : Int) := by
          have h1 := md_mul_val_of hm1_val hs_val
            (by rw [hnat_ms]; exact (nat_le_int_bound hms_le).1)
            (by rw [hnat_ms]; exact (nat_le_int_bound hms_le).2)
          rw [h1, hnat_ms]
        have hsumc_val : (int (sumcNat : Int)).val = (sumcNat : Int) :=
          md_int_nat_val sumcNat hsumc_le
        have hrhs_val : (int ((sumcNat + (m + 1) * s : Nat) : Int)).val =
            ((sumcNat + (m + 1) * s : Nat) : Int) :=
          md_int_nat_val (sumcNat + (m + 1) * s) hsumc_add_le
        have hsumc_add : int (sumcNat : Int) + int ((m + 1 : Nat) : Int) * int (s : Int) =
            int ((sumcNat + (m + 1) * s : Nat) : Int) := by
          apply Subtype.ext
          have h1 := md_add_val_of hsumc_val hprod_val
            (nat_add_int_bound hsumc_add_le).1
            (nat_add_int_bound hsumc_add_le).2
          rw [h1, hrhs_val]
          simp
        have hsumc_sub : int ((sumcNat + (m + 1) * s : Nat) : Int) -
            int ((m + 1 : Nat) : Int) * int (s : Int) = int (sumcNat : Int) := by
          apply Subtype.ext
          have h1 := md_sub_val_of hrhs_val hprod_val
            (nat_sub_int_bound hsumc_add_le hms_le).1
            (nat_sub_int_bound hsumc_add_le hms_le).2
          rw [h1, hsumc_val]
          simp [Int.natCast_add]
        obtain ⟨Pm1, hPm1Len, hrec⟩ := permuteLoops_nonempty source hsome totalLen totalStrideSum
          htot_eq htot_pos htot_le hstride_le offset hoff rest Pm
          (sumcNat + (m + 1) * s) (zeroBasedNat + m * s) (pickedStride + s)
          (indNat + m * specLenProd rest)
          hrest_pos hPmLen hsumcEq' hpickEq' hzbLe' hmaxLe' hindLo' hindHi'
        have hindEq : indNat + m * specLenProd rest + specLenProd rest =
            indNat + (m + 1) * specLenProd rest := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        refine ⟨Pm1, hPm1Len, ?_⟩
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldlM_append]
        refine md_bind_ok hPmFold ?_
        rw [List.foldlM_cons]
        refine md_bind_ok (a := (Pm1, int (sumcNat : Int),
          int ((indNat + (m + 1) * specLenProd rest : Nat) : Int))) ?_ rfl
        dsimp only
        rw [hsumc_add]
        refine md_bind_ok hrec ?_
        dsimp only
        rw [hsumc_sub, hindEq]
        rfl
    obtain ⟨P', hP'Len, hP'Res⟩ := hfold l (Nat.le_refl l)
    refine ⟨P', hP'Len, ?_⟩
    rw [permLoopPairs, List.map_cons, permuteLoops]
    exact hP'Res

theorem permutedimsOffsetCorrectReasonable_proven : PermutedimsOffsetCorrectReasonable := by
  intro V source harr hstep hsome hwf hlen perm hplen hpv
  have h1val : (int 1).val = 1 := md_int_nat_val 1 (by decide)
  have hrank : source.axes.length ≤ 32 := by
    have := harr.1.1
    simpa using this
  have haxProps : ∀ r ∈ source.axes,
      r.last.val = (r.len : Int) ∧ r.len ≤ 2147483648 ∧
        r = unitRange (int 1) (int r.len) ∧
        r.elems = (List.range r.len).map (fun (k : Nat) => int ((k + 1 : Nat) : Int)) := by
    intro r hr
    have hax := harr.1.2.1 (r.start.val, r.last.val) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    exact oneTo_rng_props r hax.1 (hstep r hr) (hwf r hr) hax.2.2
  have htot_le : (source.axes.map (·.len)).prod ≤ 2147483648 := by
    have ht : JuliaLean.Reasonable.axesTotalLength (source.axes.map (fun r => (r.start.val, r.last.val))) ≤
        2147483648 := harr.1.2.2
    unfold JuliaLean.Reasonable.axesTotalLength at ht
    rw [axesTotalLength_fold, Nat.one_mul, List.map_map] at ht
    have hmapEq : source.axes.map ((fun p : Int × Int => (p.2 - p.1 + 1).toNat) ∘
        fun r => (r.start.val, r.last.val)) = source.axes.map (·.len) := by
      apply List.map_congr_left
      intro r hr
      have hax : r.start.val = 1 ∧ 0 ≤ r.last.val ∧ r.last.val ≤ 2147483648 :=
        harr.1.2.1 (r.start.val, r.last.val) (List.mem_map.mpr ⟨r, hr, rfl⟩)
      have hlp := (haxProps r hr).1
      dsimp only [Function.comp_def]
      rw [hax.1, hlp]
      omega
    rwa [hmapEq] at ht
  let dimsB : CI := CellArray.size source
  have hdimsB_eq : dimsB = source.axes.map (fun r => int (r.len : Int)) := rfl
  have hndimsB : dimsB.length = source.axes.length := by simp [dimsB, CellArray.size, cartesianIndicesSize]
  have hpermCond : (dimsB.length == perm.length && permutationValid perm) = true := by
    rw [hndimsB, hplen, beq_self_eq_true, hpv]; rfl
  have hidxBounds : ∀ (i : Nat) (hi : i < source.axes.length),
      pIdx perm i < source.axes.length ∧
      1 ≤ (perm[i]'(by omega)).val ∧ (perm[i]'(by omega)).val ≤ source.axes.length := by
    intro i hi
    have hb := permValid_entry_bounds perm hpv i (by omega)
    refine ⟨?_, hb.1, by omega⟩
    unfold pIdx
    simp only [List.getElem?_eq_getElem (by omega : i < perm.length), Option.getD_some]
    omega
  -- Compute dimsP
  let dimsP : CI := (List.range source.axes.length).map
    (fun i => int ((source.axes.getD (pIdx perm i) ⟨int 1, int 1, 0⟩).len : Int))
  have hdimsP : ((List.range dimsB.length).mapM fun (i : Nat) => do
      tupleGet dimsB (← vectorRead perm (int (Int.ofNat (i + 1))))) = .ok dimsP := by
    rw [hndimsB]
    apply md_mapM_ok
    intro i hi
    have hilt := List.mem_range.mp hi
    have hvr := md_vectorRead_at perm i (by omega) (by omega)
    have ⟨hpLt, hlo, hhi⟩ := hidxBounds i hilt
    have htg := md_tupleGet_at dimsB (perm[i]'(by omega)) hlo (by omega)
    refine md_bind_ok hvr ?_
    rw [htg]
    congr 1
    have hpIdxEq : (perm[i]'(by omega)).val.toNat - 1 = pIdx perm i := by
      unfold pIdx
      simp [List.getElem?_eq_getElem (by omega : i < perm.length)]
    simp only [dimsB, CellArray.size, cartesianIndicesSize, List.getElem_map, hpIdxEq,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpLt, Option.getD_some]
  -- CellArray.similar succeeds
  have hdimsP_nonneg : dimsP.any (fun n => decide (n.val < 0)) = false := by
    apply List.any_eq_false.mpr
    intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    have hilt := List.mem_range.mp hi
    have hpLt := (hidxBounds i hilt).1
    have hmem : source.axes.getD (pIdx perm i) ⟨int 1, int 1, 0⟩ ∈ source.axes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpLt, Option.getD_some]
      exact List.getElem_mem hpLt
    have hle := (haxProps _ hmem).2.1
    have hv := md_int_nat_val (source.axes.getD (pIdx perm i) ⟨int 1, int 1, 0⟩).len
      (Nat.le_trans hle (by decide))
    rw [hv, decide_eq_true_eq]
    omega
  let P : CellArray V :=
    ⟨source.identity + 1, dimsP.map (unitRange (int 1)),
      List.replicate (dimsP.map (fun n => n.val.toNat)).prod none⟩
  have hsimilar : CellArray.similar source dimsP = .ok P := by
    unfold CellArray.similar
    simp only [hdimsP_nonneg, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hPaxes : P.axes = (List.range source.axes.length).map
      (fun i => source.axes.getD (pIdx perm i) ⟨int 1, int 1, 0⟩) := by
    simp only [P, dimsP, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i hi
    have hilt := List.mem_range.mp hi
    have hpLt := (hidxBounds i hilt).1
    have hmem : source.axes.getD (pIdx perm i) ⟨int 1, int 1, 0⟩ ∈ source.axes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpLt, Option.getD_some]
      exact List.getElem_mem hpLt
    exact (haxProps _ hmem).2.2.1.symm
  -- checkdimsPerm succeeds
  have hcheck : checkdimsPerm List.length permutationValid
      (fun p => (List.range p.length).map fun (i : Nat) => int (Int.ofNat i + 1))
      vectorRead P.axes source.axes perm = .ok () := by
    unfold checkdimsPerm
    have hne : (perm.length != source.axes.length) = false := by rw [hplen, bne_self_eq_false]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hpv, Bool.not_true]
    have hfor : ∀ (l : List Nat), (∀ k ∈ l, k < source.axes.length) →
        forIn (l.map fun (i : Nat) => int (Int.ofNat i + 1)) PUnit.unit
          (fun i _ => do
            if (← tupleGet P.axes i) != (← tupleGet source.axes (← vectorRead perm i)) then
              throw (Error.dimensionMismatch "destination tensor of incorrect size")
            pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
      intro l hl
      induction l with
      | nil => rfl
      | cons k ks ih =>
        have hk := hl k List.mem_cons_self
        have hPaxisLen : P.axes.length = source.axes.length := by rw [hPaxes]; simp
        have htgP := md_tupleGet_idx P.axes k (by omega) (by omega)
        have hvr := md_vectorRead_at perm k (by omega) (by omega)
        have ⟨hpLt, hlo, hhi⟩ := hidxBounds k hk
        have htgS := md_tupleGet_at source.axes (perm[k]'(by omega)) hlo hhi
        have hpIdxEq : (perm[k]'(by omega)).val.toNat - 1 = pIdx perm k := by
          unfold pIdx
          simp [List.getElem?_eq_getElem (by omega : k < perm.length)]
        have hEqAxis : P.axes[k]'(by omega) = source.axes[(perm[k]'(by omega)).val.toNat - 1]'(by omega) := by
          simp only [hPaxes, List.getElem_map, List.getElem_range, hpIdxEq,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpLt, Option.getD_some]
        have hofNat : Int.ofNat k + 1 = Int.ofNat (k + 1) := by
          simp [Int.ofNat_eq_natCast]
        rw [List.map_cons, List.forIn_cons, hofNat]
        refine md_bind_ok (a := ForInStep.yield PUnit.unit) ?_
          (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
        refine md_bind_ok htgP ?_
        refine md_bind_ok hvr ?_
        refine md_bind_ok htgS ?_
        rw [hEqAxis, bne_self_eq_false]
        rfl
    have hres := hfor (List.range perm.length) (fun k hk => by rw [← hplen]; exact List.mem_range.mp hk)
    refine md_bind_ok hres rfl
  -- strides computation succeeds
  let nativeStrides := CellArray.strides (int 1) dimsB
  have hnsLen : nativeStrides.length = source.axes.length := by
    rw [cellArray_strides_len, hndimsB]
  let strides : CI := (List.range source.axes.length).map
    (fun d => nativeStrides.getD (pIdx perm d) (int 0))
  have hstrides : ((List.range dimsB.length).mapM fun (d : Nat) => do
      tupleGet nativeStrides (← vectorRead perm (int (Int.ofNat (d + 1))))) = .ok strides := by
    rw [hndimsB]
    apply md_mapM_ok
    intro d hd
    have hdlt := List.mem_range.mp hd
    have hvr := md_vectorRead_at perm d (by omega) (by omega)
    have ⟨hpLt, hlo, hhi⟩ := hidxBounds d hdlt
    have htg := md_tupleGet_at nativeStrides (perm[d]'(by omega)) hlo (by omega)
    refine md_bind_ok hvr ?_
    rw [htg]
    congr 1
    have hpIdxEq : (perm[d]'(by omega)).val.toNat - 1 = pIdx perm d := by
      unfold pIdx
      simp [List.getElem?_eq_getElem (by omega : d < perm.length)]
    simp only [hpIdxEq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : pIdx perm d < nativeStrides.length), Option.getD_some]
  -- Now split on whether any axis has length 0
  have hidxPerm : ((List.range source.axes.length).map (pIdx perm)).Perm (List.range source.axes.length) := by
    simpa only [hplen] using permValid_idx_perm perm hpv
  have hcondNot : (!(dimsB.length == perm.length && permutationValid perm)) = false := by
    rw [hpermCond]; rfl
  by_cases hzero : ∃ r ∈ source.axes, r.len = 0
  · obtain ⟨r0, hr0, hr0Zero⟩ := hzero
    obtain ⟨k0, hk0, hr0Eq⟩ := List.mem_iff_getElem.mp hr0
    have hk0Mem : k0 ∈ (List.range source.axes.length).map (pIdx perm) :=
      hidxPerm.symm.subset (List.mem_range.mpr hk0)
    obtain ⟨d0, hd0Range, hd0Eq⟩ := List.mem_map.mp hk0Mem
    have hd0Lt := List.mem_range.mp hd0Range
    have hP0Len : (P.axes[d0]'(by rw [hPaxes]; simp; omega)).len = 0 := by
      simp only [hPaxes, List.getElem_map, List.getElem_range, hd0Eq,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk0, Option.getD_some, hr0Eq, hr0Zero]
    have hP0Elems : (P.axes[d0]'(by rw [hPaxes]; simp; omega)).elems = [] := by
      unfold Rng.elems; rw [hP0Len]; rfl
    have hpairMem : ((P.axes[d0]'(by rw [hPaxes]; simp; omega)).elems,
        strides[d0]'(by simp [strides]; omega)) ∈
        (((P.axes.map Rng.elems).zip strides).reverse) := by
      rw [List.mem_reverse]
      have hzipGet : ((P.axes.map Rng.elems).zip strides)[d0]'(by simp [hPaxes, strides]; omega) =
          ((P.axes[d0]'(by rw [hPaxes]; simp; omega)).elems,
           strides[d0]'(by simp [strides]; omega)) := by
        simp
      rw [← hzipGet]
      exact List.getElem_mem _
    obtain ⟨⟨Pout, sumcOut, indOut⟩, hloops⟩ := permuteLoops_empty
      (fun sumc (P, sumcState, ind) => do
        let copied ← CellArray.linearSet P (← CellArray.linearGet source
          (sumc + (int 1 - strides.foldl (· + ·) (int 0)))) ind
        return (copied, sumcState, ind + int 1))
      (((P.axes.map Rng.elems).zip strides).reverse) (P, int 0, int 1)
      ⟨_, hpairMem, hP0Elems⟩
    refine ⟨Pout, ?_⟩
    unfold permutedArrayOutcome permutedims
    dsimp only
    have hifFalse : ¬ ((!((CellArray.size source).length == perm.length && permutationValid perm)) = true) := by
      change ¬ ((!(dimsB.length == perm.length && permutationValid perm)) = true)
      rw [hcondNot]; decide
    rw [if_neg hifFalse]
    refine md_bind_ok hdimsP ?_
    refine md_bind_ok hsimilar ?_
    unfold permutedimsBang
    refine md_bind_ok hcheck ?_
    refine md_bind_ok hstrides ?_
    refine md_bind_ok hloops ?_
    rfl
  · have hallPos : ∀ r ∈ source.axes, 1 ≤ r.len := by
      intro r hr
      by_cases hlen0 : r.len = 0
      · exact False.elim (hzero ⟨r, hr, hlen0⟩)
      · omega
    let dims : List Nat := source.axes.map (·.len)
    have hdimsPos : ∀ d ∈ dims, 1 ≤ d := by
      intro d hd
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
      exact hallPos r hr
    have hdimsLen : dims.length = source.axes.length := List.length_map _
    have hdimsB_map : dimsB = dims.map (fun n : Nat => int (n : Int)) := by
      simp [dimsB, CellArray.size, cartesianIndicesSize, dims, List.map_map]
    have hns_eq : nativeStrides =
        (List.range dims.length).map (fun k => int ((1 * (dims.take k).prod : Nat) : Int)) := by
      dsimp only [nativeStrides]
      rw [hdimsB_map]
      exact cellArray_strides_eq dims 1 (Nat.le_refl 1) hdimsPos (by simpa [dims] using htot_le)
    let canonSpec : List (Nat × Nat) :=
      (List.range dims.length).map (fun k => (dims.getD k 1, (dims.take k).prod))
    let fwdSpec : List (Nat × Nat) :=
      (List.range dims.length).map (fun d => (dims.getD (pIdx perm d) 1, (dims.take (pIdx perm d)).prod))
    let fullSpec : List (Nat × Nat) := fwdSpec.reverse
    have hidxPerm' : ((List.range dims.length).map (pIdx perm)).Perm (List.range dims.length) := by
      simpa only [hdimsLen] using hidxPerm
    have hspecPerm : fullSpec.Perm canonSpec := by
      have hf : fwdSpec = ((List.range dims.length).map (pIdx perm)).map
          (fun k => (dims.getD k 1, (dims.take k).prod)) := by
        simp [fwdSpec, List.map_map, Function.comp_def]
      exact (List.reverse_perm fwdSpec).trans (by rw [hf]; exact hidxPerm'.map _)
    have hspecPos : ∀ p ∈ fullSpec, 1 ≤ p.1 := by
      intro p hp
      have hm := hspecPerm.subset hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      have hklt := List.mem_range.mp hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
      exact hdimsPos _ (List.getElem_mem hklt)
    have hprodEq : specLenProd fullSpec = dims.prod := by
      have hp1 : specLenProd fullSpec = specLenProd canonSpec :=
        perm_prod_eq (hspecPerm.map Prod.fst)
      rw [hp1]
      unfold specLenProd
      have hmap : canonSpec.map Prod.fst = dims := by
        apply List.ext_getElem
        · simp [canonSpec]
        · intro i hi1 hi2
          simp only [canonSpec, List.getElem_map, List.getElem_range,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      rw [hmap]
    have hzbEq : specMaxZeroBased fullSpec + 1 = dims.prod := by
      have hp1 : specMaxZeroBased fullSpec = specMaxZeroBased canonSpec :=
        perm_sum_eq (hspecPerm.map (fun p => (p.1 - 1) * p.2))
      rw [hp1]
      unfold specMaxZeroBased
      simpa [canonSpec, List.map_map, Function.comp_def] using maxZeroBased_canon dims hdimsPos
    have hmaxLe : specMaxSum fullSpec ≤ 68719476736 := by
      have hp1 : specMaxSum fullSpec = specMaxSum canonSpec :=
        perm_sum_eq (hspecPerm.map (fun p => p.1 * p.2))
      rw [hp1]
      unfold specMaxSum
      have hc := maxSum_canon dims hdimsPos
      simp only [canonSpec, List.map_map, Function.comp_def]
      have h1 : dims.length * dims.prod ≤ 32 * 2147483648 :=
        Nat.mul_le_mul (by omega) htot_le
      exact Nat.le_trans hc h1
    have hstrideLe : specStrideSum fullSpec ≤ specMaxSum fullSpec := by
      unfold specStrideSum specMaxSum
      have hle_list : ∀ (xs : List (Nat × Nat)), (∀ p ∈ xs, 1 ≤ p.1) →
          (xs.map Prod.snd).sum ≤ (xs.map (fun p => p.1 * p.2)).sum := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hx1 := hxs x List.mem_cons_self
          have h1 : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left x.2 hx1
          have h2 := ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
          omega
      exact hle_list fullSpec hspecPos
    have hstrideBound : specStrideSum fullSpec ≤ 68719476736 :=
      Nat.le_trans hstrideLe hmaxLe
    -- Relate strides to fullSpec
    have hstrides_map : strides = (fwdSpec.map Prod.snd).map (fun n : Nat => int (n : Int)) := by
      apply List.ext_getElem
      · simp [strides, fwdSpec, hdimsLen]
      · intro i hi1 hi2
        have hilt : i < source.axes.length := by simpa [strides] using hi1
        have hpLt := (hidxBounds i hilt).1
        simp only [strides, fwdSpec, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : pIdx perm i < nativeStrides.length), Option.getD_some]
        simp [hns_eq, Nat.one_mul]
    have hstridesSum : strides.foldl (· + ·) (int 0) = int ((specStrideSum fullSpec : Nat) : Int) := by
      rw [hstrides_map]
      have hsumPerm : (fwdSpec.map Prod.snd).sum = specStrideSum fullSpec :=
        perm_sum_eq ((List.reverse_perm fwdSpec).symm.map Prod.snd)
      have hfold := foldl_add_int (fwdSpec.map Prod.snd) 0 (by rw [hsumPerm]; omega)
      simpa only [Nat.zero_add, Int.natCast_zero, hsumPerm] using hfold
    have hoffVal : (int 1 - strides.foldl (· + ·) (int 0)).val = 1 - (specStrideSum fullSpec : Int) := by
      rw [hstridesSum]
      have hssVal := md_int_nat_val (specStrideSum fullSpec) hstrideBound
      exact md_sub_val_of h1val hssVal
        (by clear h1val hssVal haxProps hidxBounds hdimsP hsimilar hcheck hstrides hstridesSum; omega)
        (by clear h1val hssVal haxProps hidxBounds hdimsP hsimilar hcheck hstrides hstridesSum; omega)
    -- Relate ((P.axes.map Rng.elems).zip strides).reverse to permLoopPairs fullSpec
    have hloopsEq : ((P.axes.map Rng.elems).zip strides).reverse = permLoopPairs fullSpec := by
      have hfwdEq : (P.axes.map Rng.elems).zip strides = permLoopPairs fwdSpec := by
        apply List.ext_getElem
        · simp [hPaxes, strides, permLoopPairs, fwdSpec, hdimsLen]
        · intro i hi1 hi2
          have hilt : i < source.axes.length := by simp [hPaxes, strides] at hi1; omega
          have hpLt := (hidxBounds i hilt).1
          have hmem : source.axes[pIdx perm i] ∈ source.axes := List.getElem_mem hpLt
          have helem := (haxProps _ hmem).2.2.2
          have hpLtDims : pIdx perm i < dims.length := by omega
          simp only [List.getElem_zip, hPaxes, List.getElem_map, List.getElem_range,
            permLoopPairs, fwdSpec, strides, hns_eq, Nat.one_mul,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpLt,
            List.getElem?_eq_getElem hpLtDims, Option.getD_some, helem]
          rw [List.getElem?_eq_getElem (by simp [dims]; omega)]
          simp [dims]
      rw [hfwdEq]
      simp [fullSpec, permLoopPairs, List.map_reverse]
    -- P.cells.length = dims.prod
    have hPcellsLen : P.cells.length = dims.prod := by
      have hlen1 : P.cells.length = (dimsP.map (fun n => n.val.toNat)).prod := by
        simp [P]
      have hmapEq : dimsP.map (fun n => n.val.toNat) = fwdSpec.map Prod.fst := by
        apply List.ext_getElem
        · simp [dimsP, fwdSpec, hdimsLen]
        · intro i hi1 hi2
          have hilt : i < source.axes.length := by simpa [dimsP] using hi1
          have hpLt := (hidxBounds i hilt).1
          have hmem : source.axes[pIdx perm i] ∈ source.axes := List.getElem_mem hpLt
          have hle := (haxProps _ hmem).2.1
          have hv := md_int_nat_val (source.axes[pIdx perm i]).len (Nat.le_trans hle (by decide))
          simp only [dimsP, fwdSpec, List.getElem_map, List.getElem_range,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpLt, Option.getD_some,
            dims, hv, Int.toNat_natCast]
          rw [List.getElem?_eq_getElem (by simp; omega)]
          simp
      rw [hlen1, hmapEq]
      have hp1 : (fwdSpec.map Prod.fst).prod = specLenProd fullSpec :=
        perm_prod_eq ((List.reverse_perm fwdSpec).symm.map Prod.fst)
      rw [hp1, hprodEq]
    have htotPos : 1 ≤ dims.prod := list_prod_pos dims hdimsPos
    obtain ⟨Pout, -, hloops⟩ := permuteLoops_nonempty source hsome dims.prod (specStrideSum fullSpec)
      hlen htotPos htot_le hstrideBound
      (int 1 - strides.foldl (· + ·) (int 0)) hoffVal
      fullSpec P 0 0 0 1
      hspecPos hPcellsLen rfl (Nat.zero_add _)
      (by clear h1val hoffVal haxProps hidxBounds hdimsP hsimilar hcheck hstrides hstridesSum hloopsEq; omega)
      (by clear h1val hoffVal haxProps hidxBounds hdimsP hsimilar hcheck hstrides hstridesSum hloopsEq; omega)
      (Nat.le_refl 1)
      (by clear h1val hoffVal haxProps hidxBounds hdimsP hsimilar hcheck hstrides hstridesSum hloopsEq; omega)
    rw [← hloopsEq] at hloops
    simp only [Int.natCast_zero, Int.natCast_one] at hloops
    refine ⟨Pout, ?_⟩
    unfold permutedArrayOutcome permutedims
    dsimp only
    have hifFalse : ¬ ((!((CellArray.size source).length == perm.length && permutationValid perm)) = true) := by
      change ¬ ((!(dimsB.length == perm.length && permutationValid perm)) = true)
      rw [hcondNot]; decide
    rw [if_neg hifFalse]
    refine md_bind_ok hdimsP ?_
    refine md_bind_ok hsimilar ?_
    unfold permutedimsBang
    refine md_bind_ok hcheck ?_
    refine md_bind_ok hstrides ?_
    refine md_bind_ok hloops ?_
    rfl

end PermutedimsReasonable

def entries : List Entry := [
  { id := "ranges-hash-short-equal-consistency", juliaFile := "base/multidimensional.jl",
    juliaFns := ["hash(::AbstractArray, ::UInt)", "hash_shaped", "_hash_fib", "union_split", "hash(::BitArray, ::UInt)"],
    statement := "Integer-valued arrays with equal axes and equal complete iteration contents hash equally in the direct branch, union_split dispatches matching element types to their specialized hash before falling back, _hash_fib folds sampled key-value stream hashes, and BitArray hash returns the prehashed UInt.",
    source := "Hash equality invariant; base/multidimensional.jl:1723,1997-2123", status := .proven,
    prop := ``ShortEqualArrayHashConsistency, thm := some ``shortEqualArrayHashConsistency,
    notes := "Generic over the element, axis, length and intermediate index types. Own-file union-split, Fibonacci, and BitArray callees use their source definitions." },
  { id := "multidimcov-multidimensional-repair-c2", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::LogicalIndex, state)"],
    statement := "LogicalIndex scanning returns the first currently true mask position in iterator order.",
    source := "LogicalIndex docstring and iteration invariant", status := .proven,
    prop := ``LogicalSelection, thm := some ``logicalSelection },
  { id := "multidim-circcopy-empty", juliaFile := "base/multidimensional.jl",
    juliaFns := ["circcopy!", "_circcopy!"],
    statement := "Circular copying succeeds for equal-size distinct arrays, including empty axes.",
    source := "circcopy! docstring", status := .refuted,
    prop := ``CirccopyCorrect, thm := some ``circcopyCorrect_refuted,
    rprop := some ``CirccopyCorrectReasonable, rweaken := some ``circcopyCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``circcopyCorrectReasonable_proven,
    issue := "none found (existing repro and issue searches retained)" },
  { id := "multidimcov-logicalindex-mutable-mask", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::LogicalIndex, state)"],
    statement := "LogicalIndex enumerates the current mask's true positions after mask mutation.",
    source := "LogicalIndex docstring", status := .refuted,
    prop := ``LogicalIndexTracksMask, thm := some ``logicalIndexTracksMask_refuted,
    rprop := some ``RegistryRTierHelpers.LogicalIndexTracksMaskReasonable,
    rweaken := some ``RegistryRTierHelpers.logicalIndexTracksMaskReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``RegistryRTierHelpers.logicalIndexTracksMaskReasonable_refuted,
    issue := "none found (existing repro and issue searches retained)" },
  { id := "multidimcov-permutedims-offset-view", juliaFile := "base/multidimensional.jl",
    juliaFns := ["permutedims(::StridedArray, perm)", "permutedims!", "checkdims_perm"],
    statement := "A valid permutation succeeds for strided arrays with offset axes.",
    source := "permutedims documented contract", status := .refuted,
    prop := ``PermutedimsOffsetCorrect, thm := some ``permutedimsOffsetCorrect_refuted,
    rprop := some ``PermutedimsOffsetCorrectReasonable,
    rweaken := some ``permutedimsOffsetCorrectReasonable_weaken,
    rstatus := .proven, rthm := some ``permutedimsOffsetCorrectReasonable_proven,
    issue := "none found (existing repro and issue searches retained)" },
  { id := "broadcastviews-cartesian-alias", juliaFile := "base/multidimensional.jl",
    juliaFns := ["mightalias(::SubArray, ::SubArray)", "_indicesmightoverlap"],
    statement := "Views sharing a parent position are detected as potentially aliasing, including CartesianIndex index arrays.",
    source := "mightalias conservative-test docstring", status := .refuted,
    prop := ``AliasAssignFresh, thm := some ``aliasAssignFresh_refuted,
    rprop := some ``RegistryRTierHelpers.AliasAssignFreshReasonable,
    rweaken := some ``RegistryRTierHelpers.aliasAssignFreshReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``RegistryRTierHelpers.aliasAssignFreshReasonable_refuted,
    issue := "none found (existing repro and issue searches retained)" },
  { id := "multidim-cartesian-iterate", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::CartesianIndices)", "__inc", "first(::CartesianIndices)", "last(::CartesianIndices)"],
    statement := "CartesianIndices iteration visits every index once in first-coordinate-fastest order, then stops.",
    source := "CartesianIndices docstring, base/multidimensional.jl:212-226", status := .proven,
    prop := ``CartesianIterOrder, thm := some ``cartesianIterOrder },
  { id := "multidim-cartesian-reverse-iterate", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::Reverse{<:CartesianIndices})", "__dec", "first(::CartesianIndices)", "last(::CartesianIndices)"],
    statement := "Reverse iteration visits exactly the forward indices in reverse order.",
    source := "Iterators.reverse documented invariant", status := .proven,
    prop := ``CartesianRevOrder, thm := some ``cartesianRevOrder },
  { id := "multidim-cartesian-isless", juliaFile := "base/multidimensional.jl",
    juliaFns := ["isless(::CartesianIndex, ::CartesianIndex)"],
    statement := "CartesianIndex comparison is an irreflexive, transitive, total order for each rank.",
    source := "isless total-order invariant; base/multidimensional.jl:142", status := .proven,
    prop := ``CartesianIslessOrder, thm := some ``cartesianIslessOrder },
  { id := "multidim-cartesianindices-empty-eq", juliaFile := "base/multidimensional.jl",
    juliaFns := ["==(::CartesianIndices, ::CartesianIndices)"],
    statement := "CartesianIndices equality agrees with equality of represented arrays.",
    source := "AbstractArray shape-and-element equality invariant", status := .refuted,
    prop := ``CartesianEqArrays, thm := some ``cartesianEqArrays_refuted,
    issue := "none found (existing repro and issue searches retained)" },
  { id := "multidim-copyto-empty-size", juliaFile := "base/multidimensional.jl",
    juliaFns := ["copyto!(::AbstractArray, ::CartesianIndices, ::AbstractArray, ::CartesianIndices)"],
    statement := "Region size mismatches throw ArgumentError, including empty destinations.",
    source := "base/multidimensional.jl:1218-1222: sizes of the two regions must match", status := .refuted,
    prop := ``CopytoSizeChecked, thm := some ``copytoSizeChecked_refuted,
    issue := "none found (existing repro and issue searches retained)" },
  { id := "multidimensional-cartesian-neg-involutive", juliaFile := "base/multidimensional.jl",
    juliaFns := ["-(::CartesianIndex)"],
    statement := "Negating a CartesianIndex twice restores every coordinate, including typemin(Int).",
    source := "coordinate arithmetic invariant", status := .proven,
    prop := ``CartesianNegInvolutive, thm := some ``cartesianNegInvolutive },
  { id := "multidimensional-cartesian-minmax-commute", juliaFile := "base/multidimensional.jl",
    juliaFns := ["min(::CartesianIndex, ::CartesianIndex)", "max(::CartesianIndex, ::CartesianIndex)"],
    statement := "Coordinate-wise minimum and maximum are commutative.",
    source := "coordinate lattice invariant", status := .proven,
    prop := ``CartesianMinMaxCommutes, thm := some ``cartesianMinMaxCommutes },
  { id := "multidimensional-cartesian-add-commutes", juliaFile := "base/multidimensional.jl",
    juliaFns := ["+(::CartesianIndex, ::CartesianIndex)"],
    statement := "CartesianIndex addition is commutative for every tuple of Int coordinates.",
    source := "coordinate arithmetic invariant", status := .proven,
    prop := ``CartesianAddCommutes, thm := some ``cartesianAddCommutes },
  { id := "arrayops-diff", juliaFile := "base/multidimensional.jl",
    juliaFns := ["diff(::AbstractVector)", "diff(::AbstractArray)", "diff(::AbstractRange)"],
    statement := "diff(v) on a vector or range with Int64-representable length has length(v)-1 entries (0 for empty v) equal to v[i+1] - v[i] in the element type, and diff(r; dims) throws ArgumentError for dims != 1 across any Integer dimension type.",
    source := "diff docstring, base/multidimensional.jl:1081-1126", status := .proven,
    prop := ``ArrayDiffSpec, thm := some ``arrayDiffSpec },
  { id := "multidim-diff-size", juliaFile := "base/multidimensional.jl",
    juliaFns := ["diff(::AbstractArray)"],
    statement := "diff(A; dims) on any array with Int64-representable axis lengths has the size of A with size(A, dims) reduced by one (not below zero), and throws ArgumentError for dims outside 1:ndims(A) across any Integer dimension type.",
    source := "diff docstring, base/multidimensional.jl:1113-1122", status := .proven,
    prop := ``DiffSize, thm := some ``diffSize_proven },
  { id := "broadcastviews-overlap-conservative", juliaFile := "base/multidimensional.jl",
    juliaFns := ["mightalias(::SubArray, ::SubArray)", "_indicesmightoverlap", "_parentsmatch"],
    statement := "Across all 14 _parentsmatch, _indicesmightoverlap, and mightalias methods and arbitrary scalar, range, and array index types (without CartesianIndex arrays), same-parent views return true whenever the two index sets share an in-bounds parent position, and mismatched-rank tuples throw ErrorException(\"malformed subarray\").",
    source := "mightalias docstring, base/multidimensional.jl:1130-1188", status := .proven,
    prop := ``OverlapConservativeNoCarts, thm := some ``overlapConservativeNoCarts },
  { id := "multidim-circshift-formula", juliaFile := "base/multidimensional.jl",
    juliaFns := ["circshift!", "_circshift!", "copyto!(::AbstractArray, ::CartesianIndices, ::AbstractArray, ::CartesianIndices)", "getindex(::CartesianIndices, ::Vararg{Int})", "in(::CartesianIndex, ::CartesianIndices)", "-(::CartesianIndex, ::CartesianIndex)"],
    statement := "circshift!(dest, src, s)[J] == src[mod.(J .- 1 .- s, n) .+ 1] for each dimension (missing shifts are zero, and empty shift tuples delegate to copyto!), for every array with Int64-representable dimensions and every tuple of shift amounts of any Integer type no longer than ndims(src).",
    source := "circshift! docstring, base/multidimensional.jl:1246-1299", status := .proven,
    prop := ``CircshiftFormula, thm := some ``circshiftFormula },
  { id := "multidim-circcopy-nonempty", juliaFile := "base/multidimensional.jl",
    juliaFns := ["circcopy!", "_circcopy!", "copyto!(::AbstractArray, ::CartesianIndices, ::AbstractArray, ::CartesianIndices)", "getindex(::CartesianIndices, ::Vararg{Int})", "in(::CartesianIndex, ::CartesianIndices)", "-(::CartesianIndex, ::CartesianIndex)"],
    statement := "circcopy!(dest, src) on nonempty arrays of the same size with Int64-representable axis bounds copies src with each dimension indexed modulo its length: dest[J] == src[K] where K ≡ J (mod size) lies in the axes of src.",
    source := "circcopy! docstring, base/multidimensional.jl:1337-1366", status := .proven,
    prop := ``CirccopyNonempty, thm := some ``circcopyNonempty },
  { id := "multidimensional-cartesian-algebra-and-hash", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex", "flatten", "show(::IO, ::CartesianIndex)", "length(::CartesianIndex)", "length(::Type{<:CartesianIndex})", "getindex(::CartesianIndex, ::Integer)", "firstindex(::CartesianIndex)", "lastindex(::CartesianIndex)", "get(::AbstractArray, ::CartesianIndex, ::Any)", "eltype(::Type{T}) where {T<:CartesianIndex}", "Tuple(::CartesianIndex)", "setindex(::CartesianIndex, ::Any, ::Int)", "==(::CartesianIndex, ::CartesianIndex)", "zero(::CartesianIndex)", "zero(::Type{CartesianIndex{N}})", "oneunit(::CartesianIndex)", "oneunit(::Type{CartesianIndex{N}})", "+(::CartesianIndex)", "*(::Integer, ::CartesianIndex)", "*(::CartesianIndex, ::Integer)", "convert(::Type{T}, ::CartesianIndex{1})", "convert(::Type{T}, ::CartesianIndex)", "hash(::CartesianIndex, ::UInt)", "_ind2sub(::Tuple, ::CartesianIndex)", "iterate(::CartesianIndex)", "range_start_step_length(::CartesianIndex, ::CartesianIndex, ::Integer)", "show(::IO, ::StepRangeLen{<:CartesianIndex})", "in(::CartesianIndex, ::StepRangeLen)"],
    statement := "CartesianIndex constructors convert and pad coordinates to rank N; Tuple flattening concatenates nested tuples; == is structural equality; zero and oneunit have rank N with zero as additive/subtractive identity; scalar multiplication scales coordinates; setindex updates one coordinate; and 1D CartesianIndex hashing is injective whenever the coordinate hash is injective.",
    source := "CartesianIndex algebraic and hash invariants; base/multidimensional.jl:77-192", status := .proven,
    prop := ``CartesianAlgebraAndHash, thm := some ``cartesianAlgebraAndHash },
  { id := "multidimensional-cartesian-indices-and-regions", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndices", "_convert2ind", "show(::IO, ::CartesianIndices)", "_xform_index", "show(::IO, ::MIME\"text/plain\", ::CartesianIndices)", "(:)(::CartesianIndex, ::CartesianIndex)", "(:)(::CartesianIndex, ::CartesianIndex, ::CartesianIndex)", "promote_rule(::Type{CartesianIndices{N,R1}}, ::Type{CartesianIndices{N,R2}})", "convert(::Type{Tuple{}}, ::CartesianIndices{0})", "convert(::Type{NTuple{N,R}}, ::CartesianIndices{N})", "convert(::Type{NTuple{N,AbstractUnitRange{Int}}}, ::CartesianIndices{N})", "convert(::Type{NTuple{N,UnitRange{Int}}}, ::CartesianIndices{N})", "convert(::Type{NTuple{N,UnitRange}}, ::CartesianIndices{N})", "convert(::Type{Tuple{Vararg{AbstractUnitRange{Int}}}}, ::CartesianIndices{N})", "convert(::Type{Tuple{Vararg{AbstractUnitRange}}}, ::CartesianIndices)", "convert(::Type{Tuple{Vararg{UnitRange{Int}}}}, ::CartesianIndices{N})", "convert(::Type{Tuple{Vararg{UnitRange}}}, ::CartesianIndices)", "convert(::Type{CartesianIndices{N,R}}, ::CartesianIndices{N})", "==(::CartesianIndices, ::CartesianIndices)", "axes(::CartesianIndices)", "has_offset_axes(::CartesianIndices)", "getindex(::CartesianIndices{0})", "getindex(::CartesianIndices, ::Vararg{OrdinalRange{Int,Int}})", "getindex(::CartesianIndices, ::CartesianIndices)", "getindex(::CartesianIndices{0}, ::CartesianIndices{0})", "view(::CartesianIndices, ::Vararg{OrdinalRange{Int,Int}})", "view(::CartesianIndices, ::CartesianIndices)", "eachindex(::IndexCartesian, ::AbstractArray)", "size(::CartesianIndices)", "step(::CartesianIndices)", "to_indices(::Any, ::Tuple, ::Tuple{CartesianIndices, Vararg})", "to_indices(::Any, ::Tuple, ::Tuple{CartesianIndices{0}, Vararg})", "in(::CartesianIndex, ::CartesianIndices)", "copy(::CartesianIndices)", "intersect(::CartesianIndices, ::CartesianIndices)", "issubset(::CartesianIndices, ::CartesianIndices)"],
    statement := "CartesianIndices constructors and _convert2ind normalize integer, Bool, and range bounds; colon, range getindex, view, and intersect build elementwise ranges when ranks match and throw ArgumentError when tuple dimensions differ; issubset is reflexive and short-circuits on empty regions; and to_indices splits axes across N-dimensional and 0-dimensional CartesianIndices.",
    source := "CartesianIndices docstrings; base/multidimensional.jl:298-508,644-646", status := .proven,
    prop := ``CartesianIndicesAndRegions, thm := some ``cartesianIndicesAndRegions },
  { id := "multidimensional-cartesian-iteration-and-split", juliaFile := "base/multidimensional.jl",
    juliaFns := ["nextind(::AbstractArray, ::CartesianIndex)", "prevind(::AbstractArray, ::CartesianIndex)", "inc", "iterate(::CartesianIndices{0})", "simd_outer_range", "simd_inner_length", "simd_index", "split", "_split1", "_splitrest", "_reverse", "dec", "iterate(::Reverse{<:CartesianIndices{0}})", "eltype(::Type{PartitionIterator{T}})", "Iterators.IteratorEltype(::Type{<:PartitionIterator{T}})", "iterate(::CartesianPartition)", "splitdim1", "skip_len_I"],
    statement := "Base.split on tuples, CartesianIndex, and CartesianIndices partitions into take N and drop N; 0D CartesianIndices and its Reverse yield () once then stop; inc/dec and nextind/prevind advance and invert coordinates along CartesianIndices; and PartitionIterator and SIMD helpers obey their exact element-type, step, and boundary skip/length formulas.",
    source := "base/multidimensional.jl:159-169,459-715", status := .proven,
    prop := ``CartesianIterationAndSplit, thm := some ``cartesianIterationAndSplit },
  { id := "multidimensional-index-traits-and-queries", juliaFile := "base/multidimensional.jl",
    juliaFns := ["in(::CartesianIndex, ::StepRangeLen)", "isassigned(::CartesianIndices, ::Vararg{Int})", "eachindex(::IndexCartesian, ::AbstractArray, ::AbstractArray...)", "LinearIndices(::CartesianIndices)", "collect(::CartesianIndices)", "index_ndims", "index_dimsum", "index_lengths", "index_shape", "index_sizes", "_check_boolean_axes"],
    statement := "Cartesian StepRangeLen membership handles empty, zero-step, and nonzero-step ranges; CartesianIndices isassigned agrees with in; multi-array eachindex checks axis equality; LinearIndices checks unit steps; collect populates elements in order; index-trait helpers obey their recursive rank/length/shape equations for arbitrary tail callbacks; and _check_boolean_axes checks prefix axis agreement and trailing 1:1 axes.",
    source := "base/multidimensional.jl:193-920", status := .proven,
    prop := ``IndexTraitsAndQueries, thm := some ``indexTraitsAndQueries },
  { id := "multidimensional-logical-and-indexing", juliaFile := "base/multidimensional.jl",
    juliaFns := ["atomic_mem_index", "checkbounds(::Type{Bool}, ::AbstractArray, ::Union{CartesianIndex, AbstractArray{<:CartesianIndex}}...)", "checkbounds_indices", "checkindex(::Type{Bool}, ::Tuple, ::CartesianIndex)", "checkindex(::Type{Bool}, ::Tuple, ::Union{CartesianIndices, StepRangeLen{<:CartesianIndex}})", "getindex(::Array, ::Union{Int, CartesianIndex}, ::Union{Int, CartesianIndex}...)", "setindex!(::Array, ::Any, ::Union{Int, CartesianIndex}, ::Union{Int, CartesianIndex}...)", "checkindex(::Type{Bool}, ::Tuple, ::AbstractArray{<:CartesianIndex})", "LogicalIndex", "size(::LogicalIndex)", "collect(::LogicalIndex)", "show(::IO, ::LogicalIndex)", "print_array(::IO, ::LogicalIndex)", "iterate(::LogicalIndex)", "checkbounds(::Type{Bool}, ::AbstractArray, ::LogicalIndex)", "checkindex(::Type{Bool}, ::AbstractUnitRange, ::LogicalIndex)", "checkindex(::Type{Bool}, ::Tuple, ::LogicalIndex)", "checkbounds(::Type{Bool}, ::AbstractArray, ::AbstractArray{Bool})", "checkbounds(::Type{Bool}, ::AbstractVector, ::AbstractVector{Bool})", "checkindex(::Type{Bool}, ::AbstractUnitRange, ::AbstractVector{Bool})", "checkindex(::Type{Bool}, ::AbstractUnitRange, ::AbstractRange{Bool})", "checkindex(::Type{Bool}, ::Tuple, ::AbstractArray{Bool})", "ensure_indexable", "_drop_zerodim", "to_indices", "_maybe_linear_logical_index", "uncolon", "_prechecked_iterate", "getindex(::Number, ::CartesianIndex{0})", "getindex(::Tuple, ::CartesianIndex{1})", "_getindex", "_maybe_reshape", "__maybe_reshape", "_unsafe_getindex", "_unsafe_getindex!", "throw_checksize_error", "_setindex!", "_generate_unsafe_setindex!_body", "_unsafe_setindex!"],
    statement := "Atomic memory indexing dispatches linear vs subscripted coordinates; Cartesian and boolean-mask checkbounds/checkindex split axis tuples and check endpoints or mask axes; LogicalIndex collects iterator elements and BitArray iteration scans chunks using trailing zeros and low-bit clearing; to_indices and uncolon expand Cartesian, mask, and colon indices; _prechecked_iterate steps unit, linear, Cartesian, and 2D-reshaped cursors; and _getindex/_setindex! check destination sizes and write elements in column-major order.",
    source := "base/multidimensional.jl:735-1077", status := .proven,
    prop := ``LogicalAndMultidimIndexing, thm := some ``logicalAndMultidimIndexing },
  { id := "multidimensional-bitarray-and-slice-ops", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_unsafe_getindex!(::BitArray, ::BitArray, ::AbstractUnitRange{Int})", "_unsafe_getindex!(::BitArray, ::BitArray, ::AbstractUnitRange{Int}, ::Vararg{Union{Int,AbstractUnitRange{Int}}})", "_unsafe_getindex!(::BitArray, ::BitArray, ::Vararg{Union{Int,AbstractVector{Int}}})", "copy_to_bitarray_chunks!", "try_bool_conversion", "unchecked_bool_convert", "setindex!(::BitArray, ::AbstractArray, ::Colon)", "setindex!(::BitArray, ::AbstractArray, ::AbstractUnitRange{Int}, ::Vararg{Union{Int,AbstractUnitRange{Int},Colon}})", "_unsafe_setindex!(::BitArray, ::AbstractArray, ::AbstractUnitRange{Int}, ::Vararg{Union{Int,AbstractUnitRange{Int}}})", "setindex!(::BitArray, ::AbstractArray, ::Union{AbstractArray,Colon}, ::Vararg{Union{Real,AbstractArray,Colon}})", "fill!(::SubArray{Bool,<:Any,BitArray}, ::Any)", "_unsafe_fill_indices!", "isassigned(::BitArray, ::Int, ::Vararg{Int})", "isassigned(::AbstractArray, ::CartesianIndex)", "isassigned(::AbstractArray, ::Union{Integer,CartesianIndex}...)", "isassigned(::AbstractArray, ::Integer...)", "checkdims_perm(::AbstractArray, ::AbstractArray, ::Tuple)", "unique(::AbstractArray; dims)", "_unique_dims", "showarg(::IO, ::Base.Pairs, ::Bool)", "sortslices", "_sortslices!", "getindex(::Ref, ::CartesianIndex{0})", "setindex!(::Ref, ::Any, ::CartesianIndex{0})"],
    statement := "BitArray contiguous, range, and general gather/scatter/fill copy and fill chunks at computed bit offsets while preserving empty targets; copy_to_bitarray_chunks! validates 0/1 source values via try_bool_conversion; BitArray and generic isassigned check per-dimension bounds and suppress bounds/undef errors; _unique_dims deduplicates slices along valid dimensions and copies out-of-range dimensions; and sortslices uses row permutation on 2D matrices with dims=1 and slice broadcast assignment otherwise.",
    source := "base/multidimensional.jl:1374-1993", status := .proven,
    prop := ``BitArrayAndSliceOps, thm := some ``bitArrayAndSliceOps }
]

end JuliaLean.Proofs.base.multidimensional

/-! Method coverage inventory for the pinned Julia source.

Julia line | Lean definition | Property ids or coverage status
--- | --- | ---
77 | `cartesianInner` | multidimensional-cartesian-algebra-and-hash
80 | `cartesianTuple` | multidimensional-cartesian-algebra-and-hash
81 | `cartesianVarargs` | multidimensional-cartesian-algebra-and-hash
82 | `cartesianSizedVarargs` | multidimensional-cartesian-algebra-and-hash
84 | `cartesianPad` | multidimensional-cartesian-algebra-and-hash
85 | `cartesianSizedIntegers` | multidimensional-cartesian-algebra-and-hash
86 | `cartesianDefault` | multidimensional-cartesian-algebra-and-hash
88 | `cartesianIdentity` | multidimensional-cartesian-algebra-and-hash
89 | `cartesianMixed` | multidimensional-cartesian-algebra-and-hash
90 | `flattenEmpty` | multidimensional-cartesian-algebra-and-hash
91 | `flattenSingle` | multidimensional-cartesian-algebra-and-hash
92 | `flattenCons` | multidimensional-cartesian-algebra-and-hash
93 | `cartesianMixedTuple` | multidimensional-cartesian-algebra-and-hash
94 | `showCartesian` | multidimensional-cartesian-algebra-and-hash
101 | `cartesianLength` | multidimensional-cartesian-algebra-and-hash
102 | `cartesianTypeLength` | multidimensional-cartesian-algebra-and-hash
105 | `cartesianGetindex` | multidimensional-cartesian-algebra-and-hash
106 | `cartesianFirstindex` | multidimensional-cartesian-algebra-and-hash
107 | `cartesianLastindex` | multidimensional-cartesian-algebra-and-hash
108 | `arrayGetCartesian` | multidimensional-cartesian-algebra-and-hash
109 | `cartesianEltype` | multidimensional-cartesian-algebra-and-hash
112 | `cartesianToTuple` | multidimensional-cartesian-algebra-and-hash
114 | `cartesianSetindex` | multidimensional-cartesian-algebra-and-hash
117 | `cartesianEq` | multidimensional-cartesian-algebra-and-hash
120 | `cartesianZeroValue` | multidimensional-cartesian-algebra-and-hash
121 | `cartesianZeroType` | multidimensional-cartesian-algebra-and-hash
122 | `cartesianOneValue` | multidimensional-cartesian-algebra-and-hash
123 | `cartesianOneType` | multidimensional-cartesian-algebra-and-hash
126 | `cartesianPos` | multidimensional-cartesian-algebra-and-hash
127 | `cartesianNeg` | multidimensional-cartesian-neg-involutive
129 | `cartesianAdd` | multidimensional-cartesian-add-commutes, multidimensional-cartesian-algebra-and-hash
131 | `cartesianSub` | multidim-circshift-formula, multidim-circcopy-nonempty, multidimensional-cartesian-algebra-and-hash
133 | `cartesianMin` | multidimensional-cartesian-minmax-commute
135 | `cartesianMax` | multidimensional-cartesian-minmax-commute
138 | `cartesianScaleLeft` | multidimensional-cartesian-algebra-and-hash
139 | `cartesianScaleRight` | multidimensional-cartesian-algebra-and-hash
142 | `cartesianIsless` | multidim-cartesian-isless
145 | `cartesianConvertNumber` | multidimensional-cartesian-algebra-and-hash
146 | `cartesianConvertTuple` | multidimensional-cartesian-algebra-and-hash
150 | `cartesianHash` | multidimensional-cartesian-algebra-and-hash
159 | `nextindCartesian` | multidimensional-cartesian-iteration-and-split
165 | `previndCartesian` | multidimensional-cartesian-iteration-and-split
172 | `ind2subCartesian` | multidimensional-cartesian-algebra-and-hash
176 | `cartesianIterateDisabled` | multidimensional-cartesian-algebra-and-hash
180 | `cartesianRangeLengthDisabled` | multidimensional-cartesian-algebra-and-hash
187 | `showCartesianStepRange` | multidimensional-cartesian-algebra-and-hash
192 | `cartesianRangeContainsWrongRank` | multidimensional-cartesian-algebra-and-hash
193 | `cartesianRangeContains` | multidimensional-index-traits-and-queries
298 | `cartesianIndicesEmpty` | multidimensional-cartesian-indices-and-regions
299 | `cartesianIndicesRanges` | multidimensional-cartesian-indices-and-regions
304 | `cartesianIndicesIndex` | multidimensional-cartesian-indices-and-regions
305 | `cartesianIndicesMixed` | multidimensional-cartesian-indices-and-regions
308 | `cartesianIndicesArray` | multidimensional-cartesian-indices-and-regions
310 | `convert2indBool` | multidimensional-cartesian-indices-and-regions
311 | `convert2indInteger` | multidimensional-cartesian-indices-and-regions
312 | `convert2indUnitRange` | multidimensional-cartesian-indices-and-regions
313 | `convert2indOrdinal` | multidimensional-cartesian-indices-and-regions
315 | `showCartesianIndices` | multidimensional-cartesian-indices-and-regions
320 | `xformIndex` | multidimensional-cartesian-indices-and-regions
321 | `xformOneTo` | multidimensional-cartesian-indices-and-regions
322 | `showCartesianIndicesPlain` | multidimensional-cartesian-indices-and-regions
350 | `cartesianColon` | multidimensional-cartesian-indices-and-regions
352 | `cartesianStepColon` | multidimensional-cartesian-indices-and-regions
355 | `cartesianIndicesPromote` | multidimensional-cartesian-indices-and-regions
358 | `cartesianIndicesConvertEmpty` | multidimensional-cartesian-indices-and-regions
360 | `cartesianIndicesConvertRanges` | multidimensional-cartesian-indices-and-regions
363 | `cartesianIndicesConvertAbstractUnit` | multidimensional-cartesian-indices-and-regions
365 | `cartesianIndicesConvertUnitInt` | multidimensional-cartesian-indices-and-regions
367 | `cartesianIndicesConvertUnit` | multidimensional-cartesian-indices-and-regions
369 | `cartesianIndicesConvertVarargAbstractUnitInt` | multidimensional-cartesian-indices-and-regions
371 | `cartesianIndicesConvertVarargAbstractUnit` | multidimensional-cartesian-indices-and-regions
373 | `cartesianIndicesConvertVarargUnitInt` | multidimensional-cartesian-indices-and-regions
375 | `cartesianIndicesConvertVarargUnit` | multidimensional-cartesian-indices-and-regions
378 | `cartesianIndicesConvert` | multidimensional-cartesian-indices-and-regions
382 | `cartesianIndicesEq` | multidim-cartesianindices-empty-eq, multidimensional-cartesian-indices-and-regions
384 | `cartesianIndicesEqWrongRank` | multidim-cartesianindices-empty-eq, multidimensional-cartesian-indices-and-regions
387 | `cartesianIndicesAxes` | multidimensional-cartesian-indices-and-regions
388 | `cartesianIndicesHasOffset` | multidimensional-cartesian-indices-and-regions
389 | `cartesianIndicesIsassigned` | multidimensional-index-traits-and-queries
397 | `cartesianIndicesGetindexZero` | multidimensional-cartesian-indices-and-regions
400 | `cartesianIndicesGetindex` | multidim-circshift-formula, multidim-circcopy-nonempty
413 | `cartesianIndicesGetindexRanges` | multidimensional-cartesian-indices-and-regions
421 | `cartesianIndicesGetindexRegion` | multidimensional-cartesian-indices-and-regions
425 | `cartesianIndicesGetindexZeroRegion` | multidimensional-cartesian-indices-and-regions
428 | `cartesianIndicesViewRanges` | multidimensional-cartesian-indices-and-regions
431 | `cartesianIndicesViewRegion` | multidimensional-cartesian-indices-and-regions
435 | `eachindexCartesian` | multidimensional-cartesian-indices-and-regions
437 | `eachindexCartesianMany` | multidimensional-index-traits-and-queries
445 | `cartesianIterateFirst` | multidim-cartesian-iterate
452 | `cartesianIterateNext` | multidim-cartesian-iterate
459 | `cartesianInc` | multidimensional-cartesian-iteration-and-split
468 | `incEmpty` | multidim-cartesian-iterate
469 | `incSingle` | multidim-cartesian-iterate
475 | `incCons` | multidim-cartesian-iterate
486 | `cartesianIterateZero` | multidimensional-cartesian-iteration-and-split
488 | `cartesianIndicesSize` | multidimensional-cartesian-indices-and-regions
491 | `cartesianIndicesStep` | multidimensional-cartesian-indices-and-regions
493 | `cartesianIndicesFirst` | multidim-cartesian-iterate, multidim-cartesian-reverse-iterate, multidim-circshift-formula, multidim-circcopy-nonempty
494 | `cartesianIndicesLast` | multidim-cartesian-iterate, multidim-cartesian-reverse-iterate, multidim-circshift-formula, multidim-circcopy-nonempty
497 | `toIndicesCartesianRegion` | multidimensional-cartesian-indices-and-regions
502 | `toIndicesCartesianRegionZero` | multidimensional-cartesian-indices-and-regions
505 | `cartesianIndicesContainsWrongRank` | multidimensional-cartesian-indices-and-regions
506 | `cartesianIndicesContains` | multidim-circshift-formula, multidim-circcopy-nonempty, multidimensional-index-traits-and-queries
508 | `cartesianIndicesCopy` | multidimensional-cartesian-indices-and-regions
510 | `simdOuterZero` | multidimensional-cartesian-iteration-and-split
511 | `simdOuter` | multidimensional-cartesian-iteration-and-split
515 | `simdInnerZero` | multidimensional-cartesian-iteration-and-split
516 | `simdInner` | multidimensional-cartesian-iteration-and-split
518 | `simdIndexZero` | multidimensional-cartesian-iteration-and-split
519 | `simdIndex` | multidimensional-cartesian-iteration-and-split
523 | `splitTuple` | multidimensional-cartesian-iteration-and-split
527 | `split1Cons` | multidimensional-cartesian-iteration-and-split
528 | `splitrestCons` | multidimensional-cartesian-iteration-and-split
530 | `split1EmptyEmpty` | multidimensional-cartesian-iteration-and-split
531 | `split1EmptyRef` | multidimensional-cartesian-iteration-and-split
532 | `split1TupleEmpty` | multidimensional-cartesian-iteration-and-split
533 | `splitrestEmptyEmpty` | multidimensional-cartesian-iteration-and-split
534 | `splitrestTupleEmpty` | multidimensional-cartesian-iteration-and-split
535 | `splitrestEmptyRef` | multidimensional-cartesian-iteration-and-split
537 | `splitCartesian` | multidimensional-cartesian-iteration-and-split
541 | `splitCartesianIndices` | multidimensional-cartesian-iteration-and-split
547 | `reverseCartesianAll` | multidim-reverse-dims-check
551 | `reverseCartesianDimension` | multidim-reverse-dims-check
558 | `reverseCartesianDimensions` | multidim-reverse-dims-check
569 | `reverseCartesianOneDimension` | multidim-reverse-dims-check
572 | `reverseIterateFirst` | multidim-cartesian-reverse-iterate
579 | `reverseIterateNext` | multidim-cartesian-reverse-iterate
586 | `cartesianDec` | multidimensional-cartesian-iteration-and-split
592 | `decEmpty` | multidim-cartesian-reverse-iterate
593 | `decSingle` | multidim-cartesian-reverse-iterate
599 | `decCons` | multidim-cartesian-reverse-iterate
610 | `reverseIterateZero` | multidimensional-cartesian-iteration-and-split
612 | `linearIndicesUnit` | multidimensional-index-traits-and-queries
615 | `linearIndices` | multidimensional-index-traits-and-queries
631 | `collectCartesianUnit` | multidimensional-index-traits-and-queries
634 | `collectCartesian` | multidimensional-index-traits-and-queries
644 | `intersectCartesian` | multidimensional-cartesian-indices-and-regions
646 | `subsetCartesian` | multidimensional-cartesian-indices-and-regions
651 | `partitionEltypeLinear` | multidimensional-cartesian-iteration-and-split
652 | `partitionEltypeCartesian` | multidimensional-cartesian-iteration-and-split
653 | `partitionIteratorEltype` | multidimensional-cartesian-iteration-and-split
655 | `partitionEltypeOneTo` | multidimensional-cartesian-iteration-and-split
656 | `partitionEltypeRange` | multidimensional-cartesian-iteration-and-split
657 | `partitionRangeIteratorEltype` | multidimensional-cartesian-iteration-and-split
659 | `partitionIterateFirst` | multidimensional-cartesian-iteration-and-split
664 | `partitionIterateNext` | multidimensional-cartesian-iteration-and-split
670 | `partitionSimdOuter` | multidimensional-cartesian-iteration-and-split
677 | `partitionSplitdim1` | multidimensional-cartesian-iteration-and-split
688 | `partitionSkipLength` | multidimensional-cartesian-iteration-and-split
695 | `partitionSimdOuter2` | multidimensional-cartesian-iteration-and-split
706 | `partitionSkipLength2` | multidimensional-cartesian-iteration-and-split
713 | `partitionSimdInner` | multidimensional-cartesian-iteration-and-split
714 | `partitionSimdIndex` | multidimensional-cartesian-iteration-and-split
735 | `atomicMixed` | multidimensional-logical-and-indexing
739 | `atomicCartesian` | multidimensional-logical-and-indexing
743 | `atomicIntegers` | multidimensional-logical-and-indexing
757 | `checkboundsCartesian` | multidimensional-logical-and-indexing
760 | `checkboundsIndicesCartesian` | multidimensional-logical-and-indexing
764 | `checkindexCartesian` | multidimensional-logical-and-indexing
766 | `checkindexCartesianRange` | multidimensional-logical-and-indexing
772 | `arrayGetMixed` | multidimensional-logical-and-indexing
774 | `arraySetMixed` | multidimensional-logical-and-indexing
779 | `checkboundsCartesianArray` | multidimensional-logical-and-indexing
782 | `checkboundsIndicesCartesianArray` | multidimensional-logical-and-indexing
786 | `checkindexCartesianIndices` | multidimensional-logical-and-indexing
792 | `indexNdimsScalar` | multidimensional-index-traits-and-queries
793 | `indexNdimsCartesian` | multidimensional-index-traits-and-queries
796 | `indexNdimsCartesianArray` | multidimensional-index-traits-and-queries
799 | `indexNdimsEmpty` | multidimensional-index-traits-and-queries
803 | `indexDimsumScalar` | multidimensional-index-traits-and-queries
804 | `indexDimsumColon` | multidimensional-index-traits-and-queries
805 | `indexDimsumMask` | multidimensional-index-traits-and-queries
806 | `indexDimsumArray` | multidimensional-index-traits-and-queries
809 | `indexDimsumEmpty` | multidimensional-index-traits-and-queries
812 | `indexLengthsEmpty` | multidimensional-index-traits-and-queries
813 | `indexLengthsScalar` | multidimensional-index-traits-and-queries
814 | `indexLengthsArray` | multidimensional-index-traits-and-queries
818 | `indexShapeEmpty` | multidimensional-index-traits-and-queries
819 | `indexShapeScalar` | multidimensional-index-traits-and-queries
820 | `indexShapeArray` | multidimensional-index-traits-and-queries
822 | `indexSizesEmpty` | multidimensional-index-traits-and-queries
823 | `indexSizesScalar` | multidimensional-index-traits-and-queries
824 | `indexSizesArray` | multidimensional-index-traits-and-queries
837 | `logicalInner` | multidimensional-logical-and-indexing
839 | `logicalVector` | multidimensional-logical-and-indexing
840 | `logicalArray` | multidimensional-logical-and-indexing
841 | `logicalExplicitInt` | multidimensional-logical-and-indexing
842 | `logicalSize` | multidimensional-logical-and-indexing
843 | `logicalCollect` | multidimensional-logical-and-indexing
844 | `logicalShow` | multidimensional-logical-and-indexing
845 | `logicalPrintArray` | multidimensional-logical-and-indexing
851 | `logicalIterateIntFirst` | multidimensional-logical-and-indexing
855 | `logicalIterateCartesianFirst` | multidimensional-logical-and-indexing
859 | `logicalIterate` | multidimcov-multidimensional-repair-c2, multidimcov-logicalindex-mutable-mask
874 | `logicalBitIntFirst` | multidimensional-logical-and-indexing
879 | `logicalBitCartesianFirst` | multidimensional-logical-and-indexing
885 | `logicalBitIterate` | multidimensional-logical-and-indexing
900 | `checkboundsLogical` | multidimensional-logical-and-indexing
902 | `checkindexLogicalAxis` | multidimensional-logical-and-indexing
903 | `checkindexLogicalTuple` | multidimensional-logical-and-indexing
907 | `checkboundsMask` | multidimensional-logical-and-indexing
910 | `checkboundsVectorMask` | multidimensional-logical-and-indexing
912 | `checkboundsIndicesMask` | multidimensional-logical-and-indexing
916 | `checkindexVectorMask` | multidimensional-logical-and-indexing
917 | `checkindexRangeMask` | multidimensional-logical-and-indexing
918 | `checkindexMaskTuple` | multidimensional-logical-and-indexing
919 | `checkBooleanAxesCons` | multidimensional-index-traits-and-queries
920 | `checkBooleanAxesEmpty` | multidimensional-index-traits-and-queries
922 | `ensureIndexableEmpty` | multidimensional-logical-and-indexing
923 | `ensureIndexableCons` | multidimensional-logical-and-indexing
924 | `ensureIndexableLogical` | multidimensional-logical-and-indexing
928 | `toIndicesMixed` | multidimensional-logical-and-indexing
929 | `dropZeroDim` | multidimensional-logical-and-indexing
932 | `toIndicesCartesian` | multidimensional-logical-and-indexing
937 | `toIndicesCartesianArray` | multidimensional-logical-and-indexing
942 | `toIndicesMask` | multidimensional-logical-and-indexing
947 | `toIndicesSingleMask` | multidimensional-logical-and-indexing
948 | `maybeLinearLogicalDefault` | multidimensional-logical-and-indexing
949 | `maybeLinearLogicalLinear` | multidimensional-logical-and-indexing
952 | `toIndicesColon` | multidimensional-logical-and-indexing
955 | `uncolonEmpty` | multidimensional-logical-and-indexing
956 | `uncolonCons` | multidimensional-logical-and-indexing
964 | `precheckedFirst` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
965 | `precheckedNext` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
967 | `precheckedUnitFirst` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
968 | `precheckedUnitNext` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
972 | `precheckedLinearFirst` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
973 | `precheckedLinearNext` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
977 | `precheckedCartesianFirst` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
978 | `precheckedCartesianNext` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
982 | `precheckedSpecialFirst` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
983 | `precheckedSpecialNext` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
989 | `getindexScalarZero` | multidimensional-logical-and-indexing
990 | `getindexTupleCartesian` | multidimensional-logical-and-indexing
995 | `getindexAbstract` | multidimensional-logical-and-indexing
1000 | `maybeReshapeLinear` | multidimensional-logical-and-indexing
1001 | `maybeReshapeVector` | multidimensional-logical-and-indexing
1002 | `maybeReshapeCartesian` | multidimensional-logical-and-indexing
1003 | `reshapeMatchingRank` | multidimensional-logical-and-indexing
1004 | `reshapeDifferentRank` | multidimensional-logical-and-indexing
1006 | `unsafeGetindex` | multidimensional-logical-and-indexing
1015 | `generateUnsafeGetindexBody` | multidimcov-multidimensional-repair-d1
1030 | `unsafeGetindexBang` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
1035 | `unsafeGetindexBangOne` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
1039 | `unsafeGetindexBangTwo` | multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing
1043 | `throwChecksizeError` | multidimensional-logical-and-indexing
1046 | `setindexAbstract` | multidimensional-logical-and-indexing
1053 | `generateUnsafeSetindexBody` | multidimensional-logical-and-indexing
1069 | `unsafeSetindexBang` | multidimensional-logical-and-indexing
1073 | `unsafeSetindexBangOne` | multidimensional-logical-and-indexing
1077 | `unsafeSetindexBangTwo` | multidimensional-logical-and-indexing
1081 | `diffVector` | arrayops-diff
1113 | `diffArray` | arrayops-diff, multidim-diff-size
1123 | `diffRange` | arrayops-diff
1130 | `mightaliasSubarray` | broadcastviews-overlap-conservative, broadcastviews-cartesian-alias
1153 | `parentsMatchAbstract` | broadcastviews-overlap-conservative
1154 | `parentsMatchDense` | broadcastviews-overlap-conservative
1155 | `parentsMatchStrided` | broadcastviews-overlap-conservative
1158 | `indicesOverlapEmpty` | broadcastviews-overlap-conservative
1159 | `indicesOverlapLeftEmpty` | broadcastviews-overlap-conservative
1160 | `indicesOverlapRightEmpty` | broadcastviews-overlap-conservative
1162 | `indicesOverlapRanges` | broadcastviews-overlap-conservative
1166 | `indicesOverlapUnitRanges` | broadcastviews-overlap-conservative
1170 | `indicesOverlapScalars` | broadcastviews-overlap-conservative
1172 | `indicesOverlapScalarArray` | broadcastviews-overlap-conservative, broadcastviews-cartesian-alias
1174 | `indicesOverlapArrayScalar` | broadcastviews-overlap-conservative
1177 | `indicesOverlapArrays` | broadcastviews-overlap-conservative
1188 | `indicesOverlapFallback` | broadcastviews-overlap-conservative
1190 | `copytoCartesian` | multidim-copyto-empty-size, multidim-circshift-formula, multidim-circcopy-nonempty
1246 | `circshiftEmpty` | multidim-circshift-formula
1257 | `circshift` | multidim-circshift-formula
1265 | `circshiftConvert` | multidim-circshift-formula
1284 | `circshiftCons` | multidim-circshift-formula
1297 | `circshiftBase` | multidim-circshift-formula
1337 | `circcopy` | multidim-circcopy-empty, multidim-circcopy-nonempty
1349 | `circcopyCons` | multidim-circcopy-empty, multidim-circcopy-nonempty
1364 | `circcopyBase` | multidim-circcopy-empty, multidim-circcopy-nonempty
1374 | `bitGetindexContiguous` | multidimensional-bitarray-and-slice-ops
1380 | `bitGetindexRanges` | multidimensional-bitarray-and-slice-ops
1419 | `bitGetindexGeneral` | multidimensional-bitarray-and-slice-ops
1438 | `copyToBitarrayChunks` | multidimensional-bitarray-and-slice-ops
1455 | `tryBoolConversion` | multidimensional-bitarray-and-slice-ops
1457 | `uncheckedBoolConvert` | multidimensional-bitarray-and-slice-ops
1459 | `copyToBitarrayChunksReal` | multidimensional-bitarray-and-slice-ops
1516 | `bitSetindexContiguous` | multidimensional-bitarray-and-slice-ops
1527 | `bitSetindexRanges` | multidimensional-bitarray-and-slice-ops
1533 | `bitUnsafeSetindexRanges` | multidimensional-bitarray-and-slice-ops
1568 | `bitSetindexAbstract` | multidimensional-bitarray-and-slice-ops
1574 | `bitFillContiguous` | multidimensional-bitarray-and-slice-ops
1583 | `bitFillRanges` | multidimensional-bitarray-and-slice-ops
1586 | `bitUnsafeFillIndices` | multidimensional-bitarray-and-slice-ops
1621 | `bitIsassigned` | multidimensional-bitarray-and-slice-ops
1637 | `isassignedCartesian` | multidimensional-bitarray-and-slice-ops
1638 | `isassignedMixed` | multidimensional-bitarray-and-slice-ops
1641 | `isassignedIntegers` | multidimensional-bitarray-and-slice-ops
1669 | `permutedims` | multidimcov-permutedims-offset-view
1678 | `checkdimsPermArrays` | multidimcov-permutedims-offset-view, multidimensional-bitarray-and-slice-ops
1679 | `checkdimsPerm` | multidimcov-permutedims-offset-view
1689 | `permutedimsBang` | multidimcov-permutedims-offset-view
1723 | `prehashedHash` | ranges-hash-short-equal-consistency
1764 | `unique` | multidimensional-bitarray-and-slice-ops
1766 | `uniqueDimsColon` | multidimensional-bitarray-and-slice-ops
1768 | `uniqueDims` | multidimensional-bitarray-and-slice-ops
1839 | `showargPairsInteger` | multidimensional-bitarray-and-slice-ops
1842 | `showargPairsCartesian` | multidimensional-bitarray-and-slice-ops
1846 | `showargPairsVector` | multidimensional-bitarray-and-slice-ops
1969 | `sortslices` | multidimensional-bitarray-and-slice-ops
1981 | `sortslicesBang` | multidimensional-bitarray-and-slice-ops
1992 | `refGetindexZero` | multidimensional-bitarray-and-slice-ops
1993 | `refSetindexZero` | multidimensional-bitarray-and-slice-ops
1997 | `hashFib` | ranges-hash-short-equal-consistency
2077 | `unionSplitCons` | ranges-hash-short-equal-consistency
2084 | `unionSplitEmpty` | ranges-hash-short-equal-consistency
2086 | `hashShaped` | ranges-hash-short-equal-consistency
2123 | `hashArray` | ranges-hash-short-equal-consistency
-/

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels1Group5 : List Entry := [
{ id := "multidimensional-integer-constructors", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex{N}(::NTuple{N,Integer})", "CartesianIndex(::NTuple{N,Integer})", "CartesianIndex(::Integer...)", "CartesianIndex{N}(::Vararg{Integer,N})"],
    statement := "Represented integer tuple and vararg constructors preserve every mathematical coordinate, or throw InexactError exactly when an Int64 coordinate cannot be represented.",
    source := "base/multidimensional.jl:75-82; doc/src/manual/arrays.md:802-820", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.IntegerConstructorsCorrect, thm := some ``multidimA_integerConstructors,
    notes := "All Bool and BitInteger values plus the existing BigInt-value boundary; custom Integer dispatch remains unmodelled. Tuple arity is machine-constructible." },
  { id := "multidimensional-padded-constructors", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex{N}(::Tuple)", "CartesianIndex{N}(::Integer...)"],
    statement := "For a constructible nonnegative Int64 rank and represented integer tuple, padding preserves supplied coordinates and fills missing coordinates with 1; overlong tuples throw ArgumentError before conversion, and unrepresentable fields throw InexactError.",
    source := "base/multidimensional.jl:83-85; base/ntuple.jl:74-85", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.PaddedConstructorsCorrect, thm := some ``paddedConstructorsCorrect_proven,
    notes := "The arbitrary non-Integer Tuple dispatch of source line 84 remains outside this concrete integer specialization." },
  { id := "multidimensional-default-constructor", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex{N}()"],
    statement := "The no-coordinate CartesianIndex constructor returns the requested nonnegative rank with every coordinate equal to 1.",
    source := "base/multidimensional.jl:84-86", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.DefaultConstructorCorrect, thm := some ``defaultConstructorCorrect_proven },
  { id := "multidimensional-mixed-constructors", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndex(::Union{Integer,CartesianIndex}...)", "CartesianIndex(::Tuple{Vararg{Union{Integer,CartesianIndex}}})"],
    statement := "Mixed construction concatenates each scalar or CartesianIndex argument's mathematical coordinates in order, preserving empty nested indices, and reports InexactError for an unrepresentable stored field.",
    source := "base/multidimensional.jl:89-93; doc/src/manual/arrays.md:802-820", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.MixedConstructorsCorrect, thm := some ``mixedConstructorsCorrect_proven,
    notes := "Represented built-in Integer family; input and flattened tuple arities fit the existing Julia tuple representation." },
  { id := "multidimensional-coordinate-access", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex(::CartesianIndex,::Integer)"],
    statement := "Coordinate lookup returns exactly the requested component; an unrepresentable Int64 subscript throws InexactError before any bounds check, and a representable out-of-bounds subscript throws BoundsError.",
    source := "base/multidimensional.jl:105; base/tuple.jl:33-34", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CoordinatesCorrect, thm := some `JuliaLean.Proofs.base.multidimensional.coordinatesCorrect_proven },
  { id := "multidimensional-coordinate-index-bounds", juliaFile := "base/multidimensional.jl",
    juliaFns := ["firstindex(::CartesianIndex)", "lastindex(::CartesianIndex)"],
    statement := "The CartesianIndex component positions run from 1 through its rank and coincide exactly with successful coordinate lookups, including the empty rank-zero interval.",
    source := "base/multidimensional.jl:105-107; base/tuple.jl:29-34", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CoordinateIndexBoundsCorrect, thm := some `JuliaLean.Proofs.base.multidimensional.coordinateIndexBoundsCorrect_proven },
  { id := "multidimensional-replacement-bounds", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.setindex(::CartesianIndex,replacement,j)"],
    statement := "An invalid replacement position throws BoundsError before converting or flattening its replacement, even when the position or replacement scalar exceeds Int64 range.",
    source := "base/multidimensional.jl:114; base/tuple.jl:56-65", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ReplacementBoundsCorrect, thm := some ``multidimA_replacementBounds },
  { id := "multidimensional-replacement-coordinates", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.setindex(::CartesianIndex,replacement,j)"],
    statement := "At a valid position, replacement splices the replacement's coordinate sequence into the original coordinates, preserving all surrounding components; unrepresentable scalar values throw InexactError.",
    source := "base/multidimensional.jl:89-93,114; base/tuple.jl:44-65", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ReplacementCoordinatesCorrect, thm := some ``replacementCoordinatesCorrect_proven,
    notes := "Replacement is a represented integer or CartesianIndex; the flattened tuple must have constructible arity. Arbitrary non-integer object dispatch remains unmodelled." },
  { id := "multidimensional-coordinate-identities", juliaFile := "base/multidimensional.jl",
    juliaFns := ["zero(::CartesianIndex{N})", "oneunit(::CartesianIndex{N})"],
    statement := "zero and oneunit preserve rank and fill every coordinate with 0 and 1 respectively, including rank zero.",
    source := "base/multidimensional.jl:120-123", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CoordinateIdentitiesCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CoordinateIdentitiesCorrect_proven },
  { id := "multidimensional-colexicographic-order", juliaFile := "base/multidimensional.jl",
    juliaFns := ["isless(::CartesianIndex{N},::CartesianIndex{N})"],
    statement := "The largest differing coordinate determines CartesianIndex order; every larger coordinate must agree, and no differing coordinate means neither index is less.",
    source := "base/multidimensional.jl:141-142", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ColexicographicOrderCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic1.colexicographicOrderCorrect_proven },
  { id := "multidimensional-cartesian-iteration-error", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::CartesianIndex)"],
    statement := "Iterating a CartesianIndex raises ErrorException for every constructible rank and coordinate value.",
    source := "base/multidimensional.jl:37-39,174-177", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CartesianIterationRejected, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CartesianIterationRejected_proven },
  { id := "multidimensional-hash-seed-injective", juliaFile := "base/multidimensional.jl",
    juliaFns := ["hash(::CartesianIndex,::UInt)"],
    statement := "For fixed CartesianIndex coordinates, the UInt64-seeded hash is injective as a function of the seed; distinct seeds cannot produce the same output.",
    source := "base/multidimensional.jl:149-156; base/hashing.jl:53-76 (structural invariant)", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.HashSeedInjective,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic1.hashSeedInjective_proven,
    notes := "A structural permutation invariant, not an assertion that distinct CartesianIndex values have distinct hashes." },
{ id := "multidimensional-bitinteger-scaling", juliaFile := "base/multidimensional.jl",
    juliaFns := ["*(::Integer,::CartesianIndex{N})", "*(::CartesianIndex,::Integer)"],
    statement := "For every BitInteger scalar type, CartesianIndex scaling on either side preserves rank and uses multiplication modulo the promoted integer width, then throws InexactError exactly when a promoted product cannot be represented as an Int64 coordinate.",
    source := "base/multidimensional.jl:138-139; base/int.jl:809-822,1092-1100; doc/src/manual/integers-and-floating-point-numbers.md:231-249", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.BitIntegerScalingCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.bitIntegerScalingCorrect_proven,
    notes := "All ten BitInteger types, including UInt64 promotion of negative coordinates and Int128 products outside Int64. Bool scaling has a separate proof; BigInt and user-defined Integer multiplication remain outside this model." },
{ id := "multidimensional-boolean-scaling", juliaFile := "base/multidimensional.jl",
  juliaFns := ["*(::Integer,::CartesianIndex{N})", "*(::CartesianIndex,::Integer)"],
  statement := "Bool scaling on either side preserves the original CartesianIndex at true and gives zero at every coordinate at false, retaining rank for every machine-sized coordinate tuple.",
  source := "base/multidimensional.jl:138-139; base/promotion.jl:455; base/bool.jl:6; base/boot.jl:1114",
  status := .proven, prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.BooleanScalingCorrect,
  thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.booleanScalingCorrect_proven,
  notes := "Bool specialization. BigInt multiplication and arbitrary Integer methods remain unclosed; no numerical-value bound is imposed." },
{ id := "multidimensional-cartesian-numeric-conversions",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["convert(::Type{T},::CartesianIndex{1}) where T<:Number"],
    statement := "For any Int64 coordinate, conversion of a rank-one CartesianIndex to any BitInteger preserves its exact value or raises InexactError exactly when unrepresentable; Bool conversion succeeds only for 0 and 1 and returns the corresponding value.",
    source := "base/multidimensional.jl:145; base/number.jl:6-7; base/bool.jl:170; doc/src/manual/conversion-and-promotion.md:52-89",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CartesianNumericConversionsCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.cartesianNumericConversionsCorrect_proven,
    notes := "All ten BitInteger targets and Bool closed with existing concrete primitives. Float, BigInt, rational/complex, abstract Number, and custom numeric conversion dispatch remain unclosed; the generic inventory row is partial/blocked." },
  { id := "multidimensional-cartesian-tuple-conversions",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["convert(::Type{T},::CartesianIndex) where T<:Tuple"],
    statement := "Conversion to Tuple or a fixed tuple of Any, Bool and BitInteger fields preserves ordered coordinate values and exact requested result types; an incompatible target arity raises MethodError before scalar conversions, and otherwise an unrepresentable field raises InexactError.",
    source := "base/multidimensional.jl:146; base/essentials.jl:650-667",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CartesianTupleConversionsCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.cartesianTupleConversionsCorrect_proven,
    notes := "Concrete supported type metadata only, including fixed homogeneous NTuples and heterogeneous tuples. Generic Vararg/UnionAll/union/bottom/custom target reflection and conversion remain blocked. No fake default field getter or arbitrary callback is used." },
  { id := "multidimensional-cartesian-concrete-eltype",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["eltype(::Type{T}) where T<:CartesianIndex"],
    statement := "For every constructible fully concrete CartesianIndex rank, eltype is Bottom exactly when every value has no coordinates, and is Int64 exactly when every Int64 value can occur as a coordinate of an index of that rank.",
    source := "base/multidimensional.jl:75-78,109; base/tuple.jl:279-290",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ConcreteCartesianEltypeCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ConcreteCartesianEltypeCorrect_proven,
    notes := "Known nonnegative Int64-sized type ranks only; unparameterized/UnionAll or invalid-rank type reflection remains unclosed. Rank zero preserves Union{} distinctly from Int64." },
{ id := "multidimensional-region-from-index", juliaFile := "base/multidimensional.jl",
    juliaFns := ["CartesianIndices(::CartesianIndex)"],
    statement := "A CartesianIndex size tuple creates one-based unit ranges with each negative size clipped to zero, preserves rank, and includes the rank-zero rectangle without any product-size bound.",
    source := "base/multidimensional.jl:213-249,304-311", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionFromIndexCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.regionFromIndexCorrect_proven },
  { id := "multidimensional-colon-region", juliaFile := "base/multidimensional.jl",
    juliaFns := [":(::CartesianIndex{N},::CartesianIndex{N})"],
    statement := "CartesianIndex colon constructs the full rectangular product of inclusive coordinate intervals, preserving UnitRange types, exact normalized endpoints, empty axes, rank zero, and all Int64 endpoint values.",
    source := "base/multidimensional.jl:324-351; base/range.jl:428-441", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ColonRegionCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic3.colonRegionCorrect_proven },
  { id := "multidimensional-stepped-colon-region", juliaFile := "base/multidimensional.jl",
    juliaFns := [":(::CartesianIndex{N},::CartesianIndex{N},::CartesianIndex{N})"],
    statement := "CartesianIndex stepped colon rejects any zero stride with ArgumentError; otherwise it creates the exact directed per-coordinate progressions with StepRange type, including empty and singleton axes and extreme Int64 strides.",
    source := "base/multidimensional.jl:324-353; base/range.jl:344-398", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.SteppedColonRegionCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic3.steppedColonRegionCorrect_proven },
  { id := "multidimensional-region-membership", juliaFile := "base/multidimensional.jl",
    juliaFns := ["in(::CartesianIndex,::CartesianIndices)", "in(::CartesianIndex{N},::CartesianIndices{N})"],
    statement := "For every represented constructible built-in rectangle, membership is equivalent to having a mathematical mixed-radix position; wrong ranks are false, an empty axis makes the rectangle empty, and rank zero has one empty index.",
    source := "base/multidimensional.jl:216-225,505-506", status := .proven,
    prop := ``Models1Group5.RegionMembershipCorrect, thm := some ``Models1Group5.regionMembershipCorrect_proven,
    notes := "Tagged OneTo/UnitRange/StepRange Int64 domain; custom and nonstandard-indexed ranges remain unmodelled." },
  { id := "multidimensional-stored-iteration-first", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::CartesianIndices)"],
    statement := "The generic CI-state CartesianIndices iterator starts at mathematical position zero, or returns nothing for an empty rectangle.",
    source := "base/multidimensional.jl:216-225,445-451", status := .proven,
    prop := ``Models1Group5.StoredIterationFirstCorrect, thm := some ``Models1Group5.storedIterationFirstCorrect_proven,
    notes := "Built-in range closure of the generic method; actual 0D dispatch uses the separate Bool-state method at line486." },
  { id := "multidimensional-stored-iteration-next", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::CartesianIndices,::CartesianIndex)"],
    statement := "Every valid generic CartesianIndices state advances by one mathematical column-major position and terminates immediately after the final point, without a cardinality bound.",
    source := "base/multidimensional.jl:216-225,452-483", status := .proven,
    prop := ``Models1Group5.StoredIterationNextCorrect, thm := some ``Models1Group5.storedIterationNextCorrect_proven },
  { id := "multidimensional-stored-reverse-first", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::Reverse{<:CartesianIndices})"],
    statement := "The generic reverse iterator begins at the final mathematical column-major point, or returns nothing for an empty rectangle.",
    source := "base/multidimensional.jl:572-578", status := .proven,
    prop := ``Models1Group5.StoredReverseFirstCorrect, thm := some ``Models1Group5.storedReverseFirstCorrect_proven,
    notes := "Built-in range closure; actual 0D reverse dispatch uses the separate Bool-state method at line610." },
  { id := "multidimensional-stored-reverse-next", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::Reverse{<:CartesianIndices},state)"],
    statement := "Every valid generic reverse state advances to the immediately preceding mathematical column-major point and terminates at position zero.",
    source := "base/multidimensional.jl:579-607", status := .proven,
    prop := ``Models1Group5.StoredReverseNextCorrect, thm := some ``Models1Group5.storedReverseNextCorrect_proven },
  { id := "multidimensional-region-size", juliaFile := "base/multidimensional.jl",
    juliaFns := ["size(::CartesianIndices)"],
    statement := "CartesianIndices size preserves rank and reports each component's signed machine count, including modulo-2^64 cardinality overflow and negative stored stops of unchecked OneTo axes.",
    source := "base/multidimensional.jl:488; base/range.jl:794-830", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionSizeCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.regionSizeCorrect_proven },
  { id := "multidimensional-region-endpoint-geometry", juliaFile := "base/multidimensional.jl",
    juliaFns := ["first(::CartesianIndices)", "last(::CartesianIndices)", "step(::CartesianIndices)"],
    statement := "First, last, and step preserve rank; for a nonempty rectangle the endpoint indices are its first and final mathematical points, and every nonempty axis satisfies last−first=(cardinality−1)×step with nonzero stride.",
    source := "base/multidimensional.jl:216-225,491-494", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionEndpointGeometry,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.regionEndpointGeometry_proven,
    notes := "All constructible built-in ranges quantified, with no machine-cardinality restriction; custom and offset-indexed range subtypes remain a separate boundary." },
{ id := "multidimensional-cartesian-line-membership",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["in(::CartesianIndex{N},::AbstractRange{CartesianIndex{N}})"],
    statement := "For every constructible same-rank StepRangeLen{CartesianIndex{N},CartesianIndex{N},CartesianIndex{N},Int64}, membership returns a Bool agreeing with existence of an index from 1 through its stored length whose mathematical modular coordinate sequence equals the query, including empty ranges, rank zero, non-default reference offsets, and all machine overflow cases.",
    source := "base/multidimensional.jl:193-208; base/range.jl:527-544,986-989; base/operators.jl:1503-1512; doc/src/manual/integers-and-floating-point-numbers.md:231-249",
    status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.lineMembershipSpec,
    thm := some `JuliaLean.Derived.Topic11.Group13.MultidimensionalCartesianLineMembership_refuted,
    rprop := some ``RegistryRTierHelpers.LineMembershipSpecReasonable,
    rweaken := some ``RegistryRTierHelpers.lineMembershipSpecReasonable_weaken,
    rstatus := .proven,
    rthm := some ``RegistryRTierHelpers.lineMembershipSpecReasonable_proven,
    issue := "Related #59032 and #43336; no exact match in the focused CartesianIndex membership/overflow searches recorded on 2026-11-06. See bugs/multidimensional-cartesian-line-membership.yaml.",
    notes := "A two-element built-in CartesianIndex StepRangeLen rejects its first element after coordinate overflow. Reproduced on release and nightly; see bugs/multidimensional-cartesian-line-membership.yaml." },
{ id := "multidimensional-cartesian-promotion-builtins",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["promote_rule(::Type{CartesianIndices{N,R1}},::Type{CartesianIndices{N,R2}})"],
    statement := "For equal-rank CartesianIndices type arguments whose fixed field tuples use built-in Int64 OneTo, UnitRange or StepRange types, promotion succeeds exactly for nonempty homogeneous tuples. The resulting CartesianIndices preserves rank and Int64 field parameters and uses the least container family capable of representing both inputs; empty or heterogeneous tuples raise indices_promote_type MethodError with both original type arguments.",
    source := "base/multidimensional.jl:355-356; base/indices.jl:492-495; base/range.jl:1330-1371; base/promotion.jl:331-366; doc/src/manual/conversion-and-promotion.md:287-330",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CartesianPromotionCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic3.cartesianPromotionCorrect_proven,
    notes := "Usable closed built-in type-metadata specialization. The selected source355 method requires equal N; no outer unequal-rank dispatch claim. Custom range types, abstract/UnionAll tuple fields, other scalar parameter types and tuple type construction beyond the constructible arity domain remain unclosed. The generic method is modelled only in part." },
{ id := "multidimensional-region-conversion-geometry", juliaFile := "base/multidimensional.jl",
  juliaFns := ["convert(::Type{NTuple{N,RT}},::CartesianIndices{N})", "convert(::Type{NTuple{N,AbstractUnitRange}},::CartesianIndices{N})", "convert(::Type{NTuple{N,UnitRange{Int}}},::CartesianIndices{N})", "convert(::Type{NTuple{N,UnitRange}},::CartesianIndices{N})", "convert(::Type{Tuple{Vararg{AbstractUnitRange{Int}}}},::CartesianIndices{N})", "convert(::Type{Tuple{Vararg{AbstractUnitRange}}},::CartesianIndices)", "convert(::Type{Tuple{Vararg{UnitRange{Int}}}},::CartesianIndices{N})", "convert(::Type{Tuple{Vararg{UnitRange}}},::CartesianIndices)"],
  statement := "Built-in Int64 range tuple conversions preserve each mathematical axis sequence and requested subtype tags, or throw MethodError exactly for a StepRange input converted to an AbstractUnitRange or UnitRange target.",
  source := "base/multidimensional.jl:359-375; base/range.jl:288,1338-1373", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.RegionConversionsPreserveCoordinates,
  thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic4.regionConversionsPreserveCoordinates_proven, notes := "Usable concrete closure for OneTo, UnitRange, and StepRange with Int64 fields. Arbitrary custom OrdinalRange conversion remains blocked. No bound is imposed on mathematical cardinalities or machine lengths." },
{ id := "multidimensional-concrete-region-conversion-geometry", juliaFile := "base/multidimensional.jl",
  juliaFns := ["convert(::Type{CartesianIndices{N,R}},::CartesianIndices{N})"],
  statement := "Conversion to either closed concrete homogeneous tuple type preserves every mathematical axis sequence and the concrete range tag; conversion to UnitRange rejects StepRange input tags.",
  source := "base/multidimensional.jl:378-379", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.ConcreteRegionConversionPreservesCoordinates,
  thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic4.concreteRegionConversionPreservesCoordinates_proven, notes := "Partial target-type closure: R=NTuple{N,UnitRange{Int64}} or NTuple{N,StepRange{Int64,Int64}}. Arbitrary target tuples, abstract tuple type identity, and the potentially failing final type assertion remain blocked." },
{ id := "multidimensional-region-equality-geometry", juliaFile := "base/multidimensional.jl",
  juliaFns := ["==(::CartesianIndices{N},::CartesianIndices{N})"],
  statement := "Built-in equal-rank region equality is total, reflexive and symmetric; true equality implies per-axis mathematical sequence equality, and sequence equality also suffices when all axes are nonempty.",
  source := "base/multidimensional.jl:382-383; base/range.jl:1151-1177", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.RegionEqualityGeometry,
  thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionEqualityGeometry_proven, notes := "Empty unchecked OneTo values retain their stop-comparison behavior, so the statement does not impose an incorrect extensional equivalence on every empty representation. Custom range equality remains unclosed." },
{ id := "multidimensional-region-offset-axes", juliaFile := "base/multidimensional.jl",
  juliaFns := ["has_offset_axes(::CartesianIndices)"],
  statement := "A region whose fields are represented built-in Int64 OneTo, UnitRange or StepRange values has no offset axes, including empty ranges and unchecked negative OneTo stops.",
  source := "base/multidimensional.jl:388; base/abstractarray.jl:102-103; base/range.jl:744-747", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.BuiltInRegionOffsetAxes,
  thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionOffsetAxes_proven, notes := "Complete on the concrete tagged boundary. Custom OrdinalRange and offset-axis dispatch remain blocked; no caller-supplied semantics or correctness law is assumed." },
{ id := "multidimensional-region-range-constructor", juliaFile := "base/multidimensional.jl",
  juliaFns := ["CartesianIndices(::NTuple{N,OrdinalRange{<:Integer,<:Integer}})"],
  statement := "Construction from represented built-in Int64 range fields preserves every mathematical axis sequence, tuple rank, and range-family tag, including empty axes and unrestricted lazy cardinalities.",
  source := "base/multidimensional.jl:213-249,299-302", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionRangeConstructorCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionRangeConstructor_proven,
  notes := "Concrete tagged built-in closure; arbitrary Integer element types and custom range conversions remain blocked." },
{ id := "multidimensional-region-mixed-constructor", juliaFile := "base/multidimensional.jl",
  juliaFns := ["CartesianIndices(::NTuple{N,Union{<:Integer,OrdinalRange{<:Integer}}})"],
  statement := "Mixed represented integer/range construction preserves each axis sequence and required range family; integer sizes clip at zero before Int64 conversion, and InexactError occurs exactly for an out-of-range positive clipped dimension.",
  source := "base/multidimensional.jl:299-313", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionMixedConstructorCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionMixedConstructor_proven,
  notes := "Full represented Bool/BitInteger/BigInt-value and tagged Int64-range domain. Arbitrary custom Integer/range dispatch remains blocked." },
{ id := "multidimensional-next-from-axes", juliaFile := "base/multidimensional.jl",
  juliaFns := ["nextind(::AbstractArray{<:Any,N},::CartesianIndex{N})"],
  statement := "From concrete built-in array axes, nextind obeys complete earliest-pivot carry geometry with modulo-2^64 coordinate movement, including empty ranges, extreme values and explicit out-of-bounds input indices.",
  source := "base/multidimensional.jl:159-164,459-483", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.NextFromAxesCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5NextFromAxes_proven,
  notes := "Downstream closure only; AbstractArray axes dispatch remains an explicit runtime boundary. No valid-state or no-overflow premise." },
{ id := "multidimensional-previous-from-axes", juliaFile := "base/multidimensional.jl",
  juliaFns := ["prevind(::AbstractArray{<:Any,N},::CartesianIndex{N})"],
  statement := "From concrete built-in array axes, prevind obeys complete earliest-pivot borrow geometry with modulo-2^64 coordinate movement, including empty ranges, extreme values and explicit out-of-bounds input indices.",
  source := "base/multidimensional.jl:165-170,586-607", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.PreviousFromAxesCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5PreviousFromAxes_proven,
  notes := "Downstream closure only; AbstractArray axes dispatch remains an explicit runtime boundary. No valid-state or no-overflow premise." },
{ id := "multidimensional-region-axes", juliaFile := "base/multidimensional.jl",
    juliaFns := ["axes(::CartesianIndices)"],
    statement := "Built-in CartesianIndices axes preserve rank and contain OneTo of each signed machine component length, retaining negative unchecked endpoints caused by length overflow and preserving their first/last/step observations.",
    source := "base/multidimensional.jl:387; base/abstractarray.jl:100-103,140-141", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionAxesCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.regionAxesCorrect_proven,
    notes := "Custom and nonstandard-indexed range axes remain outside the tagged built-in closure." },
  { id := "multidimensional-region-isassigned", juliaFile := "base/multidimensional.jl",
    juliaFns := ["isassigned(::CartesianIndices{N},::Vararg{Int,N})"],
    statement := "isassigned is true exactly when every Int64 coordinate belongs to the corresponding signed one-based component axis, including empty axes, rank zero and wrapped machine lengths.",
    source := "base/multidimensional.jl:389-394; base/range.jl:946-950", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionAssignedCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionIsassigned_proven },
  { id := "multidimensional-region-scalar-machine-geometry", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex(::CartesianIndices{N},::Vararg{Int,N})"],
    statement := "Scalar CartesianIndices getindex rejects failing machine axis addresses with BoundsError; otherwise each returned coordinate is congruent modulo 2^64 to its stored affine range position, after eager whole-tuple bounds checking.",
    source := "base/multidimensional.jl:397-408; base/abstractarray.jl:682-693,753; base/range.jl:968-985", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionScalarAccessMachineGeometry, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionScalarMachineGeometry_proven,
    notes := "Independent modular arithmetic specification over all constructible built-in ranges, without a cardinality bound." },
  { id := "multidimensional-region-scalar-declared-axes", juliaFile := "base/multidimensional.jl",
    juliaFns := ["axes(::CartesianIndices)", "getindex(::CartesianIndices{N},::Vararg{Int,N})"],
    statement := "Scalar getindex succeeds exactly at the valid signed indices advertised by CartesianIndices axes and otherwise throws BoundsError.",
    source := "doc/src/manual/interfaces.md:231; base/multidimensional.jl:387,397-408", status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionScalarAccessRespectsDeclaredAxes, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9Candidates.Models1G5RegionScalarDeclaredAxes_refuted,
    rprop := some ``RegistryRTierHelpers.RegionScalarAccessRespectsDeclaredAxesReasonable,
    rweaken := some ``RegistryRTierHelpers.regionScalarAccessRespectsDeclaredAxesReasonable_weaken,
    rstatus := .proven,
    rthm := some ``RegistryRTierHelpers.regionScalarAccessRespectsDeclaredAxesReasonable_proven,
    issue := "No duplicate found. Paced gh issue and PR searches: CartesianIndices length overflow. Details: bugs/multidim-cartesianindices-length-overflow.yaml.",
    notes := "A publicly derived negative OneTo accepts index 1 outside its declared axis. Reproduced on release 45b6d15e34b and pinned master f755f49; see bugs/multidim-cartesianindices-length-overflow.yaml." },
{ id := "multidimensional-region-slicing", juliaFile := "base/multidimensional.jl",
  juliaFns := ["getindex(::CartesianIndices{N,R},::Vararg{Union{OrdinalRange,Colon},N})"],
  statement := "Built-in Int64 range/Colon slicing composes mathematical coordinate sequences and preserves the required range tags; BoundsError reflects invalid machine endpoint addresses, OverflowError an unrepresentable empty endpoint, and ArgumentError a stride product that wraps to zero.",
  source := "base/multidimensional.jl:409-420; base/range.jl:1000-1074", status := .refuted,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionSlicingCorrect, thm := some `JuliaLean.Derived.Topic11.Group13.MultidimensionalRegionSlicing_refuted,
  rprop := some ``RegistryRTierHelpers.RegionSlicingCorrectReasonable,
  rweaken := some ``RegistryRTierHelpers.regionSlicingCorrectReasonable_weaken,
  rstatus := .proven,
  rthm := some ``RegistryRTierHelpers.regionSlicingCorrectReasonable_proven,
  issue := "Related PR #37829; no exact match in the CartesianIndices view and StepRange view overflow searches recorded on 2026-11-06. See bugs/multidim-cartesianindices-view-step-overflow.yaml.",
  notes := "Composed Int64 stride overflow loses both selected coordinates. Reproduced on release and nightly; see bugs/multidim-cartesianindices-view-step-overflow.yaml." },
{ id := "multidimensional-region-view", juliaFile := "base/multidimensional.jl",
  juliaFns := ["view(::CartesianIndices{N},::Vararg{Union{OrdinalRange,Colon},N})"],
  statement := "Range/Colon viewing preserves public indexing dispatch: zero arguments on a zero-dimensional region return an empty CartesianIndex; positive rank returns the immutable selected region with composed sequence geometry and the specified error classes.",
  source := "base/multidimensional.jl:397-420,428-430", status := .refuted,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionViewCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9Candidates.Models1G5RegionView_refuted,
  rprop := some ``RegistryRTierHelpers.RegionViewCorrectReasonable,
  rweaken := some ``RegistryRTierHelpers.regionViewCorrectReasonable_weaken,
  rstatus := .proven,
  rthm := some ``RegistryRTierHelpers.regionViewCorrectReasonable_proven,
  issue := "No exact duplicate found; PR #37829 is related. Paced gh searches: issues CartesianIndices view overflow; issues StepRange view overflow; prs StepRange overflow. Details: bugs/multidim-cartesianindices-view-step-overflow.yaml.",
  notes := "Composed Int64 stride overflow loses both selected coordinates. Reproduced on release 45b6d15e34b and pinned master f755f49; see bugs/multidim-cartesianindices-view-step-overflow.yaml." },
{ id := "multidimensional-region-selector-slicing", juliaFile := "base/multidimensional.jl",
  juliaFns := ["getindex(::CartesianIndices{N},::CartesianIndices{N})", "view(::CartesianIndices{N},::CartesianIndices{N})"],
  statement := "CartesianIndices selector indexing and viewing return a region with the composed mathematical coordinate sequences and exact error-class invariants, including the separate zero-dimensional identity case.",
  source := "base/multidimensional.jl:421-433; base/range.jl:1000-1074", status := .refuted,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionSelectorSlicingCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9Candidates.Models1G5RegionSelectorSlicing_refuted,
  rprop := some ``RegistryRTierHelpers.RegionSelectorSlicingCorrectReasonable,
  rweaken := some ``RegistryRTierHelpers.regionSelectorSlicingCorrectReasonable_weaken,
  rstatus := .proven,
  rthm := some ``RegistryRTierHelpers.regionSelectorSlicingCorrectReasonable_proven,
  issue := "No exact duplicate found; PR #37829 is related. Paced gh searches: issues CartesianIndices view overflow; issues StepRange view overflow; prs StepRange overflow. Details: bugs/multidim-cartesianindices-view-step-overflow.yaml.",
  notes := "CartesianIndices selector indexing and viewing lose both selected coordinates after stride overflow. Reproduced on release 45b6d15e34b and pinned master f755f49; see bugs/multidim-cartesianindices-view-step-overflow.yaml." },
{ id := "multidimensional-region-get-default", juliaFile := "base/multidimensional.jl",
  juliaFns := ["get(::AbstractArray,::CartesianIndex,default)"],
  statement := "For represented CartesianIndices arrays and matching-rank coordinates, get returns the exact arbitrary default at invalid machine addresses and otherwise returns coordinates satisfying the independent affine machine geometry.",
  source := "base/multidimensional.jl:108; base/abstractarray.jl:1638-1639", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionGetDefaultCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionGetDefault_proven,
  notes := "Concrete same-rank CartesianIndices-array subtype only; arbitrary AbstractArray methods and wrong-rank linear or dropped-dimension indexing remain blocked." },
{ id := "multidimensional-region-array-indices", juliaFile := "base/multidimensional.jl",
  juliaFns := ["CartesianIndices(::AbstractArray)", "eachindex(::IndexCartesian,::AbstractArray)"],
  statement := "Constructing indices from a represented CartesianIndices array and requesting IndexCartesian eachindex both return precisely its one-based signed machine-axis geometry, retaining rank zero and every wrapped extent.",
  source := "base/multidimensional.jl:308,435; base/abstractarray.jl:337-373", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionArrayIndicesCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionArrayIndices_proven,
  notes := "Actual concrete axes dispatch is closed; other array subtypes and custom range axes remain unclosed." },
{ id := "multidimensional-region-arrays-eachindex", juliaFile := "base/multidimensional.jl",
  juliaFns := ["eachindex(::IndexCartesian,::AbstractArray,::AbstractArray...)"],
  statement := "A common Cartesian eachindex is returned exactly when every represented input array has the same signed machine shape; otherwise DimensionMismatch is thrown, including rank differences and unequal negative unchecked extents.",
  source := "base/multidimensional.jl:437-443; base/abstractarray.jl:337-373", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionArraysEachindexCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionArraysEachindex_proven,
  notes := "Concrete CartesianIndices-array inputs with closed axes and equality; generic AbstractArray dispatch remains blocked." },
{ id := "multidimensional-region-array-navigation", juliaFile := "base/multidimensional.jl",
  juliaFns := ["nextind(::AbstractArray{<:Any,N},::CartesianIndex{N})", "prevind(::AbstractArray{<:Any,N},::CartesianIndex{N})"],
  statement := "Navigation on represented CartesianIndices arrays computes their actual machine axes and obeys complete carry/borrow geometry for every matching-rank input index, including out-of-bounds states, empty axes and overflow.",
  source := "base/multidimensional.jl:159-170,308,387,459-483,586-607", status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionArrayNavigationCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.regionArrayNavigationCorrect_proven,
  notes := "Concrete full path on this array subtype; no arbitrary axes callback or valid-state assumption. Other array subtypes remain unclosed." },
{ id := "multidimensional-reverse-region-all", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_reverse(::CartesianIndices,::Colon)"],
    statement := "Reversing CartesianIndices along every dimension preserves each axis cardinality and reverses its exact mathematical element sequence, including empty axes, singletons, and every Int64 stride.",
    source := "base/arraymath.jl:63-92; base/multidimensional.jl:547-549", status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionReverseAllCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9Candidates.Models1G5ReverseRegionAll_refuted,
    rprop := some ``RegistryRTierHelpers.RegionReverseAllCorrectReasonable,
    rweaken := some ``RegistryRTierHelpers.regionReverseAllCorrectReasonable_weaken,
    rstatus := .proven,
    rthm := some ``RegistryRTierHelpers.regionReverseAllCorrectReasonable_proven,
    issue := "No duplicate found. Paced gh issue and PR searches: reverse StepRange typemin. Details: bugs/ranges-operations-reverse-typemin.yaml.",
    notes := "Negating a typemin stride returns an empty region instead of reversing two elements. Reproduced on release 45b6d15e34b and pinned master f755f49; see bugs/ranges-operations-reverse-typemin.yaml." },
  { id := "multidimensional-reverse-region-dimension", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_reverse(::CartesianIndices,::Integer)"],
    statement := "A valid scalar dimension reverses exactly that axis; a dimension outside 1:rank throws ArgumentError, without restricting machine stride values.",
    source := "base/arraymath.jl:63-92; base/multidimensional.jl:551-556", status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionReverseDimensionCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9Candidates.Models1G5ReverseRegionDimension_refuted,
    rprop := some ``RegistryRTierHelpers.RegionReverseDimensionCorrectReasonable,
    rweaken := some ``RegistryRTierHelpers.regionReverseDimensionCorrectReasonable_weaken,
    rstatus := .proven,
    rthm := some ``RegistryRTierHelpers.regionReverseDimensionCorrectReasonable_proven,
    issue := "No duplicate found. Paced gh issue and PR searches: reverse StepRange typemin. Details: bugs/ranges-operations-reverse-typemin.yaml.",
    notes := "Reversal along dimension 1 loses the two-element typemin-stride axis. Reproduced on release 45b6d15e34b and pinned master f755f49; see bugs/ranges-operations-reverse-typemin.yaml." },
  { id := "multidimensional-reverse-region-dimensions", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_reverse(::CartesianIndices,::Tuple{Vararg{Integer}})"],
    statement := "Tuple-selected reversal rejects duplicated numeric dimensions or dimensions outside 1:rank with ArgumentError; otherwise it reverses exactly the selected axis sequences and preserves the others.",
    source := "base/arraymath.jl:63-92; base/multidimensional.jl:558-566", status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionReverseDimensionsCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9Candidates.Models1G5ReverseRegionDimensions_refuted,
    rprop := some ``RegistryRTierHelpers.RegionReverseDimensionsCorrectReasonable,
    rweaken := some ``RegistryRTierHelpers.regionReverseDimensionsCorrectReasonable_weaken,
    rstatus := .proven,
    rthm := some ``RegistryRTierHelpers.regionReverseDimensionsCorrectReasonable_proven,
    issue := "No duplicate found. Paced gh issue and PR searches: reverse StepRange typemin. Details: bugs/ranges-operations-reverse-typemin.yaml.",
    notes := "Tuple-selected reversal loses the two-element typemin-stride axis. Reproduced on release 45b6d15e34b and pinned master f755f49; see bugs/ranges-operations-reverse-typemin.yaml." },
  { id := "multidimensional-reverse-region-single-tuple", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_reverse(::CartesianIndices{1},::Tuple{Integer})"],
    statement := "The one-dimensional singleton tuple overload reverses its axis exactly for dimension 1 and throws ArgumentError for every other represented integer dimension.",
    source := "base/multidimensional.jl:569-570; base/arraymath.jl:63-92", status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionReverseSingleTupleCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9Candidates.Models1G5ReverseRegionSingleTuple_refuted,
    rprop := some ``RegistryRTierHelpers.RegionReverseSingleTupleCorrectReasonable,
    rweaken := some ``RegistryRTierHelpers.regionReverseSingleTupleCorrectReasonable_weaken,
    rstatus := .proven,
    rthm := some ``RegistryRTierHelpers.regionReverseSingleTupleCorrectReasonable_proven,
    issue := "No duplicate found. Paced gh issue and PR searches: reverse StepRange typemin. Details: bugs/ranges-operations-reverse-typemin.yaml.",
    notes := "The singleton dimension-tuple overload loses the two-element typemin-stride axis. Reproduced on release 45b6d15e34b and pinned master f755f49; see bugs/ranges-operations-reverse-typemin.yaml." },
  { id := "multidimensional-split-index", juliaFile := "base/multidimensional.jl",
    juliaFns := ["split(::CartesianIndex,::Val)"],
    statement := "Splitting a CartesianIndex reassembles to the original coordinates and gives a prefix of min(requested length,rank); negative Int Val parameters throw ArgumentError and non-Int parameters throw TypeError.",
    source := "base/multidimensional.jl:523-540; base/ntuple.jl:65-72", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.SplitIndexCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5SplitIndex_proven },
  { id := "multidimensional-split-region", juliaFile := "base/multidimensional.jl",
    juliaFns := ["split(::CartesianIndices,::Val)"],
    statement := "Splitting a represented CartesianIndices preserves its full stored range sequence and type tags, returns the capped prefix rank, and preserves the exact negative/non-Int Val error classes.",
    source := "base/multidimensional.jl:523-535,541-544; base/ntuple.jl:65-72", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.SplitRegionCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5SplitRegion_proven },
{ id := "multidimensional-to-indices-region-head",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["to_indices(A,inds,::Tuple{CartesianIndices{N},Vararg})"],
    statement := "For a CartesianIndices array, explicit built-in unit axes, and the supported recursive selector family, a nonzero-rank CartesianIndices selector expands to its exact coordinate ranges; all following selectors occupy their independently specified positions and axis contexts, and only the first invalid scalar conversion may error, with no bounds or shape check.",
    source := "base/multidimensional.jl:497-500,932-935,952-956; base/indices.jl:243,258-261,271-307,321-323",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ToIndicesRegionHeadCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5ToIndicesRegionHead_proven,
    notes := "Concrete A=CartesianIndices with built-in Int64 coordinate ranges; explicit axes are OneTo/UnitRange. Supported selectors are represented Integer/Bool, CartesianIndex, CartesianIndices, built-in Int64 ordinal ranges, and Colon. Generic A, Array UInt reinterpretation, custom selectors/axes and tuple construction beyond machine-sized arity remain unclosed." },
  { id := "multidimensional-to-indices-zero-region-head",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["to_indices(A,inds,::Tuple{CartesianIndices{0},Vararg})"],
    statement := "A zero-dimensional CartesianIndices selector is retained as one array index while leaving the explicit axes context unchanged for its recursive tail; a zero-dimensional CartesianIndex remains distinct and contributes no output field. Subsequent conversions preserve the same positional and first-error guarantees.",
    source := "base/multidimensional.jl:502-503,932-935,952-956; base/indices.jl:271-307",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.ToIndicesZeroRegionHeadCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5ToIndicesZeroRegionHead_proven,
    notes := "Same explicit concrete array/axis/selector domain as the nonzero-head entry; no arbitrary callback or assumed callee correctness. Both assigned generic rows remain partial/blocked." },
{ id := "multidimensional-linearindices-unit-constructor",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["LinearIndices(::CartesianIndices{N,R}) where R<:NTuple{N,AbstractUnitRange}"],
    statement := "The typed LinearIndices constructor preserves the CartesianIndices stored tuple's rank, value at every position, and original per-axis type metadata, with no normalization or custom method call; for the represented built-ins its independent machine shape is unchanged.",
    source := "base/multidimensional.jl:612-614; base/indices.jl:430-477",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.LinearUnitConstructorCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5LinearindicesUnitConstructor_proven,
    notes := "Generic typed-tuple closure, including opaque custom unit-range values. Source dispatch supplies valid tuple/range typing and arity; this is not an invented runtime type checker. The dependent tagged-carrier invariant preserves heterogeneous field type metadata." },
  { id := "multidimensional-linearindices-general-constructor",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["LinearIndices(::CartesianIndices)"],
    statement := "For constructible tagged built-in CartesianIndices that select the generic overload, a non-1 stride produces ArgumentError; otherwise the resulting UnitRange tuple preserves rank, shape and each coordinate interval, including empty axes and all machine-sized endpoint/length cases.",
    source := "base/multidimensional.jl:615-625; base/indices.jl:430-461; base/range.jl:5,439-442",
    status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.LinearGeneralConstructorCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9Candidates.Models1G5LinearindicesGeneralConstructor_refuted,
    rprop := some ``RegistryRTierHelpers.LinearGeneralConstructorCorrectReasonable,
    rweaken := some ``RegistryRTierHelpers.linearGeneralConstructorCorrectReasonable_weaken,
    rstatus := .proven,
    rthm := some ``RegistryRTierHelpers.linearGeneralConstructorCorrectReasonable_proven,
    issue := "No duplicate found. Paced gh issue and PR searches: CartesianIndices length overflow. Details: bugs/multidim-cartesianindices-length-overflow.yaml.",
    notes := "Generic LinearIndices normalization changes a public negative OneTo extent from typemin(Int) to zero. Reproduced on release 45b6d15e34b and pinned master f755f49; see bugs/multidim-cartesianindices-length-overflow.yaml." },
{ id := "multidimensional-region-intersection-geometry", juliaFile := "base/multidimensional.jl",
  juliaFns := ["intersect(::CartesianIndices{N},::CartesianIndices{N})"],
  statement := "Built-in equal-rank region intersection returns exactly the mathematical common points with unchanged rank, or throws OverflowError only when a pair of nonempty step ranges requires a stride LCM outside Int64.",
  source := "base/multidimensional.jl:644-645; base/abstractset.jl:114-121; base/range.jl:1206-1276; base/intfuncs.jl:136-145",
  status := .refuted,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.SetContracts.RegionIntersectionGeometry,
  thm := some `JuliaLean.Derived.Topic11.Group13.MultidimensionalRegionIntersectionGeometry_refuted,
  rprop := some ``RegistryRTierHelpers.RegionIntersectionGeometryReasonable,
  rweaken := some ``RegistryRTierHelpers.regionIntersectionGeometryReasonable_weaken,
  rstatus := .refuted,
  rthm := some ``RegistryRTierHelpers.regionIntersectionGeometryReasonable_refuted,
  issue := "Covered by bugs/ranges-operations-step-intersect-overflow.yaml, which records duplicate issue #47577.",
  notes := "An empty built-in stepped region acquires a point after wrapped empty-range endpoint construction. Reproduced on release and pinned master; covered by the accompanying ranges-operations-step-intersect-overflow report." },
{ id := "multidimensional-region-subset-geometry", juliaFile := "base/multidimensional.jl",
  juliaFns := ["issubset(::CartesianIndices{N},::CartesianIndices{N})"],
  statement := "Built-in equal-rank region subset is true exactly when every mathematical point of the first rectangle belongs to the second, including empty ranges and arbitrary constructible lazy cardinalities.",
  source := "base/multidimensional.jl:646-647; base/abstractset.jl:311-315", status := .refuted,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.SetContracts.RegionSubsetGeometry,
  thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9Candidates.Models1G5RegionSubsetGeometry_refuted,
  rprop := some ``RegistryRTierHelpers.RegionSubsetGeometryReasonable,
  rweaken := some ``RegistryRTierHelpers.regionSubsetGeometryReasonable_weaken,
  rstatus := .proven,
  rthm := some ``RegistryRTierHelpers.regionSubsetGeometryReasonable_proven,
  issue := "No duplicate found. Paced gh issue and PR searches: CartesianIndices length overflow. Details: bugs/multidim-cartesianindices-length-overflow.yaml.",
  notes := "A zero wrapped length makes subset return true despite a point outside the right-hand region. Reproduced on release 45b6d15e34b and pinned master f755f49; see bugs/multidim-cartesianindices-length-overflow.yaml." },
{ id := "multidimensional-region-array-machine-product", juliaFile := "base/multidimensional.jl",
  juliaFns := ["issubset(::CartesianIndices{N},::CartesianIndices{N})", "length(::AbstractArray)", "isempty(::AbstractArray)"],
  statement := "The region length used by subset is the Int64 representative of the mathematical product of signed axis counts; isempty holds exactly when that product is divisible by 2^64.",
  source := "base/multidimensional.jl:488,646-647; base/essentials.jl:13; base/tuple.jl:688-693; base/abstractarray.jl:1262",
  status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.SetContracts.RegionArrayMachineProduct,
  thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionArrayMachineProduct_proven, notes := "Independent modular arithmetic invariant for the concrete dependencies used by the assigned subset method. Negative unchecked OneTo stops contribute their signed stored length." },
{ id := "multidimensional-region-subset-machine-zero", juliaFile := "base/multidimensional.jl",
  juliaFns := ["issubset(::CartesianIndices{N},::CartesianIndices{N})"],
  statement := "If the mathematical product of the first region's signed axis counts is divisible by 2^64, subset returns true before comparing any component ranges.",
  source := "base/multidimensional.jl:646-647; base/essentials.jl:13; base/tuple.jl:688-693; base/abstractarray.jl:1262",
  status := .proven,
  prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.SetContracts.RegionSubsetMachineZero,
  thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5RegionSubsetMachineZero_proven, notes := "A complete-domain conditional machine invariant paired with the independent full documented containment candidate. It imposes no no-overflow precondition on that candidate." },
{ id := "multidimensional-collection-geometry", juliaFile := "base/multidimensional.jl",
    juliaFns := ["collect(::CartesianIndices{N,R}) where R<:NTuple{N,AbstractUnitRange}",
      "collect(::CartesianIndices)"],
    statement := "On represented built-in ranges, collect preserves rank and machine shape, writes exactly the mathematical Cartesian sequence in first-coordinate-fastest order, leaves all preexisting memory unchanged, and reports only independently justified allocation errors or separately tracked unsafe-site obligations.",
    source := "base/multidimensional.jl:631-641; base/array.jl:788-797; base/array.jl:720-732", status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Collection.CollectionGeometryAndErrors,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic4.collectionGeometryAndErrors_refuted,
    rprop := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic4.CollectionGeometryAndErrorsReasonable,
    rweaken := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic4.collectionGeometryAndErrorsReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic4.collectionGeometryAndErrorsReasonable_proven,
    issue := "bugs/multidim-cartesianindices-length-overflow.yaml",
    notes := "Full-width UnitRange typemin(Int):typemax(Int) wraps length to 0, so collect returns an empty 0-element Vector instead of 2^64 elements; reproduced on release and pinned master f755f49 (see bugs/multidim-cartesianindices-length-overflow.yaml). Reasonable-input tier (ReasonableShape on true mathematical axis cardinalities) is proven." },
  { id := "multidimensional-collection-memory-safety", juliaFile := "base/multidimensional.jl",
    juliaFns := ["collect(::CartesianIndices{N,R}) where R<:NTuple{N,AbstractUnitRange}",
      "collect(::CartesianIndices)"],
    statement := "Every unchecked destination write performed by CartesianIndices collect and its unit-range copying path addresses allocated memory, over all constructible represented lazy ranges without a cardinality bound.",
    source := "base/multidimensional.jl:638; base/array.jl:1036-1041; base/abstractarray.jl:1104-1105", status := .refuted,
    prop := ``Models1Group5.Collection.CollectionMemorySafety, thm := some ``Models1Group5.Collection.collectionMemorySafety_refuted,
    rprop := some ``RegistryRTierHelpers.CollectionMemorySafetyReasonable,
    rweaken := some ``RegistryRTierHelpers.collectionMemorySafetyReasonable_weaken,
    rstatus := .proven,
    rthm := some ``RegistryRTierHelpers.collectionMemorySafetyReasonable_proven,
    issue := "Full-width Cartesian StepRange allocation/write mismatch.",
    notes := "A full-width StepRange gives machine size (0,) and a first CartesianIndex. The general collect path attempts its first write into zero slots, as confirmed with Julia's forced bounds checking on release and nightly." },
  { id := "multidimensional-collection-allocation-errors", juliaFile := "base/multidimensional.jl",
    juliaFns := ["collect(::CartesianIndices{N,R}) where R<:NTuple{N,AbstractUnitRange}",
      "collect(::CartesianIndices)"],
    statement := "Collection throws allocation ArgumentError exactly when its signed machine dimensions, product, or element-byte storage exceed the independent Array/Memory admission conditions, with allocation checked before iteration.",
    source := "base/multidimensional.jl:631-641; base/boot.jl:781-845; src/genericmemory.c:55-102", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Collection.CollectionAllocationErrors, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5CollectionAllocationErrors_proven,
    notes := "Exact admission checks are reused from the installed array model. Physical resource exhaustion is outside that existing heap-allocation boundary; no new resource policy is invented." },
{ id := "multidimensional-partition-reshape-metadata", juliaFile := "base/multidimensional.jl",
    juliaFns := ["eltype(::Type{PartitionIterator{T}}) where T<:ReshapedArrayLF",
      "eltype(::Type{PartitionIterator{T}}) where T<:ReshapedArray"],
    statement := "For concrete reshape types, partition element metadata preserves the original element and parent type identities, has one UnitRange{Int64} indexing dimension, and retains the selected fast-linear type parameter.",
    source := "base/multidimensional.jl:651-652; base/subarray.jl:8-12", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CollectionPartition.PartitionReshapedMetadataCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9.Models1G5PartitionReshapeMetadata_proven,
    notes := "Concrete parameter specialization. Abstract and UnionAll element type bindings and whole-runtime type dispatch remain outside this closure." },
  { id := "multidimensional-partition-oneto-metadata", juliaFile := "base/multidimensional.jl",
    juliaFns := ["eltype(::Type{PartitionIterator{T}}) where T<:OneTo"],
    statement := "OneTo partition element types are inhabited exactly when the element type is inhabited, and the selected UnitRange Julia type descriptor stores its element parameter injectively.",
    source := "base/multidimensional.jl:655; base/range.jl:425-429", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CollectionPartition.PartitionOneToMetadataCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CollectionPartition.PartitionOneToMetadataCorrect_proven,
    notes := "Inhabitation uses the installed UnitRange type constructor. Type-parameter distinction is stated over the model's Julia type descriptor, because Lean does not prove arbitrary Type constructors injective." },
  { id := "multidimensional-partition-iterator-traits", juliaFile := "base/multidimensional.jl",
    juliaFns := ["IteratorEltype(::Type{<:PartitionIterator{T}}) where T<:ReshapedArray",
      "IteratorEltype(::Type{<:PartitionIterator{T}}) where T<:Union{OneTo,UnitRange,StepRange,StepRangeLen,LinRange}"],
    statement := "The selected reshape and range partition trait bodies return HasEltype for non-bottom source types and preserve ArgumentError when forwarding the bottom source type.",
    source := "base/multidimensional.jl:653,657; base/generator.jl:130-132", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CollectionPartition.PartitionIteratorTraitsCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CollectionPartition.PartitionIteratorTraitsCorrect_proven,
    notes := "Bottom is tested as a selected-method body input; whole Julia overload ambiguity at PartitionIterator{Union{}} is not claimed resolved." },
  { id := "multidimensional-partition-range-type-identity", juliaFile := "base/multidimensional.jl",
    juliaFns := ["eltype(::Type{PartitionIterator{T}}) where T<:Union{UnitRange,StepRange,StepRangeLen,LinRange}"],
    statement := "The installed range partition element-type identity preserves distinctions between source range type objects.",
    source := "base/multidimensional.jl:656", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CollectionPartition.PartitionRangeTypeIdentityInjective, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CollectionPartition.PartitionRangeTypeIdentityInjective_proven,
    notes := "Reuses the unchanged partitionEltypeRange declaration rather than adding a duplicate translation." },
  { id := "multidimensional-partition-vector-first", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::CartesianPartition)"],
    statement := "A rank-one builtin Cartesian partition yields its first selected affine coordinate with continuation count one exactly when the selected mathematical unit interval is nonempty, including Slice and IdentityUnitRange selectors with offset axes.",
    source := "base/multidimensional.jl:659-663; base/iterators.jl:1421-1433; base/indices.jl:327-338,356-365", status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CollectionPartition.PartitionVectorFirstGeometry,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.CollectionPartition.partitionVectorFirstGeometry_refuted,
    rprop := some ``RegistryRTierHelpers.PartitionVectorFirstGeometryReasonable,
    rweaken := some ``RegistryRTierHelpers.partitionVectorFirstGeometryReasonable_weaken,
    rstatus := .proven,
    rthm := some ``RegistryRTierHelpers.partitionVectorFirstGeometryReasonable_proven,
    issue := "bugs/multidim-cartesianindices-length-overflow.yaml",
    notes := "Public witness: Base.ReshapedArray(CartesianIndices((1:1,)), (1,), ()) viewed at axes(0:typemax(Int), 1). The accepted view has length typemin(Int), isempty false, and iterate yields CartesianIndex(1), contradicting the promised mathematical nonemptiness." },
  { id := "multidimensional-oneto-display-component", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_xform_index(::OneTo)"],
    statement := "The OneTo display transformation returns its original stop component for every stored element type and value.",
    source := "base/multidimensional.jl:321", status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group5.OneToDisplayComponentCorrect, thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group5.OneToDisplayComponentCorrect_proven }

]

end JuliaLean.Proofs.base.multidimensional

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry

def entriesModels1Group6 : List Entry := [
  { id := "multidimensional-native-array-cartesian-read", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex(::Array{Any}, ::CartesianIndex{1}) native wrapper partial"],
    statement := "The native single-Cartesian read retains the shared heap and selects the mathematical backing cell, or the exact independently characterized header, reference, order or undefined-slot error.",
    source := "base/multidimensional.jl:772-773,928-935; base/essentials.jl:1073-1077; base/indices.jl:243-259,321",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeArrayCartesian.ReadCellAndErrors,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic3.readCellAndErrors_proven,
    notes := "Actual Array identity, inherited Arr header/shared Heap, fixed CI1 expansion and concrete supplied scalar memory primitives. Dedicated read-only error-state adapter, no generic HM lift. All represented raw states/native coordinates/both bounds modes, no in-bounds or success law. Full772 remains blocked for broader/custom/runtime domains." },
  { id := "multidimensional-native-array-cartesian-write", juliaFile := "base/multidimensional.jl",
    juliaFns := ["setindex!(::Array{Any}, value, ::CartesianIndex{1}) native wrapper partial"],
    statement := "The native single-Cartesian write returns the original Array identity and changes exactly its shared backing cell, preserving every other slot and all input state on any pre-store failure.",
    source := "base/multidimensional.jl:774-775,928-935; base/essentials.jl:1079-1084; base/indices.jl:243-259,321",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeArrayCartesian.WriteCellIdentityAndErrors,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic3.writeCellIdentityAndErrors_proven,
    notes := "Shared aliases, actual offset/modular address, undefined-slot initialization, exact error priority and both bounds modes. Dedicated terminal-store action adapter is justified by its concrete body; no generic HM lift, conversion correctness, no-alias or success law. Full774 remains blocked for broader/custom/runtime domains." },
  { id := "multidimensional-native-logical-linear", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_maybe_linear_logical_index(::IndexLinear,A,i) native Bool-mask partial"],
    statement := "The native linear helper ignores its target and returns an Int LogicalIndex retaining original mask identity, rank, mathematical true count and logical size.",
    source := "base/multidimensional.jl:949,826-842",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIndices.LinearStyleCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeLogicalLinear_proven,
    notes := "Native initialized stable Bool-mask partial only; full row remains blocked for broader/custom dispatch, raw/changing storage and allocator/type-instantiation behavior. Actual ordinary callees are closed with no count/trait oracle or assumed correctness law. Original mask identity retained." },
  { id := "multidimensional-native-logical-default", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_maybe_linear_logical_index(::IndexStyle,A,i) native default partial"],
    statement := "The native Array/default-to_index path chooses Int for vector masks and CartesianIndex of the actual rank otherwise, preserving independent mask identity/count/size facts.",
    source := "base/multidimensional.jl:948,839-840; base/indices.jl:243,260",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIndices.DefaultStyleCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeLogicalDefault_proven,
    notes := "Native initialized stable Bool-mask partial only; full row remains blocked for broader/custom dispatch, raw/changing storage and allocator/type-instantiation behavior. Actual ordinary callees are closed with no count/trait oracle or assumed correctness law. Original mask identity retained." },
  { id := "multidimensional-native-logical-singleton", juliaFile := "base/multidimensional.jl",
    juliaFns := ["to_indices(A,::Tuple{AbstractArray{Bool}}) native Array-target partial"],
    statement := "A native Array target produces exactly one Int LogicalIndex for any native Bool-mask rank, with original identity and mathematical true count.",
    source := "base/multidimensional.jl:947-949; base/indices.jl:94-98",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIndices.SingletonLinearCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeLogicalSingleton_proven,
    notes := "Native initialized stable Bool-mask partial only; full row remains blocked for broader/custom dispatch, raw/changing storage and allocator/type-instantiation behavior. Actual ordinary callees are closed with no count/trait oracle or assumed correctness law. Original mask identity retained. Target storage is unread and may alias the mask; there is no target/mask shape or bounds premise." },
  { id := "multidimensional-native-logical-first-prefix", juliaFile := "base/multidimensional.jl",
    juliaFns := ["show/print_array required native collect-iteration dependency"],
    statement := "The native initial iterator setup and first scan transition preserve current mask length, arbitrary cached count, exact candidate/cell/error outcomes and explicit pending state.",
    source := "base/multidimensional.jl:843-845,851-872; base/indices.jl:522",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIteration.FirstPrefixProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeLogicalFirstPrefix_proven,
    notes := "Necessary partial iteration dependencies for assigned show844/print_array845 through collect843. These are neither complete iterate implementations nor complete show/collect prefixes. Pending explicitly retains a while continuation; the full driver, collect allocation/storage and printing remain blocked. Stable initialized native Vector Bool and retained read bounds only; arbitrary cache/stops/cursors, no fuel or success law." },
  { id := "multidimensional-native-logical-entry-prefix", juliaFile := "base/multidimensional.jl",
    juliaFns := ["show/print_array required native collect-iteration dependency"],
    statement := "The native iterator entry dependency checks the arbitrary cached count once, then obeys the independent candidate/cell/state relation with exact TypeError and BoundsError alternatives.",
    source := "base/multidimensional.jl:843-845,859-872; base/range.jl:935-943",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIteration.EntryPrefixProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeLogicalEntryPrefix_proven,
    notes := "Necessary partial iteration dependencies for assigned show844/print_array845 through collect843. These are neither complete iterate implementations nor complete show/collect prefixes. Pending explicitly retains a while continuation; the full driver, collect allocation/storage and printing remain blocked. Stable initialized native Vector Bool and retained read bounds only; arbitrary cache/stops/cursors, no fuel or success law." },
  { id := "multidimensional-native-logical-continuation", juliaFile := "base/multidimensional.jl",
    juliaFns := ["show/print_array required native collect-iteration dependency"],
    statement := "A native pending scan transition retains the original lexical ordinal separately from stored n+1 and resumes without repeating the cache guard.",
    source := "base/multidimensional.jl:843-845,867-871",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogicalIteration.ContinuationProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeLogicalContinuation_proven,
    notes := "Necessary partial iteration dependencies for assigned show844/print_array845 through collect843. These are neither complete iterate implementations nor complete show/collect prefixes. Pending explicitly retains a while continuation; the full driver, collect allocation/storage and printing remain blocked. Stable initialized native Vector Bool and retained read bounds only; arbitrary cache/stops/cursors, no fuel or success law." },
  { id := "multidimensional-native-tuple-first", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate native Tuple default partial"],
    statement := "The native Tuple fallback returns its actual first payload and next position two, or nothing for an empty tuple.",
    source := "base/multidimensional.jl:964; base/tuple.jl:69-73",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeTupleIteration.FirstIsHead,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeTupleFirst_proven,
    notes := "Native pinned-Base Tuple fallback partial only; complete generic iterator row remains blocked for other iterators and selected custom methods. Actual machine tuple arity, fixed output pair, native wrapping and existing tuple read/error carrier; no smaller size bound, in-bounds, success or no-overflow premise." },
  { id := "multidimensional-native-tuple-next", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate native Tuple state partial"],
    statement := "Native Tuple states select their exact one-based field and modular successor or terminate outside the field positions; non-Int states raise the pinned MethodError before the body.",
    source := "base/multidimensional.jl:965; base/tuple.jl:28,33,69-73",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeTupleIteration.NextMatchesPositions,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeTupleNext_proven,
    notes := "Native pinned-Base Tuple fallback partial only; complete generic iterator row remains blocked for other iterators and selected custom methods. Actual machine tuple arity, fixed output pair, native wrapping and existing tuple read/error carrier; no smaller size bound, in-bounds, success or no-overflow premise." },
  { id := "multidimensional-native-bool-range-metadata", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkindex native Bool-range metadata dependency"],
    statement := "Every native Boolean UnitRange or unchecked OneTo mask exposes its mathematical element count as Int and the corresponding one-based singleton axis.",
    source := "base/multidimensional.jl:917; base/range.jl:706,794-806; base/abstractarray.jl:100-103,141",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBoolRange.LengthAndAxes,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBoolRange.LengthAndAxes_proven,
    notes := "Native range-field partial only, covering all Boolean endpoint configurations with actual Bool subtraction to Int and closed size/axes dispatch. No metadata oracle, success premise, or new constructor. Other Boolean ranges and custom methods keep the full917 row blocked." },
  { id := "multidimensional-native-bool-range-checkindex", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkindex(::Type{Bool}, ::AbstractUnitRange, ::AbstractRange{Bool}) native partial"],
    statement := "Native Boolean mask-range bounds obey independent axis compatibility, including offset empty UnitRanges and the distinct stored-stop equality of OneTo targets.",
    source := "base/multidimensional.jl:917; base/range.jl:1163-1167",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBoolRange.CheckindexCompatible,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBoolRange.CheckindexCompatible_proven,
    notes := "All supported Boolean mask fields and every signed native Int target endpoint, with exact equality-family dispatch and error channel. No nonempty, in-bounds, no-overflow or successful-result premise. Wider/custom target axes and other Boolean range families remain blocked." },
  { id := "multidimensional-native-overlap-tuples", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_indicesmightoverlap native scalar/unit-range tuple dispatch"],
    statement := "Native overlap follows the first terminal event in independent mathematical coordinate supports; only an otherwise undecided unequal tuple tail raises the exact malformed-subarray ErrorException.",
    source := "base/multidimensional.jl:1158-1188; base/range.jl:1489; base/int.jl:573-598; base/promotion.jl:676-677",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeOverlap.TupleDecisionAndMalformedTail,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeOverlapTuples_proven,
    notes := "Usable native partial of assigned1170/1172/1174, with required1166 recursion dependency: every BitInteger/Bool scalar and OneTo/UnitRange family, Slice/Identity raw endpoints, native min/max/comparison/membership, exact reached recursion/errors. Actual machine tuple arity, no ordinary array-as-list or assumed callee law. Full custom/unrestricted domains and1177 native-array storage remain blocked." },
  { id := "multidimensional-native-split-reconstruction", juliaFile := "base/multidimensional.jl",
    juliaFns := ["splitdim1 native OneTo captured-axis partial"],
    statement := "Removing the two native one-based offsets and reconstructing with the stored divisor recovers the original zero-based position modulo Int64.",
    source := "base/multidimensional.jl:677-680; base/multinverses.jl:151-154; base/range.jl:868",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSplitReconstruction,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.nativeSplitReconstruction_proven,
    notes := "The reconstruction holds for every raw inverse field and integer extremum. No correctness premise about the reciprocal quotient is required; the proof uses how the remainder is computed." },
  { id := "multidimensional-native-special-successor", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(::SCartesianIndices2{K}, (; i, j)) native partial"],
    statement := "Native special Cartesian iteration selects the mathematical comparison branch, advances only the chosen coordinate in its promoted integer type, and preserves exact first-field conversion failure and identical item/state coordinates.",
    source := "base/multidimensional.jl:983-986; base/reinterpretarray.jl:275-278; base/int.jl:573-589,809-822; base/bool.jl:6,135",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSpecial.SuccessorCoordinatesAndFirstFailure,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeSpecialSuccessor_proven,
    notes := "All native BitInteger widths and Bool for K and both observed state fields, including negative K, inconsistent states, wrapping and checked Int64 construction. No bounds, no-overflow, success or positive-K premise. Custom property/parameter/operator dispatch remains blocked. Independent mathematical order, modulus and first error name." },
  { id := "multidimensional-native-simd-skip", juliaFile := "base/multidimensional.jl",
    juliaFns := ["skip_len_I native OneTo/partition-view partial"],
    statement := "Native skipped displacement and count conserve the selected endpoint modulo Int64 and preserve the Cartesian tail.",
    source := "base/multidimensional.jl:688-692",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSimd.SkipLengthConservation,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSimd.nativeSimdSkipLength_proven,
    notes := "Native OneTo axis and normalized UnitRange view fields. The proof retains all wrapped lengths and counters; custom getter dispatch is outside this projection." },
  { id := "multidimensional-native-simd-skip-two", juliaFile := "base/multidimensional.jl",
    juliaFns := ["skip_len_I native one-dimensional outer partial"],
    statement := "The native one-dimensional outer specialization conserves the selected endpoint and original Cartesian coordinate.",
    source := "base/multidimensional.jl:706-710",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSimd.SkipLength2Conservation,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSimd.nativeSimdSkipLength2_proven,
    notes := "Native OneTo axis and rank-one outer components. The proof includes empty components and arbitrary captured endpoints, with wrapped arithmetic." },
  { id := "multidimensional-native-simd-index-prefix", juliaFile := "base/multidimensional.jl",
    juliaFns := ["simd_index native UnitRange prefix and zero-rank partial"],
    statement := "The native scalar-read prefix retains the wrapped coordinate, original pending tail and exact checked/elided BoundsError behavior; the zero-rank specialization returns the empty Cartesian tuple.",
    source := "base/multidimensional.jl:518-520,714-715; base/range.jl:957-973; base/array.jl:3219-3225",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSimd.IndexPrefixProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeSimd.nativeSimdIndexPrefix_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise. The nonzero prefix does not claim completed growing Cartesian tuple construction; the bounded Core tuple/splat boundary remains missing." },
  { id := "multidimensional-native-region-head-bounds", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkbounds_indices native CartesianIndices head partial"],
    statement := "The native region-head and Int/CartesianIndex tail projection decides the independent flattened dimensional obligations, preserving zero-rank and per-component emptiness semantics.",
    source := "base/multidimensional.jl:782-787",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeRegionBounds.HeadRegionProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic2.headRegionProtocol_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise." },
  { id := "multidimensional-native-region-array-bounds", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkbounds native CartesianIndices index-array partial"],
    statement := "The native CartesianIndices index-array projection checks its independent component obligations and omitted target axes without inventing index-array storage.",
    source := "base/multidimensional.jl:779-787",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeRegionBounds.OuterRegionProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic2.outerRegionProtocol_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise." },
  { id := "multidimensional-prechecked-unit-successor", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate unitNext native partial"],
    statement := "Native unit-range iteration advances in the actual promoted integer type, checks conversion back to the declared element type, and returns identical item/state or the exact InexactError.",
    source := "base/multidimensional.jl:968-971; base/range.jl:867-869; base/indices.jl:337-374,524-527; base/reinterpretarray.jl:275-278",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.UnitSuccessorArithmetic,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic1.unitSuccessorArithmetic_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise. All BitInteger widths and Bool are retained where supported; custom ranges and unrestricted state dispatch remain outside the projection." },
  { id := "multidimensional-prechecked-linear-successor", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate linearNext native partial"],
    statement := "Native LinearIndices iteration preserves the promoted result type and mathematical modular successor without adding an absent conversion.",
    source := "base/multidimensional.jl:973-976; base/range.jl:867-869; base/indices.jl:337-374,524-527; base/reinterpretarray.jl:275-278",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.LinearSuccessorArithmetic,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6PrecheckedLinearSuccessor_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise. All BitInteger widths and Bool are retained where supported; custom ranges and unrestricted state dispatch remain outside the projection." },
  { id := "multidimensional-prechecked-unit-first-fields", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate unitFirst native partial"],
    statement := "Native unit-range first iteration returns the stored first endpoint and raw native type twice, including wider wrapper and empty-range cases.",
    source := "base/multidimensional.jl:967; base/range.jl:867-869; base/indices.jl:337-374,524-527; base/reinterpretarray.jl:275-278",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.UnitFirstFields,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6PrecheckedUnitFirstFields_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise. All BitInteger widths and Bool are retained where supported; custom ranges and unrestricted state dispatch remain outside the projection." },
  { id := "multidimensional-prechecked-linear-first-fields", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate linearFirst native partial"],
    statement := "Native LinearIndices first iteration follows rank and offset-axis dispatch, retaining the actual first result type.",
    source := "base/multidimensional.jl:972; base/range.jl:867-869; base/indices.jl:337-374,524-527; base/reinterpretarray.jl:275-278",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.LinearFirstFields,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6PrecheckedLinearFirstFields_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise. All BitInteger widths and Bool are retained where supported; custom ranges and unrestricted state dispatch remain outside the projection." },
  { id := "multidimensional-prechecked-cartesian-first-fields", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate cartesianFirst native partial"],
    statement := "Native CartesianIndices first iteration constructs both coordinate tuples from the stored component first fields without exhaustion checks.",
    source := "base/multidimensional.jl:977; base/range.jl:867-869; base/indices.jl:337-374,524-527; base/reinterpretarray.jl:275-278",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.CartesianFirstFields,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6PrecheckedCartesianFirstFields_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise. All BitInteger widths and Bool are retained where supported; custom ranges and unrestricted state dispatch remain outside the projection." },
  { id := "multidimensional-prechecked-special-first-fields", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate specialFirst native partial"],
    statement := "Native SCartesianIndices2 first iteration retains K, sets its first field to one, and checks Int64 representability of the native second endpoint.",
    source := "base/multidimensional.jl:982; base/range.jl:867-869; base/indices.jl:337-374,524-527; base/reinterpretarray.jl:275-278",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked.SpecialFirstFields,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6PrecheckedSpecialFirstFields_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise. All BitInteger widths and Bool are retained where supported; custom ranges and unrestricted state dispatch remain outside the projection." },
  { id := "multidimensional-bitassigned-compiler-context", juliaFile := "base/multidimensional.jl",
    juliaFns := ["isassigned(::BitArray, ::Int, ::Int...)"],
    statement := "The generated assignment query obeys the independent modular address and leading-coordinate contract in both retained and erased boundscheck compiler contexts.",
    source := "base/multidimensional.jl:1621-1635; base/bitarray.jl:102-106",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.BitAssignedCompilerContextProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.Models1G6BitassignedCompilerContext_proven,
    notes := "All raw signed native metadata and coordinates are included subject only to actual tuple arity. Erasure skips only annotated comparisons, never ordinary scalar bounds. No chunk storage is read." },
  { id := "multidimensional-native-bitassigned-cartesian", juliaFile := "base/multidimensional.jl",
    juliaFns := ["isassigned(::BitArray, ::CartesianIndex) native partial"],
    statement := "The native Cartesian wrapper follows exact zero/single/multiple-coordinate dispatch and independent modular assignment conditions in both compiler bounds contexts.",
    source := "base/multidimensional.jl:1621-1663; base/bitarray.jl:102-108",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.CartesianProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.nativeBitassignedCartesian_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise. Full generic AbstractArray and Core argument-splat semantics remain blocked." },
  { id := "multidimensional-native-bitassigned-integer-branch", juliaFile := "base/multidimensional.jl",
    juliaFns := ["isassigned native BitArray non-single Int branch partial"],
    statement := "The native non-single-index branch retains actual bounds checking and exact wrapped column-major linearization before scalar assignment.",
    source := "base/multidimensional.jl:1641-1663; base/abstractarray.jl:1398-1401,3178-3208",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBitAssigned.IntegerBranchProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.Models1G6NativeBitassignedIntegerBranch_proven,
    notes := "Native field partial projection only; complete source signature remains blocked. Actual native callees and wrapping are closed, with independent field/arithmetic contracts and no success or no-overflow premise. The declared empty-or-many tuple grammar excludes the selected generic one-index heap-reading branch; that branch, other Integer conversions, generic arrays and Core argument-splat semantics remain blocked." },
  { id := "multidimensional-refvalue-read", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex(::Ref, ::CartesianIndex{0})"],
    statement := "On the native RefValue typed-field projection, zero-dimensional reading returns the current shared-cell value or UndefRefError and leaves the whole store unchanged.",
    source := "base/multidimensional.jl:1992-1993; base/refvalue.jl:59-60; base/Base_compiler.jl:59-64",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.RefValueProjection.ReadCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.Models1G6RefvalueRead_proven,
    notes := "Usable native RefValue/default-property partial only. Shared typed fields, undefined reference slots, genuine raw conversion outcomes and arbitrary user-error/state effects are retained. RefArray, Ptr, other/custom Ref dispatch and raw inline storage remain outside scope. No import/rebuild or conversion correctness premise." },
  { id := "multidimensional-refvalue-write", juliaFile := "base/multidimensional.jl",
    juliaFns := ["setindex!(::Ref, value, ::CartesianIndex{0})"],
    statement := "On the native RefValue typed-field projection, zero-dimensional assignment preserves reference identity and conversion effects, updates exactly the addressed shared field, and retains conversion or wrong-type errors before the final store.",
    source := "base/multidimensional.jl:1992-1993; base/refvalue.jl:59-60; base/Base_compiler.jl:59-64",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.RefValueProjection.WriteCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.Models1G6RefvalueWrite_proven,
    notes := "Usable native RefValue/default-property partial only. Shared typed fields, undefined reference slots, genuine raw conversion outcomes and arbitrary user-error/state effects are retained. RefArray, Ptr, other/custom Ref dispatch and raw inline storage remain outside scope. No import/rebuild or conversion correctness premise." },
  { id := "multidimensional-native-logical-inner", juliaFile := "base/multidimensional.jl",
    juliaFns := ["LogicalIndex{T,A}"],
    statement := "The initialized native Array{Bool} inner-constructor projection retains its original mask identity and selected type, caches the mathematical true count, and exposes the matching singleton size.",
    source := "base/multidimensional.jl:826-842; base/reduce.jl:1094-1116",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogical.InnerCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeLogicalInner_proven,
    notes := "Initialized native Array Bool storage projection only; all four full constructor rows remain blocked for custom/non-Bool arrays, raw storage and runtime type/allocation behavior. Existing word/tail count body is reused with concrete native arithmetic, original handle preserved, actual size/rank invariants, no count or success law." },
  { id := "multidimensional-native-logical-vector", juliaFile := "base/multidimensional.jl",
    juliaFns := ["LogicalIndex(::AbstractVector{Bool})"],
    statement := "The initialized native Vector{Bool} projection selects Int, retains its original mask identity, and caches the independent true count and singleton size.",
    source := "base/multidimensional.jl:826-842; base/reduce.jl:1094-1116",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogical.VectorCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeLogicalVector_proven,
    notes := "Initialized native Array Bool storage projection only; all four full constructor rows remain blocked for custom/non-Bool arrays, raw storage and runtime type/allocation behavior. Existing word/tail count body is reused with concrete native arithmetic, original handle preserved, actual size/rank invariants, no count or success law." },
  { id := "multidimensional-native-logical-array", juliaFile := "base/multidimensional.jl",
    juliaFns := ["LogicalIndex(::AbstractArray{Bool,N})"],
    statement := "The explicitly selected initialized native Bool-array constructor body chooses CartesianIndex of the original mask rank and preserves identity, true count and singleton size.",
    source := "base/multidimensional.jl:826-842; base/reduce.jl:1094-1116",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogical.ArrayCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeLogicalArray_proven,
    notes := "Initialized native Array Bool storage projection only; all four full constructor rows remain blocked for custom/non-Bool arrays, raw storage and runtime type/allocation behavior. Existing word/tail count body is reused with concrete native arithmetic, original handle preserved, actual size/rank invariants, no count or success law." },
  { id := "multidimensional-native-logical-explicit-int", juliaFile := "base/multidimensional.jl",
    juliaFns := ["LogicalIndex{Int}(::AbstractArray)"],
    statement := "The initialized native Bool-array explicit-Int constructor projection retains Int and the original mask identity, rank, independent true count and singleton size.",
    source := "base/multidimensional.jl:826-842; base/reduce.jl:1094-1116",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeLogical.ExplicitIntCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6NativeLogicalExplicitInt_proven,
    notes := "Initialized native Array Bool storage projection only; all four full constructor rows remain blocked for custom/non-Bool arrays, raw storage and runtime type/allocation behavior. Existing word/tail count body is reused with concrete native arithmetic, original handle preserved, actual size/rank invariants, no count or success law." },
  { id := "multidimensional-atomic-coordinate-tail", juliaFile := "base/multidimensional.jl",
    juliaFns := ["generated atomic Cartesian and native Integer wrappers"],
    statement := "For the partial native wrappers, changing only trailing coordinates preserves the exact raw result, exception and final state for every inherited atomic runtime.",
    source := "base/multidimensional.jl:739-751; base/abstractarray.jl:1399-1400",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.AtomicProtocol.CoordinateTailIrrelevance,
    thm := some ``multidimA_atomicTail,
    notes := "Native wrapper protocol only: exact effects and errors are preserved for every inherited atomic runtime. Complete generic Integer conversion and Core call-splat construction remain outside this closure." },
  { id := "multidimensional-atomic-length-reads", juliaFile := "base/multidimensional.jl",
    juliaFns := ["generated atomic Cartesian and native Integer wrappers"],
    statement := "The represented ordinary-callee protocol reads GenericMemory length exactly once for empty coordinates and never for nonempty coordinates, including errors.",
    source := "base/multidimensional.jl:739-751; base/essentials.jl:14",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.AtomicProtocol.LengthReadAccounting,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic1.lengthReadAccounting_proven,
    notes := "Usable partial only: ordinary Base dispatch and all six existing scalar atomic models are closed, but bounded Core call-splat construction remains unavailable; source743 additionally excludes non-native/custom Integer conversion dispatch. Complete represented effects/errors, no primitive correctness law." },
  { id := "multidimensional-atomic-empty-read-error", juliaFile := "base/multidimensional.jl",
    juliaFns := ["generated atomic Cartesian and native Integer wrappers"],
    statement := "An empty-coordinate length-field error passes through with its exact final state before memory reference, element conversion or atomic operations.",
    source := "base/multidimensional.jl:739-751; base/abstractarray.jl:1400",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.AtomicProtocol.EmptyReadFailurePropagation,
    thm := some ``multidimA_atomicEmptyFailure,
    notes := "Native empty-coordinate wrapper protocol; the failed length read preserves its exception and final state before scalar atomic dispatch. Broader Integer conversion and Core call-splat construction remain outside this closure." },
  { id := "multidimensional-atomic-primitive-order", juliaFile := "base/multidimensional.jl",
    juliaFns := ["generated atomic Cartesian and native Integer wrappers"],
    statement := "The six native atomic wrapper families obey an independent flat primitive request schedule with exact arguments and stop at the exact prefix after any injected primitive failure.",
    source := "base/multidimensional.jl:739-751; base/genericmemory.jl:416-490",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.AtomicProtocol.PrimitiveOrderAndFailure,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic1.primitiveOrderAndFailure_proven,
    notes := "Usable partial only: ordinary Base dispatch and all six existing scalar atomic models are closed, but bounded Core call-splat construction remains unavailable; source743 additionally excludes non-native/custom Integer conversion dispatch. Complete represented effects/errors, no primitive correctness law." },
  { id := "multidimensional-native-cartesian-bounds-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkbounds", "checkindex"],
    statement := "Both native Cartesian bounds entry points return the independent coordinate-wise acceptance result, including missing axes, offset singleton axes, negative unchecked OneTo stops and wrapped lengths.",
    source := "base/multidimensional.jl:757-765; base/abstractarray.jl:722-728,751-753",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBounds.CartesianProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic2.cartesianProtocol_proven,
    notes := "Native-field partial; complete signatures remain blocked for custom/wider axes and range/index domains. Only actual tuple/range representation invariants constrain the property; no success, positivity or no-overflow premise." },
  { id := "multidimensional-native-cartesian-bounds-membership", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkbounds", "checkindex"],
    statement := "On constructible native axis fields, Cartesian bounds agree with ordinary mathematical axis intervals and the trailing singleton rule; negative unchecked OneTo stops remain in this falsifiable promise.",
    source := "base/multidimensional.jl:757-765; base/abstractarray.jl:731-753",
    status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBounds.CartesianIntervalPromise,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBounds.cartesianIntervalPromise_refuted,
    rprop := some ``RegistryRTierHelpers.CartesianIntervalPromiseReasonable,
    rweaken := some ``RegistryRTierHelpers.cartesianIntervalPromiseReasonable_weaken,
    rstatus := .proven,
    rthm := some ``RegistryRTierHelpers.cartesianIntervalPromiseReasonable_proven,
    issue := "bugs/multidim-cartesianindices-length-overflow.yaml",
    notes := "The reported first axis of 0:typemax(Int) has stop typemin(Int). Its signed interval is empty, but checkindex(Bool, (axis,), CartesianIndex(1)) returns true. The actual range accepts position 1; the discrepancy is with the wrapped reported axis." },
  { id := "multidimensional-native-mixed-bounds-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkbounds_indices"],
    statement := "Native Int and CartesianIndex arguments satisfy the independent coordinate-wise specification of their mathematical expansion, including CartesianIndex of rank zero.",
    source := "base/multidimensional.jl:760-765; base/abstractarray.jl:722-728",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBounds.MixedProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic2.mixedProtocol_proven,
    notes := "Native-field partial; complete signatures remain blocked for custom/wider axes and range/index domains. Only actual tuple/range representation invariants constrain the property; no success, positivity or no-overflow premise." },
  { id := "multidimensional-native-cartesian-range-bounds-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkindex"],
    statement := "The supported native Cartesian StepRangeLen has the independent wrapped affine endpoint bounds result, including empty ranges and unrestricted signed coordinates.",
    source := "base/multidimensional.jl:766-767; base/range.jl:527-544,712,869,878,986-989",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBounds.CartesianRangeProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic2.cartesianRangeProtocol_proven,
    notes := "Native-field partial; complete signatures remain blocked for custom/wider axes and range/index domains. Only actual tuple/range representation invariants constrain the property; no success, positivity or no-overflow premise." },
  { id := "multidimensional-native-region-bounds-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkindex"],
    statement := "Native CartesianIndices component ranges satisfy independent dimension-wise endpoint and emptiness checks; one empty component does not suppress the other dimensions.",
    source := "base/multidimensional.jl:786-787; base/abstractarray.jl:722-728,756-757",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBounds.RegionProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.RegistryProofsTopic2.regionProtocol_proven,
    notes := "Native-field partial; complete signatures remain blocked for custom/wider axes and range/index domains. Only actual tuple/range representation invariants constrain the property; no success, positivity or no-overflow premise." },
  { id := "multidimensional-logical-mask-reference", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkindex(::Type{Bool}, ::Tuple, ::LogicalIndex)"],
    statement := "LogicalIndex tuple bounds follow nested Boolean logical masks to the first selected custom action or exactly one terminal axes receiver, preserve raw errors/effects, and ignore the outer cached count.",
    source := "base/multidimensional.jl:903,918-920",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.LogicalMaskProtocol.MaskReferenceAndCacheIndependence,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6LogicalMaskReference_proven,
    notes := "Full selected Base903 dispatch with concrete recursive logical-mask peeling and the closed source918 callee. Genuine documented custom checkindex extensions may return raw Bool/Missing/Other and preserve effects. Static ancestor selection and outer-cache independence assume no runtime correctness law." },
  { id := "multidimensional-partition-iteration", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::CartesianPartition, state)"],
    statement := "At the declared length/native-range field boundary, partition iteration preserves length errors and early termination, and otherwise performs the independent column-major carry transformation with matching value/state coordinates and a wrapping counter.",
    source := "base/multidimensional.jl:664-668; CartesianIndices iteration documentation at 216-229",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.PartitionIterationCorrect,
    thm := some ``multidimA_partitionIteration,
    notes := "Reuses the installed full-domain partition carry equivalence, preserving raw length errors, signed counter comparisons and modular successor. Generic length and custom range getter dispatch remain outside this field closure." },
  { id := "multidimensional-index-rank-accounting", juliaFile := "base/multidimensional.jl",
    juliaFns := ["index_ndims", "index_dimsum"],
    statement := "In the partial symbolic tuple model, the first relevant rank-validation failure determines its error class; otherwise all markers are true and their count equals the independent per-type dimension sum, with array and Cartesian element ranks distinct.",
    source := "base/multidimensional.jl:792-809; base/ntuple.jl:65-72",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.IndexRankAccountingCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6IndexRankAccounting_proven,
    notes := "Usable partial: native TypeError/negative ArgumentError and recursive order are concrete, but bounded Core.tuple/_apply_iterate construction failures are unavailable. No output-sum or successful-allocation premise was added. This is not a promise that Julia constructs arbitrarily large marker tuples." },
  { id := "multidimensional-mask-axes-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkindex(::Type{Bool}, ::Tuple, ::AbstractArray{Bool})", "_check_boolean_axes"],
    statement := "Mask-axis comparisons follow the independent paired/trailing-axis request order, retain raw Missing and native TypeError behavior, stop at the first terminal observation, and preserve the state reached by every successful or failing runtime action.",
    source := "base/multidimensional.jl:918-920; base/anyall.jl:203-220,238-257",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.CompleteTrace,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6MaskAxesProtocol_proven,
    notes := "Full constructible tuple domain at inherited axis equality and actual method-table extension boundaries. Both all branches and the ordinary ismissing fallback are concrete; optional Bool/Missing/Other custom overloads retain errors and effects. No equality, missing, purity or success law. Independent observation contract." },
  { id := "multidimensional-mask-axes-observation", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkindex(::Type{Bool}, ::Tuple, ::AbstractArray{Bool})"],
    statement := "Boolean-mask checkindex observes axes exactly once, retaining its exact error and final state, or raising the subsequent helper MethodError on a non-Tuple result before any equality call.",
    source := "base/multidimensional.jl:918-920",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.AxesObservedOnce,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6MaskAxesObservation_proven,
    notes := "Every raw metadata action, custom runtime implementation, constructible input tuple and initial state are quantified. An independent counter cannot be changed by equality/missing actions. No runtime correctness law." },
  { id := "multidimensional-drop-zero-dimensional", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_drop_zerodim"],
    statement := "Zero-dimensional Cartesian-index elision is the stable filter removing exactly CartesianIndex{0}, including occurrences in recursive tails, and preserving every other tuple payload.",
    source := "base/multidimensional.jl:929; base/indices.jl:314-315",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.DropZeroDimStableFilter,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6DropZeroDimensional_proven,
    notes := "Internal structural invariant. Other payloads remain arbitrary and are never inspected; no allocated-array length abstraction is used." },
  { id := "multidimensional-prechecked-cartesian-carry", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_prechecked_iterate(::CartesianIndices, ::CartesianIndex)"],
    statement := "At the native ordinal-range field boundary, prechecked Cartesian iteration performs the independent carry transformation, retains reached dispatch errors, and returns identical value and state coordinates.",
    source := "base/multidimensional.jl:978-981; dependencies at459-483",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.PrecheckedCartesianCarryCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6PrecheckedCartesianCarry_proven,
    notes := "Internal invariant over the complete stored-field domain of a usable partial closure. Arbitrary custom range getter effects remain unimplemented and row978 remains blocked." },
  { id := "multidimensional-mixed-indices-arity", juliaFile := "base/multidimensional.jl",
    juliaFns := ["to_indices"],
    statement := "Successful mixed Integer/Cartesian index conversion returns exactly one tuple slot per Integer and one per Cartesian coordinate, including array-valued custom results.",
    source := "base/multidimensional.jl:928,932-935; base/indices.jl:232-259,274-323",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices.SuccessArity,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6MixedIndicesArity_proven,
    notes := "Independent full-domain state/error invariant of the partial value-level tuple model. BitInteger, Bool, native64 BigInt and custom dispatch order are closed, but bounded Core tuple/_apply_iterate output construction remains unavailable; row928 stays blocked. No output-size, allocation-success or callback-correctness premise." },
  { id := "multidimensional-mixed-indices-failure-prefix", juliaFile := "base/multidimensional.jl",
    juliaFns := ["to_indices"],
    statement := "A failing conversion prefix fixes both the exception and the final runtime state; appended indices are never evaluated after that failure.",
    source := "base/multidimensional.jl:928,932-935; base/indices.jl:232-259,274-323",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices.FailurePrefix,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6MixedIndicesFailurePrefix_proven,
    notes := "Independent full-domain state/error invariant of the partial value-level tuple model. BitInteger, Bool, native64 BigInt and custom dispatch order are closed, but bounded Core tuple/_apply_iterate output construction remains unavailable; row928 stays blocked. No output-size, allocation-success or callback-correctness premise." },
  { id := "multidimensional-mixed-indices-int-bypass", juliaFile := "base/multidimensional.jl",
    juliaFns := ["to_indices"],
    statement := "The original all-machine-Int tuple takes the inherited identity fast path without any custom conversion or runtime state effect.",
    source := "base/multidimensional.jl:928,932-935; base/indices.jl:232-259,274-323",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices.MachineIntBypass,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6MixedIndicesIntBypass_proven,
    notes := "Independent full-domain state/error invariant of the partial value-level tuple model. BitInteger, Bool, native64 BigInt and custom dispatch order are closed, but bounded Core tuple/_apply_iterate output construction remains unavailable; row928 stays blocked. No output-size, allocation-success or callback-correctness premise." },
  { id := "multidimensional-mixed-indices-axes", juliaFile := "base/multidimensional.jl",
    juliaFns := ["to_indices"],
    statement := "Mixed Integer/Cartesian conversion is independent of the dimensional-indices tuple, including errors and all state effects.",
    source := "base/multidimensional.jl:928,932-935; base/indices.jl:232-259,274-323",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices.AxesIrrelevance,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9.Models1G6MixedIndicesAxes_proven,
    notes := "Independent full-domain state/error invariant of the partial value-level tuple model. BitInteger, Bool, native64 BigInt and custom dispatch order are closed, but bounded Core tuple/_apply_iterate output construction remains unavailable; row928 stays blocked. No output-size, allocation-success or callback-correctness premise." },
  { id := "multidimensional-mixed-indices-order", juliaFile := "base/multidimensional.jl",
    juliaFns := ["to_indices"],
    statement := "An arbitrary mixed tuple reaches a concrete recording custom-array conversion in its documented expanded order; the first failing call is the final observed call, with state retained.",
    source := "base/multidimensional.jl:928,932-935; base/indices.jl:232-259,274-323",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices.ConversionOrderAndFailure,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.Models1G6MixedIndicesOrder_proven,
    notes := "Independent full-domain state/error invariant of the partial value-level tuple model. BitInteger, Bool, native64 BigInt and custom dispatch order are closed, but bounded Core tuple/_apply_iterate output construction remains unavailable; row928 stays blocked. No output-size, allocation-success or callback-correctness premise." },
  { id := "multidimensional-bitassigned-modular-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["isassigned(::BitArray, ::Int, ::Int...)"],
    statement := "BitArray assignment queries check all leading coordinates and compare the wrapped column-major linear address with the stored length, preserving signed metadata and the source evaluation order.",
    source := "base/multidimensional.jl:1621-1635; base/bitarray.jl:102-106",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.BitAssignedModularProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.Models1G6BitassignedModularProtocol_proven,
    notes := "Independent sum/product address specification over the full stored-field domain. Only actual machine tuple-arity invariants are assumed. No chunks, allocation or array behavior callback." },
  { id := "multidimensional-bitassigned-bounds", juliaFile := "base/multidimensional.jl",
    juliaFns := ["isassigned(::BitArray, ::Int, ::Int...)"],
    statement := "For every coherently constructed BitArray and every Int64 index tuple, isassigned agrees with documented linear or Cartesian bounds, including omitted and extra axes, without excluding arithmetic overflow.",
    source := "base/multidimensional.jl:1621-1635; base/essentials.jl:1124-1127; doc/src/manual/arrays.md:985-1036",
    status := .refuted,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.BitAssignedBoundsCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.bitAssignedBoundsCorrect_refuted,
    rprop := some ``RegistryRTierHelpers.BitAssignedBoundsCorrectReasonable,
    rweaken := some ``RegistryRTierHelpers.bitAssignedBoundsCorrectReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``RegistryRTierHelpers.bitAssignedBoundsCorrectReasonable_refuted,
    issue := "bugs/multidimensional-bitarray-isassigned-bounds.yaml",
    notes := "Confirmed on Julia 1.13.2 and f755f49a: isassigned(falses(2,2), 1, typemin(Int)+1) and isassigned(falses(2,2,2), 1, 1) each return true while checkbounds returns false." },
  { id := "multidimensional-checkdims-perm-short-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkdims_perm"],
    statement := "Within the explicitly supported nonallocating Int-tuple domain, dimension validation checks length and source-faithful permutation status before ordered axis comparisons, preserving errors and nonstandard axis payloads.",
    source := "base/multidimensional.jl:1678-1686; base/combinatorics.jl:46-60,87-99",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.CheckDimsPermShortProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.Models1G6CheckdimsPermShortProtocol_proven,
    notes := "Usable partial only: tuples of length at least32, arbitrary permutation containers, and stateful/non-Boolean custom equality remain blocked. No permutation-callee callback or mathematical predicate in the model." },
  { id := "multidimensional-union-split-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["union_split"],
    statement := "Union splitting propagates the first reached Core.isa error before a successful type test; otherwise it performs exactly one original function application with the unchanged value and argument tuple, preserving arbitrary effects.",
    source := "base/multidimensional.jl:2060-2084",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.UnionSplitProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.Models1G6UnionSplitProtocol_proven,
    notes := "Full selected Base recursion at the inherited Core.isa and actual caller-function application boundaries. Invalid Val parameters are retained as possible TypeError outcomes; no runtime correctness law, valid-hint assumption or pure-function restriction." },
  { id := "multidimensional-union-split-state-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["union_split"],
    statement := "A reached union-split type-test error leaves state unchanged; otherwise both the result and final state, including state at a thrown exception, equal exactly one call of the original function with the original arguments.",
    source := "base/multidimensional.jl:2077-2084",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.UnionSplitStateProtocol,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.Models1G6UnionSplitStateProtocol_proven,
    notes := "Independent explicit state/error protocol, including empty-hint overload2084. Generic exception values and arbitrary state preserve custom throws, mutation and IO traces." },
  { id := "multidimensional-native-partition-length", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::CartesianPartition, state)"],
    statement := "For the native UnitRange view-index specialization, the fully derived view length is the normalized endpoint count modulo Int64, including negative wrapped lengths and unchecked OneTo stops.",
    source := "base/multidimensional.jl:664-668; base/subarray.jl:70,525-532; base/range.jl:706,794-804,817; base/essentials.jl:13",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePartitionLengthCorrect,
    thm := some ``JuliaLean.Proofs.base.multidimensional.Models1Group6.nativePartitionLengthCorrect_proven,
    notes := "Usable partial closure using existing range/tuple/length callees with local concrete instances. Only native UnitRange normalization is assumed; no positive-length, no-overflow, parent-size or successful-call law. No view constructor is claimed." },
  { id := "multidimensional-native-partition-iteration", juliaFile := "base/multidimensional.jl",
    juliaFns := ["iterate(::CartesianPartition, state)"],
    statement := "Native UnitRange partition iteration compares every signed counter with the independent wrapped length, then terminates or applies the independent carry transformation with matching value/state coordinates and a wrapping counter, preserving both existing error channels.",
    source := "base/multidimensional.jl:664-668,459-483; base/range.jl:425-441,794-804",
    status := .proven,
    prop := ``JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePartitionIterationCorrect,
    thm := some ``multidimA_nativePartitionIteration,
    notes := "Combines the proved native wrapped-length and full-domain carry protocols. Every signed counter and rank-mismatched state is included; only actual normalization and tuple-arity invariants constrain the field projection." }
]

end JuliaLean.Proofs.base.multidimensional

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3Circular : List Entry := [
  { id := "multidimensional-circular-copy-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["circcopy!(dest, src)"],
    statement := "Circular copy rejects identical objects before axes, maps both actual axes before size inequality, formats and constructs mismatch exceptions in order, and selects direct or recursive copy from the actual all-zero result. Original references, actual axes, first errors, mutation and arbitrary copy returns are retained.",
    source := "base/multidimensional.jl:1337-1346", status := .todo,
    prop := ``Models2Group3.CircularCopyObservations, thm := none,
    notes := "Full unrestricted argument/axes/metadata domain. Source-unfixed map, all, message and downstream helper types are genuine dispatch leaves; functions are passed explicitly. Does not claim source1349 recursion separately closed." },
  { id := "multidimensional-circular-shift-function-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["circcopy! shift-map closure"],
    statement := "The shift-map function observes source first before destination first and subtracts those actual returned values in that order, including aliased ranges, mutation and first failures.",
    source := "base/multidimensional.jl:1343", status := .proven,
    prop := ``Models2Group3.CircularShiftObservations, thm := some ``Models2Group3.circularShiftObservations_proven,
    notes := "Narrow invariant for the actual function passed to selected map; no getter/arithmetic law is assumed." },
  { id := "multidimensional-circular-zero-predicate-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["circcopy! all predicate"],
    statement := "The actual all predicate compares the original shift against native Int zero exactly once and preserves raw equality returns, errors and mutation without a predicate-local Bool assertion.",
    source := "base/multidimensional.jl:1344", status := .proven,
    prop := ``Models2Group3.CircularZeroPredicateObservations, thm := some ``Models2Group3.circularZeroPredicateObservations_proven },
  { id := "multidimensional-circular-base-copy-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["_circcopy!(dest, rdest, indsdest, src, rsrc, indssrc)"],
    statement := "The circular-copy base body constructs the destination region before the source region and copies using their actual returns and original object references; ignored indices are unobserved and arbitrary returns/errors/mutation are preserved.",
    source := "base/multidimensional.jl:1364-1366", status := .proven,
    prop := ``Models2Group3.CircularBaseObservations, thm := some ``Models2Group3.circularBaseObservations_proven,
    notes := "Full Any accumulator/remaining-index types, including non-tuples and aliases; no destination-return assertion is invented." },
  { id := "multidimensional-try-bool-conversion-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["try_bool_conversion(x::Real)"],
    statement := "Boolean-conversion checking compares with zero first and one only after false; success returns true, two false answers raise InexactError, non-Bool answers fail at their actual context, and every first equality exception and state change is preserved.",
    source := "base/multidimensional.jl:1455-1456", status := .proven,
    prop := ``Models2Group3.TryBoolConversionObservations, thm := some `JuliaLean.Proofs.base.multidimensional.Models2Group3.tryBoolConversionObservations_proven,
    notes := "Retains both error channels, arbitrary equality results, original values, and state; successful first equality skips the second comparison." },
  { id := "multidimensional-unchecked-bool-conversion-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["unchecked_bool_convert(x::Real)"],
    statement := "Unchecked Bool conversion performs one equality against native Int one, returning its actual value unchanged even when non-Bool and retaining its error and state.",
    source := "base/multidimensional.jl:1457", status := .proven,
    prop := ``Models2Group3.UncheckedBoolConversionObservations, thm := some ``Models2Group3.uncheckedBoolConversionObservations_proven,
    notes := "Registers independent helper coverage; reuses Models1Group6.uncheckedBoolConvertGeneric with the literal argument explicit." },
  { id := "multidimensional-native-bool-conversion-conservation", juliaFile := "base/multidimensional.jl",
    juliaFns := ["try_bool_conversion(x::Real)", "unchecked_bool_convert(x::Real)"],
    statement := "Across every signed and unsigned BitInteger width, checked Bool conversion accepts exactly mathematical zero and one, while unchecked conversion reports mathematical equality to one.",
    source := "base/multidimensional.jl:1455-1457; base/int.jl:eq", status := .proven,
    prop := ``Models2Group3.NativeBoolConversionConservation, thm := some ``Models2Group3.nativeBoolConversionConservation_proven,
    notes := "Concrete installed integer comparisons; full native value domain without no-overflow premises." }
]

end JuliaLean.Proofs.base.multidimensional

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3 : List Entry :=
  entriesModels2Group3Constructors
    ++ entriesModels2Group3Flatten
    ++ Models2Group3.ShowEntries
    ++ entriesModels2Group3Access
    ++ Models2Group3.ConversionEntries
    ++ entriesModels2Group3RangePublic
    ++ Models2Group3.RegionConstructEntries
    ++ entriesModels2Group3RegionShow
    ++ entriesModels2Group3RegionQueries
    ++ Models2Group3.NavigationEntries
    ++ Models2Group3.DispatchRecoveryEntries
    ++ entriesModels2Group3RegionConversion
    ++ entriesModels2Group3RegionPredicates
    ++ Models2Group3.RegionUtilityEntries
    ++ Models2Group3.PartitionEntries
    ++ Models2Group3.RegionReverseEntries
    ++ Models2Group3.RegionCollectionEntries
    ++ entriesModels2Group3EarlyRecovered
    ++ entriesModels2Group3AtomicWrappers
    ++ Models2Group3.OpenBoundsEntries
    ++ Models2Group3.IndexWrapperEntries
    ++ Models2Group3.ColonEntries
    ++ Models2Group3.ChecksizeEntries
    ++ Models2Group3.ParentMatchEntries
    ++ entriesModels2Group3Logical
    ++ Models2Group3.PrecheckedEntries
    ++ Models2Group3.CircshiftEntries
    ++ Models2Group3.GenericCircshiftEntries
    ++ entriesModels2Group3IndexMetadata
    ++ Models2Group3.LateWrapperEntries
    ++ entriesModels2Group3Overlap
    ++ Models2Group3.LateEntries
    ++ entriesModels2Group3Circular

end JuliaLean.Proofs.base.multidimensional
